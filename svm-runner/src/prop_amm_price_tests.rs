//! The PropAmm quotes from the real price too, so nobody can trade against a mark that lags.
use super::*;
use crate::amm::*;
use crate::world::*;

/// A PropAmm for one market with its adapter, no price noted yet.
struct Maker {
    amm: Amm,
    market: u64,
    adapter: Address,
    adapters: Address,
}

/// Half-spread `half` in basis points, no impact, a real price serves for 60 seconds or slots.
fn maker(w: &mut World, mkt: Address, half: u64, stale_centi_bps: u64) -> Maker {
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("propamm.so")).unwrap();
    let owner = w.owner(1_000 * U);
    let context = create_prog_acc_kp(&mut w.svm, &program, PROP_AMM_SIZE);
    let (market, adapter, adapters) = (w.of_market(mkt, "marketId"), Address::new_unique(), Address::new_unique());
    let ix = ix_init_prop_amm(program, context.pubkey(), owner.kp.pubkey(), 0, half, 0, 20 * U, &[market], adapters,
        &[adapter], 60, stale_centi_bps);
    w.send(ix, &[&owner.kp, &context]).unwrap();
    let context = context.pubkey();
    w.send(ix_set_portfolio_matcher(w.core, owner.pfl, owner.kp.pubkey(), Some(context)), &[&owner.kp]).unwrap();
    Maker { amm: Amm { program, context, owner }, market, adapter, adapters }
}

fn set_seconds(w: &mut World, unix: i64) {
    let mut clock: Clock = w.svm.get_sysvar();
    clock.unix_timestamp = unix;
    w.svm.set_sysvar(&clock);
}

/// The price of the first quote that the matcher wrote last.
fn quoted(w: &World, m: &Maker) -> u64 {
    u64::from_le_bytes(w.data(m.amm.context)[16..24].try_into().unwrap())
}

/// One trade instruction, sent without a note before it.
fn trade(w: &mut World, m: &Maker, taker: &Owner, ask: Ask) -> Sent {
    let ix = fill_ix(w, &m.amm, taker, &[ask]);
    w.send(ix, &[&taker.kp])
}

/// The matcher refuses with this code of `PErr`.
fn refused(w: &mut World, m: &Maker, taker: &Owner, code: u32, why: &str) {
    let error = trade(w, m, taker, buy(w.markets[0], U)).expect_err(why);
    assert!(error.contains(&format!("Custom({code})")), "{why}: {error}");
}

/// Somebody else looks at the adapter's price of the slot and notes it.
fn note(w: &mut World, m: &Maker, price: u64) -> Sent {
    let record = adapter_record(m.market, 0, price, get_slot(&w.svm));
    set_record(w, m.adapter, m.adapters, record);
    w.send(note_ix(&m.amm, m.adapter, 0), &[])
}

/// The mark is 100 and the real price 103: a buyer pays from 103, a seller still gets from 100. Without a note there is
/// no quote, and a real price too far from the mark for the band gives none either.
#[test]
fn nobody_trades_against_a_lagging_mark() {
    let mut w = World::new();
    let btc = w.market();
    let m = maker(&mut w, btc, 50, 0);
    let ann = w.owner(300 * U);
    refused(&mut w, &m, &ann, 106, "no real price yet");
    note(&mut w, &m, 103 * U).unwrap();
    trade(&mut w, &m, &ann, buy(btc, U)).unwrap();
    assert_eq!(quoted(&w, &m), 103 * U + U / 2);
    trade(&mut w, &m, &ann, sell(btc, U)).unwrap();
    assert_eq!(quoted(&w, &m), 100 * U - U / 2);
    w.wait(1);
    note(&mut w, &m, 106 * U).unwrap();
    refused(&mut w, &m, &ann, 103, "106.5 is outside the band around 100");
    w.check();
}

/// Half-spread 2 basis points and half a basis point for each second: 4 seconds after its publication a price costs
/// 4 basis points. After `maxAge` there is no quote.
#[test]
fn an_older_price_costs_more_and_then_nothing_is_quoted() {
    let mut w = World::new();
    let btc = w.market();
    let m = maker(&mut w, btc, 2, 50);
    let ann = w.owner(300 * U);
    set_seconds(&mut w, 1_000);
    set_record(&mut w, m.adapter, m.adapters, adapter_record(m.market, 1, 100 * U, 1_000));
    w.send(note_ix(&m.amm, m.adapter, 0), &[]).unwrap();
    set_seconds(&mut w, 1_004);
    let (units, bytes) = trade(&mut w, &m, &ann, buy(btc, U)).unwrap();
    println!("       [core] a trade with a PropAmm after a note: {units} CU, {bytes} bytes");
    assert_eq!(quoted(&w, &m), 100 * U + 4 * U / 100);
    set_seconds(&mut w, 1_061);
    refused(&mut w, &m, &ann, 106, "older than 60 seconds");
    w.check();
}

/// A taker records the newest Pyth price in the real adapter, notes it and trades, in one transaction.
#[test]
fn record_note_and_trade_in_one_transaction() {
    let mut w = World::new();
    let btc = w.market();
    let m = maker(&mut w, btc, 50, 0);
    let program = m.adapters;
    w.svm.add_program(program, &elf("oracle_adapter.so")).unwrap();
    let ann = w.owner(300 * U);
    set_seconds(&mut w, 1_760_000_000);
    let (feed, feed_owner, feed_id) = (Address::new_unique(), Address::new_unique(), [0x28u8; 32]);
    let mut update = vec![0u8; 133];
    update[0..8].copy_from_slice(&[34, 241, 35, 99, 157, 126, 244, 205]);
    update[40] = 1;
    update[41..73].copy_from_slice(&feed_id);
    update[73..81].copy_from_slice(&(101 * U).to_le_bytes());
    update[89..93].copy_from_slice(&(-6i32).to_le_bytes());
    update[93..101].copy_from_slice(&1_760_000_000i64.to_le_bytes());
    update[125..133].copy_from_slice(&get_slot(&w.svm).to_le_bytes());
    set_record(&mut w, feed, feed_owner, update);
    // an adapter for this feed that has not looked yet
    let mut record = adapter_record(m.market, 1, 0, 0);
    record[320] = 0;
    record[72..104].copy_from_slice(feed.as_ref());
    record[104..112].copy_from_slice(&60u64.to_le_bytes());
    record[112..120].copy_from_slice(&100u64.to_le_bytes());
    record[120..152].copy_from_slice(feed_owner.as_ref());
    record[152..184].copy_from_slice(&feed_id);
    set_record(&mut w, m.adapter, m.adapters, record);
    let accounts = vec![AccountMeta::new(m.adapter, false), AccountMeta::new_readonly(feed, false)];
    let look = Instruction { program_id: program, accounts, data: vec![2, 1] };
    let ixs = [look, note_ix(&m.amm, m.adapter, 0), fill_ix(&w, &m.amm, &ann, &[buy(btc, U)])];
    let (units, bytes) = w.send_all(&ixs, &[&ann.kp]).unwrap();
    println!("       [core] record, note and a trade: {units} CU, {bytes} bytes");
    assert_eq!(quoted(&w, &m), 101 * U + U / 2);
    w.check();
}
