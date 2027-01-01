//! The two real matchers for the tests of the new Core, and Op 23 with them.
//! The PropAmm asks 0.5% from the mark, and 0.1% more per contract. It needs a real price for each market: the helpers
//! here note one equal to the mark right before a trade, from adapter records that they write themselves.
use super::*;
use crate::world::*;

/// An owner whose portfolio trades by a matcher.
pub(crate) struct Amm {
    pub program: Address,
    pub context: Address,
    pub owner: Owner,
}

pub(crate) fn prop_amm(w: &mut World, money: u64, markets: &[Address]) -> Amm {
    let program = Address::new_unique();
    w.svm.add_program(program, &elf("propamm.so")).unwrap();
    let owner = w.owner(money);
    let context = create_prog_acc_kp(&mut w.svm, &program, PROP_AMM_SIZE);
    let ids: Vec<u64> = markets.iter().map(|m| w.of_market(*m, "marketId")).collect();
    let adapters: Vec<Address> = markets.iter().map(|_| Address::new_unique()).collect();
    let ix = ix_init_prop_amm(program, context.pubkey(), owner.kp.pubkey(), 0, 50, 10, 20 * U, &ids,
        Address::new_unique(), &adapters, 1_000, 0);
    w.send(ix, &[&owner.kp, &context]).unwrap();
    let context = context.pubkey();
    w.send(ix_set_portfolio_matcher(w.core, owner.pfl, owner.kp.pubkey(), Some(context)), &[&owner.kp]).unwrap();
    Amm { program, context, owner }
}

/// What an adapter holds of its one feed, as far as `Note` reads it. `kind` 0 counts time in slots, 1 (Pyth) in
/// seconds.
pub(crate) fn adapter_record(market_id: u64, kind: u8, price: u64, published: u64) -> Vec<u8> {
    let mut data = vec![0u8; 456];
    data[0..4].copy_from_slice(b"OADP");
    data[5] = kind;
    for (at, word) in [(312, 1), (328, price), (344, published), (448, market_id)] {
        data[at..at + 8].copy_from_slice(&u64::to_le_bytes(word));
    }
    data
}

pub(crate) fn set_record(w: &mut World, key: Address, program: Address, data: Vec<u8>) {
    let account = Account { lamports: 10_000_000, data, owner: program, executable: false, rent_epoch: 0 };
    w.svm.set_account(key, account).unwrap();
}

pub(crate) fn note_ix(amm: &Amm, adapter: Address, place: u8) -> Instruction {
    let accounts = vec![AccountMeta::new(amm.context, false), AccountMeta::new_readonly(adapter, false)];
    Instruction { program_id: amm.program, accounts, data: vec![3, place] }
}

/// For a PropAmm: each listed market's mark of now, noted as its real price of now.
pub(crate) fn note_marks(w: &mut World, amm: &Amm) {
    let context = w.data(amm.context);
    if context.len() != PROP_AMM_SIZE || context[296..328] == [0u8; 32] {
        return; // a limit book or another matcher
    }
    let word = |at: usize| u64::from_le_bytes(context[at..at + 8].try_into().unwrap());
    let key = |at: usize| Address::new_from_array(context[at..at + 32].try_into().unwrap());
    for place in 0..context[201] as usize {
        let id = word(208 + 8 * place);
        let Some(market) = w.markets.iter().copied().find(|m| w.of_market(*m, "marketId") == id) else { continue };
        let adapter = key(328 + 32 * place);
        let record = adapter_record(id, 0, w.of_market(market, "markPrice"), get_slot(&w.svm));
        set_record(w, adapter, key(296), record);
        w.send(note_ix(amm, adapter, place as u8), &[]).unwrap();
    }
}

/// Bytes of a limit book.
pub(crate) const BOOK_SIZE: usize = 896;

/// An owner whose portfolio trades by a limit book. All books are of one program.
pub(crate) fn limit_book(w: &mut World, program: Address, money: u64) -> Amm {
    let owner = w.owner(money);
    let context = create_prog_acc_kp(&mut w.svm, &program, BOOK_SIZE);
    let ix = Instruction {
        program_id: program,
        accounts: vec![
            AccountMeta::new(context.pubkey(), true),
            AccountMeta::new_readonly(owner.kp.pubkey(), true),
            AccountMeta::new_readonly(w.core, false),
            AccountMeta::new_readonly(w.dex, false),
        ],
        data: vec![0],
    };
    w.send(ix, &[&owner.kp, &context]).unwrap();
    let context = context.pubkey();
    w.send(ix_set_portfolio_matcher(w.core, owner.pfl, owner.kp.pubkey(), Some(context)), &[&owner.kp]).unwrap();
    Amm { program, context, owner }
}

/// The owner of the book leaves one plain order in it, in its first place.
pub(crate) fn rest(w: &mut World, book: &Amm, mkt: Address, buys: bool, units: u64, price: u64) {
    rest_at(w, book, 0, mkt, buys, units, price)
}

/// The same in another of its eight places.
pub(crate) fn rest_at(w: &mut World, book: &Amm, place: u8, mkt: Address, buys: bool, units: u64, price: u64) {
    rest_until(w, book, place, mkt, buys, units, price, 0)
}

/// The same with an end: a time in Unix seconds, 0 for none.
#[allow(clippy::too_many_arguments)]
pub(crate) fn rest_until(
    w: &mut World,
    book: &Amm,
    place: u8,
    mkt: Address,
    buys: bool,
    units: u64,
    price: u64,
    expiry: u64,
) {
    place_order(w, book, place, 0, mkt, buys, units, price, expiry)
}

/// The same with flags: 2 is "all or nothing", 4 "only reduce".
#[allow(clippy::too_many_arguments)]
pub(crate) fn place_order(
    w: &mut World,
    book: &Amm,
    place: u8,
    flags: u8,
    mkt: Address,
    buys: bool,
    units: u64,
    price: u64,
    expiry: u64,
) {
    let mut data = vec![1, place, 0, buys as u8, flags, 0xFF];
    for word in [w.of_market(mkt, "marketId"), price, 0, units, expiry, 0] {
        data.extend(word.to_le_bytes());
    }
    let owner = book.owner.kp.pubkey();
    let accounts = vec![AccountMeta::new(book.context, false), AccountMeta::new_readonly(owner, true)];
    w.send(Instruction { program_id: book.program, accounts, data }, &[&book.owner.kp]).unwrap();
}

/// What the taker asks for in one market. The price is no worse than `limit`.
#[derive(Clone, Copy)]
pub(crate) struct Ask {
    pub mkt: Address,
    pub buys: bool,
    pub units: u64,
    pub limit: u64,
    pub only_reduces: bool,
}

pub(crate) fn buy(mkt: Address, units: u64) -> Ask {
    Ask { mkt, buys: true, units, limit: 10 * PRICE, only_reduces: false }
}

pub(crate) fn sell(mkt: Address, units: u64) -> Ask {
    Ask { buys: false, limit: 1, ..buy(mkt, units) }
}

/// Op 23. All markets that are traded or that one of the two holds are passed, in ascending number.
pub(crate) fn fill_ix(w: &World, amm: &Amm, taker: &Owner, asks: &[Ask]) -> Instruction {
    let mut accounts = vec![
        AccountMeta::new_readonly(w.dex, false),
        AccountMeta::new(taker.pfl, false),
        AccountMeta::new_readonly(taker.kp.pubkey(), true),
        AccountMeta::new(amm.owner.pfl, false),
        AccountMeta::new_readonly(amm.program, false),
        AccountMeta::new(amm.context, false),
        AccountMeta::new_readonly("Sysvar1nstructions1111111111111111111111111".parse().unwrap(), false),
    ];
    let theirs = [w.markets_of(taker.pfl), w.markets_of(amm.owner.pfl)].concat();
    let ask = |m: &Address| asks.iter().find(|a| a.mkt == *m);
    let markets: Vec<Address> =
        w.markets.iter().copied().filter(|m| theirs.contains(m) || ask(m).is_some()).collect();
    let mut data = vec![23];
    for m in &markets {
        let a = ask(m).copied().unwrap_or(Ask { limit: 0, ..sell(*m, 0) });
        data.extend([a.only_reduces as u8, a.buys as u8]);
        data.extend(a.units.to_le_bytes());
        data.extend(a.limit.to_le_bytes());
    }
    accounts.extend(markets.iter().map(|m| AccountMeta::new(*m, false)));
    w.ix(data, accounts)
}

pub(crate) fn fill(w: &mut World, amm: &Amm, taker: &Owner, asks: &[Ask]) -> Sent {
    note_marks(w, amm);
    let ix = fill_ix(w, amm, taker, asks);
    w.send(ix, &[&taker.kp])
}
