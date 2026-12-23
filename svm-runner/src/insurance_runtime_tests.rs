//! The insurance program on the real virtual machine: SOL at the address of a pool, a receipt that is closed and used
//! again in one transaction, and accounts of a wrong length.
use super::insurance_deposit_tests::World;
use super::*;

/// Sends all in one transaction. The payer, the receipt and its owner sign.
fn send(w: &mut World, ixs: &[Instruction]) -> Result<(), String> {
    w.e.svm.expire_blockhash();
    let message = Message::new(ixs, Some(&w.e.payer.pubkey()));
    let needed = &message.account_keys[..message.header.num_required_signatures as usize];
    let signers: Vec<&Keypair> =
        [&w.e.payer, &w.receipt, &w.lp].into_iter().filter(|k| needed.contains(&k.pubkey())).collect();
    let tx = Transaction::new(&signers, message.clone(), w.e.svm.latest_blockhash());
    w.e.svm.send_transaction(tx).map(|_| ()).map_err(|e| format!("{:?}", e.err))
}

fn sol(from: Address, to: Address, lamports: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &lamports.to_le_bytes()].concat();
    let accounts = vec![AccountMeta::new(from, true), AccountMeta::new(to, false)];
    Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, &data, accounts)
}

/// Anybody can send SOL to the address of a pool before the pool is there. That does not stop it.
#[test]
fn sol_waits_at_the_address_of_the_pool() {
    const RENT: u64 = 2_500_000;
    let mut w = World::with_delay(0);
    let (admin, payer) = (w.e.admin.insecure_clone(), w.e.payer.pubkey());
    for there in [890_880, 2 * RENT] {
        let mkt = create_prog_acc(&mut w.e.svm, &w.e.prog_id, MKT_SIZE);
        let (pool, bump) = derive_ins_pool(&w.ins, &mkt, 0);
        let create = ix_create_market_full_ins(w.e.prog_id, w.e.dex, mkt, w.e.mint, w.e.oracle.pubkey(), admin.pubkey(),
            100 * POS_SCALE, 1000, 500, 100, 0, 50, 1_000_000 * POS_SCALE, 10, 50, 1, None, 0, None, Some(pool));
        send_ok(&mut w.e.svm, create, &w.e.payer, &[&w.e.payer, &admin]);
        let init = ix_ins_init_pool(w.ins, pool, payer, mkt, w.e.dex, w.e.mint, w.e.prog_id, bump, 0, RENT);
        send(&mut w, &[sol(payer, pool, there)]).unwrap();
        send(&mut w, &[init.clone()]).unwrap();
        let made = w.e.svm.get_account(&pool).unwrap();
        assert_eq!((made.owner, made.data.len(), made.lamports), (w.ins, INS_POOL_SIZE, there.max(RENT)));
        send(&mut w, &[init]).expect_err("the pool is there already");
        assert_eq!(w.e.svm.get_account(&pool).unwrap(), made);
    }
}

/// A receipt is closed and gets SOL again. A deposit into it in the same transaction is refused, and nothing of the
/// receipt is left afterwards.
#[test]
fn a_closed_receipt_is_not_used_again() {
    let mut w = World::with_delay(0);
    let (payer, receipt, owner) = (w.e.payer.pubkey(), w.receipt.pubkey(), w.lp.pubkey());
    let deposit = w.deposit();
    w.accepted(deposit.clone());
    let tok = create_tok_acc(&mut w.e.svm, &w.e.mint, &owner, 0);
    let withdraw = ix_ins_withdraw(w.ins, w.pool, receipt, owner, w.e.dex, w.mkt, tok, w.e.mint, w.e.dex_vault,
        TOKEN_PROGRAM_ID, w.e.prog_id, w.shares());
    send(&mut w, &[withdraw]).unwrap();
    let close = ix_ins_close_receipt(w.ins, receipt, owner);
    let refill = sol(payer, receipt, 10_000_000);
    let error = send(&mut w, &[close.clone(), refill.clone(), deposit]).expect_err("it is closed");
    assert!(error.contains("InstructionError(2, "), "only the last one is refused: {error}");
    send(&mut w, &[close, refill]).unwrap();
    let left = w.e.svm.get_account(&receipt).unwrap();
    assert_eq!((left.lamports, left.data.len(), left.owner), (10_000_000, 0, SYSTEM_PROGRAM_ID));
}

/// The pool or the receipt is too short, with the right bytes as far as it goes. The program says no; it does not
/// crash. (#235) Nobody can make a pool that is too long: the program creates it. For a receipt see
/// `deposit_refuses_an_oversized_receipt`.
#[test]
fn accounts_of_a_wrong_length() {
    let mut w = World::with_delay(50);
    let deposit = w.deposit();
    w.accepted(deposit.clone());
    let (receipt, owner, shares) = (w.receipt.pubkey(), w.lp.pubkey(), w.shares());
    let tok = create_tok_acc(&mut w.e.svm, &w.e.mint, &owner, 0);
    let request = ix_ins_request_withdraw(w.ins, w.pool, receipt, owner, w.mkt, shares);
    send(&mut w, &[request.clone()]).unwrap();
    let all = [
        deposit,
        ix_ins_withdraw(w.ins, w.pool, receipt, owner, w.e.dex, w.mkt, tok, w.e.mint, w.e.dex_vault, TOKEN_PROGRAM_ID,
            w.e.prog_id, shares),
        ix_ins_close_receipt(w.ins, receipt, owner),
        request,
        ix_ins_cancel_withdraw(w.ins, receipt, owner),
        ix_ins_forfeit(w.ins, w.pool, receipt, owner, w.mkt),
    ];
    for ix in all {
        for account in [w.pool, receipt] {
            if !ix.accounts.iter().any(|a| a.pubkey == account) {
                continue;
            }
            let right = w.e.svm.get_account(&account).unwrap();
            for length in [0, 1, 7, 8, right.data.len() - 1] {
                let mut wrong = right.clone();
                wrong.data.resize(length, 0);
                w.e.svm.set_account(account, wrong).unwrap();
                let error = send(&mut w, &[ix.clone()]).expect_err(&format!("Op {}, {length} bytes", ix.data[0]));
                assert!(error.contains("InvalidAccountData"), "Op {}, {length} bytes: {error}", ix.data[0]);
            }
            w.e.svm.set_account(account, right).unwrap();
        }
    }
}
