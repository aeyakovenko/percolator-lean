//! A reward of a DEX in a USDC-like token that takes its bids in wrapped SOL. SPL Token cannot burn wrapped SOL, so
//! `SettleEpoch` unwraps the bids to Solana's incinerator. (A project's own token is burned: `core_reward_tests`.)
use super::*;
use crate::core_reward_tests::Reward;
use crate::usdc_like_tests::usdc_like;
use crate::world::*;

const NATIVE_MINT: Address = Address::from_str_const("So11111111111111111111111111111111111111112");
const INCINERATOR: Address = Address::from_str_const("1nc1nerator11111111111111111111111111111111");
const BID: u64 = 10 * U;

fn rent(w: &World) -> u64 {
    w.svm.minimum_balance_for_rent_exemption(165)
}

/// A wrapped SOL account of `owner` with `amount` lamports on top of its rent.
fn sol_account(w: &mut World, owner: &Address, amount: u64) -> Address {
    let address = Keypair::new().pubkey();
    let mut data = make_spl_token_account(&NATIVE_MINT, owner, amount);
    data[109..113].copy_from_slice(&1u32.to_le_bytes());
    data[113..121].copy_from_slice(&rent(w).to_le_bytes());
    let lamports = rent(w) + amount;
    let account = Account { lamports, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 };
    w.svm.set_account(address, account).unwrap();
    address
}

/// The reward with wrapped SOL as bid token, set up, its epoch started and one bid of `BID` made.
fn bid_in_sol() -> Reward {
    let mut r = Reward::new_in(usdc_like());
    let mut data = make_spl_mint(9, 0, &INCINERATOR);
    data[0..36].fill(0);
    let mint = Account { lamports: 10_000_000, data, owner: TOKEN_PROGRAM_ID, executable: false, rent_epoch: 0 };
    r.w.svm.set_account(NATIVE_MINT, mint).unwrap();
    let (authority, bidder) = (r.ix(0).accounts[4].pubkey, r.bidder.pubkey());
    r.target = NATIVE_MINT;
    r.escrow = sol_account(&mut r.w, &authority, 0);
    r.source = sol_account(&mut r.w, &bidder, 100 * U);
    r.burn_to = INCINERATOR;
    for op in [0, 5, 1, 2] {
        r.step(op);
    }
    assert_eq!(token_amount(&r.w.svm, &r.escrow), BID);
    assert_eq!(lamports(&r.w, r.escrow), rent(&r.w) + BID);
    r
}

fn lamports(w: &World, account: Address) -> u64 {
    w.svm.get_account(&account).map_or(0, |a| a.lamports)
}

/// The SOL of the bid has left the escrow for the incinerator, and the bidder gets the fees.
fn settled(mut r: Reward) {
    let fee = token_amount(&r.w.svm, &r.quote);
    assert_eq!((token_amount(&r.w.svm, &r.escrow), lamports(&r.w, r.escrow)), (0, rent(&r.w)));
    assert_eq!(lamports(&r.w, INCINERATOR), BID);
    r.step(4);
    let paid = fee * BID / (BID + fee);
    assert!(paid > 0);
    assert_eq!(token_amount(&r.w.svm, &r.paid), paid);
    r.w.check();
}

#[test]
fn an_epoch_with_bids_in_sol() {
    let mut r = bid_in_sol();
    r.step(3);
    settled(r);
}

/// The bids go nowhere else.
#[test]
fn another_destination_is_refused() {
    let mut r = bid_in_sol();
    r.w.wait(32);
    r.burn_to = Keypair::new().pubkey();
    let error = r.send(3).expect_err("not the incinerator");
    assert!(error.contains("Custom("), "{error}");
    assert_eq!(token_amount(&r.w.svm, &r.escrow), BID);
    r.burn_to = INCINERATOR;
    r.send(3).unwrap();
    settled(r);
}
