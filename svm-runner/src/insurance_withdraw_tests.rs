//! Insurance Op 2 and Op 8 (`Withdraw`) with the real Core on the real virtual machine: both kinds of pool, with a
//! waiting time and without, what is refused, and money that is lent out at the moment.
use super::*;
use crate::new_market::{ix_new_market, Terms};
use crate::world::{elf, number, size, World, PRICE, U};

const WAIT: u64 = 1_000;
const MIN_PAYOUT_NOT_MET: &str = "Custom(515)";

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Insurance,
    Buffer,
}

impl Kind {
    fn cash(self) -> &'static str {
        if self == Kind::Insurance { "insurance" } else { "buffer" }
    }
    /// The operation for an insurance pool, or the one for a buffer pool.
    fn op(self, insurance: u8, buffer: u8) -> u8 {
        if self == Kind::Insurance { insurance } else { buffer }
    }
}

struct Pool {
    w: World,
    ins: Address,
    kind: Kind,
    mkt: Address,
    pool: Address,
    holder: Keypair,
    tok: Address,
    receipt: Address,
}

impl Pool {
    /// A market whose money of this kind belongs to a pool with this waiting time. The holder and somebody else pay in
    /// 100 each. The market may lend all of its insurance.
    fn new(kind: Kind, wait: u64) -> Pool {
        let mut w = World::new();
        let ins = Address::new_unique();
        w.svm.add_program(ins, &elf("insurance_module.so")).unwrap();
        let key = create_prog_acc_kp(&mut w.svm, &w.core, size("Market"));
        let (mkt, tag) = (key.pubkey(), if kind == Kind::Insurance { b"insp" } else { b"bufp" });
        let seeds: [&[u8]; 4] = [tag, mkt.as_ref(), &0u64.to_le_bytes(), &wait.to_le_bytes()];
        let pool = Address::find_program_address(&seeds, &ins).0;
        let mut terms = Terms { max_front_bps: 10_000, ..w.terms() };
        if kind == Kind::Insurance { terms.insurance_auth = pool } else { terms.buffer_auth = pool }
        w.send(ix_new_market(w.core, w.dex, mkt, w.mint, w.admin.pubkey(), &terms), &[&key]).unwrap();
        w.markets.push(mkt);
        w.wait(1);
        w.price(mkt, PRICE);
        let holder = Keypair::new();
        w.svm.airdrop(&holder.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut w.svm, &w.mint, &holder.pubkey(), 100 * U);
        let mut p = Pool { w, ins, kind, mkt, pool, holder, tok, receipt: Address::default() };
        let data = [&[kind.op(0, 7)][..], &0u64.to_le_bytes(), &wait.to_le_bytes()].concat();
        let init = Instruction { program_id: ins, data, accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(p.w.payer.pubkey(), true),
            AccountMeta::new_readonly(mkt, false),
            AccountMeta::new_readonly(p.w.dex, false),
            AccountMeta::new_readonly(p.w.mint, false),
            AccountMeta::new_readonly(p.w.core, false),
            AccountMeta::new_readonly(SYSTEM_PROGRAM_ID, false),
        ] };
        p.w.send(init, &[]).unwrap();
        let other = Keypair::new();
        let theirs = create_tok_acc(&mut p.w.svm, &p.w.mint, &other.pubkey(), 100 * U);
        p.deposit(&other, theirs);
        p.receipt = p.deposit(&p.holder.insecure_clone(), tok);
        p
    }

    fn deposit(&mut self, who: &Keypair, from: Address) -> Address {
        let receipt = create_prog_acc_kp(&mut self.w.svm, &self.ins, INS_REC_SIZE);
        let ix = ix_ins_deposit_signed(self.ins, self.pool, receipt.pubkey(), who.pubkey(), self.w.dex, self.mkt, from,
            self.w.mint, self.w.vault, TOKEN_PROGRAM_ID, self.w.core, 100 * U);
        self.w.send(ix, &[&receipt, who]).unwrap();
        receipt.pubkey()
    }

    fn word(&self, account: Address, at: usize) -> u64 {
        u64::from_le_bytes(self.w.data(account)[at..at + 8].try_into().unwrap())
    }
    fn shares(&self) -> u64 {
        self.word(self.receipt, INS_REC_SHARES)
    }
    fn cash(&self) -> u64 {
        self.w.of_market(self.mkt, self.kind.cash())
    }
    /// What these shares are worth in cash now.
    fn part(&self, shares: u64) -> u64 {
        (shares as u128 * self.cash() as u128 / self.word(self.pool, INS_POOL_TOTAL_SHARES) as u128) as u64
    }

    fn withdraw(&self, shares: u64, least: u64) -> Instruction {
        let mut ix = ix_ins_withdraw(self.ins, self.pool, self.receipt, self.holder.pubkey(), self.w.dex, self.mkt,
            self.tok, self.w.mint, self.w.vault, TOKEN_PROGRAM_ID, self.w.core, shares);
        ix.accounts[3].is_writable = false;
        ix.data[0] = self.kind.op(2, 8);
        ix.data.extend(least.to_le_bytes());
        ix
    }

    fn request(&mut self, shares: u64) {
        let ix = ix_ins_request_withdraw(self.ins, self.pool, self.receipt, self.holder.pubkey(), self.mkt, shares);
        self.w.send(ix, &[&self.holder.insecure_clone()]).unwrap();
    }

    /// These instructions work, and exactly `paid` arrives, from the cash of the market. Returns the compute units.
    fn paid(&mut self, before: &[Instruction], shares: u64, paid: u64) -> u64 {
        let (held, total) = (self.shares(), self.word(self.pool, INS_POOL_TOTAL_SHARES));
        let (had, vault) = (token_amount(&self.w.svm, &self.tok), token_amount(&self.w.svm, &self.w.vault));
        let ixs = [before, &[self.withdraw(shares, paid)]].concat();
        let (units, _) = self.w.send_all(&ixs, &[&self.holder.insecure_clone()]).unwrap();
        assert_eq!(token_amount(&self.w.svm, &self.tok), had + paid);
        assert_eq!(token_amount(&self.w.svm, &self.w.vault), vault - paid);
        assert_eq!((self.shares(), self.word(self.pool, INS_POOL_TOTAL_SHARES)), (held - shares, total - shares));
        self.w.check();
        units
    }

    /// Refused with this error, and no account is different.
    fn refused(&mut self, ix: Instruction, signer: &Keypair, code: &str, why: &str) {
        let state = |p: &Pool| ix.accounts.iter().map(|a| p.w.svm.get_account(&a.pubkey)).collect::<Vec<_>>();
        let before = state(self);
        let error = self.w.send(ix.clone(), &[signer]).expect_err(why);
        assert!(error.contains(code), "{why}: {error}");
        assert_eq!(state(self), before, "{why}");
    }
}

/// In two parts, everything comes back but the locked first shares, and then the receipt can be closed.
#[test]
fn everybody_is_paid_their_part() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        for wait in [0, WAIT] {
            let mut p = Pool::new(kind, wait);
            let all = p.shares();
            if wait != 0 {
                p.request(all);
                p.w.wait(wait);
            }
            let (some, cash) = (all / 3, p.cash());
            let first = p.part(some);
            let units = p.paid(&[], some, first);
            assert_eq!(p.cash(), cash - first);
            let rest = p.part(all - some);
            p.paid(&[], all - some, rest);
            assert_eq!(p.cash(), cash - first - rest);
            assert!(first + rest <= 100 * U && first + rest >= 100 * U - 2, "{} came back", first + rest);
            assert_eq!([INS_REC_PENDING, INS_REC_UNLOCK, INS_REC_EXIT_CAP].map(|at| p.word(p.receipt, at)), [0; 3]);
            let holder = p.holder.insecure_clone();
            p.w.send(ix_ins_close_receipt(p.ins, p.receipt, holder.pubkey()), &[&holder]).unwrap();
            println!("withdraw, op {}, waiting time {wait}: {units} compute units", p.kind.op(2, 8));
        }
    }
}

#[test]
fn what_is_refused() {
    for kind in [Kind::Insurance, Kind::Buffer] {
        let mut p = Pool::new(kind, WAIT);
        let (holder, all) = (p.holder.insecure_clone(), p.shares());
        let worth = p.part(all);
        p.refused(p.withdraw(all, worth), &holder, "Custom(", "nothing was requested");
        p.request(all - 1);
        let limit = p.word(p.receipt, INS_REC_EXIT_CAP);
        p.w.wait(WAIT - 1);
        p.refused(p.withdraw(all - 1, limit), &holder, "Custom(", "one slot too early");
        p.w.wait(1);
        p.refused(p.withdraw(all, limit), &holder, "Custom(", "one share more than requested");
        p.refused(p.withdraw(0, 1), &holder, "Custom(", "no shares");
        p.refused(p.withdraw(all - 1, 0), &holder, "Custom(", "no least amount is named");
        p.refused(p.withdraw(all - 1, limit + 1), &holder, MIN_PAYOUT_NOT_MET, "less than the least");
        let mut wrong = p.withdraw(all - 1, limit);
        wrong.data[0] = kind.op(8, 2);
        p.refused(wrong, &holder, "InvalidSeeds", "the operation of the other kind");
        let mut short = p.withdraw(all - 1, limit);
        short.data.truncate(9);
        p.refused(short, &holder, "InvalidInstructionData", "the least amount is missing");
        let mut more = p.withdraw(all - 1, limit);
        more.accounts.push(AccountMeta::new_readonly(p.w.mint, false));
        p.refused(more, &holder, "", "one account too many");
        let stranger = Keypair::new();
        let mut theirs = p.withdraw(all - 1, limit);
        theirs.accounts[2].pubkey = stranger.pubkey();
        p.refused(theirs, &stranger, "Custom(", "somebody else");
        let mut unsigned = p.withdraw(all - 1, limit);
        unsigned.accounts[2].is_signer = false;
        let error = p.w.send(unsigned, &[]).expect_err("the owner did not sign");
        assert!(error.contains("MissingRequiredSignature"), "{error}");
        let other = p.w.market();
        let mut elsewhere = p.withdraw(all - 1, limit);
        elsewhere.accounts[4].pubkey = other;
        p.refused(elsewhere, &holder, "InvalidSeeds", "another market");
        p.paid(&[], all - 1, limit);
    }
}

/// Profits are paid out of the insurance until the losers are settled. Whoever names a least amount is refused in the
/// meantime. Settling the loser and withdrawing fit in one transaction, and then everything is paid.
#[test]
fn lent_money_comes_back() {
    let mut p = Pool::new(Kind::Insurance, WAIT);
    let (long, short) = (p.w.owner(200 * U), p.w.owner(200 * U));
    let mkt = p.mkt;
    p.w.trade(mkt, &long, &short, 10 * U).unwrap();
    let all = p.shares();
    let full = p.part(all);
    p.request(all);
    p.w.wait(WAIT);
    p.w.price(mkt, PRICE + PRICE * 75 / 10_000);
    p.w.refresh(long.pfl);
    let lent = number(&p.w.data(mkt), 0, "Market", "insFronted");
    assert!(lent > 0, "nothing is lent");
    let holder = p.holder.insecure_clone();
    p.refused(p.withdraw(all, full), &holder, MIN_PAYOUT_NOT_MET, "part of the money is lent");
    let settle = p.w.whole_portfolio_ix(vec![10], short.pfl);
    p.paid(&[settle], all, full);
    assert_eq!(p.w.of_market(mkt, "insFronted"), 0);
}
