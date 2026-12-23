//! Insurance Op 1 (`Deposit`) on the certified ELF: accounts, receipt size, padded data and the smallest mint.
//!
//! In each test the control is a deposit with only that one thing right, and a refused deposit changes no account.
use super::*;

/// `IErr.progMismatch`.
const PROG_MISMATCH: &str = "Custom(500)";
/// `PErr.invalidParams`.
const INVALID_PARAMS: &str = "Custom(103)";
/// `IErr.minSharesNotMet`.
const MIN_SHARES_NOT_MET: &str = "Custom(510)";
const INS_POOL_CORE: usize = 24;

pub(super) struct World {
    pub e: BoringEnv,
    pub ins: Address,
    pub pool: Address,
    pub mkt: Address,
    pub lp: Keypair,
    source: Address,
    pub receipt: Keypair,
}

impl World {
    fn new() -> World {
        World::with_delay(0)
    }

    /// A pool whose shares can leave `delay` slots after they are requested.
    pub fn with_delay(delay: u64) -> World {
        let load = |name: &str| {
            std::fs::read(repo_root().join("build").join(name))
                .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
        };
        let mut e = BoringEnv::new(&load("percolator.so"));
        let ins = Keypair::new().pubkey();
        e.svm.add_program(ins, &load("insurance_module.so")).expect("insurance_module ELF load failed");
        let (mkt, pool) = e.create_market_with_ins_module_delay(
            ins, 0, delay, 100 * POS_SCALE, 10, 1000, 500, 100, 0, 400, None,
        );
        let lp = Keypair::new();
        e.svm.airdrop(&lp.pubkey(), 1_000_000_000).unwrap();
        let source = create_tok_acc(&mut e.svm, &e.mint, &lp.pubkey(), 100 * POS_SCALE);
        let receipt = create_prog_acc_kp(&mut e.svm, &ins, INS_REC_SIZE);
        World { e, ins, pool, mkt, lp, source, receipt }
    }

    pub fn deposit(&self) -> Instruction {
        self.deposit_of(POS_SCALE, 0)
    }

    fn deposit_of(&self, amount: u64, min_shares: u64) -> Instruction {
        let mut ix = ix_ins_deposit_min_shares(
            self.ins, self.pool, self.receipt.pubkey(), self.lp.pubkey(), self.e.dex, self.mkt, self.source,
            self.e.mint, self.e.dex_vault, TOKEN_PROGRAM_ID, self.e.prog_id, amount, min_shares,
        );
        ix.accounts[1].is_signer = true;
        ix
    }

    pub fn shares(&self) -> u64 {
        read_u64(&self.e.svm, &self.receipt.pubkey(), INS_REC_SHARES)
    }

    pub fn accounts(&self) -> Vec<Account> {
        [self.pool, self.receipt.pubkey(), self.mkt, self.e.dex, self.source, self.e.dex_vault]
            .iter().map(|a| self.e.svm.get_account(a).expect("account")).collect()
    }

    fn refused(&mut self, ix: Instruction, code: &str, label: &str) {
        let before = self.accounts();
        self.e.svm.expire_blockhash();
        let tx = Transaction::new(
            &[&self.e.payer, &self.receipt, &self.lp], Message::new(&[ix], Some(&self.e.payer.pubkey())),
            self.e.svm.latest_blockhash(),
        );
        let err = self.e.svm.send_transaction(tx).expect_err(label);
        assert_eq!(format!("{:?}", err.err), format!("InstructionError(0, {code})"), "{label}");
        assert_eq!(before, self.accounts(), "a refused deposit changed an account: {label}");
    }

    pub fn accepted(&mut self, ix: Instruction) {
        let shares = self.shares();
        send_ok(&mut self.e.svm, ix, &self.e.payer, &[&self.e.payer, &self.receipt, &self.lp]);
        assert!(self.shares() > shares);
    }
}

#[test]
fn deposit_takes_exactly_ten_accounts() {
    let mut w = World::new();
    let ten = w.deposit();
    assert_eq!(ten.accounts.len(), 10);
    for (extra, label) in [
        (AccountMeta::new_readonly(Keypair::new().pubkey(), false), "a new eleventh account"),
        (AccountMeta::new(w.pool, false), "the pool again"),
    ] {
        let mut eleven = ten.clone();
        eleven.accounts.push(extra);
        w.refused(eleven, "InvalidArgument", label);
    }
    let mut nine = ten.clone();
    nine.accounts.pop();
    w.refused(nine, "NotEnoughAccountKeys", "nine accounts");
    w.accepted(ten);
}

/// `InitPool` accepts any program as Core. A pool that names the insurance program, with a market that this program
/// owns, passes every other check, so the state is written directly.
#[test]
fn deposit_refuses_itself_as_core() {
    let mut w = World::new();
    let real = [w.pool, w.mkt].map(|a| (a, w.e.svm.get_account(&a).expect("account")));
    let mut pool = real[0].1.clone();
    pool.data[INS_POOL_CORE..INS_POOL_CORE + 32].copy_from_slice(w.ins.as_ref());
    let mut mkt = real[1].1.clone();
    mkt.owner = w.ins;
    w.e.svm.set_account(w.pool, pool).unwrap();
    w.e.svm.set_account(w.mkt, mkt).unwrap();
    let good = w.deposit();
    let mut own = good.clone();
    own.accounts[9] = AccountMeta::new_readonly(w.ins, false);
    w.refused(own, PROG_MISMATCH, "the insurance program as Core");
    for (address, account) in real {
        w.e.svm.set_account(address, account).unwrap();
    }
    w.accepted(good);
}

#[test]
fn deposit_refuses_an_oversized_receipt() {
    let mut w = World::new();
    let right = std::mem::replace(&mut w.receipt, Keypair::new());
    w.receipt = create_prog_acc_kp(&mut w.e.svm, &w.ins, PFL_SIZE);
    let ix = w.deposit();
    w.refused(ix, "InvalidAccountData", "a 976-byte receipt that signs");
    w.receipt = right;
    let ix = w.deposit();
    w.accepted(ix);
}

/// Bytes after the seventeenth are ignored, and they do not switch off the minimum.
#[test]
fn deposit_keeps_the_minimum_with_padded_data() {
    let mut w = World::new();
    let minted = POS_SCALE - DEAD_INS_SHARES;
    for len in [18usize, 24, 40] {
        let mut low = w.deposit_of(POS_SCALE, minted + 1);
        low.data.resize(len, 0xff);
        w.refused(low, MIN_SHARES_NOT_MET, &format!("{len} bytes, one share too few"));
    }
    let mut ok = w.deposit_of(POS_SCALE, minted);
    ok.data.resize(40, 0xff);
    w.accepted(ok);
    assert_eq!(w.shares(), minted);
}

/// A deposit too small for one share is refused, even when the caller names no minimum.
#[test]
fn deposit_never_mints_zero_shares() {
    let mut w = World::new();
    let first = w.deposit_of(2_000, 0);
    w.accepted(first);
    // A donation to the market makes one share worth six units.
    let donate = ix_deposit_insurance(
        w.e.prog_id, w.e.dex, w.mkt, w.lp.pubkey(), w.source, w.e.mint, w.e.dex_vault, TOKEN_PROGRAM_ID, 10_000,
    );
    send_ok(&mut w.e.svm, donate, &w.e.payer, &[&w.e.payer, &w.lp]);
    let (small, enough) = (w.deposit_of(5, 0), w.deposit_of(6, 0));
    w.refused(small, INVALID_PARAMS, "five units for no share");
    let before = w.shares();
    w.accepted(enough);
    assert_eq!(w.shares(), before + 1);
}

/// System `Allocate` and `Assign` make a blank receipt without lamports in the same transaction as the deposit.
#[test]
fn deposit_needs_a_receipt_with_lamports() {
    let mut w = World::new();
    let funded = std::mem::replace(&mut w.receipt, Keypair::new());
    let mut allocate = 8u32.to_le_bytes().to_vec();
    allocate.extend_from_slice(&(INS_REC_SIZE as u64).to_le_bytes());
    let mut assign = 1u32.to_le_bytes().to_vec();
    assign.extend_from_slice(w.ins.as_ref());
    let mut ixs: Vec<Instruction> = [allocate, assign].iter().map(|data| {
        Instruction::new_with_bytes(SYSTEM_PROGRAM_ID, data, vec![AccountMeta::new(w.receipt.pubkey(), true)])
    }).collect();
    ixs.push(w.deposit());
    let watched = [w.pool, w.mkt, w.e.dex, w.source, w.e.dex_vault];
    let before = watched.map(|a| w.e.svm.get_account(&a));
    w.e.svm.expire_blockhash();
    let tx = Transaction::new(
        &[&w.e.payer, &w.receipt, &w.lp], Message::new(&ixs, Some(&w.e.payer.pubkey())),
        w.e.svm.latest_blockhash(),
    );
    let err = w.e.svm.send_transaction(tx).expect_err("a receipt without lamports");
    assert_eq!(format!("{:?}", err.err), "InstructionError(2, AccountNotRentExempt)");
    assert_eq!(before, watched.map(|a| w.e.svm.get_account(&a)), "a refused deposit changed an account");
    w.receipt = funded;
    let ix = w.deposit();
    w.accepted(ix);
}
