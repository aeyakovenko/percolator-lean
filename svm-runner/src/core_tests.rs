//! Core on the real virtual machine, without the vault and without the oracle AMM: two owners, or one owner and a
//! PropAmm. The promises cover the operations; these are twelve stories that a trader would tell.
//!
//! Fields are read by their names in `RECORDS`, so there is no second table of offsets.
use super::*;

/// One contract, and one dollar.
const U: u64 = POS_SCALE;
/// Every market here: price $100, 10% initial and 5% maintenance margin, 0.5% liquidation fee, no trade fee, and
/// 0.8% for one price update.
const PRICE: u64 = 100 * U;
const MAX_MOVE_BPS: u64 = 80;
const MAX_STALENESS: u64 = 50;

const OPEN: u8 = 0;
const CLOSE: u8 = 1;
const ACTIVE: u64 = 0;
const WINDING_DOWN: u64 = 1;

// ---- records ----

/// Where the records of Core are written down, and what a position is called there.
const RECORDS: &str = "Percolator/Core/Records.lean";
const POSITION: &str = "Leg";

/// Where a field lies in its record, and how many bytes it has.
fn field(record: &str, name: &str) -> (usize, usize) {
    let found = fields(record).find(|(n, _, _)| n == name);
    found.map(|(_, at, size)| (at, size)).unwrap_or_else(|| panic!("{record}.{name}"))
}

/// The fields of a record: `| name : type @ offset`.
fn fields(record: &str) -> impl Iterator<Item = (String, usize, usize)> {
    static TEXT: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let text = TEXT.get_or_init(|| std::fs::read_to_string(repo_root().join(RECORDS)).unwrap());
    let start = text.find(&format!("svm_struct {record} ")).unwrap_or_else(|| panic!("no record {record}"));
    text[start..].lines().skip(1).map_while(|line| line.trim().strip_prefix("| ")).map(|line| {
        let words: Vec<&str> = line.split_whitespace().collect();
        let size = match words[2] {
            "u8" => 1,
            "u16" => 2,
            "u32" => 4,
            "u64" => 8,
            "pubkey" => 32,
            other => panic!("type {other}"),
        };
        (words[0].to_string(), words[4].parse().unwrap(), size)
    })
}

fn size(record: &str) -> usize {
    fields(record).map(|(_, at, size)| at + size).max().unwrap()
}

fn number(data: &[u8], base: usize, record: &str, name: &str) -> u64 {
    let (at, size) = field(record, name);
    let mut word = [0; 8];
    word[..size].copy_from_slice(&data[base + at..base + at + size]);
    u64::from_le_bytes(word)
}

// ---- the world ----

struct Owner {
    kp: Keypair,
    tok: Address,
    pfl: Address,
}

/// One DEX with its markets and portfolios.
struct World {
    svm: LiteSVM,
    core: Address,
    payer: Keypair,
    /// Creates the DEX and signs every price.
    admin: Keypair,
    mint: Address,
    dex: Address,
    vault: Address,
    slot: u64,
    markets: Vec<Address>,
    portfolios: Vec<Address>,
}

/// Compute units and bytes of a transaction, or its error.
type Sent = Result<(u64, usize), String>;

fn elf(name: &str) -> Vec<u8> {
    std::fs::read(repo_root().join("build").join(name))
        .unwrap_or_else(|e| panic!("build/{name} missing ({e}), run ./scripts/build-and-test.sh first"))
}

impl World {
    fn new() -> Self {
        let mut svm = mainnet_svm();
        let core = Address::new_unique();
        svm.add_program(core, &elf("percolator.so")).unwrap();
        set_slot(&mut svm, 100);
        let (payer, admin) = (Keypair::new(), Keypair::new());
        svm.airdrop(&payer.pubkey(), 100_000_000_000).unwrap();
        svm.airdrop(&admin.pubkey(), 100_000_000_000).unwrap();
        let mint = Address::new_unique();
        let data = make_spl_mint(6, 100_000_000 * U, &admin.pubkey());
        let owner = TOKEN_PROGRAM_ID;
        svm.set_account(mint, Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 }).unwrap();
        let (dex, vault) = (mint, mint); // replaced by `new_dex`
        let mut w =
            World { svm, core, payer, admin, mint, dex, vault, slot: 100, markets: vec![], portfolios: vec![] };
        w.new_dex();
        w
    }

    /// From here on everything happens in a new, empty DEX.
    fn new_dex(&mut self) {
        self.dex = create_prog_acc(&mut self.svm, &self.core, DEX_SIZE);
        let (vault, bump) = derive_dex_vault(&self.core, &self.dex);
        self.vault = vault;
        let ix = ix_init_dex(self.core, self.dex, self.admin.pubkey(), self.mint, vault, TOKEN_PROGRAM_ID,
            SYSTEM_PROGRAM_ID, bump, 6, 0, SPL_TOKEN_RENT_MIN);
        let admin = self.admin.insecure_clone();
        self.send(ix, &[&admin]).unwrap();
        self.markets.clear();
        self.portfolios.clear();
    }

    fn market(&mut self) -> Address {
        let mkt = create_prog_acc(&mut self.svm, &self.core, size("Market"));
        let admin = self.admin.insecure_clone();
        let ix = ix_create_market_full_buf(self.core, self.dex, mkt, self.mint, admin.pubkey(), admin.pubkey(), PRICE,
            1000, 500, 50, 0, MAX_MOVE_BPS, 1_000_000 * U, 10, MAX_STALENESS, 1, None, 0, None, None, None);
        self.send(ix, &[&admin]).unwrap();
        self.markets.push(mkt);
        mkt
    }

    /// An owner whose portfolio holds `money`.
    fn owner(&mut self, money: u64) -> Owner {
        let kp = Keypair::new();
        self.svm.airdrop(&kp.pubkey(), 1_000_000_000).unwrap();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), money);
        let pfl = create_prog_acc(&mut self.svm, &self.core, size("Portfolio") + MAX_LEGS * size(POSITION));
        self.send(ix_init_portfolio(self.core, self.dex, pfl, kp.pubkey()), &[&kp]).unwrap();
        let ix = ix_deposit_collateral(self.core, self.dex, pfl, kp.pubkey(), tok, self.mint, self.vault,
            TOKEN_PROGRAM_ID, money);
        self.send(ix, &[&kp]).unwrap();
        self.portfolios.push(pfl);
        Owner { kp, tok, pfl }
    }

    fn send(&mut self, ix: Instruction, signers: &[&Keypair]) -> Sent {
        self.svm.expire_blockhash();
        let mut all = vec![&self.payer];
        all.extend_from_slice(signers);
        let message = Message::new(&[ix], Some(&self.payer.pubkey()));
        let tx = Transaction::new(&all, message, self.svm.latest_blockhash());
        let bytes = legacy_tx_wire_bytes(&tx);
        let sent = self.svm.send_transaction(tx);
        sent.map(|done| (done.compute_units_consumed, bytes)).map_err(|e| format!("{:?}", e.err))
    }

    /// The program itself refuses: an error of its own or a missing signature, no crash and no lack of units.
    fn refused(&mut self, ix: Instruction, signers: &[&Keypair], why: &str) {
        let error = self.send(ix, signers).expect_err(why);
        let known = ["Custom(", "MissingRequiredSignature", "InvalidAccountOwner", "IllegalOwner",
            "InvalidAccountData", "NotEnoughAccountKeys"];
        assert!(known.iter().any(|k| error.contains(k)), "{why}: {error}");
    }

    // ---- reading ----

    fn data(&self, account: Address) -> Vec<u8> {
        self.svm.get_account(&account).unwrap().data
    }

    fn of_market(&self, mkt: Address, name: &str) -> u64 {
        number(&self.data(mkt), 0, "Market", name)
    }

    fn of_portfolio(&self, pfl: Address, name: &str) -> u64 {
        number(&self.data(pfl), 0, "Portfolio", name)
    }

    /// The bytes of the portfolio's position in this market.
    fn position(&self, pfl: Address, mkt: Address) -> Option<Vec<u8>> {
        let data = self.data(pfl);
        let (at, bytes) = field(POSITION, "market");
        data[size("Portfolio")..].chunks(size(POSITION)).find(|p| {
            number(p, 0, POSITION, "active") != 0 && p[at..at + bytes] == *mkt.as_ref()
        }).map(|p| p.to_vec())
    }

    /// Contracts in the position, before cuts of its side.
    fn units(&self, o: &Owner, mkt: Address) -> u64 {
        self.position(o.pfl, mkt).map_or(0, |p| number(&p, 0, POSITION, "rawBasis"))
    }

    fn open_markets(&self, pfl: Address) -> Vec<Address> {
        self.markets.iter().copied().filter(|m| self.position(pfl, *m).is_some()).collect()
    }

    /// Free and locked money.
    fn money(&self, o: &Owner) -> u64 {
        self.of_portfolio(o.pfl, "capital") + self.of_portfolio(o.pfl, "totalLockedMm")
    }

    /// The vault holds exactly what the portfolios and markets say, and open markets have as many longs as shorts.
    fn check(&self) {
        let portfolios: u64 = self.portfolios.iter()
            .map(|p| self.of_portfolio(*p, "capital") + self.of_portfolio(*p, "totalLockedMm")).sum();
        let markets: u64 = self.markets.iter().map(|m| {
            ["realizedPool", "insurance", "rewardAccrued", "buffer"].iter().map(|n| self.of_market(*m, n)).sum::<u64>()
        }).sum();
        assert_eq!(token_amount(&self.svm, &self.vault), portfolios + markets, "the money in the vault");
        for m in &self.markets {
            if self.of_market(*m, "status") == ACTIVE {
                assert_eq!(self.of_market(*m, "oiLong"), self.of_market(*m, "oiShort"), "as many longs as shorts");
            }
        }
    }

    // ---- acting ----

    /// `ix`, with the markets of all other open positions of these portfolios behind its accounts.
    fn with_markets(&self, ix: Instruction, mkt: Option<Address>, portfolios: &[Address]) -> Instruction {
        let mut others: Vec<Address> = vec![];
        for m in portfolios.iter().flat_map(|p| self.open_markets(*p)) {
            if Some(m) != mkt && !others.contains(&m) {
                others.push(m);
            }
        }
        with_trailing_markets(ix, &others)
    }

    fn trade_ix(&self, mode: u8, mkt: Address, long: &Owner, short: &Owner, units: u64) -> Instruction {
        let ix = ix_trade(self.core, self.dex, mkt, long.pfl, long.kp.pubkey(), short.pfl, short.kp.pubkey(), mode,
            units);
        self.with_markets(ix, Some(mkt), &[long.pfl, short.pfl])
    }

    /// Two owners trade at the mark.
    fn trade(&mut self, mode: u8, mkt: Address, long: &Owner, short: &Owner, units: u64) -> Sent {
        let ix = self.trade_ix(mode, mkt, long, short, units);
        self.send(ix, &[&long.kp, &short.kp])
    }

    fn withdraw(&mut self, o: &Owner, amount: u64) -> Sent {
        let ix = ix_withdraw_collateral(self.core, self.dex, o.pfl, o.kp.pubkey(), o.tok, self.mint, self.vault,
            TOKEN_PROGRAM_ID, amount);
        let ix = self.with_markets(ix, None, &[o.pfl]);
        self.send(ix, &[&o.kp])
    }

    /// Everybody without a position takes everything out. Returns what each one holds then.
    fn all_withdraw<const N: usize>(&mut self, owners: [&Owner; N]) -> [u64; N] {
        owners.map(|o| {
            let all = self.money(o);
            self.withdraw(o, all).unwrap();
            assert_eq!(token_amount(&self.svm, &o.tok), all);
            all
        })
    }

    /// Settles this position at the newest price. Anybody may do that.
    fn refresh(&mut self, pfl: Address, mkt: Address) {
        self.send(ix_refresh_leg(self.core, self.dex, mkt, pfl, false), &[]).unwrap();
    }

    /// A keeper settles everything. The second round hands out what the losers paid in the first.
    fn keeper(&mut self) {
        for _ in 0..2 {
            for pfl in self.portfolios.clone() {
                for mkt in self.open_markets(pfl) {
                    self.refresh(pfl, mkt);
                }
            }
        }
    }

    fn wait(&mut self, slots: u64) {
        self.slot += slots;
        set_slot(&mut self.svm, self.slot);
    }

    /// One update of every active market, two slots after the last, towards these targets. The others keep their
    /// price. Says whether all targets are reached.
    fn update(&mut self, targets: &[(Address, u64)]) -> bool {
        self.wait(2);
        let admin = self.admin.insecure_clone();
        let mut there = true;
        for mkt in self.markets.clone() {
            if self.of_market(mkt, "status") != ACTIVE {
                continue;
            }
            let old = self.of_market(mkt, "markPrice");
            let target = targets.iter().find(|(m, _)| *m == mkt).map_or(old, |(_, p)| *p);
            let most = old * MAX_MOVE_BPS / 10_000;
            let new = target.clamp(old - most, old + most);
            there &= new == target;
            self.send(ix_update_oracle(self.core, mkt, admin.pubkey(), new, 0, 0), &[&admin]).unwrap();
        }
        there
    }

    /// Prices go to these targets, and the keeper settles after every update.
    fn prices(&mut self, targets: &[(Address, u64)]) {
        loop {
            let there = self.update(targets);
            self.keeper();
            if there {
                return;
            }
        }
    }

    /// Prices go to these targets, and nobody settles anything.
    fn prices_without_keeper(&mut self, targets: &[(Address, u64)]) {
        while !self.update(targets) {}
    }

    /// `by` takes `units` of a position over, with all that belongs to it. `None`: it is closed instead.
    fn liquidate_ix(&self, mkt: Address, from: &Owner, by: Option<&Owner>, units: u64, fee_to: Address) -> Instruction {
        let ix = ix_liquidate_ext(self.core, self.dex, mkt, from.pfl, fee_to, self.mint, self.vault, TOKEN_PROGRAM_ID,
            by.is_some() as u8, units, by.map(|o| (o.pfl, o.kp.pubkey())));
        self.with_markets(ix, Some(mkt), &[from.pfl])
    }

    fn deposit_buffer(&mut self, mkt: Address, amount: u64) {
        let kp = Keypair::new();
        let tok = create_tok_acc(&mut self.svm, &self.mint, &kp.pubkey(), amount);
        let ix = ix_deposit_buffer(self.core, self.dex, mkt, kp.pubkey(), tok, self.mint, self.vault, TOKEN_PROGRAM_ID,
            amount);
        self.send(ix, &[&kp]).unwrap();
    }

    // ---- PropAmm ----

    /// An owner whose portfolio trades by a PropAmm in these markets: 0.5% from the mark, and 0.1% more per contract.
    fn prop_amm(&mut self, money: u64, markets: &[Address]) -> Amm {
        let program = Address::new_unique();
        self.svm.add_program(program, &elf("matcher.so")).unwrap();
        let owner = self.owner(money);
        let context = create_prog_acc_kp(&mut self.svm, &program, PROP_AMM_SIZE);
        let ids: Vec<u64> = markets.iter().map(|m| self.of_market(*m, "marketId")).collect();
        let ix = ix_init_prop_amm(program, context.pubkey(), owner.kp.pubkey(), 0, 50, 10, 20 * U, &ids);
        self.send(ix, &[&owner.kp, &context]).unwrap();
        let context = context.pubkey();
        let ix = ix_set_portfolio_matcher(self.core, owner.pfl, owner.kp.pubkey(), Some(context));
        self.send(ix, &[&owner.kp]).unwrap();
        Amm { program, context, owner }
    }

    /// `taker` trades with the PropAmm and pays or gets no worse price than `limit`.
    #[allow(clippy::too_many_arguments)]
    fn fill_ix(
        &self, amm: &Amm, mode: u8, mkt: Address, taker: &Owner, long: bool, units: u64, limit: u64,
    ) -> Instruction {
        let ix = ix_trade_with_matcher(self.core, self.dex, mkt, taker.pfl, taker.kp.pubkey(), amm.owner.pfl,
            amm.program, amm.context, None, mode, long, units, limit);
        self.with_markets(ix, Some(mkt), &[taker.pfl, amm.owner.pfl])
    }

    /// The same at any price.
    fn fill(&mut self, amm: &Amm, mode: u8, mkt: Address, taker: &Owner, long: bool, units: u64) -> Sent {
        let buys = long == (mode == OPEN);
        let ix = self.fill_ix(amm, mode, mkt, taker, long, units, if buys { 10 * PRICE } else { 1 });
        self.send(ix, &[&taker.kp])
    }

    /// The same in several markets. Today every market is a transaction of its own; the last one costs the most.
    fn fill_all(&mut self, amm: &Amm, mode: u8, taker: &Owner, lines: &[Line]) -> (u64, usize) {
        let sent = lines.iter().map(|(mkt, long, units)| self.fill(amm, mode, *mkt, taker, *long, *units).unwrap());
        sent.max().unwrap()
    }
}

/// One line of an order: the market, whether the taker is or gets long, and the contracts.
type Line = (Address, bool, u64);

struct Amm {
    program: Address,
    context: Address,
    owner: Owner,
}

// ---- the stories ----

/// 1. The winner gets exactly what the loser loses, and both leave with everything.
#[test]
fn one_market_two_owners() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(OPEN, btc, &ann, &bob, 5 * U).unwrap();
    w.prices(&[(btc, 110 * U)]);
    assert_eq!((w.money(&ann), w.money(&bob)), (150 * U, 50 * U));
    w.trade(CLOSE, btc, &ann, &bob, 5 * U).unwrap();
    w.check();
    assert_eq!(w.all_withdraw([&ann, &bob]), [150 * U, 50 * U]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// 2. Long one market and short another. Both fall by a quarter: the loss of $250 is more than the owner has, but
///    the other market pays the same, and nobody may touch the portfolio.
#[test]
fn a_hedge_over_two_markets() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let amm = w.prop_amm(10_000 * U, &[btc, eth]);
    let ann = w.owner(230 * U);
    let keeper = w.owner(1_000 * U);
    w.fill(&amm, OPEN, btc, &ann, true, 10 * U).unwrap();
    w.fill(&amm, OPEN, eth, &ann, false, 10 * U).unwrap();
    let before = w.money(&ann);
    assert!(before < 250 * U);
    w.prices(&[(btc, 75 * U), (eth, 75 * U)]);
    assert_eq!(w.money(&ann), before);
    let ix = w.liquidate_ix(btc, &ann, Some(&keeper), 0, keeper.tok);
    w.refused(ix, &[&keeper.kp], "a healthy portfolio");
    w.fill(&amm, CLOSE, btc, &ann, true, 10 * U).unwrap();
    w.fill(&amm, CLOSE, eth, &ann, false, 10 * U).unwrap();
    w.check();
    w.all_withdraw([&ann, &amm.owner, &keeper]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// 3. Eight markets in one portfolio, all against one PropAmm. There is no room for a ninth.
#[test]
fn eight_markets_in_one_portfolio() {
    let mut w = World::new();
    let markets: Vec<Address> = (0..9).map(|_| w.market()).collect();
    let (eight, ninth) = (&markets[..8], markets[8]);
    let amm = w.prop_amm(10_000 * U, eight);
    let ann = w.owner(500 * U);
    let bob = w.owner(500 * U);
    let lines: Vec<Line> = eight.iter().enumerate().map(|(i, m)| (*m, i % 2 == 0, U)).collect();
    let (cu, bytes) = w.fill_all(&amm, OPEN, &ann, &lines);
    println!("       [core] eight positions against a PropAmm, the most for one transaction: {cu} CU, {bytes} bytes");
    let ix = w.trade_ix(OPEN, ninth, &ann, &bob, U);
    w.refused(ix, &[&ann.kp, &bob.kp], "a ninth position");

    // every market moves its own way, by 1 to 8 dollars
    let targets: Vec<(Address, u64)> =
        eight.iter().zip(1..).map(|(m, i)| (*m, if i % 3 == 0 { PRICE - i * U } else { PRICE + i * U })).collect();
    let before = w.money(&ann);
    w.prices(&targets);
    // long 1, 3, 5, 7: +1 -3 +5 +7. Short 2, 4, 6, 8: -2 -4 +6 -8.
    assert_eq!(w.money(&ann), before + 2 * U);
    w.check();
    w.fill_all(&amm, CLOSE, &ann, &lines);
    w.trade(OPEN, ninth, &ann, &bob, U).unwrap();
    w.trade(CLOSE, ninth, &ann, &bob, U).unwrap();
    w.all_withdraw([&ann, &bob, &amm.owner]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// 4. A PropAmm fills at its price, never beyond the taker's limit, not when it is paused, and only for the
///    portfolio that chose it.
#[test]
fn a_prop_amm_fills_at_its_price() {
    let mut w = World::new();
    let btc = w.market();
    let amm = w.prop_amm(1_000 * U, &[btc]);
    let other = w.prop_amm(1_000 * U, &[btc]);
    let ann = w.owner(100 * U);
    let ask = 100_600_000; // 0.5% and 0.1% for one contract

    let ix = w.fill_ix(&amm, OPEN, btc, &ann, true, U, ask - 1);
    w.refused(ix, &[&ann.kp], "above the taker's limit");
    let mut ix = w.fill_ix(&amm, OPEN, btc, &ann, true, U, ask);
    let context = ix.accounts.iter().position(|a| a.pubkey == amm.context).unwrap();
    ix.accounts[context].pubkey = other.context;
    ix.accounts[context - 1].pubkey = other.program;
    w.refused(ix, &[&ann.kp], "a matcher that this portfolio did not choose");
    let pause = |on: u8| ix_update_prop_amm(amm.program, amm.context, amm.owner.kp.pubkey(), on, 50, 10, 20 * U);
    w.send(pause(1), &[&amm.owner.kp]).unwrap();
    let ix = w.fill_ix(&amm, OPEN, btc, &ann, true, U, ask);
    w.refused(ix.clone(), &[&ann.kp], "paused");
    w.send(pause(0), &[&amm.owner.kp]).unwrap();
    w.send(ix, &[&ann.kp]).unwrap();

    // the distance to the mark is the PropAmm's at once
    assert_eq!((w.money(&ann), w.money(&amm.owner)), (99_400_000, 1_000_600_000));
    assert_eq!((w.units(&ann, btc), w.units(&amm.owner, btc)), (U, U));
    w.check();
}

/// 5. A position that has too little margin goes to somebody else in two parts, each just large enough that the rest is
///    healthy again. The other side notices nothing. (Today a smaller part is refused. The new Core allows it, and
///    takes no more than needed: then the sizes here change.)
#[test]
fn a_takeover_in_two_parts() {
    let mut w = World::new();
    let btc = w.market();
    w.deposit_buffer(btc, 50 * U);
    let (ann, bob, keeper) = (w.owner(105 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    let fee_to = create_tok_acc(&mut w.svm, &w.mint, &keeper.kp.pubkey(), 0);
    w.trade(OPEN, btc, &ann, &bob, 10 * U).unwrap();
    w.prices(&[(btc, 95 * U)]);
    let ix = w.liquidate_ix(btc, &ann, Some(&keeper), 2 * U, fee_to);
    w.refused(ix.clone(), &[&keeper.kp], "Ann has $55 and needs $47.50");

    let sides = ["oiLong", "oiShort", "rawBasisLong", "rawBasisShort", "buffer"];
    let market = |w: &World| sides.map(|name| w.of_market(btc, name));
    let money = |w: &World| w.money(&ann) + w.money(&keeper) + token_amount(&w.svm, &fee_to);
    // $40 for a need of $46.75, and later $31 for a need of $37
    for (part, price) in [(1, 93_500_000), (2, 92_500_000)] {
        w.prices(&[(btc, price)]);
        let before = (market(&w), w.position(bob.pfl, btc), money(&w));
        w.send(ix.clone(), &[&keeper.kp]).unwrap();
        assert_eq!((w.units(&ann, btc), w.units(&keeper, btc)), ((10 - 2 * part) * U, 2 * part * U));
        assert_eq!((market(&w), w.position(bob.pfl, btc), money(&w)), before, "all this stays");
        w.check();
        w.refused(ix.clone(), &[&keeper.kp], "the rest is healthy");
    }
}

/// 6. A gain that the losers have not paid yet is worth nothing. The part they have paid counts as margin for a new
///    position, and cannot be withdrawn.
#[test]
fn a_gain_in_another_market() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob) = (w.owner(40 * U), w.owner(500 * U));
    let (loser1, loser2) = (w.owner(500 * U), w.owner(500 * U));
    w.trade(OPEN, btc, &ann, &bob, U).unwrap();
    w.trade(OPEN, eth, &loser1, &ann, U).unwrap();
    w.trade(OPEN, eth, &loser2, &ann, U).unwrap();
    // Ann loses $10 in BTC and gains $20 in ETH
    w.prices_without_keeper(&[(btc, 90 * U), (eth, 90 * U)]);
    w.refresh(bob.pfl, btc);
    w.refresh(ann.pfl, btc);
    w.refresh(ann.pfl, eth);
    assert_eq!(w.money(&ann), 30 * U);

    // one more BTC needs $36
    let one = w.trade_ix(OPEN, btc, &ann, &bob, U);
    w.refused(one.clone(), &[&ann.kp, &bob.kp], "nobody has paid the gain");
    w.refresh(loser1.pfl, eth);
    w.refresh(ann.pfl, eth);
    assert_eq!(w.money(&ann), 30 * U);
    // two more need $45: less than $30 and the whole gain, more than $30 and the paid half
    let ix = w.trade_ix(OPEN, btc, &ann, &bob, 2 * U);
    w.refused(ix, &[&ann.kp, &bob.kp], "only the paid half counts");
    w.withdraw(&ann, 4 * U).expect_err("$27 of the $30 are needed, and the gain does not help");
    w.send(one, &[&ann.kp, &bob.kp]).unwrap();
    w.withdraw(&ann, U).expect_err("nothing is free");
    // now the other loser pays too
    w.refresh(loser2.pfl, eth);
    w.refresh(ann.pfl, eth);
    assert_eq!(w.money(&ann), 50 * U);
    w.withdraw(&ann, 14 * U).unwrap();
    w.check();
}

/// 7. Ann goes broke in a bad market. She also holds a position in a good one. The bad market winds down; not one
///    byte of the good market or of any position in it changes, and it trades on.
#[test]
fn a_bad_market_stays_alone() {
    let mut w = World::new();
    let (good, bad) = (w.market(), w.market());
    w.deposit_buffer(bad, U);
    let (ann, bob) = (w.owner(120 * U), w.owner(1_000 * U));
    let (cat, dan) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(OPEN, good, &ann, &bob, 2 * U).unwrap();
    w.trade(OPEN, bad, &ann, &bob, 10 * U).unwrap();
    w.trade(OPEN, good, &cat, &dan, 5 * U).unwrap();
    w.prices_without_keeper(&[(bad, 85 * U)]);
    w.refresh(ann.pfl, good);

    let good_things = |w: &World| (w.data(good), [&ann, &bob, &cat, &dan].map(|o| w.position(o.pfl, good)));
    let before = good_things(&w);
    let payer = w.payer.pubkey();
    let fee_to = create_tok_acc(&mut w.svm, &w.mint, &payer, 0);
    let ix = w.liquidate_ix(bad, &ann, None, 0, fee_to);
    w.send(ix, &[]).unwrap();
    assert_eq!((w.of_market(bad, "status"), w.of_market(bad, "buffer")), (WINDING_DOWN, 0));
    assert_eq!(w.units(&ann, bad), 0);
    assert!(good_things(&w) == before, "the good market and its positions");
    w.check();

    w.prices(&[(good, 102 * U)]);
    w.trade(OPEN, good, &cat, &dan, U).unwrap();
    w.trade(CLOSE, good, &cat, &dan, 6 * U).unwrap();
    assert_eq!(w.all_withdraw([&cat, &dan]), [110 * U, 90 * U]);
    w.check();
}

/// 8. The buffer pays what a loser cannot. The market stays open, and the winner gets everything.
#[test]
fn the_buffer_pays() {
    let mut w = World::new();
    let btc = w.market();
    w.deposit_buffer(btc, 50 * U);
    let (ann, bob, cat) = (w.owner(40 * U), w.owner(500 * U), w.owner(300 * U));
    w.trade(OPEN, btc, &ann, &bob, 4 * U).unwrap();
    w.trade(OPEN, btc, &cat, &bob, 6 * U).unwrap();
    // Ann owes $48 and has $40
    w.prices_without_keeper(&[(btc, 88 * U)]);
    let payer = w.payer.pubkey();
    let fee_to = create_tok_acc(&mut w.svm, &w.mint, &payer, 0);
    let ix = w.liquidate_ix(btc, &ann, None, 0, fee_to);
    w.send(ix, &[]).unwrap();
    assert_eq!((w.of_market(btc, "status"), w.of_market(btc, "buffer")), (ACTIVE, 42 * U));
    w.keeper();
    assert_eq!([&ann, &bob, &cat].map(|o| w.money(o)), [0, 620 * U, 228 * U]);
    // and somebody new can still trade
    let dan = w.owner(100 * U);
    w.trade(OPEN, btc, &dan, &bob, U).unwrap();
    w.check();
}

/// 9. The price dies. No new positions, anybody starts the wind-down, and everybody gets out with everything.
#[test]
fn a_dead_price_ends_the_market() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob, cat) = (w.owner(100 * U), w.owner(200 * U), w.owner(100 * U));
    w.trade(OPEN, btc, &ann, &bob, 2 * U).unwrap();
    w.trade(OPEN, btc, &cat, &bob, U).unwrap();
    w.prices_without_keeper(&[(btc, 103 * U)]);
    let anybody = w.payer.insecure_clone();
    let start = ix_start_wind_down(w.core, btc, anybody.pubkey());
    w.wait(MAX_STALENESS);
    w.refused(start.clone(), &[], "the price is not old enough");
    w.wait(1);
    let open = w.trade_ix(OPEN, btc, &ann, &bob, U);
    w.refused(open.clone(), &[&ann.kp, &bob.kp], "a new position at a dead price");
    w.send(start, &[]).unwrap();
    assert_eq!(w.of_market(btc, "status"), WINDING_DOWN);
    w.refused(open, &[&ann.kp, &bob.kp], "a new position in a wind-down");

    w.trade(CLOSE, btc, &ann, &bob, U).unwrap(); // whoever agrees can still close
    for o in [&ann, &cat, &bob] {
        w.send(ix_clear_dead_leg(w.core, w.dex, btc, o.pfl), &[]).unwrap();
        w.check();
    }
    w.send(ix_resolve_market(w.core, w.dex, btc), &[]).unwrap();
    for o in [&cat, &ann] {
        if w.position(o.pfl, btc).is_some() {
            w.send(ix_claim_resolved(w.core, w.dex, btc, o.pfl), &[]).unwrap();
        }
    }
    assert_eq!(w.all_withdraw([&ann, &bob, &cat]), [106 * U, 191 * U, 103 * U]);
    assert_eq!(token_amount(&w.svm, &w.vault), 0);
}

/// 10. A price that arrives in the slot of the last refresh counts at once: nothing can be taken out at the old one.
#[test]
fn a_price_in_the_same_slot() {
    let mut w = World::new();
    let btc = w.market();
    let (ann, bob) = (w.owner(100 * U), w.owner(100 * U));
    w.trade(OPEN, btc, &ann, &bob, 5 * U).unwrap();
    w.wait(2);
    w.refresh(ann.pfl, btc);
    let admin = w.admin.insecure_clone();
    w.send(ix_update_oracle(w.core, btc, admin.pubkey(), 99_200_000, 0, 0), &[&admin]).unwrap();
    // $50 were free at the old price. The loss is $4, and the position needs $49.60 now.
    w.withdraw(&ann, U).expect_err("not refreshed at the new price");
    let ix = w.trade_ix(OPEN, btc, &ann, &bob, 5 * U);
    w.refused(ix, &[&ann.kp, &bob.kp], "five more contracts need $99.20");
    w.refresh(ann.pfl, btc);
    assert_eq!(w.money(&ann), 96 * U);
    w.withdraw(&ann, 46_400_001).expect_err("one more than is free");
    w.withdraw(&ann, 46_400_000).unwrap();
    w.check();
}

/// 11. Long one market and short another, both 20% down, and nobody has settled anything. The loss of $80 alone is more
///     than Ann's free money and that lock. A liquidator must not pick that side: the other one has gained as much.
#[test]
fn one_side_of_a_hedge() {
    let mut w = World::new();
    let (btc, eth) = (w.market(), w.market());
    let (ann, bob, keeper) = (w.owner(95 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(OPEN, btc, &ann, &bob, 4 * U).unwrap();
    w.trade(OPEN, eth, &bob, &ann, 4 * U).unwrap();
    w.prices_without_keeper(&[(btc, 80 * U), (eth, 80 * U)]);
    let close = w.liquidate_ix(btc, &ann, None, 0, keeper.tok);
    let take = w.liquidate_ix(btc, &ann, Some(&keeper), 0, keeper.tok);
    let none_works = |w: &mut World, why: &str| {
        w.refused(close.clone(), &[], why);
        w.refused(take.clone(), &[&keeper.kp], why);
    };
    none_works(&mut w, "the gain in the other market is not settled");
    w.refresh(bob.pfl, eth);
    w.refresh(ann.pfl, eth);
    none_works(&mut w, "both sides together are healthy");
    w.keeper();
    assert_eq!(w.money(&ann), 95 * U);
    none_works(&mut w, "still healthy");
    w.check();
}

/// 12. One wrong account at a time. Each instruction is refused with it, and works without it.
#[test]
fn one_wrong_account() {
    let mut w = World::new();
    // another DEX of the same program, whose market and portfolio have the same numbers as ours
    let (their_dex, their_market, they) = (w.dex, w.market(), w.owner(1_000 * U));
    w.new_dex();
    let (btc, eth) = (w.market(), w.market());
    let amm = w.prop_amm(10_000 * U, &[btc, eth]);
    let other_amm = w.prop_amm(10_000 * U, &[btc, eth]);
    let (ann, bob, keeper) = (w.owner(160 * U), w.owner(1_000 * U), w.owner(1_000 * U));
    w.trade(OPEN, eth, &ann, &bob, 2 * U).unwrap();
    w.trade(OPEN, btc, &ann, &bob, 10 * U).unwrap();
    let theirs = [(their_dex, "another DEX"), (their_market, "a market of another DEX"),
        (they.pfl, "a portfolio of another DEX"), (they.kp.pubkey(), "a stranger")];
    let keys = [&ann.kp, &bob.kp, &keeper.kp, &they.kp];
    let wrong = |more: &[(Address, &'static str)]| [&theirs[..], more].concat();

    // the last account of these is the market of the other position
    let ix = w.trade_ix(OPEN, btc, &ann, &bob, U);
    one_wrong(&mut w, "Trade", ix, &wrong(&[(keeper.pfl, "somebody else's portfolio")]), &keys);
    let ix = w.fill_ix(&amm, OPEN, eth, &ann, true, U, 2 * PRICE);
    one_wrong(&mut w, "TradeWithMatcher", ix, &wrong(&[(bob.pfl, "somebody else's portfolio"),
        (other_amm.context, "another PropAmm"), (other_amm.program, "another matcher")]), &keys);
    let ix = ix_refresh_leg(w.core, w.dex, btc, ann.pfl, false);
    one_wrong(&mut w, "RefreshLeg", ix, &wrong(&[]), &keys);

    w.prices(&[(btc, 90 * U)]);
    let fee_to = create_tok_acc(&mut w.svm, &w.mint, &keeper.kp.pubkey(), 0);
    let fake_mint = Address::new_unique();
    let data = make_spl_mint(6, U, &keeper.kp.pubkey());
    let owner = TOKEN_PROGRAM_ID;
    let mint = Account { lamports: 10_000_000, data, owner, executable: false, rent_epoch: 0 };
    w.svm.set_account(fake_mint, mint).unwrap();
    let fake_money = create_tok_acc(&mut w.svm, &fake_mint, &keeper.kp.pubkey(), U);
    let ix = w.liquidate_ix(btc, &ann, Some(&keeper), 5 * U, fee_to);
    one_wrong(&mut w, "Liquidate", ix, &wrong(&[(fake_mint, "another mint"), (fake_money, "other money"),
        (bob.pfl, "somebody else's portfolio")]), &keys);
    w.check();
}

/// Sends `ix` with each of its accounts replaced by each of `wrong`, then without its last account, then without each
/// signature, and in the end as it is.
fn one_wrong(w: &mut World, name: &str, ix: Instruction, wrong: &[(Address, &str)], keys: &[&Keypair]) {
    let signers = |ix: &Instruction| -> Vec<&Keypair> {
        keys.iter().copied().filter(|k| ix.accounts.iter().any(|a| a.is_signer && a.pubkey == k.pubkey())).collect()
    };
    for place in 0..ix.accounts.len() {
        for (account, what) in wrong {
            let mut bad = ix.clone();
            // the wrong owner signs, too
            if bad.accounts[place].is_signer && !keys.iter().any(|k| k.pubkey() == *account) {
                continue;
            }
            bad.accounts[place].pubkey = *account;
            let signed = signers(&bad);
            w.refused(bad, &signed, &format!("{name}: {what} in place {place}"));
        }
        if ix.accounts[place].is_signer {
            let mut bad = ix.clone();
            bad.accounts[place].is_signer = false;
            let signed = signers(&bad);
            w.refused(bad, &signed, &format!("{name}: no signature in place {place}"));
        }
    }
    let mut bad = ix.clone();
    bad.accounts.pop();
    let signed = signers(&bad);
    w.refused(bad, &signed, &format!("{name}: the last account is missing"));
    let signed = signers(&ix);
    w.send(ix, &signed).unwrap_or_else(|e| panic!("{name} with the right accounts: {e}"));
}
