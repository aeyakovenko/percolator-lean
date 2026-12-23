//! A trade must not take money out of a portfolio that hides a loss in another market.
//!
//! The owner is long 100 contracts at $100 in A and in B, with $2,000. A falls 14%, a loss of $1,400, and nobody
//! settles it. The owner then sells B at $90, $10 below the mark, to their own second portfolio. If that worked,
//! $1,000 would move to the second portfolio and market A would be left with $400 of bad debt.
use super::*;

const QTY: u64 = 100 * POS_SCALE;

struct Hidden {
    e: BoringEnv,
    a: Address,
    b: Address,
    owner: Trader,
    second: Trader,
}

fn hidden_loss() -> Hidden {
    let mut e = BoringEnv::new(&std::fs::read(repo_root().join("build/percolator.so")).unwrap());
    let a = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let b = e.create_market(100 * POS_SCALE, 10, 1000, 500, 50, 0, 100);
    let owner = e.create_trader(2_000 * POS_SCALE, 2_000 * POS_SCALE);
    let second = e.create_trader(5_000 * POS_SCALE, 5_000 * POS_SCALE);
    let other = e.create_trader(50_000 * POS_SCALE, 50_000 * POS_SCALE);
    e.trade(a, &owner, &other, 0, QTY);
    e.trade(b, &owner, &second, 0, QTY);
    e.update_oracle(a, 86 * POS_SCALE, 0, 0);
    e.touch_oracle(b);
    e.refresh(b, &owner);
    e.refresh(b, &second);
    Hidden { e, a, b, owner, second }
}

impl Hidden {
    /// Both reduce in B at `price`. The second portfolio buys, the owner sells.
    fn sell_b(&mut self, price: u64, code: u32, why: &str) {
        let ix = with_trailing_markets(
            ix_trade_ext(self.e.prog_id, self.e.dex, self.b, self.owner.pfl, self.owner.kp.pubkey(), self.second.pfl,
                self.second.kp.pubkey(), 1, QTY, price),
            &[self.a],
        );
        let before = (self.e.capital(&self.owner), self.e.capital(&self.second));
        let signers = [&self.e.payer, &self.second.kp, &self.owner.kp];
        send_err_custom(&mut self.e.svm, ix, &self.e.payer, &signers, code, why);
        assert_eq!((self.e.capital(&self.owner), self.e.capital(&self.second)), before, "{why}: no money moved");
    }
}

#[test]
fn hidden_loss_blocks_a_sale_below_the_mark() {
    let mut h = hidden_loss();
    // 122 = stalePortfolioLeg: the loss in A is not settled.
    h.sell_b(90 * POS_SCALE, 122, "the owner hides the loss in A");
    // With the loss settled, $600 is left. That cannot pay $1,000.
    h.e.refresh(h.a, &h.owner);
    assert_eq!(h.e.capital(&h.owner), 600 * POS_SCALE);
    h.e.refresh(h.b, &h.owner);
    h.sell_b(90 * POS_SCALE, 108, "the owner cannot pay the difference");
    // The same sale at the mark works, so only the price was wrong.
    h.e.trade(h.b, &h.owner, &h.second, 1, QTY);
    assert_eq!(h.e.capital(&h.owner), 600 * POS_SCALE);
}
