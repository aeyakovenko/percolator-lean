# Core tests to add or change at the switch (svm-runner/src/core_tests.rs)

1. Test 5, third step: a larger request takes only what is needed, a smaller piece is taken as asked.
2. Test 6 stays. New part: a market with lendable insurance, where the credit is larger; and a gain in the traded market.
3. From extra.rs: two traders count the same funds one after the other. Both may open, both keep their maintenance margin
   locked, no other market changes.
4. An unpaid gain holds off a takeover: lock not full, money + unpaid gains cover all margins, own part at 3/5 or more.
5. The same just below 3/5: the takeover works, although money + unpaid gains still cover all margins.
6. The cut side in contracts and units; one order over 8 markets with its CU; constants RECORDS and POSITION.
7. Limit order expiry: an expired order does not fill, tested through the real Core. Today's version with a stand-in
   caller: origin/propamm 80628d88, `wip-wrecord/expiry/`. Until the switch only the `#guard` covers it (wrecord).

# Op 2 at the switch (wpin). Everything named here is on branch wpin-never.

`svm-runner/src/new_market.rs` is the one builder for the new data: `Terms` (209 bytes), `ix_new_market`,
`market_without_price`, `market_at`. It replaces the seven `ix_create_market*` functions in main.rs, which go.
About 173 places call those: 121 in boring_tests.rs, 44 in main.rs, 8 in five other files.
At the switch add `#[cfg(test)] mod new_market;` to main.rs (without the cfg if main() uses it), and
`mod create_market_tests; mod withdraw_tests;` to boring_tests.rs.

What changes for a caller:
- The market account signs. The creator does not sign and is no account any more. `market_at` makes the account itself
  and returns its address, so `create_prog_acc(.., MKT_SIZE)` before the call goes too.
- No price in the data. `market_at` sends Op 4 for it. For a market whose oracle is a program (adapter, EWMA) use
  `market_without_price`; the crank of that program gives the first price.
- The first price needs a later slot than the creation (error 126 otherwise), so `market_at` moves the clock one slot.
  Tests that count slots from the creation shift by one.
- `exit_window` is gone. `rent_to` is new and must be a key.
- A reward key or an insurance key is required, also without a trading fee. `Terms::of(creator)` sets the reward key.
  A test that needs a market without a reward key sets an insurance key and no trading fee.
- The data always has all 209 bytes. Tests of the short forms (81 to 187 bytes) go.
- The limits: `Sound` in Percolator/Core/Audit/CreateMarket.lean. Margins of 1000/500, fee 100, step 75 pass;
  a step of 80 with them is refused, as before.
