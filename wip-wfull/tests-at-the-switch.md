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
