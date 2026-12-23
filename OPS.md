# Operations

What the deployed programs run, one line per operation. The test program EvilMatcher is left out.

<!-- totals -->
**37 of 73 operations are done.**
1 more are declared from the input on, but in an older handler form.
11 more run a declared handler that still gets its accounts from code by hand.
<!-- end -->

## What a human has to read

Lines, with comments. **Code** is all that the deployed programs of a source folder import from this repository,
**Promises** its Audit folder. The last line counts a shared file once. A folder that still has unfinished operations
holds old and new code side by side, so it gets no number.

<!-- lines -->
| Programs | Done | Code | Promises |
|---|---:|---:|---:|
| Core | 0 of 21 | in transition | in transition |
| Insurance | 9 of 9 | 1,373 | 1,450 |
| Governance | 8 of 10 | in transition | in transition |
| Incentives | 14 of 14 | 2,103 | 1,231 |
| Reward | 0 of 5 | in transition | in transition |
| OracleAdapter, EwmaOracle | 3 of 5 | in transition | in transition |
| PropAmm, LimitMatcher | 3 of 9 | in transition | in transition |
| **All finished** | | **2,763** | **2,681** |

For comparison, their proofs, which nobody has to read: 44,134 lines.
<!-- end lines -->

## The operations

An operation is **done** when all of this holds:

- the deployed program runs one declared handler from the input on, accounts included;
- that handler is a lean-svm `Handler`, not one of the older types that lean-svm#210 removes. The entries of `Handler`
  that add a call or create an account take a `VerifiedHandlerN`; that counts too;
- no second handler for the operation is in the program sources;
- the full build and the tests were green with it.

Columns:

- **Declared**: `yes`; `yes, older form` (one declared handler, but of an older type);
  `accounts by hand` (one declared handler, but code in front of it unpacks the accounts); or `no`.
- **New handler, not deployed**: where it is. `in main` means that it is in the sources beside the deployed one; any
  other entry is a branch.
- **Green**: the commit of the first green round, `before` if it is older than this list, or `not yet`.
- **Promises**: what the Audit folder of the program says about the deployed handler. `all` means: who may call it and
  when (OnlyIf), that every allowed call works (Works), and what changes (Effect). `no Works` means that the other two
  are there. This column is judged by reading. It does not say whether a sentence is strong enough.

`python3 scripts/ops_table.py` checks the list of operations, both `yes` forms in Declared, the totals and
the lines to read against the code; `--write` corrects them. The other entries are kept by hand after each green round.

Not in the list, because no deployed program has them yet: Core 26 CloseMarket (`wrip-ops16-22`).
Vault (10 operations) and OracleAmm (4) come back after the port (percolator-lean#409); their sources are on the branch
`vault-oracleamm-archive`.

| Op | Name | Declared | New handler, not deployed | Green | Promises |
|---|---|---|---|---|---|
| Core 0 | InitDex | no | - | before | no Works |
| Core 2 | CreateMarket | no | - | before | no Works |
| Core 4 | UpdateOracle | accounts by hand | - | before | all; Works only against the handler |
| Core 5 | InitPortfolio | accounts by hand | - | before | all |
| Core 6 | DepositCollateral | accounts by hand | - | before | all |
| Core 7 | WithdrawCollateral | no | - | before | no Works |
| Core 8 | DepositInsurance | accounts by hand | - | before | all |
| Core 9 | WithdrawInsurance | accounts by hand | - | before | all |
| Core 10 | RefreshLeg | no | - | before | no Works |
| Core 11 | Trade | no | - | before | no Works |
| Core 12 | Liquidate | no | - | before | no Works |
| Core 13 | ClearDeadLeg | no | - | before | no Works |
| Core 14 | StartWindDown | yes, older form | - | before | all |
| Core 16 | ResolveMarket | accounts by hand | - | before | all; Works only against the handler |
| Core 17 | ClaimResolved | no | - | before | no Works |
| Core 19 | CloseAccount | accounts by hand | wrip-ops16-22 | before | all; Works only against the handler |
| Core 21 | ClaimReward | accounts by hand | - | before | all; Works only against the handler |
| Core 22 | SetPortfolioMatcher | accounts by hand | wrip-ops16-22 | before | all |
| Core 23 | TradeWithMatcher | no | - | before | no Works |
| Core 24 | DepositBuffer | accounts by hand | - | before | all |
| Core 25 | WithdrawBuffer | accounts by hand | - | before | all |
| Insurance 0 | InitPool | yes | - | before | all |
| Insurance 1 | Deposit | yes | - | 4e279ea0 | Works only by example |
| Insurance 2 | Withdraw | yes | - | before | no Works |
| Insurance 3 | CloseReceipt | yes | - | 3e858059 | all |
| Insurance 4 | RequestWithdraw | yes | - | 6efaae3e | all |
| Insurance 5 | CancelWithdraw | yes | - | 6efaae3e | all |
| Insurance 6 | Forfeit | yes | - | 6efaae3e | all |
| Insurance 7 | InitBufferPool | yes | - | before | all |
| Insurance 8 | WithdrawBuffer | yes | - | before | no Works |
| Governance 0 | InitGovRealm | yes | - | 6a6eb3ff | all |
| Governance 1 | LockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 2 | UnlockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 3 | CreateProposal | yes | - | 56ffa7fc | all |
| Governance 4 | CastVote | yes | - | not yet | all |
| Governance 5 | FinalizeProposal | yes | - | 6a6eb3ff | all |
| Governance 6 | CloseVoteEscrow | yes | - | 6a6eb3ff | all |
| Governance 7 | CloseVoteRecord | yes | - | not yet | all |
| Governance 8 | CloseProposal | yes | - | 6a6eb3ff | all |
| Governance 9 | VetoProposal | yes | - | 6a6eb3ff | all |
| Incentives 0 | Init | yes | - | 3e858059 | all |
| Incentives 1 | OpenPool | yes | - | 3e858059 | all |
| Incentives 2 | Submit | yes | - | 3e858059 | all |
| Incentives 3 | Claim | yes | - | 3e858059 | all |
| Incentives 4 | ApplyRate | yes | - | 3e858059 | all |
| Incentives 5 | AddFirst | yes | - | 3e858059 | all |
| Incentives 6 | CloseCheckpoint | yes | - | 3e858059 | all |
| Incentives 7 | CloseApplied | yes | - | 3e858059 | all |
| Incentives 8 | VetoRate | yes | - | 3e858059 | all |
| Incentives 9 | AddTarget | yes | - | 3e858059 | all |
| Incentives 10 | VetoWeight | yes | - | 3e858059 | all |
| Incentives 11 | VetoAdd | yes | - | 3e858059 | all |
| Incentives 12 | ApplyWeight | yes | - | 3e858059 | all |
| Incentives 13 | OpenCheckpoint | yes | - | 3e858059 | all |
| Reward 0 | InitReward | no | in main | before | all |
| Reward 1 | StartEpoch | no | in main | before | no Works |
| Reward 2 | SubmitBid | no | in main | before | no Works |
| Reward 3 | SettleEpoch | no | in main | before | all |
| Reward 4 | ClaimQuote | no | in main | before | all |
| OracleAdapter 0 | InitAdapter | no | - | before | no Works |
| OracleAdapter 1 | Crank | no | in main | before | no Works |
| EwmaOracle 0 | Init | yes | - | before | not read yet |
| EwmaOracle 1 | Crank | yes | - | 6a6eb3ff | no Works |
| EwmaOracle 2 | TriggerSettle | yes | - | 6a6eb3ff | all |
| PropAmm 0 | Init | yes | - | 56ffa7fc | no Works |
| PropAmm 1 | Update | yes | propamm | before | no Works |
| PropAmm 2 | Quote | yes | propamm | before | no Works |
| LimitMatcher 0 | InitBook | yes | - | not yet | all |
| LimitMatcher 1 | PlaceOrder | yes | - | not yet | all |
| LimitMatcher 2 | FillOrders | yes | - | not yet | all; Works only for a book that the program made |
| LimitMatcher 3 | CancelOrder | yes | - | not yet | all |
| LimitMatcher 4 | CancelAll | yes | - | not yet | all |
| LimitMatcher 5 | CrankTrailing | yes | - | not yet | all |
