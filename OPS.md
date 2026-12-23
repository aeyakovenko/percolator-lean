# Operations

What the deployed programs run, one line per operation. The test program EvilMatcher is left out.

<!-- totals -->
**11 of 81 operations are done.**
5 more are declared from the input on, but in an older handler form.
18 more run a declared handler that still gets its accounts from code by hand.
<!-- end -->

## What a human has to read

Lines, with comments. **Code** is all that the deployed programs of a source folder import from this repository,
**Promises** its Audit folder. The last line counts a shared file once. A folder that still has unfinished operations
holds old and new code side by side, so it gets no number.

<!-- lines -->
| Programs | Done | Code | Promises |
|---|---:|---:|---:|
| Core | 0 of 21 | in transition | in transition |
| Insurance | 0 of 7 | in transition | in transition |
| Governance | 8 of 11 | in transition | in transition |
| Incentives | 0 of 9 | in transition | in transition |
| Vault | 0 of 10 | in transition | in transition |
| Reward | 0 of 5 | in transition | in transition |
| OracleAdapter, EwmaOracle | 2 of 5 | in transition | in transition |
| PropAmm, OracleAmm, LimitMatcher | 1 of 13 | in transition | in transition |

No program is finished yet, so there is no number yet.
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

Not in the list, because no deployed program has them yet: Core 26 CloseMarket (`wrip-ops16-22`) and Incentives 9 to 13
(in main beside the deployed handlers). The new Incentives table gives some numbers a new meaning and has no operation
like 5 AllocRecord.
For OracleAmm 0, main has the first half of a new Init, which is not deployed.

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
| Insurance 0 | InitPool | no | - | before | no Works |
| Insurance 1 | Deposit | yes, older form | - | 4e279ea0 | Works only by example |
| Insurance 2 | Withdraw | no | - | before | all |
| Insurance 3 | CloseReceipt | accounts by hand | - | before | all |
| Insurance 4 | RequestWithdraw | yes, older form | - | 6efaae3e | all |
| Insurance 5 | CancelWithdraw | yes, older form | - | 6efaae3e | all |
| Insurance 6 | Forfeit | yes, older form | - | 6efaae3e | all |
| Governance 0 | InitGovRealm | yes | - | 6a6eb3ff | all |
| Governance 1 | LockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 2 | UnlockVoteCoins | yes | - | 56ffa7fc | all |
| Governance 3 | CreateProposal | yes | - | 56ffa7fc | all |
| Governance 4 | CastVote | no | - | before | only the escrow ledger |
| Governance 5 | FinalizeProposal | yes | - | 6a6eb3ff | all |
| Governance 6 | AllocVoteRecord | no | - | before | only the escrow ledger |
| Governance 7 | CloseVoteEscrow | yes | - | 6a6eb3ff | all |
| Governance 8 | CloseVoteRecord | no | - | before | only the escrow ledger |
| Governance 9 | CloseProposal | yes | - | 6a6eb3ff | all |
| Governance 10 | VetoProposal | yes | - | 6a6eb3ff | all |
| Incentives 0 | InitIncentives | no | in main | before | no Works |
| Incentives 1 | InitEpochPool | no | in main | before | no Works |
| Incentives 2 | SubmitReceipt | no | in main | before | no Works |
| Incentives 3 | ClaimEpoch | no | in main | before | all |
| Incentives 4 | ApplyGovProposal | no | in main | before | no Works |
| Incentives 5 | AllocRecord | no | - | before | no Works |
| Incentives 6 | CloseReceiptCheckpoint | yes, older form | in main | before | no Works |
| Incentives 7 | CloseAppliedProposal | no | in main | before | no Works |
| Incentives 8 | VetoPendingActivation | no | in main | before | no Works |
| Vault 0 | InitVault | no | - | before | none |
| Vault 1 | SetVaultMatcher | no | in main | before | none |
| Vault 2 | DepositVault | no | - | before | no Works |
| Vault 3 | WithdrawVault | no | - | before | no Works |
| Vault 4 | VaultTakeoverLiquidate | no | - | before | none |
| Vault 5 | RequestWithdraw | no | in main | before | Works only without open legs |
| Vault 6 | CancelWithdraw | accounts by hand | in main | before | all |
| Vault 7 | RequestVaultAmmExit | no | in main | before | no Works |
| Vault 8 | CancelVaultAmmExit | no | in main | before | no Works |
| Vault 9 | SettleMaturedWithdraw | no | - | before | no Works |
| Reward 0 | InitReward | no | in main | before | all |
| Reward 1 | StartEpoch | no | in main | before | no Works |
| Reward 2 | SubmitBid | no | in main | before | no Works |
| Reward 3 | SettleEpoch | no | in main | before | all |
| Reward 4 | ClaimQuote | no | in main | before | all |
| OracleAdapter 0 | InitAdapter | no | - | before | no Works |
| OracleAdapter 1 | Crank | no | in main | before | no Works |
| EwmaOracle 0 | Init | no | - | before | not read yet |
| EwmaOracle 1 | Crank | yes | - | 6a6eb3ff | no Works |
| EwmaOracle 2 | TriggerSettle | yes | - | 6a6eb3ff | all |
| PropAmm 0 | Init | yes | - | 56ffa7fc | no Works |
| PropAmm 1 | Update | accounts by hand | - | before | no Works |
| PropAmm 2 | Quote | no | - | before | no Works |
| OracleAmm 0 | Init | no | - | before | no Works |
| OracleAmm 2 | Quote | no | - | before | no Works |
| OracleAmm 3 | RequestExit | accounts by hand | - | before | no Works |
| OracleAmm 4 | CancelExit | accounts by hand | - | before | no Works |
| LimitMatcher 0 | InitBook | accounts by hand | limit-277 | before | no Works |
| LimitMatcher 1 | PlaceOrder | no | limit-277 | before | no Works |
| LimitMatcher 2 | FillOrders | no | limit-277 | before | no Works |
| LimitMatcher 3 | CancelOrder | accounts by hand | limit-277 | before | no Works |
| LimitMatcher 4 | CancelAll | accounts by hand | limit-277 | before | no Works |
| LimitMatcher 5 | CrankTrailing | no | limit-277 | before | no Works |
