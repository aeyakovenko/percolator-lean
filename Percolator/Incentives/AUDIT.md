# IncentivesModule audit guide

`Percolator.IncentivesModule` mints a reward token each epoch to the holders of receipts of vault or insurance
positions, on a schedule fixed at the start, with targets, weights and the rate changed by Governance after a delay.
The module runs one declared handler per opcode. The certified sBPF ELF is `66976` bytes, SHA-256
`e5bf7b8dd4e43b9d4018998b9c69e0f84afd26666767453d265ff92cb866e88b`.

## What to read

- [`Records.lean`](Records.lean): the accounts the program owns, and the Governance proposal it reads.
- [`Audit/`](Audit): the promises. One file per operation (`Allowed`, `OnlyIf`, `Works`, `Effect`),
  [`History.lean`](Audit/History.lean) for promises about every state the program can reach,
  [`Vocabulary.lean`](Audit/Vocabulary.lean) for the words used.
- [`Impl/`](Impl): the handlers and the opcode table ([`Dispatch.lean`](Impl/Dispatch.lean)).

The proofs are in [`Proofs/`](Proofs). Every theorem uses at most `propext`, `Classical.choice`, `Quot.sound`.

## Operations

| Op | Name | Creates |
|---:|---|---|
| 0 | `Init` | |
| 1 | `OpenPool` | epoch pool |
| 2 | `Submit` | |
| 3 | `Claim` | |
| 4 | `ApplyRate` | applied mark |
| 5 | `AddFirst` | target |
| 6 | `CloseCheckpoint` | |
| 7 | `CloseApplied` | |
| 8 | `VetoRate` | |
| 9 | `AddTarget` | target |
| 10 | `VetoWeight` | |
| 11 | `VetoAdd` | |
| 12 | `ApplyWeight` | applied mark |
| 13 | `OpenCheckpoint` | receipt checkpoint |

The data layout of each instruction is at its handler in [`Impl/`](Impl). Every other first byte, and empty data, is
refused (`UnknownRefused`). A new distributor is `BUILDING` until `AddFirst` adds the last first target.

## Promises over the history

All are about states reached from a fresh deployment by the program's instructions and by other programs and
transfers, which cannot write its accounts.

| Promise | Says |
|---|---|
| `RecordsAtTheirAddress` | every target, checkpoint, pool and mark is at the one address of its fields |
| `PoolsKept` | no instruction closes a pool or changes what it may mint |
| `ScheduleFixed` | what a distributor was started with never changes |
| `WeightsWithinWhole` | the weights of the targets stay within the whole |
| `RatesWithinWhole` | a mint rate, in force or waiting, is never above 10,000 |
| `TargetsWithinMax` | never more targets than the distributor was started for, nor than 1,024 |
| `ReserveHeld` | the reserved weight is exactly what some targets of the distributor hold |
| `TargetClosedOnlyByVeto`, `OneTargetPerProposal` | only `VetoAdd` closes a target; one proposal adds one |
| `EpochWithinSchedule` | the pools of one epoch together stay within the schedule |
| `RunningEpochAtItsRate` | the pools of the running epoch are within the voted rate |
| `PastEpochAtItsRate` | a past epoch's pools stay within the rate that was in force in that epoch |
| `ClaimsWithinSchedule`, `ClaimsWithinPool` | claims together mint at most the schedule and the pool cap |
| `PoolWithinCap`, `ClaimNeverShort` | a pool never mints past its cap, and what is left pays every unclaimed score |
| `UnclaimedScoresFit` | all unclaimed scores of a pool fit together in its total and in what is left of its cap |
| `PoolNotEarly` | no pool before its epoch, nothing minted before claims open |
| `NoApplyTwice` | a proposal is applied once, also after its mark is closed |
| `NoSlotTwice`, `NoClaimTwice` | no slot is rewarded twice, no checkpoint paid twice |
| `IncWaitClaimLiveness` | a claim can still be made after waiting |

[`Audit/Example.lean`](Audit/Example.lean) and [`Proofs/Example.lean`](Proofs/Example.lean) give a history from a fresh
deployment that ends in a claim that pays, so the premises are not empty.

## What is assumed or not said

- `Claim` calls the SPL token program. Its token effects need the token program to behave as modeled.
- The creating ops call the System program, and `Claim` calls the token program. What a whole Incentives transaction
  does to Core's accounts is not a promise of this page. In lean-svm's history step every other program is held to
  Solana's rule that only the owner of an account changes its data (`EntryStep.other` in lean-svm's
  `LeanSVM/Verify/Transaction.lean`). That is assumed, not proved from this code. A promise of Core over such a
  history covers every Incentives transaction.
- The read-bounds certificate (SIMD-0460) is not obtained for this ELF. It was not obtained for the ELF before it.
- The program cannot promise that Governance never changes a proposal it has passed (see `NoApplyTwice`).
- Names kept in [`AbstractIncentivesSpecs`](../Verify/AbstractIncentivesSpecs.lean) for the registry include
  arithmetic-only statements. They are marked so, and no program promise rests on them.
