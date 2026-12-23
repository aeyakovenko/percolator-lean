# GovernanceModule audit guide

`Percolator.GovernanceModule` lets the holders of a coin vote on proposals. Voters lock their coins in an escrow, all
coins of an escrow vote yes on a proposal, and a proposal passes with more than half of all coins. Other programs read
a proposal that passed; Governance calls none of them. It holds no mint authority and no treasury. The module runs one
declared handler per opcode. The certified sBPF ELF is `30688` bytes, SHA-256
`4097d42bd8d71b609a0f368597d4e6897f5e482eca1c8d7e46f70fe5992b64ce`.

## What to read

- [`Impl/`](Impl): the four accounts, the constants and the error codes ([`Layout.lean`](Impl/Layout.lean)), and the
  handlers. The opcode table is in [`GovernanceModule.lean`](../GovernanceModule.lean).
- [`Audit/`](Audit): the promises. One file for each part, and [`History.lean`](Audit/History.lean) for what holds over
  any sequence of transactions. [`Governance.lean`](Audit/Governance.lean) lists them all.

The proofs are in [`Proofs/`](Proofs); [`Proofs/Audit.lean`](Proofs/Audit.lean) proves the whole list
(`audit_complete`). Every theorem uses at most `propext`, `Classical.choice`, `Quot.sound`.
[`Abi/Governance.lean`](Abi/Governance.lean) runs the real entry point on examples when it is compiled.

## Operations

| Op | Name | Calls | Promises |
|---:|---|---|---|
| 0 | `InitGovRealm` | | [`OpenRealm`](Audit/OpenRealm.lean) |
| 1 | `LockVoteCoins` | SPL Token, one transfer signed by the voter | [`LockCoins`](Audit/Lock.lean) |
| 2 | `UnlockVoteCoins` | SPL Token, one transfer signed by the program | [`UnlockCoins`](Audit/Lock.lean) |
| 3 | `CreateProposal` | | [`Propose`](Audit/Propose.lean) |
| 4 | `CastVote` | System program, to make the record of the vote | [`Vote`](Audit/Vote.lean) |
| 5 | `FinalizeProposal` | | [`Finalize`](Audit/Decide.lean) |
| 6 | `CloseVoteEscrow` | | [`CloseEscrow`](Audit/Close.lean) |
| 7 | `CloseVoteRecord` | | [`CloseRecord`](Audit/Vote.lean) |
| 8 | `CloseProposal` | | [`CloseProposal`](Audit/Close.lean) |
| 9 | `VetoProposal` | | [`Veto`](Audit/Decide.lean) |

For each operation the promises say when it succeeds and everything that it changes. `WhoCan` is an "exactly when".
Where a call of another program is involved, `OnlyIf` (or `Allowed` inside `Effect`) and `Works` say the two directions,
and `Works` names what the other program asks for. Every other first byte, empty data, and another number of accounts
are refused (`EveryCallIsDescribed`).

## Promises over any history

Whole transactions of this and of other programs in any order, and the passing of time. The start is a chain where the
program owns no account.

| | Promise | Says |
|---:|---|---|
| 1 | `EveryCallIsDescribed` | a call that succeeds is one of the ten operations |
| 2 | `OnlyTheOwnerChangesAnEscrow` | nothing changes an escrow unless its owner signs |
| 3 | `TheVaultHoldsEveryStake` | the vault of a realm holds at least the coins of all its escrows together |
| 4 | `NoDoubleVote` | nobody votes twice on a proposal |
| 5 | `VotedCoinsStay` | coins that voted stay locked until voting ends |
| 6 | `EveryCoinCountsOnce` | the yes votes are covered by coins that lie in escrows now, each counted once |
| 7 | `VotesAtTheirAddress` | a record of a vote is at the one address of its proposal and voter |
| 8 | `OneProposalPerNumber` | a realm never gives a number twice |
| 9 | `WhatPassedStays` | a proposal that passed is there for ever |
| 10 | `AVetoHitsItsTarget` | a veto cancels only the proposal that it was opened against |
| 11 | `KindsAreKnown` | a proposal has one of the four kinds |

[`Proofs/Example.lean`](Proofs/Example.lean) gives a history in which a realm opens, a voter locks coins and votes, and
the proposal passes. So the premises are not empty.

## What is assumed or not said

- Locks and unlocks call the SPL Token program, and a vote calls the System program. The promises hold when both behave
  as modelled (`CpiPolicyNested`), and other programs follow Solana's rules (`AgaveExternalIxStep`).
- `TheVaultHoldsEveryStake` needs that only this program signs for the owner of a vault (`OnlyItSigns`). Solana ensures
  that for addresses made from the address of the program.
- The model of SPL Token leaves out freezing. `InitGovRealm` refuses a mint with a freeze authority.
- WARNING: a proposal that failed has no stored result. It keeps `passed = 0`, as while voting is open. A program that
  reads proposals sees only from the time that it can no longer pass (`Finalize.WhoCan`).
- `InitGovRealm` accepts only mints and token accounts of SPL Token, not of Token-2022.
- Whoever holds the mint authority of the coin can make votes. A realm may use such a mint.
- That no operation touches what Core relies on is proved for all ten ([`Proofs/CoreRely.lean`](Proofs/CoreRely.lean)).
