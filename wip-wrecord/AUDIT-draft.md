# Auditing Percolator

Read in this order. Everything else is proofs, which a reader does not have to read.

## 1. What the program promises

* [Headline](Percolator/Core/Audit/Headline.lean): what holds for capital, isolation, new markets and the pools.
* [Never](Percolator/Core/Audit/Never.lean): what never happens.
* [Exit](Percolator/Core/Audit/Exit.lean): nobody's money gets stuck.

Each file says at its top what of it is proved. A sentence with a theorem in `Percolator/Core/Proofs/` is proved; the
others are only stated.

## 2. One operation at a time

The table of operations is [`Core/Program.lean`](Percolator/Core/Program.lean): the first data byte picks a row, any other
byte is refused. For each row read the promises, then the code.

| Operation | Promises (lines) | Code (lines) |
|---|---|---|
| 0 InitDex | [InitDex](Percolator/Core/Audit/InitDex.lean) 121 | [InitDex](Percolator/Core/Impl/InitDex.lean) 95 |
| 2 CreateMarket | [CreateMarket](Percolator/Core/Audit/CreateMarket.lean) 165 | [CreateMarket](Percolator/Core/Impl/CreateMarket.lean) 110 |
| 4 new price | [Cranks](Percolator/Core/Audit/Cranks.lean) 159 | [NewPrice](Percolator/Core/Impl/NewPrice.lean) 119 |
| 5 new portfolio | [Cranks](Percolator/Core/Audit/Cranks.lean) 159 | [NewPortfolio](Percolator/Core/Impl/NewPortfolio.lean) 54 |
| 6, 8, 24 pay in | [PayIn](Percolator/Core/Audit/PayIn.lean) 150 | [Deposit](Percolator/Core/Impl/Deposit.lean) 99 |
| 7 withdraw | [WithdrawCollateral](Percolator/Core/Audit/WithdrawCollateral.lean) 138 | [WithdrawCollateral](Percolator/Core/Impl/WithdrawCollateral.lean) 70 |
| 9, 25 pot payout | [PotPayout](Percolator/Core/Audit/PotPayout.lean) 132 | [PotPayout](Percolator/Core/Impl/PotPayout.lean) 91, [PotPayoutProgram](Percolator/Core/Impl/PotPayoutProgram.lean) 18 |
| 10 refresh, 12 close broke | [Portfolio](Percolator/Core/Audit/Portfolio.lean) 306 | [PortfolioWalk](Percolator/Core/Impl/PortfolioWalk.lean) 184, [PortfolioProgram](Percolator/Core/Impl/PortfolioProgram.lean) 18 |
| 11 trade, 23 trade with matcher | lands with the switch | lands with the switch |
| 13 clear a dead position | [ClearPosition](Percolator/Core/Audit/ClearPosition.lean) 112 | [ClearPositionDsl](Percolator/Core/Impl/ClearPositionDsl.lean) 122 |
| 14 wind down | [Cranks](Percolator/Core/Audit/Cranks.lean) 159 | [StartWindDown](Percolator/Core/Impl/StartWindDown.lean) 40 |
| 16 resolve, 17 claim | [Resolve](Percolator/Core/Audit/Resolve.lean) 130 | [Resolve](Percolator/Core/Impl/Resolve.lean) 53, [Claim](Percolator/Core/Impl/Claim.lean) 72 |
| 19 close portfolio | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 78 | [ClosePortfolio](Percolator/Core/Impl/ClosePortfolio.lean) 52 |
| 21 claim reward | [ClaimReward](Percolator/Core/Audit/ClaimReward.lean) 113 | [ClaimReward](Percolator/Core/Impl/ClaimReward.lean) 60 |
| 22 name a matcher | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 78 | [SetMatcher](Percolator/Core/Impl/SetMatcher.lean) 34 |
| 26 close market | [OwnerOps](Percolator/Core/Audit/OwnerOps.lean) 78 | [CloseMarket](Percolator/Core/Impl/CloseMarket.lean) 45 |

Shared by many operations: [Settle](Percolator/Core/Impl/Settle.lean), [Portfolio](Percolator/Core/Impl/Portfolio.lean),
the accounts in [Records](Percolator/Records.lean), and the words of the promises in
[Vocabulary](Percolator/Core/Audit/Vocabulary.lean) and [Positions](Percolator/Core/Audit/Positions.lean).

Matchers are separate programs that a portfolio's owner may name: [their promises](Percolator/Matchers/AUDIT.md).

## 3. What is assumed about Solana

* Lean's kernel, with the axioms `propext`, `Classical.choice`, `Quot.sound` and no others.
* [lean-svm](https://github.com/aeyakovenko/lean-svm) at the commit in `lakefile.toml`, as a model of the runtime:
  account serialization, what a transaction may commit, calls between programs, program addresses, SPL Token.
* The deployed bytes are the compiled Lean program. The build runs a validator on each compiled program; the Lean
  theorem that carries a promise over to the bytes still has premises (`PROOFS.md`, "Certification & TCB Boundary").
* Nobody can upgrade the deployed programs.
* Transactions reach a block. The code does not control their order or whether they are included.

## 4. Warnings

**A trader** should read:

* [a stranger can choose the moment a refresh or a takeover happens](Percolator/Core/Audit/Portfolio.lean) (`OnlyTheStateDecides`)
* [a refresh of somebody else can end it](Percolator/Core/Audit/Portfolio.lean) (`UpToDateMeansNothingToDo`)
* [a hedge can lose one side while your worth is positive](Percolator/Core/Audit/Portfolio.lean) (`ClosesExactlyTheBroke`)
* [how old a "young" price can be](Percolator/Core/Audit/Portfolio.lean) (`ClosedAtAYoungPrice`)
* [a stranger may choose when a dead position ends](Percolator/Core/Audit/ClearPosition.lean) (`OnlyDeadOrWindingDown`)
* [credit for unpaid gains is an estimate, not a reservation](Percolator/Core/Audit/TradeWords.lean) (`credit`)
* [a second market with an old price can hold up your exit](Percolator/Core/Audit/Exit.lean) (`NobodyStuck`)
* [what is left of cross margin](Percolator/Core/Audit/Headline.lean) ("WHAT IS LEFT" at the top)
* [whether the collateral mint can freeze the vault](Percolator/Core/Audit/InitDex.lean) (`allowFreeze`)

**A pool investor** (insurance or buffer) should read the trader's list and:

* [the price key decides the price](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [when insurance is lent and when it is lost](Percolator/Core/Audit/Headline.lean) (point 4, SAFE POOLS)

**A market creator** should read:

* [what your price key can do, and when the index runs out](Percolator/Core/Audit/Cranks.lean) (`Price.new`)
* [what the program does not judge: your settings, fees and capital](Percolator/Core/Audit/Headline.lean) ("NOT OURS")
* [settings never change](Percolator/Core/Audit/Headline.lean) ("LEAVING")

[Insurance](Percolator/Insurance/AUDIT.md), Governance, Incentives, Reward and the oracles are separate programs with
their own `AUDIT.md`.
