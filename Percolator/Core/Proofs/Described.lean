import Percolator.Core.Proofs.DescribedMarket
import Percolator.Core.Proofs.DescribedMoney
import Percolator.Core.Proofs.DescribedPortfolio

/-!
# Every successful call of Core is one of its operations

`EveryCallIsDescribed` of `Audit/Calls.lean`. A new row of the table makes this fail until it has its own case.
-/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Described

open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Program

/-- **Every successful call of the program in a history is one of the operations on its pages.** -/
theorem described : EveryCallIsDescribed := by
  intro dep c c' ms sg ix calls program_ step
  obtain ⟨bounds, ran⟩ := step.ran
  rw [program_] at ran
  obtain ⟨long, listed⟩ := Percolator.Core.onlyListed _ _ _ _ _ _ bounds ran
  dsimp only
  by_cases h_initDex : byteArrayRead ix 0 = IxOp.initDex
  · obtain ⟨d, is⟩ := of_count program_ step long h_initDex (initDex)
    exact .inl ⟨d, is⟩
  by_cases h_createMarket : byteArrayRead ix 0 = IxOp.createMarket
  · obtain ⟨d, is⟩ := of_count program_ step long h_createMarket (createMarket)
    right
    exact .inl ⟨d, is⟩
  by_cases h_updateOracle : byteArrayRead ix 0 = IxOp.updateOracle
  · obtain ⟨d, is⟩ := of_count program_ step long h_updateOracle (price)
    iterate 2 right
    exact .inl ⟨d, is⟩
  by_cases h_startWindDown : byteArrayRead ix 0 = IxOp.startWindDown
  · obtain ⟨d, is⟩ := of_count program_ step long h_startWindDown (windDown)
    iterate 3 right
    exact .inl ⟨d, is⟩
  by_cases h_resolveMarket : byteArrayRead ix 0 = IxOp.resolveMarket
  · obtain ⟨d, is⟩ := of_count program_ step long h_resolveMarket (resolve)
    iterate 4 right
    exact .inl ⟨d, is⟩
  by_cases h_claimResolved : byteArrayRead ix 0 = IxOp.claimResolved
  · obtain ⟨d, is⟩ := of_count program_ step long h_claimResolved (claim)
    iterate 5 right
    exact .inl ⟨d, is⟩
  by_cases h_closeMarket : byteArrayRead ix 0 = IxOp.closeMarket
  · obtain ⟨d, is⟩ := of_count program_ step long h_closeMarket (closeMarket)
    iterate 6 right
    exact .inl ⟨d, is⟩
  by_cases h_depositCollateral : byteArrayRead ix 0 = IxOp.depositCollateral
  · obtain ⟨d, is⟩ := of_count program_ step long h_depositCollateral ((deposit .portfolio))
    iterate 7 right
    exact .inl ⟨.portfolio, d, is⟩
  by_cases h_depositCrossMarginBuffer : byteArrayRead ix 0 = IxOp.depositCrossMarginBuffer
  · obtain ⟨d, is⟩ := of_count program_ step long h_depositCrossMarginBuffer ((deposit .crossMarginBuffer))
    iterate 7 right
    exact .inl ⟨.crossMarginBuffer, d, is⟩
  by_cases h_depositBankruptcyBuffer : byteArrayRead ix 0 = IxOp.depositBankruptcyBuffer
  · obtain ⟨d, is⟩ := of_count program_ step long h_depositBankruptcyBuffer ((deposit .bankruptcyBuffer))
    iterate 7 right
    exact .inl ⟨.bankruptcyBuffer, d, is⟩
  by_cases h_withdrawCollateral : byteArrayRead ix 0 = IxOp.withdrawCollateral
  · obtain ⟨d, is⟩ := of_count program_ step long h_withdrawCollateral (withdraw)
    iterate 8 right
    exact .inl ⟨d, is⟩
  by_cases h_withdrawCrossMarginBuffer : byteArrayRead ix 0 = IxOp.withdrawCrossMarginBuffer
  · obtain ⟨d, is⟩ := of_count program_ step long h_withdrawCrossMarginBuffer ((potPayout .crossMarginBuffer))
    iterate 9 right
    exact .inl ⟨.crossMarginBuffer, d, is⟩
  by_cases h_withdrawBankruptcyBuffer : byteArrayRead ix 0 = IxOp.withdrawBankruptcyBuffer
  · obtain ⟨d, is⟩ := of_count program_ step long h_withdrawBankruptcyBuffer ((potPayout .bankruptcyBuffer))
    iterate 9 right
    exact .inl ⟨.bankruptcyBuffer, d, is⟩
  by_cases h_claimReward : byteArrayRead ix 0 = IxOp.claimReward
  · obtain ⟨d, is⟩ := of_count program_ step long h_claimReward ((potPayout .reward))
    iterate 9 right
    exact .inl ⟨.reward, d, is⟩
  by_cases h_initPortfolio : byteArrayRead ix 0 = IxOp.initPortfolio
  · obtain ⟨d, is⟩ := of_count program_ step long h_initPortfolio (newPortfolio)
    iterate 10 right
    exact .inl ⟨d, is⟩
  by_cases h_setPortfolioMatcher : byteArrayRead ix 0 = IxOp.setPortfolioMatcher
  · obtain ⟨d, is⟩ := of_count program_ step long h_setPortfolioMatcher (matcher)
    iterate 11 right
    exact .inl ⟨d, is⟩
  by_cases h_trade : byteArrayRead ix 0 = IxOp.trade
  · obtain ⟨d, is⟩ := of_count program_ step long h_trade (trade)
    iterate 12 right
    exact .inl ⟨d, is⟩
  by_cases h_tradeWithMatcher : byteArrayRead ix 0 = IxOp.tradeWithMatcher
  · obtain ⟨d, is⟩ := of_count program_ step long h_tradeWithMatcher (tradeWithMatcher)
    iterate 13 right
    exact .inl ⟨d, is⟩
  by_cases h_refreshLeg : byteArrayRead ix 0 = IxOp.refreshLeg
  · obtain ⟨d, is⟩ := of_count program_ step long h_refreshLeg (refresh)
    iterate 14 right
    exact .inl ⟨d, is⟩
  by_cases h_liquidate : byteArrayRead ix 0 = IxOp.liquidate
  · obtain ⟨d, is⟩ := of_count program_ step long h_liquidate (liquidate)
    iterate 15 right
    exact .inl ⟨d, is⟩
  by_cases h_takeover : byteArrayRead ix 0 = IxOp.takeover
  · obtain ⟨d, is⟩ := of_count program_ step long h_takeover (takeover)
    iterate 16 right
    exact .inl ⟨d, is⟩
  by_cases h_clearDeadLeg : byteArrayRead ix 0 = IxOp.clearDeadLeg
  · obtain ⟨d, is⟩ := of_count program_ step long h_clearDeadLeg (clearDeadLeg)
    iterate 17 right
    exact .inl ⟨d, is⟩
  by_cases h_closeAccount : byteArrayRead ix 0 = IxOp.closeAccount
  · obtain ⟨d, is⟩ := of_count program_ step long h_closeAccount (closePortfolio)
    iterate 18 right
    exact .inl ⟨d, is⟩
  by_cases h_closeEmptied : byteArrayRead ix 0 = IxOp.closeEmptied
  · obtain ⟨d, is⟩ := of_count program_ step long h_closeEmptied (closeEmptied)
    iterate 19 right
    exact ⟨d, is⟩
  simp only [opcodes, List.mem_cons, List.not_mem_nil, or_self, h_initDex, h_createMarket, h_updateOracle,
    h_startWindDown, h_resolveMarket, h_claimResolved, h_closeMarket, h_depositCollateral,
    h_depositCrossMarginBuffer, h_depositBankruptcyBuffer, h_withdrawCollateral, h_withdrawCrossMarginBuffer,
    h_withdrawBankruptcyBuffer, h_claimReward, h_initPortfolio, h_setPortfolioMatcher, h_trade,
    h_tradeWithMatcher, h_refreshLeg, h_liquidate, h_takeover, h_clearDeadLeg, h_closeAccount, h_closeEmptied]
    at listed

end Percolator.Core.Proofs.Described

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs.Described."
