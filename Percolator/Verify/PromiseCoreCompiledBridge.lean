/-
Every database has a unique abstract image. The trace lift requires an invariant of that image.
The reaped trace below handles deletion between transactions separately from SDK commit.
Handler summaries require successful runs within the transaction and CPI bounds in their statements.
-/
import LeanSVM.Verify.WitnessAuto
import Percolator.Verify.AbstractWorld
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseLinkedCoreCpi

namespace Percolator.Verify.PromiseCoreCompiledBridge

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractWorld Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Guard LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Input
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.PromiseCoreWaveHandlersLiq (core_wave_handlers core_compiled_trace_preserves_globalInv)

/-! ## 1. `AbsRel` totality and uniqueness -/
/-- Every concrete `AccountDb` is related to exactly one `AbstractWorld`, namely `abstractOf`. -/
theorem absRel_total_unique (progId : Pubkey) (c : AccountDb) :
    ∃ w, AbsRel progId c w ∧ w = abstractOf progId c ∧ ∀ w', AbsRel progId c w' → w' = w :=
  ⟨abstractOf progId c, absRel_abstractOf progId c, rfl, fun _ h => h.unique (absRel_abstractOf progId c)⟩

/-! ## 2. Generic refinement: any compiled step relation refines its abstract image -/
/-- Canonical abstract image of a concrete step: `w` steps to `w'` when some related concrete
    states take a `CStep`. -/
def ImageStep {α β : Type} (R : α → β → Prop) (CStep : α → α → Prop) (w w' : β) : Prop :=
  ∃ c c', R c w ∧ R c' w' ∧ CStep c c'

/-- Forward simulation for ANY step relation over `AccountDb` (uses only `AbsRel` totality). -/
theorem absRel_refines_image (progId : Pubkey) (CStep : AccountDb → AccountDb → Prop) :
    RefinesStep (AbsRel progId) CStep (ImageStep (AbsRel progId) CStep) :=
  fun c c' _ hR hStep =>
    ⟨abstractOf progId c', absRel_abstractOf progId c', c, c', hR, absRel_abstractOf progId c', hStep⟩

/-- `sim_lifts_inv` for any verified step relation: an abstract invariant preserved by the image
    step holds on the abstract world of every state reached by a compiled trace. -/
theorem compiled_trace_lifts_inv {progId : Pubkey} {CStep : AccountDb → AccountDb → Prop}
    {I : AbstractWorld → Prop}
    (hPres : ∀ w w', I w → ImageStep (AbsRel progId) CStep w w' → I w')
    {c₀ cₙ : AccountDb} (hI₀ : I (abstractOf progId c₀)) (hTr : AbstractTrace CStep c₀ cₙ) :
    I (abstractOf progId cₙ) := by
  obtain ⟨wₙ, hRₙ, hIₙ⟩ :=
    sim_lifts_inv (absRel_refines_image progId CStep) hPres (absRel_abstractOf progId c₀) hI₀ hTr
  exact (absRel_abstractOf progId cₙ).unique hRₙ ▸ hIₙ

/-! ## 3. The verified Core step relation and abstract solvency -/
/-- One verified Core chain step (tick, external program, failed or live handler) taken from a
    state satisfying the canonical global invariant. -/
def CoreStep (tw : TypedWorld) (c c' : AccountDb) : Prop :=
  tw.Inv c ∧ ∃ k, TypedChainStep tw k c c'

/-- Abstract solvency: the typed DEX record conserves its five buckets, points at the world's
    vault, and the vault token balance backs the recorded `vaultBalance`. -/
def AbsSolvent (tw : TypedWorld) (w : AbstractWorld) : Prop :=
  ∃ d bal, w.dex tw.dexKey = some d ∧ DexBucketsConserved d ∧ d.vaultPda = tw.vaultKey ∧
    w.splBalances tw.vaultKey = some bal ∧ d.vaultBalance.toNat ≤ bal

/-- The concrete global invariant implies abstract solvency of any related abstract world. -/
theorem absSolvent_of_inv {tw : TypedWorld} {c : AccountDb} {w : AbstractWorld}
    (hInv : tw.Inv c) (hR : AbsRel tw.progId c w) : AbsSolvent tw w := by
  obtain ⟨dA, vA, hD, hIsD, hVp, hBk, hV, hInit, _, _, _, _, hBack, _, _⟩ := hInv
  exact ⟨dexOf dA, vA.splAmount.toNat, (hR.dexRel _ _).mpr ⟨dA, hD, hIsD, rfl⟩, hBk, hVp,
    (hR.splRel _ _).mpr ⟨vA, hV, hInit, rfl⟩, hBack⟩

/-- A labelled compiled trace from an invariant state is a trace of guarded `CoreStep`s. -/
theorem coreTrace_of_typedChainTrace {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) : AbstractTrace (CoreStep tw) c₀ cₙ := by
  induction tr with
  | refl => exact .refl _
  | step tr h ih => exact .step (ih h₀) ⟨(core_compiled_trace_preserves_globalInv tr h₀).1, _, h⟩

/-- Every `CoreStep` image preserves `AbsSolvent`. -/
theorem coreStep_image_preserves_solvency {tw : TypedWorld} {w w' : AbstractWorld}
    (hImg : ImageStep (AbsRel tw.progId) (CoreStep tw) w w') : AbsSolvent tw w' := by
  obtain ⟨c, c', _, hR', hInv, k, hStep⟩ := hImg
  exact absSolvent_of_inv (hStep.facts (core_wave_handlers tw) hInv).1 hR'

/-- **Compiled-to-abstract solvency.** Across any labelled trace of compiled Core transactions,
    external programs and clock ticks, the abstract world of the final `AccountDb` stays solvent. -/
theorem compiled_trace_abstract_solvency {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    AbsRel tw.progId cₙ (abstractOf tw.progId cₙ) ∧ AbsSolvent tw (abstractOf tw.progId cₙ) :=
  ⟨absRel_abstractOf _ _, compiled_trace_lifts_inv (fun _ _ _ h => coreStep_image_preserves_solvency h)
    (absSolvent_of_inv h₀ (absRel_abstractOf _ _)) (coreTrace_of_typedChainTrace tr h₀)⟩
/-- Account visibility at the next transaction boundary. The pinned SDK retains zero-lamport writes. -/
def reap (ms : List TxAccMeta) (c : AccountDb) : AccountDb :=
  { c with accts := fun k => (c.accts k).filter (fun a => !metaIsWritable ms k || a.lamports != 0)
           keysConsistent := fun k a h => c.keysConsistent k a (Option.filter_eq_some_iff.mp h).1 }

theorem reap_lookup {ms : List TxAccMeta} {c : AccountDb} {k a} (h : c.accts k = some a) :
    (reap ms c).accts k = if metaIsWritable ms k ∧ a.lamports = 0 then none else some a := by
  cases hw : metaIsWritable ms k
  all_goals simp [reap, h, Option.filter, hw]

/-- Exactly the canonical writable slot is exposed, unless the write drains it. -/
theorem reap_writable {c ms sg t k} (hw : metaIsWritable ms k = true)
    {j : Nat} (hj : j < ms.length) (key : (ms[j]'hj).key = k)
    (nd : ((txAccSpecs c ms sg)[j]'(by rwa [txAccSpecs_length])).isDup = false) :
    (reap ms (commitTx c ms sg t)).accts k =
      let a := readChainAcctFromSlot t k (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) (c.acctOrEmpty k).executable
      if a.lamports = 0 then none else some a := by
  simpa only [hw, true_and] using reap_lookup (ms := ms) (commitTx_writable_at_slot c ms sg t hw hj key nd)

theorem reap_readOnly {c ms sg t k} (ro : metaIsWritable ms k = false) :
    (reap ms (commitTx c ms sg t)).accts k = c.accts k := by
  simp [reap, commitTx_readOnly_eq c ms sg t ro, ro, Option.filter]
  cases c.accts k
  all_goals rfl

open Percolator.Verify.PromiseCoreWaveHandlersSimple in
/-- Close deletes the source and pays its full balance, even when the recipient aliases the signer. -/
theorem close_reaped {c ms sg ix p t hCpi} (bounds : AgaveTxBounds c ms sg ix)
    (op : byteArrayRead ix 0 = IxOp.closeAccount)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix p hCpi) = .ok () t) :
    ∃ b : Core.SimpleOps.CloseAccountAccs.Bundle c ms sg ix p, b.authorityKey ∈ sg ∧ b.accKey ≠ b.destKey ∧
      let next := reap ms (commitTx c ms sg t)
      next.accts b.accKey = none ∧ (next.acctOrEmpty b.destKey).lamports.toNat =
        (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat := by
  obtain ⟨o, code, h⟩ := routeOK bounds run
  cases PromiseLinkedCoreCpi.code_inj (p := .closeAccount) (code.symm.trans op)
  obtain ⟨b, sig, ne, wi, ⟨src, dst, hs, hd, zero, total⟩, -⟩ := handleCloseAccount_spec bounds
    (to_default (by cpi_free_loops : CpiHandlerFree (handleCloseAccount ACC_MEM_LO)) h)
  simp only [commitTx, commitAcctsGo_with_cpi] at hs hd
  change (commitTx c ms sg t).accts b.accKey = some src at hs
  change (commitTx c ms sg t).accts b.destKey = some dst at hd
  refine ⟨b, sig, ne, ?_, ?_⟩
  · exact (reap_lookup hs).trans (ite_eq_left ⟨wi, zero⟩)
  · rw [← total]
    have lookup := reap_lookup (ms := ms) hd
    split at lookup
    · simp [Chain.acctOrEmpty, lookup, ‹_ ∧ dst.lamports = 0›.2]
    · simp [Chain.acctOrEmpty, lookup]

/-- Reap between transactions, including before the next account parse. -/
inductive ReapedTrace (w : TypedWorld) : List StepRec → AccountDb → AccountDb → Prop where
  | refl (c) : ReapedTrace w [] c c
  | step {log c x raw kind} (tr : ReapedTrace w log c x) (run : TypedChainStep w kind x raw)
      (ms : List TxAccMeta) :
      ReapedTrace w (log ++ [⟨kind, x, reap ms raw⟩]) c (reap ms raw)

/-- Use the same account metadata for the dispatch, commit, and deletion pass. -/
theorem ReapedTrace.dispatch {w : TypedWorld} {log c x ms sg ix t hCpi} (tr : ReapedTrace w log c x)
    (bounds : AgaveTxBounds x ms sg ix) (pol : CpiPolicyAgave w.progId hCpi)
    (esc : Token2022NoOwnerEscalation w.progId hCpi)
    (sig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (scope : w.TxVaultScope x ms sg ix hCpi)
    (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi x ms sg ix w.progId hCpi) = .ok () t) :
    let next := reap ms (commitTx x ms sg t)
    ∃ o : LiveOp, byteArrayRead ix 0 = o.code ∧ ReapedTrace w (log ++ [⟨.live o, x, next⟩]) c next := by
  obtain ⟨o, code, h⟩ := routeOK bounds run
  exact ⟨o, code, tr.step (.live o x ms sg ix hCpi t bounds pol esc sig h (scope o t code run)) ms⟩

private theorem reap_inv {ms : List TxAccMeta} {w : TypedWorld} {c : AccountDb} (inv : w.Inv c)
    (dex : (reap ms c).accts w.dexKey ≠ none) (vault : (reap ms c).accts w.vaultKey ≠ none) : w.Inv (reap ms c) := by
  obtain ⟨d, v, hd, own, pda, buckets, hv, tok, mint, owner, del, cls, backed, mk, pf⟩ := inv
  have keep {k a} (h : c.accts k = some a) (live : (reap ms c).accts k ≠ none) : (reap ms c).accts k = some a := by
    rw [reap_lookup h] at live ⊢
    split at live
    · contradiction
    · rw [ite_eq_right ‹_›]
  exact ⟨d, v, keep hd dex, own, pda, buckets, keep hv vault, tok, mint, owner, del, cls, backed,
    fun k a h => mk k a (Option.filter_eq_some_iff.mp h).1, fun k a h => pf k a (Option.filter_eq_some_iff.mp h).1⟩

/-- Either the original market's rules and keys survive or a logged transaction ended its lifetime.
    Only the DEX and its token vault are required to persist. Market addresses can be reused. -/
theorem reaped_trace_safety {w : TypedWorld} {log c c'} (tr : ReapedTrace w log c c') (inv : w.Inv c)
    (live : ∀ r ∈ log, r.post.accts w.dexKey ≠ none ∧ r.post.accts w.vaultKey ≠ none) :
    w.Inv c' ∧ ∀ k a, c.accts k = some a → IsMktAcct w.progId a → (mktOf a).dex = w.dexKey →
      (∃ b, c'.accts k = some b ∧ IsMktAcct w.progId b ∧ (mktOf b).dex = w.dexKey ∧
        mktFrozenFields (mktOf b) = mktFrozenFields (mktOf a)) ∨
      ∃ r ∈ log, r.post.accts k = none ∨ ∃ b, r.post.accts k = some b ∧ IsRetiredAcct w.progId b := by
  induction tr with
  | refl => exact ⟨inv, fun _ a ha hm hd => .inl ⟨a, ha, hm, hd, rfl⟩⟩
  | @step log c x raw kind _ run ms ih =>
    obtain ⟨hx, prev⟩ := ih inv fun r hr => live r (List.mem_append_left _ hr)
    obtain ⟨hi, fr, -⟩ := run.facts (core_wave_handlers w) hx
    have last : (⟨kind, x, reap ms raw⟩ : StepRec) ∈ log ++ [⟨kind, x, reap ms raw⟩] := by simp
    obtain ⟨d, v⟩ := live _ last
    refine ⟨reap_inv hi d v, fun k a ha hm hd => ?_⟩
    rcases prev k a ha hm hd with ⟨b, hb, bm, bd, same⟩ | ⟨r, hr, ended⟩
    · obtain ⟨t, ht, kept⟩ := fr.2.1 k b hb bm bd
      have post := reap_lookup (ms := ms) ht
      split at post
      · exact .inr ⟨_, last, .inl post⟩
      rcases kept with ⟨tm, td, rules⟩ | retired
      · exact .inl ⟨t, post, tm, td, rules.trans same⟩
      · exact .inr ⟨_, last, .inr ⟨t, post, retired⟩⟩
    · exact .inr ⟨r, List.mem_append_left _ hr, ended⟩

/-! ## 4. User-level summaries of the compiled handler specs -/
section Simple
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
include bounds
/-- Op 0 `handleInitDex`: the admin signed, and the genesis DEX record is tagged and conserved. -/
theorem initDex_summary (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      (Dex.read t b.dexData).magic = MAGIC_DEX ∧ Conserved (Dex.read t b.dexData) := by
  obtain ⟨b, sig, _, _, _, _, _, record, cons⟩ := handleInitDex_spec bounds run
  exact ⟨b, sig, by rw [record], cons⟩

/-- Op 4 `handleUpdateOracle`: only the market's stored oracle authority, as a signer, can move
    the mark of an ACTIVE market, and only at a strictly newer slot. -/
theorem updateOracle_summary (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (old : ChainAcct),
      c.accts b.mktKey = some old ∧ (Market.readBytes old.data).oracleAuth = b.oracleAuthKey ∧
      b.oracleAuthKey ∈ signers ∧ (Market.readBytes old.data).status = STATUS_ACTIVE ∧
      (Market.readBytes old.data).lastOracleSlot < c.slot := by
  obtain ⟨b, old, hOld, hAuth, hSig, hAct, hSlot, _⟩ := handleUpdateOracle_spec bounds run
  exact ⟨b, old, hOld, hAuth, hSig, hAct, hSlot⟩

/-- Op 11 `handleTrade` (direct trade): the accounts supplied in the two authority slots (`ownerL`, `ownerS`)
    both signed, and the two portfolio keys differ. `handleTrade_spec` does NOT export that these signers
    equal the owners stored in the portfolios, so that equality is not claimed here. -/
theorem trade_summary {post : SvmState}
    (run : handleTrade ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    ∃ b : Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix p, b.ownerLKey ∈ signers ∧
      b.ownerSKey ∈ signers ∧ b.pflLKey ≠ b.pflSKey := by
  obtain ⟨b, hL, hS, _, hNe⟩ := handleTrade_spec bounds run
  exact ⟨b, hL, hS, hNe⟩
end Simple
section Vault
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include hB hPol hNe22
/-- Op 6 `handleDepositCollateral`: the authority in slot 2 signed, the amount is positive and the
    credited portfolio is bound to the DEX in slot 0. -/
theorem depositCollateral_summary
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧ 0 < byteArrayReadU64 ix 1 ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
  obtain ⟨b, auth, pos, link, _⟩ := handleDepositCollateral_spec hB hPol hNe22 run
  exact ⟨b, auth.signer, pos, link⟩

/-- Op 7 `handleWithdrawCollateral`: the portfolio OWNER (slot 2) signed, the amount fits in free
    capital, and initial margin is still covered after the debit. Like the deposit summary this needs
    the section hypotheses: transaction bounds, the CPI policy and `pid ≠ splToken2022ProgId`. -/
theorem withdrawCollateral_summary
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner = b.key 2 ∧
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
  obtain ⟨b, auth, _, owner, _, funded, margin, _⟩ := handleWithdrawCollateral_spec hB hPol hNe22 run
  exact ⟨b, auth.signer, owner, funded, margin⟩
end Vault
/-- Op 12 `handleLiquidate`, read off `handleLiquidate_spec` (the one symbolic execution of the handler). Every
    state below is the output of a handler step chained from `input` and `s`: the parsed accounts, the clock
    sample `slot`, the leg index `i` found for the market, and `settled`, the state after that leg is settled
    (the mode is instruction byte 1). `trail` and `trailCnt` (cursor and count of trailing accounts) are the
    outputs of the handler's own trailing-account block `liqTrail` on the instruction's account count and mode.
    The freshness loop succeeds on `fresh`, which is `settled` plus two stack frames, so (given the portfolio
    frame and stack room) every active non-flat leg of the victim was refreshed at `slot` before any fee or
    takeover. Liquidatable: a shortfall, or the `UInt64` sum capital + lock + PnL is below the cached MM.
    NOT claimed: `post` is not described, and the fee cap of `handleLiquidate_spec` is left out because that
    spec pins neither `maxFee` nor the transfer states. -/
theorem liquidate_summary {input : Ptr} {s post : SvmState} (run : handleLiquidate input s = .ok () post) :
    ∃ (dex mkt victim liqTok mint vault tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
      (parsed clockPost settled fresh afterFresh : SvmState) (slot i shortfall trailCnt : UInt64) (trail : Ptr),
      Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) parsed ∧
      Percolator.Core.Kernels.getClockSlot parsed = .ok slot clockPost ∧
      Core.Kernels.findLegLoop victim.dataPtr (clockPost.readU64 (mkt.dataPtr + Market.marketIdOff)) 0 clockPost =
        .ok i clockPost ∧
      Core.Kernels.settleAndRefreshLeg dex.dataPtr mkt.dataPtr victim.dataPtr i slot
        ((if ix.len > 1 then parsed.readU8 (ix.ptr + 1) else 0) == 0) clockPost = .ok shortfall settled ∧
      liqTrail (parsed.readU64 input) (if ix.len > 1 then parsed.readU8 (ix.ptr + 1) else 0) tokProg
        (liqArrState settled mkt) = .ok (trail, trailCnt) (liqArrState settled mkt) ∧
      fresh = liqFreshState settled mkt pid trail trailCnt ∧ Core.Kernels.checkAllLegsFreshLoop
        victim.dataPtr (settled.stackSp - 8 - 40) slot 0 false fresh = .ok () afterFresh ∧
      (portfolioLayout.frame victim.dataPtr → StackRoom fresh 192 → ∀ j : UInt64, j.toNat < 8 →
        (legAt fresh victim.dataPtr j).active ≠ 0 → (legAt fresh victim.dataPtr j).side ≠ SIDE_FLAT →
        (legAt fresh victim.dataPtr j).lastRefreshSlot = slot) ∧
      (0 < shortfall ∨ (PortfolioHeader.read settled victim.dataPtr).capital +
        (legAt settled victim.dataPtr i).lockedMm + (legAt settled victim.dataPtr i).posPnl <
        (legAt settled victim.dataPtr i).cachedMm) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParse, hClock, hFind, -, hSettle, hTrail, hFresh,
    -, -, hGuard, -⟩ := handleLiquidate_spec run
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hParse, hClock, hFind, hSettle, hTrail, rfl, hFresh,
    fun hl hr => checkAllLegsFreshLoop_snapshot (locked := false) hl hr hFresh, hGuard⟩

/-! ### Token-2022 guards -/
/-- `handleInitDex` rejects every mint carrying an accounting- or ABI-breaking Token-2022 extension
    (transfer fee, transfer hook, pausable, confidential transfer, mint close authority, ...). -/
theorem initDex_rejects_token2022_accounting_extensions :
    type_of% @handleInitDex_rejects_accounting_extensions := @handleInitDex_rejects_accounting_extensions
/-- Freeze guard: without the `allowFreeze` opt-in, the collateral-mint check run by `handleInitDex`
    accepts only a mint whose freeze-authority option tag (bytes 46..50) is `None`. -/
theorem collateral_mint_freeze_guard {mint tokProg : AccountView} {decimals : UInt8}
    {e₁ e₂ e₃ e₄ : UInt64} {s s' : SvmState}
    (run : Token2022.requireCollateralMint mint tokProg decimals false e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU32 (AccountView.dataPtr mint + 46) = 0 :=
  (Token2022Specs.requireCollateralMint_ok_iff.mp run).2.2.2.2.1 rfl

/-- The default CPI handler never lets a Token-2022 invocation escalate account ownership. -/
theorem default_cpi_no_token2022_owner_escalation (progId : Pubkey) :
    Token2022NoOwnerEscalation progId defaultCpiHandler := defaultCpiHandler_token2022NoOwnerEscalation progId

/-- Delegate guard: under the global invariant the vault token account is owned by the vault PDA
    itself and carries NO delegate, so no third party can move vault funds. -/
theorem vault_owned_by_pda_no_delegate {tw : TypedWorld} {c : AccountDb} (hInv : tw.Inv c) :
    ∃ vA, c.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 := by
  obtain ⟨_, vA, _, _, _, _, hV, _, _, hOwn, hDel, _⟩ := hInv
  exact ⟨vA, hV, hOwn, hDel⟩

/-- The delegate guard survives every compiled trace. -/
theorem compiled_trace_vault_no_delegate {tw : TypedWorld} {log : List StepRec} {c₀ cₙ : AccountDb}
    (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    ∃ vA, cₙ.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 :=
  vault_owned_by_pda_no_delegate (core_compiled_trace_preserves_globalInv tr h₀).1

/-! ## 5. Non-vacuous witness: a concrete `AccountDb` with a typed DEX record -/
/-- Concrete program id and DEX key of the witness. -/
def witnessProg : Pubkey := ⟨1, 2, 3, 4⟩
def witnessKey : Pubkey := ⟨5, 6, 7, 8⟩
/-- A 136-byte program-owned account whose first four bytes spell the DEX magic `PDEX`. -/
def witnessDexAcct : ChainAcct :=
  ⟨witnessKey, witnessProg, 1, ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩, false⟩
/-- The one-account database holding `witnessDexAcct`. -/
def witnessDb : AccountDb := WitnessAuto.mkChain 0 [witnessDexAcct]
theorem witness_isDexAcct : IsDexAcct witnessProg witnessDexAcct :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩
/-- `AbsRel` is inhabited on a concrete database, and its abstract world is not empty: the DEX map
    returns the typed record read from the account bytes. -/
theorem absRel_witness :
    AbsRel witnessProg witnessDb (abstractOf witnessProg witnessDb) ∧
    (abstractOf witnessProg witnessDb).dex witnessKey = some (dexOf witnessDexAcct) ∧
    (dexOf witnessDexAcct).magic = MAGIC_DEX :=
  ⟨absRel_abstractOf _ _, ((absRel_abstractOf _ _).dexRel _ _).mpr
    ⟨witnessDexAcct, rfl, witness_isDexAcct, rfl⟩, witness_isDexAcct.2.2⟩

end Percolator.Verify.PromiseCoreCompiledBridge

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCompiledBridge."
