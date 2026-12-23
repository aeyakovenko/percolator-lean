import Percolator.Audit.ProgramInstancesMatchersWitness
import Percolator.Audit.ProgramInstancesOracleAmm

/-!
# Percolator.Audit.ProgramInstancesMatchersCpiWitness

Non-vacuity of `ProgramContract.CalleeStep.cpi` for PropAMM and OracleAmmMatcher.
- PropAMM: from genesis, a System instruction and then a quote entered by CPI.
- OracleAmmMatcher: a quote entered by CPI from a state satisfying `Inv`.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslLiveness
open Percolator Percolator.Matchers.Impl Percolator.Matchers.Audit Percolator.Matchers.Proofs

/-- **PropAMM trace from genesis with a CPI entry.** The states of `prop_outside_quote_trace`, with
    the quote taken as a `cpi` step. -/
theorem prop_cpi_quote_trace :
    ∃ (pid key : Pubkey) (v : PropPin) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (c1 c2 c3 : Chain),
      let K := propContract pid key v
      K.Genesis c1 ∧ byteArrayRead ix 0 = 2 ∧
      K.CalleeStep (fun _ => False) (fun _ => False) (fun _ => True) c2 (.tx ms sg ix) c3 ∧
      ReachChain (K.CalleeStep (fun _ => False) (fun _ => False) (fun _ => True)) c1 c3
        [.externalBenign, .tx ms sg ix] ∧
      PropBound pid key v c3 := by
  obtain ⟨pid, key, _, v, ms, sg, ix, c1, c2, c3, hGen, _, _, _, _, _, hOp, hOut, hTx, _⟩ :=
    prop_outside_quote_trace
  cases hTx with
  | tx _ _ _ adm _ ok =>
    have hCpi : (propContract pid key v).CalleeStep (fun _ => False) (fun _ => False)
        (fun _ => True) c2 (.tx ms sg ix)
        ((plainProgram Percolator.Matcher.dispatch).run c2 pid ms sg ix) := .cpi _ _ _ _ adm ok
    have hReach := ReachChain.cons (.top hOut) (ReachChain.single hCpi)
    exact ⟨pid, key, v, ms, sg, ix, c1, c2, _, hGen, hOp, hCpi, hReach,
      prop_cpi_binding_trace hGen hReach⟩

/-- **OracleAmmMatcher quote entered by CPI** from a state satisfying `Inv`, with a positive fill. -/
theorem oracleAmm_cpi_quote_nonempty : ∃ c pid ctx rest sg ix,
    let ms : List TxAccMeta := ctx :: rest
    let v := ammPinOf (c.acctOrEmpty ctx.key).data
    let K := oracleAmmContract pid ctx.key v
    let c' := (plainProgram Percolator.OracleAmmMatcher.dispatch).run c pid ms sg ix
    K.Inv c ∧ byteArrayRead ix 0 = 2 ∧
      K.CalleeStep (fun _ => False) (fun _ => False) (fun _ => True) c (.tx ms sg ix) c' ∧
      0 < readQuoteQty (c'.acctOrEmpty ctx.key).data 0 ∧ AmmBound pid ctx.key v c' := by
  obtain ⟨c, pid, ctx, rest, sg, ix, hInv, adm, _, hOp, ok, _, hQty⟩ := oracleAmm_quote_nonempty
  have hStep : (oracleAmmContract pid ctx.key (ammPinOf (c.acctOrEmpty ctx.key).data)).CalleeStep
      (fun _ => False) (fun _ => False) (fun _ => True) c (.tx (ctx :: rest) sg ix)
      ((plainProgram Percolator.OracleAmmMatcher.dispatch).run c pid (ctx :: rest) sg ix) :=
    .cpi _ _ _ _ adm ok
  exact ⟨c, pid, ctx, rest, sg, ix, hInv, hOp, hStep, hQty,
    (oracleAmmContract _ _ _).calleeStep_inv hInv hStep⟩

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
