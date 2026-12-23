import Percolator.Audit.ProgramInstancesMatchersWitness

/-!
# Percolator.Audit.ProgramInstancesMatchersCpiWitness

Non-vacuity of `ProgramContract.CalleeStep.cpi` for PropAMM: from genesis, a System
instruction and then a quote entered by CPI.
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

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
