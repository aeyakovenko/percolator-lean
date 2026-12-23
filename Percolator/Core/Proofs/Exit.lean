import Percolator.Core.Audit.Exit
import Percolator.Core.Proofs.Program
import Percolator.Core.Proofs.ExactSteps
import Percolator.Core.Proofs.Booked
import Percolator.Core.Proofs.ResolveStep

/-! # Nobody's money gets stuck: winding down, resolving and claiming -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.Exit
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Exact Percolator.Core.Audit.Exit ConstructiveChainAuto
open Percolator.Core.Audit.Resolve (Fits Covered Room settled handOn looseBuffer looseToInsurance ResolveCall ClaimCall)
open Percolator.Core.Audit.Cranks (WindDown)

/-- A call of one entry that succeeds is a call of the program. -/
theorem of_call {entry : Ptr → SolanaM Unit} {op : UInt8} {n m : Nat} {c' : Chain}
    (routed : Attempt.Routes Percolator.Core.program op entry) (d : Attempt entry op n) (nobody : d.sg = [])
    (ok : d.ok) (rest : Unsigned d.pid d.after m c') : Unsigned d.pid d.c (m + 1) c' := by
  let p : Attempt Percolator.Core.program op 0 :=
    { c := d.c, pid := d.pid, sg := d.sg, ix := d.ix, metas := d.metas, cpi := d.cpi, linked := d.linked,
      returns := d.returns, enough := Nat.zero_le _, fits := d.fits, opcode := d.opcode, policy := d.policy,
      unlinked := d.unlinked }
  have same : Percolator.Core.program ACC_MEM_LO p.start = entry ACC_MEM_LO d.start :=
    routed d.c d.metas d.sg d.ix d.pid d.start d.fits rfl d.opcode.1 d.opcode.2
  have pOk : p.ok := by
    obtain ⟨post, run⟩ := ok
    exact ⟨post, same.trans run⟩
  have committed : p.committed = d.committed := by
    unfold Attempt.committed
    rw [same]
  have after : p.after = d.after := by
    unfold Attempt.after
    rw [same, committed]
  refine Unsigned.step p (pid := d.pid) rfl nobody pOk ?_
  rw [after]
  exact rest

/-- The account of one instruction. -/
def writable (k : Pubkey) : TxAccMeta := ⟨k, true⟩

/-- What the calls of the way out need of the chain, and keep. -/
structure Ready (c : Chain) (pid dex vault : Pubkey) : Prop where
  sane : Sane c pid dex
  exact : ExactCounts c pid dex
  backed : VaultCovers c pid dex vault
  token : (c.acctOrEmpty vault).data.size = 165
  few : tokens c vault < most
  sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH

theorem setup {c : Chain} {pid : Pubkey} {metas : List TxAccMeta} {ix : ByteArray}
    (sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH) (count : metas.length ≤ 2)
    (small : ix.size ≤ 2) (keys : (metas.map TxAccMeta.key).Nodup) : AgaveTxBounds c metas [] ix :=
  LocalTxSetup.bounds (progId := pid)
    ⟨fun _ _ => sizes _, Nat.le_trans count (by decide), Nat.le_trans small (by decide), keys⟩

/-- A call that changes only the data of records, not their length, and books the money, keeps the chain ready. -/
theorem Ready.step {c c' : Chain} {pid dex vault : Pubkey} (r : Ready c pid dex vault) {mine : List Pubkey}
    (once : mine.Nodup) (records : ∀ k ∈ mine, MarketOf c pid dex k ∨ PortfolioOf c pid dex k)
    (only : ∀ k ∉ mine, c'.acctOrEmpty k = c.acctOrEmpty k)
    (length : ∀ k ∈ mine, (c'.acctOrEmpty k).data.size = (c.acctOrEmpty k).data.size)
    (sane : Sane c' pid dex) (counts : ExactCounts c' pid dex) (booked : MoneyBooked pid dex vault mine c c') :
    Ready c' pid dex vault := by
  have notVault : vault ∉ mine := fun m => by
    have size := r.token
    rcases records vault m with h | h
    · exact absurd (size.symm.trans h.2.1) (by decide)
    · exact absurd (size.symm.trans h.2.1) (by decide)
  have same := only vault notVault
  refine ⟨sane, counts, Booked.balanced_keeps once booked r.backed, same ▸ r.token, ?_, fun k => ?_⟩
  · have eq : tokens c' vault = tokens c vault := by
      unfold tokens
      rw [same]
    exact eq ▸ r.few
  by_cases m : k ∈ mine
  · rw [length k m]
    exact r.sizes k
  · rw [only k m]
    exact r.sizes k

/-- The money of one market is within the vault. -/
theorem market_money {c : Chain} {pid dex vault k : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex k) :
    let m := marketAt c k
    m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat < most := by
  intro m
  have all := r.backed [k] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
  have one : owedByAll c pid dex [k] = m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat +
      m.buffer.toNat := by
    have eq : owedBy c pid dex k = m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat +
        m.buffer.toNat := ite_eq_left is
    simp [owedByAll, eq]
  have few := r.few
  omega

theorem room {m : Rec.Market}
    (money : m.realizedPool.toNat + m.insurance.toNat + m.rewardAccrued.toNat + m.buffer.toNat < most) : Room m := by
  have loose : (looseBuffer m).toNat ≤ m.buffer.toNat := by
    unfold looseBuffer
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have to : (looseToInsurance m).toNat ≤ (looseBuffer m).toNat := by
    unfold looseToInsurance
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have le : (looseToInsurance m) ≤ looseBuffer m := UInt64.le_iff_toNat_le.mpr to
  have sub := UInt64.toNat_sub_of_le _ _ le
  unfold most at money
  unfold Room Fits
  split <;> omega

/-! ### Op 14: wind down -/

theorem windDown {c : Chain} {pid dex vault mkt : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (active : (marketAt c mkt).status = STATUS_ACTIVE)
    (stale : (marketAt c mkt).lastOracleSlot.toNat + (marketAt c mkt).maxStaleness.toNat < c.slot.toNat) :
    ∃ d : WindDown, d.c = c ∧ d.pid = pid ∧ d.sg = [] ∧ d.ok ∧ Ready d.after pid dex vault ∧
      d.after.slot = c.slot ∧ MarketOf d.after pid dex mkt ∧
      marketAt d.after mkt = { marketAt c mkt with status := STATUS_WINDDOWN } ∧
      ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have fits : AgaveTxBounds c [writable mkt] [] (ByteArray.mk #[IxOp.startWindDown]) :=
    setup (pid := pid) r.sizes (by simp) (by decide) (by simp)
  let d : WindDown := {
    c := c, pid := pid, sg := [], ix := ByteArray.mk #[IxOp.startWindDown], metas := [writable mkt],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  have lives := r.sane.2.2.2 mkt (.inl is)
  have record : Audit.Cranks.MarketAt d.mkt.old d.pid := ⟨lives, is.1, is.2.1, is.2.2.1⟩
  have up : d.mkt.writable := by
    change metaIsWritable [writable mkt] mkt = true
    simp [metaIsWritable, writable]
  have ok : d.ok := (Cranks.windDown_works d).mpr ⟨rfl, rfl, up, record, active, stale⟩
  obtain ⟨now, data, after, only⟩ := Cranks.windDown_effect d ok
  have out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only fun h => ne (List.mem_singleton.mp h)
  have moved : marketAt d.after mkt = { marketAt c mkt with status := STATUS_WINDDOWN } := now
  have size : (d.after.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := data.2.2
  have ready : Ready d.after pid dex vault := by
    refine r.step (mine := [mkt]) (by simp) (fun k m => .inl (List.mem_singleton.mp m ▸ is))
      (fun k out' => out k (by simpa using out')) (fun k m => List.mem_singleton.mp m ▸ size)
      (Cranks.windDown_sane d ok dex r.sane) (Exact.windDown_keeps d ok dex r.sane r.exact)
      (Cranks.windDown_money d ok dex vault)
  refine ⟨d, rfl, rfl, rfl, ok, ready, ?_, ?_, moved, out⟩
  · rw [d.after_eq ok]
    unfold Attempt.committed
    obtain ⟨post, run⟩ := ok
    rw [run]
    rfl
  · have owner : (d.after.acctOrEmpty mkt).owner = pid := after.2.1
    refine ⟨owner, after.2.2.1, after.2.2.2, ?_⟩
    rw [moved]
    exact is.2.2.2

private theorem sum_zero_list : ∀ {l : List Nat}, (∀ n ∈ l, n = 0) → l.sum = 0
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.sum_cons, h x (List.mem_cons_self ..), sum_zero_list fun n m => h n (List.mem_cons_of_mem _ m)]

private theorem sum_zero {c : Chain} {ps : List Pubkey} {k : Pubkey} {f : Rec.Leg → Nat}
    (none : ∀ p ∈ ps, ∀ x ∈ ((positions c p).filter (·.market = k)).map f, x = 0) : heldIn c ps k f = 0 := by
  unfold heldIn
  refine sum_zero_list fun n m => ?_
  obtain ⟨p, mem, rfl⟩ := List.mem_map.mp m
  exact sum_zero_list (none p mem)

/-! ### Op 16: resolve -/

theorem resolve {c : Chain} {pid dex vault mkt : Pubkey} (r : Ready c pid dex vault) (is : MarketOf c pid dex mkt)
    (winding : (marketAt c mkt).status = STATUS_WINDDOWN)
    (holders : List Pubkey) (covered : ∀ p, PortfolioOf c pid dex p → (∃ l ∈ positions c p, l.market = mkt) →
      p ∈ holders)
    (flat : ∀ p, PortfolioOf c pid dex p → ∀ l ∈ positions c p, l.market = mkt → l.side = SIDE_FLAT) :
    ∃ d : ResolveCall, d.c = c ∧ d.pid = pid ∧ d.sg = [] ∧ d.ok ∧ Ready d.after pid dex vault ∧
      MarketOf d.after pid dex mkt ∧ (marketAt d.after mkt).status = STATUS_RESOLVED ∧
      ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have fits : AgaveTxBounds c [writable mkt] [] (ByteArray.mk #[IxOp.resolveMarket]) :=
    setup (pid := pid) r.sizes (by simp) (by decide) (by simp)
  let d : ResolveCall := {
    c := c, pid := pid, sg := [], ix := ByteArray.mk #[IxOp.resolveMarket], metas := [writable mkt],
    cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none, enough := Nat.le_refl _, fits := fits,
    opcode := by decide, policy := defaultCpiHandler_satisfies_cpiPolicyNested _, unlinked := unlinked_nil }
  -- nothing is left to count
  obtain ⟨ps, once, are, all, counted⟩ := r.exact.1
  have zero : ∀ f : Rec.Leg → Nat, (∀ l : Rec.Leg, l.side = SIDE_FLAT → l.rawBasis = 0 → f l = 0) →
      heldIn c ps mkt f = 0 := by
    intro f none
    refine sum_zero fun p mem x mx => ?_
    obtain ⟨l, has, rfl⟩ := List.mem_map.mp mx
    obtain ⟨has, here⟩ := List.mem_filter.mp has
    have here : l.market = mkt := by simpa using here
    have side := flat p (are p mem) l has here
    exact none l side ((((r.sane.2.1 p (are p mem)).2.2.2 l has).2.2.2.2.1).mp side)
  have old := counted mkt is
  unfold Counted at old
  obtain ⟨long, short, count⟩ := old
  have longZ : (marketAt c mkt).rawBasisLong = 0 := by
    refine UInt64.toNat_inj.mp (long.symm.trans (zero _ fun l _ raw => ?_))
    simp [units, raw]
  have shortZ : (marketAt c mkt).rawBasisShort = 0 := by
    refine UInt64.toNat_inj.mp (short.symm.trans (zero _ fun l _ raw => ?_))
    simp [units, raw]
  have countZ : (marketAt c mkt).activeLegs = 0 := by
    refine UInt64.toNat_inj.mp (count.symm.trans (zero _ fun l side _ => ?_))
    simp [side]
  have limits := r.sane.2.2.1 mkt is
  have oiL : (marketAt c mkt).oiLong = 0 := by
    have le := UInt64.le_iff_toNat_le.mp limits.2.2.2.1
    rw [longZ] at le
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp le)
  have oiS : (marketAt c mkt).oiShort = 0 := by
    have le := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.1
    rw [shortZ] at le
    exact UInt64.toNat_inj.mp (Nat.le_zero.mp le)
  have lives := r.sane.2.2.2 mkt (.inl is)
  have record : Audit.Resolve.MarketAt d.mkt.old d.pid := ⟨lives, is.1, is.2.1, is.2.2.1⟩
  have up : d.mkt.writable := by
    change metaIsWritable [writable mkt] mkt = true
    simp [metaIsWritable, writable]
  have money := market_money r is
  have ok : d.ok := Audit.Resolve.resolve_works d
    ⟨rfl, rfl, up, record, winding, oiL, oiS, longZ, shortZ, countZ, fun _ => room money⟩
  obtain ⟨now, data, after, only⟩ := Audit.Resolve.resolve_effect d ok
  have out : ∀ k, k ≠ mkt → d.after.acctOrEmpty k = c.acctOrEmpty k := fun k ne =>
    d.after_of_onlyChanges ok only fun h => ne (List.mem_singleton.mp h)
  have size : (d.after.acctOrEmpty mkt).data.size = (c.acctOrEmpty mkt).data.size := data.2.2
  have ready : Ready d.after pid dex vault := by
    refine r.step (mine := [mkt]) (by simp) (fun k m => .inl (List.mem_singleton.mp m ▸ is))
      (fun k out' => out k (by simpa using out')) (fun k m => List.mem_singleton.mp m ▸ size)
      (Proofs.Resolve.resolve_keepsSane d ok dex r.sane) (Exact.resolve_keeps d ok dex r.sane r.exact)
      (Audit.Resolve.resolve_money d ok dex vault)
  have moved : marketAt d.after mkt = settled d.resolved := now
  have kept : (settled d.resolved).status = STATUS_RESOLVED ∧ (settled d.resolved).dex = (marketAt c mkt).dex := by
    unfold settled handOn ResolveCall.resolved
    split <;> (try split) <;> exact ⟨rfl, rfl⟩
  refine ⟨d, rfl, rfl, rfl, ok, ready, ⟨after.2.1, after.2.2.1, after.2.2.2, ?_⟩, moved ▸ kept.1, out⟩
  rw [moved, kept.2]
  exact is.2.2.2

end Percolator.Core.Proofs.Exit
