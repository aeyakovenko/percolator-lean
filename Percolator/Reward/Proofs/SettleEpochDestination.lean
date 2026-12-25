import Percolator.Reward.Proofs.SettleEpochPromises
import LeanSVM.Verify.ExampleHistory

/-!
# The incinerator of a settlement in wrapped SOL, whatever is there

`destination_kept` speaks of a destination that the token program does not own. Here is the rest: the token program
writes the two lamports words and bytes of the source, so a destination that it does own keeps its data too. A history
of the model may hold such an account at the incinerator's address; on Solana there is none.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.SettleEpoch

open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.HandlerContract.Contract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerCpiWriteback
open Percolator Percolator.Reward Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.SettleEpoch
open LeanSVM.Verify.SplTransferAuto (splDelegateMem_frame)
open LeanSVM.Verify.SplTokenSpecs (memReadU64_eq_of_span)
open LeanSVM.Verify.SplMintTo (shows_of_bytes)
open LeanSVM.Verify.DslCreateRecord (commitIx_writable_slot)
open LeanSVM.Verify.ExampleHistory (committed_eq)

/-- The data of a destination that the token program owns is not written by an `UnwrapLamports`. -/
private theorem unwrap_data {mem mem' : UInt64 → UInt8} {inv : CpiInvocation} {c c' : Chain} {src dst auth : Pubkey}
    {amount : UInt64} (at_ : Presents mem inv splTokenProgId (SplUnwrap.data amount)
        (SplUnwrap.accounts src dst auth) c)
    (differ : src ≠ dst) (other : dst ≠ auth) (accepted : defaultCpiHandler mem inv = (0, mem'))
    (answered : Answered mem' inv splTokenProgId (SplUnwrap.accounts src dst auth) c c')
    (owned : (c.acctOrEmpty dst).owner = splTokenProgId) :
    (c'.acctOrEmpty dst).data = (c.acctOrEmpty dst).data := by
  obtain ⟨s, d, a, h⟩ := SplUnwrap.shown at_
  obtain ⟨ready, writes⟩ := SplUnwrap.inverted at_ h differ other accepted
  have srcLen : s.dataLen.toNat = 165 := h.srcAt.size.trans ready.source.2.1
  have srcMember : s ∈ inv.infos := h.infos ▸ List.mem_cons_self
  have dstMember : d ∈ inv.infos := h.infos ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have keys : memReadPubkey mem s.keyPtr ≠ memReadPubkey mem d.keyPtr := by
    rw [h.srcAt.key, h.dstAt.key]
    exact differ
  have between := at_.disjoint srcMember dstMember keys
  have ss := at_.slots s srcMember
  have sd := at_.slots d dstMember
  have sHigh := ss.high
  have dHigh := sd.high
  have offset (p : UInt64) (k : Nat) (fits : p.toNat + k < 2 ^ 64) : (p + UInt64.ofNat k).toNat = p.toNat + k := by
    have : (UInt64.ofNat k).toNat = k := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [u64_add_toNat_noWrap (by omega), this]
  have sixteen : (16 : UInt64).toNat = 16 := rfl
  have eight : (8 : UInt64).toNat = 8 := rfl
  have sData : s.dataPtr.toNat = s.lamportsPtr.toNat + 16 := by
    rw [ss.data, u64_add_toNat_noWrap (by omega), sixteen]
  have dData : d.dataPtr.toNat = d.lamportsPtr.toNat + 16 := by
    rw [sd.data, u64_add_toNat_noWrap (by omega), sixteen]
  have dLen : (d.lamportsPtr + 8).toNat = d.lamportsPtr.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by omega), eight]
  have at64 : (s.dataPtr + 64).toNat = s.dataPtr.toNat + 64 := offset s.dataPtr 64 (by omega)
  have at72 : (s.dataPtr + 72).toNat = s.dataPtr.toNat + 72 := offset s.dataPtr 72 (by omega)
  have at121 : (s.dataPtr + 121).toNat = s.dataPtr.toNat + 121 := offset s.dataPtr 121 (by omega)
  -- nothing of the destination's slot after its lamports is written
  have untouched : ∀ x : UInt64, d.lamportsPtr.toNat + 8 ≤ x.toNat →
      x.toNat < d.lamportsPtr.toNat + 16 + d.dataLen.toNat → mem' x = mem x := fun x low high => by
    have out : x.toNat < s.lamportsPtr.toNat ∨ s.lamportsPtr.toNat + 16 + 165 ≤ x.toNat := by omega
    rw [writes.frame x (fun inside => by
        unfold inSpan at inside
        omega) (fun inside => by
        unfold inSpan at inside
        omega) (fun inside => by
        unfold inSpan at inside
        omega)]
    refine splDelegateMem_frame (by omega) x (fun inside => ?_) (fun inside => ?_)
    · unfold inSpan at inside
      omega
    · unfold inSpanNat at inside
      omega
  have now : CpiAccountSnapshot.of (c'.acctOrEmpty dst) = { cpiSnapshot mem' d with key := pubkeyToBytes dst } := by
    refine answered 1 _ d rfl (h.infos ▸ rfl) rfl owned ?_
    refine (memReadU64_eq_of_span (by omega) fun x inside => ?_).trans (at_.lengths d dstMember).symm
    unfold inSpan at inside
    exact untouched x (by omega) (by omega)
  unfold CpiAccountSnapshot.of cpiSnapshot at now
  injection now with _ _ _ data
  have shows := shows_of_bytes data.symm
  refine byteArray_ext_of_read_eq (shows.1.symm.trans h.dstAt.size) fun i lt => ?_
  have inside : i < d.dataLen.toNat := by
    rw [shows.1]
    exact lt
  rw [← shows.2.read i lt, ← h.dstAt.bytes.read i (h.dstAt.size ▸ inside)]
  have at_i := offset d.dataPtr i (by omega)
  exact untouched _ (by omega) (by omega)

/-- After a settlement in wrapped SOL the incinerator is what it was, with no fewer lamports, whatever owns it. -/
theorem incinerator_kept (d : Call) (ok : d.ok) (sol : d.sol) (bids : d.epoch.before.totalBids ≠ 0) :
    ∃ l : UInt64, (d.c.acctOrEmpty d.burnTo.key).lamports.toNat ≤ l.toNat ∧
      d.committed.acctOrEmpty d.burnTo.key = { d.c.acctOrEmpty d.burnTo.key with lamports := l } := by
  by_cases own : (d.c.acctOrEmpty d.burnTo.key).owner ≠ splTokenProgId
  · exact destination_kept d ok bids own
  have owned : (d.c.acctOrEmpty d.burnTo.key).owner = splTokenProgId := Decidable.of_not_not own
  have done := tokensAreBurned d ok bids
  rw [ite_eq_left sol] at done
  have arrived : (d.committed.acctOrEmpty d.burnTo.key).lamports.toNat =
      (d.c.acctOrEmpty d.burnTo.key).lamports.toNat + d.epoch.before.totalBids.toNat := done.arrived owned
  have stays : (d.committed.acctOrEmpty d.burnTo.key).owner = splTokenProgId := done.stays owned
  have data : (d.committed.acctOrEmpty d.burnTo.key).data = (d.c.acctOrEmpty d.burnTo.key).data := by
    obtain ⟨x, a, b, r⟩ := ran d ok
    obtain ⟨_, total, _⟩ := r.fields
    obtain ⟨c₁, mem, inv, mem', wrote, presents, accepted, answered⟩ := r.took (by
      rw [total]
      exact bne_iff_ne.mpr bids)
    have program : x.key burnCall.progSlot = splTokenProgId := r.read.token
    have entries : ((burnCall.entries a d.c.slot b).list.map fun e => (x.key e.1, e.2)) =
        SplUnwrap.accounts d.escrow.key d.burnTo.key d.authority.key := by
      rw [← r.named.escrow, ← r.named.burnTo, ← r.named.authority]
      rfl
    rw [program, entries, r.bytes] at presents
    rw [program, entries] at answered
    have apart : ∀ i j : Fin 6, i ≠ j → x.key i ≠ x.key j := fun i j ne same => ne (r.injective same)
    have different : d.escrow.key ≠ d.burnTo.key ∧ d.burnTo.key ≠ d.authority.key := by
      rw [← r.named.escrow, ← r.named.burnTo, ← r.named.authority]
      exact ⟨apart _ _ (by decide), apart _ _ (by decide)⟩
    have held : c₁.acctOrEmpty d.burnTo.key = d.c.acctOrEmpty d.burnTo.key := by
      rw [← r.named.burnTo]
      refine wrote.others _ ?_
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨apart _ _ (by decide), apart _ _ (by decide)⟩
    simp only [sol, ↓reduceIte] at presents
    have op : mem inv.dataPtr ∈ modelledTokenOps := by
      obtain ⟨_, _, _, shown⟩ := SplUnwrap.shown presents
      rw [shown.op]
      decide
    rw [d.policy.token_call presents.program op] at accepted
    exact (unwrap_data presents different.1 different.2 accepted answered (held ▸ owned)).trans
      (congrArg ChainAcct.data held)
  have flag : (d.committed.acctOrEmpty d.burnTo.key).executable = (d.c.acctOrEmpty d.burnTo.key).executable := by
    obtain ⟨post, is⟩ := committed_eq ok
    rw [is]
    cases passed : metaIsWritable d.metas d.burnTo.key with
    | true =>
      obtain ⟨_, _, -, -, written⟩ := commitIx_writable_slot d.c d.metas d.sg post passed
      simp only [Chain.acctOrEmpty, written]
      rfl
    | false =>
      unfold Chain.acctOrEmpty
      rw [Handler.commitIx_untouched post d.burnTo.key passed]
  have name : (d.committed.acctOrEmpty d.burnTo.key).key = (d.c.acctOrEmpty d.burnTo.key).key :=
    (HandlerCpiWriteback.acctOrEmpty_key _ _).trans (HandlerCpiWriteback.acctOrEmpty_key _ _).symm
  refine ⟨(d.committed.acctOrEmpty d.burnTo.key).lamports, by omega, ?_⟩
  have owner := stays.trans owned.symm
  revert name owner data flag
  generalize d.committed.acctOrEmpty d.burnTo.key = after
  generalize d.c.acctOrEmpty d.burnTo.key = before
  intro data flag name owner
  cases after
  cases before
  simp only at name owner data flag
  subst name owner data flag
  rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Reward.Proofs.SettleEpoch.incinerator_kept"

end Percolator.Reward.Proofs.SettleEpoch
