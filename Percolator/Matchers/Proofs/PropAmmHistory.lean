import LeanSVM.Verify.TransactionStepCpi
import Percolator.Matchers.Proofs.PropAmmQuote
import Percolator.Matchers.Proofs.PropAmmSetup

/-! # What the owner of a context can rely on over a history -/
set_option autoImplicit false

namespace Percolator.PropAmm.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.VerifiedHandler Percolator Percolator.PropAmm Percolator.PropAmm.Audit
open Percolator.Declared

/-- The second byte of a little-endian `u32`. -/
theorem second_byte (b0 b1 b2 b3 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)) >>> 8).toUInt8 = b1 := by
  apply UInt8.toBitVec_inj.mp
  ext i h
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  revert h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega

/-- What no call of the program touches. -/
structure Keeps (old new : ByteArray) : Prop where
  marker : byteArrayReadU32 new 0 = byteArrayReadU32 old 0
  owner : (view new).owner = (view old).owner
  count : (view new).allowedCount = (view old).allowedCount
  list : ∀ i < 8, byteArrayReadU64 new (208 + 8 * i) = byteArrayReadU64 old (208 + 8 * i)

theorem Keeps.refl (data : ByteArray) : Keeps data data := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Keeps.of_update (d : Audit.Update) (effect : d.Effect) : Keeps d.context.old.data d.context.new.data := by
  obtain ⟨marker, settings, -⟩ := effect
  refine ⟨marker, by rw [settings], by rw [settings], fun i low => ?_⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  · exact (congrArg Context.market0 settings :)
  · exact (congrArg Context.market1 settings :)
  · exact (congrArg Context.market2 settings :)
  · exact (congrArg Context.market3 settings :)
  · exact (congrArg Context.market4 settings :)
  · exact (congrArg Context.market5 settings :)
  · exact (congrArg Context.market6 settings :)
  · exact (congrArg Context.market7 settings :)
  · omega

theorem Keeps.of_quote (d : Audit.Quote) (record : IsContext d.context.old d.pid) (effect : d.Effect) :
    Keeps d.context.old.data d.context.new.data := by
  obtain ⟨marker, -, -, -, -, words⟩ := effect
  have tagged : byteArrayReadU32 d.context.old.data 0 = Context.marker := record.2.2.2
  refine ⟨marker.trans tagged.symm, ?_, ?_, fun i low => ?_⟩
  · have w0 := words 0 (by omega)
    have w1 := words 1 (by omega)
    have w2 := words 2 (by omega)
    have w3 := words 3 (by omega)
    change Pubkey.mk _ _ _ _ = Pubkey.mk _ _ _ _
    change byteArrayReadU64 d.context.new.data 144 = byteArrayReadU64 d.context.old.data 144 at w0
    change byteArrayReadU64 d.context.new.data 152 = byteArrayReadU64 d.context.old.data 152 at w1
    change byteArrayReadU64 d.context.new.data 160 = byteArrayReadU64 d.context.old.data 160 at w2
    change byteArrayReadU64 d.context.new.data 168 = byteArrayReadU64 d.context.old.data 168 at w3
    have at0 : ((0 : UInt64) + 144).toNat = 144 := rfl
    rw [at0]
    simp only [Nat.reduceAdd, w0, w1, w2, w3]
  · have w7 := words 7 (by omega)
    change byteArrayReadU64 d.context.new.data 200 = byteArrayReadU64 d.context.old.data 200 at w7
    have low := congrArg UInt64.toUInt32 w7
    rw [← byteArrayReadU32_eq_u64_toUInt32, ← byteArrayReadU32_eq_u64_toUInt32] at low
    have at1 := congrArg (fun u : UInt32 => (u >>> 8).toUInt8) low
    simp only [byteArrayReadU32, second_byte] at at1
    exact at1
  · have := words (8 + i) (by omega)
    rwa [show 144 + 8 * (8 + i) = 208 + 8 * i by omega] at this

/-- One entry of a history keeps them, and keeps the account a context. -/
theorem context_step (dep : Deployment) (entryIs : dep.entrypoint = entry) (c c' : Chain) (e : TxEntry) (k : Pubkey)
    (context : IsContext (c.acctOrEmpty k) dep.progId) (step : EntryStep dep c e c') :
    IsContext (c'.acctOrEmpty k) dep.progId ∧ Keeps (c.acctOrEmpty k).data (c'.acctOrEmpty k).data := by
  obtain ⟨live, owned, size, tagged⟩ := context
  cases e with
  | other p =>
    cases step with
    | other notOurs rules _ =>
      cases get : c.accts k with
      | none => exact absurd (by simp [Chain.acctOrEmpty, get]) live
      | some a =>
        have was : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, get]
        rw [was] at live owned size tagged ⊢
        obtain ⟨lam, more, is⟩ := rules.ownerRule k a get (by rw [owned]; exact notOurs.symm)
        have now : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, is]
        rw [now]
        refine ⟨⟨fun zero => live (UInt64.toNat_inj.mp ?_), owned, size, tagged⟩, .refl _⟩
        change lam = 0 at zero
        rw [zero] at more
        exact Nat.le_zero.mp more
  | ours ms sg ix calls =>
    have keep : ∀ (data : ByteArray), c'.acctOrEmpty k = { c.acctOrEmpty k with data := data } →
        data.size = (c.acctOrEmpty k).data.size → Keeps (c.acctOrEmpty k).data data →
        IsContext (c'.acctOrEmpty k) dep.progId ∧ Keeps (c.acctOrEmpty k).data (c'.acctOrEmpty k).data := by
      intro data is length kept
      rw [is]
      exact ⟨⟨live, owned, length.trans size, kept.marker.trans tagged⟩, kept⟩
    have other : c'.acctOrEmpty k = c.acctOrEmpty k → _ := fun is => keep _ (by rw [is]) rfl (.refl _)
    obtain ⟨bounds, ran⟩ := step.ranCalling
    rw [entryIs] at ran
    have ran : RanCalling (CheckedDispatch.dispatchRows rows PErr.invalidInstruction) c ms sg ix dep.progId c'
        calls := table ▸ ran
    obtain ⟨data, handler, member, -⟩ := RanCalling.row bounds ran unique
    have attempt := Attempt.ofStep step data
    rw [entryIs] at attempt
    obtain ⟨a, cIs, pidIs, -, ixIs, -, ok, done, -⟩ := attempt
    have op : byteArrayRead ix 0 = 0 ∨ byteArrayRead ix 0 = 1 ∨ byteArrayRead ix 0 = 2 := by
      simpa [rows] using List.mem_map_of_mem (f := Prod.fst) member
    have again : ∀ (o : UInt8) (n : Nat), byteArrayRead ix 0 = o →
        (∀ d : Attempt entry o 0, d.ok → d.metas.length = n) →
        ∃ d : Attempt entry o n, d.ok ∧ d.c = c ∧ d.committed = c' ∧ d.pid = dep.progId := by
      intro o n is exactly
      subst is
      exact ⟨⟨a.c, a.pid, a.sg, a.ix, a.metas, a.cpi, a.linked, a.returns, Nat.le_of_eq (exactly a ok).symm, a.fits,
        a.opcode, a.policy, a.unlinked⟩, ok, cIs, done, pidIs⟩
    rcases op with h | h | h
    · obtain ⟨d, ok, cd, done, pd⟩ := again 0 _ h init_exactly
      subst cd done
      obtain ⟨-, data, only, -⟩ := initEffect d ok
      have record := ((initExactlyWhenAllowed.2 d).mp ok).2.2.2.2.2.1
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, -, olds⟩
      · exact other is
      · have blank : byteArrayReadU32 (d.c.acctOrEmpty k).data 0 = 0 := olds ▸ record.2.2.2
        rw [tagged] at blank
        exact absurd blank (by decide)
    · obtain ⟨d, ok, cd, done, pd⟩ := again 1 _ h update_exactly
      subst cd done
      obtain ⟨effect, data, only, -⟩ := Proofs.effect d ok
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ data.2.2) (olds ▸ Keeps.of_update d effect)
    · obtain ⟨d, ok, cd, done, pd⟩ := again 2 _ h quote_exactly
      subst cd done
      have record := ((quoteExactlyWhenAllowed.2 d).mp ok).2.2.2.2.1
      obtain ⟨effect, data, only, -⟩ := quoteEffect d ok
      rcases on_key d ok 0 k data only with ⟨-, is⟩ | ⟨-, is, olds⟩
      · exact other is
      · exact keep _ is (olds ▸ data.2.2) (olds ▸ Keeps.of_quote d record effect)

theorem ownerStays : Audit.OwnerStays := by
  intro dep c c' history entryIs path k context
  have kept := along_record dep.progId k (fun data => Keeps (c.acctOrEmpty k).data data)
    (fun a e b step isContext same => by
      obtain ⟨after, more⟩ := context_step dep entryIs a b e k isContext step
      exact ⟨after, more.marker.trans same.marker, more.owner.trans same.owner, more.count.trans same.count,
        fun i low => (more.list i low).trans (same.list i low)⟩)
    path context (.refl _)
  exact ⟨kept.1, kept.2.owner, kept.2.count, kept.2.list⟩

end Percolator.PropAmm.Proofs
