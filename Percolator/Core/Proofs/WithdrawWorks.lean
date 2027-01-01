import Percolator.Core.Proofs.WithdrawCollateral
import Percolator.Core.Proofs.VaultPays
import LeanSVM.Verify.TransactionHandlerWorks

/-! A withdrawal works: sentences 2 and 3 of `Audit/WithdrawCollateral.lean`. -/
namespace Percolator.Core.Proofs.Withdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract
open Percolator Percolator.Core Percolator.Core.Audit.Positions Percolator.Core.Audit.Withdraw
open Percolator.Core.Impl Percolator.Core.Impl.Withdraw Percolator.Core.Impl.Withdraw.Withdraw

private theorem sizeOf {n : Nat} {u : UInt64} (h : n = u.toNat) : UInt64.ofNat n = u := by
  rw [h, UInt64.ofNat_toNat]

/-- A record of the program passes its check. -/
theorem record {x : Inputs (Fin 7)} {i : Fin 7} {size : UInt64} {tag : UInt32} {spec : AccountSpec (Fin 7)}
    (is : IsRecord (x.acct i) x.pid size tag) (writable : spec.writable = true → x.writable i = true)
    (signer : spec.signer = false) (owner : spec.owner = .program) (min : spec.minSize = size)
    (exact_ : spec.exactSize = some size) (magic : spec.magic = none) (tagIs : spec.tag = some (0, tag)) :
    spec.Sat x i := by
  obtain ⟨live, mine, sized, marker⟩ := is
  refine ⟨writable, fun h => absurd (signer.symm.trans h) Bool.false_ne_true, by
      rw [owner]
      exact mine, fun _ => ?_,
    fun _ _ h => absurd (magic.symm.trans h) nofun, fun off e h => ?_, fun _ => live, fun n h => ?_⟩
  · rw [min, sizeOf sized]
    exact UInt64.le_refl _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (tagIs.symm.trans h))
    exact marker
  · obtain rfl := Option.some.inj (exact_.symm.trans h)
    exact sizeOf sized

theorem specs (d : Call) (a : d.Allowed) : ∀ p ∈ (withdraw d.c.slot).specs, p.2.Sat (seenBy d) p.1 := by
  obtain ⟨⟨-, -, writable, destWritable, vaultWritable, isDex, isPfl, -, -, signed, -⟩, -⟩ := a
  intro p hp
  simp only [withdraw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact record (i := dex) isDex nofun rfl rfl rfl rfl rfl rfl
  · exact record (i := pfl) isPfl (fun _ => writable) rfl rfl rfl rfl rfl rfl
  · exact ⟨nofun, fun _ => decide_eq_true signed, trivial, fun h => absurd h (by decide), nofun, nofun, nofun, nofun⟩
  · exact ⟨fun _ => destWritable, nofun, trivial, fun h => absurd h (by decide), nofun, nofun, nofun, nofun⟩
  · exact ⟨fun _ => vaultWritable, nofun, trivial, fun h => absurd h (by decide), nofun, nofun, nofun, nofun⟩

theorem works_of (d : Call) (a : d.Allowed) (tokens : d.TokensReady)
    (sound : ((d.metas.take 7).map (·.key)).Nodup →
      ∀ j < MAX_LEGS.toNat, SoundPlace (seenBy d).rest (Audit.positionIn d.pfl.old.data j)) : d.ok := by
  have a' := a
  obtain ⟨⟨unique, long, -, destWritable, vaultWritable, -, -, dexIs, ownerIs, -, vaultIs, mintIs, tokenIs, destLives,
    vaultLives, some_, free, room⟩, margin, settled, priced, places⟩ := a
  obtain ⟨facts, offCurve, address⟩ := tokens
  have linked : Linked (seenBy d) :=
    ⟨dexIs, ownerIs, mintIs.symm, vaultIs.symm, destLives, vaultLives, some_⟩
  have ready : ∀ j < MAX_LEGS.toNat, isOpen (Audit.positionIn d.pfl.old.data j) = true →
      HasReadyMarket d.c.slot d.pid (seenBy d).rest (Audit.positionIn d.pfl.old.data j) := by
    refine (positions_iff d (P := HasReadyMarket d.c.slot d.pid (seenBy d).rest)).mp fun l hl => ?_
    obtain ⟨held, side⟩ := List.mem_filter.mp hl
    have side := of_decide_eq_true side
    obtain ⟨passed, full, fits⟩ := places l hl
    exact (ready_iff d unique l).mpr ⟨passed, settled l held side, full, priced l held side, fits⟩
  have sums : (left (seen (seenBy d))).eval = .ok (d.pfl.before.capital - d.amount) :=
    left_iff.mpr ⟨rfl, free, room, margin⟩
  have differ (i j : Fin 7) (ne : i ≠ j) : prefixIndex 7 d.enough i ≠ prefixIndex 7 d.enough j :=
    fun same => ne (Fin.ext (show i.val = j.val from Fin.mk.inj same))
  obtain ⟨-, -, -, post, -, -, -, run, -, -, -, -, -, accepted⟩ := Handler.works withdraw (safe _) (bounded _)
    (dupErr := PErr.aliasedAccounts)
    (Deployment.anyone d.pid (Handler.entry withdraw getClockSlot PErr.aliasedAccounts) (fun _ => False) fun _ => False)
    (cpi := d.cpi) (linked := d.linked) (returns := d.returns)
    d.policy d.unlinked rfl (fun _ _ => .inl ⟨trivial, id⟩) d.fits
    d.enough unique long (specs d a') (fun p hp => absurd hp List.not_mem_nil)
    ((read_iff (sound unique)).mpr ⟨rfl, linked, ready⟩) sums
    (fun s at_ => by
      let b := canonical (ix := d.ix) (sg := d.sg) d.fits d.pid
      have whole : StrictInput.Prefix 7 d.c d.metas d.sg d.ix d.pid := ⟨d.fits, unique⟩
      have full (i : Fin 7) : b.nonDup (prefixIndex 7 d.enough i) = true := whole.full _ i.isLt
      have clean (i : Fin 7) (ne : i ≠ pfl) :
          prefixIndex 7 d.enough i ∉ slotsListN 1 fun j => prefixIndex 7 d.enough ((withdraw d.c.slot).targets j) := by
        intro member
        obtain ⟨j, same⟩ := (DslLedgerExt.mem_slotsListN_iff ..).mp member
        exact differ _ _ ne same.symm
      obtain ⟨done, sent⟩ := VaultPays.pays b (token := prefixIndex 7 d.enough token)
        (src := prefixIndex 7 d.enough vault) (mint := prefixIndex 7 d.enough mint)
        (dst := prefixIndex 7 d.enough dest) (seed := prefixIndex 7 d.enough dex)
        (amount := d.amount) (decimals := d.dex.before.decimals) (bump := d.dex.before.vaultBump) (tag := TAG_DEX_VAULT)
        (fun mem inv known => by
          rw [at_.handler]
          exact d.policy.1 mem inv known)
        at_.memory at_.caller at_.privileges at_.lens
        (by
          rw [at_.allocated]
          decide) at_.baseline
        (by
          rw [at_.linked]
          exact d.unlinked.1)
        (by
          rw [at_.stack]
          decide)
        (by
          rw [at_.stack]
          decide)
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          exact ⟨full _, full _, full _, full _, full _⟩)
        (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
            List.nodup_nil, and_true]
          exact ⟨⟨differ _ _ (by decide), differ _ _ (by decide)⟩, differ _ _ (by decide)⟩)
        (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
          exact ⟨clean _ (by decide), clean _ (by decide), clean _ (by decide)⟩)
        vaultWritable destWritable tokenIs facts address offCurve
      have named : accKey s (b.slotPtr (prefixIndex 7 d.enough token)) = splTokenProgId :=
        (DslSplForward.slot_key_mid b (full token) at_.memory).trans tokenIs
      have run : payment.run (seen (seenBy d)) (d.pfl.before.capital - d.amount)
          (trailingCursor (canonical d.fits d.pid) (prefixIndex 7 d.enough) 7) s =
          .ok () done := payment.run_ok_iff.mpr ⟨beq_iff_eq.mpr named, sent⟩
      exact ⟨done, run, (at_.synced_transfer payment (b := canonical d.fits d.pid) (idx := prefixIndex 7 d.enough)
        full run).1.endAccepted⟩)
  exact ⟨post, (d.at_start routed).trans run, accepted⟩

theorem works : Works := by
  intro d sane a tokens
  have mine := a.1.2.2.2.2.2.2.1
  exact works_of d a tokens fun unique =>
    sound_of d unique sane ⟨mine.2.1, mine.2.2.1, mine.2.2.2, rfl⟩

theorem worksWithoutPositions : WorksWithoutPositions := by
  intro d a tokens none zero
  have closed {l : Rec.Leg} (h : l ∈ Audit.Positions.positions d.c d.pfl.key) (side : l.side ≠ SIDE_FLAT) : False := by
    have mine : l ∈ d.positions := List.mem_filter.mpr ⟨h, decide_eq_true side⟩
    rw [none] at mine
    cases mine
  refine works_of d ⟨a, ?_, fun l h side => (closed h side).elim, fun l h side => (closed h side).elim,
    fun l h => ?_⟩ tokens fun _ j small open_ => ?_
  · rw [zero]
    exact Nat.zero_le _
  · rw [none] at h
    cases h
  · have one : Audit.positionIn d.pfl.old.data j ∈ d.positions :=
      (positions_iff d (P := (· ∈ d.positions))).mp (fun _ h => h) j small open_
    rw [none] at one
    cases one

end Percolator.Core.Proofs.Withdraw
