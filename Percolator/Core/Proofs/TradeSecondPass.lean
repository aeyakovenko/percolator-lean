import Percolator.Core.Proofs.TradeWithMatcherStep

/-!
# Op 11: the second pass, as compiled, does what `stepCalc` says

The copy back and the sums are those of Op 23 (`TradeWithMatcherStep`). What differs is what is brought into the room.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.Trade
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator
open Percolator.Core.Impl.TradeRecords
open Percolator.Core.Impl.TradeWithMatcher (fillOut out_inside kept8 kept64 into_room copied_inside load_state copyBack
  copyBack_works)

/-- `fillWords` after its loads: the values of the words of its input. -/
def fillIn (s : SvmState) (i : Ptr) : Scalar Filled :=
  fillCalc (s.readU64 (i + 480)) (s.readU64 (i + 488)) (s.readU64 (i + 496)) (s.readU64 (i + 504))
    ⟨s.readU64 (i + 0), s.readU64 (i + 8), s.readU64 (i + 16), s.readU64 (i + 24), s.readU64 (i + 32),
      s.readU64 (i + 40), s.readU64 (i + 80), s.readU64 (i + 88), s.readU64 (i + 96), s.readU64 (i + 104),
      s.readU64 (i + 128), s.readU64 (i + 136), s.readU64 (i + 144), s.readU64 (i + 320), s.readU64 (i + 328),
      s.readU64 (i + 336), s.readU64 (i + 344), s.readU64 (i + 352), s.readU64 (i + 368), s.readU64 (i + 376),
      s.readU64 (i + 384)⟩
    (positionOf (s.readU64 (i + 160)) (s.readU64 (i + 168)) (s.readU64 (i + 176)) (s.readU64 (i + 184))
      (s.readU64 (i + 192)) (s.readU64 (i + 200)) (s.readU64 (i + 208)))
    (positionOf (s.readU64 (i + 240)) (s.readU64 (i + 248)) (s.readU64 (i + 256)) (s.readU64 (i + 264))
      (s.readU64 (i + 272)) (s.readU64 (i + 280)) (s.readU64 (i + 288)))

theorem fillWords_run (i o : Ptr) (s : SvmState) :
    fillWords i o s = ((fillIn s i).run >>= fun v => fun t => .ok () (Contract.writeWords o t (fillOut v))) s := rfl

/-- The words that `stepWork` brings into its room. -/
def roomWords (s : SvmState) (leg d rt rm : Ptr) : Contract.Words :=
  copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
    (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
    (232, 368), (248, 376), (240, 384)] ++
  copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
  copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] ++
  [(480, (s.readU8 (leg + 0)).toUInt64), (488, (s.readU8 (leg + 1)).toUInt64), (496, s.readU64 (leg + 2)),
    (504, s.readU64 (leg + 10))]

theorem calcF_is : calcF = fillWords := by
  funext i o
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

theorem in_even (s : SvmState) (leg d rt rm : Ptr) : ∀ f ∈ roomWords s leg d rt rm, f.1.toNat % 8 = 0 := by
  simp [roomWords, copied]

/-- What `fillWords` reads in the room that `stepWork` filled. -/
theorem in_calc (s : SvmState) (buf leg d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm, f.1.toNat + 8 ≤ 944) :
    fillIn (Contract.writeWords buf s (roomWords s leg d rt rm)) buf =
      fillCalc (s.readU8 (leg + 0)).toUInt64 (s.readU8 (leg + 1)).toUInt64 (s.readU64 (leg + 2))
        (s.readU64 (leg + 10))
        ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312), s.readU64 (d + 328),
          s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280), s.readU64 (d + 208),
          s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232), s.readU64 (d + 248),
          s.readU64 (d + 240)⟩
        (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56)) (s.readU64 (rt + 64))
          (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)))
        (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56)) (s.readU64 (rm + 64))
          (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  have look : ∀ (o v : UInt64), o.toNat + 8 ≤ 944 → o.toNat % 8 = 0 →
      (roomWords s leg d rt rm).reverse.lookup o = some v →
      (Contract.writeWords buf s (roomWords s leg d rt rm)).readU64 (buf + o) = v := fun o v fits even found => by
    rw [readU64_writeWords buf 944 top64 o fits even _
      (fun f at_ => ⟨inside f at_, in_even s leg d rt rm f at_⟩), found]
    rfl
  unfold fillIn
  rw [look 480 _ (by decide) (by decide) rfl,
    look 488 _ (by decide) (by decide) rfl, look 496 _ (by decide) (by decide) rfl,
    look 504 _ (by decide) (by decide) rfl, look 0 _ (by decide) (by decide) rfl,
    look 8 _ (by decide) (by decide) rfl, look 16 _ (by decide) (by decide) rfl,
    look 24 _ (by decide) (by decide) rfl, look 32 _ (by decide) (by decide) rfl,
    look 40 _ (by decide) (by decide) rfl, look 80 _ (by decide) (by decide) rfl,
    look 88 _ (by decide) (by decide) rfl, look 96 _ (by decide) (by decide) rfl,
    look 104 _ (by decide) (by decide) rfl, look 128 _ (by decide) (by decide) rfl,
    look 136 _ (by decide) (by decide) rfl, look 144 _ (by decide) (by decide) rfl,
    look 320 _ (by decide) (by decide) rfl, look 328 _ (by decide) (by decide) rfl,
    look 336 _ (by decide) (by decide) rfl, look 344 _ (by decide) (by decide) rfl,
    look 352 _ (by decide) (by decide) rfl, look 368 _ (by decide) (by decide) rfl,
    look 376 _ (by decide) (by decide) rfl, look 384 _ (by decide) (by decide) rfl,
    look 160 _ (by decide) (by decide) rfl, look 168 _ (by decide) (by decide) rfl,
    look 176 _ (by decide) (by decide) rfl, look 184 _ (by decide) (by decide) rfl,
    look 192 _ (by decide) (by decide) rfl, look 200 _ (by decide) (by decide) rfl,
    look 208 _ (by decide) (by decide) rfl, look 240 _ (by decide) (by decide) rfl,
    look 248 _ (by decide) (by decide) rfl, look 256 _ (by decide) (by decide) rfl,
    look 264 _ (by decide) (by decide) rfl, look 272 _ (by decide) (by decide) rfl,
    look 280 _ (by decide) (by decide) rfl, look 288 _ (by decide) (by decide) rfl]

theorem stepWork_works : Rep.Works call 944 stepWork := by
  intro run leg ans d rt rm s st g l a row p q top hl _ hd hrt hrm hleg hquote hrow hp hq _ hst buf
  have size : stackSize call = 480 := rfl
  have hbuf : buf = run + 480 := rfl
  have small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  rw [size] at top
  have bufNat : buf.toNat = run.toNat + 480 := by
    rw [hbuf]
    exact u64_add_toNat_noWrap (show run.toNat + 480 < 2 ^ 64 by omega)
  obtain ⟨dHi, dFit⟩ := hd
  obtain ⟨rtHi, rtFit⟩ := hrt
  obtain ⟨rmHi, rmFit⟩ := hrm
  obtain ⟨lHi, lFit⟩ := hl
  change d.toNat + 424 < 2 ^ 64 at dFit
  change STACK_MEM_HI.toNat ≤ d.toNat at dHi
  -- what the views read
  have erow : row = ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312),
      s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376),
      s.readU64 (d + 384), s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
      s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232),
      s.readU64 (d + 248), s.readU64 (d + 240)⟩ :=
    (SvmStep.ok.inj (hrow.symm.trans (show call.perAnswer.row.run d s = .ok _ s from rfl))).1
  have ep : p = positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56))
      (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)) :=
    (SvmStep.ok.inj (hp.symm.trans (show call.perAnswer.position.run rt s = .ok _ s from rfl))).1
  have eq_ : q = positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56))
      (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88)) :=
    (SvmStep.ok.inj (hq.symm.trans (show call.perAnswer.position.run rm s = .ok _ s from rfl))).1
  have el : l = ⟨s.readU8 (leg + 0), s.readU8 (leg + 1), s.readU64 (leg + 2), s.readU64 (leg + 10)⟩ :=
    (SvmStep.ok.inj (hleg.symm.trans (show call.reads.leg.run leg s = .ok _ s from rfl))).1
  have est := (SvmStep.ok.inj (hst.symm.trans (load_state run s))).1
  -- bringing the words into the room
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  have leg8 : ∀ (k : Nat), k < 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU8 (leg + UInt64.ofNat k) = s.readU8 (leg + UInt64.ofNat k) :=
    fun k small' acc inside => by
      have : (leg + UInt64.ofNat k).toNat = leg.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
      exact kept8 buf _ 944 top64 (by omega) acc inside s
  have leg64 : ∀ (o : UInt64), o.toNat + 8 ≤ 18 → ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) →
      (Contract.writeWords buf s acc).readU64 (leg + o) = s.readU64 (leg + o) := fun o small' acc inside => by
    have : (leg + o).toNat = leg.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact kept64 buf _ 944 top64 (by omega) (by omega) acc inside s
  have store : ∀ (acc : Contract.Words) (o v : UInt64), o.toNat + 8 ≤ 944 →
      storeU64 buf o v (Contract.writeWords buf s acc) =
        .ok () (Contract.writeWords buf s (acc ++ [(o, v)])) := fun acc o v fits => by
    have : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [(TxForward.fwd_storeU64 buf o v _ (by omega)).run, LeanSVM.Verify.DslStageCheckKit.writeWords_append]
    rfl
  -- the words of the room
  generalize h1 : copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
    (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
    (0, 352), (232, 368), (248, 376), (240, 384)] = a1
  have i1 : ∀ f ∈ a1, f.1.toNat + 8 ≤ 944 := h1 ▸ copied_inside s d 944 _ (by decide)
  have c1 := into_room d buf 424 top64 dFit (.inr (by omega)) s [] (by simp) _
    (show ∀ w ∈ ([(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88),
      (376, 96), (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344),
      (0, 352), (232, 368), (248, 376), (240, 384)] : List (UInt64 × UInt64)),
      w.1.toNat + 8 ≤ 424 ∧ w.2.toNat + 8 ≤ 944 by decide)
  rw [h1, List.nil_append] at c1
  change copyWords d buf _ s = _ at c1
  unfold stepWork
  rw [CheckedDispatch.bind_ok c1]
  generalize h3 : copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] = a3
  have i3 : ∀ f ∈ a1 ++ a3, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i1, h3 ▸ copied_inside s rt 944 _ (by decide)⟩
  have c3 := into_room rt buf 96 top64 rtFit (.inr (by omega)) s a1 i1
    [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] (by decide)
  rw [h3] at c3
  rw [CheckedDispatch.bind_ok c3]
  generalize h4 : copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] = a4
  have i4 : ∀ f ∈ a1 ++ a3 ++ a4, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i3, h4 ▸ copied_inside s rm 944 _ (by decide)⟩
  have c4 := into_room rm buf 96 top64 rmFit (.inr (by omega)) s (a1 ++ a3) i3
    [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] (by decide)
  rw [h4] at c4
  rw [CheckedDispatch.bind_ok c4]
  clear_value buf
  have word : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (o : UInt64), o.toNat + 8 ≤ 18 →
      loadU64 leg o (Contract.writeWords buf s acc) = .ok (s.readU64 (leg + o)) (Contract.writeWords buf s acc) :=
    fun acc inside o small' => by rw [(TxForward.fwd_loadU64 leg o _).run, leg64 o small' acc inside]
  have byte : ∀ (acc : Contract.Words), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → ∀ (k : Nat), k < 18 →
      loadU8 leg (UInt64.ofNat k) (Contract.writeWords buf s acc) =
        .ok (s.readU8 (leg + UInt64.ofNat k)) (Contract.writeWords buf s acc) :=
    fun acc inside k small' => by rw [(TxForward.fwd_loadU8 leg _ _).run, leg8 k small' acc inside]
  have grow : ∀ (acc : Contract.Words) (o v : UInt64), (∀ f ∈ acc, f.1.toNat + 8 ≤ 944) → o.toNat + 8 ≤ 944 →
      ∀ f ∈ acc ++ [(o, v)], f.1.toNat + 8 ≤ 944 :=
    fun acc o v inside fits => List.forall_mem_append.mpr ⟨inside, List.forall_mem_singleton.mpr fits⟩
  have b0 : loadU8 leg 0 (Contract.writeWords buf s (a1 ++ a3 ++ a4)) = _ := byte _ i4 0 (by decide)
  rw [CheckedDispatch.bind_ok b0, CheckedDispatch.bind_ok (store _ 480 _ (by decide))]
  have i5 := grow _ 480 (s.readU8 (leg + UInt64.ofNat 0)).toUInt64 i4 (by decide)
  have b1 := byte _ i5 1 (by decide)
  change loadU8 leg 1 _ = _ at b1
  rw [CheckedDispatch.bind_ok b1, CheckedDispatch.bind_ok (store _ 488 _ (by decide))]
  have i6 := grow _ 488 (s.readU8 (leg + UInt64.ofNat 1)).toUInt64 i5 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i6 2 (by decide)), CheckedDispatch.bind_ok (store _ 496 _ (by decide))]
  have i7 := grow _ 496 (s.readU64 (leg + 2)) i6 (by decide)
  rw [CheckedDispatch.bind_ok (word _ i7 10 (by decide)), CheckedDispatch.bind_ok (store _ 504 _ (by decide))]
  generalize h5 : a1 ++ a3 ++ a4 ++ [(480, (s.readU8 (leg + UInt64.ofNat 0)).toUInt64)] ++
    [(488, (s.readU8 (leg + UInt64.ofNat 1)).toUInt64)] ++ [(496, s.readU64 (leg + 2))] ++
    [(504, s.readU64 (leg + 10))] = L
  have i9 : ∀ f ∈ L, f.1.toNat + 8 ≤ 944 := h5 ▸ grow _ 504 _ i7 (by decide)
  generalize h6 : Contract.writeWords buf s L = s1
  have calc_is : fillIn s1 buf =
      fillCalc l.buyerOnly.toUInt64 l.sellerOnly.toUInt64 l.qty l.price row p q := by
    have same : L = roomWords s leg d rt rm := by
      rw [← h5, ← h1, ← h3, ← h4]
      simp only [roomWords, List.append_assoc, List.cons_append, List.nil_append,
        show UInt64.ofNat 0 = (0 : UInt64) from rfl, show UInt64.ofNat 1 = (1 : UInt64) from rfl]
    rw [← h6, same, in_calc s buf leg d rt rm top64 (same ▸ i9), erow, ep, eq_, el]
  have outNat : (buf + 528).toNat = buf.toNat + 528 := u64_add_toNat_noWrap (show buf.toNat + 528 < 2 ^ 64 by
    omega)
  rw [calcF_is]
  generalize hout : buf + 528 = out at outNat ⊢
  change Rep.Matches ((fillWords buf out >>= _) s1) (stepCalc st l row p q).eval _
  cases fill : (fillCalc l.buyerOnly.toUInt64 l.sellerOnly.toUInt64 l.qty l.price row p q).eval with
  | error code =>
    have fails : (stepCalc st l row p q).eval = .error code := by
      unfold stepCalc
      rw [Scalar.eval_bind, fill]
      rfl
    rw [fails]
    have run_ : (fillIn s1 buf).run s1 = .err code s1 := (Scalar.run_err_iff ..).mpr (calc_is ▸ fill)
    refine ⟨code, s1, ?_⟩
    have : fillWords buf out s1 = .err code s1 := by
      rw [fillWords_run]
      simp only [Bind.bind, SolanaM.bind, run_]
    simp only [Bind.bind, SolanaM.bind, this]
  | ok v =>
    have run_ : (fillIn s1 buf).run s1 = .ok v s1 := (Scalar.run_ok_iff ..).mpr (calc_is ▸ fill)
    have stored : fillWords buf out s1 = .ok () (Contract.writeWords out s1 (fillOut v)) := by
      rw [fillWords_run, CheckedDispatch.bind_ok run_]
    rw [CheckedDispatch.bind_ok stored]
    change Rep.Matches (copyBack run out d rt rm (Contract.writeWords out s1 (fillOut v))) _ _
    have after : (stepCalc st l row p q).eval = (tally st v).eval := by
      unfold stepCalc
      rw [Scalar.eval_bind, fill]
      rfl
    rw [after]
    exact copyBack_works run buf out d rt rm s s1 L st v h6 i9 est 480 (by decide) top bufNat outNat dHi dFit
      rtHi rtFit rmHi rmFit

end Percolator.Core.Impl.Trade
