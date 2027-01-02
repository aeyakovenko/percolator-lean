import Percolator.Core.Compiled.Trade
import LeanSVM.Verify.OfferCallProof
import LeanSVM.Verify.OfferCallCopy

/-!
# Op 23: where the words of the second pass lie

What the compiled step reads in its room, and what it leaves in `out`.
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TradeWithMatcher
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator

/-! ### The calculation -/

/-- `fillWords` after its loads: the values of the words of its input. -/
def fillIn (s : SvmState) (i : Ptr) : Scalar Filled :=
  fillCalc (s.readU64 (i + 480)) (s.readU64 (i + 488)) (s.readU64 (i + 496)) (s.readU64 (i + 504))
    (s.readU64 (i + 512)) (s.readU64 (i + 520)) (s.readU64 (i + 72))
    ⟨s.readU64 (i + 0), s.readU64 (i + 8), s.readU64 (i + 16), s.readU64 (i + 112), s.readU64 (i + 24),
      s.readU64 (i + 32), s.readU64 (i + 40), s.readU64 (i + 120), s.readU64 (i + 80), s.readU64 (i + 88),
      s.readU64 (i + 96), s.readU64 (i + 104), s.readU64 (i + 128), s.readU64 (i + 136), s.readU64 (i + 144),
      s.readU64 (i + 320), s.readU64 (i + 328), s.readU64 (i + 336), s.readU64 (i + 344), s.readU64 (i + 352),
      s.readU64 (i + 368), s.readU64 (i + 376), s.readU64 (i + 384), s.readU64 (i + 48), s.readU64 (i + 400),
      s.readU64 (i + 56), s.readU64 (i + 64), s.readU64 (i + 152), s.readU64 (i + 392)⟩
    (positionOf (s.readU64 (i + 160)) (s.readU64 (i + 168)) (s.readU64 (i + 176)) (s.readU64 (i + 184))
      (s.readU64 (i + 192)) (s.readU64 (i + 200)) (s.readU64 (i + 208)) (s.readU64 (i + 216)))
    (positionOf (s.readU64 (i + 240)) (s.readU64 (i + 248)) (s.readU64 (i + 256)) (s.readU64 (i + 264))
      (s.readU64 (i + 272)) (s.readU64 (i + 280)) (s.readU64 (i + 288)) (s.readU64 (i + 296)))

def posWords (at_ : UInt64) (x : TradeFill.Position) : Contract.Words :=
  [(at_, 1 + TradeFill.pick x.long 256 (TradeFill.pick x.short 512 0)), (at_ + 8, x.long + x.short),
    (at_ + 16, x.factor), (at_ + 24, x.entryK), (at_ + 32, x.unpaid), (at_ + 40, x.mm), (at_ + 48, x.im),
    (at_ + 56, x.lock)]

/-- What `fillWords` stores. -/
def fillOut (v : Filled) : Contract.Words :=
  [(0, v.book.long.contracts), (8, v.book.holdersLong), (16, v.book.short.contracts), (24, v.book.holdersShort),
    (104, v.book.long.factor), (112, v.book.short.factor),
    (32, v.book.pool.cash), (40, v.book.pool.crossMarginBuffer), (48, v.book.pool.owed), (56, v.book.pool.lent),
    (64, v.book.openLegs), (72, v.book.fees), (80, v.book.premium), (88, v.book.premiumSlot),
    (96, v.book.fundingOwed), (120, v.book.premiumStood)] ++
  posWords 160 v.a ++ posWords 240 v.b ++
  [(320, v.n.debt), (328, v.n.freed), (336, v.n.gets), (344, v.n.pays), (352, (if v.n.needsInitial then 1 else
    0) +
    if v.k.needsInitial then 65536 else 0),
    (360, v.k.debt), (368, v.k.freed), (376, v.k.gets), (384, v.k.pays),
    (400, v.creditA), (408, v.creditB)]

theorem fillWords_run (i o : Ptr) (s : SvmState) :
    fillWords i o s = ((fillIn s i).run >>= fun v => fun t => .ok () (Contract.writeWords o t (fillOut v))) s :=
    rfl

/-- The words that `stepWork` brings into its room. -/
def roomWords (s : SvmState) (run leg ans d rt rm : Ptr) : Contract.Words :=
  copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
    (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
    (232, 368), (248, 376), (240, 384), (288, 400), (264, 408), (272, 48), (440, 56), (448, 64), (488, 152), (496, 392)] ++
  copied s run [(264, 72)] ++
  copied s d [(472, 112), (480, 120)] ++
  copied s rt [(0, 160), (48, 168), (96, 176), (56, 184), (64, 192), (72, 200), (80, 208), (88, 216)] ++
  copied s rm [(0, 240), (48, 248), (96, 256), (56, 264), (64, 272), (72, 280), (80, 288), (88, 296)] ++
  [(480, (s.readU8 (leg + 1)).toUInt64), (488, (s.readU8 (leg + 0)).toUInt64), (496, s.readU64 (leg + 2)),
    (504, s.readU64 (leg + 10))] ++ copied s ans [(0, 512), (8, 520)]

theorem calcF_is : calcF = fillWords := by
  funext i o
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

/-- Writes into the first `m` bytes at `p` leave a word that lies outside them. -/
theorem kept64 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64) (small : q.toNat + 8 < 2 ^ 64)
    (apart : q.toNat + 8 ≤ p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU64 q = s.readU64 q := by
  refine LeanSVM.Verify.DslStageCheckKit.writeWords_readU64_outside p s fs q (by omega) (fun f at_ => ?_) (fun f
    at_ => ?_)
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    omega
  · have := inside f at_
    have : (p + f.1).toNat = p.toNat + f.1.toNat := u64_add_toNat_noWrap (by omega)
    unfold spansDisjoint
    have eight : (8 : UInt64).toNat = 8 := rfl
    omega

theorem kept8 (p q : Ptr) (m : Nat) (fit : p.toNat + m < 2 ^ 64)
    (apart : q.toNat < p.toNat ∨ p.toNat + m ≤ q.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) :
    (Contract.writeWords p s fs).readU8 q = s.readU8 q := by
  have same := LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := p) (x := q) (n := m) fit
    (show ¬ inSpanNat p m q by
      unfold inSpanNat
      omega) fs s inside
  unfold SvmState.readU8
  rw [same]

theorem copied_kept (p src : Ptr) (m n : Nat) (fit : p.toNat + m < 2 ^ 64) (small : src.toNat + n < 2 ^ 64)
    (apart : src.toNat + n ≤ p.toNat ∨ p.toNat + m ≤ src.toNat) (fs : Contract.Words)
    (inside : ∀ f ∈ fs, f.1.toNat + 8 ≤ m) (s : SvmState) (l : List (UInt64 × UInt64))
    (reads : ∀ w ∈ l, w.1.toNat + 8 ≤ n) : copied (Contract.writeWords p s fs) src l = copied s src l := by
  refine List.map_congr_left fun w at_ => ?_
  have := reads w at_
  have : (src + w.1).toNat = src.toNat + w.1.toNat := u64_add_toNat_noWrap (by omega)
  exact congrArg (Prod.mk w.2) (kept64 p _ m fit (by omega) (by omega) fs inside s)

theorem in_even (s : SvmState) (run leg ans d rt rm : Ptr) :
    ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat % 8 = 0 := by
  simp [roomWords, copied]

/-- A word of the room, by what was brought there last. -/
theorem room_read (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) (o v : UInt64) (fits : o.toNat + 8 ≤
    944)
    (even : o.toNat % 8 = 0) (found : (roomWords s run leg ans d rt rm).reverse.lookup o = some v) :
    (Contract.writeWords buf s (roomWords s run leg ans d rt rm)).readU64 (buf + o) = v := by
  rw [readU64_writeWords buf 944 top64 o fits even _
    (fun f at_ => ⟨inside f at_, in_even s run leg ans d rt rm f at_⟩), found]
  rfl

theorem in_marketA (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    r.readU64 (buf + 0) = s.readU64 (d + 304) ∧
    r.readU64 (buf + 8) = s.readU64 (d + 320) ∧
    r.readU64 (buf + 16) = s.readU64 (d + 336) ∧
    r.readU64 (buf + 112) = s.readU64 (d + 472) ∧
    r.readU64 (buf + 24) = s.readU64 (d + 312) ∧
    r.readU64 (buf + 32) = s.readU64 (d + 328) ∧
    r.readU64 (buf + 40) = s.readU64 (d + 344) ∧
    r.readU64 (buf + 120) = s.readU64 (d + 480) ∧
    r.readU64 (buf + 80) = s.readU64 (d + 360) ∧
    r.readU64 (buf + 88) = s.readU64 (d + 368) ∧
    r.readU64 (buf + 96) = s.readU64 (d + 376) ∧
    r.readU64 (buf + 104) = s.readU64 (d + 384) ∧
    r.readU64 (buf + 128) = s.readU64 (d + 352) ∧
    r.readU64 (buf + 136) = s.readU64 (d + 400) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  exact ⟨look 0 (s.readU64 (d + 304)) (by decide) (by decide) rfl,
    look 8 (s.readU64 (d + 320)) (by decide) (by decide) rfl,
    look 16 (s.readU64 (d + 336)) (by decide) (by decide) rfl,
    look 112 (s.readU64 (d + 472)) (by decide) (by decide) rfl,
    look 24 (s.readU64 (d + 312)) (by decide) (by decide) rfl,
    look 32 (s.readU64 (d + 328)) (by decide) (by decide) rfl,
    look 40 (s.readU64 (d + 344)) (by decide) (by decide) rfl,
    look 120 (s.readU64 (d + 480)) (by decide) (by decide) rfl,
    look 80 (s.readU64 (d + 360)) (by decide) (by decide) rfl,
    look 88 (s.readU64 (d + 368)) (by decide) (by decide) rfl,
    look 96 (s.readU64 (d + 376)) (by decide) (by decide) rfl,
    look 104 (s.readU64 (d + 384)) (by decide) (by decide) rfl,
    look 128 (s.readU64 (d + 352)) (by decide) (by decide) rfl,
    look 136 (s.readU64 (d + 400)) (by decide) (by decide) rfl⟩

theorem in_marketB (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    r.readU64 (buf + 144) = s.readU64 (d + 296) ∧
    r.readU64 (buf + 320) = s.readU64 (d + 280) ∧
    r.readU64 (buf + 328) = s.readU64 (d + 208) ∧
    r.readU64 (buf + 336) = s.readU64 (d + 216) ∧
    r.readU64 (buf + 344) = s.readU64 (d + 256) ∧
    r.readU64 (buf + 352) = s.readU64 (d + 0) ∧
    r.readU64 (buf + 368) = s.readU64 (d + 232) ∧
    r.readU64 (buf + 376) = s.readU64 (d + 248) ∧
    r.readU64 (buf + 384) = s.readU64 (d + 240) ∧
    r.readU64 (buf + 48) = s.readU64 (d + 272) ∧
    r.readU64 (buf + 400) = s.readU64 (d + 288) ∧
    r.readU64 (buf + 56) = s.readU64 (d + 440) ∧
    r.readU64 (buf + 64) = s.readU64 (d + 448) ∧
    r.readU64 (buf + 152) = s.readU64 (d + 488) ∧
    r.readU64 (buf + 392) = s.readU64 (d + 496) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  exact ⟨look 144 (s.readU64 (d + 296)) (by decide) (by decide) rfl,
    look 320 (s.readU64 (d + 280)) (by decide) (by decide) rfl,
    look 328 (s.readU64 (d + 208)) (by decide) (by decide) rfl,
    look 336 (s.readU64 (d + 216)) (by decide) (by decide) rfl,
    look 344 (s.readU64 (d + 256)) (by decide) (by decide) rfl,
    look 352 (s.readU64 (d + 0)) (by decide) (by decide) rfl,
    look 368 (s.readU64 (d + 232)) (by decide) (by decide) rfl,
    look 376 (s.readU64 (d + 248)) (by decide) (by decide) rfl,
    look 384 (s.readU64 (d + 240)) (by decide) (by decide) rfl,
    look 48 (s.readU64 (d + 272)) (by decide) (by decide) rfl,
    look 400 (s.readU64 (d + 288)) (by decide) (by decide) rfl,
    look 56 (s.readU64 (d + 440)) (by decide) (by decide) rfl,
    look 64 (s.readU64 (d + 448)) (by decide) (by decide) rfl,
    look 152 (s.readU64 (d + 488)) (by decide) (by decide) rfl,
    look 392 (s.readU64 (d + 496)) (by decide) (by decide) rfl⟩

theorem in_market (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    (⟨r.readU64 (buf + 0), r.readU64 (buf + 8), r.readU64 (buf + 16), r.readU64 (buf + 112),
      r.readU64 (buf + 24), r.readU64 (buf + 32), r.readU64 (buf + 40), r.readU64 (buf + 120),
      r.readU64 (buf + 80), r.readU64 (buf + 88), r.readU64 (buf + 96), r.readU64 (buf + 104),
      r.readU64 (buf + 128), r.readU64 (buf + 136), r.readU64 (buf + 144), r.readU64 (buf + 320),
      r.readU64 (buf + 328), r.readU64 (buf + 336), r.readU64 (buf + 344), r.readU64 (buf + 352),
      r.readU64 (buf + 368), r.readU64 (buf + 376), r.readU64 (buf + 384), r.readU64 (buf + 48),
      r.readU64 (buf + 400), r.readU64 (buf + 56), r.readU64 (buf + 64), r.readU64 (buf + 152),
      r.readU64 (buf + 392)⟩ : Market) =
      (⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 472),
          s.readU64 (d + 312), s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 480),
          s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
          s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0),
          s.readU64 (d + 232), s.readU64 (d + 248), s.readU64 (d + 240), s.readU64 (d + 272),
          s.readU64 (d + 288), s.readU64 (d + 440), s.readU64 (d + 448), s.readU64 (d + 488), s.readU64 (d + 496)⟩ : Market) := by
  intro r
  obtain ⟨h0, h8, h16, h112, h24, h32, h40, h120, h80, h88, h96, h104, h128, h136⟩ := in_marketA s buf run leg
    ans d rt rm top64 inside
  obtain ⟨h144, h320, h328, h336, h344, h352, h368, h376, h384, h48, h400, h56, h64, h152, h392⟩ :=
    in_marketB s buf run leg
    ans d rt rm top64 inside
  simp only [r]
  rw [h0, h8, h16, h112, h24, h32, h40, h120, h80, h88, h96, h104, h128, h136, h144, h320, h328, h336, h344,
    h352, h368, h376, h384, h48, h400, h56, h64, h152, h392]

theorem in_taker (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    positionOf (r.readU64 (buf + 160)) (r.readU64 (buf + 168)) (r.readU64 (buf + 176)) (r.readU64 (buf + 184))
      (r.readU64 (buf + 192)) (r.readU64 (buf + 200)) (r.readU64 (buf + 208)) (r.readU64 (buf + 216)) =
      (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 96)) (s.readU64 (rt + 56))
          (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88))) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  rw [look 160 _ (by decide) (by decide) rfl,
    look 168 _ (by decide) (by decide) rfl,
    look 176 _ (by decide) (by decide) rfl,
    look 184 _ (by decide) (by decide) rfl,
    look 192 _ (by decide) (by decide) rfl,
    look 200 _ (by decide) (by decide) rfl,
    look 208 _ (by decide) (by decide) rfl,
    look 216 _ (by decide) (by decide) rfl]

theorem in_maker (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    let r := Contract.writeWords buf s (roomWords s run leg ans d rt rm)
    positionOf (r.readU64 (buf + 240)) (r.readU64 (buf + 248)) (r.readU64 (buf + 256)) (r.readU64 (buf + 264))
      (r.readU64 (buf + 272)) (r.readU64 (buf + 280)) (r.readU64 (buf + 288)) (r.readU64 (buf + 296)) =
      (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 96)) (s.readU64 (rm + 56))
          (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  intro r
  have look := room_read s buf run leg ans d rt rm top64 inside
  simp only [r]
  rw [look 240 _ (by decide) (by decide) rfl,
    look 248 _ (by decide) (by decide) rfl,
    look 256 _ (by decide) (by decide) rfl,
    look 264 _ (by decide) (by decide) rfl,
    look 272 _ (by decide) (by decide) rfl,
    look 280 _ (by decide) (by decide) rfl,
    look 288 _ (by decide) (by decide) rfl,
    look 296 _ (by decide) (by decide) rfl]

/-- What `fillWords` reads in the room that `stepWork` filled. -/
theorem in_calc (s : SvmState) (buf run leg ans d rt rm : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s run leg ans d rt rm, f.1.toNat + 8 ≤ 944) :
    fillIn (Contract.writeWords buf s (roomWords s run leg ans d rt rm)) buf =
      fillCalc (s.readU8 (leg + 1)).toUInt64 (s.readU8 (leg + 0)).toUInt64 (s.readU64 (leg + 2))
        (s.readU64 (leg + 10)) (s.readU64 (ans + 0)) (s.readU64 (ans + 8)) (s.readU64 (run + 264))
        ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 472),
          s.readU64 (d + 312), s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 480),
          s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
          s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0),
          s.readU64 (d + 232), s.readU64 (d + 248), s.readU64 (d + 240), s.readU64 (d + 272),
          s.readU64 (d + 288), s.readU64 (d + 440), s.readU64 (d + 448), s.readU64 (d + 488), s.readU64 (d + 496)⟩
        (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 96)) (s.readU64 (rt + 56))
          (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)))
        (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 96)) (s.readU64 (rm + 56))
          (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  have look := room_read s buf run leg ans d rt rm top64 inside
  unfold fillIn
  rw [in_market s buf run leg ans d rt rm top64 inside, in_taker s buf run leg ans d rt rm top64 inside,
    in_maker s buf run leg ans d rt rm top64 inside,
    look 512 _ (by decide) (by decide) rfl,
    look 520 _ (by decide) (by decide) rfl,
    look 480 _ (by decide) (by decide) rfl,
    look 488 _ (by decide) (by decide) rfl,
    look 496 _ (by decide) (by decide) rfl,
    look 504 _ (by decide) (by decide) rfl,
    look 72 _ (by decide) (by decide) rfl]

theorem out_inside (v : Filled) : ∀ f ∈ fillOut v, f.1.toNat + 8 ≤ 416 ∧ f.1.toNat % 8 = 0 := by
  simp [fillOut, posWords]

/-- What `fillWords` left in `out`. -/
theorem out_read (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) (o w : UInt64)
    (inside : o.toNat + 8 ≤ 416) (even : o.toNat % 8 = 0) (found : (fillOut v).reverse.lookup o = some w) :
    (Contract.writeWords out s1 (fillOut v)).readU64 (out + o) = w := by
  rw [readU64_writeWords out 416 fit o inside even _ (out_inside v), found]
  rfl

theorem out_bw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(0, 320), (8, 336), (16, 328), (24, 344), (104, 472),
    (112, 480), (32, 360), (40, 368), (48, 376),
      (56, 384), (64, 352), (72, 400), (80, 296), (88, 440), (96, 448), (120, 488)] =
      (bookWords v.book).words := by
  change [(320, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 0)),
    (336, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 8)),
    (328, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 16)),
    (344, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 24)),
    (472, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 104)),
    (480, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 112)),
    (360, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 32)),
    (368, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 40)),
    (376, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 48)),
    (384, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 56)),
    (352, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 64)),
    (400, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 72)),
    (296, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 80)),
    (440, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 88)),
    (448, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 96)),
    (488, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 120))] = _
  rw [out_read s1 out fit v 0 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 8 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 16 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 24 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 104 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 112 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 32 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 40 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 48 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 56 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 64 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 72 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 80 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 88 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 96 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 120 _ (by decide) (by decide) rfl]
  rfl

theorem out_tw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(160, 0), (168, 48), (176, 96), (184, 56), (192, 64),
    (200, 72), (208, 80), (216, 88)] =
      (positionWords v.a).words := by
  change [(0, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 160)),
    (48, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 168)),
    (96, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 176)),
    (56, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 184)),
    (64, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 192)),
    (72, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 200)),
    (80, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 208)),
    (88, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 216))] = _
  rw [out_read s1 out fit v 160 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 168 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 176 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 184 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 192 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 200 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 208 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 216 _ (by decide) (by decide) rfl]
  rfl

theorem out_mw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 416 < 2 ^ 64) (v : Filled) :
    copied (Contract.writeWords out s1 (fillOut v)) out [(240, 0), (248, 48), (256, 96), (264, 56), (272, 64),
    (280, 72), (288, 80), (296, 88)] =
      (positionWords v.b).words := by
  change [(0, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 240)),
    (48, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 248)),
    (96, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 256)),
    (56, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 264)),
    (64, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 272)),
    (72, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 280)),
    (80, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 288)),
    (88, (Contract.writeWords out s1 (fillOut v)).readU64 (out + 296))] = _
  rw [out_read s1 out fit v 240 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 248 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 256 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 264 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 272 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 280 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 288 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 296 _ (by decide) (by decide) rfl]
  rfl

end Percolator.Core.Impl.TradeWithMatcher
