import Percolator.Core.Impl.TakeoverProgramPointers
import Percolator.Core.Proofs.TradeWithMatcherStep

/-!
# Op 15: the second pass, as compiled, does what `stepCalc` says
-/
set_option autoImplicit false

namespace Percolator.Core.Impl.TakeoverProgram
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.OfferCall
open LeanSVM.Verify.DslArith LeanSVM.Verify.Query Percolator
open Percolator.Core.Impl.TradeRecords
open Percolator.Core.Impl.TradeFill (Position)
open Percolator.Core.Impl.TradeWithMatcher (posWords kept8 kept64 copied_kept copied_inside into_room
  writeWords_frame word_there)

/-! ### The calculation -/

/-- `takeWords` after its loads: the values of the words of its input. -/
def takeIn (s : SvmState) (i : Ptr) : Scalar Took :=
  takeCalc (s.readU64 (i + 560)) (s.readU64 (i + 424)) (s.readU64 (i + 568)) (s.readU64 (i + 544))
    (s.readU64 (i + 552)) (s.readU64 (i + 480)) (s.readU64 (i + 488)) (s.readU64 (i + 496)) (s.readU64 (i + 504))
    (s.readU64 (i + 512)) (s.readU64 (i + 520)) (s.readU64 (i + 528)) (s.readU64 (i + 536)) (s.readU64 (i + 400))
    (s.readU64 (i + 408)) (s.readU64 (i + 416))
    ⟨s.readU64 (i + 0), s.readU64 (i + 8), s.readU64 (i + 16), s.readU64 (i + 24), s.readU64 (i + 32),
      s.readU64 (i + 40), s.readU64 (i + 80), s.readU64 (i + 88), s.readU64 (i + 96), s.readU64 (i + 104),
      s.readU64 (i + 128), s.readU64 (i + 136), s.readU64 (i + 144), s.readU64 (i + 320), s.readU64 (i + 328),
      s.readU64 (i + 336), s.readU64 (i + 344), s.readU64 (i + 352), s.readU64 (i + 368), s.readU64 (i + 376),
      s.readU64 (i + 384)⟩
    (positionOf (s.readU64 (i + 160)) (s.readU64 (i + 168)) (s.readU64 (i + 176)) (s.readU64 (i + 184))
      (s.readU64 (i + 192)) (s.readU64 (i + 200)) (s.readU64 (i + 208)))
    (positionOf (s.readU64 (i + 240)) (s.readU64 (i + 248)) (s.readU64 (i + 256)) (s.readU64 (i + 264))
      (s.readU64 (i + 272)) (s.readU64 (i + 280)) (s.readU64 (i + 288)))

/-- What `takeWords` stores. -/
def takeOut (v : Took) : Contract.Words :=
  [(0, v.book.long.contracts), (8, v.book.long.units), (16, v.book.short.contracts), (24, v.book.short.units),
    (32, v.book.pool.cash), (40, v.book.pool.insurance), (48, v.book.pool.owed), (56, v.book.pool.lent),
    (64, v.book.openLegs), (72, v.book.fees), (80, v.book.premium)] ++
  posWords 160 v.y ++ posWords 240 v.x ++ [(320, v.freeT), (328, v.freeL)]

theorem takeWords_run (i o : Ptr) (s : SvmState) :
    takeWords i o s = ((takeIn s i).run >>= fun v => fun t => .ok () (Contract.writeWords o t (takeOut v))) s := rfl

theorem calcF_is : calcF = takeWords := by
  funext i o
  exact LeanSVM.Verify.DslEvent.verifiedBody_eq ..

/-! ### The state -/

private theorem write_word (s : SvmState) (p : Ptr) (a : UInt64) : InMemory.write s p a = s.writeU64 (p + 0) a :=
  rfl

private theorem write_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) (x : α × β) :
    InMemory.write s p x = InMemory.write (InMemory.write s p x.1) (p + InMemory.size α) x.2 := rfl

private theorem read_word (s : SvmState) (p : Ptr) : InMemory.read (α := UInt64) s p = s.readU64 (p + 0) := rfl

private theorem read_pair {α β : Type} [InMemory α] [InMemory β] (s : SvmState) (p : Ptr) :
    InMemory.read (α := α × β) s p = (InMemory.read s p, InMemory.read s (p + InMemory.size α)) := rfl

private theorem size_word : InMemory.size UInt64 = 8 := rfl

private abbrev Words12 := UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 ×
  UInt64 × UInt64

theorem store_state (run : Ptr) (x : St) (s : SvmState) :
    InMemory.store (run + 192) x s = .ok () (Contract.writeWords run s
      [(192, x.capT), (200, x.lockT), (208, x.mmT), (216, x.imT), (224, x.capL), (232, x.lockL), (240, x.mmL),
        (248, x.imL), (256, x.gains), (264, x.other), (272, x.slot), (280, x.flags)]) := by
  have tuple : InMemory.write s (run + 192) x = InMemory.write (α := Words12) s (run + 192)
      (x.capT, x.lockT, x.mmT, x.imT, x.capL, x.lockL, x.mmL, x.imL, x.gains, x.other, x.slot, x.flags) := rfl
  rw [InMemory.store_eq, tuple]
  simp only [write_pair, write_word, size_word, Contract.writeWords, UInt64.add_assoc, UInt64.reduceAdd,
    UInt64.add_zero]

theorem load_state (run : Ptr) (s : SvmState) :
    InMemory.load (α := St) (run + 192) s = .ok
      ⟨s.readU64 (run + 192), s.readU64 (run + 200), s.readU64 (run + 208), s.readU64 (run + 216),
        s.readU64 (run + 224), s.readU64 (run + 232), s.readU64 (run + 240), s.readU64 (run + 248),
        s.readU64 (run + 256), s.readU64 (run + 264), s.readU64 (run + 272), s.readU64 (run + 280)⟩ s := by
  have tuple : InMemory.read (α := St) s (run + 192) =
      (fun x : Words12 => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2⟩ : St)) (InMemory.read s (run + 192)) := rfl
  rw [InMemory.load_eq, tuple]
  simp only [read_pair, read_word, size_word, UInt64.add_assoc, UInt64.reduceAdd, UInt64.add_zero]

/-- A word that no write before it touched, and that holds the value already, need not be written. -/
theorem word_stays (p : Ptr) (s : SvmState) (before after : Contract.Words) (o v : UInt64)
    (fit : p.toNat + 288 < 2 ^ 64) (keys : ∀ f ∈ before, f.1.toNat + 8 ≤ 288 ∧ f.1.toNat % 8 = 0)
    (inside : o.toNat + 8 ≤ 288) (even : o.toNat % 8 = 0) (not : before.reverse.lookup o = none)
    (there : s.readU64 (p + o) = v) :
    Contract.writeWords p s (before ++ (o, v) :: after) = Contract.writeWords p s (before ++ after) := by
  refine word_there p s before after o v ?_
  rw [readU64_writeWords p 288 fit o inside even _ keys s, not]
  exact there

/-- The state after the step: only the two amounts of free money and the flags are written. -/
theorem state_kept (run : Ptr) (s : SvmState) (x : St) (fit : run.toNat + 288 < 2 ^ 64)
    (h1 : s.readU64 (run + 200) = x.lockT) (h2 : s.readU64 (run + 208) = x.mmT)
    (h3 : s.readU64 (run + 216) = x.imT) (h4 : s.readU64 (run + 232) = x.lockL)
    (h5 : s.readU64 (run + 240) = x.mmL) (h6 : s.readU64 (run + 248) = x.imL)
    (h7 : s.readU64 (run + 256) = x.gains) (h8 : s.readU64 (run + 264) = x.other)
    (h9 : s.readU64 (run + 272) = x.slot) :
    Contract.writeWords run s [(192, x.capT), (200, x.lockT), (208, x.mmT), (216, x.imT), (224, x.capL),
        (232, x.lockL), (240, x.mmL), (248, x.imL), (256, x.gains), (264, x.other), (272, x.slot), (280, x.flags)] =
      Contract.writeWords run s [(192, x.capT), (224, x.capL), (280, x.flags)] := by
  have s1 := word_stays run s [(192, x.capT)] [(208, x.mmT), (216, x.imT), (224, x.capL), (232, x.lockL),
    (240, x.mmL), (248, x.imL), (256, x.gains), (264, x.other), (272, x.slot), (280, x.flags)] 200 x.lockT fit
    (by simp) (by decide) (by decide) rfl h1
  have s2 := word_stays run s [(192, x.capT)] [(216, x.imT), (224, x.capL), (232, x.lockL), (240, x.mmL),
    (248, x.imL), (256, x.gains), (264, x.other), (272, x.slot), (280, x.flags)] 208 x.mmT fit
    (by simp) (by decide) (by decide) rfl h2
  have s3 := word_stays run s [(192, x.capT)] [(224, x.capL), (232, x.lockL), (240, x.mmL), (248, x.imL),
    (256, x.gains), (264, x.other), (272, x.slot), (280, x.flags)] 216 x.imT fit
    (by simp) (by decide) (by decide) rfl h3
  have s4 := word_stays run s [(192, x.capT), (224, x.capL)] [(240, x.mmL), (248, x.imL), (256, x.gains),
    (264, x.other), (272, x.slot), (280, x.flags)] 232 x.lockL fit (by simp) (by decide) (by decide) rfl h4
  have s5 := word_stays run s [(192, x.capT), (224, x.capL)] [(248, x.imL), (256, x.gains), (264, x.other),
    (272, x.slot), (280, x.flags)] 240 x.mmL fit (by simp) (by decide) (by decide) rfl h5
  have s6 := word_stays run s [(192, x.capT), (224, x.capL)] [(256, x.gains), (264, x.other), (272, x.slot),
    (280, x.flags)] 248 x.imL fit (by simp) (by decide) (by decide) rfl h6
  have s7 := word_stays run s [(192, x.capT), (224, x.capL)] [(264, x.other), (272, x.slot), (280, x.flags)] 256
    x.gains fit (by simp) (by decide) (by decide) rfl h7
  have s8 := word_stays run s [(192, x.capT), (224, x.capL)] [(272, x.slot), (280, x.flags)] 264 x.other fit
    (by simp) (by decide) (by decide) rfl h8
  have s9 := word_stays run s [(192, x.capT), (224, x.capL)] [(280, x.flags)] 272 x.slot fit
    (by simp) (by decide) (by decide) rfl h9
  exact s1.trans <| s2.trans <| s3.trans <| s4.trans <| s5.trans <| s6.trans <| s7.trans <| s8.trans s9

/-! ### `work` -/

/-- The words that `stepWork` brings into its room. -/
def roomWords (s : SvmState) (leg d rt rm run : Ptr) : Contract.Words :=
  copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
      (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
      (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] ++
  copied s d [(224, 416)] ++
  copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] ++
  copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] ++
  [(424, s.readU64 (leg + 0))] ++
  copied s run [(192, 480), (200, 488), (208, 496), (216, 504), (224, 512), (232, 520), (240, 528), (248, 536),
      (256, 544), (264, 552), (272, 560), (280, 568)]

theorem copied_even (s : SvmState) (src : Ptr) (l : List (UInt64 × UInt64))
    (writes : ∀ w ∈ l, w.2.toNat % 8 = 0) : ∀ f ∈ copied s src l, f.1.toNat % 8 = 0 := fun f at_ => by
  obtain ⟨w, mem, rfl⟩ := List.mem_map.mp at_
  exact writes w mem

theorem in_even (s : SvmState) (leg d rt rm run : Ptr) : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat % 8 = 0 := by
  unfold roomWords
  simp only [List.forall_mem_append, List.forall_mem_singleton]
  refine ⟨⟨⟨⟨⟨copied_even _ _ _ (by decide), copied_even _ _ _ (by decide)⟩, copied_even _ _ _ (by decide)⟩,
    copied_even _ _ _ (by decide)⟩, show (424 : UInt64).toNat % 8 = 0 by decide⟩, copied_even _ _ _ (by decide)⟩

/-- A word of the room, by where `stepWork` took it from. -/
theorem room_look (s : SvmState) (buf leg d rt rm run : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat + 8 ≤ 944) (o v : UInt64) (fits : o.toNat + 8 ≤ 944)
    (even : o.toNat % 8 = 0) (found : (roomWords s leg d rt rm run).reverse.lookup o = some v) :
    (Contract.writeWords buf s (roomWords s leg d rt rm run)).readU64 (buf + o) = v := by
  rw [readU64_writeWords buf 944 top64 o fits even _
    (fun f at_ => ⟨inside f at_, in_even s leg d rt rm run f at_⟩), found]
  rfl

theorem in_market (s : SvmState) (buf leg d rt rm run : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat + 8 ≤ 944) :
    let W := Contract.writeWords buf s (roomWords s leg d rt rm run)
    W.readU64 (buf + 0) = s.readU64 (d + 304) ∧
      W.readU64 (buf + 8) = s.readU64 (d + 320) ∧
      W.readU64 (buf + 16) = s.readU64 (d + 336) ∧
      W.readU64 (buf + 24) = s.readU64 (d + 312) ∧
      W.readU64 (buf + 32) = s.readU64 (d + 328) ∧
      W.readU64 (buf + 40) = s.readU64 (d + 344) ∧
      W.readU64 (buf + 80) = s.readU64 (d + 360) ∧
      W.readU64 (buf + 88) = s.readU64 (d + 368) ∧
      W.readU64 (buf + 96) = s.readU64 (d + 376) ∧
      W.readU64 (buf + 104) = s.readU64 (d + 384) ∧
      W.readU64 (buf + 128) = s.readU64 (d + 352) ∧
      W.readU64 (buf + 136) = s.readU64 (d + 400) ∧
      W.readU64 (buf + 144) = s.readU64 (d + 296) ∧
      W.readU64 (buf + 320) = s.readU64 (d + 280) ∧
      W.readU64 (buf + 328) = s.readU64 (d + 208) ∧
      W.readU64 (buf + 336) = s.readU64 (d + 216) ∧
      W.readU64 (buf + 344) = s.readU64 (d + 256) ∧
      W.readU64 (buf + 352) = s.readU64 (d + 0) ∧
      W.readU64 (buf + 368) = s.readU64 (d + 232) ∧
      W.readU64 (buf + 376) = s.readU64 (d + 248) ∧
      W.readU64 (buf + 384) = s.readU64 (d + 240) := by
  have l := room_look s buf leg d rt rm run top64 inside
  exact ⟨l 0 _ (by decide) (by decide) rfl,
    l 8 _ (by decide) (by decide) rfl,
    l 16 _ (by decide) (by decide) rfl,
    l 24 _ (by decide) (by decide) rfl,
    l 32 _ (by decide) (by decide) rfl,
    l 40 _ (by decide) (by decide) rfl,
    l 80 _ (by decide) (by decide) rfl,
    l 88 _ (by decide) (by decide) rfl,
    l 96 _ (by decide) (by decide) rfl,
    l 104 _ (by decide) (by decide) rfl,
    l 128 _ (by decide) (by decide) rfl,
    l 136 _ (by decide) (by decide) rfl,
    l 144 _ (by decide) (by decide) rfl,
    l 320 _ (by decide) (by decide) rfl,
    l 328 _ (by decide) (by decide) rfl,
    l 336 _ (by decide) (by decide) rfl,
    l 344 _ (by decide) (by decide) rfl,
    l 352 _ (by decide) (by decide) rfl,
    l 368 _ (by decide) (by decide) rfl,
    l 376 _ (by decide) (by decide) rfl,
    l 384 _ (by decide) (by decide) rfl⟩

theorem in_records (s : SvmState) (buf leg d rt rm run : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat + 8 ≤ 944) :
    let W := Contract.writeWords buf s (roomWords s leg d rt rm run)
    W.readU64 (buf + 160) = s.readU64 (rt + 0) ∧
      W.readU64 (buf + 168) = s.readU64 (rt + 48) ∧
      W.readU64 (buf + 176) = s.readU64 (rt + 56) ∧
      W.readU64 (buf + 184) = s.readU64 (rt + 64) ∧
      W.readU64 (buf + 192) = s.readU64 (rt + 72) ∧
      W.readU64 (buf + 200) = s.readU64 (rt + 80) ∧
      W.readU64 (buf + 208) = s.readU64 (rt + 88) ∧
      W.readU64 (buf + 240) = s.readU64 (rm + 0) ∧
      W.readU64 (buf + 248) = s.readU64 (rm + 48) ∧
      W.readU64 (buf + 256) = s.readU64 (rm + 56) ∧
      W.readU64 (buf + 264) = s.readU64 (rm + 64) ∧
      W.readU64 (buf + 272) = s.readU64 (rm + 72) ∧
      W.readU64 (buf + 280) = s.readU64 (rm + 80) ∧
      W.readU64 (buf + 288) = s.readU64 (rm + 88) := by
  have l := room_look s buf leg d rt rm run top64 inside
  exact ⟨l 160 _ (by decide) (by decide) rfl,
    l 168 _ (by decide) (by decide) rfl,
    l 176 _ (by decide) (by decide) rfl,
    l 184 _ (by decide) (by decide) rfl,
    l 192 _ (by decide) (by decide) rfl,
    l 200 _ (by decide) (by decide) rfl,
    l 208 _ (by decide) (by decide) rfl,
    l 240 _ (by decide) (by decide) rfl,
    l 248 _ (by decide) (by decide) rfl,
    l 256 _ (by decide) (by decide) rfl,
    l 264 _ (by decide) (by decide) rfl,
    l 272 _ (by decide) (by decide) rfl,
    l 280 _ (by decide) (by decide) rfl,
    l 288 _ (by decide) (by decide) rfl⟩

theorem in_state (s : SvmState) (buf leg d rt rm run : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat + 8 ≤ 944) :
    let W := Contract.writeWords buf s (roomWords s leg d rt rm run)
    W.readU64 (buf + 400) = s.readU64 (d + 288) ∧
      W.readU64 (buf + 408) = s.readU64 (d + 264) ∧
      W.readU64 (buf + 416) = s.readU64 (d + 224) ∧
      W.readU64 (buf + 424) = s.readU64 (leg + 0) ∧
      W.readU64 (buf + 480) = s.readU64 (run + 192) ∧
      W.readU64 (buf + 488) = s.readU64 (run + 200) ∧
      W.readU64 (buf + 496) = s.readU64 (run + 208) ∧
      W.readU64 (buf + 504) = s.readU64 (run + 216) ∧
      W.readU64 (buf + 512) = s.readU64 (run + 224) ∧
      W.readU64 (buf + 520) = s.readU64 (run + 232) ∧
      W.readU64 (buf + 528) = s.readU64 (run + 240) ∧
      W.readU64 (buf + 536) = s.readU64 (run + 248) ∧
      W.readU64 (buf + 544) = s.readU64 (run + 256) ∧
      W.readU64 (buf + 552) = s.readU64 (run + 264) ∧
      W.readU64 (buf + 560) = s.readU64 (run + 272) ∧
      W.readU64 (buf + 568) = s.readU64 (run + 280) := by
  have l := room_look s buf leg d rt rm run top64 inside
  exact ⟨l 400 _ (by decide) (by decide) rfl,
    l 408 _ (by decide) (by decide) rfl,
    l 416 _ (by decide) (by decide) rfl,
    l 424 _ (by decide) (by decide) rfl,
    l 480 _ (by decide) (by decide) rfl,
    l 488 _ (by decide) (by decide) rfl,
    l 496 _ (by decide) (by decide) rfl,
    l 504 _ (by decide) (by decide) rfl,
    l 512 _ (by decide) (by decide) rfl,
    l 520 _ (by decide) (by decide) rfl,
    l 528 _ (by decide) (by decide) rfl,
    l 536 _ (by decide) (by decide) rfl,
    l 544 _ (by decide) (by decide) rfl,
    l 552 _ (by decide) (by decide) rfl,
    l 560 _ (by decide) (by decide) rfl,
    l 568 _ (by decide) (by decide) rfl⟩

/-- What `takeWords` reads in the room that `stepWork` filled. -/
theorem in_calc (s : SvmState) (buf leg d rt rm run : Ptr) (top64 : buf.toNat + 944 < 2 ^ 64)
    (inside : ∀ f ∈ roomWords s leg d rt rm run, f.1.toNat + 8 ≤ 944) :
    takeIn (Contract.writeWords buf s (roomWords s leg d rt rm run)) buf =
      takeCalc (s.readU64 (run + 272)) (s.readU64 (leg + 0)) (s.readU64 (run + 280)) (s.readU64 (run + 256))
        (s.readU64 (run + 264)) (s.readU64 (run + 192)) (s.readU64 (run + 200)) (s.readU64 (run + 208))
        (s.readU64 (run + 216)) (s.readU64 (run + 224)) (s.readU64 (run + 232)) (s.readU64 (run + 240))
        (s.readU64 (run + 248)) (s.readU64 (d + 288)) (s.readU64 (d + 264)) (s.readU64 (d + 224))
        ⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312), s.readU64 (d + 328),
          s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376), s.readU64 (d + 384),
          s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280), s.readU64 (d + 208),
          s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232), s.readU64 (d + 248),
          s.readU64 (d + 240)⟩
        (positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56)) (s.readU64 (rt + 64))
          (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)))
        (positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56)) (s.readU64 (rm + 64))
          (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88))) := by
  unfold takeIn
  obtain ⟨h0_0, h0_8, h0_16, h0_24, h0_32, h0_40, h0_80, h0_88, h0_96, h0_104, h0_128, h0_136, h0_144, h0_320,
      h0_328, h0_336, h0_344, h0_352, h0_368, h0_376, h0_384⟩ := in_market s buf leg d rt rm run top64 inside
  obtain ⟨h1_160, h1_168, h1_176, h1_184, h1_192, h1_200, h1_208, h1_240, h1_248, h1_256, h1_264, h1_272, h1_280,
      h1_288⟩ := in_records s buf leg d rt rm run top64 inside
  obtain ⟨h2_400, h2_408, h2_416, h2_424, h2_480, h2_488, h2_496, h2_504, h2_512, h2_520, h2_528, h2_536, h2_544,
      h2_552, h2_560, h2_568⟩ := in_state s buf leg d rt rm run top64 inside
  simp only [h0_0, h0_8, h0_16, h0_24, h0_32, h0_40, h0_80, h0_88, h0_96, h0_104, h0_128, h0_136, h0_144, h0_320,
      h0_328, h0_336, h0_344, h0_352, h0_368, h0_376, h0_384, h1_160, h1_168, h1_176, h1_184, h1_192, h1_200,
      h1_208, h1_240, h1_248, h1_256, h1_264, h1_272, h1_280, h1_288, h2_400, h2_408, h2_416, h2_424, h2_480,
      h2_488, h2_496, h2_504, h2_512, h2_520, h2_528, h2_536, h2_544, h2_552, h2_560, h2_568]

theorem out_inside (v : Took) : ∀ f ∈ takeOut v, f.1.toNat + 8 ≤ 336 ∧ f.1.toNat % 8 = 0 := by
  simp [takeOut, posWords]

/-- What `takeWords` left in `out`. -/
theorem out_read (s1 : SvmState) (out : Ptr) (fit : out.toNat + 336 < 2 ^ 64) (v : Took) (o w : UInt64)
    (inside : o.toNat + 8 ≤ 336) (even : o.toNat % 8 = 0) (found : (takeOut v).reverse.lookup o = some w) :
    (Contract.writeWords out s1 (takeOut v)).readU64 (out + o) = w := by
  rw [readU64_writeWords out 336 fit o inside even _ (out_inside v), found]
  rfl

theorem out_bw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 336 < 2 ^ 64) (v : Took) :
    copied (Contract.writeWords out s1 (takeOut v)) out [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360),
      (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
      (80, 296)] =
      (bookWords v.book).words := by
  simp only [copied, List.map_cons, List.map_nil]
  rw [out_read s1 out fit v 0 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 8 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 16 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 24 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 32 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 40 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 48 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 56 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 64 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 72 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 80 _ (by decide) (by decide) rfl]
  rfl

theorem out_tw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 336 < 2 ^ 64) (v : Took) :
    copied (Contract.writeWords out s1 (takeOut v)) out [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72),
      (200, 80), (208, 88)] =
      (positionWords v.y).words := by
  simp only [copied, List.map_cons, List.map_nil]
  rw [out_read s1 out fit v 160 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 168 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 176 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 184 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 192 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 200 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 208 _ (by decide) (by decide) rfl]
  rfl

theorem out_mw (s1 : SvmState) (out : Ptr) (fit : out.toNat + 336 < 2 ^ 64) (v : Took) :
    copied (Contract.writeWords out s1 (takeOut v)) out [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72),
      (280, 80), (288, 88)] =
      (positionWords v.x).words := by
  simp only [copied, List.map_cons, List.map_nil]
  rw [out_read s1 out fit v 240 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 248 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 256 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 264 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 272 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 280 _ (by decide) (by decide) rfl,
    out_read s1 out fit v 288 _ (by decide) (by decide) rfl]
  rfl

/-- The end of `stepWork`: from `out` to the accounts and the state. -/
def copyBack (run out d rt rm : Ptr) : SolanaM Unit := do
  copyWords out d [(0, 320), (8, 336), (16, 328), (24, 344), (32, 360), (40, 368), (48, 376), (56, 384), (64,
    352), (72, 400),
      (80, 296)]
  copyWords out rt [(160, 0), (168, 48), (176, 56), (184, 64), (192, 72), (200, 80), (208, 88)]
  copyWords out rm [(240, 0), (248, 48), (256, 56), (264, 64), (272, 72), (280, 80), (288, 88)]
  copyWords out run [(320, 192), (328, 224)]
  storeU64 run 280 ((← loadU64 run 280) + 1)

/-- The state after the step. -/
def nextOf (st : St) (v : Took) : St :=
  { st with capT := v.freeT, capL := v.freeL, flags := st.flags + 1 }

theorem stepCalc_eval (st : St) (l : UInt64) (row : Row) (p q : Position) :
    (stepCalc st l row p q).eval =
      (takeCalc st.slot l st.flags st.gains st.other st.capT st.lockT st.mmT st.imT st.capL st.lockL st.mmL st.imL
        row.lastSlot row.maxStale row.liqFeeBps row.w p q).eval >>= fun v => .ok ⟨v, nextOf st v⟩ := by
  unfold stepCalc nextOf
  rw [Scalar.eval_bind]
  rfl

theorem copyBack_works (run buf out d rt rm : Ptr) (s s1 : SvmState) (L : Contract.Words) (st : St) (v : Took)
    (h6 : Contract.writeWords buf s L = s1)
    (i8 : ∀ f ∈ L, f.1.toNat + 8 ≤ 944)
    (est : st = ⟨s.readU64 (run + 192), s.readU64 (run + 200), s.readU64 (run + 208), s.readU64 (run + 216),
      s.readU64 (run + 224), s.readU64 (run + 232), s.readU64 (run + 240), s.readU64 (run + 248),
      s.readU64 (run + 256), s.readU64 (run + 264), s.readU64 (run + 272), s.readU64 (run + 280)⟩)
    (top : run.toNat + 480 + 960 ≤ STACK_MEM_HI.toNat)
    (bufNat : buf.toNat = run.toNat + 480)
    (outNat : out.toNat = buf.toNat + 576)
    (dHi : STACK_MEM_HI.toNat ≤ d.toNat) (dFit : d.toNat + 424 < 2 ^ 64)
    (rtHi : STACK_MEM_HI.toNat ≤ rt.toNat) (rtFit : rt.toNat + 96 < 2 ^ 64)
    (rmHi : STACK_MEM_HI.toNat ≤ rm.toNat) (rmFit : rm.toNat + 96 < 2 ^ 64) :
    Rep.Matches (copyBack run out d rt rm (Contract.writeWords out s1 (takeOut v))) (.ok ⟨v, nextOf st v⟩ :
      Except UInt64 Stepped)
      fun w _ s' => ∃ s0, s0 = { s with mem := s0.mem } ∧
        (∀ x : Ptr, x.toNat < buf.toNat ∨ buf.toNat + 960 ≤ x.toNat → s0.mem x = s.mem x) ∧
        Rep.written call w d rt rm run s0 = .ok () s' := by
  have small : STACK_MEM_HI.toNat < 2 ^ 63 := by decide
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  unfold copyBack
  generalize h7 : Contract.writeWords out s1 (takeOut v) = s2
  have oInside := out_inside v
  have out_at : ∀ (o w : UInt64), o.toNat + 8 ≤ 336 → o.toNat % 8 = 0 → (takeOut v).reverse.lookup o = some w →
      s2.readU64 (out + o) = w := fun o w inside even found =>
    h7 ▸ out_read s1 out (by omega) v o w inside even found
  have bw := out_bw s1 out (by omega) v
  have tw := out_tw s1 out (by omega) v
  have mw := out_mw s1 out (by omega) v
  rw [h7] at bw tw mw
  have c5 := copyWords_run out d 336 424 (by omega) dFit (.inl (by omega)) [(0, 320), (8, 336), (16, 328), (24,
    344), (32, 360), (40, 368), (48, 376), (56, 384), (64, 352), (72, 400),
      (80, 296)] (by decide) s2
  rw [bw] at c5
  rw [CheckedDispatch.bind_ok c5]
  generalize h8 : Contract.writeWords d s2 (bookWords v.book).words = s3
  have dIn : ∀ f ∈ (bookWords v.book).words, f.1.toNat + 8 ≤ 424 := by
    rw [← bw]
    exact copied_inside s2 out 424 _ (by decide)
  have c6 := copyWords_run out rt 336 96 (by omega) rtFit (.inl (by omega)) [(160, 0), (168, 48), (176, 56),
    (184, 64), (192, 72), (200, 80), (208, 88)] (by decide) s3
  rw [← h8, copied_kept d out 424 336 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), tw, h8] at c6
  rw [CheckedDispatch.bind_ok c6]
  generalize h9 : Contract.writeWords rt s3 (positionWords v.y).words = s4
  have tIn : ∀ f ∈ (positionWords v.y).words, f.1.toNat + 8 ≤ 96 := by
    rw [← tw]
    exact copied_inside s2 out 96 _ (by decide)
  have c7 := copyWords_run out rm 336 96 (by omega) rmFit (.inl (by omega)) [(240, 0), (248, 48), (256, 56),
    (264, 64), (272, 72), (280, 80), (288, 88)] (by decide) s4
  rw [← h9, copied_kept rt out 96 336 rtFit (by omega) (.inl (by omega)) _ tIn s3 _ (by decide), ← h8,
    copied_kept d out 424 336 dFit (by omega) (.inl (by omega)) _ dIn s2 _ (by decide), mw, h8, h9] at c7
  rw [CheckedDispatch.bind_ok c7]
  generalize h10 : Contract.writeWords rm s4 (positionWords v.x).words = s5
  have mIn : ∀ f ∈ (positionWords v.x).words, f.1.toNat + 8 ≤ 96 := by
    rw [← mw]
    exact copied_inside s2 out 96 _ (by decide)
  -- what lies below the stack's top stays through the writes to the accounts
  have under : ∀ q : Ptr, q.toNat + 8 ≤ STACK_MEM_HI.toNat → s5.readU64 q = s2.readU64 q := fun q low => by
    rw [← h10, kept64 rm q 96 rmFit (by omega) (.inl (by omega)) _ mIn, ← h9,
      kept64 rt q 96 rtFit (by omega) (.inl (by omega)) _ tIn, ← h8,
      kept64 d q 424 dFit (by omega) (.inl (by omega)) _ dIn]
  have state : ∀ (o : UInt64), o.toNat + 8 ≤ 288 → s5.readU64 (run + o) = s.readU64 (run + o) := fun o fits => by
    have : (run + o).toNat = run.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [under _ (by omega), ← h7,
      kept64 out _ 336 (by omega) (by omega) (.inl (by omega)) _ (fun f at_ => (oInside f at_).1), ← h6,
      kept64 buf _ 944 top64 (by omega) (.inl (by omega)) _ i8]
  have freed : ∀ (o w : UInt64), o.toNat + 8 ≤ 336 → o.toNat % 8 = 0 → (takeOut v).reverse.lookup o = some w →
      s5.readU64 (out + o) = w := fun o w inside even found => by
    have : (out + o).toNat = out.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [under _ (by omega)]
    exact out_at o w inside even found
  have c8 := copyWords_run out run 336 288 (by omega) (by omega) (.inr (by omega)) [(320, 192), (328, 224)]
    (by decide) s5
  have two : copied s5 out [(320, 192), (328, 224)] = [(192, v.freeT), (224, v.freeL)] := by
    simp only [copied, List.map_cons, List.map_nil]
    rw [freed 320 _ (by decide) (by decide) rfl, freed 328 _ (by decide) (by decide) rfl]
  rw [two] at c8
  rw [CheckedDispatch.bind_ok c8]
  have keys : ∀ f ∈ ([(192, v.freeT), (224, v.freeL)] : Contract.Words),
      f.1.toNat + 8 ≤ 288 ∧ f.1.toNat % 8 = 0 := by simp
  have flags : (Contract.writeWords run s5 [(192, v.freeT), (224, v.freeL)]).readU64 (run + 280) = st.flags := by
    rw [readU64_writeWords run 288 (by omega) 280 (by decide) (by decide) _ keys s5, est]
    exact state 280 (by decide)
  have load : loadU64 run 280 (Contract.writeWords run s5 [(192, v.freeT), (224, v.freeL)]) =
      .ok st.flags (Contract.writeWords run s5 [(192, v.freeT), (224, v.freeL)]) := by
    rw [(TxForward.fwd_loadU64 run 280 _).run, flags]
  rw [CheckedDispatch.bind_ok load]
  have at280 : (run + 280).toNat = run.toNat + 280 := u64_add_toNat_noWrap (show run.toNat + 280 < 2 ^ 64 by omega)
  have store : storeU64 run 280 (st.flags + 1) (Contract.writeWords run s5 [(192, v.freeT), (224, v.freeL)]) =
      .ok () (Contract.writeWords run s5 [(192, v.freeT), (224, v.freeL), (280, st.flags + 1)]) := by
    rw [(TxForward.fwd_storeU64 run 280 _ _ (by omega)).run]
    rfl
  refine ⟨(), _, store, s2, ?_, ?_, ?_⟩
  · rw [← h7, ← h6, writeWords_frame out (takeOut v), writeWords_frame buf L]
  · intro x outside_
    change x.toNat < buf.toNat ∨ buf.toNat + 960 ≤ x.toNat at outside_
    rw [← h7, LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := out) (x := x) (n := 336) (by omega)
        (by
          unfold inSpanNat
          omega) _ _ (fun f at_ => (oInside f at_).1), ← h6,
      LeanSVM.Verify.DslCreateRecord.writeWords_outside (p := buf) (x := x) (n := 944) top64
        (by
          unfold inSpanNat
          omega) _ _ i8]
  · change Rep.written call ⟨v, nextOf st v⟩ d rt rm run s2 = _
    unfold Rep.written
    rw [CheckedDispatch.bind_ok (Rep.emit_run _ _ _), CheckedDispatch.bind_ok (Rep.emit_run _ _ _),
      CheckedDispatch.bind_ok (Rep.emit_run _ _ _)]
    change InMemory.store (run + 192) (nextOf st v) _ = _
    rw [store_state]
    change SvmStep.ok () (Contract.writeWords run (Contract.writeWords rm (Contract.writeWords rt
      (Contract.writeWords d s2 (bookWords v.book).words) (positionWords v.y).words) (positionWords v.x).words)
        _) = _
    rw [h8, h9, h10]
    refine congrArg (SvmStep.ok ()) (state_kept run s5 (nextOf st v) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals
      rw [state _ (by decide), est]
      rfl

theorem stepWork_works : Rep.Works call 960 stepWork := by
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
  change leg.toNat + 8 < 2 ^ 64 at lFit
  change STACK_MEM_HI.toNat ≤ leg.toNat at lHi
  -- what the views read
  have erow : row = ⟨⟨s.readU64 (d + 304), s.readU64 (d + 320), s.readU64 (d + 336), s.readU64 (d + 312),
      s.readU64 (d + 328), s.readU64 (d + 344), s.readU64 (d + 360), s.readU64 (d + 368), s.readU64 (d + 376),
      s.readU64 (d + 384), s.readU64 (d + 352), s.readU64 (d + 400), s.readU64 (d + 296), s.readU64 (d + 280),
      s.readU64 (d + 208), s.readU64 (d + 216), s.readU64 (d + 256), s.readU64 (d + 0), s.readU64 (d + 232),
      s.readU64 (d + 248), s.readU64 (d + 240)⟩, s.readU64 (d + 288), s.readU64 (d + 264), s.readU64 (d + 224)⟩ :=
    (SvmStep.ok.inj (hrow.symm.trans (show call.perAnswer.row.run d s = .ok _ s from rfl))).1
  have ep : p = positionOf (s.readU64 (rt + 0)) (s.readU64 (rt + 48)) (s.readU64 (rt + 56))
      (s.readU64 (rt + 64)) (s.readU64 (rt + 72)) (s.readU64 (rt + 80)) (s.readU64 (rt + 88)) :=
    (SvmStep.ok.inj (hp.symm.trans (show call.perAnswer.position.run rt s = .ok _ s from rfl))).1
  have eq_ : q = positionOf (s.readU64 (rm + 0)) (s.readU64 (rm + 48)) (s.readU64 (rm + 56))
      (s.readU64 (rm + 64)) (s.readU64 (rm + 72)) (s.readU64 (rm + 80)) (s.readU64 (rm + 88)) :=
    (SvmStep.ok.inj (hq.symm.trans (show call.perAnswer.position.run rm s = .ok _ s from rfl))).1
  have el : l = s.readU64 (leg + 0) :=
    (SvmStep.ok.inj (hleg.symm.trans (show call.reads.leg.run leg s = .ok _ s from rfl))).1
  have est := (SvmStep.ok.inj (hst.symm.trans (load_state run s))).1
  -- bringing the words into the room
  have top64 : buf.toNat + 944 < 2 ^ 64 := by omega
  have store : ∀ (acc : Contract.Words) (o v : UInt64), o.toNat + 8 ≤ 944 →
      storeU64 buf o v (Contract.writeWords buf s acc) =
        .ok () (Contract.writeWords buf s (acc ++ [(o, v)])) := fun acc o v fits => by
    have : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    rw [(TxForward.fwd_storeU64 buf o v _ (by omega)).run, LeanSVM.Verify.DslStageCheckKit.writeWords_append]
    rfl
  -- the words of the room
  generalize h1 : copied s d [(304, 0), (320, 8), (336, 16), (312, 24), (328, 32), (344, 40), (360, 80), (368,
    88), (376, 96),
      (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
      (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] = a1
  have i1 : ∀ f ∈ a1, f.1.toNat + 8 ≤ 944 := h1 ▸ copied_inside s d 944 _ (by decide)
  have c1 := into_room d buf 424 top64 dFit (.inr (by omega)) s [] (by simp) [(304, 0), (320, 8), (336, 16),
    (312, 24), (328, 32), (344, 40), (360, 80), (368, 88), (376, 96),
      (384, 104), (352, 128), (400, 136), (296, 144), (280, 320), (208, 328), (216, 336), (256, 344), (0, 352),
      (232, 368), (248, 376), (240, 384), (288, 400), (264, 408)] (by decide)
  rw [h1, List.nil_append] at c1
  change copyWords d buf _ s = _ at c1
  unfold stepWork
  rw [CheckedDispatch.bind_ok c1]
  generalize h2 : copied s d [(224, 416)] = a2
  have i2 : ∀ f ∈ a1 ++ a2, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i1, h2 ▸ copied_inside s d 944 _ (by decide)⟩
  have c2 := into_room d buf 424 top64 dFit (.inr (by omega)) s a1 i1 [(224, 416)] (by decide)
  rw [h2] at c2
  rw [CheckedDispatch.bind_ok c2]
  generalize h3 : copied s rt [(0, 160), (48, 168), (56, 176), (64, 184), (72, 192), (80, 200), (88, 208)] = a3
  have i3 : ∀ f ∈ a1 ++ a2 ++ a3, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i2, h3 ▸ copied_inside s rt 944 _ (by decide)⟩
  have c3 := into_room rt buf 96 top64 rtFit (.inr (by omega)) s (a1 ++ a2) i2 [(0, 160), (48, 168), (56, 176),
    (64, 184), (72, 192), (80, 200), (88, 208)] (by decide)
  rw [h3] at c3
  rw [CheckedDispatch.bind_ok c3]
  generalize h4 : copied s rm [(0, 240), (48, 248), (56, 256), (64, 264), (72, 272), (80, 280), (88, 288)] = a4
  have i4 : ∀ f ∈ a1 ++ a2 ++ a3 ++ a4, f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i3, h4 ▸ copied_inside s rm 944 _ (by decide)⟩
  have c4 := into_room rm buf 96 top64 rmFit (.inr (by omega)) s (a1 ++ a2 ++ a3) i3 [(0, 240), (48, 248), (56,
    256), (64, 264), (72, 272), (80, 280), (88, 288)] (by decide)
  rw [h4] at c4
  rw [CheckedDispatch.bind_ok c4]
  clear_value buf
  have legWord : loadU64 leg 0 (Contract.writeWords buf s (a1 ++ a2 ++ a3 ++ a4)) =
      .ok (s.readU64 (leg + 0)) (Contract.writeWords buf s (a1 ++ a2 ++ a3 ++ a4)) := by
    have : (leg + 0).toNat = leg.toNat := by rw [UInt64.add_zero]
    rw [(TxForward.fwd_loadU64 leg 0 _).run, kept64 buf _ 944 top64 (by omega) (.inr (by omega)) _ i4]
  rw [CheckedDispatch.bind_ok legWord, CheckedDispatch.bind_ok (store _ 424 _ (by decide))]
  have i5 : ∀ f ∈ a1 ++ a2 ++ a3 ++ a4 ++ [(424, s.readU64 (leg + 0))], f.1.toNat + 8 ≤ 944 :=
    List.forall_mem_append.mpr ⟨i4, List.forall_mem_singleton.mpr (show (424 : UInt64).toNat + 8 ≤ 944 by decide)⟩
  have c5 := into_room run buf 288 top64 (by omega) (.inl (by omega)) s _ i5 [(192, 480), (200, 488), (208, 496),
    (216, 504), (224, 512), (232, 520), (240, 528), (248, 536),
      (256, 544), (264, 552), (272, 560), (280, 568)] (by decide)
  rw [CheckedDispatch.bind_ok c5]
  have i6 := List.forall_mem_append.mpr ⟨i5, copied_inside s run 944 [(192, 480), (200, 488), (208, 496), (216,
    504), (224, 512), (232, 520), (240, 528), (248, 536),
      (256, 544), (264, 552), (272, 560), (280, 568)] (by decide)⟩
  generalize h5 : a1 ++ a2 ++ a3 ++ a4 ++ [(424, s.readU64 (leg + 0))] ++ copied s run [(192, 480), (200, 488),
    (208, 496), (216, 504), (224, 512), (232, 520), (240, 528), (248, 536),
      (256, 544), (264, 552), (272, 560), (280, 568)] = L at i6 ⊢
  generalize h6 : Contract.writeWords buf s L = s1
  have calc_is : takeIn s1 buf =
      takeCalc st.slot l st.flags st.gains st.other st.capT st.lockT st.mmT st.imT st.capL st.lockL st.mmL st.imL
        row.lastSlot row.maxStale row.liqFeeBps row.w p q := by
    have same : L = roomWords s leg d rt rm run := by
      rw [← h5, ← h1, ← h2, ← h3, ← h4]
      rfl
    rw [← h6, same, in_calc s buf leg d rt rm run top64 (same ▸ i6), erow, ep, eq_, el, est]
  have outNat : (buf + 576).toNat = buf.toNat + 576 := u64_add_toNat_noWrap (show buf.toNat + 576 < 2 ^ 64 by
    omega)
  rw [calcF_is]
  generalize hout : buf + 576 = out at outNat ⊢
  change Rep.Matches ((takeWords buf out >>= _) s1) (stepCalc st l row p q).eval _
  rw [stepCalc_eval, ← calc_is]
  cases take : (takeIn s1 buf).eval with
  | error code =>
    have run_ : (takeIn s1 buf).run s1 = .err code s1 := (Scalar.run_err_iff ..).mpr take
    refine ⟨code, s1, ?_⟩
    have : takeWords buf out s1 = .err code s1 := by
      rw [takeWords_run]
      simp only [Bind.bind, SolanaM.bind, run_]
    simp only [Bind.bind, SolanaM.bind, this]
  | ok v =>
    have run_ : (takeIn s1 buf).run s1 = .ok v s1 := (Scalar.run_ok_iff ..).mpr take
    have stored : takeWords buf out s1 = .ok () (Contract.writeWords out s1 (takeOut v)) := by
      rw [takeWords_run, CheckedDispatch.bind_ok run_]
    rw [CheckedDispatch.bind_ok stored]
    change Rep.Matches (copyBack run out d rt rm (Contract.writeWords out s1 (takeOut v)))
      (.ok ⟨v, nextOf st v⟩ : Except UInt64 Stepped) _
    exact copyBack_works run buf out d rt rm s s1 L st v h6 i6 est top bufNat outNat dHi dFit rtHi rtFit rmHi rmFit

end Percolator.Core.Impl.TakeoverProgram
