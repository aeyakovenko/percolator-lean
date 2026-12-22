import LeanSVM.Verify.DslPostStage

/-!
# Percolator.Oracle.Impl.AdapterDsl

Declarative `#128` DSL (`VerifiedPostStage`) specifications of the two `Percolator.OracleAdapter` opcodes.

Each opcode is a two-stage handler. The `prefixStage` argument holds the parsing, guards, feed decoding and
CPI of the opcode. The declarative post-stage declares the trailing account commit, and the compiled
`handleInitAdapter` and `handleCrank` run it through `unroll_post_stage`.

* Op 0 (`InitAdapter`): commits `maxFeedAge`, `maxConfBps` and `fundingBpsPerStep`.
* Op 1 (`Crank`): records an accepted base publication (`lastValidBaseSlot`, `lastBaseId`) after the CPI.
-/

namespace Percolator.OracleAdapter

open LeanSVM

namespace AdpOff
  def size              : UInt64 := 312 -- original layout, still supported for non-hybrid adapters
  def hybridSize        : UInt64 := 328
  def magic             : UInt64 := 0   -- u32 ("OADP")
  def pdaBump           : UInt64 := 4   -- u8
  def feedType          : UInt64 := 5   -- u8 (0=Custom, 1=PythV2, 2=Chainlink, 3=Switchboard)
  def quoteFeedType     : UInt64 := 6   -- u8 (same enum when FLAG_HAS_QUOTE set)
  def flags             : UInt64 := 7   -- u8 (bit0=hasQuote, bit1=pinFeedId, bit2=pinQuoteFeedId, bit3=hybridAH)
  def percProg          : UInt64 := 8   -- Pubkey (32)
  def market            : UInt64 := 40  -- Pubkey (32)
  def feedAccount       : UInt64 := 72  -- Pubkey (32)
  def maxFeedAge        : UInt64 := 104 -- u64 (slots for Custom/Chainlink/Switchboard, secs for Pyth)
  def maxConfBps        : UInt64 := 112 -- u64
  def fundingBpsPerStep : UInt64 := 120 -- u64
  def feedOwner         : UInt64 := 128 -- Pubkey (32) — pinned owner of `feedAccount`
  def feedId            : UInt64 := 160 -- u8 x 32     — pinned Pyth `feed_id` (if FLAG_PIN_FID)
  def quoteFeed         : UInt64 := 192 -- Pubkey (32) — optional denominator feed (`base / quote`)
  def quoteFeedOwner    : UInt64 := 224 -- Pubkey (32) — pinned owner of `quoteFeed`
  def quoteFeedId       : UInt64 := 256 -- u8 x 32     — pinned Pyth `feed_id` for `quoteFeed`
  def ewmaAlphaBps      : UInt64 := 288 -- u64 (0=pass-through, 1..=10000 = EWMA weight on latest spot)
  def ewmaPrice         : UInt64 := 296 -- u64 (E6 current EWMA base price, 0 until seeded)
  def ewmaMaxDevBps     : UInt64 := 304 -- u64 (max per-slot outlier-spike deviation clamp in bps)
  def lastValidBaseSlot : UInt64 := 312 -- Clock slot of the last accepted new base publication
  def lastBaseId       : UInt64 := 320 -- publication identifier plus one, zero until first acceptance
end AdpOff

end Percolator.OracleAdapter

namespace Percolator.Oracle.Impl

open LeanSVM
open LeanSVM.Verify.DslPostStage
open LeanSVM.Verify.DslBranch
open Percolator.OracleAdapter

/-- Op 1 commit: `newId != 0` stores the accepting slot and the publication identifier, else nothing. -/
@[inline] def publicationWrites (newId curSlot : UInt64) : LeanSVM.Writes :=
  condWrites (newId != 0)
    (Writes.put AdpOff.lastValidBaseSlot curSlot (Writes.put AdpOff.lastBaseId newId Writes.nil))
    Writes.nil

/-- Op 1 (`Crank`). `prefixStage` returns `(newId, curSlot)`. Account `0` is the adapter. -/
@[inline] def crankStage (prefixStage : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64)) :
    VerifiedPostStage (Fin 1) 0 (UInt64 × UInt64) Unit Unit :=
  VerifiedPostStageN.mk1 prefixStage 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun g _ _ _ => publicationWrites g.1 g.2)

/-- Op 0 (`InitAdapter`). `prefixStage` returns `(maxFeedAge, maxConfBps, fundingBpsPerStep)`.
    Account `0` is the adapter. -/
@[inline] def initStage (prefixStage : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64 × UInt64)) :
    VerifiedPostStage (Fin 1) 0 (UInt64 × UInt64 × UInt64) Unit Unit :=
  VerifiedPostStageN.mk1 prefixStage 0
    (read := fun _ => Pure.pure ())
    (compute := fun _ _ _ => Pure.pure ())
    (fields := fun g _ _ _ =>
      Writes.put AdpOff.maxFeedAge g.1
        (Writes.put AdpOff.maxConfBps g.2.1
          (Writes.put AdpOff.fundingBpsPerStep g.2.2 Writes.nil)))

/-- `>>=` distributes over `if`, used to flatten a stage back into straight-line form. -/
theorem solanaM_ite_bind {α β : Type} (c : Prop) [Decidable c] (t e : SolanaM α) (f : α → SolanaM β) :
    ((if c then t else e) >>= f) = (if c then t >>= f else e >>= f) := by
  split
  · rfl
  · rfl

/-- The declarative `crankStage` runs as the prefix followed by the two guarded stores. -/
theorem crankStage_run (pre : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64))
    (p : LeanSVM.Verify.Query.Cursor (Fin 1)) :
    (crankStage pre).run (Pure.pure 0) p = pre p >>= fun g =>
      if g.1 != 0 then
        storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.lastValidBaseSlot g.2 >>= fun _ =>
          storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.lastBaseId g.1
      else Pure.pure () := by
  show (pre p >>= fun g => ((crankStage pre).postHandler g).run (Pure.pure 0) p) = _
  refine congrArg _ (funext fun g => funext fun s => ?_)
  show (publicationWrites g.1 g.2).emit (AccountView.dataPtr (p.slot 0)) (Pure.pure ()) s = _
  unfold publicationWrites LeanSVM.Verify.DslBranch.condWrites
  dsimp only
  split
  · rfl
  · rfl

/-- The declarative `initStage` runs as the prefix followed by the three config stores. -/
theorem initStage_run (pre : LeanSVM.Verify.Query.Cursor (Fin 1) → SolanaM (UInt64 × UInt64 × UInt64))
    (p : LeanSVM.Verify.Query.Cursor (Fin 1)) :
    (initStage pre).run (Pure.pure 0) p = pre p >>= fun g =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.maxFeedAge g.1 >>= fun _ =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.maxConfBps g.2.1 >>= fun _ =>
      storeU64 (AccountView.dataPtr (p.slot 0)) AdpOff.fundingBpsPerStep g.2.2 >>= fun _ =>
      Pure.pure () := by
  show (pre p >>= fun g => ((initStage pre).postHandler g).run (Pure.pure 0) p) = _
  refine congrArg _ (funext fun g => funext fun s => ?_)
  rfl

end Percolator.Oracle.Impl
