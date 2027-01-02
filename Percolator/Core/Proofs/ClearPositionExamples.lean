import LeanSVM.Verify.WitnessAuto
import Percolator.Core.Proofs.ClearPositionWorks

/-! # ClearDeadLeg: examples (sentence 7) -/
namespace Percolator.Core.Proofs.ClearPosition.Examples
open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Audit.Positions Percolator.Core.Audit.ClearPosition

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

/-- `size` bytes, zero except for the listed ones. -/
def bytes (size : Nat) (at_ : List (Nat × UInt8)) : ByteArray :=
  ⟨⟨(List.range size).map fun i => (at_.lookup i).getD 0⟩⟩

/-- The long side's factor: one half after a cut, otherwise one (`FACTOR_ONE`, least byte first). -/
def longFactor (cut : Bool) : List (Nat × UInt8) :=
  if cut then [(474,0xB2),(475,0xD3),(476,0x59),(477,0x5B),(478,0xF0),(479,0x06)]
  else [(474,0x64),(475,0xA7),(476,0xB3),(477,0xB6),(478,0xE0),(479,0x0D)]

/-- A market with one contract and one position on each side. The long side is `cut` to one half or not, and owes
    `gain`. -/
def market (status : UInt8) (cut : Bool) (gain : UInt8) : ChainAcct :=
  ⟨key 11, key 1, 1, bytes Rec.Market.size.toNat ([(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, status), (8, 7),
      (16, 10), (112, 9), (256, 1), (280, 100),
    (303, 0x40), (455, 0x40), (320, 1), (328, 1), (336, 1), (344, 1), (352, 1), (376, gain),
    (482,0x64),(483,0xA7),(484,0xB3),(485,0xB6),(486,0xE0),(487,0x0D),(495,0x40)] ++ longFactor cut), false⟩

/-- A portfolio with 3 free, and one long position of 1 contract (1,000,000 millionths), written at factor one, in that
    market with 5 locked and `gain` unpaid. -/
def portfolio (gain : UInt8) : ChainAcct :=
  ⟨key 12, key 1, 1, bytes 968 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F), (8, 10), (104, 3), (112, 5), (136, 1),
    (137, SIDE_LONG), (144, 7), (152, 11), (184, 0x40), (185, 0x42), (186, 0x0F), (200, gain), (224, 5),
    (234,0x64),(235,0xA7),(236,0xB3),(237,0xB6),(238,0xE0),(239,0x0D)], false⟩

/-- The DEX's vault with 8 tokens: 3 free and 5 locked. -/
def vault : ChainAcct := ⟨key 13, splTokenProgId, 1, bytes 165 [(64, 8)], false⟩

def chain (status : UInt8) (cut : Bool) (gain : UInt8) : Chain :=
  WitnessAuto.mkChain 1 [market status cut gain, portfolio gain, vault]

def mkt : TxAccMeta := { key := key 11, isWritable := true }
def pfl : TxAccMeta := { key := key 12, isWritable := true }
def data : ByteArray := ⟨#[IxOp.clearDeadLeg]⟩

/-! Reading through a function is much faster for the kernel than walking the list of bytes each time. -/

def byte (size : Nat) (at_ : List (Nat × UInt8)) (i : Nat) : UInt8 := if i < size then (at_.lookup i).getD 0 else 0

theorem read_byte (size : Nat) (at_ : List (Nat × UInt8)) (i : Nat) :
    byteArrayRead (bytes size at_) i = byte size at_ i := by
  unfold byteArrayRead bytes byte
  simp only [ByteArray.size, List.size_toArray, List.length_map, List.length_range]
  split
  · next h =>
    change (List.map _ (List.range size))[i]'(by simpa using h) = _
    rw [List.getElem_map, List.getElem_range]
  · rfl

def half (g : Nat → UInt8) (o : Nat) : UInt32 := (g o).toUInt32 ||| ((g (o + 1)).toUInt32 <<< 8) |||
  ((g (o + 2)).toUInt32 <<< 16) ||| ((g (o + 3)).toUInt32 <<< 24)
def word (g : Nat → UInt8) (o : Nat) : UInt64 := (half g o).toUInt64 ||| ((half g (o + 4)).toUInt64 <<< 32)

def leg (g : Nat → UInt8) (o : Nat) : Rec.Leg :=
  ⟨g o, g (o + 1), (g (o + 2)).toUInt16 ||| ((g (o + 3)).toUInt16 <<< 8), half g (o + 4), word g (o + 8),
    ⟨word g (o + 16), word g (o + 24), word g (o + 32), word g (o + 40)⟩, word g (o + 48), word g (o + 56),
    word g (o + 64), word g (o + 72), word g (o + 80), word g (o + 88), word g (o + 96)⟩

theorem read_half (size : Nat) (at_ : List (Nat × UInt8)) (o : Nat) :
    byteArrayReadU32 (bytes size at_) o = half (byte size at_) o := by
  simp only [byteArrayReadU32, read_byte, half]

theorem read_word (size : Nat) (at_ : List (Nat × UInt8)) (o : Nat) :
    byteArrayReadU64 (bytes size at_) o = word (byte size at_) o := by
  simp only [byteArrayReadU64, read_half, word]

theorem fast (size : Nat) (at_ : List (Nat × UInt8)) (j : Nat) :
    positionIn (bytes size at_) j = leg (byte size at_) (136 + j * 104) := by
  rw [Words.positionIn_eq]
  simp only [Words.legFrom, leg, byteArrayReadPubkey, byteArrayReadU16, read_half, read_word, read_byte, Nat.add_assoc]

theorem elsewhere (status : UInt8) (cut : Bool) (gain : UInt8) {k : Pubkey} (a : k ≠ key 11) (b : k ≠ key 12) :
    ((chain status cut gain).acctOrEmpty k).owner ≠ key 1 := by
  have h1 : (key 11 == k) = false := beq_false_of_ne (Ne.symm a)
  have h2 : (key 12 == k) = false := beq_false_of_ne (Ne.symm b)
  by_cases v : key 13 = k
  · have h3 : (key 13 == k) = true := beq_iff_eq.mpr v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide
  · have h3 : (key 13 == k) = false := beq_false_of_ne v
    simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, vault, h1, h2, h3]
    decide

/-- What has to be true of the two accounts. -/
structure Good (status : UInt8) (cut : Bool) (gain : UInt8) : Prop where
  isMarket : MarketOf (chain status cut gain) (key 1) (key 10) (key 11)
  isPortfolio : PortfolioOf (chain status cut gain) (key 1) (key 10) (key 12)
  size : ((chain status cut gain).acctOrEmpty (key 11)).data.size ≠ Rec.Portfolio.accountSize.toNat
  size' : ((chain status cut gain).acctOrEmpty (key 12)).data.size ≠ Rec.Market.size.toNat
  sums : let m := marketAt (chain status cut gain) (key 11)
    heldIn (chain status cut gain) [key 12] (key 11) (holds SIDE_LONG) ≤ m.holdersLong.toNat ∧
    heldIn (chain status cut gain) [key 12] (key 11) (holds SIDE_SHORT) ≤ m.holdersShort.toNat ∧
    0 ≤ withoutHolder (chain status cut gain) [key 12] (key 11) SIDE_LONG ∧
    0 ≤ withoutHolder (chain status cut gain) [key 12] (key 11) SIDE_SHORT ∧
    heldIn (chain status cut gain) [key 12] (key 11) (·.posPnl.toNat) ≤ m.totalPosPnl.toNat ∧
    heldIn (chain status cut gain) [key 12] (key 11) (fun l => if l.side = SIDE_FLAT then 0 else 1) ≤
      m.activeLegs.toNat
  totals : SumsExact ((chain status cut gain).acctOrEmpty (key 12)).data
  free : ∀ j < 8, (positionIn ((chain status cut gain).acctOrEmpty (key 12)).data j).active = 0 →
    positionIn ((chain status cut gain).acctOrEmpty (key 12)).data j = noPosition
  one : positions (chain status cut gain) (key 12) =
    [positionIn ((chain status cut gain).acctOrEmpty (key 12)).data 0]
  leg : let l := positionIn ((chain status cut gain).acctOrEmpty (key 12)).data 0
    l.market = key 11 ∧ l.marketId = (marketAt (chain status cut gain) (key 11)).marketId ∧ l.side = SIDE_LONG ∧
    l.qty = 1000000 ∧ (0 < l.factor ∧ sideFactor l (marketAt (chain status cut gain) (key 11)) ≤ l.factor) ∧
    (marketAt (chain status cut gain) (key 11)).status ≠ STATUS_RESOLVED ∧
    l.entryK = index (marketAt (chain status cut gain) (key 11)) l.side ∧ l.posPnl = gain.toUInt64
  small : let l := positionIn ((chain status cut gain).acctOrEmpty (key 12)).data 0
    l.cachedMm.toNat ≤ 2 ^ 57 ∧ l.cachedIm.toNat ≤ 2 ^ 57
  limits : Limits (marketAt (chain status cut gain) (key 11))
  started : (marketAt (chain status cut gain) (key 11)).premiumSlot.toNat ≤ (chain status cut gain).slot.toNat
  owed : owedBy (chain status cut gain) (key 1) (key 10) (key 11) = 0 ∧
    owedBy (chain status cut gain) (key 1) (key 10) (key 12) = 8 ∧ tokens (chain status cut gain) (key 13) = 8
  bounds : AgaveTxBounds (chain status cut gain) [mkt, pfl] [] data

variable {status : UInt8} {cut : Bool} {gain : UInt8}

theorem Good.only_market (g : Good status cut gain) {k : Pubkey}
    (h : MarketOf (chain status cut gain) (key 1) (key 10) k) : k = key 11 := by
  refine Classical.byContradiction fun a => ?_
  by_cases b : k = key 12
  · exact g.size' (b ▸ h.2.1)
  · exact elsewhere status cut gain a b h.1

theorem Good.only_portfolio (g : Good status cut gain) {k : Pubkey}
    (h : PortfolioOf (chain status cut gain) (key 1) (key 10) k) : k = key 12 := by
  refine Classical.byContradiction fun b => ?_
  by_cases a : k = key 11
  · exact g.size (a ▸ h.2.1)
  · exact elsewhere status cut gain a b h.1

/-- Every account holds SOL. -/
theorem rich {k : Pubkey} {a : ChainAcct} (h : (chain status cut gain).accts k = some a) : a.lamports = 1 := by
  have h : [market status cut gain, portfolio gain, vault].find? (fun a => a.key == k) = some a := h
  have all : ∀ b ∈ [market status cut gain, portfolio gain, vault], b.lamports = 1 := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
  exact all a (List.mem_of_find?_eq_some h)

theorem rich_of {k : Pubkey} {n : Nat} (h : ((chain status cut gain).acctOrEmpty k).data.size = n + 1) :
    ((chain status cut gain).acctOrEmpty k).lamports ≠ 0 := by
  cases e : (chain status cut gain).accts k with
  | some a =>
    simp only [Chain.acctOrEmpty, e, rich e]
    decide
  | none =>
    simp only [Chain.acctOrEmpty, e] at h
    exact absurd h (Nat.succ_ne_zero _).symm

theorem Good.sane (g : Good status cut gain) : Sane (chain status cut gain) (key 1) (key 10) := by
  refine ⟨fun ps once all k hk => ?_, fun p hp => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl := g.only_market hk
    match ps, once, all with
    | [], _, _ =>
      have none_ (side : UInt8) : 0 ≤ withoutHolder (chain status cut gain) [] (key 11) side := by
        rw [ExactSums.withoutHolder_eq]
        have : (0 : Rat) ≤ ((if side = SIDE_LONG then (marketAt (chain status cut gain) (key 11)).oiLong
            else (marketAt (chain status cut gain) (key 11)).oiShort).toNat : Rat) := Rat.natCast_nonneg
        change 0 ≤ _ - 0
        grind
      exact ⟨Nat.zero_le _, Nat.zero_le _, none_ _, none_ _, Nat.zero_le _, Nat.zero_le _⟩
    | [p], _, all =>
      obtain rfl := g.only_portfolio (all p List.mem_cons_self)
      exact g.sums
    | p :: q :: ps, once, all =>
      have hp := g.only_portfolio (all p List.mem_cons_self)
      have hq := g.only_portfolio (all q (List.mem_cons_of_mem _ List.mem_cons_self))
      exact absurd (hp.trans hq.symm) fun e => (List.nodup_cons.mp once).1 (e ▸ List.mem_cons_self)
  · obtain rfl := g.only_portfolio hp
    obtain ⟨l1, l2, l3, l4, l5, l6, -⟩ := g.leg
    refine ⟨g.totals, g.free, by rw [g.one]; simp, fun l hl => ?_⟩
    rw [g.one] at hl
    obtain rfl := List.mem_singleton.mp hl
    have open_ : SIDE_LONG ≠ SIDE_FLAT := by decide
    rw [l1, l2, l3, l4]
    exact ⟨g.isMarket, rfl, .inl open_, .inr (.inl rfl), ⟨fun h => absurd h open_, fun h => absurd h (by decide)⟩,
      fun _ => l5, fun _ => l6, g.small.1, g.small.2⟩
  · obtain rfl := g.only_market hk
    exact ⟨g.limits, g.started⟩
  · rcases hk with ⟨-, hk⟩ | hk | hk
    · exact rich_of (n := 79) hk.2.1
    · exact rich_of (n := Rec.Market.size.toNat - 1) hk.2.1
    · exact rich_of (n := 967) hk.2.1

theorem Good.backed (g : Good status cut gain) : VaultCovers (chain status cut gain) (key 1) (key 10) (key 13) := by
  intro ks once
  have others : ∀ k ∈ ks.erase (key 12), owedBy (chain status cut gain) (key 1) (key 10) k = 0 := by
    intro k hk
    have ne : k ≠ key 12 := fun e => once.not_mem_erase (e ▸ hk)
    by_cases e : k = key 11
    · exact e ▸ g.owed.1
    · unfold owedBy
      rw [ite_eq_right fun h => e (g.only_market h), ite_eq_right fun h => ne (g.only_portfolio h)]
  have h := SaneStep.sum_erase (owedBy (chain status cut gain) (key 1) (key 10)) (key 12) ks
  rw [List.map_congr_left others, g.owed.2.1] at h
  have zero (xs : List Pubkey) : (xs.map fun _ => 0).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, List.sum_cons, ih]
  rw [zero] at h
  rw [g.owed.2.2]
  exact h

/-- The call, with no signer. -/
def Good.call (g : Good status cut gain) : Call where
  c := chain status cut gain
  pid := key 1
  sg := []
  ix := data
  metas := [mkt, pfl]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl _
  fits := g.bounds
  opcode := ⟨show 0 < 1 by decide, rfl⟩
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

/-- It succeeds, by sentence 6. -/
theorem Good.happened (g : Good status cut gain)
    (allowed : let m := marketAt (chain status cut gain) (key 11)
      m.status = STATUS_WINDDOWN ∨ (m.status = STATUS_ACTIVE ∧
        contracts (positionIn ((chain status cut gain).acctOrEmpty (key 12)).data 0) m = 0)) : g.call.Happened := by
  have dex : g.call.dex = key 10 := g.isPortfolio.2.2.2
  have sane : Sane g.call.c g.call.pid g.call.dex := dex ▸ g.sane
  refine ⟨itWorks g.call (positionIn ((chain status cut gain).acctOrEmpty (key 12)).data 0) (key 13) rfl rfl rfl
    sane (dex ▸ g.backed) (dex ▸ g.isPortfolio) ⟨rfl, dex ▸ g.isMarket, ?_, g.leg.1, ?_, g.leg.2.2.2.2.2.2.1, allowed⟩,
    sane⟩
  · change _ ∈ positions (chain status cut gain) (key 12)
    rw [g.one]
    exact List.mem_cons_self
  · rw [g.leg.2.2.1]
    decide

theorem portfolio_data : ((chain status cut gain).acctOrEmpty (key 12)).data = (portfolio gain).data := by
  have h : (key 11 == key 12) = false := by decide
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, portfolio, h, beq_self_eq_true]

theorem market_data : ((chain status cut gain).acctOrEmpty (key 11)).data = (market status cut gain).data := by
  simp only [Chain.acctOrEmpty, chain, WitnessAuto.mkChain, List.find?, market, beq_self_eq_true]

local macro "fast!" : tactic => `(tactic| (
  simp only [SumsExact, sumOf, heldIn, withoutHolder, exactOn, sideFactor, positions, Limits, contracts, MarketOf,
    PortfolioOf, owedBy, tokens, marketAt, portfolioAt, market_data, portfolio_data, market, portfolio, Rec.Market.readBytes, Rec.Portfolio.readBytes,
    byteArrayReadPubkey, byteArrayReadU16, fast, read_half, read_word, read_byte]
  decide +kernel))

local macro "good!" : term => `(⟨by fast!, by fast!,
  by decide +kernel, by decide +kernel, by fast!, by fast!, by fast!, by fast!, by fast!, by fast!,
  by fast!, by fast!, by fast!,
  by unfold AgaveTxBounds; decide +kernel⟩)

/-- The long side is cut to one half: the position is worth half a contract, so no whole one. -/
theorem dead : Good STATUS_ACTIVE true 0 := good!
theorem ends : Good STATUS_WINDDOWN false 0 := good!
theorem endsWithGain : Good STATUS_WINDDOWN false 7 := good!

/-- Sentence 7. -/
theorem examples : Audit.ClearPosition.Examples := by
  refine ⟨⟨dead.call, dead.happened (.inr (by fast!)), rfl, by decide +kernel⟩,
    ⟨endsWithGain.call, endsWithGain.happened (.inl (by fast!)), rfl, by decide +kernel, ?_⟩,
    ⟨ends.call, ends.happened (.inl (by fast!)), rfl, by decide +kernel, ?_⟩⟩
  · obtain ⟨⟨l, closed, money, -⟩, -⟩ := closesOnePosition _ (endsWithGain.happened (.inl (by fast!)))
    have hl : l ∈ positions (chain STATUS_WINDDOWN false 7) (key 12) := closed.2.2.1
    rw [endsWithGain.one] at hl
    have gain : 0 < l.posPnl := by
      rw [List.mem_singleton.mp hl]
      decide +kernel
    exact List.ne_nil_of_mem ((money.2.2 _).mpr (.inr ⟨rfl, gain⟩))
  · obtain ⟨⟨l, closed, money, -⟩, -⟩ := closesOnePosition _ (ends.happened (.inl (by fast!)))
    have hl : l ∈ positions (chain STATUS_WINDDOWN false 0) (key 12) := closed.2.2.1
    rw [ends.one] at hl
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    rcases (money.2.2 x).mp hx with ⟨old, other⟩ | ⟨-, gain⟩
    · have old : x ∈ positions (chain STATUS_WINDDOWN false 0) (key 12) := old
      rw [ends.one] at old
      rw [List.mem_singleton.mp old, List.mem_singleton.mp hl] at other
      exact other rfl
    · rw [List.mem_singleton.mp hl] at gain
      exact absurd gain (by decide +kernel)

end Percolator.Core.Proofs.ClearPosition.Examples
