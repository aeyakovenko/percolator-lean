import LeanSVM.Verify.HandlerMeets
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Proofs.Records

/-!
# Percolator.Incentives.Proofs.ClaimAllowed

The reads, checks and calculation of the claim handler as conditions on the attempt, and their equivalence with the
audit's `Claim.Allowed`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry

/-- What `claim` checks, reads and writes: the same for every signer. -/
abbrev claimAs (s : PdaSigner (Fin ClaimAcc.count)) (now : UInt64) :
    VerifiedHandlerN 2 (Fin ClaimAcc.count) 1 ClaimView ClaimOut := (claim s now).toVerifiedHandlerN

theorem claim_row (s : PdaSigner (Fin ClaimAcc.count)) : (3, CheckedDispatch.exactly 8
    (Handler.signedEntry mintAuthority (claimAs s) mintTo (fun _ _ _ => true)) Err.invalidArgument) ∈ rows :=
  .tail _ (.tail _ (.tail _ (.head _)))

theorem sized : Handler.WellSized mintTo := by
  refine ⟨by decide, fun _ _ _ => ?_, by decide, fun _ _ _ => ?_, fun _ _ _ => ?_, by intro _ h; cases h⟩
  all_goals
    simp only [mintTo, BoundCpiSpecExt.unsigned]
    first
      | decide
      | exact Nat.le_of_ble_eq_true rfl

theorem claim_safe (s : PdaSigner (Fin ClaimAcc.count)) (now : UInt64) : (claimAs s now).toUpdateN.Safe := by
  refine (claimAs s now).safe
    (tSpecs := fun i => if i = 0 then EpochPool.account { writable := true } else ReceiptCheckpoint.account {
      writable := true })
    (fun i j ne => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun _ _ _ _ _ _ _ _ _ i => ?_)
  · match i, j with
    | 0, 0 => exact absurd rfl ne
    | 0, 1 => exact .inl (List.Mem.head _)
    | 1, 0 => exact .inr (List.Mem.head _)
    | 1, 1 => exact absurd rfl ne
  · match i with
    | 0 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | 1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => exact fun f hf => EpochPool.set_inside _ f hf
    | 1 => exact fun f hf => ReceiptCheckpoint.set_inside _ f hf

theorem claim_bounded (s : PdaSigner (Fin ClaimAcc.count)) (now : UInt64) : (claimAs s now).toUpdateN.Bounded := by
  refine (claimAs s now).bounded (fun p hp => ?_) (fun x long sat _ => ?_)
  · simp only [claimAs, claim, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, show 0 + 4 ≤ 208 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 104 by decide⟩
    · exact ⟨trivial, show 0 + 4 ≤ 160 by decide⟩
    · exact ⟨trivial, trivial⟩
    · exact ⟨trivial, trivial⟩
  · have cfgSize : UInt64.ofNat (x.acct ClaimAcc.cfg).data.size = 208 :=
      (sat _ (List.Mem.tail _ (List.Mem.head _))).exactSize 208 rfl
    have poolSize : UInt64.ofNat (x.acct ClaimAcc.pool).data.size = 104 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).exactSize 104 rfl
    have chkSize : UInt64.ofNat (x.acct ClaimAcc.chk).data.size = 160 :=
      (sat _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))).exactSize 160 rfl
    change 1 ≤ x.ix.size at long
    simp only [claimAs, claim]
    repeat' first
      | exact trivial
      | apply And.intro
      | intro _ _
    all_goals first
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct ClaimAcc.cfg).data.size).toNat
         rw [cfgSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct ClaimAcc.pool).data.size).toNat
         rw [poolSize]
         decide)
      | (show (_ : Nat) ≤ (UInt64.ofNat (x.acct ClaimAcc.chk).data.size).toNat
         rw [chkSize]
         decide)
      | exact Nat.le_trans (show _ ≤ 1 by decide) long

/-- What this program checks. The token program's own checks are not here, and neither is `token.key`. -/
def Ours (d : Claim) : Prop :=
  let c := d.cfg.before
  let p := d.pool.before
  let k := d.chk.before
  d.Distinct ∧ d.metas.length = 8 ∧ d.ix.size = 1 ∧ d.owner.signed ∧ d.pool.writable ∧ d.chk.writable ∧
  d.mint.writable ∧ d.dest.writable ∧
  IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧ IsRecord d.pool.old d.pid EpochPool.size
    EpochPool.marker ∧
  IsRecord d.chk.old d.pid ReceiptCheckpoint.size ReceiptCheckpoint.marker ∧
  p.cfg = d.cfg.key ∧ k.cfg = d.cfg.key ∧ p.target = k.target ∧ k.owner = d.owner.key ∧ d.mint.key = c.mint ∧
  AtCanonical (u32ToLeBytes 0x6D636E69 ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key ∧
  claimOpen c p.epoch.toNat < 2 ^ 64 ∧ claimOpen c p.epoch.toNat ≤ d.c.slot.toNat ∧
  k.lastEpoch = p.epoch ∧ k.hasClaimed = 0 ∧ 0 < k.epochScore.toNat ∧ 0 < p.totalScore.toNat ∧
  0 < p.epochMintCap.toNat ∧ p.epochMintCap ≤ c.terminalEpochMint ∧
  p.totalMinted.toNat + d.payout ≤ p.epochMintCap.toNat

/-- The signer that the check of the mint authority gives. -/
noncomputable abbrev minter (d : Claim) : PdaSigner (Fin ClaimAcc.count) := mintAuthority.gate.signer d.inputs

noncomputable abbrev claimH (d : Claim) : Handler 2 (Fin ClaimAcc.count) 1 ClaimView ClaimOut :=
  { claimAs (minter d) d.c.slot with }

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {c : β} :
    (x >>= f) = .ok c ↔ ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x
  · exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  · exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, e, h⟩ => by injection e with e; subst e; exact h⟩

theorem add_ok {a b c : UInt64} : (Scalar.add a b).eval = .ok c ↔ a.toNat + b.toNat < 2 ^ 64 ∧ c = a + b := by
  change (if a.toNat + b.toNat < 2 ^ 64 then Except.ok (a + b) else Except.error _) = .ok c ↔ _
  split
  · simp [*, eq_comm]
  · simp [*]

theorem mulDiv_ok {a b k c : UInt64} : (Scalar.mulDiv a b k).eval = .ok c ↔
    k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64 ∧ c = UInt64.ofNat (a.toNat * b.toNat / k.toNat) := by
  change (if k ≠ 0 ∧ a.toNat * b.toNat / k.toNat < 2 ^ 64
    then Except.ok (UInt64.ofNat (a.toNat * b.toNat / k.toNat)) else Except.error _) = .ok c ↔ _
  split
  · rename_i h
    simp [h.1, h.2, eq_comm]
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun p => h ⟨p.1, p.2.1⟩)

def opens (v : ClaimView) : Nat := v.genesis.toNat + (v.epoch.toNat + 1) * v.len.toNat + v.len.toNat / 2
def pay (v : ClaimView) : Nat := v.score.toNat * v.cap.toNat / v.total.toNat

theorem specs_iff (d : Claim) : (∀ p ∈ (claimH d).specs, p.2.Sat d.inputs p.1) ↔
    d.owner.signed ∧ IsRecord d.cfg.old d.pid IncentiveConfig.size IncentiveConfig.marker ∧
    (d.pool.writable ∧ IsRecord d.pool.old d.pid EpochPool.size EpochPool.marker) ∧
    (d.chk.writable ∧ IsRecord d.chk.old d.pid ReceiptCheckpoint.size ReceiptCheckpoint.marker) ∧
    d.mint.writable ∧ d.dest.writable := by
  spec_facts [claimH, claimAs, claim, IncentiveConfig.account, IncentiveConfig.accountOf, EpochPool.account,
    EpochPool.accountOf, ReceiptCheckpoint.account,
    ReceiptCheckpoint.accountOf]
  exact Iff.rfl

def viewOf (d : Claim) : ClaimView :=
  ⟨d.cfg.before.genesisSlot, d.cfg.before.epochLenSlots, d.cfg.before.terminalEpochMint, d.pool.before.epoch,
    d.pool.before.epochMintCap, d.pool.before.totalScore, d.pool.before.totalMinted, d.chk.before.epochScore⟩

theorem reads_iff (d : Claim) (v : ClaimView) : (claimH d).read.eval d.inputs = .ok v ↔
    UInt64.ofNat d.ix.size = 1 ∧ d.pool.before.cfg = d.cfg.key ∧ d.chk.before.cfg = d.cfg.key ∧
    d.pool.before.target = d.chk.before.target ∧ d.chk.before.owner = d.owner.key ∧
    d.chk.before.lastEpoch = d.pool.before.epoch ∧ d.chk.before.hasClaimed = 0 ∧ d.chk.before.epochScore ≠ 0 ∧
    d.cfg.before.mint = d.mint.key ∧ viewOf d = v := by
  simp only [claimAs, claim]
  query_ok [EpochPool.q.cfg, ReceiptCheckpoint.q.cfg, EpochPool.q.target, ReceiptCheckpoint.q.target,
    ReceiptCheckpoint.q.owner, IncentiveConfig.q.mint,
    ReceiptCheckpoint.eval_q.lastEpoch, EpochPool.eval_q.epoch, ReceiptCheckpoint.eval_q.hasClaimed,
      ReceiptCheckpoint.eval_q.epochScore,
    IncentiveConfig.eval_q.genesisSlot, IncentiveConfig.eval_q.epochLenSlots, IncentiveConfig.eval_q.terminalEpochMint,
    EpochPool.eval_q.epochMintCap, EpochPool.eval_q.totalScore, EpochPool.eval_q.totalMinted]
  exact Iff.rfl

theorem computed_iff (d : Claim) (v : ClaimView) (out : ClaimOut) :
    ((claimH d).compute v d.c.slot).eval = .ok out ↔
    opens v < 2 ^ 64 ∧ opens v ≤ d.c.slot.toNat ∧ v.cap ≠ 0 ∧ v.cap ≤ v.terminal ∧ v.total ≠ 0 ∧
    v.minted.toNat + pay v ≤ v.cap.toNat ∧
    out = ⟨UInt64.ofNat (pay v), UInt64.ofNat (v.minted.toNat + pay v)⟩ := by
  have half : (v.len >>> 1).toNat = v.len.toNat / 2 := by
    rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have nat (n : Nat) (lt : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt]
  have sum (a b : UInt64) (lt : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt lt]
  have capFits := v.cap.toNat_lt
  unfold opens pay
  rw [Nat.add_one_mul]
  simp only [claimAs, claim, Scalar.eval_bind, Scalar.eval_pure, bind_ok, Scalar.eval_ok_require, Except.ok.injEq]
  have capBool : (v.cap != 0 && decide (v.cap ≤ v.terminal)) = true ↔ v.cap ≠ 0 ∧ v.cap ≤ v.terminal := by
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have one (n : Nat) : n / (1 : UInt64).toNat = n := Nat.div_one n
  have le (a b : UInt64) : a ≤ b ↔ a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le
  constructor
  · rintro ⟨span, hs, start, h1, end_, h2, open_, h3, _, late, _, cap, p, hp, m, hm, _, within, rfl⟩
    obtain ⟨-, spanFits, rfl⟩ := mulDiv_ok.mp hs
    rw [one] at spanFits h1
    obtain ⟨o1, rfl⟩ := add_ok.mp h1
    obtain ⟨o2, rfl⟩ := add_ok.mp h2
    obtain ⟨o3, rfl⟩ := add_ok.mp h3
    obtain ⟨total, payFits, rfl⟩ := mulDiv_ok.mp hp
    obtain ⟨mintFits, rfl⟩ := add_ok.mp hm
    have n0 := nat _ spanFits
    rw [n0] at o1
    have n1 := (sum _ _ (by rw [n0]; exact o1)).trans (congrArg (v.genesis.toNat + ·) n0)
    rw [n1] at o2
    have n2 := (sum _ _ (by rw [n1]; exact o2)).trans (congrArg (· + v.len.toNat) n1)
    rw [n2, half] at o3
    have n3 := (sum (v.genesis + UInt64.ofNat (v.epoch.toNat * v.len.toNat) + v.len) (v.len >>> 1)
      (by rw [n2, half]; exact o3)).trans (congr (congrArg (· + ·) n2) half)
    have late' := (le _ _).mp (of_decide_eq_true late)
    rw [n3] at late'
    rw [nat _ payFits] at mintFits
    have n4 := (sum v.minted (UInt64.ofNat (v.score.toNat * v.cap.toNat / v.total.toNat))
      (by rw [nat _ payFits]; exact mintFits)).trans (congrArg (v.minted.toNat + ·) (nat _ payFits))
    have within' := (le _ _).mp (of_decide_eq_true within)
    rw [n4] at within'
    obtain ⟨capNe, capLe⟩ := capBool.mp cap
    refine ⟨by omega, by omega, capNe, capLe, total, within', ?_⟩
    rw [← n4, UInt64.ofNat_toNat]
  · rintro ⟨fits, late, capNe, capLe, total, within, rfl⟩
    have spanFits : v.epoch.toNat * v.len.toNat < 2 ^ 64 := by omega
    have n0 := nat _ spanFits
    have o1 : v.genesis.toNat + (UInt64.ofNat (v.epoch.toNat * v.len.toNat)).toNat < 2 ^ 64 := by omega
    have n1 := sum _ _ o1
    have o2 : (v.genesis + UInt64.ofNat (v.epoch.toNat * v.len.toNat)).toNat + v.len.toNat < 2 ^ 64 := by omega
    have n2 := sum _ _ o2
    have o3 : (v.genesis + UInt64.ofNat (v.epoch.toNat * v.len.toNat) + v.len).toNat + (v.len >>> 1).toNat
        < 2 ^ 64 := by omega
    have n3 := sum _ _ o3
    have payFits : v.score.toNat * v.cap.toNat / v.total.toNat < 2 ^ 64 := by omega
    have n4 := nat _ payFits
    have o4 : v.minted.toNat + (UInt64.ofNat (v.score.toNat * v.cap.toNat / v.total.toNat)).toNat < 2 ^ 64 := by
      omega
    have n5 := sum _ _ o4
    refine ⟨_, mulDiv_ok.mpr ⟨by decide, by rw [one]; exact spanFits, by rw [one]⟩, _, add_ok.mpr ⟨o1, rfl⟩, _,
      add_ok.mpr ⟨o2, rfl⟩, _, add_ok.mpr ⟨o3, rfl⟩, (), decide_eq_true ((le _ _).mpr (by omega)), (),
      capBool.mpr ⟨capNe, capLe⟩, _, mulDiv_ok.mpr ⟨total, payFits, rfl⟩, _, add_ok.mpr ⟨o4, rfl⟩, (),
      decide_eq_true ((le _ _).mpr (by omega)), ?_⟩
    rw [show v.minted + UInt64.ofNat (v.score.toNat * v.cap.toNat / v.total.toNat) =
      UInt64.ofNat (v.minted.toNat + v.score.toNat * v.cap.toNat / v.total.toNat) by
        rw [← UInt64.ofNat_toNat (x := v.minted + UInt64.ofNat (v.score.toNat * v.cap.toNat / v.total.toNat)),
          n5, n4]]

theorem claim_iff (d : Claim) :
    d.Meets (claimH d) ∧ mintAuthority.matchesPda d.inputs = true ↔ Ours d := by
  have pda : mintAuthority.matchesPda d.inputs = true ↔
      AtCanonical (u32ToLeBytes 0x6D636E69 ++ pubkeyToBytes d.cfg.key) d.pid d.auth.key := by
    have flat : mintAuthority.toPdaSeeds.flatBytes d.inputs = u32ToLeBytes 0x6D636E69 ++ pubkeyToBytes d.cfg.key := by
      simp [mintAuthority, DslPdaExt.PdaSeeds.flatBytes, DslPdaExt.PdaSeedItem.bytes]
      rfl
    refine (DslPdaExt.PdaCheck.matchesPda_iff mintAuthority _).trans ?_
    unfold DslPdaExt.PdaSeeds.canonical AtCanonical
    rw [flat]
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨b, h⟩
      have same : mintAuthority.bump d.inputs = b := by
        unfold DslPdaExt.PdaCheck.bump DslPdaExt.PdaSeeds.canonical
        rw [flat]
        exact congrArg (fun o => (o.map Prod.snd).getD 0) h
      rw [same]
      exact h
  have pos (x : UInt64) : 0 < x.toNat ↔ x ≠ 0 :=
    ⟨fun h z => (by rw [z] at h; exact absurd h (by decide)),
      fun h => Nat.pos_of_ne_zero fun z => h (UInt64.toNat_inj.mp z)⟩
  rw [pda]
  unfold Ours
  dsimp only
  rw [pos, pos, pos, ← d.ix_size_iff 1 (by decide)]
  constructor
  · rintro ⟨⟨count, distinct, sat, v, new, read, computed⟩, canon⟩
    obtain ⟨signed, cfg, ⟨wp, pool⟩, ⟨wc, chk⟩, wm, wd⟩ := (specs_iff d).mp sat
    obtain ⟨len, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ := (reads_iff d v).mp read
    obtain ⟨o1, o2, o3, o4, o5, o6, -⟩ := (computed_iff d _ new).mp computed
    exact ⟨distinct, count, len, signed, wp, wc, wm, wd, cfg, pool, chk, c1, c2, c3, c4, c8.symm, canon, o1, o2, c5,
      c6, c7, o5, o3, o4, o6⟩
  · rintro ⟨distinct, count, len, signed, wp, wc, wm, wd, cfg, pool, chk, c1, c2, c3, c4, c8, canon, o1, o2, c5,
      c6, c7, o5, o3, o4, o6⟩
    exact ⟨⟨count, distinct, (specs_iff d).mpr ⟨signed, cfg, ⟨wp, pool⟩, ⟨wc, chk⟩, wm, wd⟩, viewOf d, _,
      (reads_iff d _).mpr ⟨len, c1, c2, c3, c4, c5, c6, c7, c8.symm, rfl⟩,
      (computed_iff d _ _).mpr ⟨o1, o2, o3, o4, o5, o6, rfl⟩⟩, canon⟩

theorem allowed_iff (d : Claim) : d.Allowed ↔ Ours d ∧ d.token.key = splTokenProgId := by
  unfold Claim.Allowed Ours
  dsimp only
  unfold Claim.Requested
  dsimp only
  exact ⟨fun ⟨⟨a1, a2, a3, a4, a5, a6, a25, a26, a24, a27, a14, a7, a8, a9, a10, a11, a12, a13, a17, a18, a19, a16⟩,
      a15, a20, a21, a22, a23⟩ => ⟨⟨a1, a2, a3, a4, a5, a6, a25, a26, a7, a8, a9, a10, a11, a12, a13, a27, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23⟩, a24⟩,
    fun ⟨⟨a1, a2, a3, a4, a5, a6, a25, a26, a7, a8, a9, a10, a11, a12, a13, a27, a14, a15,
      a16, a17, a18, a19, a20, a21, a22, a23⟩, a24⟩ =>
      ⟨⟨a1, a2, a3, a4, a5, a6, a25, a26, a24, a27, a14, a7, a8, a9, a10, a11, a12, a13, a17, a18, a19, a16⟩,
      a15, a20, a21, a22, a23⟩⟩

end Percolator.Incentives
