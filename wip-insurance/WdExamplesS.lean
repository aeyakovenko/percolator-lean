import WdStuckS
import Percolator.Insurance.Abi.Insurance
import LeanSVM.Verify.CallRecordTest
import LeanSVM.Verify.MintToAccepted
set_option autoImplicit false
namespace Percolator.Insurance.Proofs.PoolExamples
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit LeanSVM.Verify.CallRecordTest
open Percolator Percolator.InsuranceModule Percolator.InsuranceModule.Rec Percolator.Insurance.Audit
open Percolator.Insurance.Abi
open Percolator.Core.Rec (Market)

/-- The two waiting times of the examples. -/
def cooldown : UInt64 := 10
def delay (waits : Bool) : UInt64 := if waits then 100 else 0

/-- The address of each example pool, and its bump. -/
def address : PoolKind → Bool → Pubkey × UInt8
  | .insurance, false => (⟨4371050752081068525, 8741437889350600561, 12910342074769967519, 2031295530860778585⟩, 255)
  | .insurance, true => (⟨102450211262624129, 5263888861900541052, 3948636862663157932, 16042204420370253610⟩, 254)
  | .buffer, false => (⟨10489483778451591626, 15868182942432725761, 4599163588507691274, 4188188925572836668⟩, 254)
  | .buffer, true => (⟨52968884161113072, 3518128573577271365, 5435465002120199239, 11633183634826033570⟩, 254)

theorem canonical (kind : PoolKind) (waits : Bool) : CanonicalBump (poolSeeds kind insMktKey cooldown (delay waits)) insPid
    (address kind waits).1 (address kind waits).2 := by
  unfold CanonicalBump
  cases kind
  all_goals
    cases waits
    all_goals decide +kernel

/-- A pool with 2,000 shares. -/
def poolAccount (kind : PoolKind) (waits : Bool) : ChainAcct :=
  ⟨(address kind waits).1, insPid, insPoolRent, patchFieldList Pool.size.toNat
    [(0, u32ToLeBytes Pool.marker), (Pool.bumpOff.toNat, [(address kind waits).2]),
     (Pool.poolKindOff.toNat, [kind.byte]), (Pool.cooldownSlotsOff.toNat, u64ToLeBytes cooldown),
     (Pool.totalSharesOff.toNat, u64ToLeBytes 2_000), (Pool.percolatorProgOff.toNat, pubkeyToBytes insCoreProgKey),
     (Pool.dexOff.toNat, pubkeyToBytes insDexKey), (Pool.marketOff.toNat, pubkeyToBytes insMktKey),
     (Pool.quoteMintOff.toNat, pubkeyToBytes insMintKey), (Pool.withdrawDelaySlotsOff.toNat, u64ToLeBytes (delay waits)),
     (Pool.marketIdOff.toNat, u64ToLeBytes insMktId)], false⟩

/-- A receipt with 1,000 of them. 400 are requested, for at most 2,400. -/
def receiptAccount (kind : PoolKind) (waits : Bool) : ChainAcct :=
  ⟨insReceiptKey, insPid, 1_500_000, patchFieldList Receipt.size.toNat
    [(0, u32ToLeBytes Receipt.marker), (Receipt.sharesOff.toNat, u64ToLeBytes 1_000),
     (Receipt.poolOff.toNat, pubkeyToBytes (address kind waits).1), (Receipt.ownerOff.toNat, pubkeyToBytes insOwnerKey),
     (Receipt.lastDepositSlotOff.toNat, u64ToLeBytes 20), (Receipt.pendingWithdrawSharesOff.toNat, u64ToLeBytes 400),
     (Receipt.withdrawUnlockSlotOff.toNat, u64ToLeBytes 150), (Receipt.withdrawRequestSlotOff.toNat, u64ToLeBytes 50),
     (Receipt.exitCapPayoutOff.toNat, u64ToLeBytes 2_400)], false⟩

/-- The market has 10,000 of each kind of money. It has also lent `lent` to winners. -/
def marketAccount (authority : Pubkey) (lent : UInt64) : ChainAcct :=
  ⟨insMktKey, insCoreProgKey, 1_000_000, patchFieldList Market.size.toNat
    [(0, u32ToLeBytes Market.marker), (Market.dexOff.toNat, pubkeyToBytes insDexKey),
     (Market.marketIdOff.toNat, u64ToLeBytes insMktId), (Market.insuranceOff.toNat, u64ToLeBytes 10_000),
     (Market.bufferOff.toNat, u64ToLeBytes 10_000), (Market.insFrontedOff.toNat, u64ToLeBytes lent),
     (Market.insuranceAuthOff.toNat, pubkeyToBytes authority),
     (Market.bufferAuthOff.toNat, pubkeyToBytes authority)], false⟩

def destination : Pubkey := ⟨41, 42, 43, 44⟩
def vault : Pubkey := ⟨45, 46, 47, 48⟩

def accounts (kind : PoolKind) (waits : Bool) (lent : UInt64) : List ChainAcct :=
  [poolAccount kind waits, receiptAccount kind waits, mkSysAcct insOwnerKey 500_000, mkInsDexAcct,
   marketAccount (address kind waits).1 lent, mkSysAcct destination 1, mkMintAcct, mkSysAcct vault 1, mkCoreProgAcct]

def metas (kind : PoolKind) (waits : Bool) : List TxAccMeta :=
  [⟨(address kind waits).1, true⟩, ⟨insReceiptKey, true⟩, ⟨insOwnerKey, false⟩, ⟨insDexKey, true⟩, ⟨insMktKey, true⟩,
   ⟨destination, true⟩, ⟨insMintKey, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩, ⟨insCoreProgKey, false⟩]

/-- The owner gives up 400 shares and accepts nothing less than all that they are worth. -/
def packet (kind : PoolKind) : ByteArray := ⟨(kind.withdrawOp :: (u64ToLeBytes 400 ++ u64ToLeBytes 2_000)).toArray⟩

theorem small (kind : PoolKind) (waits lends : Bool) : ∀ m ∈ metas kind waits,
    ((mkInsChain 200 (accounts kind waits (if lends then 500 else 0))).acctOrEmpty m.key).data.size ≤ 10_000 := by
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

/-- An example of `Withdraw`. Core stands for any program that accepts the call. -/
def attempt (kind : PoolKind) (waits lends : Bool) : Audit.Withdraw kind where
  c := mkInsChain 200 (accounts kind waits (if lends then 500 else 0))
  pid := insPid
  sg := [insOwnerKey]
  ix := packet kind
  metas := metas kind waits
  cpi := othersAccept
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 10
  fits := TxBuilderAuto.agaveTxBounds_of_slot_sizes (show 10 ≤ _ by decide) (by cases kind <;> decide) fun m member =>
    Nat.le_trans (small kind waits lends m member) (by decide)
  opcode := by cases kind <;> decide +kernel
  policy := othersAccept_allowed insPid
  unlinked := unlinked_nil

theorem signs (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).PoolCanSign := by
  unfold Audit.Withdraw.PoolCanSign DslPdaExt.IsProgramAddress
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

theorem formed (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).WellFormed := by
  have gate := signs kind waits lends
  revert gate
  unfold Audit.Withdraw.WellFormed Audit.Withdraw.Bound Attempt.Distinct IsRecord
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals
        intro gate
        exact ⟨rfl, by decide +kernel, by decide +kernel, .head _, ⟨by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, gate⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl rfl⟩

theorem lives (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).MarketLives := by
  unfold Audit.Withdraw.MarketLives IsRecordOf
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

theorem due (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).Due ∧
    0 < (attempt kind waits lends).least ∧ (attempt kind waits lends).least ≤ (attempt kind waits lends).payout := by
  refine (WithdrawPromises.fine_iff _).mp ?_
  unfold WithdrawConditions.Fine
  cases kind
  all_goals
    cases waits
    all_goals
      cases lends
      all_goals decide +kernel

/-- A program that takes every call and changes nothing accepts, whatever accounts it gets. -/
theorem takes {program : Pubkey} (notToken : program ≠ splTokenProgId) (notSystem : program ≠ systemProgId)
    {data : List UInt8} {accounts : List (Pubkey × Bool × Bool)} {c : Chain}
    (small : ∀ a ∈ accounts, (c.acctOrEmpty a.1).data.size ≤ 10_000) : Accepts othersAccept program data accounts c := by
  intro mem inv shown
  have key : memReadPubkey mem inv.progKeyPtr = program := by
    refine pubkeyToBytes_injective ?_
    rw [← memReadBytes_32_eq_pubkeyToBytes_mem]
    exact shown.program
  have unknown : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := by
    rintro (⟨w0, w1, w2, w3⟩ | zero)
    · refine notToken (key.symm.trans ?_)
      unfold memReadPubkey
      rw [w0, w1, w2, w3]
      rfl
    · refine notSystem (key.symm.trans ?_)
      exact (memIsZero32_iff_readPubkey { mem := mem } inv.progKeyPtr).mp zero
  refine ⟨mem, ite_eq_right unknown, shown.within_limits (fun info listed _ => ?_) fun _ _ => rfl⟩
  have there : cpiSnapshot mem info ∈ accounts.map fun a => CpiAccountSnapshot.of (c.acctOrEmpty a.1) :=
    shown.infos ▸ List.mem_map_of_mem listed
  obtain ⟨a, member, same⟩ := List.mem_map.mp there
  have size : (c.acctOrEmpty a.1).data.size = info.dataLen.toNat := by
    have lens := congrArg (fun s => s.data.length) same
    unfold cpiSnapshot CpiAccountSnapshot.of at lens
    exact lens.trans (SplMintTo.bytes_length mem _ _)
  have := small a member
  refine UInt64.le_iff_toNat_le.mpr (Nat.le_trans (Nat.le_of_eq size.symm) (Nat.le_trans this (by decide)))

theorem accepts (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).CoreAccepts := by
  refine ⟨?_, fun c₁ _ same => takes (show insCoreProgKey ≠ _ by decide) (show insCoreProgKey ≠ _ by decide) fun a listed => ?_⟩
  · cases kind
    all_goals
      cases waits
      all_goals
        cases lends
        all_goals decide +kernel
  · rw [(same a.1).2]
    have passed : a.1 ∈ (metas kind waits).map TxAccMeta.key := by
      change a ∈ [(insDexKey, true, false), (insMktKey, true, false), ((address kind waits).1, false, true),
        (destination, true, false), (insMintKey, false, false), (vault, true, false), (splTokenProgId, false, false)]
        at listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      unfold metas
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := listed
      all_goals simp
    obtain ⟨m, member, is⟩ := List.mem_map.mp passed
    rw [← is]
    exact small kind waits lends m member

theorem works (kind : PoolKind) (waits lends : Bool) : (attempt kind waits lends).ok :=
  WithdrawPromises.works_if _ ⟨formed .., lives .., (due ..).1, (due ..).2⟩ (accepts ..)

theorem withdraw_works : Withdraw.Works := by
  refine ⟨fun kind => ⟨⟨_, works kind true false, ?_⟩, _, works kind false false, ?_⟩, _, works .insurance true true, ?_⟩
  · cases kind
    all_goals
      unfold Audit.Withdraw.waits
      decide +kernel
  · cases kind
    all_goals
      unfold Audit.Withdraw.waits
      decide +kernel
  · decide +kernel

end Percolator.Insurance.Proofs.PoolExamples
