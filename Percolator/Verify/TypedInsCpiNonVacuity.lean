import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.ConstructiveAuto
import LeanSVM.Verify.CalleeLink
namespace Percolator.Verify.TypedInsCpiNonVacuity
open LeanSVM LeanSVM.Verify LeanSVM.ABI Percolator Percolator.Core AccountView
open Percolator.Verify.TypedInsuranceSpecs ConstructiveAuto TxForward SymExec MathSpecs FrameAuto
def DepositPost (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let ins := memReadU64 mem (mi.dataPtr + MktOff.insurance)
  ins.toNat + amt.toNat < 2 ^ 64 ∧ memReadU64 prop (mi.dataPtr + MktOff.insurance) = ins + amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)
def WithdrawPost (off : UInt64) (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let cash := memReadU64 mem (mi.dataPtr + off)
  amt.toNat ≤ cash.toNat ∧ memReadU64 prop (mi.dataPtr + off) = cash - amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)
def CoreInsDepositAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = IxOp.depositInsurance → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → DepositPost mem prop inv mi
def CoreWithdrawAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → WithdrawPost off mem prop inv mi
theorem coreInsDepositCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    CoreInsDepositCpiContract percProgId hCpi ↔ ∀ mem inv, CoreInsDepositAt percProgId hCpi mem inv :=
  ⟨fun h m i p a => h m p i a, fun h m p i a => h m i p a⟩
theorem coreWithdrawCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) :
    CoreWithdrawCpiContract percProgId hCpi op off ↔ ∀ mem inv, CoreWithdrawAt percProgId hCpi op off mem inv :=
  ⟨fun h m i p a => h m p i a, fun h m p i a => h m i p a⟩
structure InfoPadding (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation) : Prop where
  (progKey : inv₂.progKeyPtr = inv₁.progKeyPtr) (metasPtr : inv₂.metasPtr = inv₁.metasPtr)
  (metasLen : inv₂.metasLen = inv₁.metasLen) (dataPtr : inv₂.dataPtr = inv₁.dataPtr)
  (dataLen : inv₂.dataLen = inv₁.dataLen) (seedsPtr : inv₂.seedsPtr = inv₁.seedsPtr)
  (seedsLen : inv₂.seedsLen = inv₁.seedsLen) (caller : inv₂.callerProgramId = inv₁.callerProgramId)
  (txAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated) (nodup₁ : (inv₁.infos.map (cpiInfoKey mem)).Nodup)
  (nodup₂ : (inv₂.infos.map (cpiInfoKey mem)).Nodup) (sub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos)
theorem cpiMetaInfo_of_padding {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} {i : Nat} {mi : CpiAccountInfo}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h : cpiMetaInfo mem inv₂ i = some mi) : cpiMetaInfo mem inv₁ i = some mi := by
  unfold cpiMetaInfo at h ⊢
  rw [hPad.metasPtr, hPad.metasLen] at h
  cases hm : (decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat)[i]? with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.bind_some] at h ⊢
    obtain ⟨-, -, -, -, _, hRes, -⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk
    cases h1 : resolveCpiInfo mem inv₁ m.pubkeyPtr with
    | none =>
      exact absurd ((resolveCpiInfos_none_iff_exists_missing mem inv₁).mpr ⟨m, List.mem_of_getElem? hm,
        (cpi_find_none_iff_not_mem (cpiInfoKey mem) inv₁.infos _).mp h1⟩) (hRes ▸ Option.some_ne_none _)
    | some a =>
      have h2 := cpi_resolveKey_eq_of_subset_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ a hPad.nodup₁
        hPad.nodup₂ hPad.sub h1
      exact (Option.some.inj (h2.symm.trans h)) ▸ rfl
theorem faithful_padding_reflects {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} {prop : UInt64 → UInt8} {mi : CpiAccountInfo}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true) (hProg : isProgInv pk mem inv₂)
    (hCall : calleeLinkedCpiHandler pk entry fb mem inv₂ = (0, prop)) (hMi : cpiMetaInfo mem inv₂ 1 = some mi) :
    isProgInv pk mem inv₁ ∧ calleeLinkedCpiHandler pk entry fb mem inv₁ = (0, prop) ∧
      cpiMetaInfo mem inv₁ 1 = some mi := by
  have hProg1 : isProgInv pk mem inv₁ := by
    unfold isProgInv at hProg ⊢
    rwa [← hPad.progKey]
  refine ⟨hProg1, ?_, cpiMetaInfo_of_padding hPad hOk hMi⟩
  rw [← calleeLinkedCpiHandler_eq_of_subset_unique pk entry fb mem inv₁ inv₂ hPad.progKey hPad.metasPtr
    hPad.metasLen hPad.dataPtr hPad.dataLen hPad.seedsPtr hPad.seedsLen hPad.caller hPad.txAlloc hProg1
    hPad.nodup₁ hPad.nodup₂ hPad.sub hOk]
  exact hCall
theorem coreInsDepositAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} (hPad : InfoPadding mem inv₁ inv₂)
    (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₁) :
    CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hP1, hC1, hM1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  simpa only [DepositPost, hPad.dataPtr] using h₁ prop mi hC1 hP1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hM1 hLen
theorem coreWithdrawAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {op : UInt8} {off : UInt64} {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₁) :
    CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hP1, hC1, hM1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  simpa only [WithdrawPost, hPad.dataPtr] using
    h₁ prop mi hC1 hP1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hM1 hLen
def pkPerc : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMkt : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkSrcTok : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkDummy : Pubkey := ⟨107, 0, 0, 0⟩
private def pkVaultReal : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩
private def BASE_MEM : UInt64 := 0x4_0000_0000
private def accBlk (i : Nat) : UInt64 := BASE_MEM + UInt64.ofNat (0x1000 * (i + 1))
private def dexByte (n : Nat) : UInt8 :=
  if n < 4 then u64Byte MAGIC_DEX.toUInt64 n else if n == 6 then 6 else if 8 ≤ n ∧ n < 40 then pubkeyByte pkMint (n - 8)
  else if 40 ≤ n ∧ n < 72 then pubkeyByte pkVaultReal (n - 40) else 0
private def mktByte (n : Nat) : UInt8 :=
  if n < 4 then u64Byte MAGIC_MARKET.toUInt64 n else if n == 4 then STATUS_ACTIVE
  else if 16 ≤ n ∧ n < 48 then pubkeyByte pkDex (n - 16)
  else if 184 ≤ n ∧ n < 192 then u64Byte 500 (n - 184)
  else if 368 ≤ n ∧ n < 400 then pubkeyByte pkOwner (n - 368) else 0
private def tokByte (owner : Pubkey) (n : Nat) : UInt8 :=
  if n < 32 then pubkeyByte pkMint n else if n < 64 then pubkeyByte owner (n - 32)
  else if n < 72 then u64Byte 1_000 (n - 64) else if n == 108 then 1 else 0
private def acctByte (key owner : Pubkey) (sz : Nat) (d : Nat → UInt8) (b off : UInt64) : UInt8 :=
  let n := off.toNat
  if n < 32 then pubkeyByte key n else if n < 64 then pubkeyByte owner (n - 32)
  else if n < 72 then u64Byte 1_000_000 (n - 64) else if n < 80 then u64Byte (UInt64.ofNat sz) (n - 72)
  else if 128 ≤ n ∧ n < 128 + sz then d (n - 128)
  else if 896 ≤ n ∧ n < 936 then
    let ip := n - 896
    if ip < 8 then u64Byte b ip else if ip < 16 then u64Byte (b + 0x40) (ip - 8)
    else if ip < 24 then u64Byte (UInt64.ofNat sz) (ip - 16)
    else if ip < 32 then u64Byte (b + 0x80) (ip - 24) else u64Byte (b + 0x20) (ip - 32)
  else 0
private def metaByte (pkPtr : UInt64) (isW isS : UInt8) (k : Nat) : UInt8 :=
  if k < 8 then u64Byte pkPtr k else if k == 8 then isW else if k == 9 then isS else 0
private def hdrByte (off : Nat) : UInt8 :=
  if 0x100 ≤ off ∧ off < 0x120 then pubkeyByte pkPerc (off - 0x100)
  else if 0x200 ≤ off ∧ off < 0x210 then metaByte (accBlk 0) 1 0 (off - 0x200)
  else if 0x210 ≤ off ∧ off < 0x220 then metaByte (accBlk 2) 1 0 (off - 0x210)
  else if 0x220 ≤ off ∧ off < 0x230 then metaByte (accBlk 3) 0 1 (off - 0x220)
  else if 0x230 ≤ off ∧ off < 0x240 then metaByte (accBlk 4) 1 0 (off - 0x230)
  else if 0x240 ≤ off ∧ off < 0x250 then metaByte (accBlk 5) 0 0 (off - 0x240)
  else if 0x250 ≤ off ∧ off < 0x260 then metaByte (accBlk 6) 1 0 (off - 0x250)
  else if 0x260 ≤ off ∧ off < 0x270 then metaByte (accBlk 7) 0 0 (off - 0x260)
  else if off == 0x400 then IxOp.depositInsurance
  else if 0x401 ≤ off ∧ off < 0x409 then u64Byte 100 (off - 0x401) else 0
def depMem (x : UInt64) : UInt8 :=
  if x < BASE_MEM ∨ x ≥ BASE_MEM + 0x9000 then 0 else
    let off := (x - BASE_MEM) &&& 0xfff
    match ((x - BASE_MEM) >>> 12).toNat with
    | 0 => hdrByte off.toNat
    | 1 => acctByte pkDex pkPerc Dex.size.toNat dexByte (accBlk 0) off
    | 2 => acctByte pkDummy pkPerc Market.size.toNat (fun _ => 0) (accBlk 1) off
    | 3 => acctByte pkMkt pkPerc Market.size.toNat mktByte (accBlk 2) off
    | 4 => acctByte pkOwner systemProgId 0 (fun _ => 0) (accBlk 3) off
    | 5 => acctByte pkSrcTok splTokenProgId 165 (tokByte pkOwner) (accBlk 4) off
    | 6 => acctByte pkMint splTokenProgId 82 (fun n => if n == 44 then 6 else if n == 45 then 1 else 0) (accBlk 5) off
    | 7 => acctByte pkVaultReal splTokenProgId 165 (tokByte pkVaultReal) (accBlk 6) off
    | 8 => acctByte splTokenProgId systemProgId 0 (fun _ => 0) (accBlk 7) off
    | _ => 0
private def mkInfo (i : Nat) (dataLen : UInt64) (isS isW : Bool) : CpiAccountInfo :=
  let b := accBlk i
  ⟨b + 0x380, b, b + 0x40, dataLen, b + 0x80, b + 0x20, isS, isW⟩
def dummyInfo : CpiAccountInfo := mkInfo 1 Market.size false false
def f13MktInfo : CpiAccountInfo := mkInfo 2 Market.size false true
def f13Inv : CpiInvocation where
  progKeyPtr := BASE_MEM + 0x100
  metasPtr := BASE_MEM + 0x200
  metasLen := 7
  dataPtr := BASE_MEM + 0x400
  dataLen := 9
  infos := [mkInfo 0 Dex.size false true, dummyInfo, f13MktInfo, mkInfo 3 0 true false, mkInfo 4 165 false true,
    mkInfo 5 82 false false, mkInfo 6 165 false true, mkInfo 7 0 false false]
  seedsPtr := 0
  seedsLen := 0
def faithfulCoreCpiHandler : VerifyCpiHandler :=
  calleeLinkedCpiHandler pkPerc (calleeEntryOfProgram Percolator.Core.dispatch) defaultCpiHandler
deriving instance DecidableEq for CpiAccountInfo
private def f13Res : List CpiAccountInfo :=
  [mkInfo 0 Dex.size false true, f13MktInfo, mkInfo 3 0 true false, mkInfo 4 165 false true,
   mkInfo 5 82 false false, mkInfo 6 165 false true, mkInfo 7 0 false false]
private def mkSpec (key owner : Pubkey) (dataLen : UInt64) (isS isW : Bool) : SerializedAccSpec :=
  { key, owner, lamports := 1_000_000, dataLen,
    isSigner := if isS then 1 else 0, isWritable := if isW then 1 else 0 }
private def f13Specs : List SerializedAccSpec :=
  [mkSpec pkDex pkPerc Dex.size false true, mkSpec pkMkt pkPerc Market.size false true,
   mkSpec pkOwner systemProgId 0 true false, mkSpec pkSrcTok splTokenProgId 165 false true,
   mkSpec pkMint splTokenProgId 82 false false, mkSpec pkVaultReal splTokenProgId 165 false true,
   mkSpec splTokenProgId systemProgId 0 false false]
private abbrev f13A (k : Nat) : AccountView := accPtr ACC_MEM_LO f13Specs k
private abbrev f13Ix : Ptr := afterAccsPtr ACC_MEM_LO f13Specs + 8
private theorem f13_res_ok : resolveCpiInfos depMem f13Inv = some f13Res := by decide
private theorem f13_specs_eq : cpiCalleeAccSpecs depMem f13Inv = f13Specs := by decide
private theorem f13_res_len : f13Res.length = 7 := rfl
private theorem f13_specs_len : f13Specs.length = 7 := rfl
private theorem f13_get (k : Nat) (hk : k < 7) :
    (f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr.toNat < 2 ^ 42 ∧
    (f13Res[k]'(f13_res_len.symm ▸ hk)).dataLen.toNat ≤ 512 ∧
    (f13A k).toNat < 2 ^ 41 ∧
    (f13Specs[k]'(f13_specs_len.symm ▸ hk)).isDup = false ∧
    (f13Specs[k]'(f13_specs_len.symm ▸ hk)).lamports = 1_000_000 :=
  (by decide : ∀ j : Fin 7,
    (f13Res[j.1]'(f13_res_len.symm ▸ j.isLt)).dataPtr.toNat < 2 ^ 42 ∧
    (f13Res[j.1]'(f13_res_len.symm ▸ j.isLt)).dataLen.toNat ≤ 512 ∧
    (f13A j.1).toNat < 2 ^ 41 ∧
    (f13Specs[j.1]'(f13_specs_len.symm ▸ j.isLt)).isDup = false ∧
    (f13Specs[j.1]'(f13_specs_len.symm ▸ j.isLt)).lamports = 1_000_000) ⟨k, hk⟩
private theorem di {p l q w x : Ptr} (h : p.toNat + l.toNat ≤ q.toNat ∨ q.toNat + w.toNat ≤ p.toNat)
    (hx : inSpan q w x) : ¬ inSpan p l x := not_inSpan_of_spansDisjoint h hx
private theorem bind_eq {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {v : α} {s s1 : SvmState}
    (hm : m s = .ok v s1) : (m >>= k) s = k v s1 := by
  change SolanaM.bind m k s = k v s1
  unfold SolanaM.bind
  rw [hm]
private theorem u64_add2 {p : Ptr} (hp : p.toNat < 2 ^ 42) {a b : Nat} (ha : a < 1024) (hb : b < 64) :
    p + UInt64.ofNat a + UInt64.ofNat b = p + UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  have h1 : (p + UInt64.ofNat a).toNat = p.toNat + a := u64_add_ofNat_toNat_noWrap (by omega)
  rw [u64_add_ofNat_toNat_noWrap (by omega), h1, u64_add_ofNat_toNat_noWrap (by omega)]
  omega
private theorem rd32_eq {m1 m2 : UInt64 → UInt8} {p1 p2 : Ptr}
    (h : ∀ i : Nat, i < 4 → m1 (p1 + UInt64.ofNat i) = m2 (p2 + UInt64.ofNat i)) :
    memReadU32 m1 p1 = memReadU32 m2 p2 := by
  have h0 := h 0 (by decide)
  rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
  unfold memReadU32
  rw [h0, show (1 : UInt64) = UInt64.ofNat 1 from rfl, h 1 (by decide),
    show (2 : UInt64) = UInt64.ofNat 2 from rfl, h 2 (by decide),
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, h 3 (by decide)]
private def f13Write (x : Ptr) : Prop :=
  transferBalanceWrites (f13A 3) (f13A 5) x ∨
  (inSpan (dataPtr (f13A 1) + Market.insuranceOff) 8 x ∨
   (inSpan (dataPtr (f13A 0) + Dex.totalInsuranceOff) 8 x ∨
    inSpan (dataPtr (f13A 0) + Dex.vaultBalanceOff) 8 x))
private theorem f13_av (p l : Ptr) (h :
    (p.toNat + l.toNat ≤ (dataPtr (f13A 3) + 64).toNat ∨ (dataPtr (f13A 3) + 64).toNat + 8 ≤ p.toNat) ∧
    (p.toNat + l.toNat ≤ (dataPtr (f13A 5) + 64).toNat ∨ (dataPtr (f13A 5) + 64).toNat + 8 ≤ p.toNat) ∧
    (p.toNat + l.toNat ≤ (dataPtr (f13A 1) + Market.insuranceOff).toNat ∨
      (dataPtr (f13A 1) + Market.insuranceOff).toNat + 8 ≤ p.toNat) ∧
    (p.toNat + l.toNat ≤ (dataPtr (f13A 0) + Dex.totalInsuranceOff).toNat ∨
      (dataPtr (f13A 0) + Dex.totalInsuranceOff).toNat + 8 ≤ p.toNat) ∧
    (p.toNat + l.toNat ≤ (dataPtr (f13A 0) + Dex.vaultBalanceOff).toNat ∨
      (dataPtr (f13A 0) + Dex.vaultBalanceOff).toNat + 8 ≤ p.toNat)) :
    ∀ x, inSpan p l x → ¬ f13Write x := by
  rintro x hx (ht | h1 | h2 | h3')
  · exact ht.elim (di h.1.symm hx) (di h.2.1.symm hx)
  · exact di h.2.2.1.symm hx h1
  · exact di h.2.2.2.1.symm hx h2
  · exact di h.2.2.2.2.symm hx h3'
private theorem f13_tail_ok (s : SvmState)
    (hXfer : TransferInputs s (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) 100 6)
    (hRoom : StackRoom s 377) (hSig : s.mem (f13A 2 + ABI.accIsSignerOffset) ≠ 0)
    (hMIns : s.readU64 (dataPtr (f13A 1) + Market.insuranceOff) = 500)
    (hDTot : s.readU64 (dataPtr (f13A 0) + Dex.totalInsuranceOff) = 0)
    (hDVlt : s.readU64 (dataPtr (f13A 0) + Dex.vaultBalanceOff) = 0) :
    ∃ t, (do CPI.tokenTransferChecked (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) 100 6
             let _ ← Market.add_insurance (dataPtr (f13A 1)) 100
             let _ ← Dex.add_totalInsurance (dataPtr (f13A 0)) 100
             let _ ← Dex.add_vaultBalance (dataPtr (f13A 0)) 100
             pure ()) s = .ok () t ∧
      MemStackOr s t f13Write ∧ t.readU64 (dataPtr (f13A 1) + Market.insuranceOff) = 600 := by
  let dD := dataPtr (f13A 0)
  let mD := dataPtr (f13A 1)
  obtain ⟨t1, h1, hp1⟩ := tokenTransferChecked_exec_ok hXfer hRoom hSig
  have hm : t1.readU64 (mD + Market.insuranceOff) = 500 := by
    rw [hp1.memory.readU64_disjoint ⟨by decide, by decide⟩ fun _ hx h =>
      h.elim (di (by decide) hx) (di (by decide) hx), hMIns]
  have s2 := fwd_addU64AtErr mD Market.insuranceOff 100 Err.arithmeticOverflow t1
    (hm.symm ▸ (by decide : UInt64.toNat 500 + UInt64.toNat 100 < 2 ^ 64)) (by decide)
  let t2 := t1.writeU64 (mD + Market.insuranceOff) (t1.readU64 (mD + Market.insuranceOff) + 100)
  have hd1 : t2.readU64 (dD + Dex.totalInsuranceOff) = 0 := by
    rw [(hp1.memory.trans_union s2.mem).readU64_disjoint ⟨by decide, by decide⟩ fun _ hx h => by
      rcases h with ht | hm'
      · exact ht.elim (di (by decide) hx) (di (by decide) hx)
      · exact di (by decide) hx hm', hDTot]
  have s3 := fwd_addU64AtErr dD Dex.totalInsuranceOff 100 Err.arithmeticOverflow t2
    (hd1.symm ▸ (by decide : UInt64.toNat 0 + UInt64.toNat 100 < 2 ^ 64)) (by decide)
  let t3 := t2.writeU64 (dD + Dex.totalInsuranceOff) (t2.readU64 (dD + Dex.totalInsuranceOff) + 100)
  have hd2 : t3.readU64 (dD + Dex.vaultBalanceOff) = 0 := by
    rw [((hp1.memory.trans_union s2.mem).trans_union s3.mem).readU64_disjoint ⟨by decide, by decide⟩ fun _ hx h => by
      rcases h with (ht | hm') | h3'
      · exact ht.elim (di (by decide) hx) (di (by decide) hx)
      · exact di (by decide) hx hm'
      · exact di (by decide) hx h3', hDVlt]
  have s4 := fwd_addU64AtErr dD Dex.vaultBalanceOff 100 Err.arithmeticOverflow t3
    (hd2.symm ▸ (by decide : UInt64.toNat 0 + UInt64.toNat 100 < 2 ^ 64)) (by decide)
  refine ⟨_, ?_, hp1.memory.trans_union (s2.mem.trans_union (s3.mem.trans_union s4.mem)), ?_⟩
  · change (CPI.tokenTransferChecked (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) 100 6 >>= fun _ =>
      Market.add_insurance mD 100 >>= fun _ => Dex.add_totalInsurance dD 100 >>= fun _ =>
      Dex.add_vaultBalance dD 100 >>= fun _ => pure ()) s = .ok () _
    unfold Market.add_insurance Dex.add_totalInsurance Dex.add_vaultBalance
    rw [bind_eq h1, bind_eq s2.run, bind_eq s3.run, bind_eq s4.run]
    rfl
  · rw [(s3.mem.trans_union s4.mem).readU64_disjoint ⟨by decide, by decide⟩ fun _ hx h =>
      h.elim (di (by decide) hx) (di (by decide) hx), SvmState.readU64_writeU64_same, hm]
    rfl
private def depPrefix (input : Ptr) :
    SolanaM (AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr × UInt64 × UInt8) := do
  let (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ix, progId) ← VaultOps.VaultTransferAccs.unpack input
  SolanaM.require (ix.len >= 9) Err.invalidInstructionData
  AccountView.requireSigner depositor
  AccountView.requireWritable dex
  AccountView.requireWritable mkt
  AccountView.requireWritable srcTok
  AccountView.requireWritable vaultPda
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  let dData := AccountView.dataPtr dex
  let mData := AccountView.dataPtr mkt
  requireKeyEq (AccountView.keyPtr dex) (Market.ptr_dex mData) PErr.dexMismatch
  Kernels.checkDexVaultAndMint dData mint vaultPda tokProg
  requireKeyNe (AccountView.keyPtr srcTok) (AccountView.keyPtr vaultPda) PErr.aliasedAccounts
  let st ← Market.get_status mData
  SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
  let amount ← loadU64 ix.ptr 1
  SolanaM.require (amount > 0) PErr.invalidParams
  let dec ← Dex.get_decimals dData
  pure (dex, mkt, depositor, srcTok, mint, vaultPda, tokProg, ix, progId, amount, dec)
private theorem split_eq (input : Ptr) :
    VaultOps.handleDepositInsurance input = (do
      let (dex, mkt, dep, src, mint, vlt, tok, _, _, amt, dec) ← depPrefix input
      CPI.tokenTransferChecked tok src mint vlt dep amt dec
      let _ ← Market.add_insurance (AccountView.dataPtr mkt) amt
      let _ ← Dex.add_totalInsurance (AccountView.dataPtr dex) amt
      let _ ← Dex.add_vaultBalance (AccountView.dataPtr dex) amt
      pure ()) := by
  simp only [depPrefix, VaultOps.handleDepositInsurance, bind_assoc, pure_bind]
section F13Marshal
private theorem cs_dp (k : Nat) (hk : k < 7) : (AccountView.dataPtr (f13A k)).toNat < 2 ^ 42 := by
  have hAcc : (f13A k).toNat < 2 ^ 41 := (f13_get k hk).2.2.1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  change (f13A k + ABI.accDataOffset).toNat < 2 ^ 42
  rw [u64_add_toNat_noWrap (by omega), h88]
  omega
variable {cs : SvmState} (hM : marshalCpiCalleeState pkPerc depMem f13Inv = some cs)
include hM
private theorem cs_hv : ValidSerializedInput cs ACC_MEM_LO f13Specs 9 := by
  simpa only [f13_specs_eq, show f13Inv.dataLen = 9 from rfl] using marshalCpiCalleeState_valid_input hM
private theorem cs_slot (k : Nat) (hk : k < 7 := by decide) :
    cs.readU8 (f13A k) = nonDupMarker ∧
    cs.readU8 (f13A k + ABI.accIsSignerOffset) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).isSigner ∧
    cs.readU8 (f13A k + ABI.accIsWritableOffset) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).isWritable ∧
    readPubkey cs (AccountView.keyPtr (f13A k)) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).key ∧
    readPubkey cs (AccountView.ownerPtr (f13A k)) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).owner ∧
    cs.readU64 (f13A k + ABI.accLamportsOffset) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).lamports ∧
    cs.readU64 (f13A k + ABI.accDataLenOffset) = (f13Specs[k]'(f13_specs_len.symm ▸ hk)).dataLen := by
  have vs := (cs_hv hM).slotsValid k (f13_specs_len.symm ▸ hk)
  unfold ValidAccSlot at vs
  rw [ite_eq_right (Bool.eq_false_iff.mp (f13_get k hk).2.2.2.1)] at vs
  exact ⟨vs.1, vs.2.1, vs.2.2.1, vs.2.2.2.2.1, vs.2.2.2.2.2.1, vs.2.2.2.2.2.2.1, vs.2.2.2.2.2.2.2.1⟩
private theorem cs_byte (k off : Nat) (v : UInt8) (hk : k < 7 := by decide)
    (hoff : off < (f13Res[k]'(f13_res_len.symm ▸ hk)).dataLen.toNat := by decide)
    (hd : depMem ((f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off) = v := by decide) :
    cs.mem (AccountView.dataPtr (f13A k) + UInt64.ofNat off) = v := by
  have hm := marshalCpiCalleeState_data_byte hM f13_res_ok (f13_res_len.symm ▸ hk)
    (by simpa only [f13_specs_eq] using (f13_get k hk).2.2.2.1) hoff
  rw [f13_specs_eq] at hm
  exact hm.trans hd
private theorem cs_u64 (k off : Nat) (v : UInt64) (hk : k < 7 := by decide)
    (hoff : off + 8 ≤ (f13Res[k]'(f13_res_len.symm ▸ hk)).dataLen.toNat := by decide)
    (hd : memReadU64 depMem ((f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off) = v := by rfl) :
    cs.readU64 (AccountView.dataPtr (f13A k) + UInt64.ofNat off) = v := by
  obtain ⟨hRP, hRL, -⟩ := f13_get k hk
  have hm := marshalCpiCalleeState_data_u64 hM f13_res_ok (f13_res_len.symm ▸ hk)
    (by simpa only [f13_specs_eq] using (f13_get k hk).2.2.2.1) hoff (by omega)
  rw [f13_specs_eq] at hm
  exact hm.trans hd
private theorem cs_pk (k off : Nat) (v : Pubkey) (hk : k < 7 := by decide)
    (hoff : off + 32 ≤ (f13Res[k]'(f13_res_len.symm ▸ hk)).dataLen.toNat := by decide)
    (hd : memReadPubkey depMem ((f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off) = v := by decide) :
    readPubkey cs (AccountView.dataPtr (f13A k) + UInt64.ofNat off) = v := by
  obtain ⟨hRP, hRL, -⟩ := f13_get k hk
  have hw (j : Nat) (hj : j < 4) : cs.readU64 (AccountView.dataPtr (f13A k) + UInt64.ofNat off +
      UInt64.ofNat (8 * j)) =
      memReadU64 depMem ((f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off + UInt64.ofNat (8 * j)) := by
    rw [u64_add2 (cs_dp k hk) (by omega) (by omega), u64_add2 hRP (by omega) (by omega)]
    exact cs_u64 hM k (off + 8 * j) _ hk (by omega) rfl
  have h0 := hw 0 (by decide)
  simp only [Nat.mul_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
  rw [← hd, readPubkey, memReadPubkey, h0, show (8 : UInt64) = UInt64.ofNat 8 from rfl, hw 1 (by decide),
    show (16 : UInt64) = UInt64.ofNat 16 from rfl, hw 2 (by decide),
    show (24 : UInt64) = UInt64.ofNat 24 from rfl, hw 3 (by decide)]
private theorem cs_u32 (k off : Nat) (v : UInt32) (hk : k < 7 := by decide)
    (hoff : off + 4 ≤ (f13Res[k]'(f13_res_len.symm ▸ hk)).dataLen.toNat := by decide)
    (hd : memReadU32 depMem ((f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off) = v := by decide) :
    cs.readU32 (AccountView.dataPtr (f13A k) + UInt64.ofNat off) = v := by
  obtain ⟨hRP, hRL, -⟩ := f13_get k hk
  change memReadU32 cs.mem _ = v
  rw [rd32_eq (p2 := (f13Res[k]'(f13_res_len.symm ▸ hk)).dataPtr + UInt64.ofNat off) fun i hi => by
    rw [u64_add2 (cs_dp k hk) (by omega) (by omega), u64_add2 hRP (by omega) (by omega)]
    exact cs_byte hM k (off + i) _ hk (by omega) rfl, hd]
private theorem cs_ix (off : Nat) (hoff : off < 9) :
    cs.mem (f13Ix + UInt64.ofNat off) = depMem (f13Inv.dataPtr + UInt64.ofNat off) := by
  simpa only [f13_specs_eq] using marshalCpiCalleeState_ix_byte hM ((show f13Inv.dataLen.toNat = 9 from rfl) ▸ hoff)
private theorem cs_amt : cs.readU64 (f13Ix + 1) = 100 := by
  have b (o : Nat) (ho : o ≤ 5) (i : Nat) (hi : i < 4) :
      cs.mem (f13Ix + UInt64.ofNat o + UInt64.ofNat i) = depMem (f13Inv.dataPtr + UInt64.ofNat o + UInt64.ofNat i) := by
    rw [u64_add2 (by decide) (by omega) (by omega), u64_add2 (by decide) (by omega) (by omega)]
    exact cs_ix hM (o + i) (by omega)
  have h1 := rd32_eq (b 1 (by omega))
  have h5 := rd32_eq (b 5 (by omega))
  rw [show UInt64.ofNat 1 = 1 from rfl] at h1
  have hc5 : f13Ix + 1 + 4 = f13Ix + UInt64.ofNat 5 := u64_add2 (by decide) (by decide) (by decide)
  have hd5 : f13Inv.dataPtr + 1 + 4 = f13Inv.dataPtr + UInt64.ofNat 5 := u64_add2 (by decide) (by decide) (by decide)
  change (memReadU32 cs.mem (f13Ix + 1)).toUInt64 ||| (memReadU32 cs.mem (f13Ix + 1 + 4)).toUInt64 <<< 32 = 100
  rw [hc5, h1, h5, ← hd5]
  decide
private theorem cs_prog : readPubkey cs (f13Ix + 9) = pkPerc := by
  rw [show f13Ix + 9 = afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs depMem f13Inv) + 8 + f13Inv.dataLen by
    rw [f13_specs_eq]
    rfl]
  exact marshalCpiCalleeState_progId hM
private theorem depPrefix_f13 :
    depPrefix ACC_MEM_LO cs = .ok (f13A 0, f13A 1, f13A 2, f13A 3, f13A 4, f13A 5, f13A 6,
      { ptr := f13Ix, len := 9 }, f13Ix + 9, 100, 6) cs := by
  have hAmt := cs_amt hM
  have hP7 : TxExecState (fun _ => False) (VaultOps.VaultTransferAccs.unpack ACC_MEM_LO) cs
      (f13A 0, f13A 1, f13A 2, f13A 3, f13A 4, f13A 5, f13A 6, { ptr := f13Ix, len := 9 }, f13Ix + 9) cs := by
    apply fwd_of_eq
    unfold VaultOps.VaultTransferAccs.unpack unpack7 Input.parseStrict7
    have hnd (k : Nat) (hk : k < 7 := by decide) :=
      (AccountView.requireNonDup_ok_iff (f13A k) PErr.aliasedAccounts cs cs).mpr ⟨(cs_slot hM k hk).1, rfl⟩
    simp only [Bind.bind, SolanaM.bind, (cs_hv hM).parse7_valid (by decide),
      hnd 0, hnd 1, hnd 2, hnd 3, hnd 4, hnd 5, hnd 6]
    rfl
  have hNd (k : Nat) (hk : k < 7 := by decide) : (cs.readU8 (f13A k) == ABI.nonDupMarker) = true :=
    beq_iff_eq.mpr (cs_slot hM k hk).1
  have hSig : cs.readU8 (f13A 2 + ABI.accIsSignerOffset) ≠ 0 :=
    (cs_slot hM 2).2.1.symm ▸ (by decide : (1 : UInt8) ≠ 0)
  have hW (k : Nat) (hk : k < 7 := by decide)
      (hw : (f13Specs[k]'(f13_specs_len.symm ▸ hk)).isWritable = 1) :
      cs.readU8 (f13A k + ABI.accIsWritableOffset) ≠ 0 :=
    ((cs_slot hM k hk).2.2.1.trans hw).symm ▸ (by decide : (1 : UInt8) ≠ 0)
  have hW0 := hW 0 (hw := rfl)
  have hW1 := hW 1 (hw := rfl)
  have hW3 := hW 3 (hw := rfl)
  have hW5 := hW 5 (hw := rfl)
  have nd4 := hNd 4
  have nd5 := hNd 5
  have nd6 := hNd 6
  have hO0 : readPubkey cs (ownerPtr (f13A 0)) = readPubkey cs (f13Ix + 9) :=
    (cs_slot hM 0).2.2.2.2.1.trans (cs_prog hM).symm
  have hL0 : cs.readU64 (f13A 0 + ABI.accDataLenOffset) = Dex.size := (cs_slot hM 0).2.2.2.2.2.2
  have hM0 : cs.readU32 (dataPtr (f13A 0)) = MAGIC_DEX :=
    by simpa [u64_add_0] using cs_u32 hM 0 0 MAGIC_DEX
  have hO1 : readPubkey cs (ownerPtr (f13A 1)) = readPubkey cs (f13Ix + 9) :=
    (cs_slot hM 1).2.2.2.2.1.trans (cs_prog hM).symm
  have hL1 : cs.readU64 (f13A 1 + ABI.accDataLenOffset) = Market.size := (cs_slot hM 1).2.2.2.2.2.2
  have hM1 : cs.readU32 (dataPtr (f13A 1)) = MAGIC_MARKET :=
    by simpa [u64_add_0] using cs_u32 hM 1 0 MAGIC_MARKET
  have hDex : readPubkey cs (keyPtr (f13A 0)) = readPubkey cs (Market.ptr_dex (dataPtr (f13A 1))) :=
    (cs_slot hM 0).2.2.2.1.trans (cs_pk hM 1 16 pkDex).symm
  have hK6 : readPubkey cs (keyPtr (f13A 6)) = ⟨SPL_TOK_W0, SPL_TOK_W1, SPL_TOK_W2, SPL_TOK_W3⟩ :=
    (cs_slot hM 6).2.2.2.1.trans (by decide)
  have tk0 : (cs.readU64 (keyPtr (f13A 6) + 0) == SPL_TOK_W0) = true :=
    beq_iff_eq.mpr (by simpa [readPubkey, keyPtr, u64_add_0] using congrArg Pubkey.w0 hK6)
  have tk1 : (cs.readU64 (keyPtr (f13A 6) + 8) == SPL_TOK_W1) = true := beq_iff_eq.mpr (congrArg Pubkey.w1 hK6)
  have tk2 : (cs.readU64 (keyPtr (f13A 6) + 16) == SPL_TOK_W2) = true := beq_iff_eq.mpr (congrArg Pubkey.w2 hK6)
  have tk3 : (cs.readU64 (keyPtr (f13A 6) + 24) == SPL_TOK_W3) = true := beq_iff_eq.mpr (congrArg Pubkey.w3 hK6)
  have hQ : readPubkey cs (keyPtr (f13A 4)) = readPubkey cs (Dex.ptr_quoteMint (dataPtr (f13A 0))) :=
    (cs_slot hM 4).2.2.2.1.trans (cs_pk hM 0 8 pkMint).symm
  have hV : readPubkey cs (keyPtr (f13A 5)) = readPubkey cs (Dex.ptr_vaultPda (dataPtr (f13A 0))) :=
    (cs_slot hM 5).2.2.2.1.trans (cs_pk hM 0 40 pkVaultReal).symm
  have hNe : readPubkey cs (keyPtr (f13A 3)) ≠ readPubkey cs (keyPtr (f13A 5)) := by
    rw [(cs_slot hM 3).2.2.2.1, (cs_slot hM 5).2.2.2.1]
    decide
  have hDec : cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff) = 6 := cs_byte hM 0 6 6
  have stEq : (cs.readU8 (dataPtr (f13A 1) + Market.statusOff) == STATUS_ACTIVE ||
      cs.readU8 (dataPtr (f13A 1) + Market.statusOff) == STATUS_WINDDOWN) = true := by
    change (cs.mem ((f13A 1).dataPtr + UInt64.ofNat 4) == STATUS_ACTIVE ||
      cs.mem ((f13A 1).dataPtr + UInt64.ofNat 4) == STATUS_WINDDOWN) = true
    rw [cs_byte hM 1 4 STATUS_ACTIVE]
    decide
  have amtPos : decide (cs.readU64 ({ ptr := f13Ix, len := 9 : LeanSVM.ByteSlice }.ptr + 1) > 0) = true := by
    rw [hAmt]
    decide
  suffices h : TxExecState (fun _ => False) (depPrefix ACC_MEM_LO) cs
      (f13A 0, f13A 1, f13A 2, f13A 3, f13A 4, f13A 5, f13A 6, { ptr := f13Ix, len := 9 }, f13Ix + 9,
       cs.readU64 ({ ptr := f13Ix, len := 9 : LeanSVM.ByteSlice }.ptr + 1),
       cs.readU8 (dataPtr (f13A 0) + Dex.decimalsOff)) cs by
    simpa only [hAmt, hDec] using h.run
  unfold depPrefix Market.get_status Dex.get_decimals checkOwnedMagic
  svm_fwd using [hP7]
end F13Marshal
private theorem f13_callee_run :
    ∃ cs cs', marshalCpiCalleeState pkPerc depMem f13Inv = some cs ∧
      Percolator.Core.dispatch ACC_MEM_LO cs = .ok () cs' ∧
      cs'.readU64 (AccountView.dataPtr (f13A 1) + MktOff.insurance) = 600 ∧
      cs'.readU64 (AccountView.dataPtr (f13A 1) + MktOff.insFronted) =
        cs.readU64 (AccountView.dataPtr (f13A 1) + MktOff.insFronted) ∧
      cs'.mem (AccountView.dataPtr (f13A 1) + MktOff.status) =
        cs.mem (AccountView.dataPtr (f13A 1) + MktOff.status) ∧
      cpiCalleeHasIllegalDebit depMem f13Inv cs' = false := by
  have hB : cpiCalleeMarshalBoundsBool depMem f13Inv = true := by decide
  obtain ⟨cs, hM⟩ : ∃ cs, marshalCpiCalleeState pkPerc depMem f13Inv = some cs := by
    rw [marshalCpiCalleeState, marshalCpiCalleeStateWith, hB]
    exact ⟨_, rfl⟩
  obtain ⟨-, -, hSp, -, hAlloc, hCpi⟩ := marshalCpiCalleeState_fields hM
  have hXfer : TransferInputs cs (f13A 6) (f13A 3) (f13A 4) (f13A 5) (f13A 2) 100 6 :=
    { handler := hCpi
      budget := by
        rw [hAlloc]
        decide
      tokenSpan := ⟨by decide, by decide⟩, sourceSpan := ⟨by decide, by decide⟩
      mintSpan := ⟨by decide, by decide⟩, destSpan := ⟨by decide, by decide⟩
      authoritySpan := ⟨by decide, by decide⟩, tokenKey := (cs_slot hM 6).2.2.2.1
      sourceOwner := (cs_slot hM 3).2.2.2.2.1, mintOwner := (cs_slot hM 4).2.2.2.2.1
      destOwner := (cs_slot hM 5).2.2.2.2.1, sourceSize := (cs_slot hM 3).2.2.2.2.2.2
      mintSize := (cs_slot hM 4).2.2.2.2.2.2, destSize := (cs_slot hM 5).2.2.2.2.2.2
      sourceWritable := show cs.readU8 (f13A 3 + ABI.accIsWritableOffset) ≠ 0 from
        ((cs_slot hM 3).2.2.1).symm ▸ (by decide : (1 : UInt8) ≠ 0)
      destWritable := show cs.readU8 (f13A 5 + ABI.accIsWritableOffset) ≠ 0 from
        ((cs_slot hM 5).2.2.1).symm ▸ (by decide : (1 : UInt8) ≠ 0)
      mintInitialized := cs_byte hM 4 45 1, mintDecimals := cs_byte hM 4 44 6
      sourceInitialized := cs_byte hM 3 108 1, destInitialized := cs_byte hM 5 108 1
      sourceMint := (by simpa [accKey, show readPubkey cs (AccountView.keyPtr (f13A 4)) = pkMint from
        (cs_slot hM 4).2.2.2.1, u64_add_0] using cs_pk hM 3 0 pkMint)
      destMint := (by simpa [accKey, show readPubkey cs (AccountView.keyPtr (f13A 4)) = pkMint from
        (cs_slot hM 4).2.2.2.1, u64_add_0] using cs_pk hM 5 0 pkMint)
      sourceNonNative := cs_u32 hM 3 109 0, destNonNative := cs_u32 hM 5 109 0
      sourceAuthority := (by simpa [accKey, show readPubkey cs (AccountView.keyPtr (f13A 2)) = pkOwner from
        (cs_slot hM 2).2.2.2.1] using cs_pk hM 3 32 pkOwner)
      distinct := by
        unfold accKey
        rw [(cs_slot hM 3).2.2.2.1, (cs_slot hM 5).2.2.2.1]
        decide
      canonical := by
        have hK (k : Nat) (hk : k < 7 := by decide) := (cs_slot hM k hk).2.2.2.1
        intro x hx y hy hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl | rfl
        all_goals rcases hy with rfl | rfl | rfl | rfl
        all_goals first
          | rfl
          | exact absurd hxy (by
              unfold accKey
              simp only [hK 3, hK 4, hK 5, hK 2]
              decide)
      balanceDisjoint := Or.inl (by decide)
      debit := by
        rw [splBalance, show SPL_TOKEN_AMOUNT_OFF = UInt64.ofNat 64 from rfl, cs_u64 hM 3 64 1000]
        decide
      credit := by
        rw [splBalance, show SPL_TOKEN_AMOUNT_OFF = UInt64.ofNat 64 from rfl, cs_u64 hM 5 64 1000]
        decide }
  have hRoom : StackRoom cs 377 := by
    refine ⟨?_, ?_⟩
    · rw [hSp]
      decide
    · rw [hSp]
      exact Nat.le_refl _
  have hSig : cs.mem (f13A 2 + ABI.accIsSignerOffset) ≠ 0 :=
    show cs.readU8 (f13A 2 + ABI.accIsSignerOffset) ≠ 0 from (cs_slot hM 2).2.1.symm ▸ (by decide : (1 : UInt8) ≠ 0)
  obtain ⟨cs', hTail, hKeep, hRes600⟩ := f13_tail_ok cs hXfer hRoom hSig
    (cs_u64 hM 1 184 500) (cs_u64 hM 0 104 0) (cs_u64 hM 0 88 0)
  have hOp : cs.readU8 f13Ix = IxOp.depositInsurance := by
    change cs.mem f13Ix = _
    rw [← u64_add_0 f13Ix]
    exact (cs_ix hM 0 (by decide)).trans rfl
  have hDisp : Percolator.Core.dispatch ACC_MEM_LO cs = .ok () cs' := by
    rw [Percolator.Verify.TypedChainComposition.dispatch_eq_route (cs_hv hM).parseIxOnly_valid (by decide), hOp]
    unfold Percolator.Verify.TypedChainComposition.route
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (beq_self_eq_true _), split_eq,
      bind_eq (depPrefix_f13 hM)]
    exact hTail
  have hFronted : cs'.readU64 (dataPtr (f13A 1) + MktOff.insFronted) =
      cs.readU64 (dataPtr (f13A 1) + MktOff.insFronted) :=
    hKeep.readU64_disjoint ⟨by decide, by decide⟩ (f13_av _ _ (by decide))
  have hStatus : cs'.mem (dataPtr (f13A 1) + MktOff.status) = cs.mem (dataPtr (f13A 1) + MktOff.status) :=
    hKeep.readU8_disjoint ⟨by decide, by decide⟩ (f13_av _ _ (by decide))
  have hDeb : cpiCalleeHasIllegalDebit depMem f13Inv cs' = false := by
    unfold cpiCalleeHasIllegalDebit
    rw [f13_res_ok]
    dsimp only
    rw [show cpiCalleeAccSpecsOf depMem f13Inv f13Res = f13Specs by
      rw [← f13_specs_eq]
      simp [cpiCalleeAccSpecs, f13_res_ok]]
    have hV : ∀ k : Fin 7, SpanValid (f13A k.1 + ABI.accLamportsOffset) 8 := by
      unfold SpanValid f13A
      decide
    have hLamEq (k : Fin 7) : cs'.readU64 (f13A k.1 + ABI.accLamportsOffset) = 1_000_000 :=
      (hKeep.readU64_disjoint (hV k) (f13_av _ _ (by
          revert k
          unfold f13A
          decide))).trans ((cs_slot hM k.1 k.isLt).2.2.2.2.2.1.trans (f13_get k.1 k.isLt).2.2.2.2)
    rw [show (f13Res.zip f13Specs).zipIdx =
        (List.finRange 7).map fun k : Fin 7 => ((f13Res[k.1], f13Specs[k.1]), k.1) from rfl, List.any_eq_false]
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index]
    rintro _ k rfl
    rw [hLamEq k]
    revert k
    decide
  exact ⟨cs, cs', hM, hDisp, hRes600, hFronted, hStatus, hDeb⟩
theorem f13_meta1_resolves_market : cpiMetaInfo depMem f13Inv 1 = some f13MktInfo := by decide
theorem f13_dummy_never_resolved : cpiMetaInfo depMem f13Inv 1 ≠ some dummyInfo := by
  rw [f13_meta1_resolves_market]
  decide
private theorem f13_handler_eq :
    ∃ cs cs', marshalCpiCalleeState pkPerc depMem f13Inv = some cs ∧
      faithfulCoreCpiHandler depMem f13Inv = (0, commitCpiCalleeWritable depMem f13Inv cs') ∧
      cs'.readU64 (dataPtr (f13A 1) + MktOff.insurance) = 600 ∧
      cs'.readU64 (dataPtr (f13A 1) + MktOff.insFronted) = cs.readU64 (dataPtr (f13A 1) + MktOff.insFronted) ∧
      cs'.mem (dataPtr (f13A 1) + MktOff.status) = cs.mem (dataPtr (f13A 1) + MktOff.status) := by
  obtain ⟨cs, cs', hM, hD, h600, hF, hS, hDeb⟩ := f13_callee_run
  have hProg := (isProgInvBool_eq_true_iff pkPerc depMem f13Inv).mp (by decide)
  exact ⟨cs, cs', hM, calleeLinkedCpiHandler_callee_succeeds pkPerc _ defaultCpiHandler depMem f13Inv cs cs' hProg
    (by decide) hM ((calleeEntryOfProgram_ok0_iff Percolator.Core.dispatch cs cs').mpr hD) hDeb, h600, hF, hS⟩
theorem f13_faithful_core_ok : (faithfulCoreCpiHandler depMem f13Inv).1 = 0 := by
  obtain ⟨_, _, _, hOk, -⟩ := f13_handler_eq
  rw [hOk]
theorem f13_faithful_core_deposit_post :
    DepositPost depMem (faithfulCoreCpiHandler depMem f13Inv).2 f13Inv f13MktInfo := by
  obtain ⟨cs, cs', hM, hOk, h600, hF, hS⟩ := f13_handler_eq
  rw [hOk]
  have hNd : ((cpiCalleeAccSpecs depMem f13Inv)[1]'(by decide)).isDup = false := by decide
  have hMktOff (off k : Nat) (ho : off + 8 ≤ 512) (hk : k < 8) :
      (f13MktInfo.dataPtr + UInt64.ofNat (off + k)).toNat = f13MktInfo.dataPtr.toNat + off + k := by
    have hB : f13MktInfo.dataPtr.toNat < 2 ^ 40 := by decide
    rw [u64_add_ofNat_toNat_noWrap (by omega)]
    omega
  have hSelf (off : Nat) (hoff : off + 8 ≤ 512) (k : Nat) (hk : k < 8) :
      ¬ inSpan f13MktInfo.lamportsPtr 8 (f13MktInfo.dataPtr + UInt64.ofNat (off + k)) := by
    unfold inSpan
    rw [hMktOff off k hoff hk]
    have hB : f13MktInfo.dataPtr.toNat = f13MktInfo.lamportsPtr.toNat + 0x40 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    omega
  have hLaterB (k : Fin 7) (hk : 1 < k.1) : f13MktInfo.dataPtr.toNat + 512 ≤ f13Res[k.1].lamportsPtr.toNat ∧
      f13MktInfo.dataPtr.toNat + 512 ≤ f13Res[k.1].dataPtr.toNat := by
    revert k hk
    decide
  have hLaterU (off : Nat) (hoff : off + 8 ≤ 512) (j : Nat) (hj : j < f13Res.length) (hgt : 1 < j)
      (_ : ((cpiCalleeAccSpecs depMem f13Inv)[j]'(f13_specs_eq ▸ hj)).isDup = false)
      (_ : cpiMetaAllowsWrite depMem f13Inv (f13Res[j]'hj) = true) (k : Nat) (hk : k < 8) :
      ¬ inSpan (f13Res[j]'hj).lamportsPtr 8 (f13MktInfo.dataPtr + UInt64.ofNat (off + k)) ∧
      (memEq32 depMem (f13Res[j]'hj).ownerPtr f13Inv.progKeyPtr = true →
        ¬ inSpanNat (f13Res[j]'hj).dataPtr (f13Res[j]'hj).dataLen.toNat
          (f13MktInfo.dataPtr + UInt64.ofNat (off + k))) := by
    have hb := hLaterB ⟨j, hj⟩ hgt
    have hm := hMktOff off k hoff hk
    refine ⟨?_, fun _ => ?_⟩
    · unfold inSpan
      dsimp only at hb
      omega
    · unfold inSpanNat
      dsimp only at hb
      omega
  have h184 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs depMem f13Inv) 1)).toNat + 184 + 8 ≤ 2 ^ 64 :=
    f13_specs_eq ▸ (by decide : (dataPtr (f13A 1)).toNat + 184 + 8 ≤ 2 ^ 64)
  have h360 : (dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs depMem f13Inv) 1)).toNat + 360 + 8 ≤ 2 ^ 64 :=
    f13_specs_eq ▸ (by decide : (dataPtr (f13A 1)).toNat + 360 + 8 ≤ 2 ^ 64)
  have cIns := commitCpiCalleeWritable_data_u64 depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 184 hNd (by decide)
    (by decide) (by decide) h184 (by decide) (hSelf 184 (by decide)) (hLaterU 184 (by decide))
  have cFr := commitCpiCalleeWritable_data_u64 depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 360 hNd (by decide)
    (by decide) (by decide) h360 (by decide) (hSelf 360 (by decide)) (hLaterU 360 (by decide))
  have mFr := marshalCpiCalleeState_data_u64 hM f13_res_ok (k := 1) (by decide) hNd (off := 360) (by decide) (by decide)
  have cSt := commitCpiCalleeWritable_data_byte depMem f13Inv cs' f13_res_ok (i := 1) (by decide) 4 hNd
    (by decide) (by decide) (by decide) (by decide) (hSelf 4 (by decide) 0 (by decide))
    (fun j hj hgt hnd hw => hLaterU 4 (by decide) j hj hgt hnd hw 0 (by decide))
  have mSt := marshalCpiCalleeState_data_byte hM f13_res_ok (k := 1) (by decide) hNd (off := 4) (by decide)
  rw [show f13Res[1] = f13MktInfo from rfl] at cIns cFr mFr cSt mSt
  dsimp only [DepositPost]
  simp only [f13A, show MktOff.insurance = UInt64.ofNat 184 from rfl,
    show MktOff.insFronted = UInt64.ofNat 360 from rfl, show MktOff.status = UInt64.ofNat 4 from rfl]
    at h600 hF hS cIns cFr mFr cSt mSt ⊢
  rw [f13_specs_eq] at cIns cFr mFr cSt mSt
  have h600' : cs'.readU64 (dataPtr (accPtr ACC_MEM_LO f13Specs 1) + UInt64.ofNat 184) =
      memReadU64 depMem (f13MktInfo.dataPtr + UInt64.ofNat 184) + memReadU64 depMem (f13Inv.dataPtr + 1) := by
    rw [h600]
    decide
  exact ⟨by decide, cIns.trans h600', by rw [cFr, hF, mFr], by rw [cSt, hS, mSt]⟩
theorem f13_faithful_core_satisfies_deposit_at :
    CoreInsDepositAt pkPerc faithfulCoreCpiHandler depMem f13Inv := by
  intro prop mi hCall _ _ _ hMi _
  rw [f13_meta1_resolves_market, Option.some.injEq] at hMi
  subst hMi
  have hp : prop = (faithfulCoreCpiHandler depMem f13Inv).2 := by rw [hCall]
  subst hp
  exact f13_faithful_core_deposit_post
end Percolator.Verify.TypedInsCpiNonVacuity