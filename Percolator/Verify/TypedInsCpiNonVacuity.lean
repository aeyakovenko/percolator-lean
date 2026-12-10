import Percolator.Core.Dispatch
import Percolator.Verify.TypedInsuranceSpecs
import LeanSVM.Verify.CalleeLink

/-!
# Non-vacuity of the key-resolved Core insurance CPI contracts (Issue #55 #1)

`CoreInsDepositCpiContract` / `CoreWithdrawCpiContract` used to bind the market positionally
(`inv.infos[1]? = some mktInfo`). Agave (and LeanSVM's `calleeLinkedCpiHandler`) resolves CPI accounts by
pubkey, so padding `inv.infos` with an unreferenced dummy at index 1 let the faithful Core handler refute the
contract (`f13_faithful_core_refutes_deposit_contract` in the issue). The contracts now bind the market through
`cpiMetaInfo mem inv 1` (Agave key resolution of account meta 1). This file shows the padding attack is gone:

1. **Generic** (`coreInsDepositAt_of_padding`, `coreWithdrawAt_of_padding`): for the faithful callee-linked
   handler, padding `inv.infos` with unreferenced unique-key accounts can never create a counterexample: every
   contract instance at the padded invocation follows from the instance at the unpadded one.
2. **Concrete** (`f13_faithful_core_satisfies_deposit_at`): on the issue's exact `f13` invocation (dummy market
   at `infos[1]`, real market at `infos[2]`), the real `Percolator.Core.dispatch` run through
   `calleeLinkedCpiHandler` satisfies the key-resolved `Op 8` contract instance, and the instance is exercised:
   the call succeeds and meta 1 resolves to the real market, never to the dummy.
-/

namespace Percolator.Verify.TypedInsCpiNonVacuity

open LeanSVM LeanSVM.Verify LeanSVM.ABI Percolator
open Percolator.Verify.TypedInsuranceSpecs

/-! ## 1. Per-invocation contract instances -/

/-- Conclusion of the `Op 8` contract for one successful call (`prop` is Core's proposed memory). -/
def DepositPost (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let ins := memReadU64 mem (mi.dataPtr + MktOff.insurance)
  ins.toNat + amt.toNat < 2 ^ 64 ∧
  memReadU64 prop (mi.dataPtr + MktOff.insurance) = ins + amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)

/-- Conclusion of the `Op 9`/`Op 25` contract for one successful call against cash bucket `off`. -/
def WithdrawPost (off : UInt64) (mem prop : UInt64 → UInt8) (inv : CpiInvocation) (mi : CpiAccountInfo) : Prop :=
  let amt := memReadU64 mem (inv.dataPtr + 1)
  let cash := memReadU64 mem (mi.dataPtr + off)
  amt.toNat ≤ cash.toNat ∧
  memReadU64 prop (mi.dataPtr + off) = cash - amt ∧
  memReadU64 prop (mi.dataPtr + MktOff.insFronted) = memReadU64 mem (mi.dataPtr + MktOff.insFronted) ∧
  prop (mi.dataPtr + MktOff.status) = mem (mi.dataPtr + MktOff.status)

/-- The `Op 8` contract restricted to one caller memory `mem` and one invocation `inv`. -/
def CoreInsDepositAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (mem : UInt64 → UInt8)
    (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = IxOp.depositInsurance → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → DepositPost mem prop inv mi

/-- The withdraw contract (`op`, cash bucket `off`) restricted to one caller memory and one invocation. -/
def CoreWithdrawAt (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64)
    (mem : UInt64 → UInt8) (inv : CpiInvocation) : Prop :=
  ∀ (prop : UInt64 → UInt8) (mi : CpiAccountInfo), hCpi mem inv = (0, prop) → isProgInv percProgId mem inv →
    inv.dataLen = 9 → mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some mi →
    MktOff.size.toNat ≤ mi.dataLen.toNat → WithdrawPost off mem prop inv mi

/-- `CoreInsDepositCpiContract` is exactly its per-invocation instances. -/
theorem coreInsDepositCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    CoreInsDepositCpiContract percProgId hCpi ↔ ∀ mem inv, CoreInsDepositAt percProgId hCpi mem inv :=
  ⟨fun h mem inv prop mi => h mem prop inv mi, fun h mem prop inv mi => h mem inv prop mi⟩

/-- `CoreWithdrawCpiContract` is exactly its per-invocation instances. -/
theorem coreWithdrawCpiContract_iff_at (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8)
    (off : UInt64) :
    CoreWithdrawCpiContract percProgId hCpi op off ↔ ∀ mem inv, CoreWithdrawAt percProgId hCpi op off mem inv :=
  ⟨fun h mem inv prop mi => h mem prop inv mi, fun h mem prop inv mi => h mem inv prop mi⟩

/-! ## 2. Generic: unreferenced padding of `inv.infos` cannot refute the contracts -/

/-- `inv₂` is `inv₁` with `inv.infos` padded (or reordered): every scalar field agrees, `inv₁.infos ⊆ inv₂.infos`,
and both info lists carry pairwise-distinct pubkeys (Agave rejects duplicate-key infos as distinct accounts). -/
structure InfoPadding (mem : UInt64 → UInt8) (inv₁ inv₂ : CpiInvocation) : Prop where
  progKey : inv₂.progKeyPtr = inv₁.progKeyPtr
  metasPtr : inv₂.metasPtr = inv₁.metasPtr
  metasLen : inv₂.metasLen = inv₁.metasLen
  dataPtr : inv₂.dataPtr = inv₁.dataPtr
  dataLen : inv₂.dataLen = inv₁.dataLen
  seedsPtr : inv₂.seedsPtr = inv₁.seedsPtr
  seedsLen : inv₂.seedsLen = inv₁.seedsLen
  caller : inv₂.callerProgramId = inv₁.callerProgramId
  txAlloc : inv₂.txDataAllocated = inv₁.txDataAllocated
  nodup₁ : (inv₁.infos.map (cpiInfoKey mem)).Nodup
  nodup₂ : (inv₂.infos.map (cpiInfoKey mem)).Nodup
  sub : ∀ info ∈ inv₁.infos, info ∈ inv₂.infos

/-- If every account meta of `inv₁` resolves (the padding is unreferenced), meta `i` of the padded `inv₂`
resolves to the same caller info as in `inv₁`. -/
theorem cpiMetaInfo_of_padding {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} {i : Nat}
    {mi : CpiAccountInfo} (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h : cpiMetaInfo mem inv₂ i = some mi) : cpiMetaInfo mem inv₁ i = some mi := by
  unfold cpiMetaInfo at h ⊢
  rw [hPad.metasPtr, hPad.metasLen] at h
  cases hm : (decodeCpiMetas mem inv₁.metasPtr inv₁.metasLen.toNat)[i]? with
  | none => simp [hm] at h
  | some m =>
    simp only [hm, Option.bind_some] at h ⊢
    obtain ⟨-, -, -, -, resolved, hRes, -⟩ := (cpiMetasResolveOk_eq_true_iff mem inv₁).mp hOk
    cases h1 : resolveCpiInfo mem inv₁ m.pubkeyPtr with
    | none =>
      have hMiss : resolveCpiInfos mem inv₁ = none :=
        (resolveCpiInfos_none_iff_exists_missing mem inv₁).mpr ⟨m, List.mem_of_getElem? hm,
          (cpi_find_none_iff_not_mem (cpiInfoKey mem) inv₁.infos _).mp h1⟩
      rw [hRes] at hMiss
      cases hMiss
    | some a =>
      have h2 := cpi_resolveKey_eq_of_subset_unique (cpiInfoKey mem) inv₁.infos inv₂.infos _ a hPad.nodup₁
        hPad.nodup₂ hPad.sub h1
      exact (Option.some.inj ((h2.symm.trans h))) ▸ rfl

/-- For the faithful callee-linked handler of program `pk`, a successful call at the padded `inv₂` is the same
successful call at `inv₁`, and meta 1 resolves to the same market info. -/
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

/-- **Padding cannot refute the key-resolved `Op 8` contract.** For the faithful callee-linked Core handler,
the contract instance at an unpadded invocation `inv₁` (all metas resolve) implies the instance at any
unreferenced-info padding `inv₂` — in particular at the issue's dummy-at-index-1 invocation. -/
theorem coreInsDepositAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation} (hPad : InfoPadding mem inv₁ inv₂)
    (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₁) :
    CoreInsDepositAt pk (calleeLinkedCpiHandler pk entry fb) mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hProg1, hCall1, hMi1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  have hPost := h₁ prop mi hCall1 hProg1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hMi1 hLen
  unfold DepositPost at hPost ⊢
  rwa [hPad.dataPtr]

/-- **Padding cannot refute the key-resolved withdraw contract** (`Op 9` insurance or `Op 25` buffer). -/
theorem coreWithdrawAt_of_padding {pk : Pubkey} {entry : SolanaM UInt64} {fb : VerifyCpiHandler}
    {op : UInt8} {off : UInt64} {mem : UInt64 → UInt8} {inv₁ inv₂ : CpiInvocation}
    (hPad : InfoPadding mem inv₁ inv₂) (hOk : cpiMetasResolveOk mem inv₁ = true)
    (h₁ : CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₁) :
    CoreWithdrawAt pk (calleeLinkedCpiHandler pk entry fb) op off mem inv₂ := by
  intro prop mi hCall hProg hDl hOp hMi hLen
  obtain ⟨hProg1, hCall1, hMi1⟩ := faithful_padding_reflects hPad hOk hProg hCall hMi
  have hPost := h₁ prop mi hCall1 hProg1 (hPad.dataLen ▸ hDl) (hPad.dataPtr ▸ hOp) hMi1 hLen
  unfold WithdrawPost at hPost ⊢
  rwa [hPad.dataPtr]

/-! ## 3. Concrete: the issue's `f13` invocation against the real `Percolator.Core.dispatch`

Memory layout and accounts follow the issue's `repro_issue4_insurance_f13.lean`: a Core CPI with
`metas = [dex, mkt, owner, srcTok, mint, vault, tokProg]` and
`infos = [dex, dummy, mkt, owner, srcTok, mint, vault, tokProg]` (an unreferenced zeroed dummy at index 1). -/

private def setU8 (off : Nat) (v : UInt8) (a : Array UInt8) : Array UInt8 :=
  a.set! off v

private def setU32LE (off : Nat) (v : UInt32) (a : Array UInt8) : Array UInt8 :=
  let a := a.set! off (UInt8.ofNat (v.toNat % 256))
  let a := a.set! (off + 1) (UInt8.ofNat ((v.toNat / 256) % 256))
  let a := a.set! (off + 2) (UInt8.ofNat ((v.toNat / 65536) % 256))
  a.set! (off + 3) (UInt8.ofNat ((v.toNat / 16777216) % 256))

private def setU64Loop (off : Nat) (x : Nat) : Nat → Array UInt8 → Array UInt8
  | 0, a => a
  | n + 1, a =>
    let idx := 7 - n
    setU64Loop off (x / 256) n (a.set! (off + idx) (UInt8.ofNat (x % 256)))

private def setU64LE (off : Nat) (v : UInt64) (a : Array UInt8) : Array UInt8 :=
  setU64Loop off v.toNat 8 a

private def setBytesLoop (off : Nat) (bs : List UInt8) (i : Nat) (a : Array UInt8) : Array UInt8 :=
  match bs with
  | [] => a
  | b :: rest => setBytesLoop off rest (i + 1) (a.set! (off + i) b)

private def setPubkey (off : Nat) (pk : Pubkey) (a : Array UInt8) : Array UInt8 :=
  setBytesLoop off (pubkeyToBytes pk) 0 a

/-- Core program id of the `f13` scenario. -/
def pkPerc : Pubkey := ⟨100, 0, 0, 0⟩
private def pkDex : Pubkey := ⟨101, 0, 0, 0⟩
private def pkMkt : Pubkey := ⟨102, 0, 0, 0⟩
private def pkOwner : Pubkey := ⟨103, 0, 0, 0⟩
private def pkSrcTok : Pubkey := ⟨104, 0, 0, 0⟩
private def pkMint : Pubkey := ⟨105, 0, 0, 0⟩
private def pkDummy : Pubkey := ⟨107, 0, 0, 0⟩
private def pkVaultReal : Pubkey :=
  ⟨11267170378617438388, 10543857819829831814, 17078339113764362306, 6863667260965273150⟩

private def f13DexBytes : ByteArray :=
  let a := Array.replicate Dex.size.toNat 0
  let a := setU32LE 0 MAGIC_DEX a
  let a := setU8 5 0 a
  let a := setU8 6 6 a
  let a := setPubkey 8 pkMint a
  let a := setPubkey 40 pkVaultReal a
  ByteArray.mk a

private def f13MktBytes : ByteArray :=
  let a := Array.replicate Market.size.toNat 0
  let a := setU32LE 0 MAGIC_MARKET a
  let a := setU8 4 STATUS_ACTIVE a
  let a := setPubkey 16 pkDex a
  let a := setU64LE 184 500 a
  let a := setPubkey 368 pkOwner a
  ByteArray.mk a

private def f13MintBytes : ByteArray :=
  let a := Array.replicate 82 0
  let a := setU8 44 6 a
  let a := setU8 45 1 a
  ByteArray.mk a

private def f13TokBytes (owner : Pubkey) : ByteArray :=
  let a := Array.replicate 165 0
  let a := setPubkey 0 pkMint a
  let a := setPubkey 32 owner a
  let a := setU64LE 64 1_000 a
  let a := setU8 108 1 a
  ByteArray.mk a

private def f13DummyBytes : ByteArray :=
  ByteArray.mk (Array.replicate Market.size.toNat 0)

private def BASE_MEM : UInt64 := 0x4_0000_0000
private def accBlk (i : Nat) : UInt64 := BASE_MEM + UInt64.ofNat (0x1000 * (i + 1))

private def acctByte (key owner : Pubkey) (lam : UInt64) (data : ByteArray) (b off : UInt64) : UInt8 :=
  let n := off.toNat
  if n < 32 then pubkeyByte key n
  else if n < 64 then pubkeyByte owner (n - 32)
  else if n < 72 then u64Byte lam (n - 64)
  else if n < 80 then u64Byte (UInt64.ofNat data.size) (n - 72)
  else if 128 ≤ n ∧ n < 128 + data.size then data.get! (n - 128)
  else if 896 ≤ n ∧ n < 936 then
    let ip := n - 896
    if ip < 8 then u64Byte b ip
    else if ip < 16 then u64Byte (b + 0x40) (ip - 8)
    else if ip < 24 then u64Byte (UInt64.ofNat data.size) (ip - 16)
    else if ip < 32 then u64Byte (b + 0x80) (ip - 24)
    else u64Byte (b + 0x20) (ip - 32)
  else 0

private def metaEntryByte (pkPtr : UInt64) (isW isS : UInt8) (k : Nat) : UInt8 :=
  if k < 8 then u64Byte pkPtr k
  else if k == 8 then isW
  else if k == 9 then isS
  else 0

private def hdrByte (op : UInt8) (amt : UInt64) (off : Nat) : UInt8 :=
  if 0x100 ≤ off ∧ off < 0x120 then pubkeyByte pkPerc (off - 0x100)
  else if 0x200 ≤ off ∧ off < 0x210 then metaEntryByte (accBlk 0) 1 0 (off - 0x200)
  else if 0x210 ≤ off ∧ off < 0x220 then metaEntryByte (accBlk 2) 1 0 (off - 0x210)
  else if 0x220 ≤ off ∧ off < 0x230 then metaEntryByte (accBlk 3) 0 1 (off - 0x220)
  else if 0x230 ≤ off ∧ off < 0x240 then metaEntryByte (accBlk 4) 1 0 (off - 0x230)
  else if 0x240 ≤ off ∧ off < 0x250 then metaEntryByte (accBlk 5) 0 0 (off - 0x240)
  else if 0x250 ≤ off ∧ off < 0x260 then metaEntryByte (accBlk 6) 1 0 (off - 0x250)
  else if 0x260 ≤ off ∧ off < 0x270 then metaEntryByte (accBlk 7) 0 0 (off - 0x260)
  else if off == 0x400 then op
  else if 0x401 ≤ off ∧ off < 0x409 then u64Byte amt (off - 0x401)
  else 0

private def makeF13Mem (op : UInt8) (amt : UInt64) (x : UInt64) : UInt8 :=
  if x < BASE_MEM ∨ x ≥ BASE_MEM + 0x9000 then 0
  else
    let rel := x - BASE_MEM
    let blk := (rel >>> 12).toNat
    let off := rel &&& 0xfff
    match blk with
    | 0 => hdrByte op amt off.toNat
    | 1 => acctByte pkDex pkPerc 1_000_000 f13DexBytes (accBlk 0) off
    | 2 => acctByte pkDummy pkPerc 1_000_000 f13DummyBytes (accBlk 1) off
    | 3 => acctByte pkMkt pkPerc 1_000_000 f13MktBytes (accBlk 2) off
    | 4 => acctByte pkOwner systemProgId 1_000_000 ByteArray.empty (accBlk 3) off
    | 5 => acctByte pkSrcTok splTokenProgId 1_000_000 (f13TokBytes pkOwner) (accBlk 4) off
    | 6 => acctByte pkMint splTokenProgId 1_000_000 f13MintBytes (accBlk 5) off
    | 7 => acctByte pkVaultReal splTokenProgId 1_000_000 (f13TokBytes pkVaultReal) (accBlk 6) off
    | 8 => acctByte splTokenProgId systemProgId 1_000_000 ByteArray.empty (accBlk 7) off
    | _ => 0

/-- Caller memory of the `f13` scenario: a 100-unit Core `Op 8 DepositInsurance` CPI. -/
def depMem : UInt64 → UInt8 := makeF13Mem IxOp.depositInsurance 100

private def mkInfo (i : Nat) (dataLen : UInt64) (isS isW : Bool) : CpiAccountInfo :=
  let b := accBlk i
  { infoPtr := b + 0x380, keyPtr := b, lamportsPtr := b + 0x40, dataLen := dataLen,
    dataPtr := b + 0x80, ownerPtr := b + 0x20, isSigner := isS, isWritable := isW }

/-- The unreferenced zeroed dummy the issue padded in at `inv.infos[1]`. -/
def dummyInfo : CpiAccountInfo := mkInfo 1 Market.size false false

/-- The real market's caller `AccountInfo` (at `inv.infos[2]` in the padded invocation). -/
def f13MktInfo : CpiAccountInfo := mkInfo 2 Market.size false true

/-- The issue's padded `Op 8` invocation: 7 metas, 8 infos with the dummy at index 1. -/
def f13Inv : CpiInvocation where
  progKeyPtr := BASE_MEM + 0x100
  metasPtr   := BASE_MEM + 0x200
  metasLen   := 7
  dataPtr    := BASE_MEM + 0x400
  dataLen    := 9
  infos      :=
    [mkInfo 0 Dex.size false true, dummyInfo, f13MktInfo, mkInfo 3 0 true false, mkInfo 4 165 false true,
      mkInfo 5 82 false false, mkInfo 6 165 false true, mkInfo 7 0 false false]
  seedsPtr   := 0
  seedsLen   := 0

/-- The faithful Core CPI handler: LeanSVM's Agave-linked callee running the real `Percolator.Core.dispatch`. -/
def faithfulCoreCpiHandler : VerifyCpiHandler :=
  calleeLinkedCpiHandler pkPerc (calleeEntryOfProgram Percolator.Core.dispatch) defaultCpiHandler

private instance : DecidableEq CpiAccountInfo
  | ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ =>
    if h : a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 then
      isTrue (by
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        rfl)
    else isFalse fun e => by
      cases e
      exact h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Agave key resolution maps account meta 1 (the market key) to the REAL market info `infos[2]`. -/
theorem f13_meta1_resolves_market : cpiMetaInfo depMem f13Inv 1 = some f13MktInfo := by
  decide +kernel

/-- The issue's refutation instantiated `mktInfo := dummyInfo`; key resolution never yields the dummy. -/
theorem f13_dummy_never_resolved : cpiMetaInfo depMem f13Inv 1 ≠ some dummyInfo := by
  rw [f13_meta1_resolves_market]
  decide

/-- The faithful Core `Op 8` succeeds on the padded invocation (the contract instance is exercised). -/
theorem f13_faithful_core_ok : (faithfulCoreCpiHandler depMem f13Inv).1 = 0 := by
  decide +kernel

private theorem f13_noWrap :
    (memReadU64 depMem (f13MktInfo.dataPtr + MktOff.insurance)).toNat +
      (memReadU64 depMem (f13Inv.dataPtr + 1)).toNat < 2 ^ 64 := by
  decide +kernel

private theorem f13_ins :
    memReadU64 (faithfulCoreCpiHandler depMem f13Inv).2 (f13MktInfo.dataPtr + MktOff.insurance) =
      memReadU64 depMem (f13MktInfo.dataPtr + MktOff.insurance) + memReadU64 depMem (f13Inv.dataPtr + 1) := by
  decide +kernel

private theorem f13_fronted :
    memReadU64 (faithfulCoreCpiHandler depMem f13Inv).2 (f13MktInfo.dataPtr + MktOff.insFronted) =
      memReadU64 depMem (f13MktInfo.dataPtr + MktOff.insFronted) := by
  decide +kernel

private theorem f13_status :
    (faithfulCoreCpiHandler depMem f13Inv).2 (f13MktInfo.dataPtr + MktOff.status) =
      depMem (f13MktInfo.dataPtr + MktOff.status) := by
  decide +kernel

/-- Core's proposal on the real market: `insurance` grows by exactly the 100-unit amount (`500 → 600`), while
`insFronted` and `status` are preserved; all reads go through the resolved market's data pointer. -/
theorem f13_faithful_core_deposit_post :
    DepositPost depMem (faithfulCoreCpiHandler depMem f13Inv).2 f13Inv f13MktInfo :=
  ⟨f13_noWrap, f13_ins, f13_fronted, f13_status⟩

/-- **Non-vacuity on the issue's exact counterexample.** On the dummy-padded `f13` invocation, the real
`Percolator.Core.dispatch` (through `calleeLinkedCpiHandler`) satisfies the key-resolved `Op 8` contract
instance: every successful call whose meta 1 resolves to a market info obeys the contract. -/
theorem f13_faithful_core_satisfies_deposit_at :
    CoreInsDepositAt pkPerc faithfulCoreCpiHandler depMem f13Inv := by
  intro prop mi hCall _ _ _ hMi _
  rw [f13_meta1_resolves_market, Option.some.injEq] at hMi
  subst hMi
  have hp : prop = (faithfulCoreCpiHandler depMem f13Inv).2 := by rw [hCall]
  subst hp
  exact f13_faithful_core_deposit_post

#print axioms coreInsDepositAt_of_padding
#print axioms coreWithdrawAt_of_padding
#print axioms f13_faithful_core_satisfies_deposit_at
#print axioms f13_dummy_never_resolved

end Percolator.Verify.TypedInsCpiNonVacuity
