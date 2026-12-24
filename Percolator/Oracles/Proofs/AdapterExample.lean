import Percolator.HistoryKit
import LeanSVM.Svm.WitnessKit
import LeanSVM.Verify.WitnessAuto
import Percolator.Oracles.Proofs.AdapterCrankProgram
import Percolator.Oracles.Proofs.AdapterRecordProgram

/-!
# A record, then a crank of the same adapter

A named example for `CrankUsesRecord`: its premises hold together. The kernel runs `recordCustomBase` on a custom
feed, then `crankAdapter` on the accounts that the record left. The market's program accepts `UpdateOracle`.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Proofs.AdapterExample
open LeanSVM LeanSVM.Verify LeanSVM.Svm.WitnessKit Percolator Percolator.Oracle Percolator.OracleAdapter
open Percolator.Oracles.Audit.AdapterRecordProgram
open Percolator.Oracles.Audit.AdapterCrankProgram Percolator.HistoryKit

abbrev oaPid       : Pubkey := ⟨200, 0, 0, 0⟩
abbrev oaAdpKey    : Pubkey := ⟨201, 0, 0, 0⟩
abbrev oaAdminKey  : Pubkey := ⟨202, 0, 0, 0⟩
abbrev oaPercKey   : Pubkey := ⟨203, 0, 0, 0⟩
abbrev oaMktKey    : Pubkey := ⟨204, 0, 0, 0⟩
abbrev oaFeedKey   : Pubkey := ⟨205, 0, 0, 0⟩
abbrev oaFeedOwn   : Pubkey := ⟨206, 0, 0, 0⟩
abbrev oaOracPda   : Pubkey :=
  ⟨13027919552151334828, 11101195726660324521, 17934828405678959154, 16513472732663258586⟩

/-- Build an initialized adapter account, its setup words only. -/
def mkInitAdapterAcct (feedType flags : UInt8) (maxAge maxConf fundBps alphaBps ewmaPrice : UInt64) :
    ChainAcct :=
  let data := patchFieldList Rec.Adapter.size.toNat
    [ ((0 : UInt64).toNat,             u32ToLeBytes MAGIC_ADAPTER)
    , (Rec.Adapter.pdaBumpOff.toNat,           [252])
    , (Rec.Adapter.feedTypeOff.toNat,          [feedType])
    , (Rec.Adapter.flagsOff.toNat,             [flags])
    , (Rec.Adapter.percProgOff.toNat,          pubkeyToBytes oaPercKey)
    , (Rec.Adapter.marketOff.toNat,            pubkeyToBytes oaMktKey)
    , (Rec.Adapter.feedAccountOff.toNat,       pubkeyToBytes oaFeedKey)
    , (Rec.Adapter.maxFeedAgeOff.toNat,        u64ToLeBytes maxAge)
    , (Rec.Adapter.maxConfBpsOff.toNat,        u64ToLeBytes maxConf)
    , (Rec.Adapter.fundingBpsOff.toNat, u64ToLeBytes fundBps)
    , (Rec.Adapter.feedOwnerOff.toNat,         pubkeyToBytes oaFeedOwn)
    , (Rec.Adapter.ewmaAlphaBpsOff.toNat,      u64ToLeBytes alphaBps)
    , (Rec.Adapter.averageOff.toNat,         u64ToLeBytes ewmaPrice) ]
  ⟨oaAdpKey, oaPid, 1, data, false⟩

/-- Build a 32-byte `FEED` custom oracle account (`FeedOff`). -/
def mkCustomFeedAcct (price conf pubSlot : UInt64) (owner : Pubkey := oaFeedOwn) : ChainAcct :=
  let data := patchFieldList FeedOff.size.toNat
    [ (FeedOff.magic.toNat,       u32ToLeBytes MAGIC_FEED)
    , (FeedOff.price.toNat,       u64ToLeBytes price)
    , (FeedOff.conf.toNat,        u64ToLeBytes conf)
    , (FeedOff.publishSlot.toNat, u64ToLeBytes pubSlot) ]
  ⟨oaFeedKey, owner, 1, data, false⟩

/-- An initialised adapter with room for the recorded sides. -/
def adapter : ChainAcct :=
  let a := mkInitAdapterAcct FEED_CUSTOM 0 100 500 50 0 100_000_000
  { a with data := a.data ++ mkZeroBytes (Rec.Adapter.size.toNat - a.data.size) }

/-- A market with a price of 100, set at slot 40, that moves at most 5% and takes a price up to 200 slots old. -/
def market : ChainAcct :=
  ⟨oaMktKey, oaPercKey, 1,
    patchFieldList Percolator.Rec.Market.size.toNat
      [ (0, u32ToLeBytes MAGIC_MARKET),
        (Percolator.Rec.Market.markPriceOff.toNat, u64ToLeBytes 100_000_000),
        (Percolator.Rec.Market.lastOracleSlotOff.toNat, u64ToLeBytes 40),
        (Percolator.Rec.Market.maxMoveBpsOff.toNat, u64ToLeBytes 500),
        (Percolator.Rec.Market.maxStalenessOff.toNat, u64ToLeBytes 200) ], false⟩

def start : Chain :=
  WitnessAuto.mkChain 100
    [ adapter, market, mkCustomFeedAcct 102_000_000 10 98,
      ⟨oaOracPda, Pubkey.zero, 1, ByteArray.empty, false⟩, ⟨oaPercKey, Pubkey.zero, 1, ByteArray.empty, true⟩ ]

def recordMetas : List TxAccMeta := [⟨oaAdpKey, true⟩, ⟨oaFeedKey, false⟩]
def recordIx : ByteArray := ⟨#[2, 0]⟩
def crankMetas : List TxAccMeta := [⟨oaAdpKey, true⟩, ⟨oaMktKey, true⟩, ⟨oaOracPda, false⟩, ⟨oaPercKey, false⟩]
def crankIx : ByteArray := ⟨#[1]⟩

def recordCall : Attempt recordCustomBase 2 2 :=
  call recordCustomBase oaPid 2 2 start recordMetas [] recordIx (by decide)
    ⟨by decide, by decide +kernel, by decide +kernel⟩ (by decide +kernel)

/-- The System and Token programs as Solana has them; every other program accepts and changes nothing. -/
def accept : VerifyCpiHandler := fun mem inv =>
  if memIsZero32 mem inv.progKeyPtr = true ∨
      (memReadU64 mem inv.progKeyPtr = CPI.TOKEN_PROG_W0 ∧
        memReadU64 mem (inv.progKeyPtr + 8) = CPI.TOKEN_PROG_W1 ∧
        memReadU64 mem (inv.progKeyPtr + 16) = CPI.TOKEN_PROG_W2 ∧
        memReadU64 mem (inv.progKeyPtr + 24) = CPI.TOKEN_PROG_W3)
  then defaultCpiHandler mem inv else (0, mem)

theorem accept_policy (pid : Pubkey) : CpiPolicyNested pid accept := by
  refine ⟨fun mem inv known => ?_, fun mem mem' inv other _ run => ?_⟩
  · exact ite_eq_left (known.elim (fun k => .inl k.1) (fun k => .inr k.1))
  have unknown : ¬ (isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) := fun builtin => by
    have fails := defaultCpiHandler_unmodelled_fails builtin other
    have same : accept mem inv = defaultCpiHandler mem inv := ite_eq_left (builtin.symm)
    rw [← same, run] at fails
    exact absurd (show (0 : UInt64) = 1 from fails) (by decide)
  have kept : mem' = mem := by
    have same : accept mem inv = (0, mem) := ite_eq_right fun builtin => unknown (Or.symm builtin)
    exact (congrArg Prod.snd (run.symm.trans same))
  subst kept
  and_intros
  all_goals intros
  all_goals first | exact Nat.le_refl _ | rfl | contradiction

def crankCall : Attempt crankAdapter 1 4 :=
  { c := recordCall.committed, pid := oaPid, sg := [], ix := crankIx, metas := crankMetas, cpi := accept,
    linked := [], returns := fun _ _ => none, enough := by decide,
    fits := ⟨by decide, by decide +kernel, by decide +kernel⟩, opcode := by decide +kernel,
    policy := accept_policy _, unlinked := unlinked_nil }

theorem succeeded_ok {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n)
    (good : HandlerContract.Contract.succeeded (entry ACC_MEM_LO d.start) = true) : d.ok := by
  cases run : entry ACC_MEM_LO d.start with
  | ok _ post => exact ⟨post, run⟩
  | err _ _ =>
    rw [run] at good
    exact Bool.noConfusion good

theorem record_ok : recordCall.ok :=
  succeeded_ok _ (by
    rw [show recordCall.start = serializeTx start recordMetas [] recordIx oaPid from serializeTxWithCpi_default ..]
    decide +kernel)

theorem crank_ok : crankCall.ok := succeeded_ok _ (by decide +kernel)

/-- A successful attempt is a call that ran. -/
theorem ran {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok) :
    RanCalling entry d.c d.metas d.sg d.ix d.pid d.committed d.calls := by
  let dep : Deployment := Deployment.anyone d.pid entry (fun _ => False) (fun _ => False)
  exact (EntryStep.ranCalling (stepped (dep := dep) d rfl ok rfl fun _ _ => .inl ⟨trivial, id⟩).2).2

/-- The premises of `CrankUsesRecord`. -/
theorem premises : Recorded recordCustomBase false FEED_CUSTOM (judged false (seeCustom 1)) ∧
    ∃ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray) (pid : Pubkey)
      (calls calls' : List CpiCall),
      AgaveTxBounds c ms sg ix ∧ RanCalling recordCustomBase c ms sg ix pid c' calls ∧
      AgaveTxBounds d ms' sg' ix' ∧ RanCalling crankAdapter d ms' sg' ix' pid d' calls' ∧
      ∃ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest ∧
        ms' = adapter :: mkt :: auth :: prog :: rest' ∧ d.accts adapter.key = c'.accts adapter.key := by
  have same : crankCall.c.accts (⟨oaAdpKey, true⟩ : TxAccMeta).key =
      recordCall.committed.accts (⟨oaAdpKey, true⟩ : TxAccMeta).key := by
    simp only [crankCall]
  have first : recordCall.metas = [⟨oaAdpKey, true⟩, ⟨oaFeedKey, false⟩] := by
    simp only [recordCall, call, recordMetas]
  have second : crankCall.metas = [⟨oaAdpKey, true⟩, ⟨oaMktKey, true⟩, ⟨oaOracPda, false⟩, ⟨oaPercKey, false⟩] := by
    simp only [crankCall, crankMetas]
  refine ⟨AdapterRecordProgram.recordProgram.customBase, recordCall.c, recordCall.committed, crankCall.c,
    crankCall.committed, recordCall.metas, crankCall.metas, recordCall.sg, crankCall.sg, recordCall.ix, crankCall.ix,
    recordCall.pid, recordCall.calls, crankCall.calls, recordCall.fits, ran recordCall record_ok, crankCall.fits,
    ran crankCall crank_ok, ?_⟩
  exact ⟨⟨oaAdpKey, true⟩, ⟨oaFeedKey, false⟩, ⟨oaMktKey, true⟩, ⟨oaOracPda, false⟩, ⟨oaPercKey, false⟩, [], [],
    first, second, same⟩

#print axioms premises

end Percolator.Oracles.Proofs.AdapterExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Oracles.Proofs.AdapterExample."
