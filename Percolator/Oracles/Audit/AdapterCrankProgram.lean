import LeanSVM.Verify.TransactionKept
import LeanSVM.Verify.TransactionHandler
import Percolator.Oracle.Impl.AdapterCrankDsl
import Percolator.Oracles.Audit.AdapterRecordProgram

/-!
# Percolator.Oracles.Audit.AdapterCrankProgram

What one successful `OracleAdapter` crank did to the chain. Accounts: `0: adapter`, `1: mkt`,
`2: oracAuth`, `3: percProg`. Which price the crank decides is in `AdapterCrank`.
-/

set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterCrankProgram

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBoundCpiExt Percolator
  Percolator.Oracle Percolator.OracleAdapter Percolator.Oracles.Audit.AdapterRecordProgram

/-- **The price decision on the account bytes:** the two recorded sides, the average and the setup
words of the adapter `adp`, and the market words of `mkt`, given to `adapterCrank` (see
`AdapterCrank`). -/
def decision (adp mkt : ByteArray) (now : Now) : Query.Scalar Update :=
  let flags := byteArrayRead adp Rec.Adapter.flagsOff.toNat
  let hybrid := (flags &&& FLAG_HYBRID_AH) != 0
  adapterCrank (sideOf adp Rec.Adapter.baseSeenOff) (byteArrayRead adp Rec.Adapter.feedTypeOff.toNat == FEED_PYTH_V2)
    ((flags &&& FLAG_HAS_QUOTE) != 0) (sideOf adp Rec.Adapter.quoteSeenOff)
    (byteArrayRead adp Rec.Adapter.quoteFeedTypeOff.toNat == FEED_PYTH_V2)
    ⟨wordAt adp Rec.Adapter.averageOff, wordAt adp Rec.Adapter.movedAtOff⟩
    ⟨wordAt adp Rec.Adapter.maxFeedAgeOff, wordAt adp Rec.Adapter.maxConfBpsOff,
      wordAt adp Rec.Adapter.ewmaAlphaBpsOff != 0 || hybrid, hybrid, wordAt mkt Percolator.Rec.Market.maxStalenessOff⟩
    ⟨wordAt mkt Percolator.Rec.Market.markPriceOff, wordAt mkt Percolator.Rec.Market.maxMoveBpsOff,
        wordAt mkt Percolator.Rec.Market.fundingCfgOff,
      wordAt mkt Percolator.Rec.Market.lastOracleSlotOff,
      wordAt mkt Percolator.Rec.Market.oiLongOff == 0 && wordAt mkt Percolator.Rec.Market.oiShortOff == 0 &&
        wordAt mkt Percolator.Rec.Market.rawBasisLongOff == 0 && wordAt mkt Percolator.Rec.Market.rawBasisShortOff == 0⟩
    (wordAt adp Rec.Adapter.fundingBpsOff) now

/-- **What one accepted crank did:** the accounts were this adapter, the market it names and that
market's program; the price is `decision` of the two accounts; exactly one `UpdateOracle` call
was made with it, to that program, with the market writable and account 2 marked as signer; no
account outside the call changed. It does not say whose address account 2 is, or who else could
sign for it. -/
def Cranked : Prop :=
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (pid : Pubkey)
    (calls : List CpiCall), AgaveTxBounds c ms sg ix → RanCalling crankAdapter c ms sg ix pid c' calls →
    ∃ (x : Query.Inputs (Fin 4)) (u : Update) (made : CpiCall),
      Saw x c ms sg ix pid ∧ (x.acct 0).owner = pid ∧ UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size ∧
      byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER ∧
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x ∧
      (x.acct 1).owner = x.key 3 ∧ x.writable 1 = true ∧
      UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size ∧
          byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET ∧
      (decision (x.acct 0).data (x.acct 1).data ⟨c.slot, c.unixTimestamp⟩).eval = .ok u ∧
      calls = [made] ∧
      made.Is (x.key 3) [(x.key 1, true, false), (x.key 2, false, true)]
        (IxBytes.u8 IxOp.updateOracle
          (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes ∧
      WroteBut c c' pid [] [x.key 1]

/-- **A record stores its side and no other.** After the words of a record are written to an adapter
account, that side holds `record` of the old side and the reading, and the other side is as it was. -/
def SidesStored : Prop :=
  ∀ (quote : Bool) (a : ChainAcct) (r : Reading) (slot : UInt64),
    a.data.size = Rec.Adapter.size.toNat →
    let new := afterWrites a (written quote a.data r slot).words
    sideOf new (sideAt quote) = record (sideOf a.data (sideAt quote)) r slot ∧
    sideOf new (sideAt (!quote)) = sideOf a.data (sideAt (!quote))

/-- **A crank uses what the record stored.** After an accepted record, take a crank of the same
adapter, with the adapter account as the record left it. The record was `Allowed` for a reading `r`
of its feed, and the one `UpdateOracle` call of the crank carries the `decision` made from exactly
the bytes that record wrote (`SidesStored` says what they hold). -/
def CrankUsesRecord : Prop :=
  ∀ entry quote format read, Recorded entry quote format read →
  ∀ (c c' d d' : Chain) (ms ms' : List TxAccMeta) (sg sg' : List Pubkey) (ix ix' : ByteArray)
    (pid : Pubkey) (calls calls' : List CpiCall),
    AgaveTxBounds c ms sg ix → RanCalling entry c ms sg ix pid c' calls →
    AgaveTxBounds d ms' sg' ix' → RanCalling crankAdapter d ms' sg' ix' pid d' calls' →
    ∀ adapter feed mkt auth prog rest rest', ms = adapter :: feed :: rest →
      ms' = adapter :: mkt :: auth :: prog :: rest' → d.accts adapter.key = c'.accts adapter.key →
      ∃ x r a u made,
        Saw x c ms sg ix pid ∧ Allowed quote format read x ⟨c.slot, c.unixTimestamp⟩ r ∧
        c.accts adapter.key = some a ∧
        (decision (afterWrites a (written quote a.data r c.slot).words)
          (d.acctOrEmpty mkt.key).data ⟨d.slot, d.unixTimestamp⟩).eval = .ok u ∧
        calls' = [made] ∧
        made.Is prog.key [(mkt.key, true, false), (auth.key, false, true)]
          (IxBytes.u8 IxOp.updateOracle
            (IxBytes.u64 u.mark (IxBytes.u8 u.fundSign (IxBytes.u64 u.fund IxBytes.nil)))).toBytes

end Percolator.Oracles.Audit.AdapterCrankProgram
