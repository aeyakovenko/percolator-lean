import LeanSVM.Verify.PromiseHistory
import Percolator.Oracles.Audit.EwmaSettle

/-!
# EWMA oracle: all its promises, and what holds over any history

A history is any sequence of whole transactions, of this and of other programs, and the passing of time.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaOracle
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaInit Percolator.Oracles.Audit.EwmaCrank Percolator.Oracles.Audit.EwmaSettle

def IsOracle (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Oracle.size Rec.Oracle.marker
def oracleAt (c : Chain) (k : Pubkey) : Rec.Oracle := Rec.Oracle.readBytes (c.acctOrEmpty k).data

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt Percolator.EwmaOracle.dispatch op n) (dep : Deployment) (c : Chain)
    (entry : TxEntry) (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- 1. Every call of the program that succeeds is one of these three. Everything else is refused, and an unknown
    instruction is refused before any call (`unknownRefused` in `Proofs/EwmaHistory.lean`). -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (accounts : List TxAccMeta)
  (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall),
  dep.entrypoint = Percolator.EwmaOracle.dispatch →
  let entry : TxEntry := .ours accounts signers data calls
  EntryStep dep c entry c' →
  (∃ d : Init, Ran d dep c entry c') ∨ (∃ d : Crank, Ran d dep c entry c') ∨ ∃ d : Settle, Ran d dep c entry c'

/-- What Init chose: the record without the five things that change later. -/
def settings (o : Rec.Oracle) : Rec.Oracle :=
  { o with state := 0, ewmaPrice := 0, settledPrice := 0, lastCrankSlot := 0, lastLivePrice := 0 }

/-- 2. An oracle is never closed, and its settings never change: the market and its program, the feeds, their owners and
    formats, all limits, the mode, and the bump of the address that signs. -/
def SettingsStay : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = Percolator.EwmaOracle.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsOracle c dep.progId k →
  IsOracle c' dep.progId k ∧ settings (oracleAt c' k) = settings (oracleAt c k)

/-- 3. A settled price is final. Once an oracle has left the live state, nothing changes its settled price or makes it
    live again. -/
def SettledPriceIsFinal : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = Percolator.EwmaOracle.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsOracle c dep.progId k → (oracleAt c k).state ≠ STATE_LIVE →
  (oracleAt c' k).state ≠ STATE_LIVE ∧ (oracleAt c' k).settledPrice = (oracleAt c k).settledPrice

/-- 4. There is such a history: an oracle that Init made and that is settled. -/
def SomeHistory : Prop := ∃ (dep : Deployment) (d : Init) (history : List TxEntry) (c : Chain),
  dep.entrypoint = Percolator.EwmaOracle.dispatch ∧ d.ok ∧ d.pid = dep.progId ∧
  HistoryPath (EntryStep dep) d.committed history c ∧ IsOracle c dep.progId d.oracle.key ∧
  (oracleAt c d.oracle.key).state ≠ STATE_LIVE

def Promises : Prop :=
  EwmaInit.Promises ∧ EwmaCrank.Promises ∧ EwmaSettle.Promises ∧
  EveryCallIsDescribed ∧ SettingsStay ∧ SettledPriceIsFinal ∧ SomeHistory
end Percolator.Oracles.Audit.EwmaOracle
