import LeanSVM.Verify.PromiseHistory
import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Audit.EwmaInit

/-!
# EWMA oracle: all its promises, and what holds over any history

A history is any sequence of whole transactions, of this and of other programs, and the passing of time.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.EwmaOracle
open LeanSVM LeanSVM.Verify Percolator Percolator.EwmaOracle
open Percolator.Oracles.Audit.EwmaInit Percolator.Oracles.Audit.EwmaCrank

def IsOracle (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Oracle.size Rec.Oracle.marker
def oracleAt (c : Chain) (k : Pubkey) : Rec.Oracle := Rec.Oracle.readBytes (c.acctOrEmpty k).data

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt Percolator.EwmaOracle.dispatch op n) (dep : Deployment) (c : Chain)
    (entry : TxEntry) (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- 1. Every call of the program that succeeds is one of these two. Everything else is refused, and an unknown
    instruction is refused before any call (`unknownRefused` in `Proofs/EwmaHistory.lean`). -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (accounts : List TxAccMeta)
  (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall),
  dep.entrypoint = Percolator.EwmaOracle.dispatch →
  let entry : TxEntry := .ours accounts signers data calls
  EntryStep dep c entry c' →
  (∃ d : Init, Ran d dep c entry c') ∨ ∃ d : Crank, Ran d dep c entry c'

/-- What Init chose: the record without the three things that change later. -/
def settings (o : Rec.Oracle) : Rec.Oracle :=
  { o with lastLiveSlot := 0, lastLivePrice := 0, driftRemainder := 0 }

/-- 2. An oracle is never closed, and its settings never change: the market and its program, the feeds, their owners and
    formats, all limits, and the bump of the address that signs. -/
def SettingsStay : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = Percolator.EwmaOracle.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsOracle c dep.progId k →
  IsOracle c' dep.progId k ∧ settings (oracleAt c' k) = settings (oracleAt c k)

/-- 3. There is such a history: an oracle that Init made and that is later cranked with a good feed. -/
def SomeHistory : Prop := ∃ (dep : Deployment) (d : Init) (history : List TxEntry) (c : Chain),
  dep.entrypoint = Percolator.EwmaOracle.dispatch ∧ d.ok ∧ d.pid = dep.progId ∧
  HistoryPath (EntryStep dep) d.committed history c ∧ IsOracle c dep.progId d.oracle.key ∧
  (oracleAt c d.oracle.key).lastLiveSlot ≠ (oracleAt d.committed d.oracle.key).lastLiveSlot

def Promises : Prop :=
  EwmaInit.Promises ∧ EwmaCrank.Promises ∧ EveryCallIsDescribed ∧ SettingsStay ∧ SomeHistory
end Percolator.Oracles.Audit.EwmaOracle
