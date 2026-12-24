import LeanSVM.Verify.PromiseHistory
import Percolator.Oracles.Audit.AdapterCrank

/-!
# Oracle adapter: over any history

Any sequence of whole transactions, of this and of other programs, and the passing of time.
-/
set_option autoImplicit false

namespace Percolator.Oracles.Audit.AdapterHistory
open LeanSVM LeanSVM.Verify Percolator Percolator.Oracle
open Percolator.Oracles.Audit.AdapterInit Percolator.Oracles.Audit.AdapterRecord Percolator.Oracles.Audit.AdapterCrank

def IsAdapter (c : Chain) (pid k : Pubkey) : Prop := IsRecord (c.acctOrEmpty k) pid Rec.Adapter.size Rec.Adapter.marker
def adapterAt (c : Chain) (k : Pubkey) : Rec.Adapter := Rec.Adapter.readBytes (c.acctOrEmpty k).data

/-- The instruction `d` is the entry of a history that led from `c` to `c'`. -/
def Ran {op : UInt8} {n : Nat} (d : Attempt Percolator.Oracle.Adapter.dispatch op n) (dep : Deployment) (c : Chain)
    (entry : TxEntry) (c' : Chain) : Prop :=
  d.ok ∧ d.pid = dep.progId ∧ d.c = c ∧ d.committed = c' ∧ entry = .ours d.metas d.sg d.ix d.calls

/-- 1. Every call of the program that succeeds is one of these three. Everything else is refused. So the adapter calls
    a program, and signs for it, only in Crank (`callsOnlyInCrank` in `Proofs/AdapterHistory.lean`), and every record
    reads the feed that Init fixed (`everyRecordReadsTheFeed`). -/
def EveryCallIsDescribed : Prop := ∀ (dep : Deployment) (c c' : Chain) (accounts : List TxAccMeta)
  (signers : List Pubkey) (data : ByteArray) (calls : List CpiCall),
  dep.entrypoint = Percolator.Oracle.Adapter.dispatch →
  let entry : TxEntry := .ours accounts signers data calls
  EntryStep dep c entry c' →
  (∃ d : Init, Ran d dep c entry c') ∨ (∃ d : Crank, Ran d dep c entry c') ∨ ∃ d : Record, Ran d dep c entry c'

/-- What Init chose: the record without its two sides and without the average. -/
def settings (a : Rec.Adapter) : Rec.Adapter :=
  { withSide (withSide a false empty) true empty with average := 0, movedAt := 0 }

/-- 2. An adapter is never closed, and its settings never change: the market and its program, the feeds, their owners
    and formats, all limits, and the bump of the address that signs. -/
def SettingsStay : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = Percolator.Oracle.Adapter.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsAdapter c dep.progId k →
  IsAdapter c' dep.progId k ∧ settings (adapterAt c' k) = settings (adapterAt c k)

/-- `d` was a record of this side of the adapter `k`, and one of the entries of the `history` from `c` to `c'`. -/
def RecordedIn (dep : Deployment) (c : Chain) (history : List TxEntry) (c' : Chain) (k : Pubkey) (quote : Bool)
    (d : Record) : Prop :=
  d.adapter.key = k ∧ d.quote = quote ∧ ∃ before entry after s, history = before ++ entry :: after ∧
    HistoryPath (EntryStep dep) c before d.c ∧ EntryStep dep d.c entry s ∧ Ran d dep d.c entry s ∧
    HistoryPath (EntryStep dep) s after c'

/-- 3. Only records move the price. A side is what it was, or what some record of its feed left there. The average is
    what it was, or what some record of the base feed left there. What a record leaves is in `AdapterRecord`. -/
def OnlyRecordsMoveThePrice : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey),
  dep.entrypoint = Percolator.Oracle.Adapter.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsAdapter c dep.progId k →
  let old := adapterAt c k
  let new := adapterAt c' k
  (∀ quote, side new quote = side old quote ∨
    ∃ d, RecordedIn dep c history c' k quote d ∧ side new quote = side d.adapter.after quote) ∧
  (new.average = old.average ∨ ∃ d, RecordedIn dep c history c' k false d ∧ new.average = d.adapter.after.average)

/-- What a side says was published. -/
def publication (s : Side) : UInt64 × UInt64 × UInt64 × UInt64 := (s.id, s.price, s.conf, s.time)

/-- 4. A live price was recorded from the feed that Init fixed: if a side is live after a history, it was live with the
    same publication before, or a record in this history read that publication from the feed. Init leaves both sides
    empty (`AdapterInit`), so every live price was read from the feed. -/
def LivePriceWasRecorded : Prop := ∀ (dep : Deployment) (c c' : Chain) (history : List TxEntry) (k : Pubkey)
  (quote : Bool), dep.entrypoint = Percolator.Oracle.Adapter.dispatch → HistoryPath (EntryStep dep) c history c' →
  IsAdapter c dep.progId k →
  let old := side (adapterAt c k) quote
  let new := side (adapterAt c' k) quote
  new.live = true →
  (old.live = true ∧ publication new = publication old) ∨ ∃ d r, RecordedIn dep c history c' k quote d ∧
    d.Reads r ∧ r.usable = true ∧ publication new = (r.id, r.price, r.conf, r.time)

def Promises : Prop := EveryCallIsDescribed ∧ SettingsStay ∧ OnlyRecordsMoveThePrice ∧ LivePriceWasRecorded
end Percolator.Oracles.Audit.AdapterHistory
