import Percolator.Core.Impl.Core
/-!
# Percolator.Core.Audit.Core

Core C0 user promises in plain natural-number arithmetic (no `SvmState`, stack,
or register mentions), plus one concrete non-vacuity witness per promise.

## Named Trust Assumptions
- **`OracleAuthority`:** Each market's `oracleAuth` key supplies honest prices within
  the on-chain `maxMoveBps` clamp.
- **`Keeper`:** Permissionless keepers refresh legs and trigger liquidations in a
  timely manner before adverse moves breach maintenance margin.
-/
namespace Percolator.Core.Audit

open Percolator.AuditSvm
open Percolator.Core.Impl

def opOf (ix : Ix) : Nat :=
  rd ix.data 0 1

def isDexA (p : Key) (a : Acct) : Prop :=
  a.owner = p ∧ a.data.size = DEX_SIZE ∧ rd a.data 0 4 = DEX_MAGIC

def okRun (W : World) (p : Key) (ix : Ix) (db post : Db) : Prop :=
  ix.prog = p ∧ coreModel W ix db = .ok post

def capOf (a : Acct) : Nat :=
  u64At a 88

def markOf (m : Acct) : Nat :=
  u64At m 80

/-! ### Promise 1 & 2: Dex Books Solvency & Exact Accounting -/

def Books (p : Key) (db : Db) : Prop :=
  ∀ d, isDexA p (db d) → u64At (db d) 96 + u64At (db d) 104 ≤ u64At (db d) 88

def BooksTrace (W : World) (p : Key) : Prop :=
  ∀ db post, Books p db → Reach W p (coreModel W) db post → Books p post

def BooksExact (W : World) (p : Key) : Prop :=
  ∀ ix db post, okRun W p ix db post → opOf ix ≠ 4 →
    u64At (post (ix.key 0)) 88 + u64At (db (ix.key 0)) 96 + u64At (db (ix.key 0)) 104
      = u64At (db (ix.key 0)) 88 + u64At (post (ix.key 0)) 96 + u64At (post (ix.key 0)) 104

/-! ### Promise 3: Faithful 8-Leg Initial-Margin Safety on Op 7 (`WithdrawCollateral`) -/

def legB (j : Nat) : Nat :=
  144 + 104 * j

abbrev legLive (a : Acct) (j : Nat) : Prop :=
  rd a.data (legB j) 1 ≠ 0 ∧ rd a.data (legB j + 1) 1 ≠ 0

def legMkt (db : Db) (a : Acct) (j : Nat) : Acct :=
  db (keyOf (rd a.data (legB j + 16) 32))

def effN (rawB oi raw : Nat) : Nat :=
  if raw = 0 then 0 else if raw ≤ oi then rawB else mulDivC rawB oi raw

def mreqN (eff mark bps : Nat) : Nat :=
  if eff = 0 then 0 else mulDivC (mulDivC eff mark POS_SCALE) bps BPS_DEN

def dustN (eff oi raw : Nat) : Nat :=
  if raw = 0 ∨ raw ≤ oi ∨ eff = 0 then 0 else (eff - 1) / 2000000 + 1

def margN (eff oi raw mark bps floor : Nat) : Nat :=
  if eff = 0 then 0
  else if mreqN eff mark bps + dustN eff oi raw < floor then floor
  else mreqN eff mark bps + dustN eff oi raw

def expMN (rawB oi raw mark bps floor : Nat) : Nat :=
  if 0 < rawB ∧ margN (effN rawB oi raw) oi raw mark bps floor < floor then floor
  else margN (effN rawB oi raw) oi raw mark bps floor

def legReq (db : Db) (a : Acct) (j o : Nat) : Nat :=
  let m := legMkt db a j
  let lg := rd a.data (legB j + 1) 1 = 1
  expMN (u64At a (legB j + 48))
    (u64At m (if lg then 208 else 216))
    (u64At m (if lg then 224 else 232))
    (markOf m) (u64At m o) (u64At m 296)

def sum8 (f : Nat → Nat) : Nat :=
  ((List.range 8).map f).sum

def imReq (db : Db) (a : Acct) : Nat :=
  sum8 fun j => if legLive a j then legReq db a j 128 else 0

def HeaderLedger (a : Acct) : Prop :=
  (sum8 fun j => if legLive a j then u64At a (legB j + 80) else 0) ≤ u64At a 104

def WithdrawSafe7 (W : World) (p : Key) : Prop :=
  ∀ ix db post, okRun W p ix db post → opOf ix = 7 → HeaderLedger (db (ix.key 1)) →
    imReq post (post (ix.key 1)) ≤ capOf (post (ix.key 1)) + u64At (post (ix.key 1)) 16

/-! ### Promise 4: Oracle Authority, Strict Slot Advance & Price Clamp on Op 4 -/

def OracleOk (W : World) (p : Key) : Prop :=
  ∀ ix db post, okRun W p ix db post → opOf ix = 4 →
    let m := db (ix.key 0)
    let m' := post (ix.key 0)
    ix.signs (keyAt m 48) ∧
    u64At m 88 < u64At m' 88 ∧
    (markOf m ≠ 0 →
      markOf m' * BPS_DEN ≤ markOf m * (BPS_DEN + u64At m 160) ∧
      markOf m * (BPS_DEN - u64At m 160) ≤ markOf m' * BPS_DEN)

/-! ### Concrete Non-Vacuity Witnesses (1 per promise) -/

def BooksTraceNV : Prop :=
  ∃ W p db post, Books p db ∧ Reach W p (coreModel W) db post ∧
    ∃ d, isDexA p (db d) ∧ u64At (post d) 96 ≠ u64At (db d) 96

def BooksExactNV : Prop :=
  ∃ W p ix db post, okRun W p ix db post ∧ opOf ix = 1 ∧
    u64At (db (ix.key 0)) 88 < u64At (post (ix.key 0)) 88

def WithdrawSafe7NV : Prop :=
  ∃ W p ix db post, okRun W p ix db post ∧ opOf ix = 7 ∧
    HeaderLedger (db (ix.key 1)) ∧ legLive (db (ix.key 1)) 0 ∧
    capOf (post (ix.key 1)) < capOf (db (ix.key 1))

def OracleOkNV : Prop :=
  ∃ W p ix db post, okRun W p ix db post ∧ opOf ix = 4 ∧
    markOf (post (ix.key 0)) ≠ markOf (db (ix.key 0))

/-! ### Master Audit Bundle -/

def AllPromises : Prop :=
  (∀ W p, BooksTrace W p) ∧
  (∀ W p, BooksExact W p) ∧
  (∀ W p, WithdrawSafe7 W p) ∧
  (∀ W p, OracleOk W p) ∧
  BooksTraceNV ∧
  BooksExactNV ∧
  WithdrawSafe7NV ∧
  OracleOkNV

end Percolator.Core.Audit
