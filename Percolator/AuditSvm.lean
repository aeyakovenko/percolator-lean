/-!
# Percolator.AuditSvm

Minimal, kernel-pure audit SVM runtime layer (zero external imports) used by
`<Prog>.Impl.*` and `<Prog>.Audit.*`: little-endian byte fields, account DB,
instructions, declared handlers (`V`/`C`/`E`/`H`), foreign-program ownership rule
(`OwnRule`), and multi-step world traces (`Reach`).
-/
namespace Percolator.AuditSvm

abbrev Key := BitVec 256

structure Acct where
  owner : Key
  lamports : Nat
  data : ByteArray

abbrev Db := Key → Acct

structure Ix where
  prog : Key
  keys : Array Key
  signer : Array Bool
  writable : Array Bool
  data : ByteArray
  slot : Nat

def Ix.key (ix : Ix) (i : Nat) : Key :=
  ix.keys.getD i 0

def Ix.signs (ix : Ix) (k : Key) : Prop :=
  ∃ i : Nat, ix.keys[i]? = some k ∧ ix.signer[i]? = some true

abbrev W64 : Nat := 2 ^ 64

def bt (d : ByteArray) (i : Nat) : Nat :=
  (d.data.getD i 0).toNat

def rd (d : ByteArray) (o : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 => bt d o + 256 * rd d (o + 1) w

def wr (d : ByteArray) (o : Nat) : Nat → Nat → ByteArray
  | 0, _ => d
  | w + 1, v => wr (d.set! o (.ofNat v)) (o + 1) w (v / 256)

def bytesOf (n : Nat) (fs : List (Nat × Nat × Nat)) : ByteArray :=
  fs.foldl (fun d f => wr d f.1 f.2.1 f.2.2) ⟨Array.replicate n 0⟩

def u64At (a : Acct) (o : Nat) : Nat :=
  rd a.data o 8

def keyOf (n : Nat) : Key :=
  BitVec.ofNat 256 n

def keyAt (a : Acct) (o : Nat) : Key :=
  keyOf (rd a.data o 32)

def mulDiv (a b c : Nat) : Nat :=
  a * b / c

def mulDivC (a b c : Nat) : Nat :=
  if a * b % c = 0 then a * b / c else a * b / c + 1

mutual
inductive V where
  | lit (n : Nat)
  | fld (i o w : Nat)
  | owner (i : Nat)
  | dlen (i : Nat)
  | arg (o w : Nat)
  | ixlen
  | key (i : Nat)
  | prog
  | slot
  | add (a b : V)
  | sub (a b : V)
  | mulDiv (a b c : V)
  | mulDivC (a b c : V)
  | ite (c : C) (a b : V)
  | kfld (k : V) (o w : Nat)
  | kowner (k : V)
  | klen (k : V)

inductive C where
  | signer (i : Nat)
  | writable (i : Nat)
  | nodup (n : Nat)
  | nAccsGe (n : Nat)
  | noCarry (a b : V)
  | mdFits (a b c : V)
  | mdcFits (a b c : V)
  | le (a b : V)
  | eq (a b : V)
  | not (c : C)
  | and (c d : C)
  | or (c d : C)
  | inTrail (k : V) (i : Nat)
end

mutual
def eval (ix : Ix) (db : Db) : V → Nat
  | .lit n => n
  | .fld i o w => rd (db (ix.key i)).data o w
  | .owner i => (db (ix.key i)).owner.toNat
  | .dlen i => (db (ix.key i)).data.size
  | .arg o w => rd ix.data o w
  | .ixlen => ix.data.size
  | .key i => (ix.key i).toNat
  | .prog => ix.prog.toNat
  | .slot => ix.slot
  | .add a b => (eval ix db a + eval ix db b) % W64
  | .sub a b => (eval ix db a + (W64 - eval ix db b)) % W64
  | .mulDiv a b c => mulDiv (eval ix db a) (eval ix db b) (eval ix db c) % W64
  | .mulDivC a b c => mulDivC (eval ix db a) (eval ix db b) (eval ix db c) % W64
  | .ite c a b => if evalC ix db c then eval ix db a else eval ix db b
  | .kfld k o w => rd (db (keyOf (eval ix db k))).data o w
  | .kowner k => (db (keyOf (eval ix db k))).owner.toNat
  | .klen k => (db (keyOf (eval ix db k))).data.size

def evalC (ix : Ix) (db : Db) : C → Bool
  | .signer i => ix.signer.getD i false
  | .writable i => ix.writable.getD i false
  | .nodup n => (List.range n).all fun i => (List.range n).all fun j => i == j || ix.key i != ix.key j
  | .nAccsGe n => decide (n ≤ ix.keys.size)
  | .noCarry a b => decide (eval ix db a + eval ix db b < W64)
  | .mdFits a b c => decide (mulDiv (eval ix db a) (eval ix db b) (eval ix db c) < W64)
  | .mdcFits a b c => decide (mulDivC (eval ix db a) (eval ix db b) (eval ix db c) < W64)
  | .le a b => decide (eval ix db a ≤ eval ix db b)
  | .eq a b => eval ix db a == eval ix db b
  | .not c => !evalC ix db c
  | .and c d => evalC ix db c && evalC ix db d
  | .or c d => evalC ix db c || evalC ix db d
  | .inTrail k i => (ix.keys.toList.drop i).any fun x => x == keyOf (eval ix db k)
end

inductive E where
  | put (i o w : Nat) (v : V)

structure H where
  checks : List (C × Nat)
  effs : List E
  cpi : Option (C × Nat × List Nat × Nat × List (Nat × Nat × V)) := none

def firstFail (ix : Ix) (db : Db) : List (C × Nat) → Option Nat
  | [] => none
  | (c, e) :: cs => if evalC ix db c then firstFail ix db cs else some e

def upd (db : Db) (k : Key) (f : Acct → Acct) : Db :=
  fun k' => if k' = k then f (db k) else db k'

def ap1 (ix : Ix) (db0 : Db) : E → Db → Db
  | .put i o w v, db => upd db (ix.key i) fun a => { a with data := wr a.data o w (eval ix db0 v) }

def applyE (ix : Ix) (db0 : Db) : List E → Db → Db
  | [], db => db
  | e :: es, db => applyE ix db0 es (ap1 ix db0 e db)

def cpiIx (ix : Ix) (db : Db) (t : Nat) (accs : List Nat) (n : Nat) (ds : List (Nat × Nat × V)) : Ix :=
  { prog := ix.key t
    keys := (accs.map ix.key).toArray
    signer := (accs.map fun i => ix.signer.getD i false).toArray
    writable := (accs.map fun i => ix.writable.getD i false).toArray
    data := bytesOf n (ds.map fun d => (d.1, d.2.1, eval ix db d.2.2))
    slot := ix.slot }

def OwnRule (q : Key) (db post : Db) : Prop :=
  ∀ k, ((db k).owner ≠ q → (post k).owner = (db k).owner ∧ (post k).data = (db k).data) ∧
       ((post k).owner ≠ (db k).owner → ∀ j, bt (post k).data j = 0)

def World :=
  (q : Key) → { f : Ix → Db → Except Nat Db // ∀ ix db post, f ix db = .ok post → OwnRule q db post }

def run (Wd : World) (h : H) (ix : Ix) (db : Db) : Except Nat Db :=
  match firstFail ix db h.checks with
  | some e => .error e
  | none =>
    let db1 := applyE ix db h.effs db
    match h.cpi with
    | none => .ok db1
    | some (g, t, accs, n, ds) =>
      if evalC ix db g then
        if ix.key t = ix.prog then .error 0
        else (Wd (ix.key t)).1 (cpiIx ix db t accs n ds) db1
      else .ok db1

inductive Reach (Wd : World) (p : Key) (prg : Ix → Db → Except Nat Db) : Db → Db → Prop
  | refl (db) : Reach Wd p prg db db
  | own {db mid post} (ix : Ix) :
      Reach Wd p prg db mid → ix.prog = p → prg ix mid = .ok post → Reach Wd p prg db post
  | other {db mid post} (q : Key) (ix : Ix) :
      Reach Wd p prg db mid → q ≠ p → (Wd q).1 ix mid = .ok post → Reach Wd p prg db post

end Percolator.AuditSvm
