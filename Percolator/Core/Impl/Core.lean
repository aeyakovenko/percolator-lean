import Percolator.AuditSvm
/-!
# Percolator.Core.Impl.Core

Faithful byte-level Core C0 slice matching `Percolator/Layout.lean` and `Percolator/Core/`:
- Op 1 `DepositCollateral` (`VaultOps.handleDepositCollateral`)
- Op 4 `UpdateOracle` (`SimpleOps.handleUpdateOracle`)
- Op 7 `WithdrawCollateral` (`VaultOps.handleWithdrawCollateral` + `Kernels.checkAllLegsFreshLoop`)

Exact zero-copy offsets:
- `Dex` (136 B): `magic` u32 @0, `decimals` u8 @6, `quoteMint` @8, `vaultPda` @40,
  `vaultBalance` @88, `totalCapital` @96, `totalInsurance` @104.
- `Market` (464 B): `magic` u32 @0, `status` u8 @4, `dex` @16, `oracleAuth` @48,
  `markPrice` @80, `lastOracleSlot` @88, `imBps` @128, `mmBps` @136, `maxMoveBps` @160,
  `oiLong` @208, `oiShort` @216, `rawBasisLong` @224, `rawBasisShort` @232,
  `kLong` @256, `kShort` @264, `minMm` @296.
- `Portfolio` (976 B): `magic` u32 @0, `totalLockedMm` @16, `dex` @24, `owner` @56,
  `capital` @88, `totalIm` @104, 8 legs x 104 B starting @144.
-/
namespace Percolator.Core.Impl

open Percolator.AuditSvm
open Percolator.AuditSvm.V
open Percolator.AuditSvm.C

def E_IXDATA : Nat := 0x300000000
def E_ACCDATA : Nat := 0x400000000
def E_SIG : Nat := 0x800000000
def E_KEYS : Nat := 0xb00000000
def E_OWNER : Nat := 0x1200000000
def E_OVERFLOW : Nat := 0x1800000000

def E_MAGIC : Nat := 100
def E_STATUS : Nat := 101
def E_AUTH : Nat := 102
def E_PARAMS : Nat := 103
def E_CLAMP : Nat := 104
def E_MARGIN : Nat := 107
def E_FUNDS : Nat := 108
def E_ALIAS : Nat := 109
def E_OWNERMM : Nat := 111
def E_MINTMM : Nat := 112
def E_VAULTMM : Nat := 113
def E_TOKPROG : Nat := 120
def E_STALELEG : Nat := 122
def E_INSTR : Nat := 123
def E_SAMESLOT : Nat := 126
def E_DEXMM : Nat := 127

def DEX_MAGIC : Nat := 0x58454450
def MARKET_MAGIC : Nat := 0x50544B4D
def PORTFOLIO_MAGIC : Nat := 0x4F4C4650

def DEX_SIZE : Nat := 136
def MARKET_SIZE : Nat := 464
def PORTFOLIO_SIZE : Nat := 976

def POS_SCALE : Nat := 1000000
def BPS_DEN : Nat := 10000
def MAX_PRICE : Nat := 1000000000000

def TOKEN_PROG : Nat :=
  0xa900ff7e85f58c3a91375b5fed85b41cac79ebce46e1cbd993a165d7e1f6dd06
def TOKEN22_PROG : Nat :=
  0xfc8ba1d828f9bdfe270db9834dfc1ab6dacd6ce4bc5d4218de8f75eee1f6dd06

def u64 (i o : Nat) : V := fld i o 8
def ne (a b : V) : C := C.not (.eq a b)
def lt (a b : V) : C := C.not (.le b a)
def wh (g c : C) : C := C.or (.not g) c
def owned (i : Nat) : C := C.eq (owner i) prog
def magic (i m : Nat) : C := C.eq (fld i 0 4) (lit m)
def hasKey (i o j : Nat) : C := C.eq (fld i o 32) (key j)
def mul (a b : V) : V := V.mulDiv a b (lit 1)
def mulFits (a b : V) : C := C.mdFits a b (lit 1)

def isTokProg (i : Nat) : C :=
  C.or (.eq (key i) (lit TOKEN_PROG)) (.eq (key i) (lit TOKEN22_PROG))

def checkDexAcc (i : Nat) : List (C × Nat) :=
  [ (owned i, E_OWNER), (.eq (dlen i) (lit DEX_SIZE), E_ACCDATA), (magic i DEX_MAGIC, E_MAGIC) ]

def checkMktAcc (i : Nat) : List (C × Nat) :=
  [ (owned i, E_OWNER), (.eq (dlen i) (lit MARKET_SIZE), E_ACCDATA), (magic i MARKET_MAGIC, E_MAGIC) ]

def checkPflAcc (i : Nat) : List (C × Nat) :=
  [ (owned i, E_OWNER), (.eq (dlen i) (lit PORTFOLIO_SIZE), E_ACCDATA), (magic i PORTFOLIO_MAGIC, E_MAGIC) ]

def checkVaultAndMint (dexIdx mintIdx vaultIdx tokIdx : Nat) : List (C × Nat) :=
  [ (isTokProg tokIdx, E_TOKPROG)
  , (hasKey dexIdx 8 mintIdx, E_MINTMM)
  , (hasKey dexIdx 40 vaultIdx, E_VAULTMM)
  , (.eq (owner mintIdx) (key tokIdx), E_TOKPROG)
  , (.eq (owner vaultIdx) (key tokIdx), E_TOKPROG) ]

/-! ### Op 1: `DepositCollateral` -/

namespace Dep
def amt : V := arg 1 8
end Dep

open Dep in
def depositOp : H where
  checks :=
    [ (nAccsGe 7, E_KEYS), (nodup 7, E_ALIAS), (.le (lit 9) ixlen, E_IXDATA)
    , (signer 2, E_SIG), (writable 0, E_ACCDATA), (writable 1, E_ACCDATA) ]
    ++ checkDexAcc 0 ++ checkPflAcc 1 ++
    [ (hasKey 1 24 0, E_DEXMM) ]
    ++ checkVaultAndMint 0 4 5 6 ++
    [ (ne (key 3) (key 5), E_ALIAS)
    , (lt (lit 0) amt, E_PARAMS)
    , (noCarry (u64 0 88) amt, E_OVERFLOW)
    , (noCarry (u64 0 96) amt, E_OVERFLOW)
    , (noCarry (u64 1 88) amt, E_OVERFLOW) ]
  effs :=
    [ .put 0 88 8 (add (u64 0 88) amt)
    , .put 0 96 8 (add (u64 0 96) amt)
    , .put 1 88 8 (add (u64 1 88) amt) ]
  cpi := some (.eq (lit 0) (lit 0), 6, [3, 4, 5, 2], 10,
    [(0, 1, lit 12), (1, 8, amt), (9, 1, fld 0 6 1)])

/-! ### Op 4: `UpdateOracle` -/

namespace Orc
def px : V := arg 1 8
def mark : V := u64 0 80
def lastSlot : V := u64 0 88
def maxMove : V := u64 0 160
end Orc

open Orc in
def oracleOp : H where
  checks :=
    [ (nAccsGe 2, E_KEYS), (nodup 2, E_ALIAS), (.le (lit 18) ixlen, E_IXDATA)
    , (signer 1, E_SIG), (writable 0, E_ACCDATA) ]
    ++ checkMktAcc 0 ++
    [ (.eq (fld 0 4 1) (lit 0), E_STATUS)
    , (hasKey 0 48 1, E_AUTH)
    , (.le slot (lit (W64 - 1)), E_PARAMS)
    , (lt lastSlot slot, E_SAMESLOT)
    , (lt (lit 0) px, E_PARAMS)
    , (.le px (lit MAX_PRICE), E_PARAMS)
    , (.le maxMove (lit BPS_DEN), E_PARAMS)
    , (mulFits px (lit BPS_DEN), E_OVERFLOW)
    , (mulFits mark (add (lit BPS_DEN) maxMove), E_OVERFLOW)
    , (wh (ne mark (lit 0)) (.le (mul px (lit BPS_DEN)) (mul mark (add (lit BPS_DEN) maxMove))), E_CLAMP)
    , (wh (ne mark (lit 0)) (.le (mul mark (sub (lit BPS_DEN) maxMove)) (mul px (lit BPS_DEN))), E_CLAMP) ]
  effs :=
    [ .put 0 80 8 px
    , .put 0 88 8 slot ]

/-! ### Op 7: `WithdrawCollateral` (faithful 8-leg `expM` freshness) -/

namespace Wd
def legB (j : Nat) : Nat := 144 + 104 * j
def amt : V := arg 1 8
def cap : V := u64 1 88
def locked : V := u64 1 16
def lf (j o w : Nat) : V := fld 1 (legB j + o) w
def live (j : Nat) : C := C.and (ne (lf j 0 1) (lit 0)) (ne (lf j 1 1) (lit 0))
def mk (j : Nat) : V := lf j 16 32
def mf (j o : Nat) : V := V.kfld (mk j) o 8
def isL (j : Nat) : C := C.eq (lf j 1 1) (lit 1)
def oi (j : Nat) : V := V.ite (isL j) (mf j 208) (mf j 216)
def raw (j : Nat) : V := V.ite (isL j) (mf j 224) (mf j 232)
def kSide (j : Nat) : V := V.ite (isL j) (mf j 256) (mf j 264)
def rawB (j : Nat) : V := u64 1 (legB j + 48)

def eff (j : Nat) : V :=
  V.ite (.eq (raw j) (lit 0)) (lit 0)
    (.ite (.le (raw j) (oi j)) (rawB j) (.mulDivC (rawB j) (oi j) (raw j)))

def effOk (j : Nat) : C :=
  C.or (.eq (raw j) (lit 0)) (.or (.le (raw j) (oi j)) (.mdcFits (rawB j) (oi j) (raw j)))

def mreq (j : Nat) (bps : V) : V :=
  V.ite (.eq (eff j) (lit 0)) (lit 0)
    (.mulDivC (.mulDivC (eff j) (mf j 80) (lit POS_SCALE)) bps (lit BPS_DEN))

def mreqOk (j : Nat) (bps : V) : C :=
  C.or (.eq (eff j) (lit 0))
    (.and (.mdcFits (eff j) (mf j 80) (lit POS_SCALE))
          (.mdcFits (.mulDivC (eff j) (mf j 80) (lit POS_SCALE)) bps (lit BPS_DEN)))

def dust (j : Nat) : V :=
  V.ite (.or (.eq (raw j) (lit 0)) (.or (.le (raw j) (oi j)) (.eq (eff j) (lit 0)))) (lit 0)
    (.add (.mulDiv (.sub (eff j) (lit 1)) (lit 1) (lit 2000000)) (lit 1))

def marg (j : Nat) (bps : V) : V :=
  V.ite (.eq (eff j) (lit 0)) (lit 0)
    (.ite (lt (.add (mreq j bps) (dust j)) (mf j 296)) (mf j 296) (.add (mreq j bps) (dust j)))

def margOk (j : Nat) (bps : V) : C :=
  C.or (.eq (eff j) (lit 0)) (.and (mreqOk j bps) (.noCarry (mreq j bps) (dust j)))

def expM (j : Nat) (bps : V) : V :=
  V.ite (.and (lt (lit 0) (rawB j)) (lt (marg j bps) (mf j 296))) (mf j 296) (marg j bps)

def expMOk (j : Nat) (bps : V) : C :=
  C.and (effOk j) (margOk j bps)

def legC (j : Nat) : List (C × Nat) :=
  ([ (.eq (lf j 88 8) slot, E_STALELEG)
   , (.and (.eq (lf j 2 1) (lit 0)) (.le (lf j 72 8) (lf j 96 8)), E_MARGIN)
   , (.inTrail (mk j) 7, E_STALELEG)
   , (.eq (.kowner (mk j)) prog, E_OWNER)
   , (.eq (.klen (mk j)) (lit MARKET_SIZE), E_ACCDATA)
   , (.eq (.kfld (mk j) 0 4) (lit MARKET_MAGIC), E_MAGIC)
   , (.eq (lf j 2 1) (lit 0), E_MARGIN)
   , (.eq (lf j 56 8) (kSide j), E_STALELEG)
   , (.or (ne (mf j 88) slot) (.eq (lf j 3 1) (lit 1)), E_STALELEG)
   , (expMOk j (mf j 136), E_OVERFLOW)
   , (.eq (lf j 72 8) (expM j (mf j 136)), E_STALELEG)
   , (expMOk j (mf j 128), E_OVERFLOW)
   , (.eq (lf j 80 8) (expM j (mf j 128)), E_STALELEG) ] : List (C × Nat)).map
    fun ce => (wh (live j) ce.1, ce.2)
end Wd

open Wd in
def withdrawOp : H where
  checks :=
    [ (nAccsGe 7, E_KEYS), (nodup 7, E_ALIAS), (.le (lit 9) ixlen, E_IXDATA)
    , (signer 2, E_SIG), (writable 0, E_ACCDATA), (writable 1, E_ACCDATA) ]
    ++ checkDexAcc 0 ++ checkPflAcc 1 ++
    [ (hasKey 1 24 0, E_DEXMM), (hasKey 1 56 2, E_OWNERMM) ]
    ++ checkVaultAndMint 0 4 5 6 ++
    [ (ne (key 3) (key 5), E_ALIAS), (lt (lit 0) amt, E_PARAMS) ]
    ++ legC 0 ++ legC 1 ++ legC 2 ++ legC 3 ++ legC 4 ++ legC 5 ++ legC 6 ++ legC 7 ++
    [ (.le amt cap, E_FUNDS)
    , (noCarry (sub cap amt) locked, E_OVERFLOW)
    , (.le (u64 1 104) (add (sub cap amt) locked), E_MARGIN)
    , (.le amt (u64 0 96), E_OVERFLOW)
    , (.le amt (u64 0 88), E_OVERFLOW) ]
  effs :=
    [ .put 1 88 8 (sub cap amt)
    , .put 0 96 8 (sub (u64 0 96) amt)
    , .put 0 88 8 (sub (u64 0 88) amt) ]
  cpi := some (.eq (lit 0) (lit 0), 6, [5, 4, 3, 5], 10,
    [(0, 1, lit 12), (1, 8, amt), (9, 1, fld 0 6 1)])

/-- Dispatch over the Core C0 anchor slice `{1, 4, 7}`. -/
def coreModel (Wd : World) (ix : Ix) (db : Db) : Except Nat Db :=
  if ix.data.size < 1 then .error E_IXDATA
  else match rd ix.data 0 1 with
    | 1 => run Wd depositOp ix db
    | 4 => run Wd oracleOp ix db
    | 7 => run Wd withdrawOp ix db
    | _ => .error E_INSTR

end Percolator.Core.Impl
