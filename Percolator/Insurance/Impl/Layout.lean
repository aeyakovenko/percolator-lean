import Percolator.Layout
import Percolator.Records

/-!
# Percolator.Insurance.Impl.Layout

Constants, error codes and account byte offsets of `Percolator.InsuranceModule`.
-/

namespace Percolator.InsuranceModule

open LeanSVM
open LeanSVM.Input
open LeanSVM.Math
open LeanSVM.CPI
open Percolator

/-! ### Constants & Error Codes -/

def MAGIC_INS_POOL     : UInt32 := 0x50534E49         -- "INSP"
def MAGIC_INS_RECPT    : UInt32 := 0x52534E49         -- "INSR"
def DEAD_INS_SHARES    : UInt64 := 1_000              -- locked dead shares (anti-inflation, totalShares > 0)
def TAG_INS_POOL       : UInt64 := 0x6C6F6F705F736E69 -- "ins_pool" (8 bytes little-endian)
def TAG_BUF_POOL       : UInt64 := 0x6C6F6F705F667562 -- "buf_pool" (8 bytes little-endian)
def MAX_COOLDOWN_SLOTS : UInt64 := 1_512_000          -- ≈ 7 days at 400ms/slot
def MAX_WITHDRAW_DELAY_SLOTS : UInt64 := MAX_COOLDOWN_SLOTS -- ≈ 7 days at 400ms/slot

def EVT_INS_INIT     : UInt64 := 51
def EVT_INS_DEPOSIT  : UInt64 := 52
def EVT_INS_WITHDRAW : UInt64 := 53
def EVT_INS_CLOSE    : UInt64 := 54
def EVT_INS_REQ_WITHDRAW    : UInt64 := 55
def EVT_INS_CANCEL_WITHDRAW : UInt64 := 56
def EVT_INS_FORFEIT  : UInt64 := 57

namespace IErr
  def progMismatch   : UInt64 := 500
  def dexMismatch    : UInt64 := 501
  def mktMismatch    : UInt64 := 502
  def mintMismatch   : UInt64 := 503
  def poolMismatch   : UInt64 := 504
  def cooldownActive : UInt64 := 505
  def authMismatch   : UInt64 := 506
  def pdaMismatch    : UInt64 := 507
  def poolWipedOut   : UInt64 := 508
  def sharesNonzero  : UInt64 := 509
  def minSharesNotMet : UInt64 := 510
  def withdrawNotRequested  : UInt64 := 511
  def withdrawExceedsRequest : UInt64 := 512
  def withdrawTimerActive   : UInt64 := 513
  def withdrawAlreadyPending : UInt64 := 514
  def minPayoutNotMet : UInt64 := 515
  def sharesWorthSomething : UInt64 := 516
end IErr

/-- The token program of every pool: SPL Token. This one definition refuses Token-2022. -/
abbrev poolTokenProg : LeanSVM.Verify.Pubkey := LeanSVM.Verify.splTokenProgId

/-- Core opcode a pool kind deposits through (`0` ⇒ Op 8 `DepositInsurance`, else Op 24 `DepositBuffer`). -/
def poolDepositOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.depositInsurance else IxOp.depositBuffer
/-- Core opcode a pool kind withdraws through (`0` ⇒ Op 9, else Op 25 `WithdrawBuffer`). -/
def poolWithdrawOp (kind : UInt8) : UInt8 := if kind == 0 then IxOp.withdrawInsurance else IxOp.withdrawBuffer
/-- `Market` offset of the pool's cash bucket (`0` ⇒ `insurance`, else `buffer`). -/
def poolCashOff (kind : UInt8) : UInt64 := if kind == 0 then MktOff.insurance else MktOff.buffer
/-- The same in the record of a market, `Percolator.Rec.Market`. `poolCashOff` goes with the last handler that reads
    a market at the old offsets. -/
def recCashOff (kind : UInt8) : UInt64 :=
  if kind == 0 then Percolator.Rec.Market.insuranceOff else Percolator.Rec.Market.bufferOff

/-! ### Exact Byte Offsets: `InsPool` (168 B) & `InsReceipt` (136 B) -/

namespace InsPoolOff
  def size           : UInt64 := 168
  def magic          : UInt64 := 0   -- u32 ("INSP")
  def bump           : UInt64 := 4   -- u8  (PDA bump for ["ins_pool", mkt.key, cooldownSlots_le])
  def poolKind       : UInt64 := 5   -- u8  (0 = Insurance pool via Core Op 8/9, 1 = Buffer pool via Op 24/25)
  -- bytes 5..7: zero padding
  def cooldownSlots  : UInt64 := 8   -- u64 (anti-JIT withdraw cooldown in slots, 0 = disabled)
  def totalShares    : UInt64 := 16  -- u64 (includes DEAD_INS_SHARES once initialized!)
  def percolatorProg : UInt64 := 24  -- Pubkey (32)
  def dex            : UInt64 := 56  -- Pubkey (32)
  def market         : UInt64 := 88  -- Pubkey (32)
  def quoteMint      : UInt64 := 120 -- Pubkey (32)
  def withdrawDelaySlots : UInt64 := 152 -- u64 (queued-withdraw timer in slots, 0 = instant withdraw)
  def marketId       : UInt64 := 160 -- u64 (Core `marketId` bound at `InitPool`, reincarnation guard)
end InsPoolOff

namespace InsRecOff
  def size              : UInt64 := 136
  def magic             : UInt64 := 0  -- u32 ("INSR")
  -- bytes 4..7: zero padding
  def shares            : UInt64 := 8  -- u64
  def pool              : UInt64 := 16 -- Pubkey (32)
  def owner             : UInt64 := 48 -- Pubkey (32)
  def lastDepositSlot   : UInt64 := 80 -- u64 (exact full-precision deposit slot, zero truncation/wrap)
  def pendingWithdrawShares : UInt64 := 88 -- u64 (shares queued by RequestWithdraw, 0 = none)
  def withdrawUnlockSlot    : UInt64 := 96 -- u64 (slot at which the queued withdrawal unlocks)
  def startSlot             : UInt64 := 104 -- u64 (slot at which the current risk period started)
  def withdrawRequestSlot   : UInt64 := 112 -- u64 (slot of the queued RequestWithdraw, 0 = none)
  def exitCapPayout         : UInt64 := 120 -- u64 (cash NAV value of the queued shares at request time)
  def minShares             : UInt64 := 128 -- u64 (smallest share balance held during the current risk period)
end InsRecOff

end Percolator.InsuranceModule
