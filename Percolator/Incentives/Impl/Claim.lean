import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DslPubkeyQuery
import LeanSVM.Verify.SignedHandlerForm
import LeanSVM.Verify.DispatchRows
import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.TokenWords
import Percolator.Incentives.Impl.Errors

/-!
# Percolator.Incentives.Impl.Claim

Not yet part of the deployed program: the Incentives module still runs the old handlers.

Op 3 (`ClaimEpoch`) as one declared handler. Accounts `cfg, pool (W), chk (W), owner (S), mint (W), dest (W), auth,
token`, data `[3]`. It marks the checkpoint claimed, adds the payout to the pool, and mints the payout into `dest`,
signed by the mint authority `["incm", cfg]`.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslMultiWrite
open LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslGenericEntry


accounts ClaimAcc := cfg, pool, chk, owner, mint, dest, auth, token

/-- The mint authority: the one address of the seeds "incm" and the config's key. -/
def mintAuthority : PdaCheck (Fin 8) where
  tag     := 0x6D636E69
  seed1   := .account 0
  account := 6

structure ClaimView where
  genesis : UInt64
  len : UInt64
  terminal : UInt64
  epoch : UInt64
  cap : UInt64
  total : UInt64
  minted : UInt64
  score : UInt64

structure ClaimOut where
  payout : UInt64
  minted : UInt64

def mintTo : BoundCpiSpecExt (Fin 8) ClaimView ClaimOut :=
  .unsigned (.const splTokenProgId) 7 256 16
    (fun _ _ out => IxBytes.u8 7 (IxBytes.u64 out.payout IxBytes.nil))
    (fun _ _ _ => BoundEntries.cons 4 true false (BoundEntries.cons 5 true false
      (BoundEntries.cons 6 false true BoundEntries.nil)))

open ClaimAcc in
@[inline] def claim (_ : UInt64) : VerifiedHandlerN 2 (Fin ClaimAcc.count) 1 ClaimView ClaimOut where
  targets := fun i => if i = 0 then pool else chk
  specs := [(owner, { signer := true }), (cfg, IncentiveConfig.account {}), (pool,
    EpochPool.account { writable := true }),
    (chk, ReceiptCheckpoint.account { writable := true }), (mint, { writable := true }), (dest, { writable := true })]
  distinct := [(pool, chk)]
  errAlias := Err.invalidAccountData
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check (← same (EpochPool.q.cfg pool) (.account cfg)) notOwner
    check (← same (ReceiptCheckpoint.q.cfg chk) (.account cfg)) notOwner
    check (← same (EpochPool.q.target pool) (ReceiptCheckpoint.q.target chk)) notOwner
    check (← same (ReceiptCheckpoint.q.owner chk) (.account owner)) notOwner
    check ((← ReceiptCheckpoint.q.lastEpoch chk) == (← EpochPool.q.epoch pool)) refused
    check ((← ReceiptCheckpoint.q.hasClaimed chk) == 0) refused
    check ((← ReceiptCheckpoint.q.epochScore chk) != 0) refused
    check (← same (IncentiveConfig.q.mint cfg) (.account mint)) notOwner
    return ⟨← IncentiveConfig.q.genesisSlot cfg, ← IncentiveConfig.q.epochLenSlots cfg,
      ← IncentiveConfig.q.terminalEpochMint cfg,
      ← EpochPool.q.epoch pool, ← EpochPool.q.epochMintCap pool, ← EpochPool.q.totalScore pool,
      ← EpochPool.q.totalMinted pool,
      ← ReceiptCheckpoint.q.epochScore chk⟩
  compute := fun v slot => do
    let span ← Scalar.mulDiv v.epoch v.len 1
    let start ← Scalar.add v.genesis span
    let end_ ← Scalar.add start v.len
    let open_ ← Scalar.add end_ (v.len >>> 1)
    Scalar.require (open_ <= slot) refused
    Scalar.require (v.cap != 0 && v.cap <= v.terminal) refused
    let payout ← Scalar.mulDiv v.score v.cap v.total
    let minted ← Scalar.add v.minted payout
    Scalar.require (minted <= v.cap) refused
    return ⟨payout, minted⟩
  fields := fun i _ _ out =>
    if i = 0 then EpochPool.set [.totalMinted out.minted] else ReceiptCheckpoint.set [.header 1 0 0]
  event := fun v slot out => ⟨3, v.epoch, slot, out.payout, 0⟩

def claimSigned (input : Ptr) : SolanaM Unit :=
  unroll_entry (Handler.signedEntry mintAuthority claim mintTo (input := input))

def claimEntry (input : Ptr) : SolanaM Unit := CheckedDispatch.exactly 8 claimSigned Err.invalidArgument input

end Percolator.Incentives
