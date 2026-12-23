import Percolator.Verify.HandlerExternal
import Percolator.Incentives.Proofs.HistoryStep
import Percolator.Incentives.Proofs.Init
import Percolator.Incentives.Proofs.SubmitWorks
import Percolator.Incentives.Proofs.CloseAppliedWorks
import Percolator.Incentives.Proofs.CloseCheckpointWorks
import Percolator.Incentives.Proofs.VetoRateWorks
import Percolator.Incentives.Proofs.VetoWeightEffect
import Percolator.Incentives.Proofs.VetoAddEffect
import Percolator.Incentives.Proofs.Claim
import Percolator.Incentives.Proofs.Payer

/-!
# Percolator.Incentives.Proofs.CoreRely

The Incentives ops leave Core's accounts and the vault alone: all fourteen of them, the six that create a record and
the one that calls the token program included.
-/
set_option autoImplicit false

namespace Percolator.Incentives.CoreRelyProof

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.Promise6ProgRg Percolator.Verify.TypedChainComposition
open Percolator.Verify.HandlerExternal

variable {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {pid : Pubkey}

/-! ### The ops that create no record -/

theorem init_changed (d : Init) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, cfg, -⟩ := init_onlyIf d h
  have effect := init_effect d h
  refine ⟨[d.cfg.key], effect.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data h _ _ cfg.2.1 effect.1

theorem submit_changed (d : Submit) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, matching, ready, -⟩ := submit_onlyIf d h
  obtain ⟨-, -, poolData, -, -, -, -, -, -, -, -, -, chkData, only⟩ := submit_scores d h
  refine ⟨[d.pool.key, d.chk.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data h _ _ matching.2.1.2.1 poolData
  · exact kept_data h _ _ ready.1.2.1 chkData

theorem closeCheckpoint_changed (d : CloseCheckpoint) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, chk, -⟩ := closeCheckpoint_onlyIf d h
  obtain ⟨closed, sum, same, only⟩ := closeCheckpoint_effect d h
  refine ⟨[d.chk.key, d.owner.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_closed _ _ chk.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos chk) same

theorem closeApplied_changed (d : CloseApplied) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, record, -⟩ := closeApplied_onlyIf d h
  obtain ⟨closed, sum, same, only⟩ := closeApplied_effect d h
  refine ⟨[d.applied.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_closed _ _ record.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos record) same

theorem vetoRate_changed (d : VetoRate) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, -⟩ := vetoRate_onlyIf d h
  obtain ⟨-, data, only⟩ := vetoRate_effect d h
  refine ⟨[d.cfg.key], only, fun k member => ?_⟩
  obtain rfl := List.mem_singleton.mp member
  exact kept_data h _ _ vetoed.2.1.2.1 data

theorem vetoWeight_changed (d : VetoWeight) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, pending, -⟩ := vetoWeight_onlyIf d h
  obtain ⟨-, -, -, cfgData, targetData, only⟩ := vetoWeight_effect d h
  refine ⟨[d.cfg.key, d.target.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_data h _ _ vetoed.2.1.2.1 cfgData
  · exact kept_data h _ _ pending.2.1.2.1 targetData

theorem vetoAdd_changed (d : VetoAdd) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, vetoed, pending, -⟩ := vetoAdd_onlyIf d h
  obtain ⟨closed, sum, same, -, -, -, cfgData, only⟩ := vetoAdd_effect d h
  refine ⟨[d.cfg.key, d.target.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data h _ _ vetoed.2.1.2.1 cfgData
  · exact kept_closed _ _ pending.2.1.2.1 closed
  · exact kept_gain h _ _ sum (lamports_pos pending.2.1) same

theorem claim_changed (d : Claim) (live : ExistingFunded d.c d.metas) (h : d.ok) :
    Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, pool, chk, -, -, -, -, -, -, -, -, unclaimed, -, -, -, -, -, -, mintWritable,
    destWritable, -⟩ := claim_onlyIf d h
  obtain ⟨chkAfter, chkData, -, -, poolData, -, only⟩ := claim_effect d h
  -- the mint and the destination are there, so they hold lamports
  have funded : ∀ k, metaIsWritable d.metas k = true → (d.c.acctOrEmpty k).owner = splTokenProgId →
      (d.c.acctOrEmpty k).lamports ≠ 0 := by
    intro k writable owner
    cases get : d.c.accts k with
    | none =>
      simp only [Chain.acctOrEmpty, get] at owner
      exact absurd owner (by decide)
    | some a =>
      simpa only [Chain.acctOrEmpty, get, Option.getD_some] using live k writable a get
  -- a refused `MintTo` leaves everything as it was, the checkpoint unclaimed
  have ready : d.TokensReady := by
    refine Classical.byContradiction fun not => ?_
    have same : d.chk.after = d.chk.before :=
      congrArg (fun db : Chain => d.chk.read (db.acctOrEmpty d.chk.key).data) (claim_tokenRefusal d not)
    have marked := congrArg (·.hasClaimed) (chkAfter.symm.trans same)
    exact absurd (marked.trans unclaimed) (by decide : (1 : UInt8) ≠ 0)
  have minted : Minted d.c d.after d.mint.key d.dest.key d.auth.key (UInt64.ofNat d.payout) := by
    have mintThere := funded d.mint.key mintWritable ready.1
    have destThere := funded d.dest.key destWritable ready.2.2.2.2.2.1
    exact claim_tokens_holds d mintThere destThere h
  have mintLive := funded d.mint.key mintWritable ready.1
  have destLive := funded d.dest.key destWritable ready.2.2.2.2.2.1
  refine ⟨[d.pool.key, d.chk.key, d.mint.key, d.dest.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact kept_data h _ _ pool.2.1 poolData
  · exact kept_data h _ _ chk.2.1 chkData
  · obtain ⟨owner, size, -, -⟩ := minted.mintBytes
    refine kept_token h _ _ ready.1 mintLive (owner.trans ready.1) minted.lamports.2 fun token => ?_
    exact absurd (token.2.1.symm.trans minted.mintAccount.2) (by decide)
  · obtain ⟨owner, size, -, bytes⟩ := minted.destinationBytes
    have spl := ready.2.2.2.2.2.1
    refine kept_token h _ _ spl destLive (owner.trans spl) minted.lamports.1 fun token => ?_
    have key : ∀ off, off + 32 ≤ 64 →
        byteArrayReadPubkey d.dest.new.data off = byteArrayReadPubkey d.dest.old.data off := fun off le =>
      LeanSVM.Verify.MemBytes.byteArrayReadPubkey_congr fun i small => bytes _ (.inl (by omega))
    have word : ∀ off, 72 ≤ off → byteArrayReadU32 d.dest.new.data off = byteArrayReadU32 d.dest.old.data off :=
      fun off le => LeanSVM.Verify.MemBytes.byteArrayReadU32_congr fun i _ => bytes _ (.inr (by omega))
    refine ⟨⟨owner.trans token.1, size.trans token.2.1, (bytes 108 (.inr (by decide))).trans token.2.2⟩,
      key 0 (by decide), key 32 (by decide), word 72 (by decide), word 129 (by decide), ?_⟩
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq minted.arrived.symm)

/-! ### The ops that create a record -/

theorem openPool_changed (d : OpenPool) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨new, -, -, -, -, -, -, -, -, paid, only⟩ := openPool_effect d h
  refine ⟨[d.pool.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid (openPool_wallet d h)

theorem addFirst_changed (d : AddFirst) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, record, -⟩ := addFirst_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ := addFirst_effect d h
  refine ⟨[d.cfg.key, d.target.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data h _ _ record.2.1 data
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid (addFirst_wallet d h)

theorem addTarget_changed (d : AddTarget) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := addTarget_onlyIf d h
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, -, -, -, -, data, paid, only⟩ := addTarget_effect d h
  refine ⟨[d.cfg.key, d.payer.key, d.target.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data h _ _ record.2.1 data
  · exact kept_paid _ _ paid (addTarget_wallet d h)
  · exact kept_new _ _ new

theorem openCheckpoint_changed (d : OpenCheckpoint) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨new, -, -, -, -, -, -, -, -, -, -, paid, only⟩ := openCheckpoint_effect d h
  refine ⟨[d.chk.key, d.owner.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid (openCheckpoint_wallet d h)

theorem applyRate_changed (d : ApplyRate) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -⟩ := applyRate_onlyIf d h
  obtain ⟨new, -⟩ := applyRate_marks d h
  obtain ⟨-, -, -, -, data, paid, only⟩ := applyRate_rate d h
  refine ⟨[d.cfg.key, d.applied.key, d.payer.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact kept_data h _ _ record.2.1 data
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid (applyRate_wallet d h)

theorem applyWeight_changed (d : ApplyWeight) (h : d.ok) : Changed d.pid d.c d.committed := by
  obtain ⟨-, -, -, -, -, -, -, -, record, -, -, -, -, -, -, -, -, -, -, -, target, -⟩ := applyWeight_onlyIf d h
  obtain ⟨new, -⟩ := applyWeight_marks d h
  obtain ⟨-, -, -, -, -, -, cfgData, targetData, paid, only⟩ := applyWeight_weight d h
  refine ⟨[d.cfg.key, d.applied.key, d.payer.key, d.target.key], only, fun k member => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact kept_data h _ _ record.2.1 cfgData
  · exact kept_new _ _ new
  · exact kept_paid _ _ paid (applyWeight_wallet d h)
  · exact kept_data h _ _ target.2.1 targetData

/-- **An instruction of the module keeps what Core relies on**, whatever its op. -/
theorem coreRely_incentives {w : TypedWorld} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (ids : ProgramIds w.progId pid) (policy : CpiPolicyNested pid hCpi) (bounds : AgaveTxBounds c ms sg ix)
    (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.Incentives.entry ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun post run => ?_
  refine coreRely_of_changed ids.coreNotThis ids.coreNotSystem ids.coreNotToken ids.thisNotToken live ?_
  rw [entry_rows] at run
  have ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) c ms sg ix pid
      (commitIx c ms sg post) post.cpiCalls :=
    ⟨serializeTxWithCpi c ms sg ix pid hCpi, post, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked_nil,
      run, rfl, rfl⟩
  obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
  have go : ∀ (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit), byteArrayRead ix 0 = op →
      RanCalling (CheckedDispatch.exactly n one refused) c ms sg ix pid (commitIx c ms sg post) post.cpiCalls →
      n < 2 ^ 64 → (∀ d : Attempt entry op n, d.c = c → d.metas = ms → d.ok → Changed d.pid d.c d.committed) →
      Changed pid c (commitIx c ms sg post) := by
    intro op n one byte exact small holds
    obtain ⟨count, -⟩ := RanCalling.exactly bounds exact small
    let d : Attempt entry op n :=
      { c := c, pid := pid, sg := sg, ix := ix, metas := ms, cpi := hCpi,
        linked := (serializeTxWithCpi c ms sg ix pid hCpi).linkedCalleeProgs,
        returns := (serializeTxWithCpi c ms sg ix pid hCpi).cpiReturnDataHandler,
        enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩, policy := policy,
        unlinked := unlinked_nil }
    have run' : entry ACC_MEM_LO d.start = .ok () post := by
      exact (congrFun (congrFun entry_rows ACC_MEM_LO) d.start).trans run
    have after : d.committed = commitIx c ms sg post := by
      show (match entry ACC_MEM_LO d.start with
        | .ok _ post => commitIx d.c d.metas d.sg post
        | .err _ _ => d.c) = _
      rw [run']
    have := holds d rfl rfl ⟨post, run'⟩
    rwa [after] at this
  simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
    ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact go 0 _ _ h done (by decide) fun d _ _ => init_changed d
  · exact go 1 _ _ h done (by decide) fun d _ _ => openPool_changed d
  · exact go 2 _ _ h done (by decide) fun d _ _ => submit_changed d
  · exact go 3 _ _ h done (by decide) fun d same metas => claim_changed d (by rw [same, metas]; exact live)
  · exact go 4 _ _ h done (by decide) fun d _ _ => applyRate_changed d
  · exact go 5 _ _ h done (by decide) fun d _ _ => addFirst_changed d
  · exact go 6 _ _ h done (by decide) fun d _ _ => closeCheckpoint_changed d
  · exact go 7 _ _ h done (by decide) fun d _ _ => closeApplied_changed d
  · exact go 8 _ _ h done (by decide) fun d _ _ => vetoRate_changed d
  · exact go 9 _ _ h done (by decide) fun d _ _ => addTarget_changed d
  · exact go 10 _ _ h done (by decide) fun d _ _ => vetoWeight_changed d
  · exact go 11 _ _ h done (by decide) fun d _ _ => vetoAdd_changed d
  · exact go 12 _ _ h done (by decide) fun d _ _ => applyWeight_changed d
  · exact go 13 _ _ h done (by decide) fun d _ _ => openCheckpoint_changed d

end Percolator.Incentives.CoreRelyProof

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Incentives.CoreRelyProof."
