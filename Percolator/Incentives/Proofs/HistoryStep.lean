import LeanSVM.Verify.PromiseHistory
import LeanSVM.Verify.PromiseHandler
import Percolator.Incentives.Impl.Dispatch
import Percolator.Incentives.Audit.AddFirst
import Percolator.Incentives.Audit.AddTarget
import Percolator.Incentives.Audit.ApplyRate
import Percolator.Incentives.Audit.ApplyWeight
import Percolator.Incentives.Audit.Claim
import Percolator.Incentives.Audit.CloseApplied
import Percolator.Incentives.Audit.CloseCheckpoint
import Percolator.Incentives.Audit.Init
import Percolator.Incentives.Audit.OpenCheckpoint
import Percolator.Incentives.Audit.OpenPool
import Percolator.Incentives.Audit.Submit
import Percolator.Incentives.Audit.Veto

/-!
# Percolator.Incentives.Proofs.HistoryStep

An instruction of the program in a history is one successful call of one of the fourteen ops.
-/
set_option autoImplicit false

namespace Percolator.Incentives

open LeanSVM LeanSVM.Verify

/-- To show `P` for an instruction that the program runs with the accounts `ms`, show it for each op. -/
theorem ours_cases_at {P : Chain → Chain → Prop} {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} (program : dep.entrypoint = entry)
    (step : EntryStep dep c (.ours ms sg ix calls) c')
    (init : ∀ d : Init, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (openPool : ∀ d : OpenPool, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (submit : ∀ d : Submit, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (claim : ∀ d : Claim, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (applyRate : ∀ d : ApplyRate, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (addFirst : ∀ d : AddFirst, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (closeCheckpoint : ∀ d : CloseCheckpoint, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (closeApplied : ∀ d : CloseApplied, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoRate : ∀ d : VetoRate, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (addTarget : ∀ d : AddTarget, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoWeight : ∀ d : VetoWeight, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoAdd : ∀ d : VetoAdd, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (applyWeight : ∀ d : ApplyWeight, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
    (openCheckpoint : ∀ d : OpenCheckpoint, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c d.committed)
        : P c c' := by
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy _ bounds unlinked run recorded =>
    rw [program] at run
    have ran : RanCalling (CheckedDispatch.dispatchRows rows Err.invalidInstructionData) c ms sg ix dep.progId
        (commitIx c ms sg post) calls :=
      ⟨{ serializeTxWithCpi c ms sg ix dep.progId cpi with
          linkedCalleeProgs := linked, cpiReturnDataHandler := returns }, post,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, policy, unlinked, run, rfl, recorded⟩
    obtain ⟨long, handler, member, done⟩ := RanCalling.row bounds ran (by decide)
    have go : ∀ (op : UInt8) (n : Nat) (one : Ptr → SolanaM Unit), byteArrayRead ix 0 = op →
        RanCalling (CheckedDispatch.exactly n one refused) c ms sg ix dep.progId (commitIx c ms sg post) calls →
        n < 2 ^ 64 → (∀ d : Attempt entry op n, d.metas = ms → d.ix = ix → d.pid = dep.progId → d.ok → P d.c
            d.committed) →
        P c (commitIx c ms sg post) := by
      intro op n one byte exact small holds
      obtain ⟨count, -⟩ := RanCalling.exactly bounds exact small
      let d : Attempt entry op n :=
        { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked,
          returns := returns, enough := Nat.le_of_eq count.symm, fits := bounds, opcode := ⟨long, byte⟩,
          policy := policy, unlinked := unlinked }
      have ok : d.ok := ⟨post, run⟩
      have after : d.committed = commitIx c ms sg post := by
        show (match entry ACC_MEM_LO d.start with
          | .ok _ post => commitIx d.c d.metas d.sg post
          | .err _ _ => d.c) = _
        rw [show entry ACC_MEM_LO d.start = .ok () post from run]
      have := holds d rfl rfl rfl ok
      rwa [after] at this
    simp only [rows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact go 0 _ _ h done (by decide) init
    · exact go 1 _ _ h done (by decide) openPool
    · exact go 2 _ _ h done (by decide) submit
    · exact go 3 _ _ h done (by decide) claim
    · exact go 4 _ _ h done (by decide) applyRate
    · exact go 5 _ _ h done (by decide) addFirst
    · exact go 6 _ _ h done (by decide) closeCheckpoint
    · exact go 7 _ _ h done (by decide) closeApplied
    · exact go 8 _ _ h done (by decide) vetoRate
    · exact go 9 _ _ h done (by decide) addTarget
    · exact go 10 _ _ h done (by decide) vetoWeight
    · exact go 11 _ _ h done (by decide) vetoAdd
    · exact go 12 _ _ h done (by decide) applyWeight
    · exact go 13 _ _ h done (by decide) openCheckpoint

/-- To show `P` for every instruction that the program runs, show it for each op. -/
theorem ours_cases {P : Chain → Chain → Prop} {dep : Deployment} {c c' : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} (program : dep.entrypoint = entry)
    (step : EntryStep dep c (.ours ms sg ix calls) c')
    (init : ∀ d : Init, d.pid = dep.progId → d.ok → P d.c d.committed)
    (openPool : ∀ d : OpenPool, d.pid = dep.progId → d.ok → P d.c d.committed)
    (submit : ∀ d : Submit, d.pid = dep.progId → d.ok → P d.c d.committed)
    (claim : ∀ d : Claim, d.pid = dep.progId → d.ok → P d.c d.committed)
    (applyRate : ∀ d : ApplyRate, d.pid = dep.progId → d.ok → P d.c d.committed)
    (addFirst : ∀ d : AddFirst, d.pid = dep.progId → d.ok → P d.c d.committed)
    (closeCheckpoint : ∀ d : CloseCheckpoint, d.pid = dep.progId → d.ok → P d.c d.committed)
    (closeApplied : ∀ d : CloseApplied, d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoRate : ∀ d : VetoRate, d.pid = dep.progId → d.ok → P d.c d.committed)
    (addTarget : ∀ d : AddTarget, d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoWeight : ∀ d : VetoWeight, d.pid = dep.progId → d.ok → P d.c d.committed)
    (vetoAdd : ∀ d : VetoAdd, d.pid = dep.progId → d.ok → P d.c d.committed)
    (applyWeight : ∀ d : ApplyWeight, d.pid = dep.progId → d.ok → P d.c d.committed)
    (openCheckpoint : ∀ d : OpenCheckpoint, d.pid = dep.progId → d.ok → P d.c d.committed) : P c c' :=
  ours_cases_at program step
    (fun d _ _ => init d) (fun d _ _ => openPool d) (fun d _ _ => submit d) (fun d _ _ => claim d)
    (fun d _ _ => applyRate d) (fun d _ _ => addFirst d) (fun d _ _ => closeCheckpoint d) (fun d _ _ => closeApplied d)
    (fun d _ _ => vetoRate d) (fun d _ _ => addTarget d) (fun d _ _ => vetoWeight d) (fun d _ _ => vetoAdd d)
    (fun d _ _ => applyWeight d) (fun d _ _ => openCheckpoint d)

end Percolator.Incentives
