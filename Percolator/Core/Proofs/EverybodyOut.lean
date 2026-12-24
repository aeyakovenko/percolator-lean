import Percolator.Core.Audit.Never
import Percolator.Core.Audit.WithdrawCollateral
import Percolator.Core.Audit.InitDex
import Percolator.Core.Proofs.HistoryOps
import Percolator.Core.Proofs.WithdrawMoney
import Percolator.Core.Proofs.WithdrawSane

/-! # Everybody can take their money out at the same time

`WorksWithoutPositions` says that one owner can take their free money out. The goal: all of them can, one after the
other in the same slot, in any order, and the last one is still paid in full.

Issue #428. Close the five `sorry`s. Allowed axioms: propext, Classical.choice, Quot.sound. No native_decide, no
bv_decide. -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.EverybodyOut
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.Never (vaultOf)

/-! ### Words -/

/-- The free money of a portfolio. -/
def free (c : Chain) (p : Pubkey) : Nat := (portfolioAt c p).capital.toNat
/-- No position is open. An unpaid gain of a closed one may be left; it stays booked. -/
def NoOpenPosition (c : Chain) (p : Pubkey) : Prop := ∀ l ∈ positions c p, l.side = SIDE_FLAT

/-- Portfolios, each with the token account that its owner names for the money. -/
abbrev Leavers := List (Pubkey × Pubkey)
/-- Those who have free money. The program refuses to pay out 0. -/
def asking (c : Chain) (leavers : Leavers) : Leavers := leavers.filter fun l => decide (free c l.1 ≠ 0)
/-- What all of them together have sent to the account `k`. -/
def paidTo (c : Chain) (leavers : Leavers) (k : Pubkey) : Nat :=
  ((leavers.filter fun l => decide (l.2 = k)).map fun l => free c l.1).sum

/-- One successful withdrawal after the other, in one slot, each the only instruction of its transaction: for each
portfolio of the list its owner, and nobody else, signs for all of its free money, to the account next to it. -/
inductive Leave (pid dex : Pubkey) : Chain → Leavers → Chain → Prop where
  | done (c : Chain) : Leave pid dex c [] c
  | step {p to : Pubkey} {rest : Leavers} {c' : Chain} (d : Withdraw.Call) (mine : d.pid = pid) (here : d.dex.key = dex)
      (whose : d.pfl.key = p) (into : d.dest.key = to) (signs : d.sg = [(portfolioAt d.c p).owner])
      (all : d.amount = (portfolioAt d.c p).capital) (ok : d.ok) (more : Leave pid dex d.after rest c') :
      Leave pid dex d.c ((p, to) :: rest) c'

/-- ASSUMED of the token of the DEX, as it is on Solana: the mint is a mint with the decimals that the DEX noted when
it was made, the vault is no program, and no account is larger than Solana allows. -/
structure TokenInOrder (c : Chain) (dex : Pubkey) : Prop where
  mint : let m := c.acctOrEmpty (dexAt c dex).quoteMint
    m.owner = splTokenProgId ∧ m.data.size = 82 ∧ byteArrayRead m.data 45 = 1 ∧
    byteArrayRead m.data 44 = (dexAt c dex).decimals
  vault : (c.acctOrEmpty (vaultOf c dex)).executable = false
  sizes : ∀ k, (c.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH

/-- The account `to` can receive the money of the portfolio `p`: a token account of the DEX's mint that is not frozen,
not the vault and no wrapped SOL account. It need not belong to the owner, and several owners can name the same one.
The withdrawal names seven accounts, and they must differ.
WARNING: so a withdrawal is always refused for a portfolio whose owner is the key of the mint itself. -/
structure CanReceive (c : Chain) (dex p to : Pubkey) : Prop where
  token : (c.acctOrEmpty to).isInitSplTokenV1 ∧ (c.acctOrEmpty to).splMint = (dexAt c dex).quoteMint ∧
    (c.acctOrEmpty to).splIsNative = 0
  lives : (c.acctOrEmpty to).lamports ≠ 0 ∧ (c.acctOrEmpty to).executable = false
  differ : [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vaultOf c dex, splTokenProgId].Nodup

/-! ### The goal -/

/-- **Everybody can take their money out at the same time.** Whatever anybody did before: take any portfolios of one
DEX without an open position, in any order. If each owner signs one withdrawal of all their free money, every one of
them succeeds, also the last. Each account gets exactly the free money of those who named it, the vault pays exactly
that, no free and no locked money is left in these portfolios, and no other account changes.
Who has no free money needs no call, and nothing is asked of the account that they name.
ASSUMED: only the program signs for the vault; `TokenInOrder`; `CanReceive`; and each account has room for the sum that
it gets. (On Solana it always has: all tokens of a mint together are a 64 bit number.)
WARNING: if the DEX was made with `allowFreeze`, the issuer of the token can freeze the vault, and then nobody is paid.
The histories of `Reached` have no freezing. -/
def EverybodyCanLeave : Prop := ∀ (dep : Deployment) (c : Chain) (dex : Pubkey) (leavers : Leavers),
  Reached Percolator.Core.program dep c → DexOf c dep.progId dex → OnlyItSigns dep (vaultOf c dex) →
  TokenInOrder c dex → (leavers.map (·.1)).Nodup →
  (∀ l ∈ leavers, PortfolioOf c dep.progId dex l.1 ∧ NoOpenPosition c l.1) →
  (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧ tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
  ∃ c', Leave dep.progId dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
    tokens c' (vaultOf c dex) + (leavers.map fun l => free c l.1).sum = tokens c (vaultOf c dex) ∧
    (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
    ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vaultOf c dex →
      c'.acctOrEmpty k = c.acctOrEmpty k

/-! ### Step 1: the vault is at the address that the DEX can sign for -/

private theorem dexOf_congr {c c' : Chain} {pid dex : Pubkey}
    (owner : (c'.acctOrEmpty dex).owner = (c.acctOrEmpty dex).owner)
    (data : (c'.acctOrEmpty dex).data = (c.acctOrEmpty dex).data) :
    (DexOf c' pid dex ↔ DexOf c pid dex) ∧ Never.vaultOf c' dex = Never.vaultOf c dex ∧
      (dexAt c' dex).vaultBump = (dexAt c dex).vaultBump := by
  simp_all only [DexOf, vaultOf, dexAt, and_self]

private theorem initDex_no_other_dex (d : Audit.InitDex.Call) (ok : d.ok) {x : Pubkey}
    (is : DexOf d.committed d.pid x) (ne : x ≠ d.dex.key) : DexOf d.c d.pid x := by
  have h_vsize : (d.committed.acctOrEmpty d.vault.key).data.size = 165 :=
    by
    have h_use :=
      congrArg (Option.map (fun a : ChainAcct => a.data.size)) (InitDex.vaultIsNew d ok).1.there
    simp_all only [DexOf, Chain.acctOrEmpty, ne_eq, Option.map_some, Option.map_eq_some_iff]
    obtain ⟨left, right⟩ := is
    obtain ⟨w, h⟩ := h_use
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right_1⟩ := h
    simp_all only
    rfl
  have h_payer :
    d.committed.acctOrEmpty d.payer.key =
      { d.c.acctOrEmpty d.payer.key with
        lamports := (d.committed.acctOrEmpty d.payer.key).lamports } :=
    by
    have h_use := (InitDex.vaultIsNew d ok).1.payerKept
    exact h_use
  have h_other :
    ∀ k,
      k ∉ [d.dex.key, d.payer.key, d.vault.key] → d.committed.acctOrEmpty k = d.c.acctOrEmpty k :=
    by
    intro k
    intro _
    have h_use := (InitDex.nothingElse d ok).1
    rename_i a
    simp_all only [DexOf, ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := a
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    apply h_use
    simp_all only [List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true]
  have h_use := (by decide : (165 : Nat) ≠ Rec.Dex.size.toNat)
  by_cases h_case_9 : x = d.vault.key
  · by_cases h_case_10 : x = d.payer.key
    · subst h_case_9
      (grind [DexOf])
    · subst h_case_9
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, ne_eq, DexOf,
        not_false_eq_true, false_and, and_false]
  · by_cases h_case_10 : x = d.payer.key
    · subst h_case_10
      (grind [DexOf])
    ·
      simp_all only [DexOf, List.mem_cons, List.not_mem_nil, or_self, not_false_eq_true, ne_eq,
        or_false, not_or, and_imp, and_self]

private theorem initDex_call_vault_address (d : Audit.InitDex.Call) (ok : d.ok) (dex : Pubkey)
    (is : DexOf d.committed d.pid dex) (was : ¬ DexOf d.c d.pid dex) :
    CanonicalBump (InitDex.vaultSeeds dex) d.pid (vaultOf d.committed dex) (dexAt d.committed dex).vaultBump := by
  have h_eq : dex = d.dex.key := by
    have h_lem := @initDex_no_other_dex
    simp_all only [ne_eq]
    (grind [initDex_no_other_dex, Never.vaultOf])
  have h_bump :
    CanonicalBump (InitDex.vaultSeeds d.dex.key) d.pid d.vault.key d.dex.after.vaultBump ∧
      d.dex.after.vaultPda = d.vault.key :=
    by
    have h_use := (InitDex.dexAsAsked d ok).2.2
    subst h_eq
    simp_all only
    obtain ⟨w, h⟩ := h_use
    obtain ⟨left, right⟩ := h
    simp_all only [and_self]
  have h_surv : d.after.acctOrEmpty d.dex.key = d.committed.acctOrEmpty d.dex.key :=
    by
    have h_use := d.after_survivor ok (InitDex.dexAsAsked d ok).2.1.1
    subst h_eq
    simp_all only [Fin.val_zero]
    obtain ⟨left, right⟩ := h_bump
    exact h_use
  have h_view1 : dexAt d.after d.dex.key = d.dex.after :=
    by
    have h_use := (rfl : dexAt d.after d.dex.key = d.dex.after)
    subst h_eq
    simp_all only
    obtain ⟨left, right⟩ := h_bump
    rfl
  have h_view2 : dexAt d.committed d.dex.key = dexAt d.after d.dex.key :=
    by
    subst h_eq
    simp_all only [dexAt]
  subst h_eq
  simp_all only [vaultOf]

private theorem attempt_committed_eq {entry : Ptr → SolanaM Unit} {op : UInt8} {n m : Nat}
    (d : Attempt entry op n) (h : m ≤ d.metas.length) :
    ({ d with enough := h } : Attempt entry op m).committed = d.committed := by
  have h_use := (rfl : ({ d with enough := h } : Attempt entry op m).committed = d.committed)
  simp_all only
  rfl

private theorem initDex_call_of_attempt (d : Attempt Percolator.Core.program IxOp.initDex 0) (ok : d.ok) :
    ∃ d' : Audit.InitDex.Call, d'.ok ∧ d'.c = d.c ∧ d'.pid = d.pid ∧ d'.committed = d.committed := by
  have h_lem := @attempt_committed_eq
  (refine ⟨{ d with enough := Nat.le_of_eq (InitDex.exact_count d ok).symm }, ?_⟩)
  simp_all only [and_self, and_true]
  exact ok

private theorem canonical_bump_congr {pid dex : Pubkey} {c c' : Chain} (eq : c' = c)
    (h : CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf c dex) (dexAt c dex).vaultBump) :
    CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf c' dex) (dexAt c' dex).vaultBump := by
  set_option tactic.hygienic false in cases h_case_2 : eq
  subst h_case_2
  simp_all only

private theorem pid_congr {pid pid' dex : Pubkey} {c : Chain} (eq : pid' = pid)
    (h : CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf c dex) (dexAt c dex).vaultBump) :
    CanonicalBump (InitDex.vaultSeeds dex) pid' (vaultOf c dex) (dexAt c dex).vaultBump := by
  set_option tactic.hygienic false in cases h_case_5 : eq
  subst h_case_5
  simp_all only

private theorem initDex_attempt_vault_address (d : Attempt Percolator.Core.program IxOp.initDex 0) (ok : d.ok)
    (dex : Pubkey) (is : DexOf d.committed d.pid dex) (was : ¬ DexOf d.c d.pid dex) :
    CanonicalBump (InitDex.vaultSeeds dex) d.pid (vaultOf d.committed dex) (dexAt d.committed dex).vaultBump := by
  have h_use :=
    canonical_bump_congr
      (attempt_committed_eq d (Nat.le_of_eq (InitDex.exact_count d ok).symm)).symm
      (initDex_call_vault_address { d with enough := Nat.le_of_eq (InitDex.exact_count d ok).symm }
        ok dex (attempt_committed_eq d (Nat.le_of_eq (InitDex.exact_count d ok).symm) ▸ is) was)
  simp_all only

private theorem initDex_vault_address {dep : Deployment} {c c' : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {data : ByteArray} {calls : List CpiCall} (reached : Reached Percolator.Core.program dep c)
    (byte : byteArrayRead data 0 = IxOp.initDex) (step : EntryStep dep c (.ours metas sg data calls) c')
    (dex : Pubkey) (is : DexOf c' dep.progId dex) (was : ¬ DexOf c dep.progId dex) :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c' dex) (dexAt c' dex).vaultBump := by
  have h_each :
    ∀ d : Attempt Percolator.Core.program IxOp.initDex 0,
      d.ok →
        d.pid = dep.progId →
          d.c = c →
            ¬DexOf d.c dep.progId dex →
              DexOf d.committed dep.progId dex →
                CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf d.committed dex)
                  (dexAt d.committed dex).vaultBump :=
    by
    intro d
    intro _
    intro _
    intro _
    intro _
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.initDex 0) (ok : d.ok)
          (hp : d.pid = dep.progId) (hc : d.c = c) (hw : ¬DexOf d.c dep.progId dex)
          (hi : DexOf d.committed dep.progId dex) =>
        hp ▸ initDex_attempt_vault_address d ok dex (hp ▸ hi) (hp ▸ hw))
    rename_i a_2 a_3 a_4
    subst a_2
    simp_all only [not_false_eq_true, forall_const]
  have h_use :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ¬DexOf a dep.progId dex →
        DexOf b dep.progId dex →
          CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump)
      reached byte step h_each
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c' dex) (dexAt c' dex).vaultBump :=
    h_use was is
  simp_all only [not_false_eq_true, forall_const, imp_self]

private theorem changed_no_new_dex {pid dex : Pubkey} {sg : List Pubkey} {v k : Pubkey} {a a' : ChainAcct}
    (hk : Never.Changed pid dex sg v k a a') (h1 : a'.owner = pid) (h2 : a'.data.size = Rec.Dex.size.toNat)
    (h3 : byteArrayReadU32 a'.data 0 = Rec.Dex.marker) :
    a.owner = pid ∧ a.data.size = Rec.Dex.size.toNat ∧ byteArrayReadU32 a.data 0 = Rec.Dex.marker := by
  have h_use := (by decide : Rec.Market.size.toNat ≠ Rec.Dex.size.toNat)
  have h_use_1 := (by decide : Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat)
  have h_use_2 := (by decide : (165 : Nat) ≠ Rec.Dex.size.toNat)
  have h_use_3 := (by decide : (0 : Nat) ≠ Rec.Dex.size.toNat)
  set_option tactic.hygienic false in induction hk
  · subst h1 eq
    simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      and_self]
  · subst h1
    (grind [PortfolioAt, MarketAt, IsRecord])
  · subst h1 mine
    simp_all only
  · subst h1 mine
    simp_all only
  · subst h1
    simp_all only
  · subst h1 mine
    simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      MarketAt, IsRecord, true_and, and_self]
  · subst h1 mine
    simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      PortfolioAt, IsRecord, true_and, and_self]
  · subst h1 mine
    simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      PortfolioAt, IsRecord, true_and, not_true_eq_false]
  · subst h1 mine
    simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      true_and, and_self]
  · subst h1
    simp_all only

private theorem kept_no_new_dex {pid dex : Pubkey} {sg : List Pubkey} {c c' : Chain}
    (h : Never.Kept pid dex sg c c') {k : Pubkey} (is : DexOf c' pid k) : DexOf c pid k := by
  have h_use := changed_no_new_dex (h k)
  simp_all only [DexOf, forall_const, and_self]

private theorem kept_committed_no_new_dex {entry : Ptr → SolanaM Unit} {op : UInt8} {n : Nat}
    (d : Attempt entry op n) (ok : d.ok) {dex : Pubkey} (kept : Never.Kept d.pid dex d.sg d.c d.after)
    (clean : Never.NoRemains d.c d.committed) {k : Pubkey} (is : DexOf d.committed d.pid k) : DexOf d.c d.pid k := by
  have h_after :
    (d.committed.acctOrEmpty k).lamports ≠ 0 → d.after.acctOrEmpty k = d.committed.acctOrEmpty k :=
    by
    intro _
    have h_use := d.after_acct
    rename_i a
    have fwd : d.after.acctOrEmpty k = d.committed.acctOrEmpty k :=
      (fun (x_0 : d.ok) (x_1 : Pubkey) (x_2 : (d.committed.acctOrEmpty x_1).lamports ≠ 0) =>
          h_use x_0 (Or.inl x_2))
        ok k a
    simp_all only [Never.NoRemains, SameAcct, ByteArray.size_eq_zero_iff, DexOf, ne_eq,
      forall_const, not_false_eq_true, true_or]
  have h_dex : DexOf d.after d.pid k → DexOf d.c d.pid k :=
    by
    intro _
    have h_lem := @kept_no_new_dex
    rename_i a
    simp_all only [Never.NoRemains, SameAcct, ByteArray.size_eq_zero_iff, DexOf, ne_eq, and_imp]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := a
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right_1⟩ := right_1
    (grind [kept_no_new_dex, Never.NoRemains, SameAcct, DexOf])
  have h_use := clean k
  have h_use_1 := (by decide : (0 : Nat) ≠ Rec.Dex.size.toNat)
  by_cases h_case_26 : (d.committed.acctOrEmpty k).lamports = 0
  · have fwd :
      SameAcct (d.committed.acctOrEmpty k) (d.c.acctOrEmpty k) ∨
        (d.committed.acctOrEmpty k).data.size = 0 :=
      h_use h_case_26
    simp_all only [Never.NoRemains, SameAcct, ByteArray.size_eq_zero_iff, DexOf, ne_eq,
      not_true_eq_false, false_implies, and_imp, forall_const]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right⟩ := right
    (grind [Never.NoRemains, SameAcct, DexOf])
  · have fwd : d.after.acctOrEmpty k = d.committed.acctOrEmpty k := h_after h_case_26
    simp_all only [Never.NoRemains, SameAcct, ByteArray.size_eq_zero_iff, DexOf, ne_eq,
      not_false_eq_true, imp_self, and_self, forall_const, true_and, false_implies]

private def NoNewDex (op : UInt8) : Prop :=
  ∀ (dep : Deployment) (c c' : Chain) metas sg data calls,
    Reached Percolator.Core.program dep c → Never.Numbered c dep.progId → (∀ dex, Sane c dep.progId dex) →
    byteArrayRead data 0 = op → EntryStep dep c (.ours metas sg data calls) c' →
    ∀ dex, DexOf c' dep.progId dex → DexOf c dep.progId dex

private theorem no_new_dex_createMarket : NoNewDex IxOp.createMarket := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.CreateMarket.Call),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_dex : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker :=
      by
      have h_use : Attempt.ok d → IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker :=
        fun (x_0 : Attempt.ok d) =>
        ((CreateMarket.works d).mp x_0).right.right.right.right.right.right.left
      have h_lem := @CreateMarket.committed_is
      have h_lem_1 := @CreateMarket.other
      rename_i dex_1 a_5 a_6 a_7
      have fwd : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
        CreateMarket.committed_is d a_6 dex
      have fwd_1 : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
        CreateMarket.committed_is d a_6 dex_1
      have fwd_2 : IsRecord d.dex.old d.pid Rec.Dex.size Rec.Dex.marker := h_use a_6
      simp_all only [DexOf, IsRecord, ne_eq, forall_const, not_false_eq_true, and_self]
    have h_mkt0 : IsRecord d.market.old d.pid Rec.Market.size 0 :=
      by
      have h_use : Attempt.ok d → IsRecord d.market.old d.pid Rec.Market.size 0 :=
        fun (x_0 : Attempt.ok d) =>
        ((CreateMarket.works d).mp x_0).right.right.right.right.right.right.right.right.left
      have h_lem := @CreateMarket.committed_is
      have h_lem_1 := @CreateMarket.other
      rename_i dex_1 a_5 a_6 a_7
      have fwd : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
        CreateMarket.committed_is d a_6 dex
      have fwd_1 : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
        CreateMarket.committed_is d a_6 dex_1
      have fwd_2 : IsRecord d.market.old d.pid Rec.Market.size 0 := h_use a_6
      simp_all only [DexOf, IsRecord, ne_eq, forall_const, not_false_eq_true, and_self]
    have h_mkt1 : (d.after.acctOrEmpty d.market.key).data.size = Rec.Market.size.toNat :=
      by
      have h_use : Attempt.ok d → IsRecord d.market.new d.pid Rec.Market.size Rec.Market.marker :=
        fun (x_0 : Attempt.ok d) => (CreateMarket.exactlyAsAsked d x_0).right.left
      have h_lem := @CreateMarket.committed_is
      have h_lem_1 := @CreateMarket.other
      rename_i dex_1 a_5 a_6 a_7
      have fwd : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
        CreateMarket.committed_is d a_6 dex
      have fwd_1 : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
        CreateMarket.committed_is d a_6 dex_1
      have fwd_2 : IsRecord d.market.new d.pid Rec.Market.size Rec.Market.marker := h_use a_6
      simp_all only [DexOf, IsRecord, ne_eq, forall_const, not_false_eq_true, and_self]
      have fwd : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
        CreateMarket.committed_is d a_6 dex
      have fwd_1 : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
        CreateMarket.committed_is d a_6 dex_1
      simp_all only
      obtain ⟨left, right⟩ := a_5
      obtain ⟨left_1, right_1⟩ := a_7
      obtain ⟨left_2, right_2⟩ := h_dex
      obtain ⟨left_3, right_3⟩ := h_mkt0
      obtain ⟨left_4, right_4⟩ := h_use
      obtain ⟨left_5, right⟩ := right
      obtain ⟨left_6, right_1⟩ := right_1
      obtain ⟨left_7, right_2⟩ := right_2
      obtain ⟨left_8, right_3⟩ := right_3
      obtain ⟨left_9, right_4⟩ := right_4
      obtain ⟨left_10, right_2⟩ := right_2
      obtain ⟨left_11, right_3⟩ := right_3
      obtain ⟨left_12, right_4⟩ := right_4
      exact left_12
    have h_use := (by decide : Rec.Market.size.toNat ≠ Rec.Dex.size.toNat)
    by_cases h_case_17 : dex = d.dex.key
    · by_cases h_case_18 : dex = d.market.key
      · have h_lem := @CreateMarket.committed_is
        have h_lem_1 := @CreateMarket.other
        rename_i dex_1 a_5 a_6 a_7
        subst h_case_17
        have fwd : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
          CreateMarket.committed_is d a_6 dex_1
        simp_all only [DexOf, IsRecord, ne_eq, false_and, and_false]
      · have h_lem := @CreateMarket.committed_is
        have h_lem_1 := @CreateMarket.other
        rename_i dex_1 a_5 a_6 a_7
        subst h_case_17
        have fwd : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
          CreateMarket.committed_is d a_6 dex_1
        simp_all only [DexOf, IsRecord, ne_eq]
        have fwd : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
          CreateMarket.committed_is d a_6 dex_1
        simp_all only
        obtain ⟨left, right⟩ := a_5
        obtain ⟨left_1, right_1⟩ := h_dex
        obtain ⟨left_2, right_2⟩ := h_mkt0
        obtain ⟨left_3, right_3⟩ := a_7
        obtain ⟨left_4, right⟩ := right
        obtain ⟨left_5, right_1⟩ := right_1
        obtain ⟨left_6, right_2⟩ := right_2
        obtain ⟨left_7, right_3⟩ := right_3
        obtain ⟨left_8, right_1⟩ := right_1
        obtain ⟨left_9, right_2⟩ := right_2
        apply And.intro
        · exact left_5
        · apply And.intro
          · exact left_8
          · exact right_1
    · by_cases h_case_18 : dex = d.market.key
      · have h_lem := @CreateMarket.committed_is
        have h_lem_1 := @CreateMarket.other
        rename_i dex_1 a_5 a_6 a_7
        subst h_case_18
        have fwd : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
          CreateMarket.committed_is d a_6 dex_1
        simp_all only [DexOf, IsRecord, ne_eq, not_false_eq_true, false_and, and_false]
      · have h_lem := @CreateMarket.committed_is
        have h_lem_1 := @CreateMarket.other
        rename_i dex_1 a_5 a_6 a_7
        have fwd : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
          CreateMarket.committed_is d a_6 dex
        have fwd_1 :
          (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
          CreateMarket.committed_is d a_6 dex_1
        have fwd_2 : (Attempt.after d).acctOrEmpty dex = d.c.acctOrEmpty dex :=
          CreateMarket.other d a_6 h_case_17 h_case_18
        simp_all only [DexOf, ne_eq, not_false_eq_true, IsRecord, and_self]
  have h_handler :
    ∀ d : Attempt Percolator.Core.program IxOp.createMarket 0,
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.createMarket 0) (ok : d.ok) dex =>
        h_call { d with enough := Nat.le_of_eq (CreateMarket.exactlyFour d ok).symm } ok dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_trade : NoNewDex IxOp.trade := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.trade 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_q :
      ∀ (d : Attempt Percolator.Core.program IxOp.trade 0),
        d.ok → (∀ x, Sane d.c d.pid x) → TradeAttempts.Quiet d :=
      by
      intro d
      intro _
      intro _
      have h_lem := @TradeAttempts.Trades.quiet
      have h_lem_1 := @TradeSignedAttempts.trades
      have h_lem_2 := @dexOf_congr
      have h_lem_3 := @TradeAttempts.Quiet.dexes
      rename_i d_1 a_6 a_7 a_8 a_9 a_10
      have fwd : TradeAttempts.Trades d := TradeSignedAttempts.trades d a_9
      have fwd_1 : TradeAttempts.Trades d_1 := TradeSignedAttempts.trades d_1 a_6
      have fwd_2 : TradeAttempts.Quiet d_1 := TradeAttempts.Trades.quiet fwd_1 a_6 a_7
      have fwd_3 : TradeAttempts.Quiet d := TradeAttempts.Trades.quiet fwd a_9 a_10
      have fwd_4 : d_1.committed.acctOrEmpty dex = d_1.c.acctOrEmpty dex :=
        (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
              (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
              (x_5 : DexOf x_2.committed x_2.pid x_4) =>
            x_3.dexes x_4 (Or.inr x_5))
          program IxOp.trade d_1 fwd_2 dex a_8
      simp_all only [implies_true]
    have h_lem := @dexOf_congr
    have h_lem_1 := @TradeAttempts.Quiet.dexes
    rename_i a_6 a_7 a_8
    have fwd : TradeAttempts.Quiet d := h_q d a_6 a_7
    have fwd_1 : d.committed.acctOrEmpty dex = d.c.acctOrEmpty dex :=
      (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
            (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
            (x_5 : DexOf x_2.committed x_2.pid x_4) =>
          x_3.dexes x_4 (Or.inr x_5))
        program IxOp.trade d fwd dex a_8
    simp_all only [implies_true, or_true]
    (grind [dexOf_congr, TradeAttempts.Quiet.dexes, NoNewDex])
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_tradeWithMatcher : NoNewDex IxOp.tradeWithMatcher := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.tradeWithMatcher 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_q :
      ∀ (d : Attempt Percolator.Core.program IxOp.tradeWithMatcher 0),
        d.ok → (∀ x, Sane d.c d.pid x) → TradeAttempts.Quiet d :=
      by
      intro d
      intro _
      intro _
      have h_lem := @TradeAttempts.Trades.quiet
      have h_lem_1 := @TradeWithMatcherAttempts.trades
      have h_lem_2 := @dexOf_congr
      have h_lem_3 := @TradeAttempts.Quiet.dexes
      rename_i d_1 a_6 a_7 a_8 a_9 a_10
      have fwd : TradeAttempts.Trades d := TradeWithMatcherAttempts.trades d a_9
      have fwd_1 : TradeAttempts.Trades d_1 := TradeWithMatcherAttempts.trades d_1 a_6
      have fwd_2 : TradeAttempts.Quiet d := TradeAttempts.Trades.quiet fwd a_9 a_10
      have fwd_3 : TradeAttempts.Quiet d_1 := TradeAttempts.Trades.quiet fwd_1 a_6 a_7
      have fwd_4 : d_1.committed.acctOrEmpty dex = d_1.c.acctOrEmpty dex :=
        (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
              (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
              (x_5 : DexOf x_2.committed x_2.pid x_4) =>
            x_3.dexes x_4 (Or.inr x_5))
          program IxOp.tradeWithMatcher d_1 fwd_3 dex a_8
      simp_all only [implies_true]
    have h_lem := @dexOf_congr
    have h_lem_1 := @TradeAttempts.Quiet.dexes
    rename_i a_6 a_7 a_8
    have fwd : TradeAttempts.Quiet d := h_q d a_6 a_7
    have fwd_1 : d.committed.acctOrEmpty dex = d.c.acctOrEmpty dex :=
      (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
            (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
            (x_5 : DexOf x_2.committed x_2.pid x_4) =>
          x_3.dexes x_4 (Or.inr x_5))
        program IxOp.tradeWithMatcher d fwd dex a_8
    simp_all only [implies_true, or_true]
    (grind [dexOf_congr, TradeAttempts.Quiet.dexes, NoNewDex])
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_takeover : NoNewDex IxOp.takeover := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.takeover 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_q :
      ∀ (d : Attempt Percolator.Core.program IxOp.takeover 0),
        d.ok → (∀ x, Sane d.c d.pid x) → TradeAttempts.Quiet d :=
      by
      intro d
      intro _
      intro _
      have h_lem := @TradeAttempts.Takes.quiet
      have h_lem_1 := @TakeoverAttempts.takes
      have h_lem_2 := @dexOf_congr
      have h_lem_3 := @TradeAttempts.Quiet.dexes
      rename_i d_1 a_6 a_7 a_8 a_9 a_10
      have fwd : TradeAttempts.Takes d := TakeoverAttempts.takes d a_9
      have fwd_1 : TradeAttempts.Takes d_1 := TakeoverAttempts.takes d_1 a_6
      have fwd_2 : TradeAttempts.Quiet d_1 := TradeAttempts.Takes.quiet fwd_1 a_6 a_7
      have fwd_3 : TradeAttempts.Quiet d := TradeAttempts.Takes.quiet fwd a_9 a_10
      have fwd_4 : d_1.committed.acctOrEmpty dex = d_1.c.acctOrEmpty dex :=
        (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
              (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
              (x_5 : DexOf x_2.committed x_2.pid x_4) =>
            x_3.dexes x_4 (Or.inr x_5))
          program IxOp.takeover d_1 fwd_2 dex a_8
      simp_all only [implies_true]
    have h_lem := @dexOf_congr
    have h_lem_1 := @TradeAttempts.Quiet.dexes
    rename_i a_6 a_7 a_8
    have fwd : TradeAttempts.Quiet d := h_q d a_6 a_7
    have fwd_1 : d.committed.acctOrEmpty dex = d.c.acctOrEmpty dex :=
      (fun (x_0 : Ptr → SolanaM Unit) (x_1 : UInt8) (x_2 : Attempt x_0 x_1 0)
            (x_3 : TradeAttempts.Quiet x_2) (x_4 : Pubkey)
            (x_5 : DexOf x_2.committed x_2.pid x_4) =>
          x_3.dexes x_4 (Or.inr x_5))
        program IxOp.takeover d fwd dex a_8
    simp_all only [implies_true, or_true]
    (grind [dexOf_congr, TradeAttempts.Quiet.dexes, NoNewDex])
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem exactly_length {op : UInt8} {k : Nat} {run : Ptr → SolanaM Unit} {err : UInt64}
    (routed : Attempt.Routes Percolator.Core.program op (CheckedDispatch.exactly k run err))
    (small : k < 2 ^ 64) (d : Attempt Percolator.Core.program op 0) (ok : d.ok) : k ≤ d.metas.length := by
  have h_use := (RanCalling.exactly d.fits (d.ran_routed routed ok) small).1
  subst h_use
  simp_all only [Nat.reducePow, Std.le_refl]

private theorem no_new_dex_payIn (kind : Audit.PayIn.Goal) : NoNewDex kind.op := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program kind.op 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program kind.op 0) (ok : d.ok) dex =>
        kept_no_new_dex
          (Never.payIn_kept { d with enough := Nat.le_of_eq (Audit.PayIn.onlyIf.2 kind d ok).symm }
            ok)
          (k := dex))
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_potPayout (pot : Audit.PotPayout.Pot) : NoNewDex pot.op := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program pot.op 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program pot.op 0) (ok : d.ok) dex =>
        kept_no_new_dex
          (Never.potPayout_kept
            { d with enough := Nat.le_of_eq (Audit.PotPayout.exactCount pot d ok).symm } ok)
          (k := dex))
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_updateOracle : NoNewDex IxOp.updateOracle := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.Cranks.Price), d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_use :=
        (fun (d : Audit.Cranks.Price) (ok : d.ok) =>
          Never.noRemains_of d ok (Audit.Cranks.price_effect d ok).2.2.2)
      have h_use_1 :=
        (fun (d : Audit.Cranks.Price) (ok : d.ok) => (Audit.Cranks.price_effect d ok).2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @OwnerStep.price_kept
      rename_i a_6 a_7
      have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        OwnerStep.price_kept d a_6
      have fwd_1 : d.mkt.new.lamports ≠ 0 := h_use_1 d a_6
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, ByteArray.size_eq_zero_iff,
        forall_eq, not_false_eq_true]
      apply h_use
      · simp_all only
      · apply Or.inl
        apply Not.intro
        intro a_8
        apply h_use_1
        (rotate_left 1;
          (focus { exact a_8
            });
          rotate_right 1)
        · simp_all only
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @OwnerStep.price_kept
    rename_i a_6 a_7
    have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
      OwnerStep.price_kept d a_6
    have fwd_1 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd h_rem a_7
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.updateOracle 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.updateOracle 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.Cranks.routes_price (by decide) d ok } ok
          dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_initPortfolio : NoNewDex IxOp.initPortfolio := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.Cranks.NewPfl), d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_use :=
        (fun (d : Audit.Cranks.NewPfl) (ok : d.ok) =>
          Never.noRemains_of d ok (Audit.Cranks.init_effect d ok).2.2.2.2)
      have h_use_1 :=
        (fun (d : Audit.Cranks.NewPfl) (ok : d.ok) => (Audit.Cranks.init_effect d ok).2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.newPfl_kept
      rename_i a_6 a_7
      have fwd : Never.Kept d.pid d.dex.key d.sg d.c (Attempt.after d) := Never.newPfl_kept d a_6
      have fwd_1 : d.pfl.new.lamports ≠ 0 := h_use_1 d a_6
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, ByteArray.size_eq_zero_iff,
        forall_eq, not_false_eq_true]
      apply h_use
      · simp_all only
      · apply Or.inl
        apply Not.intro
        intro a_8
        apply h_use_1
        (rotate_left 1;
          (focus { exact a_8
            });
          rotate_right 1)
        · simp_all only
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.newPfl_kept
    rename_i a_6 a_7
    have fwd : Never.Kept d.pid d.dex.key d.sg d.c (Attempt.after d) := Never.newPfl_kept d a_6
    have fwd_1 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd h_rem a_7
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.initPortfolio 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.initPortfolio 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.Cranks.routes_init (by decide) d ok } ok dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_startWindDown : NoNewDex IxOp.startWindDown := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.Cranks.WindDown),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_use :=
        (fun (d : Audit.Cranks.WindDown) (ok : d.ok) =>
          Never.noRemains_of d ok (Audit.Cranks.windDown_effect d ok).2.2.2)
      have h_use_1 :=
        (fun (d : Audit.Cranks.WindDown) (ok : d.ok) => (Audit.Cranks.windDown_effect d ok).2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.windDown_kept
      rename_i a_6 a_7
      have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.windDown_kept d a_6
      have fwd_1 : d.mkt.new.lamports ≠ 0 := h_use_1 d a_6
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, ByteArray.size_eq_zero_iff,
        forall_eq, not_false_eq_true]
      apply h_use
      · simp_all only
      · apply Or.inl
        apply Not.intro
        intro a_8
        apply h_use_1
        (rotate_left 1;
          (focus { exact a_8
            });
          rotate_right 1)
        · simp_all only
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.windDown_kept
    rename_i a_6 a_7
    have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
      Never.windDown_kept d a_6
    have fwd_1 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd h_rem a_7
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.startWindDown 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.startWindDown 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.Cranks.routes_windDown (by decide) d ok } ok
          dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_setPortfolioMatcher : NoNewDex IxOp.setPortfolioMatcher := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.OwnerOps.Matcher),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_only : ∀ (d : Audit.OwnerOps.Matcher), d.ok → d.OnlyChanges [d.pfl.key] :=
      by
      intro d
      intro _
      have h_use :=
        (fun (d : Audit.OwnerOps.Matcher) (ok : d.ok) =>
          (Audit.OwnerOps.matcher_effect d ok).2.2.2.2)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.matcher_kept
      rename_i d_1 a_6 a_7 a_8
      have fwd : Never.Kept d_1.pid d_1.pfl.before.dex d_1.sg d_1.c (Attempt.after d_1) :=
        Never.matcher_kept d_1 a_6
      have fwd_1 : Never.Kept d.pid d.pfl.before.dex d.sg d.c (Attempt.after d) :=
        Never.matcher_kept d a_8
      have fwd_2 : Attempt.OnlyChanges d [d.pfl.key] := h_use d a_8
      have fwd_3 : Attempt.OnlyChanges d_1 [d_1.pfl.key] := h_use d_1 a_6
      simp_all only
    have h_live :
      ∀ (d : Audit.OwnerOps.Matcher), d.ok → (d.after.acctOrEmpty d.pfl.key).lamports ≠ 0 :=
      by
      intro d
      intro _
      have h_use :=
        (fun (d : Audit.OwnerOps.Matcher) (ok : d.ok) =>
          (Audit.OwnerOps.matcher_effect d ok).2.2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.matcher_kept
      rename_i d_1 a_6 a_7 a_8
      have fwd : Attempt.OnlyChanges d [d.pfl.key] := h_only d a_8
      have fwd_1 : Attempt.OnlyChanges d_1 [d_1.pfl.key] := h_only d_1 a_6
      have fwd_2 : Never.Kept d_1.pid d_1.pfl.before.dex d_1.sg d_1.c (Attempt.after d_1) :=
        Never.matcher_kept d_1 a_6
      have fwd_3 : Never.Kept d.pid d.pfl.before.dex d.sg d.c (Attempt.after d) :=
        Never.matcher_kept d a_8
      have fwd_4 : d.pfl.new.lamports ≠ 0 := h_use d a_8
      have fwd_5 : d_1.pfl.new.lamports ≠ 0 := h_use d_1 a_6
      simp_all only [ne_eq, not_false_eq_true]
      apply Not.intro
      intro a_9
      apply h_use
      (rotate_left 1;
        (focus { exact a_9
          });
        rotate_right 1)
      · simp_all only
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_lem := @Never.noRemains_of
      have h_lem_1 := @kept_committed_no_new_dex
      have h_lem_2 := @Never.matcher_kept
      rename_i a_6 a_7
      have fwd : ((Attempt.after d).acctOrEmpty d.pfl.key).lamports ≠ 0 := h_live d a_6
      have fwd_1 : Attempt.OnlyChanges d [d.pfl.key] := h_only d a_6
      have fwd_2 : Never.Kept d.pid d.pfl.before.dex d.sg d.c (Attempt.after d) :=
        Never.matcher_kept d a_6
      simp_all only [ne_eq, ByteArray.size_eq_zero_iff, not_false_eq_true]
      (grind [Never.noRemains_of, kept_committed_no_new_dex, Never.matcher_kept, NoNewDex])
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.matcher_kept
    rename_i a_6 a_7
    have fwd : ((Attempt.after d).acctOrEmpty d.pfl.key).lamports ≠ 0 := h_live d a_6
    have fwd_1 : Attempt.OnlyChanges d [d.pfl.key] := h_only d a_6
    have fwd_2 : Never.Kept d.pid d.pfl.before.dex d.sg d.c (Attempt.after d) :=
      Never.matcher_kept d a_6
    have fwd_3 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd_2 h_rem a_7
    simp_all only [ne_eq, not_false_eq_true]
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.setPortfolioMatcher 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.setPortfolioMatcher 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.OwnerOps.routes_matcher (by decide) d ok } ok
          dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_closeAccount : NoNewDex IxOp.closeAccount := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.OwnerOps.ClosePfl),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.closePortfolio_kept
    have h_lem_2 := @Never.closePortfolio_noRemains
    rename_i a_6 a_7
    have fwd : Never.Kept d.pid d.pfl.before.dex d.sg d.c (Attempt.after d) :=
      Never.closePortfolio_kept d a_6
    have fwd_1 : Never.NoRemains d.c (Attempt.committed d) := Never.closePortfolio_noRemains d a_6
    have fwd_2 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd fwd_1 a_7
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.closeAccount 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.closeAccount 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.OwnerOps.routes_portfolio (by decide) d ok }
          ok dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem closeMarket_no_new_dex (d : Audit.OwnerOps.CloseMkt) (ok : d.ok) (dex : Pubkey)
    (is : DexOf d.committed d.pid dex) : DexOf d.c d.pid dex := by
  have h_only : d.OnlyChanges [d.mkt.key, d.dest.key] :=
    by
    have h_use := (Audit.OwnerOps.market_closed d ok).2.2.2
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, not_false_eq_true, implies_true]
  have h_mkt : (d.committed.acctOrEmpty d.mkt.key).data.size = 0 :=
    by
    have h_use := (Audit.OwnerOps.market_closed d ok).1.2.1
    simp_all only [DexOf, Attempt.OnlyChanges, OwnerOps.CloseMkt.mkt, Attempt.account,
      Attempt.accountAt, Fin.val_zero, Fin.val_one, List.mem_cons, List.not_mem_nil, or_false,
      not_or, and_imp, ByteArray.size_eq_zero_iff, ByteArray.size_empty]
  have h_dest :
    (d.committed.acctOrEmpty d.dest.key).data = (d.c.acctOrEmpty d.dest.key).data ∧
      (d.committed.acctOrEmpty d.dest.key).owner = (d.c.acctOrEmpty d.dest.key).owner :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        ((Attempt.after d).acctOrEmpty x_0).lamports ≠ 0 →
          (Attempt.after d).acctOrEmpty x_0 = (Attempt.committed d).acctOrEmpty x_0 :=
      d.after_survivor ok
    have h_use_1 := (Audit.OwnerOps.market_closed d ok).2.1
    have h_use_2 := (Audit.OwnerOps.market_closed d ok).2.2.1
    have h_use_3 := (Audit.OwnerOps.market_onlyIf d ok).2.2.2.2.2.1.1
    (grind [IsRecord, MarketAt, Attempt.account, Attempt.accountAt, DexOf, Attempt.OnlyChanges])
  have h_use := (by decide : (0 : Nat) ≠ Rec.Dex.size.toNat)
  by_cases h_case_10 : dex = d.mkt.key
  · by_cases h_case_11 : dex = d.dest.key
    · subst h_case_10
      simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, or_self,
        ByteArray.size_eq_zero_iff, ne_eq, DexOf, ByteArray.size_empty, false_and, and_false]
    · subst h_case_10
      simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
        and_imp, ByteArray.size_eq_zero_iff, ne_eq, DexOf, ByteArray.size_empty, false_and,
        and_false]
  · by_cases h_case_11 : dex = d.dest.key
    · subst h_case_11
      simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
        and_imp, ByteArray.size_eq_zero_iff, not_false_eq_true, ne_eq, DexOf, and_self]
    ·
      simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
        and_imp, ByteArray.size_eq_zero_iff, ne_eq, not_false_eq_true, and_self]

private theorem no_new_dex_closeMarket : NoNewDex IxOp.closeMarket := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.closeMarket 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.closeMarket 0) (ok : d.ok) dex =>
        closeMarket_no_new_dex
          { d with enough := exactly_length Audit.OwnerOps.routes_market (by decide) d ok } ok dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_resolveMarket : NoNewDex IxOp.resolveMarket := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.Resolve.ResolveCall),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_use :=
        (fun (d : Audit.Resolve.ResolveCall) (ok : d.ok) =>
          Never.noRemains_of d ok (Audit.Resolve.resolve_effect d ok).2.2.2)
      have h_use_1 :=
        (fun (d : Audit.Resolve.ResolveCall) (ok : d.ok) =>
          (Audit.Resolve.resolve_effect d ok).2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.resolve_kept
      rename_i a_6 a_7
      have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.resolve_kept d a_6
      have fwd_1 : d.mkt.new.lamports ≠ 0 := h_use_1 d a_6
      simp_all only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, ByteArray.size_eq_zero_iff,
        forall_eq, not_false_eq_true]
      apply h_use
      · simp_all only
      · apply Or.inl
        apply Not.intro
        intro a_8
        apply h_use_1
        (rotate_left 1;
          (focus { exact a_8
            });
          rotate_right 1)
        · simp_all only
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.resolve_kept
    rename_i a_6 a_7
    have fwd : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
      Never.resolve_kept d a_6
    have fwd_1 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd h_rem a_7
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.resolveMarket 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.resolveMarket 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.Resolve.routes_resolve (by decide) d ok } ok
          dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_claimResolved : NoNewDex IxOp.claimResolved := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.Resolve.ClaimCall),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_only : ∀ (d : Audit.Resolve.ClaimCall), d.ok → d.OnlyChanges [d.mkt.key, d.pfl.key] :=
      by
      intro d
      intro _
      have h_use :=
        (fun (d : Audit.Resolve.ClaimCall) (ok : d.ok) =>
          (Audit.Resolve.claim_effect d ok).2.2.2.2.2.2.2.2)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.claim_kept
      rename_i d_1 a_6 a_7 a_8
      have fwd : Never.Kept d_1.pid d_1.mkt.before.dex d_1.sg d_1.c (Attempt.after d_1) :=
        Never.claim_kept d_1 a_6
      have fwd_1 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.claim_kept d a_8
      have fwd_2 : Attempt.OnlyChanges d_1 [d_1.mkt.key, d_1.pfl.key] := h_use d_1 a_6
      have fwd_3 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_use d a_8
      simp_all only
    have h_mkt :
      ∀ (d : Audit.Resolve.ClaimCall), d.ok → (d.after.acctOrEmpty d.mkt.key).lamports ≠ 0 :=
      by
      intro d
      intro _
      have h_use :=
        (fun (d : Audit.Resolve.ClaimCall) (ok : d.ok) =>
          (Audit.Resolve.claim_effect d ok).2.2.2.2.2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.claim_kept
      rename_i d_1 a_6 a_7 a_8
      have fwd : Attempt.OnlyChanges d_1 [d_1.mkt.key, d_1.pfl.key] := h_only d_1 a_6
      have fwd_1 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_only d a_8
      have fwd_2 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.claim_kept d a_8
      have fwd_3 : Never.Kept d_1.pid d_1.mkt.before.dex d_1.sg d_1.c (Attempt.after d_1) :=
        Never.claim_kept d_1 a_6
      have fwd_4 : d.mkt.new.lamports ≠ 0 := h_use d a_8
      have fwd_5 : d_1.mkt.new.lamports ≠ 0 := h_use d_1 a_6
      simp_all only [ne_eq, not_false_eq_true]
      apply Not.intro
      intro a_9
      apply h_use
      (rotate_left 1;
        (focus { exact a_9
          });
        rotate_right 1)
      · simp_all only
    have h_pfl :
      ∀ (d : Audit.Resolve.ClaimCall), d.ok → (d.after.acctOrEmpty d.pfl.key).lamports ≠ 0 :=
      by
      intro d
      intro _
      have h_use :=
        (fun (d : Audit.Resolve.ClaimCall) (ok : d.ok) =>
          (Audit.Resolve.claim_effect d ok).2.2.2.2.2.2.2.1.1)
      have h_lem := @kept_committed_no_new_dex
      have h_lem_1 := @Never.claim_kept
      rename_i d_1 a_6 a_7 a_8
      have fwd : ((Attempt.after d).acctOrEmpty d.mkt.key).lamports ≠ 0 := h_mkt d a_8
      have fwd_1 : ((Attempt.after d_1).acctOrEmpty d_1.mkt.key).lamports ≠ 0 := h_mkt d_1 a_6
      have fwd_2 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_only d a_8
      have fwd_3 : Attempt.OnlyChanges d_1 [d_1.mkt.key, d_1.pfl.key] := h_only d_1 a_6
      have fwd_4 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.claim_kept d a_8
      have fwd_5 : Never.Kept d_1.pid d_1.mkt.before.dex d_1.sg d_1.c (Attempt.after d_1) :=
        Never.claim_kept d_1 a_6
      have fwd_6 : d_1.pfl.new.lamports ≠ 0 := h_use d_1 a_6
      have fwd_7 : d.pfl.new.lamports ≠ 0 := h_use d a_8
      simp_all only [ne_eq, not_false_eq_true]
      have fwd : ¬((Attempt.after d).acctOrEmpty d.mkt.key).lamports = 0 := h_mkt d a_8
      have fwd_1 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_only d a_8
      have fwd_2 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.claim_kept d a_8
      have fwd_3 : ¬d.pfl.new.lamports = 0 := h_use d a_8
      simp_all only [not_false_eq_true]
      apply Not.intro
      intro a_9
      apply h_use
      (rotate_left 1;
        (focus { exact a_9
          });
        rotate_right 1)
      · simp_all only
    have h_rem : Never.NoRemains d.c d.committed :=
      by
      have h_lem := @Never.noRemains_of
      have h_lem_1 := @kept_committed_no_new_dex
      have h_lem_2 := @Never.claim_kept
      rename_i a_6 a_7
      have fwd : ((Attempt.after d).acctOrEmpty d.mkt.key).lamports ≠ 0 := h_mkt d a_6
      have fwd_1 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_only d a_6
      have fwd_2 : ((Attempt.after d).acctOrEmpty d.pfl.key).lamports ≠ 0 := h_pfl d a_6
      have fwd_3 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
        Never.claim_kept d a_6
      simp_all only [ne_eq, ByteArray.size_eq_zero_iff, not_false_eq_true]
      (grind [Never.noRemains_of, kept_committed_no_new_dex, Never.claim_kept, NoNewDex])
    have h_lem := @kept_committed_no_new_dex
    have h_lem_1 := @Never.claim_kept
    rename_i a_6 a_7
    have fwd : ((Attempt.after d).acctOrEmpty d.mkt.key).lamports ≠ 0 := h_mkt d a_6
    have fwd_1 : Attempt.OnlyChanges d [d.mkt.key, d.pfl.key] := h_only d a_6
    have fwd_2 : ((Attempt.after d).acctOrEmpty d.pfl.key).lamports ≠ 0 := h_pfl d a_6
    have fwd_3 : Never.Kept d.pid d.mkt.before.dex d.sg d.c (Attempt.after d) :=
      Never.claim_kept d a_6
    have fwd_4 : DexOf d.c d.pid dex := kept_committed_no_new_dex d a_6 fwd_3 h_rem a_7
    simp_all only [ne_eq, not_false_eq_true]
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.claimResolved 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.claimResolved 0) (ok : d.ok) dex =>
        h_call { d with enough := exactly_length Audit.Resolve.routes_claim (by decide) d ok } ok
          dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem record_size_ne_dex :
    Rec.Market.size.toNat ≠ Rec.Dex.size.toNat ∧ Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat := by
  have h_use := (by decide : Rec.Market.size.toNat ≠ Rec.Dex.size.toNat)
  have h_use_1 := (by decide : Rec.Portfolio.accountSize.toNat ≠ Rec.Dex.size.toNat)
  simp_all only [ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
    not_false_eq_true, and_self]

private theorem no_new_dex_portfolio {op : UInt8} (r : Audit.PortfolioText.Call op)
    (which : r.isRefresh ∨ r.isClose) (ok : r.ok) (sane : ∀ x, Sane r.c r.pid x)
    (dex : Pubkey) (is : DexOf r.committed r.pid dex) : DexOf r.c r.pid dex := by
  have h_only : r.OnlyChanges (r.portfolio.key :: r.markets.map (·.key)) :=
    by
    have h_use := (Proofs.PortfolioRan.onlyTheseAccounts r which ok).1
    have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.mem_map, not_or, not_exists,
      not_and, and_imp, ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      not_false_eq_true, implies_true]
  have h_rec :
    ∀ k ∈ r.portfolio.key :: r.markets.map (·.key),
      (MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k) ∧
        (MarketOf r.after r.pid r.dex.key k ∨ PortfolioOf r.after r.pid r.dex.key k) :=
    by
    intro k
    intro _
    have h_use := Never.portfolio_records r which ⟨ok, sane _⟩
    have h_lem := @record_size_ne_dex
    rename_i a
    have fwd :
      (MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k) ∧
        (MarketOf (Attempt.after r) r.pid r.dex.key k ∨
          PortfolioOf (Attempt.after r) r.pid r.dex.key k) :=
      h_use k a
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.mem_map, not_or, not_exists,
      not_and, and_imp, MarketOf, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff₂, ne_eq,
      and_self]
  have h_rich :
    ∀ k ∈ r.portfolio.key :: r.markets.map (·.key), (r.after.acctOrEmpty k).lamports ≠ 0 :=
    by
    intro k
    intro _
    have h_use := (Proofs.PortfolioRan.onlyTheseAccounts r which ok).2.1
    have h_use_1 := (Proofs.PortfolioRan.onlyTheseAccounts r which ok).2.2
    have h_use_2 := (sane r.dex.key).2.2.2
    have h_lem := @List.mem_map.{0, 0}
    have h_lem_1 := @record_size_ne_dex
    rename_i a
    have fwd :
      (MarketOf r.c r.pid r.dex.key k ∨ PortfolioOf r.c r.pid r.dex.key k) ∧
        (MarketOf (Attempt.after r) r.pid r.dex.key k ∨
          PortfolioOf (Attempt.after r) r.pid r.dex.key k) :=
      h_rec k a
    obtain ⟨left, right⟩ := h_lem_1
    obtain ⟨left_1, right_1⟩ := fwd
    apply Not.intro
    intro a_1
    (grind [AttemptAccount.OnlyDataChanges, Attempt.account, Attempt.passed, Attempt.accountAt,
        List.mem_map, Attempt.OnlyChanges, DexOf, MarketOf, PortfolioOf, record_size_ne_dex])
  have h_comm : ∀ k, r.committed.acctOrEmpty k = r.after.acctOrEmpty k :=
    by
    intro k
    have h_use := Never.committed_after r ok h_only h_rich
    have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.mem_map, not_or, not_exists,
      not_and, and_imp, MarketOf, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff₂, ne_eq]
  by_cases h_case_14 : dex ∈ r.portfolio.key :: r.markets.map (·.key)
  · have h_lem := @record_size_ne_dex
    have fwd :
      (MarketOf r.c r.pid r.dex.key dex ∨ PortfolioOf r.c r.pid r.dex.key dex) ∧
        (MarketOf (Attempt.after r) r.pid r.dex.key dex ∨
          PortfolioOf (Attempt.after r) r.pid r.dex.key dex) :=
      h_rec dex h_case_14
    have fwd_1 : ((Attempt.after r).acctOrEmpty dex).lamports ≠ 0 := h_rich dex h_case_14
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.mem_map, not_or, not_exists,
      not_and, and_imp, MarketOf, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff₂, ne_eq,
      true_and]
    obtain ⟨left, right⟩ := is
    obtain ⟨left_1, right_1⟩ := h_rec
    obtain ⟨left_2, right_2⟩ := h_rich
    obtain ⟨left_3, right_3⟩ := h_lem
    obtain ⟨left_4, right_4⟩ := fwd
    obtain ⟨left_5, right⟩ := right
    obtain ⟨left_1, right_5⟩ := left_1
    (omega)
  · have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.mem_map, not_or, not_exists,
      not_and, and_imp, MarketOf, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
      Nat.add_mod_mod, forall_eq_or_imp, forall_exists_index, forall_apply_eq_imp_iff₂, ne_eq,
      not_false_eq_true, implies_true, and_self]

private theorem no_new_dex_refreshLeg : NoNewDex IxOp.refreshLeg := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.refreshLeg 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.refreshLeg 0) (ok : d.ok)
          (sane : ∀ x, Sane d.c d.pid x) dex =>
        no_new_dex_portfolio { d with enough := Proofs.PortfolioRan.refresh_count ok } (.inl rfl) ok
          sane dex)
    have h_lem := @attempt_committed_eq
    simp_all only [implies_true]
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_liquidate : NoNewDex IxOp.liquidate := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.liquidate 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.liquidate 0) (ok : d.ok)
          (sane : ∀ x, Sane d.c d.pid x) dex =>
        no_new_dex_portfolio { d with enough := Proofs.PortfolioRan.close_count ok } (.inr rfl) ok
          sane dex)
    have h_lem := @attempt_committed_eq
    simp_all only [implies_true]
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem no_new_dex_clearDeadLeg : NoNewDex IxOp.clearDeadLeg := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_call :
    ∀ (d : Audit.ClearPosition.Call),
      d.ok → Sane d.c d.pid d.dex → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_same : ∀ k, d.committed.acctOrEmpty k = d.after.acctOrEmpty k :=
      by
      intro k
      have h_lem := @Proofs.ClearPosition.committed_same
      rename_i dex_1 a_5 a_6 a_7 a_8
      have fwd : (Attempt.committed d).acctOrEmpty dex_1 = (Attempt.after d).acctOrEmpty dex_1 :=
        ClearPosition.committed_same d a_6 dex_1
      have fwd_1 : (Attempt.committed d).acctOrEmpty dex = (Attempt.after d).acctOrEmpty dex :=
        ClearPosition.committed_same d a_6 dex
      have fwd_2 : (Attempt.committed d).acctOrEmpty k = (Attempt.after d).acctOrEmpty k :=
        ClearPosition.committed_same d a_6 k
      simp_all only
    have h_after : DexOf d.after d.pid dex :=
      by
      have h_lem := @dexOf_congr
      (grind [dexOf_congr, NoNewDex])
    have h_use :=
      (fun (d : Audit.ClearPosition.Call) (ok : d.ok) (sane : Sane d.c d.pid d.dex)
          (dex : Pubkey) =>
        kept_no_new_dex (Never.clear_kept d ⟨ok, sane⟩) (k := dex))
    rename_i a_6 a_7 a_8
    have fwd : DexOf d.c d.pid dex := h_use d a_6 a_7 dex h_after
    simp_all only
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.clearDeadLeg 0),
      d.ok → (∀ x, Sane d.c d.pid x) → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.clearDeadLeg 0) (ok : d.ok)
          (sane : ∀ x, Sane d.c d.pid x) dex =>
        h_call { d with enough := Nat.le_of_eq (Proofs.ClearPosition.exactCount d ok).symm } ok
          (sane _) dex)
    have h_lem := @attempt_committed_eq
    simp_all only [implies_true]
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem withdraw_no_new_dex (d : Audit.Withdraw.Call) (ok : d.ok) (dex : Pubkey)
    (is : DexOf d.committed d.pid dex) : DexOf d.c d.pid dex := by
  have h_only : d.OnlyChanges [d.pfl.key, d.dest.key, d.vault.key] :=
    by
    have h_use := (Withdraw.did ok).only
    have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      not_false_eq_true, implies_true]
  have h_vsize : (d.committed.acctOrEmpty d.vault.key).data.size = 165 :=
    by
    have h_use := (Withdraw.did ok).paid.sourceBytes.2.1.trans (Withdraw.did ok).paid.source.2.1
    have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod]
  have h_dsize : (d.committed.acctOrEmpty d.dest.key).data.size = 165 :=
    by
    have h_use :=
      (Withdraw.did ok).paid.destinationBytes.2.1.trans (Withdraw.did ok).paid.destination.2.1
    have h_lem := @record_size_ne_dex
    simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
      and_imp, ne_eq, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod]
  have h_psize : (d.committed.acctOrEmpty d.pfl.key).data.size = Rec.Portfolio.accountSize.toNat :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        ((Attempt.after d).acctOrEmpty x_0).lamports ≠ 0 →
          (Attempt.after d).acctOrEmpty x_0 = (Attempt.committed d).acctOrEmpty x_0 :=
      d.after_survivor ok
    have h_use_1 := (Withdraw.yourFreeMoneyPays d ok).2.1.1
    have h_use_2 := (Withdraw.yourFreeMoneyPays d ok).2.1.2.1
    have h_use_3 := (Withdraw.yourFreeMoneyPays d ok).2.1.2.2
    have h_use_4 := (Withdraw.did ok).isPortfolio.2.2.1
    have h_lem := @record_size_ne_dex
    obtain ⟨left, right⟩ := h_lem
    (grind [Attempt.account, Attempt.accountAt, AttemptAccount.OnlyDataChanges, DexOf,
        Attempt.OnlyChanges, record_size_ne_dex])
  have h_use := (by decide : (165 : Nat) ≠ Rec.Dex.size.toNat)
  by_cases h_case_25 : dex = d.pfl.key
  · by_cases h_case_26 : dex = d.dest.key
    · by_cases h_case_27 : dex = d.vault.key
      · have h_lem := @record_size_ne_dex
        subst h_case_25
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, or_self_left,
          not_or, and_imp, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
          ne_eq, not_false_eq_true, and_true, DexOf, false_and, and_false]
      · have h_lem := @record_size_ne_dex
        subst h_case_25
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, or_self_left,
          not_or, and_imp, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
          ne_eq, not_false_eq_true, and_true, DexOf, false_and, and_false]
    · by_cases h_case_27 : dex = d.vault.key
      · have h_lem := @record_size_ne_dex
        subst h_case_25
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
          and_imp, not_false_eq_true, and_true, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, ne_eq, DexOf, false_and, and_false]
      · have h_lem := @record_size_ne_dex
        subst h_case_25
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
          and_imp, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod, ne_eq, DexOf,
          false_and, and_false]
  · by_cases h_case_26 : dex = d.dest.key
    · by_cases h_case_27 : dex = d.vault.key
      · have h_lem := @record_size_ne_dex
        subst h_case_26
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, or_self,
          not_or, and_imp, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
          ne_eq, DexOf, false_and, and_false]
      · have h_lem := @record_size_ne_dex
        subst h_case_26
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
          and_imp, not_false_eq_true, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, ne_eq, DexOf, false_and, and_false]
    · by_cases h_case_27 : dex = d.vault.key
      · have h_lem := @record_size_ne_dex
        subst h_case_27
        simp_all only [Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false, not_or,
          and_imp, not_false_eq_true, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow,
          Nat.add_mod_mod, ne_eq, DexOf, false_and, and_false]
      · have h_lem := @record_size_ne_dex
        simp_all only [DexOf, Attempt.OnlyChanges, List.mem_cons, List.not_mem_nil, or_false,
          not_or, and_imp, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
          ne_eq, not_false_eq_true, and_self]

private theorem no_new_dex_withdrawCollateral : NoNewDex IxOp.withdrawCollateral := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_handler :
    ∀ (d : Attempt Percolator.Core.program IxOp.withdrawCollateral 0),
      d.ok → ∀ dex, DexOf d.committed d.pid dex → DexOf d.c d.pid dex :=
    by
    intro d
    intro _
    intro dex
    intro _
    have h_use :=
      (fun (d : Attempt Percolator.Core.program IxOp.withdrawCollateral 0) (ok : d.ok) dex =>
        withdraw_no_new_dex { d with enough := Withdraw.atLeast d ok } ok dex)
    have h_lem := @attempt_committed_eq
    simp_all only
  have h_use :
    ∀ {x_0 : Deployment} {x_1 : Chain} {x_2 : ByteArray} {x_3 : UInt8} {x_4 : List TxAccMeta}
      {x_5 : List Pubkey} {x_6 : List CpiCall} {x_7 : Chain},
      Reached program x_0 x_1 →
        byteArrayRead x_2 0 = x_3 →
          EntryStep x_0 x_1 (TxEntry.ours x_4 x_5 x_2 x_6) x_7 →
            (∀ (d : Attempt program x_3 0),
                d.ok →
                  d.pid = x_0.progId →
                    d.c = x_1 →
                      ∀ (dex : Pubkey),
                        DexOf d.committed dep.progId dex → DexOf d.c dep.progId dex) →
              ∀ (dex : Pubkey), DexOf x_7 dep.progId dex → DexOf x_1 dep.progId dex :=
    Never.of_handler Percolator.Core.itself (Q := fun a b =>
      ∀ dex, DexOf b dep.progId dex → DexOf a dep.progId dex)
  simp_all only
  (grind [NoNewDex])

private theorem opcodes_eq : Percolator.Core.Audit.Program.opcodes = Percolator.Core.rows.map Prod.fst := by
  have h_use := (rfl : Percolator.Core.Audit.Program.opcodes = Percolator.Core.rows.map Prod.fst)
  simp_all only
  decide

private theorem op_mem_rows (op : UInt8) (dep : Deployment) (c c' : Chain) metas sg data calls
    (reached : Reached Percolator.Core.program dep c) (byte : byteArrayRead data 0 = op)
    (step : EntryStep dep c (.ours metas sg data calls) c') : op ∈ Percolator.Core.rows.map Prod.fst := by
  have h_r :
    AgaveTxBounds c metas sg data ∧ Ran Percolator.Core.program c metas sg data dep.progId c' :=
    by
    have h_use := reached.1
    have h_use_1 := EntryStep.ran step
    have h_lem := @opcodes_eq
    subst byte
    simp_all only [and_self]
  have h_op : byteArrayRead data 0 ∈ Percolator.Core.Audit.Program.opcodes :=
    by
    have h_use := (Percolator.Core.onlyListed c c' metas sg data dep.progId h_r.1 h_r.2).2
    have h_lem := @opcodes_eq
    subst byte
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  have h_lem := @opcodes_eq
  subst byte
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

private theorem op_cases_non_initDex (op : UInt8) (mem : op ∈ Percolator.Core.rows.map Prod.fst)
    (ne : op ≠ IxOp.initDex) :
    op = IxOp.createMarket ∨ op = IxOp.updateOracle ∨ op = IxOp.initPortfolio ∨
    op = IxOp.depositCollateral ∨ op = IxOp.withdrawCollateral ∨ op = IxOp.depositInsurance ∨
    op = IxOp.withdrawInsurance ∨ op = IxOp.refreshLeg ∨ op = IxOp.trade ∨ op = IxOp.liquidate ∨
    op = IxOp.clearDeadLeg ∨ op = IxOp.startWindDown ∨ op = IxOp.takeover ∨ op = IxOp.resolveMarket ∨
    op = IxOp.claimResolved ∨ op = IxOp.closeAccount ∨ op = IxOp.claimReward ∨
    op = IxOp.setPortfolioMatcher ∨ op = IxOp.tradeWithMatcher ∨ op = IxOp.depositBuffer ∨
    op = IxOp.withdrawBuffer ∨ op = IxOp.closeMarket := by
  have h_use :=
    (by decide :
      ∀ x : UInt8,
        x ∈ Percolator.Core.rows.map Prod.fst →
          x ≠ IxOp.initDex →
            x = IxOp.createMarket ∨
              x = IxOp.updateOracle ∨
                x = IxOp.initPortfolio ∨
                  x = IxOp.depositCollateral ∨
                    x = IxOp.withdrawCollateral ∨
                      x = IxOp.depositInsurance ∨
                        x = IxOp.withdrawInsurance ∨
                          x = IxOp.refreshLeg ∨
                            x = IxOp.trade ∨
                              x = IxOp.liquidate ∨
                                x = IxOp.clearDeadLeg ∨
                                  x = IxOp.startWindDown ∨
                                    x = IxOp.takeover ∨
                                      x = IxOp.resolveMarket ∨
                                        x = IxOp.claimResolved ∨
                                          x = IxOp.closeAccount ∨
                                            x = IxOp.claimReward ∨
                                              x = IxOp.setPortfolioMatcher ∨
                                                x = IxOp.tradeWithMatcher ∨
                                                  x = IxOp.depositBuffer ∨
                                                    x = IxOp.withdrawBuffer ∨ x = IxOp.closeMarket)
  have fwd :
    op = IxOp.createMarket ∨
      op = IxOp.updateOracle ∨
        op = IxOp.initPortfolio ∨
          op = IxOp.depositCollateral ∨
            op = IxOp.withdrawCollateral ∨
              op = IxOp.depositInsurance ∨
                op = IxOp.withdrawInsurance ∨
                  op = IxOp.refreshLeg ∨
                    op = IxOp.trade ∨
                      op = IxOp.liquidate ∨
                        op = IxOp.clearDeadLeg ∨
                          op = IxOp.startWindDown ∨
                            op = IxOp.takeover ∨
                              op = IxOp.resolveMarket ∨
                                op = IxOp.claimResolved ∨
                                  op = IxOp.closeAccount ∨
                                    op = IxOp.claimReward ∨
                                      op = IxOp.setPortfolioMatcher ∨
                                        op = IxOp.tradeWithMatcher ∨
                                          op = IxOp.depositBuffer ∨
                                            op = IxOp.withdrawBuffer ∨ op = IxOp.closeMarket :=
    h_use op mem ne
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, ne_eq,
    forall_exists_index]

private theorem no_new_dex_of_mem (op : UInt8) (mem : op ∈ Percolator.Core.rows.map Prod.fst)
    (ne : op ≠ IxOp.initDex) : NoNewDex op := by
  have h_eq :
    op = IxOp.createMarket ∨
      op = IxOp.updateOracle ∨
        op = IxOp.initPortfolio ∨
          op = IxOp.depositCollateral ∨
            op = IxOp.withdrawCollateral ∨
              op = IxOp.depositInsurance ∨
                op = IxOp.withdrawInsurance ∨
                  op = IxOp.refreshLeg ∨
                    op = IxOp.trade ∨
                      op = IxOp.liquidate ∨
                        op = IxOp.clearDeadLeg ∨
                          op = IxOp.startWindDown ∨
                            op = IxOp.takeover ∨
                              op = IxOp.resolveMarket ∨
                                op = IxOp.claimResolved ∨
                                  op = IxOp.closeAccount ∨
                                    op = IxOp.claimReward ∨
                                      op = IxOp.setPortfolioMatcher ∨
                                        op = IxOp.tradeWithMatcher ∨
                                          op = IxOp.depositBuffer ∨
                                            op = IxOp.withdrawBuffer ∨ op = IxOp.closeMarket :=
    by
    have h_lem := @op_cases_non_initDex
    have h_lem_1 := @no_new_dex_createMarket
    have h_lem_2 := @no_new_dex_updateOracle
    have h_lem_3 := @no_new_dex_initPortfolio
    have h_lem_4 := @no_new_dex_withdrawCollateral
    have h_lem_5 := @no_new_dex_refreshLeg
    have h_lem_6 := @no_new_dex_liquidate
    have h_lem_7 := @no_new_dex_clearDeadLeg
    have h_lem_8 := @no_new_dex_trade
    have h_lem_9 := @no_new_dex_takeover
    have h_lem_10 := @no_new_dex_tradeWithMatcher
    have h_lem_11 := @no_new_dex_startWindDown
    have h_lem_12 := @no_new_dex_resolveMarket
    have h_lem_13 := @no_new_dex_claimResolved
    have h_lem_14 := @no_new_dex_closeAccount
    have h_lem_15 := @no_new_dex_setPortfolioMatcher
    have h_lem_16 := @no_new_dex_closeMarket
    have fwd :
      op = IxOp.createMarket ∨
        op = IxOp.updateOracle ∨
          op = IxOp.initPortfolio ∨
            op = IxOp.depositCollateral ∨
              op = IxOp.withdrawCollateral ∨
                op = IxOp.depositInsurance ∨
                  op = IxOp.withdrawInsurance ∨
                    op = IxOp.refreshLeg ∨
                      op = IxOp.trade ∨
                        op = IxOp.liquidate ∨
                          op = IxOp.clearDeadLeg ∨
                            op = IxOp.startWindDown ∨
                              op = IxOp.takeover ∨
                                op = IxOp.resolveMarket ∨
                                  op = IxOp.claimResolved ∨
                                    op = IxOp.closeAccount ∨
                                      op = IxOp.claimReward ∨
                                        op = IxOp.setPortfolioMatcher ∨
                                          op = IxOp.tradeWithMatcher ∨
                                            op = IxOp.depositBuffer ∨
                                              op = IxOp.withdrawBuffer ∨ op = IxOp.closeMarket :=
      op_cases_non_initDex op mem ne
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, ne_eq,
      forall_exists_index]
  have h_use := no_new_dex_payIn .portfolio
  have h_use_1 := no_new_dex_payIn .insurance
  have h_use_2 := no_new_dex_payIn .buffer
  have h_use_3 := no_new_dex_potPayout .insurance
  have h_use_4 := no_new_dex_potPayout .reward
  have h_use_5 := no_new_dex_potPayout .buffer
  by_cases h_case_8 : op = IxOp.createMarket
  · have h_lem := @no_new_dex_createMarket
    have h_lem_1 := @no_new_dex_updateOracle
    have h_lem_2 := @no_new_dex_initPortfolio
    have h_lem_3 := @no_new_dex_withdrawCollateral
    have h_lem_4 := @no_new_dex_refreshLeg
    have h_lem_5 := @no_new_dex_liquidate
    have h_lem_6 := @no_new_dex_clearDeadLeg
    have h_lem_7 := @no_new_dex_trade
    have h_lem_8 := @no_new_dex_takeover
    have h_lem_9 := @no_new_dex_tradeWithMatcher
    have h_lem_10 := @no_new_dex_startWindDown
    have h_lem_11 := @no_new_dex_resolveMarket
    have h_lem_12 := @no_new_dex_claimResolved
    have h_lem_13 := @no_new_dex_closeAccount
    have h_lem_14 := @no_new_dex_setPortfolioMatcher
    have h_lem_15 := @no_new_dex_closeMarket
    subst h_case_8
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, ne_eq, true_or]
  · have h_lem := @no_new_dex_createMarket
    have h_lem_1 := @no_new_dex_updateOracle
    have h_lem_2 := @no_new_dex_initPortfolio
    have h_lem_3 := @no_new_dex_withdrawCollateral
    have h_lem_4 := @no_new_dex_refreshLeg
    have h_lem_5 := @no_new_dex_liquidate
    have h_lem_6 := @no_new_dex_clearDeadLeg
    have h_lem_7 := @no_new_dex_trade
    have h_lem_8 := @no_new_dex_takeover
    have h_lem_9 := @no_new_dex_tradeWithMatcher
    have h_lem_10 := @no_new_dex_startWindDown
    have h_lem_11 := @no_new_dex_resolveMarket
    have h_lem_12 := @no_new_dex_claimResolved
    have h_lem_13 := @no_new_dex_closeAccount
    have h_lem_14 := @no_new_dex_setPortfolioMatcher
    have h_lem_15 := @no_new_dex_closeMarket
    simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, ne_eq, false_or]
    obtain ⟨w, h⟩ := mem
    cases h_eq with
    | inl h_1 =>
      subst h_1
      simp_all only
    | inr h_2 =>
      cases h_2 with
      | inl h_1 =>
        subst h_1
        simp_all only
      | inr h_3 =>
        cases h_3 with
        | inl h_1 =>
          subst h_1
          exact h_use
        | inr h_2 =>
          cases h_2 with
          | inl h_1 =>
            subst h_1
            simp_all only
          | inr h_3 =>
            cases h_3 with
            | inl h_1 =>
              subst h_1
              exact h_use_1
            | inr h_2 =>
              cases h_2 with
              | inl h_1 =>
                subst h_1
                exact h_use_3
              | inr h_3 =>
                cases h_3 with
                | inl h_1 =>
                  subst h_1
                  simp_all only
                | inr h_2 =>
                  cases h_2 with
                  | inl h_1 =>
                    subst h_1
                    simp_all only
                  | inr h_3 =>
                    cases h_3 with
                    | inl h_1 =>
                      subst h_1
                      simp_all only
                    | inr h_2 =>
                      cases h_2 with
                      | inl h_1 =>
                        subst h_1
                        simp_all only
                      | inr h_3 =>
                        cases h_3 with
                        | inl h_1 =>
                          subst h_1
                          simp_all only
                        | inr h_2 =>
                          cases h_2 with
                          | inl h_1 =>
                            subst h_1
                            simp_all only
                          | inr h_3 =>
                            cases h_3 with
                            | inl h_1 =>
                              subst h_1
                              simp_all only
                            | inr h_2 =>
                              cases h_2 with
                              | inl h_1 =>
                                subst h_1
                                simp_all only
                              | inr h_3 =>
                                cases h_3 with
                                | inl h_1 =>
                                  subst h_1
                                  simp_all only
                                | inr h_2 =>
                                  cases h_2 with
                                  | inl h_1 =>
                                    subst h_1
                                    exact h_use_4
                                  | inr h_3 =>
                                    cases h_3 with
                                    | inl h_1 =>
                                      subst h_1
                                      simp_all only
                                    | inr h_2 =>
                                      cases h_2 with
                                      | inl h_1 =>
                                        subst h_1
                                        simp_all only
                                      | inr h_3 =>
                                        cases h_3 with
                                        | inl h_1 =>
                                          subst h_1
                                          exact h_use_2
                                        | inr h_2 =>
                                          cases h_2 with
                                          | inl h_1 =>
                                            subst h_1
                                            exact h_use_5
                                          | inr h_3 =>
                                            subst h_3
                                            simp_all only

private theorem no_new_dex_all (op : UInt8) (ne : op ≠ IxOp.initDex) : NoNewDex op := by
  intro dep
  intro c
  intro c'
  intro metas
  intro sg
  intro data
  intro calls
  intro _
  intro _
  intro _
  intro _
  intro _
  intro dex
  intro _
  have h_lem := @no_new_dex_of_mem
  have h_lem_1 := @op_mem_rows
  rename_i a_3 a_4 a_5
  subst a_3
  simp_all only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, ne_eq, NoNewDex,
    forall_exists_index]
  (grind [NoNewDex, no_new_dex_of_mem, op_mem_rows])

private theorem vault_bump_of_eq {pid dex v1 v2 : Pubkey} {b1 b2 : UInt8} (hv : v2 = v1) (hb : b2 = b1)
    (h : CanonicalBump (InitDex.vaultSeeds dex) pid v1 b1) :
    CanonicalBump (InitDex.vaultSeeds dex) pid v2 b2 := by
  set_option tactic.hygienic false in cases h_case_24 : hv
  set_option tactic.hygienic false in cases h_case_25 : hb
  subst h_case_24 h_case_25
  simp_all only

private theorem dex_stays_bump {dep : Deployment} {a b : Chain} {e : TxEntry} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep a) (was : DexOf a dep.progId dex)
    (one : EntryStep dep a e b) :
    vaultOf b dex = vaultOf a dex ∧ (dexAt b dex).vaultBump = (dexAt a dex).vaultBump := by
  have h_adex : Audit.Never.ADexStays :=
    by
    have h_use := Never.rulesStay.2.1
    simp_all only [Never.ADexStays, Never.Next, ne_eq, and_imp]
    intro dep_1 dex_1 c c' e_1 a_1 a_2 a_3
    (grind [Audit.Never.ADexStays, Audit.Never.Next, Never.vaultOf])
  have h_use := reached
  have h_use_1 := was
  have h_use_2 := one
  simp_all only [Never.ADexStays, Never.Next, ne_eq, and_imp, vaultOf]
  (grind [Audit.Never.ADexStays, Audit.Never.Next, Never.vaultOf])

private theorem non_initDex_vault_address {dep : Deployment} {a b : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall} {dex : Pubkey}
    (reached : Reached Percolator.Core.program dep a) (ne : byteArrayRead data 0 ≠ IxOp.initDex)
    (one : EntryStep dep a (.ours metas sg data calls) b) (is : DexOf b dep.progId dex) :
    DexOf a dep.progId dex := by
  have h_lem := @no_new_dex_all
  have h_lem_1 := @Never.reached_numbered
  have h_lem_2 := @Never.reached_sane
  have h_lem_3 := @Never.opsStep
  have fwd : Never.Numbered a dep.progId := Never.reached_numbered h_lem_3 reached
  have fwd_1 : Never.Numbered a dep.progId ∧ ∀ (dex : Pubkey), Sane a dep.progId dex :=
    Never.reached_sane h_lem_3 reached
  have fwd_2 : NoNewDex (byteArrayRead data 0) := no_new_dex_all (byteArrayRead data 0) ne
  simp_all only [ne_eq, implies_true, imp_self, forall_const, and_self, not_false_eq_true]
  have fwd : Never.Numbered a dep.progId := Never.reached_numbered h_lem_3 reached
  have fwd_1 : Never.Numbered a dep.progId ∧ ∀ (dex : Pubkey), Sane a dep.progId dex :=
    Never.reached_sane h_lem_3 reached
  have fwd_2 : NoNewDex (byteArrayRead data 0) := no_new_dex_all (byteArrayRead data 0) ne
  simp_all only [implies_true, and_self, not_false_eq_true]
  apply h_lem
  (rotate_left 1;
    (focus { simp_all only
      });
    rotate_right 1)
  (rotate_left 1;
    (focus { simp_all only
      });
    rotate_right 1)
  (rotate_left 1;
    (focus {
        intro dex_1
        simp_all only
      });
    rotate_right 1)
  (rotate_left 3;
    (focus { (omega)
      });
    rotate_right 3)
  (rotate_left 2;
    (focus { exact one
      });
    rotate_right 2)
  (rotate_left 1;
    (focus { rfl
      });
    rotate_right 1)
  · simp_all only [not_false_eq_true]

private theorem quiet_dex_bump {pid : Pubkey} {a b : Chain} (q : Never.Quiet pid a b)
    (ih : ∀ dex, DexOf a pid dex →
      CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf a dex) (dexAt a dex).vaultBump)
    (dex : Pubkey) (is : DexOf b pid dex) :
    CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf b dex) (dexAt b dex).vaultBump := by
  have h_owner : (b.acctOrEmpty dex).owner = (a.acctOrEmpty dex).owner :=
    by
    have h_use := q.records pid dex (.inr (.inr is))
    simp_all only
  have h_data : (b.acctOrEmpty dex).data = (a.acctOrEmpty dex).data :=
    by
    have h_use := q.data dex (h_owner ▸ is.1) is.1
    simp_all only
  have h_c :
    (DexOf b pid dex ↔ DexOf a pid dex) ∧
      vaultOf b dex = vaultOf a dex ∧ (dexAt b dex).vaultBump = (dexAt a dex).vaultBump :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        (DexOf b x_0 dex ↔ DexOf a x_0 dex) ∧
          vaultOf b dex = vaultOf a dex ∧ (dexAt b dex).vaultBump = (dexAt a dex).vaultBump :=
      dexOf_congr h_owner h_data
    simp_all only [true_and]
    have fwd : CanonicalBump (InitDex.vaultSeeds dex) pid (vaultOf a dex) (dexAt a dex).vaultBump :=
      ih dex is
    simp_all only
    apply And.intro
    · with_reducible refine ((@h_use ?_).2).1
      exact pid
    · with_reducible refine ((@h_use ?_).2).2
      exact pid
  have h_use := vault_bump_of_eq h_c.2.1 h_c.2.2 (ih dex (h_c.1.mp is))
  simp_all only [iff_true]

private theorem ours_vault_address {dep : Deployment} {a b : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (reached : Reached Percolator.Core.program dep a)
    (one : EntryStep dep a (.ours metas sg data calls) b)
    (ih : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump)
    (dex : Pubkey) (is : DexOf b dep.progId dex) :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump := by
  have h_use :
    DexOf a dep.progId dex →
      DexOf a dep.progId dex →
        DexOf a dep.progId dex →
          CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex)
            (dexAt b dex).vaultBump :=
    fun (x_0 x_1 x_2 : DexOf a dep.progId dex) =>
    vault_bump_of_eq (dex_stays_bump reached x_0 one).left (dex_stays_bump reached x_1 one).right
      (ih dex x_2)
  have h_use_1 :
    byteArrayRead data 0 ≠ IxOp.initDex →
      byteArrayRead data 0 ≠ IxOp.initDex →
        byteArrayRead data 0 ≠ IxOp.initDex →
          CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex)
            (dexAt b dex).vaultBump :=
    fun (x_0 x_1 x_2 : byteArrayRead data 0 ≠ IxOp.initDex) =>
    vault_bump_of_eq
      (dex_stays_bump reached (non_initDex_vault_address reached x_0 one is) one).left
      (dex_stays_bump reached (non_initDex_vault_address reached x_1 one is) one).right
      (ih dex (non_initDex_vault_address reached x_2 one is))
  by_cases h_case_17 : byteArrayRead data 0 = IxOp.initDex
  · by_cases h_case_18 : DexOf a dep.progId dex
    · have h_lem := @initDex_vault_address
      have fwd :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump :=
        ih dex h_case_18
      have fwd_1 :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
        h_use h_case_18 h_case_18 h_case_18
      simp_all only [imp_self, ne_eq, not_true_eq_false, implies_true]
    · have h_lem := @initDex_vault_address
      have fwd :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
        initDex_vault_address reached h_case_17 one dex is h_case_18
      simp_all only [ne_eq, not_true_eq_false, imp_self, implies_true]
  · by_cases h_case_18 : DexOf a dep.progId dex
    · have h_lem := @initDex_vault_address
      have fwd :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump :=
        ih dex h_case_18
      have fwd_1 :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
        h_use h_case_18 h_case_18 h_case_18
      simp_all only [ne_eq, not_false_eq_true, imp_self]
    · have h_lem := @initDex_vault_address
      have fwd :
        CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
        h_use_1 h_case_17 h_case_17 h_case_17
      simp_all only [ne_eq, not_true_eq_false, imp_self, implies_true, not_false_eq_true]

private theorem other_vault_address {dep : Deployment} {a b : Chain} {p : Pubkey}
    (reached : Reached Percolator.Core.program dep a) (one : EntryStep dep a (.other p) b)
    (ih : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump) :
    ∀ dex, DexOf b dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump := by
  intro dex
  intro _
  have h_use := quiet_dex_bump (Never.quiet_other reached.2.1 one) ih
  rename_i a_1
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
    h_use dex a_1
  simp_all only

private theorem vault_address_entry {dep : Deployment} {a b : Chain} {e : TxEntry}
    (reached : Reached Percolator.Core.program dep a) (one : EntryStep dep a e b)
    (ih : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump) :
    ∀ dex, DexOf b dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump := by
  intro dex
  intro _
  set_option tactic.hygienic false in cases h_case_45 : e
  · have h_lem := @ours_vault_address
    have h_lem_1 := @other_vault_address
    rename_i a_1
    subst h_case_45
    have fwd :
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
      ours_vault_address reached one ih dex a_1
    simp_all only
  · have h_lem := @ours_vault_address
    have h_lem_1 := @other_vault_address
    rename_i a_1
    subst h_case_45
    have fwd :
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
      other_vault_address reached one ih dex a_1
    simp_all only

private theorem vault_address_reap {dep : Deployment} {a : Chain} (ne : dep.progId ≠ Pubkey.zero)
    (ih : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump) :
    ∀ dex, DexOf (reapZeroLamportAccounts a) dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId
        (vaultOf (reapZeroLamportAccounts a) dex) (dexAt (reapZeroLamportAccounts a) dex).vaultBump := by
  intro dex
  intro _
  have h_use := quiet_dex_bump (Never.quiet_reap ne) ih
  rename_i a_1
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf (reapZeroLamportAccounts a) dex)
      (dexAt (reapZeroLamportAccounts a) dex).vaultBump :=
    h_use dex a_1
  simp_all only [ne_eq]

private theorem vault_address_time {dep : Deployment} {a b : Chain} (accts : b.accts = a.accts)
    (ih : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump) :
    ∀ dex, DexOf b dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump := by
  intro dex
  intro _
  have h_use := quiet_dex_bump (Never.quiet_time accts) ih
  rename_i a_1
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
    h_use dex a_1
  simp_all only

private theorem reached_step {dep : Deployment} {c₀ a : Chain} {es : List TxEntry}
    (entry : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId)
    (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) (before : HistoryPath (EntryStep dep) c₀ es a) :
    Reached Percolator.Core.program dep a := by
  simp_all only [ne_eq, Reached, not_false_eq_true, exists_and_left, true_and]
  (grind [Reached])

private theorem reached_of_path {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (e : dep.entrypoint = Percolator.Core.program) (ne : dep.progId ≠ systemProgId) (c₀ : Chain)
    (hs : List TxEntry) (fresh : ∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId)
    (p1 : HistoryPath (EntryStep dep) c₀ hs a) (p2 : HistoryPath (EntryStep dep) a es b) :
    Reached Percolator.Core.program dep b := by
  have h_lem := @Never.path_append
  simp_all only [ne_eq, Reached, not_false_eq_true, exists_and_left, true_and]
  (grind [Reached, Never.path_append])

private theorem reached_entry {dep : Deployment} {a b : Chain} {e : TxEntry}
    (r : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) :
    Reached Percolator.Core.program dep b := by
  have h_lem := @reached_of_path
  have h_lem_1 := @HistoryPath.entry
  have h_lem_2 := @HistoryPath.nil
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := r
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  apply @h_lem
  · simp_all only
  · simp_all only [not_false_eq_true]
  intro k
  (rotate_left 1;
    (focus { exact h
      });
    rotate_right 1)
  simp_all only [not_false_eq_true]
  · apply @h_lem_1
    · exact step
    · apply @h_lem_2

private theorem reached_reap {dep : Deployment} {a : Chain} (r : Reached Percolator.Core.program dep a) :
    Reached Percolator.Core.program dep (reapZeroLamportAccounts a) := by
  have h_lem := @reached_of_path
  have h_lem_1 := @HistoryPath.reap
  have h_lem_2 := @HistoryPath.nil
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := r
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  apply @h_lem
  · simp_all only
  · simp_all only [not_false_eq_true]
  intro k
  (rotate_left 1;
    (focus { exact h
      });
    rotate_right 1)
  simp_all only [not_false_eq_true]
  · apply @h_lem_1
    apply @h_lem_2

private theorem reached_time {dep : Deployment} {a b : Chain} (r : Reached Percolator.Core.program dep a)
    (slot : a.slot.toNat ≤ b.slot.toNat) (accts : b.accts = a.accts) :
    Reached Percolator.Core.program dep b := by
  have h_lem := @reached_of_path
  have h_lem_1 := @HistoryPath.time
  have h_lem_2 := @HistoryPath.nil
  simp_all only [Reached, ne_eq, exists_and_left, not_false_eq_true, true_and]
  obtain ⟨left, right⟩ := r
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  apply @h_lem
  · simp_all only
  · simp_all only [not_false_eq_true]
  intro k
  (rotate_left 1;
    (focus { (omega)
      });
    rotate_right 1)
  simp_all only [not_false_eq_true]
  · apply @h_lem_1
    · (omega)
    · simp_all only
    · apply @h_lem_2

private def VaultAddrs (dep : Deployment) (c : Chain) : Prop :=
  ∀ dex, DexOf c dep.progId dex →
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump

private theorem vaultAddrs_entry {dep : Deployment} {a b : Chain} {e : TxEntry}
    (r : Reached Percolator.Core.program dep a) (step : EntryStep dep a e b) (h : VaultAddrs dep a) :
    VaultAddrs dep b := by
  intro dex
  intro _
  have h_lem := @vault_address_entry
  rename_i a_1
  simp_all only [VaultAddrs]
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
    vault_address_entry r step h dex a_1
  simp_all only

private theorem vaultAddrs_reap {dep : Deployment} {a : Chain} (ne : dep.progId ≠ Pubkey.zero)
    (h : VaultAddrs dep a) : VaultAddrs dep (reapZeroLamportAccounts a) := by
  intro dex
  intro _
  have h_lem := @vault_address_reap
  simp_all only [ne_eq, VaultAddrs, not_false_eq_true, implies_true]

private theorem vaultAddrs_time {dep : Deployment} {a b : Chain} (accts : b.accts = a.accts)
    (h : VaultAddrs dep a) : VaultAddrs dep b := by
  intro dex
  intro _
  have h_lem := @vault_address_time
  rename_i a_1
  simp_all only [VaultAddrs]
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
    vault_address_time accts h dex a_1
  simp_all only

private theorem reached_ne_zero {dep : Deployment} {c : Chain} (r : Reached Percolator.Core.program dep c) :
    dep.progId ≠ Pubkey.zero := by
  have h_use := r.2.1
  have h_use_1 := (by decide : systemProgId = Pubkey.zero)
  simp_all only [ne_eq, not_false_eq_true]

private theorem vaultAddrs_elim {dep : Deployment} {c : Chain} (h : VaultAddrs dep c) (dex : Pubkey)
    (is : DexOf c dep.progId dex) :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump := by
  simp_all only [VaultAddrs]

private theorem vaultAddrs_along {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) a es b) (r : Reached Percolator.Core.program dep a)
    (ih_a : VaultAddrs dep a) : VaultAddrs dep b := by
  have h_use := ih_a
  set_option tactic.hygienic false in induction path
  · have h_lem := @vaultAddrs_entry
    have h_lem_1 := @reached_entry
    have h_lem_2 := @vaultAddrs_reap
    have h_lem_3 := @reached_reap
    have h_lem_4 := @reached_ne_zero
    have h_lem_5 := @vaultAddrs_time
    have h_lem_6 := @reached_time
    have fwd : dep.progId ≠ Pubkey.zero := reached_ne_zero r
    simp_all only [ne_eq]
  · have h_lem := @vaultAddrs_entry
    have h_lem_1 := @reached_entry
    have h_lem_2 := @vaultAddrs_reap
    have h_lem_3 := @reached_reap
    have h_lem_4 := @reached_ne_zero
    have h_lem_5 := @vaultAddrs_time
    have h_lem_6 := @reached_time
    have fwd : dep.progId ≠ Pubkey.zero := reached_ne_zero r
    simp_all only [forall_const, ne_eq]
    (grind [vaultAddrs_entry, reached_entry, vaultAddrs_reap, reached_reap, reached_ne_zero,
        vaultAddrs_time, reached_time])
  · have h_lem := @vaultAddrs_entry
    have h_lem_1 := @reached_entry
    have h_lem_2 := @vaultAddrs_reap
    have h_lem_3 := @reached_reap
    have h_lem_4 := @reached_ne_zero
    have h_lem_5 := @vaultAddrs_time
    have h_lem_6 := @reached_time
    have fwd : dep.progId ≠ Pubkey.zero := reached_ne_zero r
    simp_all only [ne_eq, not_false_eq_true, forall_const]
  · have h_lem := @vaultAddrs_entry
    have h_lem_1 := @reached_entry
    have h_lem_2 := @vaultAddrs_reap
    have h_lem_3 := @reached_reap
    have h_lem_4 := @reached_ne_zero
    have h_lem_5 := @vaultAddrs_time
    have h_lem_6 := @reached_time
    have fwd : dep.progId ≠ Pubkey.zero := reached_ne_zero r
    simp_all only [forall_const, ne_eq]
    (grind [vaultAddrs_entry, reached_entry, vaultAddrs_reap, reached_reap, reached_ne_zero,
        vaultAddrs_time, reached_time])

private theorem vault_address_along {dep : Deployment} {a b : Chain} {es : List TxEntry}
    (path : HistoryPath (EntryStep dep) a es b) (r : Reached Percolator.Core.program dep a)
    (ih_a : ∀ dex, DexOf a dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf a dex) (dexAt a dex).vaultBump) :
    ∀ dex, DexOf b dep.progId dex →
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump := by
  intro dex
  intro _
  have h_use := vaultAddrs_elim (vaultAddrs_along path r ih_a)
  rename_i a_1
  have fwd :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf b dex) (dexAt b dex).vaultBump :=
    h_use dex a_1
  simp_all only

private theorem vault_address_of_reached {dep : Deployment} {c : Chain}
    (reached : Reached Percolator.Core.program dep c) : VaultAddrs dep c := by
  have h_nil : ∀ c₀, (∀ k, (c₀.acctOrEmpty k).owner ≠ dep.progId) → VaultAddrs dep c₀ :=
    by
    intro c₀
    intro _
    intro dex
    intro _
    have h_lem := @vaultAddrs_along
    have h_lem_1 := @reached_step
    have h_lem_2 := @HistoryPath.nil
    simp_all only [Reached, ne_eq, exists_and_left, DexOf, false_and]
  have h_lem := @vaultAddrs_along
  have h_lem_1 := @reached_step
  have h_lem_2 := @HistoryPath.nil
  simp_all only [Reached, ne_eq, exists_and_left, and_imp, forall_exists_index, not_false_eq_true,
    true_and]
  obtain ⟨left, right⟩ := reached
  obtain ⟨left_1, right⟩ := right
  obtain ⟨w, h⟩ := right
  obtain ⟨left_2, right⟩ := h
  obtain ⟨w_1, h⟩ := right
  have fwd : VaultAddrs dep w := h_nil w left_2
  have fwd_1 : Reached program dep c := reached_step left left_1 left_2 h
  simp_all only [not_false_eq_true, implies_true, Reached, ne_eq, exists_and_left, true_and]
  obtain ⟨w_2, h_1⟩ := fwd_1
  obtain ⟨left_3, right⟩ := h_1
  obtain ⟨w_3, h_1⟩ := right
  have fwd : VaultAddrs dep w_2 := h_nil w_2 left_3
  simp_all only [not_false_eq_true, implies_true]
  apply @h_lem
  · (omega)
  · simp_all only
  · simp_all only [not_false_eq_true]
  intro k
  (rotate_left 1;
    (focus { apply @h_lem_2
      });
    rotate_right 1)
  simp_all only [not_false_eq_true]
  · simp_all only [not_false_eq_true, implies_true]

/-- In every history the address of a vault is the one for the bump that its DEX stores.
Hint: induction over the history, like `HistoryMoney.money_reached`. `InitDex.ExactlyThisDex` gives it for a new DEX,
`Never.ADexStays` keeps it. -/
theorem vault_address {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump := by
  have h_use := vaultAddrs_elim (vault_address_of_reached reached) dex is
  simp_all only

/-- Proved: what `Payment.VaultReady` asks of the address. -/
theorem address_ready {pid dex vault : Pubkey} {bump : UInt8}
    (at_ : CanonicalBump (InitDex.vaultSeeds dex) pid vault bump) :
    ConcreteIsOffCurvePda vault ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes vault := by
  have spec := tryFindPda_some_spec _ _ (show tryFindPda (InitDex.vaultSeeds dex) (pubkeyToBytes pid) = _ from at_)
  refine ⟨?_, spec.2.2.1.symm⟩
  have off := spec.2.2.2.2.1
  change (!ed25519IsOnCurve vault) = true
  rw [ed25519IsOnCurve_eq_isOnCurveBytes]
  exact off

/-! ### Step 2: one withdrawal -/

/-- What a withdrawal needs of the chain, and keeps. It does not ask for `Reached`: a withdrawal is signed, and the
signer of an `Attempt` need not be one that `dep` allows. -/
structure Payable (c : Chain) (pid dex vault : Pubkey) : Prop where
  dexIs : DexOf c pid dex
  named : vaultOf c dex = vault
  sane : Sane c pid dex
  backed : VaultCovers c pid dex vault
  usable : Headline.VaultUsable c dex
  lives : (c.acctOrEmpty vault).lamports ≠ 0
  address : CanonicalBump (InitDex.vaultSeeds dex) pid vault (dexAt c dex).vaultBump
  order : TokenInOrder c dex

/-- Hint: `Never.staysSane`; the lamports are in `HistoryMoney.Safe` (`HistoryMoney.money_reached`). -/
theorem payable {dep : Deployment} {c : Chain} {dex : Pubkey} (reached : Reached Percolator.Core.program dep c)
    (is : DexOf c dep.progId dex) (only : OnlyItSigns dep (vaultOf c dex)) (order : TokenInOrder c dex) :
    Payable c dep.progId dex (vaultOf c dex) := by
  have h_sane : Sane c dep.progId dex :=
    by
    have h_use := Never.staysSane dep c dex reached is
    have h_lem := @Payable.mk
    simp_all only [ne_eq, forall_apply_eq_imp_iff]
  have h_safe : Never.Safe c dep.progId dex :=
    by
    have h_use := (HistoryMoneyAll.vaults_cover Never.opsStep reached).safe dex is only
    have h_lem := @Payable.mk
    simp_all only [Never.Safe, ne_eq, forall_apply_eq_imp_iff, not_false_eq_true, and_self]
  have h_addr :
    CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump :=
    by
    have h_lem := @vault_address
    have h_lem_1 := @Payable.mk
    have fwd :
      CanonicalBump (InitDex.vaultSeeds dex) dep.progId (vaultOf c dex) (dexAt c dex).vaultBump :=
      vault_address reached is
    simp_all only [Never.Safe, ne_eq, forall_apply_eq_imp_iff]
  have h_lem := @Payable.mk
  simp_all only [Never.Safe, ne_eq, forall_apply_eq_imp_iff, not_false_eq_true]

private theorem list_sum_zero (l : List Nat) (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  set_option tactic.hygienic false in induction l
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.sum_nil]
  ·
    simp_all only [List.mem_cons, true_or, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.sum_cons, Nat.add_zero]

private theorem sum_map_range_zero (n : Nat) (f : Nat → Nat) (h : ∀ j < n, f j = 0) :
    ((List.range n).map f).sum = 0 := by
  have h_lem := @list_sum_zero
  have h_lem_1 := @List.mem_map.{0, 0}
  have h_lem_2 := @List.mem_range
  simp_all only [List.mem_map, implies_true, List.mem_range, forall_exists_index, and_imp]

private theorem sumsExact_zero (data : ByteArray) (h : SumsExact data)
    (closed : ∀ j < MAX_LEGS.toNat, (positionIn data j).active ≠ 0 → (positionIn data j).side = SIDE_FLAT) :
    sumOf Rec.Leg.lockedMm data = 0 ∧ sumOf Rec.Leg.cachedIm data = 0 := by
  have h1 :
    ∀ j < MAX_LEGS.toNat,
      (if (positionIn data j).active = 0 then 0 else (positionIn data j).lockedMm.toNat) = 0 :=
    by
    intro j
    intro _
    simp_all only [SumsExact, sumOf, ne_eq, not_false_eq_true, or_true, UInt64.toNat_zero, ite_self]
  have h2 :
    ∀ j < MAX_LEGS.toNat,
      (if (positionIn data j).active = 0 then 0 else (positionIn data j).cachedIm.toNat) = 0 :=
    by
    intro j
    intro _
    rename_i a
    have fwd :
      (if (positionIn data j).active = 0 then 0 else (positionIn data j).lockedMm.toNat) = 0 :=
      h1 j a
    simp_all only [SumsExact, sumOf, ne_eq, not_false_eq_true, or_true, UInt64.toNat_zero, ite_self,
      implies_true]
  have h_use :=
    sum_map_range_zero MAX_LEGS.toNat
      (fun j => if (positionIn data j).active = 0 then 0 else (positionIn data j).lockedMm.toNat) h1
  have h_use_1 :=
    sum_map_range_zero MAX_LEGS.toNat
      (fun j => if (positionIn data j).active = 0 then 0 else (positionIn data j).cachedIm.toNat) h2
  simp_all only [ne_eq, ite_eq_left_iff, sumOf, and_self]

private theorem ui64_eq_zero {x : UInt64} (h : x.toNat = 0) : x = 0 := by
  have h_use : ∀ (x_0 x_1 : UInt64), x_0.toNat = x_1.toNat → x_0 = x_1 :=
    fun (x_0 x_1 : UInt64) (x_2 : x_0.toNat = x_1.toNat) => UInt64.toNat_inj.mp x_2
  (grind [])

/-- Without an open position nothing is locked and no margin is needed. Hint: `Sane`, there `SumsExact`. -/
theorem nothing_locked {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (is : PortfolioOf c pid dex p)
    (closed : NoOpenPosition c p) : (portfolioAt c p).totalLockedMm = 0 ∧ (portfolioAt c p).totalIm = 0 := by
  have h_closed :
    ∀ j < MAX_LEGS.toNat,
      (positionIn (c.acctOrEmpty p).data j).active ≠ 0 →
        (positionIn (c.acctOrEmpty p).data j).side = SIDE_FLAT :=
    by
    intro j
    intro _
    intro _
    have h_use := (by decide : MAX_LEGS.toNat = 8)
    have h_lem := @List.mem_filter.{0}
    have h_lem_1 := @List.mem_map.{0, 0}
    have h_lem_2 := @List.mem_range
    have h_lem_3 := @ui64_eq_zero
    simp_all only [NoOpenPosition, positions, ne_eq, decide_not, Bool.not_eq_eq_eq_not,
      Bool.not_true, decide_eq_false_iff_not, and_imp, forall_exists_index,
      forall_apply_eq_imp_iff₂, List.mem_filter, implies_true, List.mem_map, List.mem_range,
      not_false_eq_true]
  have h_sums :
    sumOf Rec.Leg.lockedMm (c.acctOrEmpty p).data = 0 ∧
      sumOf Rec.Leg.cachedIm (c.acctOrEmpty p).data = 0 :=
    by
    have h_use := sane.2.1 p is
    have h_lem := @sumsExact_zero
    have h_lem_1 := @ui64_eq_zero
    simp_all only [ne_eq, SumsExact, UInt64.toNat_zero, Nat.reducePow, and_imp, and_self,
      implies_true, not_false_eq_true]
  have h_use := sane.2.1 p is
  have h_lem := @ui64_eq_zero
  simp_all only [ne_eq, SumsExact, UInt64.toNat_zero, Nat.reducePow, portfolioAt, and_self]

private theorem readByte_cons_u64 (op : UInt8) (v : UInt64) (i : Nat) (hi : i < 8) :
    (u64ToLeBytes v)[i]? = some (byteArrayRead ⟨⟨op :: u64ToLeBytes v⟩⟩ (1 + i)) := by
  set_option tactic.hygienic false in
    cases h_case_17 : (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7)
  · subst h
    simp_all only [Nat.zero_ne_one, reduceCtorEq, or_self, or_false, u64ToLeBytes, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, getElem?_pos, List.getElem_cons_zero,
      byteArrayRead, Nat.add_zero, Option.some.injEq]
    simp_all only [Nat.zero_lt_succ]
    rfl
  · simp_all only [or_true, u64ToLeBytes, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, getElem?_pos, byteArrayRead, Option.some.injEq]
    cases h with
    | inl h_1 =>
      subst h_1
      simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
      simp_all only [Nat.reduceLT]
      rfl
    | inr h_2 =>
      cases h_2 with
      | inl h =>
        subst h
        simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
        simp_all only [Nat.reduceLT]
        rfl
      | inr h_1 =>
        cases h_1 with
        | inl h =>
          subst h
          simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
          simp_all only [Nat.reduceLT]
          rfl
        | inr h_2 =>
          cases h_2 with
          | inl h =>
            subst h
            simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
            simp_all only [Nat.reduceLT]
            rfl
          | inr h_1 =>
            cases h_1 with
            | inl h =>
              subst h
              simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
              simp_all only [Nat.reduceLT]
              rfl
            | inr h_2 =>
              cases h_2 with
              | inl h =>
                subst h
                simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
                simp_all only [Nat.reduceLT]
                rfl
              | inr h_1 =>
                subst h_1
                simp_all only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd]
                simp_all only [Nat.lt_add_one]
                rfl

private theorem readU64_cons (op : UInt8) (v : UInt64) :
    byteArrayReadU64 ⟨⟨op :: u64ToLeBytes v⟩⟩ 1 = v := by
  have h_use :=
    InitDex.word_back
      (serializeTxWithCpi (WitnessAuto.mkChain 0 []) [] [] ByteArray.empty Pubkey.zero
        defaultCpiHandler)
      ⟨⟨op :: u64ToLeBytes v⟩⟩ 1 v (readByte_cons_u64 op v)
  simp_all only

private def withdrawIx (v : UInt64) : ByteArray := ⟨⟨IxOp.withdrawCollateral :: u64ToLeBytes v⟩⟩

private theorem withdrawIx_size (v : UInt64) : (withdrawIx v).size = 9 := by
  simp_all only [ByteArray.size, withdrawIx, u64ToLeBytes, List.size_toArray, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd]

private theorem withdrawIx_opcode (v : UInt64) :
    0 < (withdrawIx v).size ∧ byteArrayRead (withdrawIx v) 0 = IxOp.withdrawCollateral := by
  apply And.intro
  · (grind [withdrawIx, byteArrayRead, ByteArray.size, u64ToLeBytes])
  · rfl

private theorem withdrawIx_amount (v : UInt64) : byteArrayReadU64 (withdrawIx v) 1 = v := by
  have h_lem := @readU64_cons
  simp_all only [withdrawIx]

private def withdrawMetas (dex p owner to mint vault : Pubkey) : List TxAccMeta :=
  [⟨dex, false⟩, ⟨p, true⟩, ⟨owner, false⟩, ⟨to, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩]

private theorem withdrawMetas_length (dex p owner to mint vault : Pubkey) :
    (withdrawMetas dex p owner to mint vault).length = 7 := by
  simp_all only [withdrawMetas, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]

private theorem withdrawCall_fits {c : Chain} {dex : Pubkey} (order : TokenInOrder c dex)
    (p owner to vault : Pubkey) (v : UInt64) :
    AgaveTxBounds c (withdrawMetas dex p owner to (dexAt c dex).quoteMint vault) [owner] (withdrawIx v) := by
  have h_use := order.sizes
  have h_use_1 := (by decide : 7 ≤ MAX_TX_ACCOUNTS)
  have h_use_2 := (by decide : 9 ≤ PACKET_DATA_SIZE)
  have h_lem := @TxBuilderAuto.agaveTxBounds_of_slot_sizes
  have h_lem_1 := @withdrawMetas_length
  have h_lem_2 := @withdrawIx_size
  simp_all only [implies_true]

private def withdrawCall (c : Chain) (pid dex vault p to : Pubkey) (ready : Payable c pid dex vault) :
    Withdraw.Call :=
  { c
    pid
    sg := [(portfolioAt c p).owner]
    ix := withdrawIx (portfolioAt c p).capital
    metas := withdrawMetas dex p (portfolioAt c p).owner to (dexAt c dex).quoteMint vault
    cpi := defaultCpiHandler
    linked := []
    returns := fun _ _ => none
    enough := Nat.le_of_eq (withdrawMetas_length _ _ _ _ _ _).symm
    fits := withdrawCall_fits ready.order p (portfolioAt c p).owner to vault (portfolioAt c p).capital
    opcode := withdrawIx_opcode (portfolioAt c p).capital
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _
    unlinked := unlinked_nil }

private theorem withdrawCall_after_slot (d : Withdraw.Call) (ok : d.ok) : d.after.slot = d.c.slot := by
  have h_eq : d.after = removeEmptied d.c d.committed :=
    by
    have h_use := d.after_eq ok
    simp_all only [removeEmptied, Attempt.committed, commitIx]
  set_option tactic.hygienic false in cases h_case_62 : ok
  subst h_case_62
  simp_all only [removeEmptied, Attempt.committed, commitIx]

private theorem txAccSpecs_exec (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    {j : Nat} (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false) :
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isExecutable =
      if (c.acctOrEmpty (ms[j]'hj).key).executable then 1 else 0 := by
  have h_use := (txAccSpecs_nonDup_fields c ms sg hj hnd).2.2.2.2.2.1
  simp_all only

private theorem commitIx_exec_at (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (sPost : SvmState)
    (j : Nat) (hj : j < ms.length)
    (hnd : ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isDup = false)
    (hr : (commitIx c ms sg sPost).accts (ms[j]'hj).key =
      some (readChainAcctFromSlot sPost (ms[j]'hj).key (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isExecutable != 0))) :
    ((commitIx c ms sg sPost).acctOrEmpty (ms[j]'hj).key).executable =
      (c.acctOrEmpty (ms[j]'hj).key).executable := by
  have h_exec :
    ((txAccSpecs c ms sg)[j]'(txAccSpecs_length c ms sg ▸ hj)).isExecutable =
      if (c.acctOrEmpty (ms[j]'hj).key).executable then 1 else 0 :=
    by
    have h_use := txAccSpecs_exec c ms sg hj hnd
    simp_all only [readChainAcctFromSlot, Chain.acctOrEmpty]
  set_option tactic.hygienic false in cases h_case_5 : c.accts (ms[j]'hj).key
  ·
    simp_all only [readChainAcctFromSlot, Chain.acctOrEmpty, Bool.false_eq_true, ↓reduceIte,
      bne_self_eq_false]
  · simp_all only [readChainAcctFromSlot, Chain.acctOrEmpty]
    (grind [Chain.acctOrEmpty, readChainAcctFromSlot])

private theorem commitIx_exec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {sPost : SvmState}
    {k : Pubkey} : ((commitIx c ms sg sPost).acctOrEmpty k).executable = (c.acctOrEmpty k).executable := by
  have h_use := commitIx_exec_at c ms sg sPost
  set_option tactic.hygienic false in cases h_case_7 : commitIx_accts_cases c ms sg sPost k
  · set_option tactic.hygienic false in cases h_case_10 : c.accts k
    ·
      simp_all only [Chain.acctOrEmpty, reduceCtorEq, and_false, exists_false, exists_const,
        or_false]
    · simp_all only [Chain.acctOrEmpty, Option.some.injEq, true_or]
  · set_option tactic.hygienic false in cases h_case_10 : c.accts k
    · simp_all only [Chain.acctOrEmpty, or_true]
      simp_all only
      obtain ⟨w, h⟩ := h
      obtain ⟨w_1, h⟩ := h
      obtain ⟨left, right⟩ := h
      obtain ⟨left_1, right⟩ := right
      obtain ⟨left_2, right⟩ := right
      subst left
      simp_all only
    · simp_all only [Chain.acctOrEmpty, or_true]
      simp_all only
      obtain ⟨w, h⟩ := h
      obtain ⟨w_1, h⟩ := h
      obtain ⟨left, right⟩ := h
      obtain ⟨left_1, right⟩ := right
      obtain ⟨left_2, right⟩ := right
      subst left
      simp_all only

private theorem withdrawCall_after_exec {d : Withdraw.Call} (ok : d.ok) {k : Pubkey}
    (nonExec : (d.c.acctOrEmpty k).executable = false) : (d.after.acctOrEmpty k).executable = false := by
  have h_comm : (d.committed.acctOrEmpty k).executable = (d.c.acctOrEmpty k).executable :=
    by
    set_option tactic.hygienic false in cases h_case_23 : ok
    have h_lem := @commitIx_exec
    subst h_case_23
    simp_all only [Chain.acctOrEmpty, Attempt.committed]
  have h_eq : d.after = removeEmptied d.c d.committed :=
    by
    have h_use := d.after_eq ok
    simp_all only [Chain.acctOrEmpty, removeEmptied]
  set_option tactic.hygienic false in cases h_case_29 : d.committed.accts k
  · simp_all only [Chain.acctOrEmpty, removeEmptied]
  · simp_all only [Chain.acctOrEmpty, removeEmptied]
    (grind [removeEmptied, Chain.acctOrEmpty])

private theorem withdrawCall_keys (c : Chain) (pid dex vault p to : Pubkey) (ready : Payable c pid dex vault) :
    let d := withdrawCall c pid dex vault p to ready
    d.dex.key = dex ∧ d.pfl.key = p ∧ d.owner.key = (portfolioAt c p).owner ∧ d.dest.key = to ∧
    d.mint.key = (dexAt c dex).quoteMint ∧ d.vault.key = vault ∧ d.token.key = splTokenProgId := by
  intro d
  simp_all only [withdrawCall, Impl.Withdraw.Withdraw.count, withdrawMetas, d]
  apply And.intro
  · rfl
  · apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · apply And.intro
        · rfl
        · apply And.intro
          · rfl
          · apply And.intro
            · rfl
            · rfl

private theorem withdrawCall_old (c : Chain) (pid dex vault p to : Pubkey) (ready : Payable c pid dex vault) :
    let d := withdrawCall c pid dex vault p to ready
    d.dex.old = c.acctOrEmpty dex ∧ d.pfl.old = c.acctOrEmpty p ∧
    d.owner.old = c.acctOrEmpty (portfolioAt c p).owner ∧ d.dest.old = c.acctOrEmpty to ∧
    d.mint.old = c.acctOrEmpty (dexAt c dex).quoteMint ∧ d.vault.old = c.acctOrEmpty vault ∧
    d.token.old = c.acctOrEmpty splTokenProgId := by
  intro d
  simp_all only [withdrawCall, Impl.Withdraw.Withdraw.count, withdrawMetas, d]
  apply And.intro
  · rfl
  · apply And.intro
    · rfl
    · apply And.intro
      · rfl
      · apply And.intro
        · rfl
        · apply And.intro
          · rfl
          · apply And.intro
            · rfl
            · rfl

private theorem withdrawCall_c_pid_ix (c : Chain) (pid dex vault p to : Pubkey)
    (ready : Payable c pid dex vault) :
    let d := withdrawCall c pid dex vault p to ready
    d.c = c ∧ d.pid = pid ∧ d.sg = [(portfolioAt c p).owner] ∧ d.ix = withdrawIx (portfolioAt c p).capital := by
  intro d
  simp_all only [withdrawCall, and_self, d]

private theorem withdrawCall_reads (c : Chain) (pid dex vault p to : Pubkey)
    (ready : Payable c pid dex vault) :
    let d := withdrawCall c pid dex vault p to ready
    d.dex.before = dexAt c dex ∧ d.pfl.before = portfolioAt c p := by
  intro d
  have h_use := withdrawCall_old c pid dex vault p to ready
  simp_all only [Withdraw.Call.dex, withdrawCall, portfolioAt, dexAt, Impl.Withdraw.Withdraw.dex,
    Fin.isValue, Withdraw.Call.pfl, Impl.Withdraw.Withdraw.pfl, AttemptAccount.before, d]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right⟩ := right
  apply And.intro
  · rfl
  · rfl

private theorem metaIsWritable_pair {k a : Pubkey} {w : Bool} {ms : List TxAccMeta}
    (h : a = k ∧ w = true ∨ metaIsWritable ms k = true) : metaIsWritable (⟨a, w⟩ :: ms) k = true := by
  have h_lem := @List.any_cons.{0}
  have h_lem_1 := @Bool.or_eq_true
  have h_lem_2 := @Bool.and_eq_true
  have h_lem_3 := @beq_iff_eq.{0}
  have fwd : (k == k) = true ↔ k = k := beq_iff_eq
  have fwd_1 : (w == w) = true ↔ w = w := beq_iff_eq
  have fwd_2 : (ms == ms) = true ↔ ms = ms := beq_iff_eq
  have fwd_3 : (a == a) = true ↔ a = a := beq_iff_eq
  have fwd_4 : (k == a) = true ↔ k = a := beq_iff_eq
  have fwd_5 : (a == k) = true ↔ a = k := beq_iff_eq
  simp_all only [metaIsWritable, List.any_eq_true, List.any_cons, implies_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, BEq.rfl]

private theorem withdrawCall_privs (c : Chain) (pid dex vault p to : Pubkey) (ready : Payable c pid dex vault)
    (nodup : [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vault, splTokenProgId].Nodup) :
    let d := withdrawCall c pid dex vault p to ready
    ((d.metas.take Impl.Withdraw.Withdraw.count).map (·.key)).Nodup ∧ d.pfl.writable ∧ d.dest.writable ∧
    d.vault.writable ∧ d.owner.signed := by
  intro d
  have h_use := (withdrawCall_keys c pid dex vault p to ready)
  have h_lem := @metaIsWritable_pair
  simp_all only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_self, and_true, withdrawCall,
    Impl.Withdraw.Withdraw.count, withdrawMetas, Attempt.account, Attempt.accountAt,
    Impl.Withdraw.Withdraw.dex, Fin.isValue, Fin.val_zero, List.getElem_cons_zero, or_self,
    Withdraw.Call.pfl, Impl.Withdraw.Withdraw.pfl, Fin.val_one, List.getElem_cons_succ,
    Bool.false_eq_true, true_or, or_true, Withdraw.Call.owner, Impl.Withdraw.Withdraw.owner,
    Fin.val_two, Withdraw.Call.dest, Impl.Withdraw.Withdraw.dest, Impl.Withdraw.Withdraw.mint,
    Withdraw.Call.vault, Impl.Withdraw.Withdraw.vault, Impl.Withdraw.Withdraw.token, true_and,
    Bool.forall_bool, and_false, false_or, List.take_succ_cons, List.take_nil, List.map_cons,
    List.map_nil, d]
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := h_use
  obtain ⟨left, right_2⟩ := left
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_2, right_3⟩ := left_2
  obtain ⟨left_5, right⟩ := right
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_3⟩ := right_3
  obtain ⟨left_5, right_4⟩ := left_5
  obtain ⟨left_9, right⟩ := right
  obtain ⟨left_10, right_2⟩ := right_2
  obtain ⟨left_11, right_3⟩ := right_3
  obtain ⟨left_12, right_4⟩ := right_4
  obtain ⟨left_9, right_5⟩ := left_9
  obtain ⟨left_13, right⟩ := right
  obtain ⟨left_14, right_2⟩ := right_2
  obtain ⟨left_15, right_3⟩ := right_3
  obtain ⟨left_16, right_4⟩ := right_4
  obtain ⟨left_17, right_5⟩ := right_5
  obtain ⟨left_13, right_6⟩ := left_13
  apply And.intro
  · (grind [metaIsWritable_pair, withdrawCall, withdrawMetas, Attempt.account, Attempt.accountAt])
  · with_reducible refine (@h_lem _ _).1 ?_
    with_reducible refine (@h_lem _ _).2 ?_
    simp_all only [Fin.isValue, false_or]
    (grind [metaIsWritable_pair, withdrawCall, withdrawMetas, Attempt.account, Attempt.accountAt])

private theorem withdrawCall_amount (c : Chain) (pid dex vault p to : Pubkey) (ready : Payable c pid dex vault) :
    (withdrawCall c pid dex vault p to ready).amount = (portfolioAt c p).capital := by
  have h_use := withdrawIx_amount (portfolioAt c p).capital
  simp_all only [Withdraw.Call.amount, withdrawCall]

private theorem withdrawCall_positions_nil {c : Chain} {pid dex vault p to : Pubkey}
    (ready : Payable c pid dex vault) (closed : NoOpenPosition c p) :
    (withdrawCall c pid dex vault p to ready).positions = [] := by
  have h_use := (withdrawCall_keys c pid dex vault p to ready).2.1
  have h_lem := @List.filter_eq_nil_iff.{0}
  simp_all only [NoOpenPosition, List.filter_eq_nil_iff, Bool.not_eq_true, implies_true,
    Withdraw.Call.positions, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, Decidable.not_not]
  intro a a_1
  apply closed
  exact a_1

private theorem withdrawCall_debit {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) : (portfolioAt c p).capital.toNat ≤ (c.acctOrEmpty vault).splAmount.toNat := by
  have h_owed : owedByAll c pid dex [p] ≤ tokens c vault :=
    by
    have h_use := ready.backed [p] (by simp : ([p] : List Pubkey).Nodup)
    simp_all only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  have h_eq :
    owedBy c pid dex p = (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat :=
    by
    have h_use :
      ∀ {x_0 : Pubkey},
        owedBy c pid x_0 p =
          if dex = x_0 then (portfolioAt c p).capital.toNat + (portfolioAt c p).totalLockedMm.toNat
          else 0 :=
      Booked.owedBy_portfolio is
    simp_all only [owedByAll, List.map_cons, ↓reduceIte, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, Nat.add_left_cancel_iff]
  have h_tok : tokens c vault = (c.acctOrEmpty vault).splAmount.toNat :=
    by
    have h_use := Booked.tokens_eq (.inl ready.usable.1.1)
    have h_use_1 := ready.named
    subst h_use_1
    simp_all only [vaultOf, owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
  simp_all only [owedByAll, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    ge_iff_le]
  (omega)

private theorem withdrawCall_funded {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (can : CanReceive c dex p to) :
    FundedTransfer (c.acctOrEmpty vault) (c.acctOrEmpty to) (portfolioAt c p).capital := by
  have h_nat : (c.acctOrEmpty vault).splIsNative = 0 :=
    by
    have h_use := ready.usable.2.2.2.2.2
    have h_use_1 := ready.named
    subst h_use_1
    simp_all only [vaultOf]
  have h_use := ready.lives
  have h_use_1 := can.lives.1
  simp_all only [ne_eq, FundedTransfer, not_false_eq_true, not_true_eq_false, false_implies,
    and_self]

private theorem withdrawCall_after_dex {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key) :
    d.after.acctOrEmpty d.dex.key = d.c.acctOrEmpty d.dex.key := by
  have h_use :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.pfl.key, d.dest.key, d.vault.key] →
        (Attempt.after d).acctOrEmpty x_0 = d.c.acctOrEmpty x_0 :=
    d.after_of_onlyChanges ok (Proofs.Withdraw.nothingElseChanges d ok).1
  have h_use_1 := can.differ
  have h_use_2 := ready.named
  simp_all only [List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp, vaultOf,
    List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true]

private theorem withdrawCall_after_mint {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key) :
    d.after.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key := by
  have h_mint : d.mint.key = d.dex.before.quoteMint :=
    by
    have h_use := (Proofs.Withdraw.allowed_of_ok d ok).1.2.2.2.2.2.2.2.2.2.2.2.1
    simp_all only [Withdraw.Call.dex, Attempt.account, Attempt.accountAt, Fin.val_zero, Fin.val_one,
      AttemptAccount.before]
  have h_use :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.pfl.key, d.dest.key, d.vault.key] →
        (Attempt.after d).acctOrEmpty x_0 = d.c.acctOrEmpty x_0 :=
    d.after_of_onlyChanges ok (Proofs.Withdraw.nothingElseChanges d ok).1
  have h_use_1 := can.differ
  have h_use_2 := ready.named
  apply @h_use
  apply Not.intro
  intro a
  (simp only [vaultOf, Withdraw.Call.dex, Attempt.account, Attempt.accountAt, AttemptAccount.before,
      AttemptAccount.old, dexAt] at *)
  (grind [vaultOf, Attempt.account, Attempt.accountAt, AttemptAccount.before, dexAt])

private theorem withdrawCall_vault_usable {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key)
    (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (moved : Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount) :
    Headline.VaultUsable d.after d.dex.key := by
  have h_dex : d.after.acctOrEmpty d.dex.key = d.c.acctOrEmpty d.dex.key :=
    by
    have h_use := withdrawCall_after_dex ok ready can
    simp_all only
  have h_del : d.vault.old.splDelegateOpt = 0 :=
    by
    have h_use := ready.usable.2.2.2.1
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_nat : d.vault.old.splIsNative = 0 :=
    by
    have h_use := ready.usable.2.2.2.2.2
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_same : Never.SameVault d.vault.old (d.after.acctOrEmpty d.vault.key) :=
    by
    have h_use := HistoryMoneyPayments.sameVault_of (moved.sourceByOwner h_del) h_nat
    exact h_use
  have h_use := ready.usable
  have h_use_1 := ready.named
  have h_use_2 := h_same.init
  have h_use_3 := h_same.mint
  have h_use_4 := h_same.owner
  have h_use_5 := h_same.delegate
  have h_use_6 := h_same.close
  have h_use_7 := h_same.native
  simp_all only [Headline.VaultUsable, dexAt, vaultOf, and_true, true_and]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  obtain ⟨left_3, right⟩ := right
  obtain ⟨left_4, right⟩ := right
  apply And.intro
  · apply h_use_2
    exact left
  · apply And.intro
    · exact left_1
    · apply And.intro
      · exact left_2
      · exact left_4

private theorem withdrawCall_tokenInOrder {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (moved : Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount) :
    TokenInOrder d.after d.dex.key := by
  have h_dex : d.after.acctOrEmpty d.dex.key = d.c.acctOrEmpty d.dex.key :=
    by
    have h_use := withdrawCall_after_dex ok ready can
    simp_all only
  have h_mint : d.after.acctOrEmpty d.mint.key = d.c.acctOrEmpty d.mint.key :=
    by
    have h_use := withdrawCall_after_mint ok ready can
    simp_all only
  have h_mint_key : d.mint.key = (dexAt d.c d.dex.key).quoteMint :=
    by
    have h_use := (Proofs.Withdraw.allowed_of_ok d ok).1.2.2.2.2.2.2.2.2.2.2.2.1
    simp_all only [Withdraw.Call.dex, Attempt.account, Attempt.accountAt, Fin.val_zero, Fin.val_one,
      AttemptAccount.before, dexAt]
  have h_del : d.vault.old.splDelegateOpt = 0 :=
    by
    have h_use := ready.usable.2.2.2.1
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_nat : d.vault.old.splIsNative = 0 :=
    by
    have h_use := ready.usable.2.2.2.2.2
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_exec : (d.after.acctOrEmpty d.vault.key).executable = false :=
    by
    have h_use := withdrawCall_after_exec ok (ready.named ▸ ready.order.vault)
    simp_all only [dexAt]
  have h_sz : ∀ k, (d.after.acctOrEmpty k).data.size ≤ MAX_PERMITTED_DATA_LENGTH :=
    by
    intro k
    have h_use := ready.order.sizes
    have h_use_1 := (Proofs.Withdraw.yourFreeMoneyPays d ok).2.1.2.2
    have h_use_2 := moved.destinationBytes.2.1
    have h_use_3 := (moved.sourceByOwner h_del).2.1
    have h_use_4 :
      ∀ {x_0 : Pubkey},
        ¬x_0 ∈ [d.pfl.key, d.dest.key, d.vault.key] →
          (Attempt.after d).acctOrEmpty x_0 = d.c.acctOrEmpty x_0 :=
      d.after_of_onlyChanges ok (Proofs.Withdraw.nothingElseChanges d ok).1
    by_cases h_case_37 : k = d.pfl.key
    · by_cases h_case_38 : k = d.dest.key
      · by_cases h_case_39 : k = d.vault.key
        · subst h_case_37
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
        · subst h_case_37
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
      · by_cases h_case_39 : k = d.vault.key
        · subst h_case_37
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
        · subst h_case_37
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp]
    · by_cases h_case_38 : k = d.dest.key
      · by_cases h_case_39 : k = d.vault.key
        · subst h_case_38
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
            not_false_eq_true]
        · subst h_case_38
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
            not_false_eq_true]
      · by_cases h_case_39 : k = d.vault.key
        · subst h_case_39
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
            not_false_eq_true]
        ·
          simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, Withdraw.Call.pfl,
            Fin.val_one, dexAt, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
            not_false_eq_true]
  have h_use := ready.order.mint
  have h_use_1 := ready.named
  have h_use_2 := h_exec
  have h_use_3 := h_sz
  simp_all only [dexAt, implies_true, vaultOf]
  obtain ⟨left, right⟩ := h_use
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  (grind [TokenInOrder, vaultOf, dexAt])

private theorem withdrawCall_basic {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) (some_ : free c p ≠ 0)
    (can : CanReceive c dex p to) : (withdrawCall c pid dex vault p to ready).Basic := by
  have h_nodup :
    [dex, p, (portfolioAt c p).owner, to, (dexAt c dex).quoteMint, vault, splTokenProgId].Nodup :=
    by
    have h_use := can.differ
    have h_use_1 := ready.named
    subst h_use_1
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      free, ne_eq, vaultOf, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true, or_self]
  have h_amt : (withdrawCall c pid dex vault p to ready).amount = (portfolioAt c p).capital :=
    by
    have h_use := withdrawCall_amount c pid dex vault p to ready
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      free, ne_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_lock : (portfolioAt c p).totalLockedMm = 0 :=
    by
    have h_use := (nothing_locked ready.sane is closed).1
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      free, ne_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_live_dex : (c.acctOrEmpty dex).lamports ≠ 0 :=
    by
    have h_use := ready.sane.2.2.2 dex (.inl ⟨rfl, ready.dexIs⟩)
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      free, ne_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_live_pfl : (c.acctOrEmpty p).lamports ≠ 0 :=
    by
    have h_use := ready.sane.2.2.2 p (.inr (.inr is))
    simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
      free, ne_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_use := withdrawCall_c_pid_ix c pid dex vault p to ready
  have h_use_1 := withdrawCall_reads c pid dex vault p to ready
  have h_use_2 := withdrawCall_keys c pid dex vault p to ready
  have h_use_3 := withdrawCall_old c pid dex vault p to ready
  have h_use_4 := withdrawCall_privs c pid dex vault p to ready h_nodup
  have h_use_5 := withdrawIx_size (portfolioAt c p).capital
  have h_use_6 := ready.dexIs
  have h_use_7 := is
  have h_use_8 := ready.named
  have h_use_9 := can.lives.1
  have h_use_10 := ready.lives
  have h_use_11 := some_
  have h_use_12 := (portfolioAt c p).capital.toNat_lt
  subst h_use_8
  simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
    free, ne_eq, DexOf, and_self, not_false_eq_true, vaultOf, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, List.map_take,
    Withdraw.Call.Basic, Std.le_refl, IsRecord, Payment.TokenProgramAllowed, Withdraw.Call.stays,
    Nat.sub_self, UInt64.toNat_zero, Nat.add_zero, Nat.zero_lt_succ, true_and, gt_iff_lt]
  obtain ⟨left, right⟩ := is
  obtain ⟨left_1, right_1⟩ := h_use_6
  obtain ⟨left_2, right_2⟩ := h_nodup
  obtain ⟨left_3, right_3⟩ := h_use
  obtain ⟨left_4, right_4⟩ := h_use_1
  obtain ⟨left_5, right_5⟩ := h_use_2
  obtain ⟨left_6, right_6⟩ := h_use_3
  obtain ⟨left_7, right_7⟩ := h_use_4
  obtain ⟨left_8, right⟩ := right
  obtain ⟨left_9, right_1⟩ := right_1
  obtain ⟨left_2, right_8⟩ := left_2
  obtain ⟨left_10, right_2⟩ := right_2
  obtain ⟨left_11, right_3⟩ := right_3
  obtain ⟨left_12, right_5⟩ := right_5
  obtain ⟨left_13, right_6⟩ := right_6
  obtain ⟨left_14, right_7⟩ := right_7
  obtain ⟨left_15, right⟩ := right
  obtain ⟨left_16, right_8⟩ := right_8
  obtain ⟨left_10, right_9⟩ := left_10
  obtain ⟨left_17, right_2⟩ := right_2
  obtain ⟨left_18, right_3⟩ := right_3
  obtain ⟨left_19, right_5⟩ := right_5
  obtain ⟨left_20, right_6⟩ := right_6
  obtain ⟨left_21, right_7⟩ := right_7
  obtain ⟨left_22, right_8⟩ := right_8
  obtain ⟨left_23, right_9⟩ := right_9
  obtain ⟨left_17, right_10⟩ := left_17
  obtain ⟨left_24, right_2⟩ := right_2
  obtain ⟨left_25, right_5⟩ := right_5
  obtain ⟨left_26, right_6⟩ := right_6
  obtain ⟨left_27, right_7⟩ := right_7
  obtain ⟨left_28, right_8⟩ := right_8
  obtain ⟨left_29, right_9⟩ := right_9
  obtain ⟨left_30, right_10⟩ := right_10
  obtain ⟨left_24, right_11⟩ := left_24
  obtain ⟨left_31, right_2⟩ := right_2
  obtain ⟨left_32, right_5⟩ := right_5
  obtain ⟨left_33, right_6⟩ := right_6
  obtain ⟨left_34, right_8⟩ := right_8
  obtain ⟨left_35, right_9⟩ := right_9
  obtain ⟨left_36, right_10⟩ := right_10
  obtain ⟨left_37, right_11⟩ := right_11
  obtain ⟨left_31, right_12⟩ := left_31
  obtain ⟨left_38, right_5⟩ := right_5
  obtain ⟨left_39, right_6⟩ := right_6
  subst left right
  (grind [Withdraw.Call.Basic, Withdraw.Call.stays, DexOf, PortfolioOf, IsRecord, free, vaultOf])

private theorem withdrawCall_tokensReady {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (can : CanReceive c dex p to) (room : tokens c to + free c p < 2 ^ 64) :
    (withdrawCall c pid dex vault p to ready).TokensReady := by
  have h_amt : (withdrawCall c pid dex vault p to ready).amount = (portfolioAt c p).capital :=
    by
    have h_use := withdrawCall_amount c pid dex vault p to ready
    simp_all only [free, Nat.reducePow]
  have h_debit : (portfolioAt c p).capital.toNat ≤ (c.acctOrEmpty vault).splAmount.toNat :=
    by
    have h_use := withdrawCall_debit (to := to) ready is
    simp_all only [free, Nat.reducePow]
  have h_tok : tokens c to = (c.acctOrEmpty to).splAmount.toNat :=
    by
    have h_use := Booked.tokens_eq (.inl can.token.1.1)
    simp_all only [free, Nat.reducePow]
  have h_use := withdrawCall_c_pid_ix c pid dex vault p to ready
  have h_use_1 := withdrawCall_reads c pid dex vault p to ready
  have h_use_2 := withdrawCall_keys c pid dex vault p to ready
  have h_use_3 := withdrawCall_old c pid dex vault p to ready
  have h_use_4 := ready.usable
  have h_use_5 := ready.named
  have h_use_6 := ready.order.mint
  have h_use_7 := ready.order.vault
  have h_use_8 := can.token
  have h_use_9 := can.lives
  have h_use_10 := room
  have h_use_11 := address_ready ready.address
  have h_use_12 := (by decide : (0 : UInt32) ≠ 1)
  subst h_use_5
  simp_all [free, Nat.reducePow, Headline.VaultUsable, ChainAcct.isInitSplTokenV1, vaultOf, ne_eq,
    not_false_eq_true, Withdraw.Call.TokensReady, Payment.VaultReady, and_self, and_true]
  obtain ⟨left, right⟩ := h_use_4
  obtain ⟨left_1, right_1⟩ := h_use_6
  obtain ⟨left_2, right_2⟩ := h_use_8
  obtain ⟨left_3, right_3⟩ := h_use_9
  obtain ⟨left_4, right_4⟩ := h_use
  obtain ⟨left_5, right_5⟩ := h_use_1
  obtain ⟨left_6, right_6⟩ := h_use_2
  obtain ⟨left_7, right_7⟩ := h_use_3
  obtain ⟨left_8, right_8⟩ := h_use_11
  obtain ⟨left, right_9⟩ := left
  obtain ⟨left_9, right⟩ := right
  obtain ⟨left_10, right_1⟩ := right_1
  obtain ⟨left_2, right_10⟩ := left_2
  obtain ⟨left_11, right_2⟩ := right_2
  obtain ⟨left_12, right_4⟩ := right_4
  obtain ⟨left_13, right_6⟩ := right_6
  obtain ⟨left_14, right_7⟩ := right_7
  obtain ⟨left_15, right_9⟩ := right_9
  obtain ⟨left_16, right⟩ := right
  obtain ⟨left_17, right_1⟩ := right_1
  obtain ⟨left_18, right_10⟩ := right_10
  obtain ⟨left_19, right_4⟩ := right_4
  obtain ⟨left_20, right_6⟩ := right_6
  obtain ⟨left_21, right_7⟩ := right_7
  obtain ⟨left_22, right⟩ := right
  obtain ⟨left_23, right_6⟩ := right_6
  obtain ⟨left_24, right_7⟩ := right_7
  obtain ⟨left_25, right⟩ := right
  obtain ⟨left_26, right_6⟩ := right_6
  obtain ⟨left_27, right_7⟩ := right_7
  obtain ⟨left_28, right_6⟩ := right_6
  obtain ⟨left_29, right_7⟩ := right_7
  (grind [Withdraw.Call.TokensReady, Payment.VaultReady, ConstructiveChainAuto.SplTransferFacts,
      ChainAcct.isInitSplTokenV1, Headline.VaultUsable, free, vaultOf])

private theorem withdrawCall_payable {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    Payable d.after d.pid d.dex.key d.vault.key := by
  have h_dex : d.after.acctOrEmpty d.dex.key = d.c.acctOrEmpty d.dex.key :=
    by
    have h_use := withdrawCall_after_dex ok ready can
    simp_all only
  have h_del : d.vault.old.splDelegateOpt = 0 :=
    by
    have h_use := ready.usable.2.2.2.1
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_nat : d.vault.old.splIsNative = 0 :=
    by
    have h_use := ready.usable.2.2.2.2.2
    have h_use_1 := ready.named
    simp_all only [dexAt, vaultOf]
    exact h_use
  have h_moved :
    Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount :=
    by
    have h_use := Proofs.Withdraw.tokensArrive d ok funded
    simp_all only
  have h_same : Never.SameVault d.vault.old (d.after.acctOrEmpty d.vault.key) :=
    by
    have h_use := HistoryMoneyPayments.sameVault_of (h_moved.sourceByOwner h_del) h_nat
    exact h_use
  have h_use := h_dex
  have h_use_1 := ready.dexIs
  have h_use_2 := ready.named
  have h_use_3 := Proofs.Withdraw.keepsSane d ok d.dex.key ready.sane
  have h_use_4 :=
    Booked.balanced_keeps (by simp : ([d.pfl.key] : List Pubkey).Nodup)
      (Proofs.Withdraw.theMoneyIsThere d ok funded).1 ready.backed
  have h_use_5 := withdrawCall_vault_usable ok ready can h_moved
  have h_use_6 := h_same.funded ready.lives
  have h_use_7 := ready.address
  have h_use_8 := withdrawCall_tokenInOrder ok ready can h_moved
  simp_all only [DexOf, vaultOf, dexAt, ne_eq]
  obtain ⟨left, right⟩ := h_use_1
  obtain ⟨left_1, right⟩ := right
  (grind [Payable, DexOf, vaultOf, dexAt])

private theorem list_filter_map_congr {α β : Type} (p : β → Bool) (f g : α → β) (l : List α)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).filter p = (l.map g).filter p := by
  set_option tactic.hygienic false in induction l
  · simp_all only [List.not_mem_nil, false_implies, implies_true, List.map_nil, List.filter_nil]
  · simp_all only [List.mem_cons, or_true, implies_true, forall_const, forall_eq_or_imp,
      List.map_cons]
    obtain ⟨left, right⟩ := h
    (grind [])

private theorem withdrawCall_positions_eq {d : Withdraw.Call} (ok : d.ok) :
    positions d.after d.pfl.key = positions d.c d.pfl.key := by
  have h_legs :
    ∀ j < 8,
      positionIn ((Attempt.after d).acctOrEmpty d.pfl.key).data j =
        positionIn (d.c.acctOrEmpty d.pfl.key).data j :=
    by
    intro j
    intro _
    have h_use := (by decide : MAX_LEGS.toNat = 8)
    have h_use_1 := (Proofs.Withdraw.yourFreeMoneyPays d ok).2.2
    simp_all only [Withdraw.Call.pfl, Attempt.account, Attempt.accountAt, Fin.val_one]
  have h_mem :
    ∀ j ∈ List.range 8,
      positionIn ((Attempt.after d).acctOrEmpty d.pfl.key).data j =
        positionIn (d.c.acctOrEmpty d.pfl.key).data j :=
    by
    intro j
    intro _
    have h_use := h_legs
    have h_lem := @List.mem_range
    simp_all only [implies_true, List.mem_range]
  have h_use :
    ∀ {x_0 : Rec.Leg → Bool},
      List.filter x_0
          (List.map (positionIn ((Attempt.after d).acctOrEmpty d.pfl.key).data) (List.range 8)) =
        List.filter x_0 (List.map (positionIn (d.c.acctOrEmpty d.pfl.key).data) (List.range 8)) :=
    list_filter_map_congr _ _ _ (List.range 8) h_mem
  simp_all only [List.mem_range, implies_true, positions, ne_eq, decide_not]

private theorem withdrawCall_after_tokens {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    (funded : FundedTransfer d.vault.old d.dest.old d.amount) :
    tokens d.after d.dest.key = tokens d.c d.dest.key + d.amount.toNat ∧
    tokens d.after d.vault.key + d.amount.toNat = tokens d.c d.vault.key := by
  have h_del : d.vault.old.splDelegateOpt = 0 :=
    by
    have h_use := ready.usable.2.2.2.1
    have h_use_1 := ready.named
    simp_all only [vaultOf]
    exact h_use
  have h_moved :
    Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount :=
    by
    have h_use := Proofs.Withdraw.tokensArrive d ok funded
    simp_all only
  have h_tok_to : tokens d.c d.dest.key = d.dest.old.splAmount.toNat :=
    by
    have h_use := Booked.tokens_eq (.inl can.token.1.1)
    simp_all only
    rfl
  have h_tok_vault : tokens d.c d.vault.key = d.vault.old.splAmount.toNat :=
    by
    have h_use := Booked.tokens_eq (.inl ready.usable.1.1)
    have h_use_1 := ready.named
    simp_all only [vaultOf]
    rfl
  have h_tok_to' : tokens d.after d.dest.key = (d.after.acctOrEmpty d.dest.key).splAmount.toNat :=
    by
    have h_use := Booked.tokens_eq (.inl (h_moved.destinationBytes.1.trans can.token.1.1))
    simp_all only
  have h_tok_vault' :
    tokens d.after d.vault.key = (d.after.acctOrEmpty d.vault.key).splAmount.toNat :=
    by
    have h_use :=
      Booked.tokens_eq
        (.inl ((h_moved.sourceByOwner h_del).1.trans (ready.named ▸ ready.usable.1.1)))
    simp_all only
  have h_use := h_moved.arrived
  have h_use_1 := h_moved.left
  simp_all only [Nat.add_right_cancel_iff]
  apply And.intro
  · rfl
  · rfl

/-- One owner leaves, and the chain is as ready for the next one as before. Hint: build the call with the accounts
`[dex, p, owner, to, mint, vault, token program]`; `Withdraw.worksWithoutPositions`, then the sentences 4 to 8 of
`Audit/WithdrawCollateral.lean`. -/
theorem one_leaves {c : Chain} {pid dex vault p to : Pubkey} (ready : Payable c pid dex vault)
    (is : PortfolioOf c pid dex p) (closed : NoOpenPosition c p) (some_ : free c p ≠ 0)
    (can : CanReceive c dex p to) (room : tokens c to + free c p < 2 ^ 64) :
    ∃ d : Withdraw.Call, d.c = c ∧ d.pid = pid ∧ d.dex.key = dex ∧ d.pfl.key = p ∧ d.dest.key = to ∧
      d.sg = [(portfolioAt c p).owner] ∧ d.amount = (portfolioAt c p).capital ∧ d.ok ∧
      Payable d.after pid dex vault ∧ d.after.slot = c.slot ∧
      tokens d.after to = tokens c to + free c p ∧ tokens d.after vault + free c p = tokens c vault ∧
      portfolioAt d.after p = { portfolioAt c p with capital := 0 } ∧ positions d.after p = positions c p ∧
      ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k := by
  have h_amt : (withdrawCall c pid dex vault p to ready).amount = (portfolioAt c p).capital :=
    by
    have h_use := withdrawCall_amount c pid dex vault p to ready
    simp_all only [ne_eq, Nat.reducePow]
  have h_ok : (withdrawCall c pid dex vault p to ready).ok :=
    by
    have h_use :=
      Proofs.Withdraw.worksWithoutPositions _ (withdrawCall_basic ready is closed some_ can)
    have h_use_1 := withdrawCall_tokensReady ready is can room
    have h_use_2 : ∀ {x_0 : Pubkey}, (withdrawCall c pid dex vault p x_0 ready).positions = [] :=
      withdrawCall_positions_nil ready closed
    have h_use_3 := (nothing_locked ready.sane is closed).2
    have h_use_4 := withdrawCall_reads c pid dex vault p to ready
    simp_all only [ne_eq, Nat.reducePow, forall_const]
  have h_funded :
    FundedTransfer (withdrawCall c pid dex vault p to ready).vault.old
      (withdrawCall c pid dex vault p to ready).dest.old
      (withdrawCall c pid dex vault p to ready).amount :=
    by
    have h_use := withdrawCall_funded ready can
    have h_use_1 := withdrawCall_old c pid dex vault p to ready
    simp_all only [ne_eq, Nat.reducePow]
  have h_tok :
    tokens (withdrawCall c pid dex vault p to ready).after to = tokens c to + free c p ∧
      tokens (withdrawCall c pid dex vault p to ready).after vault + free c p = tokens c vault :=
    by
    have h_use :
      Payable (withdrawCall c pid dex vault p to ready).c
          (withdrawCall c pid dex vault p to ready).pid
          (withdrawCall c pid dex vault p to ready).dex.key
          (withdrawCall c pid dex vault p to ready).vault.key →
        CanReceive (withdrawCall c pid dex vault p to ready).c
            (withdrawCall c pid dex vault p to ready).dex.key
            (withdrawCall c pid dex vault p to ready).pfl.key
            (withdrawCall c pid dex vault p to ready).dest.key →
          tokens (Attempt.after (withdrawCall c pid dex vault p to ready))
                (withdrawCall c pid dex vault p to ready).dest.key =
              tokens (withdrawCall c pid dex vault p to ready).c
                  (withdrawCall c pid dex vault p to ready).dest.key +
                (withdrawCall c pid dex vault p to ready).amount.toNat ∧
            tokens (Attempt.after (withdrawCall c pid dex vault p to ready))
                  (withdrawCall c pid dex vault p to ready).vault.key +
                (withdrawCall c pid dex vault p to ready).amount.toNat =
              tokens (withdrawCall c pid dex vault p to ready).c
                (withdrawCall c pid dex vault p to ready).vault.key :=
      fun
        (x_0 :
          Payable (withdrawCall c pid dex vault p to ready).c
            (withdrawCall c pid dex vault p to ready).pid
            (withdrawCall c pid dex vault p to ready).dex.key
            (withdrawCall c pid dex vault p to ready).vault.key)
        (x_1 :
          CanReceive (withdrawCall c pid dex vault p to ready).c
            (withdrawCall c pid dex vault p to ready).dex.key
            (withdrawCall c pid dex vault p to ready).pfl.key
            (withdrawCall c pid dex vault p to ready).dest.key) =>
      withdrawCall_after_tokens h_ok x_0 x_1 h_funded
    have h_use_1 := withdrawCall_keys c pid dex vault p to ready
    simp_all only [free, ne_eq, Nat.reducePow]
    obtain ⟨left, right⟩ := h_use_1
    obtain ⟨left_1, right⟩ := right
    obtain ⟨left_2, right⟩ := right
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_4, right⟩ := right
    obtain ⟨left_5, right⟩ := right
    apply h_use
    · exact ready
    · exact can
  have h_pfl :
    portfolioAt (withdrawCall c pid dex vault p to ready).after p =
      { portfolioAt c p with capital := 0 } :=
    by
    have h_use := (Proofs.Withdraw.yourFreeMoneyPays _ h_ok).1
    have h_use_1 := withdrawCall_reads c pid dex vault p to ready
    have h_use_2 := withdrawCall_keys c pid dex vault p to ready
    have h_use_3 := withdrawCall_old c pid dex vault p to ready
    have h_use_4 := h_amt
    simp_all only [ne_eq, Nat.reducePow, portfolioAt, AttemptAccount.after, UInt64.sub_self]
    obtain ⟨left, right⟩ := h_tok
    obtain ⟨left_1, right_1⟩ := h_use_1
    obtain ⟨left_2, right_2⟩ := h_use_2
    obtain ⟨left_3, right_3⟩ := h_use_3
    obtain ⟨left_4, right_2⟩ := right_2
    obtain ⟨left_5, right_3⟩ := right_3
    obtain ⟨left_6, right_2⟩ := right_2
    obtain ⟨left_7, right_3⟩ := right_3
    obtain ⟨left_8, right_2⟩ := right_2
    obtain ⟨left_9, right_3⟩ := right_3
    obtain ⟨left_10, right_2⟩ := right_2
    obtain ⟨left_11, right_3⟩ := right_3
    obtain ⟨left_12, right_2⟩ := right_2
    obtain ⟨left_13, right_3⟩ := right_3
    exact h_use
  have h_use := withdrawCall_c_pid_ix c pid dex vault p to ready
  have h_use_1 := withdrawCall_keys c pid dex vault p to ready
  have h_use_2 :
    Payable (withdrawCall c pid dex vault p to ready).c
        (withdrawCall c pid dex vault p to ready).pid
        (withdrawCall c pid dex vault p to ready).dex.key
        (withdrawCall c pid dex vault p to ready).vault.key →
      CanReceive (withdrawCall c pid dex vault p to ready).c
          (withdrawCall c pid dex vault p to ready).dex.key
          (withdrawCall c pid dex vault p to ready).pfl.key
          (withdrawCall c pid dex vault p to ready).dest.key →
        Payable (Attempt.after (withdrawCall c pid dex vault p to ready))
          (withdrawCall c pid dex vault p to ready).pid
          (withdrawCall c pid dex vault p to ready).dex.key
          (withdrawCall c pid dex vault p to ready).vault.key :=
    fun
      (x_0 :
        Payable (withdrawCall c pid dex vault p to ready).c
          (withdrawCall c pid dex vault p to ready).pid
          (withdrawCall c pid dex vault p to ready).dex.key
          (withdrawCall c pid dex vault p to ready).vault.key)
      (x_1 :
        CanReceive (withdrawCall c pid dex vault p to ready).c
          (withdrawCall c pid dex vault p to ready).dex.key
          (withdrawCall c pid dex vault p to ready).pfl.key
          (withdrawCall c pid dex vault p to ready).dest.key) =>
    withdrawCall_payable h_ok x_0 x_1 h_funded
  have h_use_3 := withdrawCall_after_slot _ h_ok
  have h_use_4 := withdrawCall_positions_eq h_ok
  have h_use_5 :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈
            [(withdrawCall c pid dex vault p to ready).pfl.key,
              (withdrawCall c pid dex vault p to ready).dest.key,
              (withdrawCall c pid dex vault p to ready).vault.key] →
        (Attempt.after (withdrawCall c pid dex vault p to ready)).acctOrEmpty x_0 =
          (withdrawCall c pid dex vault p to ready).c.acctOrEmpty x_0 :=
    (withdrawCall c pid dex vault p to ready).after_of_onlyChanges h_ok
      (Proofs.Withdraw.nothingElseChanges _ h_ok).1
  simp_all only [ne_eq, Nat.reducePow, forall_const, List.mem_cons, List.not_mem_nil, or_false,
    not_or, and_imp]
  obtain ⟨left, right⟩ := h_tok
  obtain ⟨left_1, right_1⟩ := h_use
  obtain ⟨left_2, right_2⟩ := h_use_1
  obtain ⟨left_3, right_1⟩ := right_1
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_6, right_2⟩ := right_2
  obtain ⟨left_7, right_2⟩ := right_2
  obtain ⟨left_8, right_2⟩ := right_2
  obtain ⟨left_9, right_2⟩ := right_2
  (grind [])

/-! ### Step 3: all of them -/

private theorem asking_cons_zero {c : Chain} {p to : Pubkey} {rest : Leavers} (h : free c p = 0) :
    asking c ((p, to) :: rest) = asking c rest := by
  simp_all only [asking, ne_eq, decide_not, decide_true, Bool.not_true, Bool.false_eq_true,
    not_false_eq_true, List.filter_cons_of_neg]

private theorem asking_cons_ne {c : Chain} {p to : Pubkey} {rest : Leavers} (h : free c p ≠ 0) :
    asking c ((p, to) :: rest) = (p, to) :: asking c rest := by
  simp_all only [ne_eq, asking, decide_not, decide_false, Bool.not_false, List.filter_cons_of_pos]

private theorem paidTo_cons_eq {c : Chain} {p to : Pubkey} {rest : Leavers} :
    paidTo c ((p, to) :: rest) to = free c p + paidTo c rest to := by
  simp_all only [paidTo, decide_true, List.filter_cons_of_pos, List.map_cons, List.sum_cons,
    Nat.add_left_cancel_iff]

private theorem paidTo_cons_ne {c : Chain} {p to k : Pubkey} {rest : Leavers} (hne : to ≠ k) :
    paidTo c ((p, to) :: rest) k = paidTo c rest k := by
  simp_all only [ne_eq, paidTo, decide_false, Bool.false_eq_true, not_false_eq_true,
    List.filter_cons_of_neg]

private theorem paidTo_cons (c : Chain) (p to k : Pubkey) (rest : Leavers) :
    paidTo c ((p, to) :: rest) k = (if to = k then free c p else 0) + paidTo c rest k := by
  by_cases h_case_3 : to = k
  · have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst h_case_3
    simp_all only [ne_eq, ↓reduceIte, Nat.add_left_cancel_iff]
  · have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    have fwd : paidTo c ((p, to) :: rest) k = paidTo c rest k := paidTo_cons_ne h_case_3
    have fwd_1 : paidTo c ((k, to) :: rest) k = paidTo c rest k := paidTo_cons_ne h_case_3
    have fwd_2 : paidTo c ((to, to) :: rest) k = paidTo c rest k := paidTo_cons_ne h_case_3
    simp_all only [ne_eq, not_false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem paidTo_free_le {c : Chain} {ls : Leavers} {l : Pubkey × Pubkey} (mem : l ∈ ls) :
    free c l.1 ≤ paidTo c ls l.2 := by
  set_option tactic.hygienic false in induction ls
  · have h_lem := @paidTo_cons
    simp_all only [List.not_mem_nil]
  · have h_lem := @paidTo_cons
    simp_all only [List.mem_cons, ge_iff_le]
    obtain ⟨fst, snd⟩ := l
    obtain ⟨fst_1, snd_1⟩ := head
    simp_all only [Prod.mk.injEq]
    (grind [paidTo_cons])

private theorem paidTo_not_mem {c : Chain} {ls : Leavers} {k : Pubkey} (h : k ∉ ls.map (·.2)) :
    paidTo c ls k = 0 := by
  set_option tactic.hygienic false in induction ls
  · have h_lem := @paidTo_cons_ne
    simp_all only [List.map_nil, List.not_mem_nil, not_false_eq_true, ne_eq]
    rfl
  · have h_lem := @paidTo_cons_ne
    obtain ⟨fst, snd⟩ := head
    (grind [paidTo_cons_ne])

private theorem asking_congr {c c' : Chain} {ls : Leavers} (h : ∀ l ∈ ls, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1) :
    asking c' ls = asking c ls := by
  have h_lem := @List.filter_congr.{0}
  simp_all only [Prod.forall, asking, free, portfolioAt, ne_eq]
  (grind [asking, free, portfolioAt, List.filter_congr])

private theorem paidTo_congr {c c' : Chain} {ls : Leavers} (h : ∀ l ∈ ls, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1)
    (k : Pubkey) : paidTo c' ls k = paidTo c ls k := by
  have h_use : ∀ {x_0 x_1 : List Nat}, x_0 = x_1 → x_0.sum = x_1.sum :=
    congrArg (List.sum : List Nat → Nat)
  have h_lem := @List.map_congr_left.{0, 0}
  have h_lem_1 := @List.mem_filter.{0}
  have fwd :
    Eq (α := List ChainAcct) (List.map (fun (a : Pubkey × Pubkey) => c'.acctOrEmpty a.fst) ls)
      (List.map (fun (a : Pubkey × Pubkey) => c.acctOrEmpty a.fst) ls) :=
    List.map_congr_left h
  simp_all only [Prod.forall, implies_true, List.map_inj_left, List.mem_filter, paidTo, free,
    portfolioAt]
  (grind [paidTo, free, portfolioAt, List.map_congr_left, List.mem_filter])

private theorem portfolio_ne_token_or_vault {c : Chain} {pid dex vault p : Pubkey}
    (is : PortfolioOf c pid dex p) :
    (∀ q to, CanReceive c dex q to → p ≠ to) ∧
    (Headline.VaultUsable c dex → vaultOf c dex = vault → p ≠ vault) := by
  have h_use := (by decide : Rec.Portfolio.accountSize.toNat ≠ 165)
  simp_all only [PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod,
    ne_eq, Headline.VaultUsable, ChainAcct.isInitSplTokenV1, vaultOf, and_imp]
  obtain ⟨left, right⟩ := is
  obtain ⟨left_1, right⟩ := right
  obtain ⟨left_2, right⟩ := right
  subst left right
  (grind [PortfolioOf, CanReceive, Headline.VaultUsable, ChainAcct.isInitSplTokenV1, vaultOf])

private theorem call_vault_key {d : Withdraw.Call} (ok : d.ok) : d.vault.key = vaultOf d.c d.dex.key := by
  have h_use := (Proofs.Withdraw.allowed_of_ok d ok).1.2.2.2.2.2.2.2.2.2.2.1
  simp_all only [Attempt.account, Attempt.accountAt, AttemptAccount.before, Withdraw.Call.dex,
    Fin.val_zero, vaultOf, dexAt]

private theorem call_funded {d : Withdraw.Call} (ready : Payable d.c d.pid d.dex.key d.vault.key)
    (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key) : FundedTransfer d.vault.old d.dest.old d.amount := by
  have h_nat : d.vault.old.splIsNative = 0 :=
    by
    have h_use := ready.usable.2.2.2.2.2
    have h_use_1 := ready.named
    simp_all only [vaultOf]
    exact h_use
  have h_use := ready.lives
  have h_use_1 := can.lives.1
  simp_all only [ne_eq, FundedTransfer, not_true_eq_false, false_implies, and_true]
  apply And.intro
  · exact h_use
  · exact h_use_1

private theorem call_dest_onlyBalance {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key) :
    Never.SameVault (d.c.acctOrEmpty d.dest.key) (d.after.acctOrEmpty d.dest.key) ∧
    (d.after.acctOrEmpty d.dest.key).executable = false := by
  have h_funded : FundedTransfer d.vault.old d.dest.old d.amount :=
    by
    have h_use := call_funded ready can
    simp_all only
  have h_moved :
    Transferred d.c d.after d.dex.before.quoteMint d.vault.key d.dest.key d.vault.key d.amount :=
    by
    have h_use := Proofs.Withdraw.tokensArrive d ok h_funded
    simp_all only
  have h_same : Never.SameVault (d.c.acctOrEmpty d.dest.key) (d.after.acctOrEmpty d.dest.key) :=
    by
    have h_use := HistoryMoneyPayments.sameVault_of h_moved.destinationBytes can.token.2.2
    simp_all only
  have h_use := h_same
  have h_use_1 := withdrawCall_after_exec ok can.lives.2
  simp_all only [and_self]

private theorem call_after_other_dest {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key)
    {q dest : Pubkey} (can_q : CanReceive d.c d.dex.key q dest) (ne : dest ≠ d.dest.key) :
    d.after.acctOrEmpty dest = d.c.acctOrEmpty dest := by
  have h_ne_pfl : dest ≠ d.pfl.key :=
    by
    have h_use := can_q.token.1.2.1
    have h_use_1 := (Proofs.Withdraw.did ok).isPortfolio.2.2.1
    have h_use_2 := (by decide : Rec.Portfolio.accountSize.toNat ≠ 165)
    simp_all only [Attempt.account, Attempt.accountAt, Fin.val_zero, ne_eq, Withdraw.Call.pfl,
      Fin.val_one, UInt64.toNat_add, UInt64.toNat_mul, Nat.reducePow, Nat.add_mod_mod]
    apply Not.intro
    intro a
    subst a
    simp_all only [not_true_eq_false]
  have h_ne_vault : dest ≠ d.vault.key :=
    by
    have h_use := can_q.differ
    have h_use_1 := ready.named
    simp_all only [ne_eq, vaultOf, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_self, and_true]
  have h_use :
    ∀ {x_0 : Pubkey},
      ¬x_0 ∈ [d.pfl.key, d.dest.key, d.vault.key] →
        (Attempt.after d).acctOrEmpty x_0 = d.c.acctOrEmpty x_0 :=
    d.after_of_onlyChanges ok (Proofs.Withdraw.nothingElseChanges d ok).1
  simp_all only [ne_eq, List.mem_cons, List.not_mem_nil, or_false, not_or, and_imp,
    not_false_eq_true]

private theorem canReceive_after_withdraw {d : Withdraw.Call} (ok : d.ok)
    (ready : Payable d.c d.pid d.dex.key d.vault.key) (can : CanReceive d.c d.dex.key d.pfl.key d.dest.key)
    {q dest : Pubkey} (can_q : CanReceive d.c d.dex.key q dest) (eq_q : d.after.acctOrEmpty q = d.c.acctOrEmpty q) :
    CanReceive d.after d.dex.key q dest := by
  have h_use := withdrawCall_after_dex ok ready can
  have h_use_1 := call_dest_onlyBalance ok ready can
  have h_use_2 := call_after_other_dest ok ready can_q
  have h_use_3 := eq_q
  have h_use_4 := can_q
  have h_use_5 := ready.named
  by_cases h_case_15 : dest = d.dest.key
  · subst h_case_15
    simp_all only [vaultOf, dexAt, ne_eq, not_true_eq_false, false_implies]
    obtain ⟨left, right⟩ := h_use_1
    (grind [CanReceive, Never.SameVault, vaultOf, dexAt, portfolioAt])
  · have fwd : (Attempt.after d).acctOrEmpty dest = d.c.acctOrEmpty dest := h_use_2 h_case_15
    simp_all only [ne_eq, not_false_eq_true, imp_self, vaultOf, dexAt]
    obtain ⟨left, right⟩ := h_use_1
    (grind [CanReceive, Never.SameVault, vaultOf, dexAt, portfolioAt])

private theorem portfolio_not_mem_asking_dest {c : Chain} {pid dex p : Pubkey} {ls : Leavers}
    (is : PortfolioOf c pid dex p) (h : ∀ l ∈ ls, CanReceive c dex l.1 l.2) : p ∉ ls.map (·.2) := by
  have h_use := (portfolio_ne_token_or_vault (vault := Pubkey.zero) is).1
  have h_lem := @List.mem_map.{0, 0}
  simp_all only [Prod.forall, ne_eq, List.mem_map, implies_true, Prod.exists, exists_eq_right,
    not_exists]
  intro x
  apply Not.intro
  intro a
  (grind [List.mem_map])

private theorem chain_view_congr {c c' : Chain} {p : Pubkey} (h : c'.acctOrEmpty p = c.acctOrEmpty p) :
    portfolioAt c' p = portfolioAt c p ∧ positions c' p = positions c p ∧ free c' p = free c p := by
  simp_all only [portfolioAt, positions, ne_eq, decide_not, free, and_self]

private theorem portfolio_zero_capital {r : Rec.Portfolio} (h : r.capital = 0) :
    r = { r with capital := 0 } := by
  set_option tactic.hygienic false in cases h_case_2 : r
  subst h_case_2
  simp_all only

private theorem everybodyCanLeave_cons_zero_at {pid dex vault p to : Pubkey} {rest : Leavers} {c c' : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (zero : free c p = 0) (lv : Leave pid dex c (asking c rest) c') (sl : c'.slot = c.slot)
    (tok_r : ∀ l ∈ asking c rest, tokens c' l.2 = tokens c l.2 + paidTo c (asking c rest) l.2)
    (tok_v : tokens c' vault + (rest.map fun l => free c l.1).sum = tokens c vault)
    (pfls : ∀ l ∈ rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 })
    (unchanged : ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c rest).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = c.acctOrEmpty k) :
    Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
    tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
    (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
    ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_ask : asking c ((p, to) :: rest) = asking c rest :=
    by
    have h_use : ∀ {x_0 : Pubkey} {x_1 : Leavers}, asking c ((p, x_0) :: x_1) = asking c x_1 :=
      asking_cons_zero zero
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      Headline.money, Nat.add_eq_zero_iff, ne_eq]
  have h_p_ask : p ∉ (asking c rest).map (·.2) :=
    by
    have h_use :
      ∀ {x_0 : Leavers},
        (∀ (l : Pubkey × Pubkey), l ∈ x_0 → CanReceive c dex l.fst l.snd) →
          ¬(p, to).fst ∈ List.map (fun (x : Pubkey × Pubkey) => x.snd) x_0 :=
      portfolio_not_mem_asking_dest (all (p, to) List.mem_cons_self).1
    have h_use_1 := fun l hl => (reqs l (h_ask ▸ hl)).1
    have fwd :
      ¬Membership.mem (γ := List Pubkey)
          (List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking c rest)) (p, to).fst :=
      h_use h_use_1
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      true_and, Headline.money, Nat.add_eq_zero_iff, ne_eq, implies_true, exists_const,
      not_false_eq_true]
  have h_p_vault : p ≠ vault :=
    by
    have h_use :
      ∀ {x_0 : Pubkey}, Headline.VaultUsable c dex → vaultOf c dex = x_0 → (p, to).fst ≠ x_0 :=
      (portfolio_ne_token_or_vault (all (p, to) List.mem_cons_self).1).2
    have h_use_1 := ready.usable
    have h_use_2 := ready.named
    subst h_use_2
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      Headline.money, Nat.add_eq_zero_iff, ne_eq, forall_const, forall_eq', not_false_eq_true]
  have h_p_c' : c'.acctOrEmpty p = c.acctOrEmpty p :=
    by
    have h_use := unchanged p
    have h_use_1 := nodup
    have h_use_2 := h_p_ask
    have h_use_3 := h_p_vault
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      Headline.money, Nat.add_eq_zero_iff, ne_eq, not_false_eq_true, exists_const, implies_true,
      forall_const, and_self]
  have h_lock : (portfolioAt c p).totalLockedMm = 0 :=
    by
    have h_use :=
      (nothing_locked ready.sane (all (p, to) List.mem_cons_self).1
          (all (p, to) List.mem_cons_self).2).1
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      Headline.money, Nat.add_eq_zero_iff, ne_eq, not_false_eq_true, implies_true]
  have h_cap : (portfolioAt c p).capital = 0 :=
    by
    have h_use := ui64_eq_zero zero
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      free, UInt64.toNat_zero, Headline.money, Nat.add_eq_zero_iff, ne_eq, not_false_eq_true,
      implies_true]
  have h_pfl_eq : portfolioAt c p = { portfolioAt c p with capital := 0 } :=
    by
    have h_use := portfolio_zero_capital h_cap
    exact h_use
  have h_use := lv
  have h_use_1 := sl
  have h_use_2 := tok_r
  have h_use_3 := tok_v
  have h_use_4 := pfls
  have h_use_5 := unchanged
  have h_use_6 := nodup
  have h_use_7 := zero
  have h_use_8 := chain_view_congr h_p_c'
  have h_use_9 := h_pfl_eq
  obtain ⟨left, right⟩ := h_use_8
  obtain ⟨left_1, right⟩ := right
  (grind [Headline.money])

private theorem everybodyCanLeave_cons_zero {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (zero : free c p = 0)
    (ih : ∃ c', Leave pid dex c (asking c rest) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c rest, tokens c' l.2 = tokens c l.2 + paidTo c (asking c rest) l.2) ∧
      tokens c' vault + (rest.map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c rest).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k) :
    ∃ c', Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
      tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_use :
    ∀ {x_0 : Chain},
      Leave pid dex c (asking c rest) x_0 →
        x_0.slot = c.slot →
          (∀ (l : Pubkey × Pubkey),
              l ∈ asking c rest →
                tokens x_0 l.snd = tokens c l.snd + paidTo c (asking c rest) l.snd) →
            tokens x_0 vault + (List.map (fun (l : Pubkey × Pubkey) => free c l.fst) rest).sum =
                tokens c vault →
              (∀ (l : Pubkey × Pubkey),
                  l ∈ rest →
                    Headline.money x_0 l.fst = 0 ∧
                      positions x_0 l.fst = positions c l.fst ∧
                        portfolioAt x_0 l.fst =
                          have __src := portfolioAt c l.fst;
                          { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
                            matcherCtx := __src.matcherCtx, capital := 0,
                            totalLockedMm := __src.totalLockedMm, totalMm := __src.totalMm,
                            totalIm := __src.totalIm }) →
                (∀ (k : Pubkey),
                    ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) rest →
                      ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking c rest) →
                        k ≠ vault → x_0.acctOrEmpty k = c.acctOrEmpty k) →
                  Leave pid dex c (asking c ((p, to) :: rest)) x_0 ∧
                    x_0.slot = c.slot ∧
                      (∀ (l : Pubkey × Pubkey),
                          l ∈ asking c ((p, to) :: rest) →
                            tokens x_0 l.snd =
                              tokens c l.snd + paidTo c (asking c ((p, to) :: rest)) l.snd) ∧
                        tokens x_0 vault +
                              (List.map (fun (l : Pubkey × Pubkey) => free c l.fst)
                                  ((p, to) :: rest)).sum =
                            tokens c vault ∧
                          (∀ (l : Pubkey × Pubkey),
                              l ∈ (p, to) :: rest →
                                Headline.money x_0 l.fst = 0 ∧
                                  positions x_0 l.fst = positions c l.fst ∧
                                    portfolioAt x_0 l.fst =
                                      have __src := portfolioAt c l.fst;
                                      { reserved := __src.reserved, dex := __src.dex,
                                        owner := __src.owner, matcherCtx := __src.matcherCtx,
                                        capital := 0, totalLockedMm := __src.totalLockedMm,
                                        totalMm := __src.totalMm, totalIm := __src.totalIm }) ∧
                            ∀ (k : Pubkey),
                              ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) ((p, to) :: rest) →
                                ¬k ∈
                                      List.map (fun (x : Pubkey × Pubkey) => x.snd)
                                        (asking c ((p, to) :: rest)) →
                                  k ≠ vault → x_0.acctOrEmpty k = c.acctOrEmpty k :=
    everybodyCanLeave_cons_zero_at ready nodup all reqs zero
  set_option tactic.hygienic false in cases h_case_29 : ih
  subst h_case_29
  simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow, ne_eq,
    List.sum_cons, Nat.zero_add, not_or, not_false_eq_true, implies_true, and_imp, true_and]
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := all
  obtain ⟨left_2, right_2⟩ := h
  obtain ⟨left_1, right_3⟩ := left_1
  obtain ⟨left_3, right_2⟩ := right_2
  obtain ⟨left_4, right_2⟩ := right_2
  obtain ⟨left_5, right_2⟩ := right_2
  obtain ⟨left_6, right_2⟩ := right_2
  (grind [])

private theorem rest_ne {p to : Pubkey} {rest : Leavers} (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    {c : Chain} {pid dex vault : Pubkey} (ready : Payable c pid dex vault) (can : CanReceive c dex p to)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    {l : Pubkey × Pubkey} (hl : l ∈ rest) : l.1 ≠ p ∧ l.1 ≠ to ∧ l.1 ≠ vault := by
  have h_use := nodup
  have h_use_1 := hl
  have h_use_2 :=
    (portfolio_ne_token_or_vault (vault := vault) (all l (List.mem_cons_of_mem _ hl)).1).1 p to can
  have h_use_3 :=
    (portfolio_ne_token_or_vault (all l (List.mem_cons_of_mem _ hl)).1).2 ready.usable ready.named
  simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, exists_const,
    not_false_eq_true, and_self, ne_eq, and_true]
  obtain ⟨fst, snd⟩ := l
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := all
  obtain ⟨left_1, right_2⟩ := left_1
  simp_all only
  apply Not.intro
  intro a
  subst a
  simp_all only

private theorem call_rest_unchanged {pid dex vault p to : Pubkey} {rest : Leavers} {c c' : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : CanReceive c dex p to)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k) :
    ∀ l ∈ rest, c'.acctOrEmpty l.1 = c.acctOrEmpty l.1 := by
  intro l
  intro _
  have h_use := unchanged
  have h_use_1 :
    ∀ {x_0 : Pubkey × Pubkey}, x_0 ∈ rest → x_0.fst ≠ p ∧ x_0.fst ≠ to ∧ x_0.fst ≠ vault :=
    rest_ne nodup ready can all
  rename_i a
  have fwd : l.fst ≠ p ∧ l.fst ≠ to ∧ l.fst ≠ vault := h_use_1 a
  simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, ne_eq,
    not_false_eq_true, implies_true]

private theorem asking_mem {c : Chain} {ls : Leavers} {l : Pubkey × Pubkey} (h : l ∈ asking c ls) : l ∈ ls := by
  have h_lem := @List.mem_filter.{0}
  simp_all only [asking, ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, List.mem_filter, implies_true]

private theorem cons_ne_ih_one {pid dex vault p to q dest : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : CanReceive c dex p to)
    (req_to : tokens c to + (free c p + paidTo c (asking c rest) to) < 2 ^ 64)
    (req_q : CanReceive c dex q dest ∧
      tokens c dest + paidTo c ((p, to) :: asking c rest) dest < 2 ^ 64)
    (d : Withdraw.Call) (hc : d.c = c) (hpid : d.pid = pid) (hdex : d.dex.key = dex)
    (hpfl : d.pfl.key = p) (hdest : d.dest.key = to) (ok : d.ok)
    (tok_to : tokens d.after to = tokens c to + free c p)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (mem_rest : (q, dest) ∈ rest) (h_paid_congr : ∀ k, paidTo d.after (asking c rest) k = paidTo c (asking c rest) k) :
    CanReceive d.after dex q dest ∧
    tokens d.after dest + paidTo d.after (asking c rest) dest < 2 ^ 64 := by
  have h_q : d.after.acctOrEmpty q = d.c.acctOrEmpty q :=
    by
    have h_use := call_rest_unchanged ready nodup all can unchanged
    have h_use_1 := mem_rest
    have h_use_2 := hc
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest
    have fwd : (Attempt.after d).acctOrEmpty (q, dest).fst = d.c.acctOrEmpty (q, dest).fst :=
      h_use (q, dest) mem_rest
    simp_all only [ne_eq, Prod.forall, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp]
  have h_v : d.vault.key = vault :=
    by
    have h_use := call_vault_key ok
    have h_use_1 := ready.named
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_use_1
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp, Prod.forall]
  have h_ready' : Payable d.c d.pid d.dex.key d.vault.key :=
    by
    have h_use := ready
    have h_use_1 := hc
    have h_use_2 := hpid
    have h_use_3 := hdex
    have h_use_4 := h_v
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp, Prod.forall]
  have h_can' : CanReceive d.c d.dex.key d.pfl.key d.dest.key :=
    by
    have h_use := can
    have h_use_1 := hc
    have h_use_2 := hdex
    have h_use_3 := hpfl
    have h_use_4 := hdest
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp, Prod.forall]
  have h_can_q : CanReceive d.c d.dex.key q dest :=
    by
    have h_use := req_q.1
    have h_use_1 := hc
    have h_use_2 := hdex
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp, Prod.forall]
  have h_can_after : CanReceive d.after d.dex.key q dest :=
    by
    have h_use := canReceive_after_withdraw ok h_ready' h_can' h_can_q h_q
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, List.mem_cons,
      forall_eq_or_imp, Prod.forall]
  have h_dest_other : dest ≠ to → d.after.acctOrEmpty dest = c.acctOrEmpty dest :=
    by
    intro _
    have h_use := call_after_other_dest ok h_ready' h_can_q
    have h_use_1 := hdest
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    rename_i a
    subst hc hpid hdex hpfl hdest h_v
    have fwd : (Attempt.after d).acctOrEmpty dest = d.c.acctOrEmpty dest := h_use a
    simp_all only [ne_eq, not_false_eq_true, imp_self, List.map_cons, List.nodup_cons, List.mem_map,
      Prod.exists, exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow,
      List.mem_cons, forall_eq_or_imp, Prod.forall]
  have h_use := h_can_after
  have h_use_1 := hdex
  have h_use_2 := req_to
  have h_use_3 := tok_to
  have h_use_4 := req_q.2
  by_cases h_case_17 : dest = to
  · have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v h_case_17
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, tokens, Nat.reducePow, Nat.add_left_cancel_iff,
      List.mem_cons, forall_eq_or_imp, Prod.forall, not_true_eq_false, false_implies, and_true,
      true_and, gt_iff_lt]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_1, right_2⟩ := left_1
    (omega)
  · have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    subst hc hpid hdex hpfl hdest h_v
    simp_all only [ne_eq, not_false_eq_true, forall_const, List.map_cons, List.nodup_cons,
      List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, tokens,
      Nat.reducePow, Nat.add_left_cancel_iff, and_true, List.mem_cons, forall_eq_or_imp,
      Prod.forall, true_and, gt_iff_lt]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [paidTo_cons_eq, paidTo_cons_ne, tokens])

private theorem everybodyCanLeave_cons_ne_ih_pre {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (nz : free c p ≠ 0) (d : Withdraw.Call) (hc : d.c = c) (hpid : d.pid = pid) (hdex : d.dex.key = dex)
    (hpfl : d.pfl.key = p) (hdest : d.dest.key = to) (ok : d.ok)
    (tok_to : tokens d.after to = tokens c to + free c p)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k) :
    (rest.map (·.1)).Nodup ∧
    (∀ l ∈ rest, PortfolioOf d.after pid dex l.1 ∧ NoOpenPosition d.after l.1) ∧
    (∀ l ∈ asking d.after rest, CanReceive d.after dex l.1 l.2 ∧
      tokens d.after l.2 + paidTo d.after (asking d.after rest) l.2 < 2 ^ 64) := by
  have h_ask_ne : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Leavers}, asking c ((p, x_0) :: x_1) = (p, x_0) :: asking c x_1 :=
      asking_cons_ne nz
    have h_lem := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      Prod.forall, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod, NoOpenPosition]
  have h_can : CanReceive c dex p to :=
    by
    have h_use := (reqs (p, to) (h_ask_ne ▸ List.mem_cons_self)).1
    have h_lem := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    simp_all only [ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      true_and, Prod.forall, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod,
      NoOpenPosition]
  have h_rest : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = c.acctOrEmpty l.1 :=
    by
    intro l
    intro _
    have h_use := call_rest_unchanged ready nodup all h_can unchanged
    have h_lem := @chain_view_congr
    rename_i a
    subst hc hpid hdex hpfl hdest
    have fwd : (Attempt.after d).acctOrEmpty l.fst = d.c.acctOrEmpty l.fst := h_use l a
    have fwd_1 :
      portfolioAt (Attempt.after d) l.fst = portfolioAt d.c l.fst ∧
        positions (Attempt.after d) l.fst = positions d.c l.fst ∧
          free (Attempt.after d) l.fst = free d.c l.fst :=
      chain_view_congr fwd
    simp_all only [Prod.forall, ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      true_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod, NoOpenPosition]
  have h_ask_congr : asking d.after rest = asking c rest :=
    by
    have h_use := asking_congr h_rest
    have h_lem := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      true_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod, NoOpenPosition]
  have h_paid_congr : ∀ k, paidTo d.after (asking c rest) k = paidTo c (asking c rest) k :=
    by
    intro k
    have h_use := h_rest
    have h_lem := @paidTo_congr
    have h_lem_1 := @asking_mem
    have h_lem_2 := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    have fwd : paidTo (Attempt.after d) rest vault = paidTo d.c rest vault :=
      paidTo_congr h_use vault
    have fwd_1 : paidTo (Attempt.after d) rest k = paidTo d.c rest k := paidTo_congr h_use k
    simp_all only [Prod.forall, implies_true, ne_eq, List.map_cons, List.nodup_cons, List.mem_map,
      Prod.exists, exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow,
      forall_eq_or_imp, true_and, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod,
      NoOpenPosition]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := reqs
    obtain ⟨left_2, right_2⟩ := all
    obtain ⟨left_2, right_3⟩ := left_2
    obtain ⟨left_2, right_4⟩ := left_2
    obtain ⟨left_3, right_4⟩ := right_4
    obtain ⟨left_4, right_4⟩ := right_4
    (grind [paidTo_congr, asking_mem, chain_view_congr, PortfolioOf, NoOpenPosition])
  have h_req_to : tokens c to + (free c p + paidTo c (asking c rest) to) < 2 ^ 64 :=
    by
    have h_use := reqs (p, to) (h_ask_ne ▸ List.mem_cons_self)
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, ne_eq, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, List.mem_cons, Nat.reducePow, forall_eq_or_imp,
      true_and, and_true, PortfolioOf, UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod,
      NoOpenPosition]
  have h_use := nodup
  have h_use_1 := all
  have h_use_2 := reqs
  have h_use_3 := h_rest
  have h_use_4 := h_ask_congr
  have h_use_5 := h_paid_congr
  have h_use_6 :
    (∀ (a b : Pubkey),
        (a, b) ∈ asking c rest →
          CanReceive c dex a b ∧ tokens c b + paidTo c ((p, to) :: asking c rest) b < 2 ^ 64) →
      ∀ (a b : Pubkey),
        (a, b) ∈ asking c rest →
          CanReceive (Attempt.after d) dex a b ∧
            tokens (Attempt.after d) b + paidTo (Attempt.after d) (asking c rest) b < 2 ^ 64 :=
    fun
      (x_0 :
        ∀ (a b : Pubkey),
          (a, b) ∈ asking c rest →
            CanReceive c dex a b ∧ tokens c b + paidTo c ((p, to) :: asking c rest) b < 2 ^ 64)
      (a b : Pubkey) (hab : (a, b) ∈ asking c rest) =>
    cons_ne_ih_one ready nodup all h_can h_req_to (x_0 a b hab) d hc hpid hdex hpfl hdest ok tok_to
      unchanged (asking_mem hab) h_paid_congr
  have h_lem := @chain_view_congr
  subst hc hpid hdex hpfl hdest
  simp_all only [implies_true, Prod.forall, ne_eq, List.map_cons, List.nodup_cons, List.mem_map,
    Prod.exists, exists_and_right, exists_eq_right, not_exists, exists_const, not_false_eq_true,
    and_self, Nat.reducePow, List.mem_cons, true_and, forall_eq_or_imp, PortfolioOf,
    UInt64.toNat_add, UInt64.toNat_mul, Nat.add_mod_mod, NoOpenPosition]
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := reqs
  obtain ⟨left_2, right_2⟩ := all
  obtain ⟨left_2, right_3⟩ := left_2
  obtain ⟨left_2, right_4⟩ := left_2
  obtain ⟨left_3, right_4⟩ := right_4
  obtain ⟨left_4, right_4⟩ := right_4
  (grind [chain_view_congr, PortfolioOf, NoOpenPosition])

private theorem cons_ne_combine_tok {pid dex vault p to q dest : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (can : CanReceive c dex p to) (reqs_rest : ∀ l ∈ asking c rest, CanReceive c dex l.1 l.2)
    (d : Withdraw.Call) (tok_to : tokens d.after to = tokens c to + free c p)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (c' : Chain)
    (tok_r : ∀ l ∈ asking c rest, tokens c' l.2 = tokens d.after l.2 + paidTo d.after (asking c rest) l.2)
    (unchanged' : ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c rest).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = d.after.acctOrEmpty k)
    (h_paid_congr : ∀ k, paidTo d.after (asking c rest) k = paidTo c (asking c rest) k)
    (mem : (q, dest) ∈ (p, to) :: asking c rest) :
    tokens c' dest = tokens c dest + paidTo c ((p, to) :: asking c rest) dest := by
  have h_to_not_rest : to ∉ rest.map (·.1) :=
    by
    have h_use := fun a b hab =>
      (portfolio_ne_token_or_vault (vault := vault) (all (a, b) (List.mem_cons_of_mem _ hab)).1).1 p
        to can
    have h_lem := @List.mem_map.{0, 0}
    have h_lem_1 := @paidTo_cons_eq
    have h_lem_2 := @paidTo_cons_ne
    have h_lem_3 := @paidTo_not_mem
    simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, ne_eq, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, Prod.mk.injEq, List.mem_map, implies_true]
    intro x
    obtain ⟨left, right⟩ := all
    obtain ⟨left, right_1⟩ := left
    apply Not.intro
    intro a
    have fwd : ¬to = to := h_use to x a
    have fwd_1 : paidTo c ((pid, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_2 : paidTo c ((x, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_3 : paidTo c ((q, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_4 : paidTo c ((to, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_5 : paidTo c ((dex, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_6 : paidTo c' ((p, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_7 : paidTo c' ((dex, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_8 : paidTo c ((vault, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_9 : paidTo c' ((to, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_10 : paidTo c ((p, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_11 : paidTo c ((dest, to) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd
    have fwd_12 : paidTo c' ((dest, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_13 : paidTo c' ((pid, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_14 : paidTo c' ((x, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_15 : paidTo c' ((q, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    have fwd_16 : paidTo c' ((vault, to) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd
    simp_all only [not_true_eq_false]
  have h_to_vault : to ≠ vault := by
    have h_use := can.differ
    have h_use_1 := ready.named
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    have h_lem_2 := @paidTo_not_mem
    have h_lem_3 := @List.mem_map.{0, 0}
    subst h_use_1
    simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, Prod.mk.injEq, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, vaultOf, List.nodup_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_self, and_true, ne_eq, List.mem_map,
      implies_true]
  have h_to_c' : to ∉ (asking c rest).map (·.2) → tokens c' to = tokens d.after to :=
    by
    intro _
    have h_use := unchanged' to
    have h_use_1 := h_to_not_rest
    have h_use_2 := h_to_vault
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    have h_lem_2 := @paidTo_not_mem
    have h_lem_3 := @List.mem_map.{0, 0}
    rename_i a
    have fwd : c'.acctOrEmpty to = (Attempt.after d).acctOrEmpty to :=
      unchanged' to h_to_not_rest a h_to_vault
    have fwd_1 : paidTo c ((dex, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_2 : paidTo c' ((pid, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_3 : paidTo c ((pid, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_4 : paidTo c' ((vault, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_5 : paidTo c ((dest, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_6 : paidTo c ((q, to) :: rest) vault = paidTo c rest vault := paidTo_cons_ne h_to_vault
    have fwd_7 : paidTo c' ((q, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_8 : paidTo c' ((dex, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_9 : paidTo c' ((dest, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_10 : paidTo c' ((p, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_11 : paidTo c' ((to, to) :: rest) vault = paidTo c' rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_12 : paidTo c ((vault, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_13 : paidTo c ((to, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_14 : paidTo c ((p, to) :: rest) vault = paidTo c rest vault :=
      paidTo_cons_ne h_to_vault
    have fwd_15 : paidTo c (asking c rest) to = 0 := paidTo_not_mem a
    have fwd_16 : paidTo c' (asking c rest) to = 0 := paidTo_not_mem a
    simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, tokens, ne_eq, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, Prod.mk.injEq, not_false_eq_true, exists_const,
      imp_self, List.mem_map, implies_true, Nat.add_left_cancel_iff]
  have h_dest_other : dest ≠ to → tokens d.after dest = tokens c dest :=
    by
    intro _
    have h_use := mem
    have h_use_1 := reqs_rest
    have h_use_2 := unchanged
    have h_use_3 := ready.named
    have h_use_4 :=
      (portfolio_ne_token_or_vault (vault := vault) (all (p, to) List.mem_cons_self).1).1
    have h_lem := @paidTo_cons_eq
    have h_lem_1 := @paidTo_cons_ne
    have h_lem_2 := @paidTo_not_mem
    have h_lem_3 := @List.mem_map.{0, 0}
    rename_i a
    subst h_use_3
    have fwd : paidTo c ((pid, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_1 : paidTo c' ((pid, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_2 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_3 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_4 : paidTo c ((dex, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_5 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_6 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_7 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_8 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_9 : paidTo c ((to, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_10 : paidTo c' ((dest, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_11 : paidTo c ((p, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_12 : paidTo c' ((p, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_13 : paidTo c' ((to, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_14 : paidTo c' ((dex, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_15 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_16 : paidTo c ((q, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_17 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_18 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_19 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_20 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_21 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_22 : paidTo c' ((q, to) :: rest) (vaultOf c dex) = paidTo c' rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_23 : paidTo c ((dest, to) :: rest) (vaultOf c dex) = paidTo c rest (vaultOf c dex) :=
      paidTo_cons_ne h_to_vault
    have fwd_24 : (p, to).fst ≠ to := h_use_4 p to can
    have fwd_25 : paidTo c ((to, (p, to).fst) :: rest) to = paidTo c rest to :=
      paidTo_cons_ne fwd_24
    have fwd_26 : paidTo c' ((pid, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_27 : paidTo c' ((p, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_28 : paidTo c' ((dest, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_29 : paidTo c ((pid, (p, to).fst) :: rest) to = paidTo c rest to :=
      paidTo_cons_ne fwd_24
    have fwd_30 : paidTo c ((q, (p, to).fst) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_31 : paidTo c' ((q, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_32 : paidTo c' ((to, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_33 : paidTo c ((dest, (p, to).fst) :: rest) to = paidTo c rest to :=
      paidTo_cons_ne fwd_24
    have fwd_34 : paidTo c ((p, (p, to).fst) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_35 : paidTo c' ((dex, (p, to).fst) :: rest) to = paidTo c' rest to :=
      paidTo_cons_ne fwd_24
    have fwd_36 : paidTo c ((dex, (p, to).fst) :: rest) to = paidTo c rest to :=
      paidTo_cons_ne fwd_24
    simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, implies_true, tokens, Prod.exists,
      exists_and_right, exists_eq_right, not_exists, exists_const, not_false_eq_true, ne_eq,
      Prod.mk.injEq, and_false, false_or, List.mem_map, vaultOf, Nat.add_left_cancel_iff]
    have fwd_25 :
      paidTo c' ((dest, to) :: rest) (dexAt c dex).vaultPda =
        paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_26 : paidTo c' ((q, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_27 :
      paidTo c' ((q, to) :: rest) (dexAt c dex).vaultPda = paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_28 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_29 : paidTo c ((pid, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_30 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_31 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_32 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_33 : paidTo c ((p, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_34 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_35 : paidTo c' ((pid, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_36 :
      paidTo c' ((to, to) :: rest) (dexAt c dex).vaultPda = paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_37 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_38 : paidTo c' ((to, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_39 : paidTo c ((dex, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_40 : paidTo c ((dest, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_41 : paidTo c' ((p, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_42 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne a
    have fwd_43 :
      paidTo c' ((dex, to) :: rest) (dexAt c dex).vaultPda =
        paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_44 :
      paidTo c ((dex, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_45 : paidTo c ((q, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_46 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_47 : paidTo c ((to, p) :: rest) to = paidTo c rest to := paidTo_cons_ne fwd_24
    have fwd_48 : paidTo c' ((dex, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_49 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_50 :
      paidTo c ((pid, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_51 :
      paidTo c ((dest, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_52 :
      paidTo c ((p, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_53 :
      paidTo c ((q, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_54 :
      paidTo c ((to, to) :: rest) (dexAt c dex).vaultPda = paidTo c rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_55 :
      paidTo c' ((pid, to) :: rest) (dexAt c dex).vaultPda =
        paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_56 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_57 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    have fwd_58 : paidTo c' ((dest, p) :: rest) to = paidTo c' rest to := paidTo_cons_ne fwd_24
    have fwd_59 :
      paidTo c' ((p, to) :: rest) (dexAt c dex).vaultPda = paidTo c' rest (dexAt c dex).vaultPda :=
      paidTo_cons_ne h_to_vault
    have fwd_60 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne a
    simp_all only [not_false_eq_true]
    obtain ⟨left, right⟩ := all
    obtain ⟨left, right_1⟩ := left
    (grind [CanReceive, vaultOf, tokens, paidTo_cons_eq, paidTo_cons_ne, paidTo_not_mem,
        List.mem_map])
  have h_use := tok_r
  have h_use_1 := tok_to
  by_cases h_case_34 : dest = to
  · by_cases h_case_35 : to ∈ (asking c rest).map (·.2)
    · have h_lem := @paidTo_cons_eq
      have h_lem_1 := @paidTo_cons_ne
      have h_lem_2 := @paidTo_not_mem
      have h_lem_3 := @List.mem_map.{0, 0}
      subst h_case_34
      have fwd : paidTo c' ((pid, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_1 : paidTo c ((p, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_2 : paidTo c ((q, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c' ((dest, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c' ((vault, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_5 : paidTo c' ((q, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_6 : paidTo c' ((p, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_7 : paidTo c ((vault, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_8 : paidTo c ((dest, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_9 : paidTo c ((pid, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c' ((dex, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_11 : paidTo c ((dex, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [Prod.forall, Nat.add_left_cancel_iff, implies_true, Prod.exists,
        exists_and_right, exists_eq_right, not_exists, ne_eq, List.mem_map, List.mem_cons,
        forall_eq_or_imp, Prod.mk.injEq, and_true, not_true_eq_false, false_implies,
        Nat.add_eq_left, not_false_eq_true]
      have fwd : paidTo c' ((pid, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_1 : paidTo c ((p, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_2 : paidTo c ((q, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c' ((dest, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c' ((vault, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_5 : paidTo c' ((q, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_6 : paidTo c' ((p, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_7 : paidTo c ((vault, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_8 : paidTo c ((dest, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_9 : paidTo c ((pid, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c' ((dex, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_11 : paidTo c ((dex, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := all
      obtain ⟨w, h⟩ := h_case_35
      obtain ⟨left, right_1⟩ := left
      have fwd : paidTo c' ((w, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_1 : paidTo c ((w, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [not_false_eq_true]
      (grind [paidTo_cons_eq, paidTo_cons_ne, paidTo_not_mem, List.mem_map])
    · have h_lem := @paidTo_cons_eq
      have h_lem_1 := @paidTo_cons_ne
      have h_lem_2 := @paidTo_not_mem
      have h_lem_3 := @List.mem_map.{0, 0}
      subst h_case_34
      have fwd : c'.acctOrEmpty dest = (Attempt.after d).acctOrEmpty dest :=
        unchanged' dest h_to_not_rest h_case_35 h_to_vault
      have fwd_1 : paidTo c' ((pid, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_2 : paidTo c ((p, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c ((q, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c' ((dest, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_5 : paidTo c' ((vault, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_6 : paidTo c' ((q, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_7 : paidTo c' ((p, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_8 : paidTo c ((vault, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_9 : paidTo c ((dest, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c ((pid, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_11 : paidTo c' ((dex, dest) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_12 : paidTo c ((dex, dest) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_13 : paidTo c (asking c rest) dest = 0 := paidTo_not_mem h_case_35
      have fwd_14 : paidTo c' (asking c rest) dest = 0 := paidTo_not_mem h_case_35
      simp_all only [Prod.forall, Nat.add_left_cancel_iff, implies_true, Prod.exists,
        exists_and_right, exists_eq_right, not_exists, ne_eq, List.mem_map, List.mem_cons,
        forall_eq_or_imp, Prod.mk.injEq, and_true, not_false_eq_true, forall_const,
        not_true_eq_false, Nat.add_eq_left, false_implies, Nat.add_zero]
  · by_cases h_case_35 : to ∈ (asking c rest).map (·.2)
    · have h_lem := @paidTo_cons_eq
      have h_lem_1 := @paidTo_cons_ne
      have h_lem_2 := @paidTo_not_mem
      have h_lem_3 := @List.mem_map.{0, 0}
      have fwd : tokens (Attempt.after d) dest = tokens c dest := h_dest_other h_case_34
      have fwd_1 : paidTo c ((vault, dest) :: rest) to = paidTo c rest to :=
        paidTo_cons_ne h_case_34
      have fwd_2 : paidTo c ((dex, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c' ((pid, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_5 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_6 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_7 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_8 : paidTo c' ((vault, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_9 : paidTo c ((pid, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_11 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_12 : paidTo c' ((vault, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_13 : paidTo c ((dest, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_14 : paidTo c ((q, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_15 : paidTo c' ((q, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_16 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_17 : paidTo c' ((dex, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_18 : paidTo c' ((dest, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_19 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_20 : paidTo c' ((p, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_21 : paidTo c' ((to, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_22 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_23 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_24 : paidTo c ((to, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_25 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_26 : paidTo c ((vault, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_27 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_28 : paidTo c ((p, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.add_left_cancel_iff, ne_eq,
        implies_true, Prod.exists, exists_and_right, exists_eq_right, not_exists, Prod.mk.injEq,
        and_false, false_or, not_true_eq_false, false_implies, not_false_eq_true, imp_self,
        List.mem_map]
      have fwd_1 : paidTo c ((vault, dest) :: rest) to = paidTo c rest to :=
        paidTo_cons_ne h_case_34
      have fwd_2 : paidTo c ((dex, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c' ((pid, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_5 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_6 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_7 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_8 : paidTo c' ((vault, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_9 : paidTo c ((pid, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_11 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_12 : paidTo c' ((vault, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_13 : paidTo c ((dest, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_14 : paidTo c ((q, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_15 : paidTo c' ((q, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_16 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_17 : paidTo c' ((dex, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_18 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_19 : paidTo c' ((dest, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_20 : paidTo c' ((p, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_21 : paidTo c' ((to, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_22 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_23 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_24 : paidTo c ((to, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_25 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_26 : paidTo c ((vault, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_27 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_28 : paidTo c ((p, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := all
      obtain ⟨w, h⟩ := h_case_35
      obtain ⟨left, right_1⟩ := left
      have fwd_1 : paidTo c ((w, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_2 : paidTo c ((w, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_3 : paidTo c' ((w, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_4 : paidTo c' ((w, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [not_false_eq_true]
      (grind [paidTo_cons_eq, paidTo_cons_ne, paidTo_not_mem, List.mem_map])
    · have h_lem := @paidTo_cons_eq
      have h_lem_1 := @paidTo_cons_ne
      have h_lem_2 := @paidTo_not_mem
      have h_lem_3 := @List.mem_map.{0, 0}
      have fwd : tokens (Attempt.after d) dest = tokens c dest := h_dest_other h_case_34
      have fwd_1 : tokens c' to = tokens (Attempt.after d) to := h_to_c' h_case_35
      have fwd_2 : c'.acctOrEmpty to = (Attempt.after d).acctOrEmpty to :=
        unchanged' to h_to_not_rest h_case_35 h_to_vault
      have fwd_3 : paidTo c ((vault, dest) :: rest) to = paidTo c rest to :=
        paidTo_cons_ne h_case_34
      have fwd_4 : paidTo c ((dex, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_5 : paidTo c' ((pid, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_6 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_7 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_8 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_9 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_10 : paidTo c' ((vault, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_11 : paidTo c ((pid, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_12 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_13 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_14 : paidTo c' ((vault, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_15 : paidTo c ((dest, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_16 : paidTo c ((q, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_17 : paidTo c' ((q, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_18 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_19 : paidTo c' ((dex, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_20 : paidTo c' ((dest, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_21 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_22 : paidTo c' ((p, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_23 : paidTo c' ((to, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_24 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_25 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_26 : paidTo c ((to, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_27 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_28 : paidTo c ((vault, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_29 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_30 : paidTo c ((p, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_31 : paidTo c (asking c rest) to = 0 := paidTo_not_mem h_case_35
      have fwd_32 : paidTo c' (asking c rest) to = 0 := paidTo_not_mem h_case_35
      simp_all only [List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.add_left_cancel_iff, ne_eq,
        implies_true, Prod.exists, exists_and_right, exists_eq_right, not_exists, Prod.mk.injEq,
        and_false, false_or, not_false_eq_true, imp_self, List.mem_map]
      have fwd_2 : paidTo c ((vault, dest) :: rest) to = paidTo c rest to :=
        paidTo_cons_ne h_case_34
      have fwd_3 : paidTo c ((dex, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_4 : paidTo c' ((pid, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_5 : paidTo c ((to, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_6 : paidTo c' ((dex, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_7 : paidTo c ((dest, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_8 : paidTo c ((q, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_9 : paidTo c' ((vault, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_10 : paidTo c ((pid, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_11 : paidTo c ((p, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_12 : paidTo c ((pid, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_13 : paidTo c' ((vault, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_14 : paidTo c ((dest, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_15 : paidTo c ((q, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_16 : paidTo c' ((q, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_17 : paidTo c ((dex, dest) :: rest) to = paidTo c rest to := paidTo_cons_ne h_case_34
      have fwd_18 : paidTo c' ((dex, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_19 : paidTo c' ((dest, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_20 : paidTo c' ((dest, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_21 : paidTo c' ((p, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_22 : paidTo c' ((to, to) :: rest) vault = paidTo c' rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_23 : paidTo c' ((to, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_24 : paidTo c' ((p, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_25 : paidTo c ((to, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_26 : paidTo c' ((pid, dest) :: rest) to = paidTo c' rest to :=
        paidTo_cons_ne h_case_34
      have fwd_27 : paidTo c ((vault, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      have fwd_28 : paidTo c' ((q, dest) :: rest) to = paidTo c' rest to := paidTo_cons_ne h_case_34
      have fwd_29 : paidTo c ((p, to) :: rest) vault = paidTo c rest vault :=
        paidTo_cons_ne h_to_vault
      simp_all only [not_false_eq_true]
      obtain ⟨left, right⟩ := all
      obtain ⟨left, right_1⟩ := left
      (grind [paidTo_cons_eq, paidTo_cons_ne, paidTo_not_mem, List.mem_map])

private theorem cons_ne_combine_pfl {pid dex vault p to q dest : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs_rest : ∀ l ∈ asking c rest, CanReceive c dex l.1 l.2)
    (d : Withdraw.Call) (pfl_p : portfolioAt d.after p = { portfolioAt c p with capital := 0 })
    (pos_p : positions d.after p = positions c p) (c' : Chain)
    (pfls' : ∀ l ∈ rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions d.after l.1 ∧
      portfolioAt c' l.1 = { portfolioAt d.after l.1 with capital := 0 })
    (unchanged' : ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c rest).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = d.after.acctOrEmpty k)
    (h_rest : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = c.acctOrEmpty l.1)
    (mem : (q, dest) ∈ (p, to) :: rest) :
    Headline.money c' q = 0 ∧ positions c' q = positions c q ∧
    portfolioAt c' q = { portfolioAt c q with capital := 0 } := by
  have h_p_ask : p ∉ (asking c rest).map (·.2) :=
    by
    have h_use := portfolio_not_mem_asking_dest (all (p, to) List.mem_cons_self).1 reqs_rest
    have h_lem := @List.mem_cons.{0}
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, forall_eq_or_imp, Prod.forall, Headline.money,
      Nat.add_eq_zero_iff, ne_eq, Prod.mk.injEq, List.mem_cons, implies_true, exists_const,
      not_false_eq_true]
  have h_p_vault : p ≠ vault :=
    by
    have h_use :
      ∀ {x_0 : Pubkey}, Headline.VaultUsable c dex → vaultOf c dex = x_0 → (p, to).fst ≠ x_0 :=
      (portfolio_ne_token_or_vault (all (p, to) List.mem_cons_self).1).2
    have h_use_1 := ready.usable
    have h_use_2 := ready.named
    have h_lem := @List.mem_cons.{0}
    subst h_use_2
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, forall_eq_or_imp, Prod.forall, Headline.money,
      Nat.add_eq_zero_iff, Prod.mk.injEq, ne_eq, forall_const, forall_eq', List.mem_cons,
      implies_true, not_false_eq_true]
  have h_p_c' : c'.acctOrEmpty p = d.after.acctOrEmpty p :=
    by
    have h_use := unchanged' p
    have h_use_1 := nodup
    have h_use_2 := h_p_ask
    have h_use_3 := h_p_vault
    have h_lem := @List.mem_cons.{0}
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, forall_eq_or_imp, Prod.forall, Headline.money,
      Nat.add_eq_zero_iff, ne_eq, Prod.mk.injEq, not_false_eq_true, exists_const, implies_true,
      forall_const, and_self, List.mem_cons]
  have h_lock_p : (portfolioAt c p).totalLockedMm = 0 :=
    by
    have h_use :=
      (nothing_locked ready.sane (all (p, to) List.mem_cons_self).1
          (all (p, to) List.mem_cons_self).2).1
    have h_lem := @List.mem_cons.{0}
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, forall_eq_or_imp, Prod.forall, Headline.money,
      Nat.add_eq_zero_iff, ne_eq, Prod.mk.injEq, not_false_eq_true, implies_true, List.mem_cons]
  have h_view_q :
    (q, dest) ∈ rest →
      portfolioAt d.after q = portfolioAt c q ∧
        positions d.after q = positions c q ∧ free d.after q = free c q :=
    by
    intro _
    have h_use := h_rest
    have h_lem := @chain_view_congr
    have h_lem_1 := @List.mem_cons.{0}
    rename_i a
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    have fwd_1 : (Attempt.after d).acctOrEmpty (q, dest).fst = c.acctOrEmpty (q, dest).fst :=
      h_rest (q, dest) a
    have fwd_2 :
      Headline.money c' (q, dest).fst = 0 ∧
        positions c' (q, dest).fst = positions (Attempt.after d) (q, dest).fst ∧
          portfolioAt c' (q, dest).fst =
            let __src := portfolioAt (Attempt.after d) (q, dest).fst;
            { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
              matcherCtx := __src.matcherCtx, capital := 0, totalLockedMm := __src.totalLockedMm,
              totalMm := __src.totalMm, totalIm := __src.totalIm } :=
      pfls' (q, dest) a
    have fwd_3 :
      portfolioAt c' p = portfolioAt (Attempt.after d) p ∧
        positions c' p = positions (Attempt.after d) p ∧ free c' p = free (Attempt.after d) p :=
      chain_view_congr h_p_c'
    have fwd_4 :
      portfolioAt (Attempt.after d) (q, dest).fst = portfolioAt c (q, dest).fst ∧
        positions (Attempt.after d) (q, dest).fst = positions c (q, dest).fst ∧
          free (Attempt.after d) (q, dest).fst = free c (q, dest).fst :=
      chain_view_congr fwd_1
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, forall_eq_or_imp, Prod.forall, Headline.money,
      Nat.add_eq_zero_iff, ne_eq, implies_true, Prod.mk.injEq, or_true, not_false_eq_true,
      List.mem_cons, and_self]
  have h_use := pfls'
  have h_use_1 := chain_view_congr h_p_c'
  have h_use_2 := pfl_p
  have h_use_3 := pos_p
  have h_use_4 := h_view_q
  by_cases h_case_48 : q = p
  · have h_lem := @List.mem_cons.{0}
    subst h_case_48
    simp_all only [Prod.forall, Headline.money, UInt64.toNat_zero, Nat.zero_add, and_self, and_true,
      List.mem_map, Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq, implies_true,
      Nat.add_eq_zero_iff, true_and, List.mem_cons, List.map_cons, List.nodup_cons,
      forall_eq_or_imp, Prod.mk.injEq, or_false, not_false_eq_true, Nat.add_zero]
  · have h_lem := @List.mem_cons.{0}
    have fwd : PortfolioOf c pid dex (q, dest).fst ∧ NoOpenPosition c (q, dest).fst :=
      all (q, dest) mem
    obtain ⟨left, right⟩ := h_use_1
    obtain ⟨left_1, right_1⟩ := fwd
    obtain ⟨left_2, right⟩ := right
    (grind [List.mem_cons, Headline.money])

private theorem everybodyCanLeave_cons_ne_combine {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (nz : free c p ≠ 0) (d : Withdraw.Call) (hc : d.c = c) (hpid : d.pid = pid) (hdex : d.dex.key = dex)
    (hpfl : d.pfl.key = p) (hdest : d.dest.key = to) (hsg : d.sg = [(portfolioAt c p).owner])
    (hamt : d.amount = (portfolioAt c p).capital) (ok : d.ok) (can : CanReceive c dex p to)
    (hsl : d.after.slot = c.slot) (tok_to : tokens d.after to = tokens c to + free c p)
    (tok_v : tokens d.after vault + free c p = tokens c vault)
    (pfl_p : portfolioAt d.after p = { portfolioAt c p with capital := 0 })
    (pos_p : positions d.after p = positions c p)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (c' : Chain) (lv : Leave pid dex d.after (asking d.after rest) c') (sl' : c'.slot = d.after.slot)
    (tok_r : ∀ l ∈ asking d.after rest, tokens c' l.2 = tokens d.after l.2 + paidTo d.after (asking d.after rest) l.2)
    (tok_v' : tokens c' vault + (rest.map fun l => free d.after l.1).sum = tokens d.after vault)
    (pfls' : ∀ l ∈ rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions d.after l.1 ∧
      portfolioAt c' l.1 = { portfolioAt d.after l.1 with capital := 0 })
    (unchanged' : ∀ k, k ∉ rest.map (·.1) → k ∉ (asking d.after rest).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = d.after.acctOrEmpty k)
    (reqs_rest : ∀ l ∈ asking c rest, CanReceive c dex l.1 l.2) :
    Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
    (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
    tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
    (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
      portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
    ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
      c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_ask_ne : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Leavers}, asking c ((p, x_0) :: x_1) = (p, x_0) :: asking c x_1 :=
      asking_cons_ne nz
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
  have h_rest : ∀ l ∈ rest, d.after.acctOrEmpty l.1 = c.acctOrEmpty l.1 :=
    by
    intro l
    intro _
    have h_use := call_rest_unchanged ready nodup all can unchanged
    rename_i a
    subst hc hpid hdex hpfl hdest
    have fwd :
      Headline.money c' l.fst = 0 ∧
        positions c' l.fst = positions (Attempt.after d) l.fst ∧
          portfolioAt c' l.fst =
            let __src := portfolioAt (Attempt.after d) l.fst;
            { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
              matcherCtx := __src.matcherCtx, capital := 0, totalLockedMm := __src.totalLockedMm,
              totalMm := __src.totalMm, totalIm := __src.totalIm } :=
      pfls' l a
    have fwd_1 : (Attempt.after d).acctOrEmpty l.fst = d.c.acctOrEmpty l.fst := h_use l a
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
  have h_ask_congr : asking d.after rest = asking c rest :=
    by
    have h_use := asking_congr h_rest
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
  have h_paid_congr : ∀ k, paidTo d.after (asking c rest) k = paidTo c (asking c rest) k :=
    by
    intro k
    have h_use := h_rest
    have h_lem := @paidTo_congr
    have h_lem_1 := @asking_mem
    subst hc hpid hdex hpfl hdest
    have fwd : paidTo (Attempt.after d) rest vault = paidTo d.c rest vault :=
      paidTo_congr h_rest vault
    have fwd_1 : paidTo (Attempt.after d) rest k = paidTo d.c rest k := paidTo_congr h_rest k
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, implies_true, List.map_cons, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [paidTo_congr, asking_mem])
  have h_sum_rest : (rest.map fun l => free d.after l.1).sum = (rest.map fun l => free c l.1).sum :=
    by
    have h_use : ∀ {x_0 x_1 : List Nat}, x_0 = x_1 → x_0.sum = x_1.sum :=
      congrArg (List.sum : List Nat → Nat)
    have h_use_1 := h_rest
    have h_lem := @List.map_congr_left.{0, 0}
    have h_lem_1 := @chain_view_congr
    subst hc hpid hdex hpfl hdest
    have fwd :
      Eq (α := List ChainAcct)
        (List.map (fun (a : Pubkey × Pubkey) => (Attempt.after d).acctOrEmpty a.fst) rest)
        (List.map (fun (a : Pubkey × Pubkey) => d.c.acctOrEmpty a.fst) rest) :=
      List.map_congr_left h_use_1
    have fwd_1 :
      Eq (α := List Nat)
        (List.map (fun (a : Pubkey × Pubkey) => tokens c' a.snd) (asking (Attempt.after d) rest))
        (List.map
          (fun (a : Pubkey × Pubkey) =>
            tokens (Attempt.after d) a.snd +
              paidTo (Attempt.after d) (asking (Attempt.after d) rest) a.snd)
          (asking (Attempt.after d) rest)) :=
      List.map_congr_left tok_r
    have fwd_2 :
      Eq (α := Nat)
        (List.sum
          (List.map (fun (a : Pubkey × Pubkey) => tokens c' a.snd) (asking (Attempt.after d) rest)))
        (List.sum
          (List.map
            (fun (a : Pubkey × Pubkey) =>
              tokens (Attempt.after d) a.snd +
                paidTo (Attempt.after d) (asking (Attempt.after d) rest) a.snd)
            (asking (Attempt.after d) rest))) :=
      h_use fwd_1
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, implies_true, List.map_inj_left, List.map_cons, List.nodup_cons,
      List.mem_cons, forall_eq_or_imp]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [List.map_congr_left, chain_view_congr])
  have h_lv : Leave pid dex c ((p, to) :: asking c rest) c' :=
    by
    have h_use :
      ∀ {x_0 : Leavers} {x_1 : Chain},
        Leave pid dex (Attempt.after d) x_0 x_1 → Leave pid dex d.c ((p, to) :: x_0) x_1 :=
      Leave.step d hpid hdex hpfl hdest (hc ▸ hsg) (hc ▸ hamt) ok
    have h_use_1 := lv
    have h_use_2 := hc
    have h_use_3 := h_ask_congr
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
  have h_use := h_lv
  have h_use_1 := sl'
  have h_use_2 := hsl
  have h_use_3 := tok_v
  have h_use_4 := tok_v'
  have h_use_5 := h_sum_rest
  have h_use_6 := unchanged
  have h_use_7 := unchanged'
  have h_use_8 := h_ask_congr
  have h_use_9 := fun a b hab =>
    cons_ne_combine_tok (q := a) (dest := b) ready all can reqs_rest d tok_to unchanged c'
      (h_ask_congr ▸ tok_r) (h_ask_congr ▸ unchanged') h_paid_congr hab
  have h_use_10 := fun a b hab =>
    cons_ne_combine_pfl (q := a) (dest := b) ready nodup all reqs_rest d pfl_p pos_p c' pfls'
      (h_ask_congr ▸ unchanged') h_rest hab
  subst hc hpid hdex hpfl hdest
  simp_all only [Prod.forall, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
    not_exists, ne_eq, exists_const, not_false_eq_true, implies_true, List.map_cons,
    List.nodup_cons, List.mem_cons, Prod.mk.injEq, forall_eq_or_imp, List.sum_cons, true_and,
    or_false, and_self, not_or, and_true]
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := all
  obtain ⟨left_1, right_2⟩ := left_1
  (grind [])

private theorem everybodyCanLeave_cons_ne_of_call {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (nz : free c p ≠ 0) (can : CanReceive c dex p to) (d : Withdraw.Call)
    (hc : d.c = c) (hpid : d.pid = pid) (hdex : d.dex.key = dex) (hpfl : d.pfl.key = p) (hdest : d.dest.key = to)
    (hsg : d.sg = [(portfolioAt c p).owner]) (hamt : d.amount = (portfolioAt c p).capital) (ok : d.ok)
    (ready' : Payable d.after pid dex vault) (hsl : d.after.slot = c.slot)
    (tok_to : tokens d.after to = tokens c to + free c p)
    (tok_v : tokens d.after vault + free c p = tokens c vault)
    (pfl_p : portfolioAt d.after p = { portfolioAt c p with capital := 0 })
    (pos_p : positions d.after p = positions c p)
    (unchanged : ∀ k, k ≠ p → k ≠ to → k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k)
    (ih : ∀ {c' : Chain}, Payable c' pid dex vault → (rest.map (·.1)).Nodup →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', Leave pid dex c' (asking c' rest) c'' ∧ c''.slot = c'.slot ∧
        (∀ l ∈ asking c' rest, tokens c'' l.2 = tokens c' l.2 + paidTo c' (asking c' rest) l.2) ∧
        tokens c'' vault + (rest.map fun l => free c' l.1).sum = tokens c' vault ∧
        (∀ l ∈ rest, Headline.money c'' l.1 = 0 ∧ positions c'' l.1 = positions c' l.1 ∧
          portfolioAt c'' l.1 = { portfolioAt c' l.1 with capital := 0 }) ∧
        ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c' rest).map (·.2) → k ≠ vault →
          c''.acctOrEmpty k = c'.acctOrEmpty k) :
    ∃ c', Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
      tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_ask_ne : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Leavers}, asking c ((p, x_0) :: x_1) = (p, x_0) :: asking c x_1 :=
      asking_cons_ne nz
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp, true_and]
  have h_ih_pre :
    (rest.map (·.1)).Nodup ∧
      (∀ l ∈ rest, PortfolioOf d.after pid dex l.1 ∧ NoOpenPosition d.after l.1) ∧
        (∀ l ∈ asking d.after rest,
          CanReceive d.after dex l.1 l.2 ∧
            tokens d.after l.2 + paidTo d.after (asking d.after rest) l.2 < 2 ^ 64) :=
    by
    have h_use :=
      everybodyCanLeave_cons_ne_ih_pre ready nodup all reqs nz d hc hpid hdex hpfl hdest ok tok_to
        unchanged
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, ne_eq, forall_const, List.map_cons, List.nodup_cons, and_true,
      List.mem_cons, forall_eq_or_imp, true_and]
    obtain ⟨left, right⟩ := h_use
    obtain ⟨left_1, right_1⟩ := reqs
    obtain ⟨left_2, right_2⟩ := all
    obtain ⟨left_3, right⟩ := right
    obtain ⟨left_2, right_3⟩ := left_2
    (grind [])
  have h_ex :
    ∃ c'',
      Leave pid dex d.after (asking d.after rest) c'' ∧
        c''.slot = d.after.slot ∧
          (∀ l ∈ asking d.after rest,
              tokens c'' l.2 = tokens d.after l.2 + paidTo d.after (asking d.after rest) l.2) ∧
            tokens c'' vault + (rest.map fun l => free d.after l.1).sum = tokens d.after vault ∧
              (∀ l ∈ rest,
                  Headline.money c'' l.1 = 0 ∧
                    positions c'' l.1 = positions d.after l.1 ∧
                      portfolioAt c'' l.1 = { portfolioAt d.after l.1 with capital := 0 }) ∧
                ∀ k,
                  k ∉ rest.map (·.1) →
                    k ∉ (asking d.after rest).map (·.2) →
                      k ≠ vault → c''.acctOrEmpty k = d.after.acctOrEmpty k :=
    by
    have h_use := ih ready' h_ih_pre.1 h_ih_pre.2.1 h_ih_pre.2.2
    subst hc hpid hdex hpfl hdest
    simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, ne_eq, forall_const, List.map_cons, List.nodup_cons, and_true,
      List.mem_cons, forall_eq_or_imp, true_and]
  have h_use :=
    everybodyCanLeave_cons_ne_combine ready nodup all nz d hc hpid hdex hpfl hdest hsg hamt ok can
      hsl tok_to tok_v pfl_p pos_p unchanged
  have h_use_1 := fun l hl => (reqs l (h_ask_ne ▸ List.mem_cons_of_mem _ hl)).1
  set_option tactic.hygienic false in cases h_case_24 : h_ex
  subst hc hpid hdex hpfl hdest h_case_24
  simp_all only [List.mem_cons, or_true, implies_true, Prod.forall, Nat.reducePow, List.mem_map,
    Prod.exists, exists_and_right, exists_eq_right, not_exists, ne_eq, forall_const, List.map_cons,
    List.nodup_cons, and_true, forall_eq_or_imp, true_and, List.sum_cons, not_or, not_false_eq_true,
    and_imp]
  obtain ⟨left, right⟩ := h_ih_pre
  obtain ⟨left_1, right_1⟩ := h
  obtain ⟨left_2, right_2⟩ := reqs
  obtain ⟨left_3, right_3⟩ := all
  obtain ⟨left_4, right⟩ := right
  obtain ⟨left_5, right_1⟩ := right_1
  obtain ⟨left_3, right_4⟩ := left_3
  obtain ⟨left_6, right_1⟩ := right_1
  obtain ⟨left_7, right_1⟩ := right_1
  obtain ⟨left_8, right_1⟩ := right_1
  (grind [])

private theorem everybodyCanLeave_cons_ne {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (nz : free c p ≠ 0)
    (ih : ∀ {c' : Chain}, Payable c' pid dex vault → (rest.map (·.1)).Nodup →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', Leave pid dex c' (asking c' rest) c'' ∧ c''.slot = c'.slot ∧
        (∀ l ∈ asking c' rest, tokens c'' l.2 = tokens c' l.2 + paidTo c' (asking c' rest) l.2) ∧
        tokens c'' vault + (rest.map fun l => free c' l.1).sum = tokens c' vault ∧
        (∀ l ∈ rest, Headline.money c'' l.1 = 0 ∧ positions c'' l.1 = positions c' l.1 ∧
          portfolioAt c'' l.1 = { portfolioAt c' l.1 with capital := 0 }) ∧
        ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c' rest).map (·.2) → k ≠ vault →
          c''.acctOrEmpty k = c'.acctOrEmpty k) :
    ∃ c', Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
      tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_ask_ne : asking c ((p, to) :: rest) = (p, to) :: asking c rest :=
    by
    have h_use :
      ∀ {x_0 : Pubkey} {x_1 : Leavers}, asking c ((p, x_0) :: x_1) = (p, x_0) :: asking c x_1 :=
      asking_cons_ne nz
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      ne_eq, forall_const]
  have h_can : CanReceive c dex p to :=
    by
    have h_use := (reqs (p, to) (h_ask_ne ▸ List.mem_cons_self)).1
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      true_and, ne_eq, forall_const]
  have h_room : tokens c to + free c p < 2 ^ 64 :=
    by
    have h_use := (reqs (p, to) (h_ask_ne ▸ List.mem_cons_self)).2
    have h_use_1 := paidTo_free_le (c := c) (l := (p, to)) (h_ask_ne ▸ List.mem_cons_self)
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      true_and, ne_eq, forall_const, gt_iff_lt]
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := all
    obtain ⟨left_2, right_2⟩ := reqs
    obtain ⟨left_1, right_3⟩ := left_1
    (omega)
  have h_one :
    ∃ d : Withdraw.Call,
      d.c = c ∧
        d.pid = pid ∧
          d.dex.key = dex ∧
            d.pfl.key = p ∧
              d.dest.key = to ∧
                d.sg = [(portfolioAt c p).owner] ∧
                  d.amount = (portfolioAt c p).capital ∧
                    d.ok ∧
                      Payable d.after pid dex vault ∧
                        d.after.slot = c.slot ∧
                          tokens d.after to = tokens c to + free c p ∧
                            tokens d.after vault + free c p = tokens c vault ∧
                              portfolioAt d.after p = { portfolioAt c p with capital := 0 } ∧
                                positions d.after p = positions c p ∧
                                  ∀ k,
                                    k ≠ p →
                                      k ≠ to →
                                        k ≠ vault → d.after.acctOrEmpty k = c.acctOrEmpty k :=
    by
    have h_use :=
      one_leaves ready (all (p, to) List.mem_cons_self).1 (all (p, to) List.mem_cons_self).2 nz
        h_can h_room
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
      true_and, ne_eq, forall_const]
  have h_use := everybodyCanLeave_cons_ne_of_call ready nodup all reqs nz h_can
  have h_use_1 :
    ∀ {x_0 : Chain},
      Payable x_0 pid dex vault →
        (List.map (fun (x : Pubkey × Pubkey) => x.fst) rest).Nodup →
          (∀ (l : Pubkey × Pubkey),
              l ∈ rest → PortfolioOf x_0 pid dex l.fst ∧ NoOpenPosition x_0 l.fst) →
            (∀ (l : Pubkey × Pubkey),
                l ∈ asking x_0 rest →
                  CanReceive x_0 dex l.fst l.snd ∧
                    tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd < 2 ^ 64) →
              ∃ (c'' : Chain),
                Leave pid dex x_0 (asking x_0 rest) c'' ∧
                  c''.slot = x_0.slot ∧
                    (∀ (l : Pubkey × Pubkey),
                        l ∈ asking x_0 rest →
                          tokens c'' l.snd =
                            tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd) ∧
                      tokens c'' vault +
                            (List.map (fun (l : Pubkey × Pubkey) => free x_0 l.fst) rest).sum =
                          tokens x_0 vault ∧
                        (∀ (l : Pubkey × Pubkey),
                            l ∈ rest →
                              Headline.money c'' l.fst = 0 ∧
                                positions c'' l.fst = positions x_0 l.fst ∧
                                  portfolioAt c'' l.fst =
                                    let __src := portfolioAt x_0 l.fst;
                                    { reserved := __src.reserved, dex := __src.dex,
                                      owner := __src.owner, matcherCtx := __src.matcherCtx,
                                      capital := 0, totalLockedMm := __src.totalLockedMm,
                                      totalMm := __src.totalMm, totalIm := __src.totalIm }) ∧
                          ∀ (k : Pubkey),
                            ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) rest →
                              ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking x_0 rest) →
                                k ≠ vault → c''.acctOrEmpty k = x_0.acctOrEmpty k :=
    ih
  set_option tactic.hygienic false in cases h_case_37 : h_one
  subst h_case_37
  simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, List.mem_cons, forall_eq_or_imp, Prod.forall, Nat.reducePow,
    true_and, ne_eq, forall_const, List.sum_cons, not_or, and_imp]
  obtain ⟨left, right⟩ := nodup
  obtain ⟨left_1, right_1⟩ := all
  obtain ⟨left_2, right_2⟩ := reqs
  obtain ⟨left_3, right_3⟩ := h
  obtain ⟨left_1, right_4⟩ := left_1
  obtain ⟨left_4, right_3⟩ := right_3
  obtain ⟨left_5, right_3⟩ := right_3
  obtain ⟨left_6, right_3⟩ := right_3
  obtain ⟨left_7, right_3⟩ := right_3
  obtain ⟨left_8, right_3⟩ := right_3
  obtain ⟨left_9, right_3⟩ := right_3
  obtain ⟨left_10, right_3⟩ := right_3
  obtain ⟨left_11, right_3⟩ := right_3
  obtain ⟨left_12, right_3⟩ := right_3
  obtain ⟨left_13, right_3⟩ := right_3
  obtain ⟨left_14, right_3⟩ := right_3
  obtain ⟨left_15, right_3⟩ := right_3
  obtain ⟨left_16, right_3⟩ := right_3
  subst left_3 left_4 left_5 left_6 left_7
  (grind [])

private theorem everybodyCanLeave_nil {pid dex vault : Pubkey} {c : Chain} :
    ∃ c', Leave pid dex c (asking c []) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c [], tokens c' l.2 = tokens c l.2 + paidTo c (asking c []) l.2) ∧
      tokens c' vault + (([] : Leavers).map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ ([] : Leavers), Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ([] : Leavers).map (·.1) → k ∉ (asking c []).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_use : ∀ {x_0 x_1 : Pubkey}, Leave x_0 x_1 c [] c := Leave.done c
  simp_all only [asking, ne_eq, decide_not, List.filter_nil, List.not_mem_nil, false_implies,
    implies_true, List.map_nil, List.sum_nil, Nat.add_zero, not_false_eq_true, forall_const,
    true_and]
  (grind [asking])

private theorem everybodyCanLeave_cons {pid dex vault p to : Pubkey} {rest : Leavers} {c : Chain}
    (ready : Payable c pid dex vault) (nodup : (((p, to) :: rest).map (·.1)).Nodup)
    (all : ∀ l ∈ (p, to) :: rest, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1)
    (reqs : ∀ l ∈ asking c ((p, to) :: rest), CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2 < 2 ^ 64)
    (ih : ∀ {c' : Chain}, Payable c' pid dex vault → (rest.map (·.1)).Nodup →
      (∀ l ∈ rest, PortfolioOf c' pid dex l.1 ∧ NoOpenPosition c' l.1) →
      (∀ l ∈ asking c' rest, CanReceive c' dex l.1 l.2 ∧
        tokens c' l.2 + paidTo c' (asking c' rest) l.2 < 2 ^ 64) →
      ∃ c'', Leave pid dex c' (asking c' rest) c'' ∧ c''.slot = c'.slot ∧
        (∀ l ∈ asking c' rest, tokens c'' l.2 = tokens c' l.2 + paidTo c' (asking c' rest) l.2) ∧
        tokens c'' vault + (rest.map fun l => free c' l.1).sum = tokens c' vault ∧
        (∀ l ∈ rest, Headline.money c'' l.1 = 0 ∧ positions c'' l.1 = positions c' l.1 ∧
          portfolioAt c'' l.1 = { portfolioAt c' l.1 with capital := 0 }) ∧
        ∀ k, k ∉ rest.map (·.1) → k ∉ (asking c' rest).map (·.2) → k ≠ vault →
          c''.acctOrEmpty k = c'.acctOrEmpty k) :
    ∃ c', Leave pid dex c (asking c ((p, to) :: rest)) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c ((p, to) :: rest), tokens c' l.2 = tokens c l.2 + paidTo c (asking c ((p, to) :: rest)) l.2) ∧
      tokens c' vault + (((p, to) :: rest).map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ (p, to) :: rest, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ ((p, to) :: rest).map (·.1) → k ∉ (asking c ((p, to) :: rest)).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  have h_use := everybodyCanLeave_cons_zero ready nodup all reqs
  have h_use_1 := nodup
  have h_use_2 := all
  have h_use_3 := reqs
  have h_use_4 :
    ∀ {x_0 : Chain},
      Payable x_0 pid dex vault →
        (List.map (fun (x : Pubkey × Pubkey) => x.fst) rest).Nodup →
          (∀ (l : Pubkey × Pubkey),
              l ∈ rest → PortfolioOf x_0 pid dex l.fst ∧ NoOpenPosition x_0 l.fst) →
            (∀ (l : Pubkey × Pubkey),
                l ∈ asking x_0 rest →
                  CanReceive x_0 dex l.fst l.snd ∧
                    tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd < 2 ^ 64) →
              ∃ (c'' : Chain),
                Leave pid dex x_0 (asking x_0 rest) c'' ∧
                  c''.slot = x_0.slot ∧
                    (∀ (l : Pubkey × Pubkey),
                        l ∈ asking x_0 rest →
                          tokens c'' l.snd =
                            tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd) ∧
                      tokens c'' vault +
                            (List.map (fun (l : Pubkey × Pubkey) => free x_0 l.fst) rest).sum =
                          tokens x_0 vault ∧
                        (∀ (l : Pubkey × Pubkey),
                            l ∈ rest →
                              Headline.money c'' l.fst = 0 ∧
                                positions c'' l.fst = positions x_0 l.fst ∧
                                  portfolioAt c'' l.fst =
                                    let __src := portfolioAt x_0 l.fst;
                                    { reserved := __src.reserved, dex := __src.dex,
                                      owner := __src.owner, matcherCtx := __src.matcherCtx,
                                      capital := 0, totalLockedMm := __src.totalLockedMm,
                                      totalMm := __src.totalMm, totalIm := __src.totalIm }) ∧
                          ∀ (k : Pubkey),
                            ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) rest →
                              ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking x_0 rest) →
                                k ≠ vault → c''.acctOrEmpty k = x_0.acctOrEmpty k :=
    ih
  have h_use_5 := everybodyCanLeave_cons_ne ready nodup all reqs
  have h_use_6 :
    ∀ {x_0 : Chain},
      Payable x_0 pid dex vault →
        (List.map (fun (x : Pubkey × Pubkey) => x.fst) rest).Nodup →
          (∀ (l : Pubkey × Pubkey),
              l ∈ rest → PortfolioOf x_0 pid dex l.fst ∧ NoOpenPosition x_0 l.fst) →
            (∀ (l : Pubkey × Pubkey),
                l ∈ asking x_0 rest →
                  CanReceive x_0 dex l.fst l.snd ∧
                    tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd < 2 ^ 64) →
              ∃ (c'' : Chain),
                Leave pid dex x_0 (asking x_0 rest) c'' ∧
                  c''.slot = x_0.slot ∧
                    (∀ (l : Pubkey × Pubkey),
                        l ∈ asking x_0 rest →
                          tokens c'' l.snd =
                            tokens x_0 l.snd + paidTo x_0 (asking x_0 rest) l.snd) ∧
                      tokens c'' vault +
                            (List.map (fun (l : Pubkey × Pubkey) => free x_0 l.fst) rest).sum =
                          tokens x_0 vault ∧
                        (∀ (l : Pubkey × Pubkey),
                            l ∈ rest →
                              Headline.money c'' l.fst = 0 ∧
                                positions c'' l.fst = positions x_0 l.fst ∧
                                  portfolioAt c'' l.fst =
                                    let __src := portfolioAt x_0 l.fst;
                                    { reserved := __src.reserved, dex := __src.dex,
                                      owner := __src.owner, matcherCtx := __src.matcherCtx,
                                      capital := 0, totalLockedMm := __src.totalLockedMm,
                                      totalMm := __src.totalMm, totalIm := __src.totalIm }) ∧
                          ∀ (k : Pubkey),
                            ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) rest →
                              ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking x_0 rest) →
                                k ≠ vault → c''.acctOrEmpty k = x_0.acctOrEmpty k :=
    ih
  by_cases h_case_6 : free c p = 0
  · have h_lem := @asking_cons_zero
    have fwd : asking c ((p, p) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_1 : asking c ((p, pid) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_2 : asking c ((p, dex) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_3 : asking c ((p, to) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_4 : asking c ((p, vault) :: rest) = asking c rest := asking_cons_zero h_case_6
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, and_self, implies_true, Nat.reducePow, true_and,
      Prod.forall, ne_eq, forall_const, List.sum_cons, Nat.zero_add, forall_eq_or_imp, not_or,
      and_imp, forall_exists_index, exists_const, not_false_eq_true, not_true_eq_false,
      false_implies]
    have fwd : asking c ((p, p) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_1 : asking c ((p, pid) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_2 : asking c ((p, dex) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_3 : asking c ((p, to) :: rest) = asking c rest := asking_cons_zero h_case_6
    have fwd_4 : asking c ((p, vault) :: rest) = asking c rest := asking_cons_zero h_case_6
    simp_all only
    obtain ⟨left, right⟩ := nodup
    obtain ⟨left_1, right_1⟩ := h_use_2
    obtain ⟨left_1, right_2⟩ := left_1
    (grind [asking_cons_zero])
  · have h_lem := @asking_cons_zero
    have fwd :
      ∃ (c' : Chain),
        Leave pid dex c (asking c ((p, to) :: rest)) c' ∧
          c'.slot = c.slot ∧
            (∀ (l : Pubkey × Pubkey),
                l ∈ asking c ((p, to) :: rest) →
                  tokens c' l.snd = tokens c l.snd + paidTo c (asking c ((p, to) :: rest)) l.snd) ∧
              tokens c' vault +
                    List.sum
                      (List.map (fun (l : Pubkey × Pubkey) => free c l.fst) ((p, to) :: rest)) =
                  tokens c vault ∧
                (∀ (l : Pubkey × Pubkey),
                    l ∈ (p, to) :: rest →
                      Headline.money c' l.fst = 0 ∧
                        positions c' l.fst = positions c l.fst ∧
                          portfolioAt c' l.fst =
                            have __src := portfolioAt c l.fst;
                            { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
                              matcherCtx := __src.matcherCtx, capital := 0,
                              totalLockedMm := __src.totalLockedMm, totalMm := __src.totalMm,
                              totalIm := __src.totalIm }) ∧
                  ∀ (k : Pubkey),
                    ¬Membership.mem (γ := List Pubkey)
                          (List.map (fun (x : Pubkey × Pubkey) => x.fst) ((p, to) :: rest)) k →
                      ¬Membership.mem (γ := List Pubkey)
                            (List.map (fun (x : Pubkey × Pubkey) => x.snd)
                              (asking c ((p, to) :: rest)))
                            k →
                        k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k :=
      h_use_5 h_case_6 @ih
    simp_all only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, List.mem_cons, and_self, implies_true, Nat.reducePow,
      Prod.forall, ne_eq, forall_const, List.sum_cons, forall_eq_or_imp, not_or, and_imp,
      forall_exists_index, false_implies, exists_const, not_false_eq_true]

private theorem everybodyCanLeave_aux {pid dex vault : Pubkey} (leavers : Leavers) (c : Chain) :
    Payable c pid dex vault → (leavers.map (·.1)).Nodup →
    (∀ l ∈ leavers, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1) →
    (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
    ∃ c', Leave pid dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
      tokens c' vault + (leavers.map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  intro _
  intro _
  intro _
  intro _
  set_option tactic.hygienic false in induction leavers generalizing c
  · have h_lem := @everybodyCanLeave_nil
    have h_lem_1 := @everybodyCanLeave_cons
    simp_all only [List.map_nil, List.nodup_nil, List.not_mem_nil, false_implies, implies_true,
      Nat.reducePow, Prod.forall, List.sum_nil, Nat.add_zero, not_false_eq_true, List.mem_map,
      Prod.exists, exists_eq_right, not_exists, ne_eq, forall_const, true_and, List.map_cons,
      List.nodup_cons, exists_and_right, List.mem_cons, forall_eq_or_imp, List.sum_cons, not_or,
      and_imp]
  · have h_lem := @everybodyCanLeave_nil
    have h_lem_1 := @everybodyCanLeave_cons
    rename_i a_1 a_2 a_3
    simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, ne_eq, List.map_cons, List.nodup_cons, List.mem_cons,
      forall_eq_or_imp, List.map_nil, List.sum_nil, Nat.add_zero, List.not_mem_nil, false_implies,
      implies_true, not_false_eq_true, forall_const, true_and, List.sum_cons, not_or, and_imp]
    obtain ⟨fst, snd⟩ := head
    obtain ⟨left, right⟩ := a_1
    obtain ⟨left_1, right_1⟩ := a_2
    obtain ⟨left_1, right_2⟩ := left_1
    simp_all only [not_false_eq_true, implies_true]
    apply @h_lem_1
    · simp_all only
    · intro x
      simp_all only [not_false_eq_true]
    · simp_all only
    · simp_all only
    · simp_all only
    · intro a_1 b a_2
      (grind [everybodyCanLeave_cons])
    · intro a_1 b a_2
      simp_all only [true_and]
      (grind [everybodyCanLeave_cons])
    · intro c' a_1 a_2 a_4
      (grind [everybodyCanLeave_cons])

/-- `Payable`-based induction over `leavers`. -/
theorem everybodyCanLeave_of_payable {pid dex vault : Pubkey} (leavers : Leavers) :
    ∀ {c : Chain}, Payable c pid dex vault → (leavers.map (·.1)).Nodup →
    (∀ l ∈ leavers, PortfolioOf c pid dex l.1 ∧ NoOpenPosition c l.1) →
    (∀ l ∈ asking c leavers, CanReceive c dex l.1 l.2 ∧
      tokens c l.2 + paidTo c (asking c leavers) l.2 < 2 ^ 64) →
    ∃ c', Leave pid dex c (asking c leavers) c' ∧ c'.slot = c.slot ∧
      (∀ l ∈ asking c leavers, tokens c' l.2 = tokens c l.2 + paidTo c (asking c leavers) l.2) ∧
      tokens c' vault + (leavers.map fun l => free c l.1).sum = tokens c vault ∧
      (∀ l ∈ leavers, Headline.money c' l.1 = 0 ∧ positions c' l.1 = positions c l.1 ∧
        portfolioAt c' l.1 = { portfolioAt c l.1 with capital := 0 }) ∧
      ∀ k, k ∉ leavers.map (·.1) → k ∉ (asking c leavers).map (·.2) → k ≠ vault →
        c'.acctOrEmpty k = c.acctOrEmpty k := by
  intro c
  intro _
  intro _
  intro _
  intro _
  have h_use :
    ∀ {x_0 x_1 x_2 : Pubkey},
      Payable c x_0 x_1 x_2 →
        (List.map (fun (x : Pubkey × Pubkey) => x.fst) leavers).Nodup →
          (∀ (l : Pubkey × Pubkey),
              l ∈ leavers → PortfolioOf c x_0 x_1 l.fst ∧ NoOpenPosition c l.fst) →
            (∀ (l : Pubkey × Pubkey),
                l ∈ asking c leavers →
                  CanReceive c x_1 l.fst l.snd ∧
                    tokens c l.snd + paidTo c (asking c leavers) l.snd < 2 ^ 64) →
              ∃ (c' : Chain),
                Leave x_0 x_1 c (asking c leavers) c' ∧
                  c'.slot = c.slot ∧
                    (∀ (l : Pubkey × Pubkey),
                        l ∈ asking c leavers →
                          tokens c' l.snd = tokens c l.snd + paidTo c (asking c leavers) l.snd) ∧
                      tokens c' x_2 +
                            (List.map (fun (l : Pubkey × Pubkey) => free c l.fst) leavers).sum =
                          tokens c x_2 ∧
                        (∀ (l : Pubkey × Pubkey),
                            l ∈ leavers →
                              Headline.money c' l.fst = 0 ∧
                                positions c' l.fst = positions c l.fst ∧
                                  portfolioAt c' l.fst =
                                    have __src := portfolioAt c l.fst;
                                    { reserved := __src.reserved, dex := __src.dex,
                                      owner := __src.owner, matcherCtx := __src.matcherCtx,
                                      capital := 0, totalLockedMm := __src.totalLockedMm,
                                      totalMm := __src.totalMm, totalIm := __src.totalIm }) ∧
                          ∀ (k : Pubkey),
                            ¬k ∈ List.map (fun (x : Pubkey × Pubkey) => x.fst) leavers →
                              ¬k ∈
                                    List.map (fun (x : Pubkey × Pubkey) => x.snd)
                                      (asking c leavers) →
                                k ≠ x_2 → c'.acctOrEmpty k = c.acctOrEmpty k :=
    everybodyCanLeave_aux leavers c
  rename_i a a_1 a_2 a_3
  have fwd :
    ∃ (c' : Chain),
      Leave pid dex c (asking c leavers) c' ∧
        c'.slot = c.slot ∧
          (∀ (l : Pubkey × Pubkey),
              l ∈ asking c leavers →
                tokens c' l.snd = tokens c l.snd + paidTo c (asking c leavers) l.snd) ∧
            tokens c' vault +
                  List.sum (List.map (fun (l : Pubkey × Pubkey) => free c l.fst) leavers) =
                tokens c vault ∧
              (∀ (l : Pubkey × Pubkey),
                  l ∈ leavers →
                    Headline.money c' l.fst = 0 ∧
                      positions c' l.fst = positions c l.fst ∧
                        portfolioAt c' l.fst =
                          have __src := portfolioAt c l.fst;
                          { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
                            matcherCtx := __src.matcherCtx, capital := 0,
                            totalLockedMm := __src.totalLockedMm, totalMm := __src.totalMm,
                            totalIm := __src.totalIm }) ∧
                ∀ (k : Pubkey),
                  ¬Membership.mem (γ := List Pubkey)
                        (List.map (fun (x : Pubkey × Pubkey) => x.fst) leavers) k →
                    ¬Membership.mem (γ := List Pubkey)
                          (List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking c leavers)) k →
                      k ≠ vault → c'.acctOrEmpty k = c.acctOrEmpty k :=
    h_use a a_1 a_2 a_3
  simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, ne_eq, forall_const]

/-- Hint: induction over the list, from a `Payable` chain, with `one_leaves`. Of the sum that an account
gets, less is left to come after each step, so its room lasts. -/
theorem everybodyCanLeave : EverybodyCanLeave := by
  intro dep
  intro c
  intro dex
  intro leavers
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  intro _
  have h_lem := @payable
  have h_lem_1 := @everybodyCanLeave_of_payable
  rename_i a a_1 a_2 a_3 a_4 a_5 a_6
  have fwd : Payable c dep.progId dex (vaultOf c dex) := payable a a_1 a_2 a_3
  have fwd_1 :
    ∃ (c' : Chain),
      Leave dep.progId dex c (asking c leavers) c' ∧
        c'.slot = c.slot ∧
          (∀ (l : Pubkey × Pubkey),
              l ∈ asking c leavers →
                tokens c' l.snd = tokens c l.snd + paidTo c (asking c leavers) l.snd) ∧
            tokens c' (vaultOf c dex) +
                  List.sum (List.map (fun (l : Pubkey × Pubkey) => free c l.fst) leavers) =
                tokens c (vaultOf c dex) ∧
              (∀ (l : Pubkey × Pubkey),
                  l ∈ leavers →
                    Headline.money c' l.fst = 0 ∧
                      positions c' l.fst = positions c l.fst ∧
                        portfolioAt c' l.fst =
                          have __src := portfolioAt c l.fst;
                          { reserved := __src.reserved, dex := __src.dex, owner := __src.owner,
                            matcherCtx := __src.matcherCtx, capital := 0,
                            totalLockedMm := __src.totalLockedMm, totalMm := __src.totalMm,
                            totalIm := __src.totalIm }) ∧
                ∀ (k : Pubkey),
                  ¬Membership.mem (γ := List Pubkey)
                        (List.map (fun (x : Pubkey × Pubkey) => x.fst) leavers) k →
                    ¬Membership.mem (γ := List Pubkey)
                          (List.map (fun (x : Pubkey × Pubkey) => x.snd) (asking c leavers)) k →
                      k ≠ vaultOf c dex → c'.acctOrEmpty k = c.acctOrEmpty k :=
    everybodyCanLeave_of_payable leavers fwd a_4 a_5 a_6
  simp_all only [Prod.forall, Nat.reducePow, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right, not_exists, ne_eq]

end Percolator.Core.Proofs.EverybodyOut
