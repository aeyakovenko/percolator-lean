import Percolator.Reward.Audit.EveryBidderPaid
import Percolator.Reward.Proofs.ClaimsWithinPot
import Percolator.Reward.Proofs.HistoryVault

/-! # Everybody who bid is paid (1): one claim -/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.EveryBidderPaid
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Reward Percolator.Reward.Audit Percolator.Reward.Audit.History
open Percolator.Reward.Audit.EveryBidderPaid

/-! ### Sums over the list, and the authority -/

theorem paidTo_cons (c : Chain) (b : Pubkey × Pubkey) (rest : Bidders) (k : Pubkey) :
    paidTo c (b :: rest) k = paidTo c [b] k + paidTo c rest k := by
  unfold paidTo
  rw [← List.singleton_append, List.filter_append, List.map_append, List.sum_append]

theorem rentOf_cons (c : Chain) (b : Pubkey × Pubkey) (rest : Bidders) (k : Pubkey) :
    rentOf c (b :: rest) k = rentOf c [b] k + rentOf c rest k := by
  unfold rentOf
  rw [← List.singleton_append, List.filter_append, List.map_append, List.sum_append]

theorem paidTo_congr {c c' : Chain} {all : Bidders} (same : ∀ b ∈ all, share c' b.1 = share c b.1) (k : Pubkey) :
    paidTo c' all k = paidTo c all k := by
  unfold paidTo
  exact congrArg _ (List.map_congr_left fun b h => same b (List.mem_filter.mp h).1)

theorem rentOf_congr {c c' : Chain} {all : Bidders} (who : ∀ b ∈ all, bidder c' b.1 = bidder c b.1)
    (held : ∀ b ∈ all, lamports c' b.1 = lamports c b.1) (k : Pubkey) : rentOf c' all k = rentOf c all k := by
  have filtered : all.filter (fun b => decide (bidder c' b.1 = k)) = all.filter (fun b => decide (bidder c b.1 = k)) :=
    List.filter_congr fun b h => by rw [who b h]
  unfold rentOf
  rw [filtered]
  exact congrArg _ (List.map_congr_left fun b h => held b (List.mem_filter.mp h).1)

theorem authority_unique {c : Chain} {pid cfg k k' : Pubkey} (first : IsAuthority c pid cfg k)
    (second : IsAuthority c pid cfg k') : k = k' :=
  pubkeyToBytes_injective (((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp first).1.symm.trans
    ((DslPdaQuery.pdaMatchesBytes_eq_true_iff ..).mp second).1)

theorem writable_at (metas : List TxAccMeta) (i : Nat) (h : i < metas.length) (says : metas[i].isWritable = true) :
    metaIsWritable metas metas[i].key = true :=
  ChainLiveness.metaIsWritable_of_getElem metas h says

/-! ### What the instructions need of the chain, and keep -/

/-- It does not ask for `Backed`: a claim is signed, and the signer of an `Attempt` need not be one that `dep`
allows. -/
structure Good (pid cfg authority : Pubkey) (m : Nat) (c : Chain) : Prop where
  reward : IsReward c pid cfg
  before : History.Before pid cfg m c
  notSystem : pid ≠ systemProgId
  signer : IsAuthority c pid cfg authority
  order : QuoteInOrder c cfg

theorem good {dep : Deployment} {c : Chain} {cfg authority : Pubkey} (backed : Backed dep cfg c)
    (addresses : AuthorityIsOurs dep cfg) (reward : IsReward c dep.progId cfg) (alone : OwnAuthority c dep.progId cfg)
    (signer : IsAuthority c dep.progId cfg authority) (order : QuoteInOrder c cfg) :
    ∃ m, Good dep.progId cfg authority m c := by
  obtain ⟨m, funds, books, inv, -⟩ := History.funds_of_backed backed addresses reward alone
  have sound := (inv cfg).2 ((History.isReward_iff ..).mp reward).2
  exact ⟨m, reward, ⟨books, fun _ => funds, fun _ => alone, fun _ => sound, backed.2.2.1⟩, backed.2.1, signer, order⟩

/-- An instruction keeps a chain `Good`. `c` is the chain before it, `m` right after it, and `c'` once the accounts
without lamports are gone. -/
theorem Good.next {pid cfg authority : Pubkey} {floor : Nat} {c m c' : Chain} (ready : Good pid cfg authority floor c)
    (books : History.Books pid m) (funds : IsReward m pid cfg → History.Funds pid cfg floor m)
    (live : ∀ k, (m.acctOrEmpty k).lamports ≠ 0 → c'.acctOrEmpty k = m.acctOrEmpty k)
    (dead : ∀ k, c'.acctOrEmpty k = m.acctOrEmpty k ∨
      (c'.acctOrEmpty k).owner ≠ pid ∧ (m.acctOrEmpty k).owner ≠ pid)
    (reward : IsReward c' pid cfg)
    (records : ∀ g, IsReward c' pid g → IsReward c pid g ∧ History.SameReward (rewardAt c g) (rewardAt c' g))
    (rate : History.RateOk (rewardAt c' cfg)) (order : QuoteInOrder c' cfg) : Good pid cfg authority floor c' := by
  have calm : ∀ k, History.Calm pid m c' k := fun k => by
    rcases dead k with same | ⟨now, was⟩
    · refine ⟨fun is => ⟨?_, by rw [same], ?_⟩, fun is => ?_⟩
      · unfold History.Tagged at is ⊢
        rwa [same]
      · rw [same]
        exact books.live k is
      · unfold History.Tagged at is ⊢
        rwa [same] at is
    · exact ⟨fun is => absurd is.1 was, fun is => absurd is.1 now⟩
  have bump : ∀ g, IsReward c' pid g → (rewardAt c' g).pdaBump = (rewardAt c g).pdaBump := fun g is => by
    rw [(records g is).2]
  have signer : IsAuthority c' pid cfg authority := by
    unfold IsAuthority authoritySeeds
    rw [bump cfg reward]
    exact ready.signer
  have carried : ∀ g, IsReward c' pid g → ∀ k, IsAuthority c' pid g k → IsAuthority c pid g k := fun g is k own => by
    unfold IsAuthority authoritySeeds at own ⊢
    rwa [bump g is] at own
  have alone : OwnAuthority c' pid cfg :=
    ⟨fun g k is own mine => (ready.before.alone ready.reward).1 g k (records g is).1 (carried g is k own)
      (carried cfg reward k mine),
    fun g k is mine => (ready.before.alone ready.reward).2 g k (records g is).1 (carried cfg reward k mine)⟩
  have sound := (ready.before.sound ready.reward).same (records cfg reward).2 rate
  have money : History.Funds pid cfg floor c' :=
    History.funds_quiet books calm funds (fun _ _ k _ _ _ held _ => .same (live k held.live)) reward
  exact ⟨reward, ⟨History.books_calm books calm, fun _ => money, fun _ => alone, fun _ => sound,
    ready.before.program⟩, ready.notSystem, signer, order⟩

/-- No instruction turns an account into a program. -/
theorem commit_executable (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (s : SvmState) (k : Pubkey)
    (plain : (c.acctOrEmpty k).executable = false) :
    ((commitIx c metas signers s).acctOrEmpty k).executable = false := by
  have spec : ∀ (ms : List TxAccMeta) (seen : List Pubkey) (j : Nat) (h : j < ms.length)
      (h' : j < (txAccSpecsAux c metas signers seen ms).length),
      ((txAccSpecsAux c metas signers seen ms)[j]).isDup = false →
      ((txAccSpecsAux c metas signers seen ms)[j]).isExecutable =
        if (c.acctOrEmpty ms[j].key).executable then 1 else 0 := by
    intro ms
    induction ms with
    | nil => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | cons m rest ih =>
      intro seen j h h' first
      cases j with
      | zero =>
        simp only [txAccSpecsAux, List.getElem_cons_zero] at first ⊢
        split at first
        · cases first
        · rfl
      | succ j =>
        simp only [txAccSpecsAux, List.getElem_cons_succ] at first ⊢
        exact ih _ _ (Nat.lt_of_succ_lt_succ h) _ first
  rcases commitIx_accts_cases c metas signers s k with same | ⟨j, h, key, -, first, written⟩
  · unfold Chain.acctOrEmpty at plain ⊢
    rw [same]
    exact plain
  · unfold Chain.acctOrEmpty
    rw [written]
    change (_ != 0) = false
    unfold txAccSpecs at first ⊢
    rw [spec metas [] j h _ first, key, plain]
    rfl

/-- The same once the accounts without lamports are gone, and the slot stays. -/
theorem after_keeps {op : UInt8} {n : Nat} {entry : Ptr → SolanaM Unit} (d : Attempt entry op n) (ok : d.ok) :
    d.after.slot = d.c.slot ∧
    ∀ k, (d.c.acctOrEmpty k).executable = false → (d.after.acctOrEmpty k).executable = false := by
  obtain ⟨post, run, accepted⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed
    rw [Attempt.result_of_run _ run accepted]
  rw [d.after_eq ⟨post, run, accepted⟩, committed]
  refine ⟨rfl, fun k plain => ?_⟩
  have now := commit_executable d.c d.metas d.sg post k plain
  unfold Chain.acctOrEmpty at now ⊢
  unfold removeEmptied
  cases get : (commitIx d.c d.metas d.sg post).accts k with
  | none => simp [get]
  | some a =>
    simp only [get] at now ⊢
    split
    · next b found =>
      split at found
      · cases found
      · cases found; exact now
    · rfl

/-! ### One claim -/

theorem claim_works {c : Chain} {pid cfg authority r to : Pubkey} {rest : Bidders} {floor : Nat} (ready : Good pid cfg authority floor c)
    (order : InOrder c cfg authority ((r, to) :: rest)) (is : OpenBid c pid cfg r)
    (settled : (epochAt c (bidAt c r).epochAcc).settled = 1) :
    ∃ d : ClaimQuote.Call, d.c = c ∧ d.pid = pid ∧ d.config.key = cfg ∧ d.receipt.key = r ∧ d.bidderTok.key = to ∧
      d.sg = [bidder c r] ∧ d.ok := by
  have books := ready.before.books
  have funds := ready.before.funds ready.reward
  have first : (r, to) ∈ (r, to) :: rest := List.mem_cons_self
  have keys := order.differ _ first
  let metas : List TxAccMeta := [⟨cfg, true⟩, ⟨(bidAt c r).epochAcc, false⟩, ⟨r, true⟩, ⟨bidder c r, true⟩,
    ⟨authority, false⟩, ⟨(rewardAt c cfg).quoteVault, true⟩, ⟨to, true⟩, ⟨(rewardAt c cfg).quoteMint, false⟩,
    ⟨splTokenProgId, false⟩]
  obtain ⟨auth, isAuth, held, -⟩ := funds.accounts
  have sizes : ∀ m ∈ metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH := by
    intro m listed
    simp only [metas, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (c.acctOrEmpty cfg).data.size = _ from ready.reward.2.2.1]; decide
    · rw [show (c.acctOrEmpty (bidAt c r).epochAcc).data.size = _ from is.2.1.2.2.1]; decide
    · rw [show (c.acctOrEmpty r).data.size = _ from is.1.1.2.2.1]; decide
    · exact order.sizes _ (.inr ⟨_, first, .inl rfl⟩)
    · exact order.sizes _ (.inl (by simp))
    · rw [show (c.acctOrEmpty (rewardAt c cfg).quoteVault).data.size = 165 from held.token.2.1]; decide
    · exact order.sizes _ (.inr ⟨_, first, .inr rfl⟩)
    · rw [show (c.acctOrEmpty (rewardAt c cfg).quoteMint).data.size = 82 from ready.order.mint.2.1]; decide
    · exact order.sizes _ (.inl (by simp))
  have setup : LocalTxSetup c metas [bidder c r] ⟨⟨[4]⟩⟩ pid :=
    { sizes := sizes, count := (by change 9 ≤ _; decide), packet := (by change 1 ≤ _; decide), keys := keys }
  let d : ClaimQuote.Call :=
    { c := c, pid := pid, sg := [bidder c r], ix := ⟨⟨[4]⟩⟩, metas := metas, cpi := defaultCpiHandler, linked := [],
      returns := fun _ _ => none, enough := Nat.le_refl _, fits := setup.bounds,
      opcode := ⟨by change 0 < 1; decide, rfl⟩, policy := defaultCpiHandler_satisfies_cpiPolicyNested pid,
      unlinked := unlinked_nil }
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have mine : History.Payable c pid cfg r := ⟨is.1.1, is.1.2.1, is.2.1, settled⟩
  have covered : share c r ≤ (rewardAt c cfg).pendingClaims.toNat := by
    have all := books.owed cfg ready.reward [r]
      ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, fun x member => List.mem_singleton.mp member ▸ mine⟩
    change share c r + 0 ≤ _ at all
    exact all
  have pays : d.pay ≤ share c r := by
    change (if (epochAt c (bidAt c r).epochAcc).totalBids = 0 then 0 else share c r) ≤ _
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have pending : d.pay ≤ (rewardAt c cfg).pendingClaims.toNat := Nat.le_trans pays covered
  have holds : d.pay ≤ (c.acctOrEmpty (rewardAt c cfg).quoteVault).splAmount.toNat := by
    have owed := funds.owed
    unfold vaultHolds at owed
    omega
  have works := Proofs.ClaimQuote.works d
  refine works ⟨rfl, keys, ?_, ⟨?_, ?_, ?_, ?_⟩, ready.reward, ⟨is.2.1, is.2.2, settled⟩,
    ⟨is.1.1, is.1.2.1, is.1.2.2, rfl, books.stamped _ is.1.1⟩, ⟨rfl, rfl, rfl⟩,
    ⟨held.live, held.token.1, Nat.le_of_eq held.token.2.1.symm⟩, ⟨books.fits _ is.2.1, pending⟩, ?_⟩ ?_ ?_
  · exact List.mem_cons_self
  · exact writable_at metas 0 (Nat.succ_pos _) rfl
  · exact writable_at metas 2 (by change 2 < 9; decide) rfl
  · exact writable_at metas 3 (by change 3 < 9; decide) rfl
  · exact writable_at metas 5 (by change 5 < 9; decide) rfl
  · have rent := order.rent _ first
    have own : lamports c r ≤ rentOf c ((r, to) :: rest) (bidder c r) := by simp [rentOf]
    change lamports c (bidder c r) + lamports c r < 2 ^ 64
    change lamports c (bidder c r) + rentOf c _ (bidder c r) < 2 ^ 64 at rent
    omega
  · intro _
    exact ⟨writable_at metas 6 (by change 6 < 9; decide) rfl, ready.signer,
      order.sizes authority (.inl List.mem_cons_self)⟩
  · intro some_
    have owed : share c r ≠ 0 := by
      intro none
      rw [none] at pays
      exact some_ (Nat.le_zero.mp pays)
    obtain ⟨can, room⟩ := order.receive _ first owed
    have same : auth = authority := authority_unique isAuth ready.signer
    have mint := ready.order.mint
    have amount : (UInt64.ofNat d.pay).toNat = d.pay :=
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt pending (UInt64.toNat_lt _))
    have total : share c r ≤ paidTo c ((r, to) :: rest) to := by simp [paidTo]
    change SplTransferFacts (c.acctOrEmpty (rewardAt c cfg).quoteVault) (c.acctOrEmpty (rewardAt c cfg).quoteMint)
      (c.acctOrEmpty to) (rewardAt c cfg).quoteMint authority (UInt64.ofNat d.pay) (rewardAt c cfg).quoteDecimals
    exact
      { srcOwner := held.token.1, mintOwner := mint.1, dstOwner := can.token.1.1,
        srcSize := held.token.2.1, mintSize := mint.2.1, dstSize := can.token.1.2.1,
        mintInit := mint.2.2.1, mintDecimals := mint.2.2.2, srcInit := ready.order.unfrozen,
        dstInit := can.token.1.2.2, srcMint := held.mint_, dstMint := can.token.2.1,
        srcNative := funds.vaultPlain, dstNative := can.token.2.2, srcAuthority := same ▸ held.owner,
        noMatchingDelegate := .inl (by rw [held.noDelegate]; decide),
        debit := by rw [amount]; exact holds,
        credit := by
          rw [amount]
          change tokens c to + d.pay < 2 ^ 64
          change tokens c to + paidTo c ((r, to) :: rest) to < 2 ^ 64 at room
          omega,
        srcNonExec := ready.order.vault, dstNonExec := can.lives.2 }

/-- What the claims `all` moved, said of every account: unlike `AllPaid`, two of these in a row add up also where
an account that one of them pays is the bidder of the other. -/
structure Moved (c c' : Chain) (cfg : Pubkey) (all : Bidders) : Prop where
  quoteVault : (rewardAt c' cfg).quoteVault = (rewardAt c cfg).quoteVault
  vault : vaultHolds c' cfg + (all.map fun b => share c b.1).sum = vaultHolds c cfg
  owes : (rewardAt c' cfg).pendingClaims.toNat + (all.map fun b => share c b.1).sum =
    (rewardAt c cfg).pendingClaims.toNat
  gone : ∀ b ∈ all, (c'.acctOrEmpty b.1).lamports = 0
  token : ∀ k, k ≠ cfg → k ≠ (rewardAt c cfg).quoteVault → (∀ b ∈ all, k ≠ b.1) →
    tokens c' k = tokens c k + paidTo c all k
  rent : ∀ k, (∀ b ∈ all, k ≠ b.1) → lamports c' k = lamports c k + rentOf c all k
  others : ∀ k, k ≠ cfg → k ≠ (rewardAt c cfg).quoteVault → (∀ b ∈ all, k ≠ b.1 ∧ k ≠ bidder c b.1) →
    (∀ b ∈ all, share c b.1 ≠ 0 → k ≠ b.2) → c'.acctOrEmpty k = c.acctOrEmpty k

/-- What one claim does to the accounts. -/
structure Effect (d : ClaimQuote.Call) (cfg r to : Pubkey) : Prop where
  moved : Moved d.c d.after cfg [(r, to)]
  reward : IsReward d.after d.pid cfg
  config : rewardAt d.after cfg =
    { rewardAt d.c cfg with pendingClaims := (rewardAt d.after cfg).pendingClaims }
  /-- Every account but the receipt is as right after the instruction: it is not removed. -/
  live : ∀ k, k ≠ r → d.after.acctOrEmpty k = d.committed.acctOrEmpty k
  closed : (d.committed.acctOrEmpty r).owner = systemProgId ∧ (d.committed.acctOrEmpty r).lamports = 0 ∧
    (d.after.acctOrEmpty r).owner = systemProgId
  owner : ∀ k, k ≠ r → (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner
  size : ∀ k, (d.after.acctOrEmpty k).data.size ≤ (d.c.acctOrEmpty k).data.size
  bytes : ∀ k, k ≠ cfg → k ≠ r → k ≠ (rewardAt d.c cfg).quoteVault →
    (d.after.acctOrEmpty k).data.size = (d.c.acctOrEmpty k).data.size ∧
    ∀ i, i < 64 ∨ 72 ≤ i → byteArrayRead (d.after.acctOrEmpty k).data i = byteArrayRead (d.c.acctOrEmpty k).data i
  bidderData : (d.after.acctOrEmpty (bidder d.c r)).data = (d.c.acctOrEmpty (bidder d.c r)).data

theorem claim_effect {cfg authority r to : Pubkey} {rest : Bidders} (d : ClaimQuote.Call) (ok : d.ok)
    (here : d.config.key = cfg) (which : d.receipt.key = r) (into : d.bidderTok.key = to)
    (signs : d.sg = [bidder d.c r]) {floor : Nat} (ready : Good d.pid cfg authority floor d.c)
    (order : InOrder d.c cfg authority ((r, to) :: rest))
    (open_ : OpenBid d.c d.pid cfg r) : Effect d cfg r to := by
  have books := ready.before.books
  have first : (r, to) ∈ (r, to) :: rest := List.mem_cons_self
  obtain ⟨⟨isBid, -, -⟩, isEpoch⟩ := open_
  have allowed := Proofs.ClaimQuote.onlyIf.1 d ok
  have owes := Proofs.ClaimQuote.owesLess d ok
  have closes := Proofs.ClaimQuote.closesTheReceipt d ok
  have frame := Proofs.ClaimQuote.nothingElseChanges d ok
  -- the keys of the call
  have bidderIs : d.bidder.key = bidder d.c r := by
    have signed : d.bidder.key ∈ d.sg := allowed.signed
    rw [signs] at signed
    exact List.mem_singleton.mp signed
  have epochIs : d.epoch.key = (bidAt d.c r).epochAcc := by
    have said : (bidAt d.c d.receipt.key).epochAcc = d.epoch.key := allowed.receipt.2.2.1
    rw [which] at said
    exact said.symm
  have vaultIs : d.vault.key = (rewardAt d.c cfg).quoteVault := here ▸ allowed.accounts.1
  have mintIs : d.quoteMint.key = (rewardAt d.c cfg).quoteMint := here ▸ allowed.accounts.2.1
  have receiptOld : d.receipt.old = d.c.acctOrEmpty r := which ▸ rfl
  have keys := order.differ _ first
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at keys
  obtain ⟨⟨-, cfgR, cfgB, -, cfgV, cfgTo, cfgM, -⟩, ⟨-, -, -, -, -, -⟩, ⟨rB, -, -, -, -, -⟩,
    ⟨bAuth, -, bTo, bM, -⟩, -, ⟨vTo, vM, -⟩, ⟨toM, -⟩, -⟩ := keys
  -- the share is what is paid
  have pays : d.pay = share d.c r := by
    have is : d.share = share d.c r := by
      unfold share Audit.ClaimQuote.Call.share
      dsimp only
      rw [← epochIs, ← which]
      rfl
    have total : d.epoch.before.totalBids = (epochAt d.c (bidAt d.c r).epochAcc).totalBids := by rw [← epochIs]; rfl
    unfold Audit.ClaimQuote.Call.pay
    split
    case isFalse => exact is
    case isTrue none =>
      obtain ⟨rs, -, member, counted, -⟩ := books.counted _ isEpoch.1
      have within := History.said_le (c := d.c) (rs := [r]) (by simp) (all := rs)
        (fun x h => List.mem_singleton.mp h ▸ (member r).mpr ⟨isBid, rfl⟩)
      rw [← total, none] at counted
      change (bidAt d.c r).amount.toNat + 0 ≤ _ at within
      have zero : (bidAt d.c r).amount.toNat = 0 := by
        change History.said d.c rs ≤ 0 at counted
        omega
      unfold share
      dsimp only
      rw [zero, Nat.mul_zero, Nat.zero_div]
  have toNat : (UInt64.ofNat d.pay).toNat = d.pay :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt allowed.owed.2 (UInt64.toNat_lt _))
  -- what is paid moves
  have moved : d.pay ≠ 0 →
      tokens d.committed d.vault.key + d.pay = tokens d.c d.vault.key ∧
      tokens d.committed to = tokens d.c to + d.pay ∧
      OnlyBytes 64 129 (d.c.acctOrEmpty d.vault.key) (d.committed.acctOrEmpty d.vault.key) ∧
      (d.c.acctOrEmpty d.vault.key).splIsNative = 0 ∧
      OnlyBalance (d.c.acctOrEmpty to) (d.committed.acctOrEmpty to) ∧ (d.c.acctOrEmpty to).splIsNative = 0 ∧
      (d.c.acctOrEmpty to).owner = splTokenProgId := fun some_ => by
    have t := Proofs.ClaimQuote.tokensArrive d ok some_
    have left := t.left
    have arrived := t.arrived
    have source := t.sourceBytes
    have target := t.destinationBytes
    have owner := t.destination.1
    rw [into] at arrived target owner
    rw [toNat] at left arrived
    obtain ⟨can, -⟩ := order.receive _ first (pays ▸ some_)
    obtain ⟨_, _, held, _⟩ := (ready.before.funds ready.reward).accounts
    exact ⟨left, arrived, source, vaultIs ▸ (ready.before.funds ready.reward).vaultPlain, target, can.token.2.2, owner⟩
  have rOwner : (d.c.acctOrEmpty r).owner = d.pid := isBid.2.1
  have vaultOwner : (d.c.acctOrEmpty (rewardAt d.c cfg).quoteVault).owner = splTokenProgId := by
    obtain ⟨_, _, held, _⟩ := (ready.before.funds ready.reward).accounts
    exact held.token.1
  have program := ready.before.program
  -- every account but the receipt is as right after the instruction
  have rCommitted : (d.committed.acctOrEmpty r).lamports = 0 ∧ (d.committed.acctOrEmpty r).data.size = 0 ∧
      (d.committed.acctOrEmpty r).owner = systemProgId := which ▸ closes.1
  have untouched : ∀ k, k ≠ cfg → k ≠ r → k ≠ bidder d.c r →
      (d.pay ≠ 0 → k ≠ d.vault.key ∧ k ≠ to) → d.committed.acctOrEmpty k = d.c.acctOrEmpty k := by
    intro k notCfg notR notB rest_
    refine frame k fun listed => ?_
    simp only [here, which, bidderIs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, notCfg, notR, notB,
      false_or] at listed
    split at listed
    · cases listed
    · next some_ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, into] at listed
      exact listed.elim (rest_ some_).1 (rest_ some_).2
  have live : ∀ k, k ≠ r → d.after.acctOrEmpty k = d.committed.acctOrEmpty k := by
    intro k notR
    refine d.after_acct ok ?_
    by_cases isCfg : k = cfg
    · have kept : d.config.new = { d.config.old with data := d.config.new.data } := owes.2.1.2.1
      have funded : d.config.new.lamports ≠ 0 := owes.2.2.1
      have now : d.committed.acctOrEmpty d.config.key = d.config.new := (d.after_survivor ok funded).symm
      rw [isCfg, ← here, now]
      exact .inl funded
    by_cases isB : k = bidder d.c r
    · have funded : d.bidder.new.lamports ≠ 0 := fun zero => by
        have more := closes.2.1
        have old : d.receipt.old.lamports.toNat ≠ 0 := fun none =>
          allowed.receipt.1.1 (UInt64.toNat_inj.mp none)
        rw [zero] at more
        change 0 = _ at more
        omega
      have now : d.committed.acctOrEmpty d.bidder.key = d.bidder.new := (d.after_survivor ok funded).symm
      rw [isB, ← bidderIs, now]
      exact .inl funded
    by_cases changed : d.pay ≠ 0 ∧ (k = d.vault.key ∨ k = to)
    · obtain ⟨some_, which_⟩ := changed
      obtain ⟨-, -, source, plain, target, plain', -⟩ := moved some_
      left
      rcases which_ with h | h <;> rw [h]
      · rw [source.2.2.1 plain]
        obtain ⟨_, _, held, _⟩ := (ready.before.funds ready.reward).accounts
        rw [vaultIs]
        exact held.live
      · rw [target.2.2.1 plain']
        exact (order.receive _ first (pays ▸ some_)).1.lives.1
    · exact .inr (untouched k isCfg notR isB fun some_ =>
        ⟨fun h => changed ⟨some_, .inl h⟩, fun h => changed ⟨some_, .inr h⟩⟩)
  have rGone : (d.after.acctOrEmpty r).lamports = 0 ∧ (d.after.acctOrEmpty r).data.size = 0 ∧
      (d.after.acctOrEmpty r).owner = systemProgId := by
    have run := d.after_eq ok
    rw [run]
    unfold Chain.acctOrEmpty at rCommitted ⊢
    unfold removeEmptied
    cases get : d.committed.accts r with
    | none => simp [get]; rfl
    | some a =>
      simp only [get] at rCommitted ⊢
      split
      · next b found =>
        split at found
        · cases found
        · cases found; exact rCommitted
      · exact ⟨rfl, rfl, rfl⟩
  -- what each account looks like after it
  have bidderNew : d.after.acctOrEmpty (bidder d.c r) =
      { d.c.acctOrEmpty (bidder d.c r) with lamports := d.bidder.new.lamports } := by
    rw [← bidderIs]
    exact closes.2.2
  have configNew : d.after.acctOrEmpty cfg =
      { d.c.acctOrEmpty cfg with data := (d.after.acctOrEmpty cfg).data } := by
    rw [← here]
    exact owes.2.1.2.1
  have shape : ∀ k, k ≠ cfg → k ≠ r → k ≠ (rewardAt d.c cfg).quoteVault →
      OnlyBalance (d.c.acctOrEmpty k) (d.after.acctOrEmpty k) ∨
      k = bidder d.c r ∧ (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner ∧
        (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data := by
    intro k notCfg notR notV
    by_cases isB : k = bidder d.c r
    · exact .inr ⟨isB, by rw [isB, bidderNew], by rw [isB, bidderNew]⟩
    left
    rw [live k notR]
    by_cases changed : d.pay ≠ 0 ∧ k = to
    · rw [changed.2]
      exact (moved changed.1).2.2.2.2.1
    · rw [untouched k notCfg notR isB fun some_ => ⟨vaultIs ▸ notV, fun h => changed ⟨some_, h⟩⟩]
      exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  have rent : ∀ k, k ≠ r → lamports d.after k = lamports d.c k + rentOf d.c [(r, to)] k := by
    intro k notR
    by_cases isB : bidder d.c r = k
    · have more : d.bidder.new.lamports.toNat =
          d.bidder.old.lamports.toNat + d.receipt.old.lamports.toNat := closes.2.1
      have now : d.bidder.new = d.after.acctOrEmpty k := by rw [← isB, ← bidderIs]; rfl
      have old : d.bidder.old = d.c.acctOrEmpty k := by rw [← isB, ← bidderIs]; rfl
      rw [now, old, receiptOld] at more
      have own : rentOf d.c [(r, to)] k = lamports d.c r := by simp [rentOf, isB]
      rw [own]
      exact more
    have none : rentOf d.c [(r, to)] k = 0 := by simp [rentOf, isB]
    rw [none, Nat.add_zero]
    unfold lamports
    by_cases isCfg : k = cfg
    · rw [isCfg, configNew]
    by_cases isV : k = (rewardAt d.c cfg).quoteVault
    · rw [live k notR]
      by_cases some_ : d.pay = 0
      · rw [untouched k isCfg notR (Ne.symm isB) fun h => absurd some_ h]
      · obtain ⟨-, -, source, plain, -⟩ := moved some_
        rw [isV, ← vaultIs, source.2.2.1 plain]
    rcases shape k isCfg notR isV with balance | ⟨h, -⟩
    · by_cases changed : d.pay ≠ 0 ∧ k = to
      · rw [balance.2.2.1 (changed.2 ▸ (moved changed.1).2.2.2.2.2.1)]
      · rw [live k notR, untouched k isCfg notR (Ne.symm isB) fun some_ =>
          ⟨vaultIs ▸ isV, fun h => changed ⟨some_, h⟩⟩]
    · exact absurd h.symm isB
  -- the reward's record
  have configAfter : rewardAt d.after cfg =
      { rewardAt d.c cfg with pendingClaims := (rewardAt d.c cfg).pendingClaims - UInt64.ofNat d.pay } := by
    rw [← here]
    exact owes.1
  have vaultSame : (rewardAt d.after cfg).quoteVault = (rewardAt d.c cfg).quoteVault := by rw [configAfter]
  have mintSame : (rewardAt d.after cfg).quoteMint = (rewardAt d.c cfg).quoteMint := by rw [configAfter]
  have escrowSame : (rewardAt d.after cfg).targetEscrow = (rewardAt d.c cfg).targetEscrow := by rw [configAfter]
  have decimalsSame : (rewardAt d.after cfg).quoteDecimals = (rewardAt d.c cfg).quoteDecimals := by rw [configAfter]
  have reward' : IsReward d.after d.pid cfg := by
    rw [← here]
    exact owes.2.2
  have owesNow : (rewardAt d.after cfg).pendingClaims.toNat + share d.c r = (rewardAt d.c cfg).pendingClaims.toNat := by
    have enough : d.pay ≤ (rewardAt d.c cfg).pendingClaims.toNat := here ▸ allowed.owed.2
    rw [configAfter, ← pays]
    change ((rewardAt d.c cfg).pendingClaims - UInt64.ofNat d.pay).toNat + d.pay = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (toNat.symm ▸ enough)), toNat]
    omega
  have vaultNow : tokens d.after (rewardAt d.c cfg).quoteVault + share d.c r =
      tokens d.c (rewardAt d.c cfg).quoteVault := by
    have notR : (rewardAt d.c cfg).quoteVault ≠ r := fun h => by
      rw [h, rOwner] at vaultOwner
      exact program vaultOwner
    unfold tokens
    rw [live _ notR, ← pays, ← vaultIs]
    by_cases some_ : d.pay = 0
    · have notB : d.vault.key ≠ bidder d.c r := fun h => by
        have nodup := (order.differ _ first)
        rw [← h, vaultIs] at nodup
        simp at nodup
      rw [some_, untouched _ (vaultIs ▸ Ne.symm cfgV) (vaultIs ▸ notR) notB fun h => absurd some_ h]
      rfl
    · exact (moved some_).1
  have token : ∀ k, k ≠ cfg → k ≠ (rewardAt d.c cfg).quoteVault → k ≠ r →
      tokens d.after k = tokens d.c k + paidTo d.c [(r, to)] k := by
    intro k notCfg notV notR
    have sum : paidTo d.c [(r, to)] k = if to = k then d.pay else 0 := by
      by_cases h : to = k <;> simp [paidTo, h, pays]
    rw [sum]
    unfold tokens ChainAcct.splAmount
    by_cases changed : d.pay ≠ 0 ∧ k = to
    · rw [ite_eq_left changed.2.symm, changed.2,
        live to (changed.2 ▸ notR)]
      exact (moved changed.1).2.1
    have none : (if to = k then d.pay else 0) = 0 := by
      split
      · next h => exact Decidable.byContradiction fun some_ => changed ⟨some_, h.symm⟩
      · rfl
    rw [none, Nat.add_zero]
    by_cases isB : k = bidder d.c r
    · rw [isB, bidderNew]
    · rw [live k notR, untouched k notCfg notR isB fun some_ => ⟨vaultIs ▸ notV, fun h => changed ⟨some_, h⟩⟩]
  have others : ∀ k, k ≠ cfg → k ≠ (rewardAt d.c cfg).quoteVault → k ≠ r → k ≠ bidder d.c r →
      (share d.c r ≠ 0 → k ≠ to) → d.after.acctOrEmpty k = d.c.acctOrEmpty k := by
    intro k notCfg notV notR notB notTo
    rw [live k notR, untouched k notCfg notR notB fun some_ => ⟨vaultIs ▸ notV, notTo (pays ▸ some_)⟩]
  have step : Moved d.c d.after cfg [(r, to)] := by
    refine ⟨vaultSame, ?_, by simpa using owesNow, ?_, ?_, ?_, ?_⟩
    · unfold vaultHolds
      rw [vaultSame]
      simpa [tokens] using vaultNow
    · simpa using rGone.1
    · exact fun k notCfg notV notR => token k notCfg notV (notR (r, to) List.mem_cons_self)
    · exact fun k notR => rent k (notR (r, to) List.mem_cons_self)
    · intro k notCfg notV notR notTo
      exact others k notCfg notV (notR (r, to) List.mem_cons_self).1 (notR (r, to) List.mem_cons_self).2
        (notTo (r, to) List.mem_cons_self)
  have owner : ∀ k, k ≠ r → (d.after.acctOrEmpty k).owner = (d.c.acctOrEmpty k).owner := by
    intro k notR
    by_cases isCfg : k = cfg
    · rw [isCfg, configNew]
    by_cases isV : k = (rewardAt d.c cfg).quoteVault
    · rw [live k notR]
      by_cases some_ : d.pay = 0
      · have notB : k ≠ bidder d.c r := fun h => by
          have nodup := order.differ _ first
          rw [← h, isV] at nodup
          simp at nodup
        rw [untouched k isCfg notR notB fun h => absurd some_ h]
      · rw [isV, ← vaultIs]
        exact (moved some_).2.2.1.1
    rcases shape k isCfg notR isV with balance | ⟨-, same, -⟩
    · exact balance.1
    · exact same
  have size : ∀ k, (d.after.acctOrEmpty k).data.size ≤ (d.c.acctOrEmpty k).data.size := by
    intro k
    by_cases isR : k = r
    · rw [isR, rGone.2.1]
      exact Nat.zero_le _
    by_cases isCfg : k = cfg
    · have same : d.config.new.data.size = d.config.old.data.size := owes.2.1.2.2
      rw [isCfg, ← here]
      exact Nat.le_of_eq same
    by_cases isB : k = bidder d.c r
    · rw [isB, bidderNew]
      exact Nat.le_refl _
    refine Nat.le_of_eq ?_
    rw [live k isR]
    by_cases changed : d.pay ≠ 0 ∧ (k = d.vault.key ∨ k = to)
    · obtain ⟨some_, h | h⟩ := changed <;> rw [h]
      · exact (moved some_).2.2.1.2.1
      · exact (moved some_).2.2.2.2.1.2.1
    · rw [untouched k isCfg isR isB fun some_ =>
        ⟨fun h => changed ⟨some_, .inl h⟩, fun h => changed ⟨some_, .inr h⟩⟩]
  refine ⟨step, reward', by rw [configAfter], live, ⟨rCommitted.2.2, rCommitted.1, rGone.2.2⟩, owner, size,
    fun k notCfg notR notV => ?_, by rw [bidderNew]⟩
  rcases shape k notCfg notR notV with balance | ⟨-, -, data⟩
  · exact ⟨balance.2.1, balance.2.2.2⟩
  · exact ⟨by rw [data], fun _ _ => by rw [data]⟩

/-- After it the chain is as ready for the next claim as before, and one receipt is paid. -/
theorem claim_leaves {pid cfg authority r to : Pubkey} {rest : Bidders} (d : ClaimQuote.Call) (ok : d.ok)
    (mine : d.pid = pid) (here : d.config.key = cfg) (which : d.receipt.key = r) (into : d.bidderTok.key = to)
    (signs : d.sg = [bidder d.c r]) {floor : Nat} (ready : Good pid cfg authority floor d.c)
    (order : InOrder d.c cfg authority ((r, to) :: rest))
    (open_ : ∀ b ∈ (r, to) :: rest, OpenBid d.c pid cfg b.1 ∧
      (epochAt d.c (bidAt d.c b.1).epochAcc).settled = 1) :
    Good pid cfg authority floor d.after ∧ d.after.slot = d.c.slot ∧ Moved d.c d.after cfg [(r, to)] ∧
      InOrder d.after cfg authority rest ∧
      ∀ b ∈ rest, OpenBid d.after pid cfg b.1 ∧ bidAt d.after b.1 = bidAt d.c b.1 ∧
        lamports d.after b.1 = lamports d.c b.1 ∧ share d.after b.1 = share d.c b.1 ∧
        (epochAt d.after (bidAt d.after b.1).epochAcc).settled = 1 := by
  subst mine
  have first : (r, to) ∈ (r, to) :: rest := List.mem_cons_self
  have books := ready.before.books
  obtain ⟨⟨⟨isBid, -, -⟩, -⟩, -⟩ := open_ _ first
  have eff := claim_effect d ok here which into signs ready order (open_ _ first).1
  have program := ready.before.program
  have vaultOwner : (d.c.acctOrEmpty (rewardAt d.c cfg).quoteVault).owner = splTokenProgId := by
    obtain ⟨_, _, held, _⟩ := (ready.before.funds ready.reward).accounts
    exact held.token.1
  have rOwner : (d.c.acctOrEmpty r).owner = d.pid := isBid.2.1
  have notR : ∀ k, (d.c.acctOrEmpty k).owner = splTokenProgId → k ≠ r := fun k own h => by
    rw [h, rOwner] at own
    exact program own
  have vaultKey := eff.moved.quoteVault
  have mintSame : (rewardAt d.after cfg).quoteMint = (rewardAt d.c cfg).quoteMint := by rw [eff.config]
  have decimalsSame : (rewardAt d.after cfg).quoteDecimals = (rewardAt d.c cfg).quoteDecimals := by rw [eff.config]
  have escrowSame : (rewardAt d.after cfg).targetEscrow = (rewardAt d.c cfg).targetEscrow := by rw [eff.config]
  have targetSame : (rewardAt d.after cfg).targetMint = (rewardAt d.c cfg).targetMint := by rw [eff.config]
  -- an account of the program, other than the config and the receipt, keeps what it says
  have ours : ∀ k, k ≠ cfg → k ≠ r → (d.c.acctOrEmpty k).owner = d.pid →
      (d.after.acctOrEmpty k).data = (d.c.acctOrEmpty k).data ∧
        (lamports d.c k ≠ 0 → (d.after.acctOrEmpty k).lamports ≠ 0) := by
    intro k notCfg notR' own
    have alive : lamports d.c k ≠ 0 → (d.after.acctOrEmpty k).lamports ≠ 0 := fun was zero => by
      have now := eff.moved.rent k fun b member => List.mem_singleton.mp member ▸ notR'
      unfold lamports at now was
      rw [zero] at now
      change 0 = _ at now
      omega
    refine ⟨?_, alive⟩
    by_cases isB : k = bidder d.c r
    · rw [isB]
      exact eff.bidderData
    have notV : k ≠ (rewardAt d.c cfg).quoteVault := fun h => by
      rw [h, vaultOwner] at own
      exact program own.symm
    rw [eff.moved.others k notCfg notV (fun b member => List.mem_singleton.mp member ▸ ⟨notR', isB⟩)
      fun b member some_ h => ?_]
    cases List.mem_singleton.mp member
    rw [h, (order.receive _ first some_).1.token.1.1] at own
    exact program own.symm
  have once := List.nodup_cons.mp order.once
  have keep : ∀ b ∈ rest, d.after.acctOrEmpty b.1 = d.c.acctOrEmpty b.1 := by
    intro b member
    have own : (d.c.acctOrEmpty b.1).owner = d.pid := (open_ b (.tail _ member)).1.1.1.2.1
    have size : (d.c.acctOrEmpty b.1).data.size = Rec.Bid.size.toNat := (open_ b (.tail _ member)).1.1.1.2.2.1
    refine eff.moved.others _ (fun h => ?_) (fun h => ?_) (fun x other => ?_) fun x other some_ h => ?_
    · rw [h, ready.reward.2.2.1] at size
      exact absurd size (by decide)
    · rw [h, vaultOwner] at own
      exact program own.symm
    · cases List.mem_singleton.mp other
      exact ⟨fun h => once.1 (List.mem_map.mpr ⟨b, member, h⟩),
        fun h => order.people _ first (List.mem_map.mpr ⟨b, .tail _ member, h⟩)⟩
    · cases List.mem_singleton.mp other
      rw [h, (order.receive _ first some_).1.token.1.1] at own
      exact program own.symm
  have bids : ∀ b ∈ rest, bidAt d.after b.1 = bidAt d.c b.1 := fun b member => by
    unfold bidAt
    rw [keep b member]
  have epochs : ∀ e, History.IsEpoch d.c d.pid e → History.IsEpoch d.after d.pid e ∧
      epochAt d.after e = epochAt d.c e := by
    intro e is
    have notCfg : e ≠ cfg := fun h =>
      absurd (History.one_kind (h ▸ ready.reward : IsReward d.c d.pid e) is) (by decide)
    have notR' : e ≠ r := fun h => absurd (History.one_kind (h ▸ isBid : History.IsBid d.c d.pid e) is) (by decide)
    have same := ours e notCfg notR' is.2.1
    have funded : lamports d.c e ≠ 0 := fun h => is.1 (UInt64.toNat_inj.mp h)
    refine ⟨⟨same.2 funded, (eff.owner e notR').trans is.2.1, same.1 ▸ is.2.2.1, same.1 ▸ is.2.2.2⟩, ?_⟩
    unfold epochAt
    rw [same.1]
  have rest_ : ∀ b ∈ rest, OpenBid d.after d.pid cfg b.1 ∧ bidAt d.after b.1 = bidAt d.c b.1 ∧
      lamports d.after b.1 = lamports d.c b.1 ∧ share d.after b.1 = share d.c b.1 ∧
      (epochAt d.after (bidAt d.after b.1).epochAcc).settled = 1 := by
    intro b member
    obtain ⟨⟨⟨bid, ofCfg, -⟩, epoch⟩, done⟩ := open_ b (.tail _ member)
    have at_ := (epochs _ epoch.1).2
    refine ⟨?_, bids b member, by unfold lamports; rw [keep b member],
      History.share_same (bids b member) at_, by rw [bids b member, at_]; exact done⟩
    unfold OpenBid IsReceiptOf IsEpochOf
    rw [keep b member, bids b member, at_]
    exact ⟨⟨bid, ofCfg, rfl⟩, (epochs _ epoch.1).1, epoch.2⟩
  have records : ∀ g, IsReward d.after d.pid g →
      IsReward d.c d.pid g ∧ History.SameReward (rewardAt d.c g) (rewardAt d.after g) := by
    intro g is
    by_cases isCfg : g = cfg
    · refine isCfg ▸ ⟨ready.reward, ?_⟩
      rw [eff.config]
      rfl
    have notR' : g ≠ r := fun h => by
      have own := is.2.1
      rw [h, eff.closed.2.2] at own
      exact ready.notSystem own.symm
    have own : (d.c.acctOrEmpty g).owner = d.pid := (eff.owner g notR').symm.trans is.2.1
    have data := (ours g isCfg notR' own).1
    have tagged : History.Tagged d.c d.pid g := ⟨own, data ▸ is.2.2.2 ▸ by simp [History.marks]⟩
    refine ⟨⟨books.live g tagged, own, data ▸ is.2.2.1, data ▸ is.2.2.2⟩, ?_⟩
    unfold rewardAt
    rw [data]
    exact .refl _
  have good' : Good d.pid cfg authority floor d.after := by
    have zeroed := History.claim_blank d ok
    have quiet : ∀ auth, IsAuthority d.c d.pid cfg auth → auth ∉ d.sg := fun auth is signed => by
      rw [signs, List.mem_singleton, authority_unique is ready.signer] at signed
      have nodup := order.differ _ first
      rw [← signed] at nodup
      simp at nodup
    have order' : QuoteInOrder d.after cfg := by
      have mint := ready.order.mint
      have mintNow : d.after.acctOrEmpty (rewardAt d.c cfg).quoteMint =
          d.c.acctOrEmpty (rewardAt d.c cfg).quoteMint := by
        have keys := order.differ _ first
        refine eff.moved.others _ (fun h => ?_) (fun h => ?_) (fun b member => ?_) fun b member _ h => ?_
        · rw [h] at keys
          simp at keys
        · rw [h] at keys
          simp at keys
        · cases List.mem_singleton.mp member
          refine ⟨(notR _ mint.1), fun h => ?_⟩
          rw [h] at keys
          simp at keys
        · cases List.mem_singleton.mp member
          rw [h] at keys
          simp at keys
      -- a transfer leaves the vault as frozen as it was
      have vaultState : (d.after.acctOrEmpty (rewardAt d.c cfg).quoteVault).splState =
          (d.c.acctOrEmpty (rewardAt d.c cfg).quoteVault).splState := by
        obtain ⟨_, _, held, _⟩ := (ready.before.funds ready.reward).accounts
        have notR' : (rewardAt d.c cfg).quoteVault ≠ r := fun h => by
          have own := vaultOwner
          rw [h, rOwner] at own
          exact program own
        rw [eff.live _ notR']
        have allowed := Proofs.ClaimQuote.onlyIf.1 d ok
        have vaultIs' : (rewardAt d.c cfg).quoteVault = d.vault.key := by
          rw [← here]
          exact allowed.accounts.1.symm
        rw [vaultIs'] at held ⊢
        by_cases none : d.pay = 0
        · refine congrArg ChainAcct.splState (Proofs.ClaimQuote.nothingElseChanges d ok _ fun listed => ?_)
          rw [ite_eq_left none, List.append_nil] at listed
          simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
          rcases listed with h | h | h
          · exact History.outside_keys held program allowed.config.2.1 h
          · exact History.outside_keys held program allowed.receipt.1.2.1 h
          · exact (d.apart_of_distinct allowed.count allowed.distinct (i := Percolator.Reward.Handlers.Claim.vault) (j := Percolator.Reward.Handlers.Claim.bidder)
              (by decide)) h
        · have only := (Proofs.ClaimQuote.tokensArrive d ok none).sourceByOwner held.noDelegate
          exact only.2.2.2 108 (.inr (by decide))
      refine ⟨?_, ?_, ?_⟩
      · rw [mintSame, mintNow, decimalsSame]
        exact mint
      · rw [vaultKey]
        exact (after_keeps d ok).2 _ ready.order.vault
      · rw [vaultKey]
        exact vaultState.trans ready.order.unfrozen
    refine ready.next (History.books_claim d ok program ready.notSystem books zeroed)
      (History.claim_money d ok ready.before zeroed quiet)
      (fun k alive => eff.live k fun h => alive (h ▸ eff.closed.2.1)) (fun k => ?_) eff.reward records ?_ order'
    · by_cases isR : k = r
      · rw [isR, eff.closed.2.2, eff.closed.1]
        exact .inr ⟨Ne.symm ready.notSystem, Ne.symm ready.notSystem⟩
      · exact .inl (eff.live k isR)
    · rw [eff.config]
      exact (ready.before.sound ready.reward).rate
  refine ⟨good', (after_keeps d ok).1, eff.moved, ?_, rest_⟩
  have shares : ∀ b ∈ rest, share d.after b.1 = share d.c b.1 := fun b member => (rest_ b member).2.2.2.1
  refine ⟨once.2, fun b member => ?_, fun b member h => ?_, fun b member => ?_, fun k listed => ?_,
    fun b member owed => ?_⟩
  · have nodup := order.differ b (.tail _ member)
    unfold bidder at nodup ⊢
    rw [bids b member, vaultKey, mintSame]
    exact nodup
  · unfold bidder at h
    rw [bids b member] at h
    exact order.people b (.tail _ member) (List.mem_cons_of_mem _ h)
  · have who : bidder d.after b.1 = bidder d.c b.1 := by
      unfold bidder
      rw [bids b member]
    have notR : bidder d.c b.1 ≠ r := fun h => order.people b (.tail _ member) (h ▸ List.mem_cons_self)
    have same := rentOf_congr (c := d.c) (c' := d.after) (all := rest)
      (fun x h => by unfold bidder; rw [bids x h]) (fun x h => (rest_ x h).2.2.1) (bidder d.c b.1)
    have all := order.rent b (.tail _ member)
    have split := rentOf_cons d.c (r, to) rest (bidder d.c b.1)
    have paid := eff.moved.rent (bidder d.c b.1) fun x h => List.mem_singleton.mp h ▸ notR
    rw [who, same, paid]
    omega
  · refine Nat.le_trans (eff.size k) (order.sizes k ?_)
    rw [targetSame] at listed
    refine listed.imp id fun ⟨b, member, is⟩ => ⟨b, .tail _ member, ?_⟩
    unfold bidder at is ⊢
    rwa [bids b member] at is
  · rw [shares b member] at owed
    obtain ⟨can, room⟩ := order.receive b (.tail _ member) owed
    have nodup := order.differ b (.tail _ member)
    have notCfg : b.2 ≠ cfg := fun h => by
      rw [h] at nodup
      simp at nodup
    have notV : b.2 ≠ (rewardAt d.c cfg).quoteVault := fun h => by
      rw [h] at nodup
      simp at nodup
    have notR' : b.2 ≠ r := notR _ can.token.1.1
    have alive : lamports d.after b.2 ≠ 0 := by
      have was : lamports d.c b.2 ≠ 0 := fun h => can.lives.1 (UInt64.toNat_inj.mp h)
      rw [eff.moved.rent _ fun x h => List.mem_singleton.mp h ▸ notR']
      omega
    refine ⟨⟨?_, ⟨fun h => alive (by unfold lamports; rw [h]; rfl), (after_keeps d ok).2 _ can.lives.2⟩,
      by rw [escrowSame]; exact can.notEscrow⟩, ?_⟩
    · obtain ⟨sized, byte⟩ := eff.bytes _ notCfg notR' notV
      have looks : (d.after.acctOrEmpty b.2).owner = (d.c.acctOrEmpty b.2).owner ∧
          (d.after.acctOrEmpty b.2).data.size = 165 := ⟨eff.owner _ notR', sized.trans can.token.1.2.1⟩
      have word : ∀ o, o + 4 ≤ 64 ∨ 72 ≤ o → byteArrayReadU32 (d.after.acctOrEmpty b.2).data o =
          byteArrayReadU32 (d.c.acctOrEmpty b.2).data o := fun o out => by
        unfold byteArrayReadU32
        rw [byte o (by omega), byte (o + 1) (by omega), byte (o + 2) (by omega), byte (o + 3) (by omega)]
      have long : ∀ o, o + 8 ≤ 32 → byteArrayReadU64 (d.after.acctOrEmpty b.2).data o =
          byteArrayReadU64 (d.c.acctOrEmpty b.2).data o := fun o out => by
        unfold byteArrayReadU64
        rw [word o (by omega), word (o + 4) (by omega)]
      have mintAt : (d.after.acctOrEmpty b.2).splMint = (d.c.acctOrEmpty b.2).splMint := by
        unfold ChainAcct.splMint byteArrayReadPubkey
        rw [long 0 (by omega), long (0 + 8) (by omega), long (0 + 16) (by omega), long (0 + 24) (by omega)]
      have native : (d.after.acctOrEmpty b.2).splIsNative = (d.c.acctOrEmpty b.2).splIsNative := by
        unfold ChainAcct.splIsNative
        exact word 109 (by omega)
      have state : (d.after.acctOrEmpty b.2).splState = (d.c.acctOrEmpty b.2).splState := by
        unfold ChainAcct.splState
        exact byte 108 (.inr (by decide))
      rw [mintSame]
      exact ⟨⟨looks.1.trans can.token.1.1, looks.2, state.trans can.token.1.2.2⟩,
        mintAt.trans can.token.2.1, native.trans can.token.2.2⟩
    · have same := paidTo_congr shares b.2
      have split := paidTo_cons d.c (r, to) rest b.2
      have paid := eff.moved.token b.2 notCfg notV fun x h => List.mem_singleton.mp h ▸ notR'
      rw [same, paid]
      omega

end Percolator.Reward.Proofs.EveryBidderPaid
