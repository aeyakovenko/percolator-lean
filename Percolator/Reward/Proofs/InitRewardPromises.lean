import LeanSVM.Verify.DslAuto
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.ExactAccounts
import LeanSVM.Verify.HandlerMeetsPda
import LeanSVM.Verify.TransactionHandlerPda
import LeanSVM.Verify.TypedRecordLemmas
import Percolator.Reward.Audit.InitReward

/-!
# Percolator.Reward.Proofs.InitRewardPromises

Op 0 `InitReward`: the promises of `Percolator.Reward.Audit.InitReward`.
-/
set_option autoImplicit false

namespace Percolator.Reward.Proofs.InitReward

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPubkeyQuery
open scoped LeanSVM.Verify.Query
open LeanSVM.Verify.TxForward LeanSVM.Verify.FrameAuto LeanSVM.Verify.CallRecord
open Percolator Percolator.RewardModule Percolator.Reward.Handlers Percolator.Reward.Records
open Percolator.Reward.Audit.InitReward

/-! ### The handler is safe, and its checks read inside the accounts -/

/-- The 51 words of the record lie one after another from the start of the config. -/
theorem setup_offsets (bump : UInt8) (a : SetupRead) :
    (setupWrites bump a).words.map Prod.fst =
    [0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152,
      160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312,
      320, 328, 336, 344, 352, 360, 368, 376, 384, 392, 400] := rfl

theorem setup_safe (signer : PdaSigner (Fin 10)) (now : UInt64) : (initReward signer now).toUpdateN.Safe := by
  refine (initReward signer now).toVerifiedHandlerN.safe
    (tSpecs := fun _ => ((initReward signer now).specs[0]'(Nat.zero_lt_succ _)).2)
    (fun i j ne => absurd (Subsingleton.elim (α := Fin 1) i j) ne) (fun _ => List.Mem.head _) (fun _ => rfl)
    (fun _ => rfl) (fun _ a _ _ _ _ _ _ _ _ => ?_)
  intro f listed
  have all : ((setupWrites signer.bump a).words.map Prod.fst).all (fun o => decide (o.toNat + 8 ≤ 408)) = true := by
    rw [setup_offsets]
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all f.1 (List.mem_map_of_mem listed))

theorem setup_bounded (signer : PdaSigner (Fin 10)) (now : UInt64) : (initReward signer now).toUpdateN.Bounded := by
  refine (initReward signer now).toVerifiedHandlerN.bounded (fun p hp => ?_) (fun x _ sat _ => ?_)
  · simp only [initReward, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  change setupRead.bounded x
  svm_query_bounds [setupRead, emptyVault]
  all_goals
    show LeanSVM.Verify.Query.Fits _ _ _ _
    apply fits_of_specs sat
    case mem => dsl_mem
    all_goals decide

/-! ### How the program reaches the handler -/

theorem handle_eq (input : Ptr) : handleInitReward input = CheckedDispatch.exactly 10
    (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts) (input := input) := by
  have body : (fun input => unroll_entry (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input))) = fun input => Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts
      (input := input) := funext fun _ => DslEvent.verifiedBody_eq _ _
  unfold handleInitReward
  rw [body]

theorem routed : Attempt.Routes Handlers.dispatch 0 (CheckedDispatch.exactly 10
    (Handler.entryPda rewardAuthority initReward PErr.aliasedAccounts)) := by
  intro c ms sg ix pid st bounds same nonEmpty op
  let b := CommitCoverage.fullBundle (progId := pid) bounds
  have valid : ValidSerializedInput st ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTx c ms sg ix pid) same (bounds.valid_input pid)
  have long : UInt64.ofNat ix.size ≥ 1 := UInt64.le_iff_toNat_le.mpr (by
    rw [show (UInt64.ofNat ix.size).toNat = ix.size from b.ixSlice_len_toNat]
    exact nonEmpty)
  have byte : st.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 0 := by
    have h : b.sPre.readU8 ((TxBuilderAuto.ixSlice b).ptr + 0) = byteArrayRead ix 0 :=
      TxBuilderAuto.readIxByte b 0 nonEmpty
    rw [op] at h
    exact (congrFun same _).trans h
  refine Eq.trans ?_ (handle_eq _ |> fun e => congrFun e st)
  unfold Handlers.dispatch
  rw [CheckedDispatch.bind_ok valid.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true long, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure, loadU8,
    rawLoadU8]
  rw [byte]
  rfl

/-! ### What a successful setup saw, checked and wrote -/

structure Ran (d : Call) (a : SetupRead) : Prop where
  count : d.metas.length = 10
  distinct : d.Distinct
  long : 25 ≤ d.ix.size
  sat : ∀ q ∈ (initReward (rewardAuthority.gate.signer d.inputs) d.c.slot).specs, q.2.Sat d.inputs q.1
  read : setupRead.eval d.inputs = .ok a
  computed : (setupCheck a d.c.slot).eval = .ok ()
  address : rewardAuthority.matchesPda d.inputs = true
  calls : d.calls = []
  wrote : Wrote d.c d.committed d.pid [(d.config.key, (setupWrites (rewardAuthority.bump d.inputs) a).words)]

theorem ran (d : Call) (ok : d.ok) : ∃ a, Ran d a := by
  have run := d.ran_routed routed ok
  obtain ⟨count, run⟩ := RanCalling.exactly d.fits run (by decide)
  have long : (25 : UInt64).toNat ≤ d.ix.size := by
    obtain ⟨st, post, same, stack, now, -, none, -, -, -, -, -, -, done, -, -⟩ := id run
    obtain ⟨_, _, _, _, _, _, long, _⟩ :=
      Handler.ran_pda_from initReward (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) d.fits same stack now
        none done
    exact long
  obtain ⟨_, a, _, saw, address, sat, read, computed, _, calls, wrote⟩ :=
    Handler.ran_pda_no_call initReward (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) (fun _ _ _ _ => rfl)
      d.fits run
  obtain ⟨met, -⟩ := d.met_pda_routed initReward routed (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _) ok
  exact ⟨a, met.count, met.distinct, long, sat, read, computed, address, calls, wrote⟩

/-- What the checks of a successful setup say about the accounts `x`. -/
structure Checked (x : Query.Inputs (Fin 10)) (a : SetupRead) : Prop where
  usesDex : x.key Setup.dex = byteArrayReadPubkey (x.acct Setup.market).data Percolator.Rec.Market.dexOff.toNat
  quote : x.key Setup.quoteMint = byteArrayReadPubkey (x.acct Setup.dex).data Percolator.Rec.Dex.quoteMintOff.toNat
  recipient : x.key Setup.authority =
    byteArrayReadPubkey (x.acct Setup.market).data Percolator.Rec.Market.rewardRecipientOff.toNat
  vault : (Query.requireLamports Setup.quoteVault RErr.vaultMismatch : Query (Fin 10) 25 Unit).eval x = .ok () ∧
    byteArrayReadPubkey (x.acct Setup.quoteVault).data 0 = x.key Setup.quoteMint ∧
    byteArrayReadPubkey (x.acct Setup.quoteVault).data 32 = x.key Setup.authority ∧
    byteArrayReadU64 (x.acct Setup.quoteVault).data 64 = 0 ∧ byteArrayReadU32 (x.acct Setup.quoteVault).data 72 = 0 ∧
    byteArrayRead (x.acct Setup.quoteVault).data 108 = 1 ∧ byteArrayReadU32 (x.acct Setup.quoteVault).data 129 = 0 ∧
    byteArrayReadU32 (x.acct Setup.quoteVault).data 109 = 0
  escrow : (Query.requireLamports Setup.targetEscrow RErr.vaultMismatch : Query (Fin 10) 25 Unit).eval x = .ok () ∧
    byteArrayReadPubkey (x.acct Setup.targetEscrow).data 0 = x.key Setup.targetMint ∧
    byteArrayReadPubkey (x.acct Setup.targetEscrow).data 32 = x.key Setup.authority ∧
    byteArrayReadU64 (x.acct Setup.targetEscrow).data 64 = 0 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 72 = 0 ∧ byteArrayRead (x.acct Setup.targetEscrow).data 108 = 1 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 129 = 0 ∧
    byteArrayReadU32 (x.acct Setup.targetEscrow).data 109 = 0
  quoteLive : byteArrayRead (x.acct Setup.quoteMint).data 45 = 1
  targetLive : byteArrayRead (x.acct Setup.targetMint).data 45 = 1
  noFreeze : byteArrayReadU32 (x.acct Setup.targetMint).data 46 = 0
  read : a = { epochSlots := byteArrayReadU64 x.ix 1, minBatch := byteArrayReadU64 x.ix 9,
               rate := byteArrayReadU64 x.ix 17,
               quoteDecimals := byteArrayRead (x.acct Setup.quoteMint).data 44,
               targetDecimals := byteArrayRead (x.acct Setup.targetMint).data 44,
               quoteFreeze := byteArrayReadU32 (x.acct Setup.quoteMint).data 46,
               allowFreeze := byteArrayRead (x.acct Setup.dex).data Percolator.Rec.Dex.allowFreezeOff.toNat,
               marketId := byteArrayReadU64 (x.acct Setup.market).data Percolator.Rec.Market.marketIdOff.toNat,
               coreKey := x.key Setup.core, dexKey := x.key Setup.dex, marketKey := x.key Setup.market,
               quoteMintKey := x.key Setup.quoteMint, quoteVaultKey := x.key Setup.quoteVault,
               targetMintKey := x.key Setup.targetMint, targetEscrowKey := x.key Setup.targetEscrow,
               tokenKey := x.key Setup.token }

theorem lamports_ok {x : Query.Inputs (Fin 10)} {i : Fin 10} {err : UInt64} (live : (x.acct i).lamports ≠ 0) :
    (Query.requireLamports i err : Query (Fin 10) 25 Unit).eval x = .ok () := by
  simp only [Query.query_bind, Query.requireLamports, Query.lamports, Query.check, Query.succeeds_test, bne_iff_ne]
  exact ⟨_, rfl, live, trivial⟩

theorem has_lamports {x : Query.Inputs (Fin 10)} {i : Fin 10} {err : UInt64}
    (passed : (Query.requireLamports i err : Query (Fin 10) 25 Unit).eval x = .ok ()) : (x.acct i).lamports ≠ 0 := by
  simp only [Query.query_bind, Query.requireLamports, Query.lamports, Query.check, Query.succeeds_test,
    bne_iff_ne] at passed
  obtain ⟨_, is, live, -⟩ := passed
  cases is
  exact live

theorem checked {x : Query.Inputs (Fin 10)} {a : SetupRead} (hRead : setupRead.eval x = .ok a) : Checked x a := by
  dsl_unpack setupRead at hRead
  dsl_unpack emptyVault at hRead
  obtain ⟨usesDex, quote, recipient, vault, escrow, quoteLive, targetLive, noFreeze, rfl⟩ := hRead
  exact ⟨usesDex.symm ▸ rfl, quote.symm ▸ rfl, recipient.symm ▸ rfl, vault, escrow, quoteLive, targetLive, noFreeze,
    rfl⟩

/-! ### The accounts of an attempt -/

theorem saw (d : Call) : Saw d.inputs d.c d.metas d.sg d.ix d.pid := by
  have s := Saw.of_inputs (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough
  exact ⟨s.keys, s.acct, s.writable, s.signer, s.data, s.program⟩

/-- The length of a passed account fits in a word, so the exact size of a spec is its size. -/
theorem size_of_exact (d : Call) (i : Fin 10) {n : UInt64} (exact_ : UInt64.ofNat (d.inputs.acct i).data.size = n) :
    (d.inputs.acct i).data.size = n.toNat := by
  have small : (d.inputs.acct i).data.size < 2 ^ 64 := by
    have bound := d.fits.2.1 (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)) (List.getElem_mem _)
    change (d.c.acctOrEmpty (d.metas[i.val]'_).key).data.size < _
    omega
  rw [← exact_, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem key_eq (d : Call) (i : Fin 10) :
    d.inputs.key i = (d.metas[i.val]'(Nat.lt_of_lt_of_le i.isLt d.enough)).key := by
  unfold Attempt.inputs
  rfl

/-- The address search of the handler is the one of the promise: seeds `"rewm"` and the config, this program. -/
theorem search (d : Call) :
    rewardAuthority.canonical d.inputs = tryFindPda d.seeds (pubkeyToBytes d.pid) := by
  have seeds : rewardAuthority.flatBytes d.inputs = d.seeds := by
    have key : d.inputs.key Setup.config = d.config.key := key_eq d 0
    simp only [PdaSeeds.flatBytes, PdaSeedItem.bytes, rewardAuthority, Query.Key.get, List.append_nil, key,
      Call.seeds]
  have program : rewardAuthority.prog.get d.inputs = d.pid := (saw d).program
  unfold PdaSeeds.canonical
  rw [seeds, program]

theorem canonical (d : Call) (address : rewardAuthority.matchesPda d.inputs = true) :
    CanonicalBump d.seeds d.pid d.authority.key (rewardAuthority.bump d.inputs) := by
  have found := (rewardAuthority.matchesPda_iff d.inputs).mp address
  rw [search] at found
  exact found

/-! ### The promises -/

theorem setUpOnce : SetUpOnce := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have sat := r.sat _ (List.mem_cons_self ..)
  refine ⟨?_, ?_, ?_, size_of_exact d 0 (sat.exactSize _ rfl), sat.tag _ _ rfl⟩
  · change d.config.key ∈ d.sg
    exact of_decide_eq_true (((saw d).signer 0).symm.trans (sat.signer rfl))
  · exact ((saw d).writable 0).symm.trans (sat.writable rfl)
  · exact sat.owner.trans (saw d).program

theorem marketPaysThisReward : MarketPaysThisReward := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have facts := checked r.read
  have dex := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have market := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  refine ⟨dex.owner, size_of_exact d 2 (dex.exactSize _ rfl), ?magicDex, market.owner,
    size_of_exact d 3 (market.exactSize _ rfl), ?magicMarket, ?uses, ?quote, ?recipient, _, canonical d r.address⟩
  case magicDex =>
    have word : byteArrayReadU32 (d.inputs.acct 2).data 0 = MAGIC_DEX := dex.tag 0 MAGIC_DEX rfl
    exact word.trans (show MAGIC_DEX = Percolator.Rec.Dex.marker by decide)
  case magicMarket =>
    have word : byteArrayReadU32 (d.inputs.acct 3).data 0 = MAGIC_MARKET := market.tag 0 MAGIC_MARKET rfl
    exact word.trans (show MAGIC_MARKET = Percolator.Rec.Market.marker by decide)
  case uses => exact facts.usesDex.symm
  case quote => exact facts.quote.symm
  case recipient => exact facts.recipient.symm

/-- What `setupCheck` asks of what was read. -/
structure Priced (a : SetupRead) : Prop where
  token : a.tokenKey = splTokenProgId
  target : isWrappedSol a.targetMintKey = false
  quote : a.quoteFreeze = 0 ∨ a.allowFreeze = 1
  numbers : LimitsOk a.epochSlots a.minBatch a.rate

theorem priced {a : SetupRead} {slot : UInt64} (computed : (setupCheck a slot).eval = .ok ()) : Priced a := by
  dsl_unpack setupCheck at computed
  obtain ⟨token, target, quote, slots, batch, rate⟩ := computed
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at *
  exact ⟨eq_of_beq token, target, quote, slots.1, slots.2, batch.1, batch.2, rate.1, rate.2⟩

theorem vaultsAreEmpty : VaultsAreEmpty := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have facts := checked r.read
  have token : d.inputs.key Setup.token = splTokenProgId := by
    have h := (priced r.computed).token
    rw [facts.read] at h
    exact h
  have quote := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have target := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))))
  obtain ⟨qLive, qMint, qOwner, qAmount, qDelegate, qState, qClose, qNative⟩ := facts.vault
  obtain ⟨tLive, tMint, tOwner, tAmount, tDelegate, tState, tClose, tNative⟩ := facts.escrow
  refine ⟨token, ?_, ⟨has_lamports qLive, quote.owner.trans token, size_of_exact d 6 (quote.exactSize _ rfl), qMint,
    qOwner, qAmount,
    qDelegate, qState, qClose, qNative⟩, ⟨has_lamports tLive, target.owner.trans token,
    size_of_exact d 8 (target.exactSize _ rfl), tMint, tOwner,
    tAmount, tDelegate, tState, tClose, tNative⟩⟩
  exact d.apart_of_distinct r.count r.distinct (i := 6) (j := 8) (by decide)

theorem mintsAreUsable : MintsAreUsable := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have facts := checked r.read
  have p := priced r.computed
  rw [facts.read] at p
  have token : d.inputs.key Setup.token = splTokenProgId := p.token
  have quote := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  have target := r.sat _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  refine ⟨⟨quote.owner.trans token, size_of_exact d 5 (quote.exactSize _ rfl), facts.quoteLive⟩,
    ⟨target.owner.trans token, size_of_exact d 7 (target.exactSize _ rfl), facts.targetLive⟩, facts.noFreeze, ?_,
    p.quote⟩
  intro wrapped
  have no : isWrappedSol (d.inputs.key Setup.targetMint) = false := p.target
  rw [show d.inputs.key Setup.targetMint = wrappedSol from wrapped] at no
  exact Bool.noConfusion (no.symm.trans (show isWrappedSol wrappedSol = true by decide))

theorem numbersInRange : NumbersInRange := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have p := (priced r.computed).numbers
  rw [(checked r.read).read] at p
  have data : d.inputs.ix = d.ix := (saw d).data
  dsimp only at p
  rw [data] at p
  exact p

/-! ### The record -/

theorem patch_toList (a : ByteArray) (o : Nat) (v : List UInt8) (fits : o + v.length ≤ a.size) :
    (patch a o v).data.toList = a.data.toList.take o ++ v ++ a.data.toList.drop (o + v.length) := by
  have size : a.data.toList.length = a.size := Array.length_toList
  refine List.ext_getElem ?_ fun i left right => ?_
  · simp only [patch, Array.toList_ofFn, List.length_ofFn, List.length_append, List.length_take, List.length_drop, size]
    omega
  have inside : i < a.size := Nat.lt_of_lt_of_eq left (Array.length_toList.trans (patch_size a o v))
  simp only [patch, Array.toList_ofFn, List.getElem_ofFn, List.getElem_append, List.length_append, List.length_take,
    List.getElem_take, List.getElem_drop, size, Nat.min_eq_left (show o ≤ a.size by omega)]
  by_cases before : i < o
  · simp only [dite_eq_left (show i < o + v.length by omega), dite_eq_left before, ite_eq_right (show ¬ o ≤ i by omega)]
    rfl
  by_cases within : i < o + v.length
  · simp only [dite_eq_left within, dite_eq_right before, ite_eq_left (show o ≤ i by omega),
      List.getElem?_eq_getElem (show i - o < v.length by omega), Option.getD_some]
  · simp only [dite_eq_right within, ite_eq_left (show o ≤ i by omega),
      List.getElem?_eq_none (show v.length ≤ i - o by omega), Option.getD_none,
      show o + v.length + (i - (o + v.length)) = i by omega]
    rfl

/-- The words lie one after another from `start` on. -/
def Laid (start : Nat) : Contract.Words → Prop
  | [] => True
  | (off, _) :: rest => off.toNat = start ∧ Laid (start + 8) rest

theorem laid_toList (words : Contract.Words) : ∀ (a : ByteArray) (start : Nat), Laid start words →
    start + 8 * words.length ≤ a.size → (DslLifecycle.applyWordsBytes a words).data.toList =
      a.data.toList.take start ++ words.flatMap (fun w => u64ToLeBytes w.2) ++
        a.data.toList.drop (start + 8 * words.length) := by
  induction words with
  | nil => intro a start _ _; simp [DslLifecycle.applyWordsBytes]
  | cons w rest ih =>
    obtain ⟨off, v⟩ := w
    intro a start ⟨here, later⟩ fits
    have eight : (u64ToLeBytes v).length = 8 := rfl
    rw [List.length_cons] at fits
    have size : a.data.toList.length = a.size := Array.length_toList
    have one := patch_toList a start (u64ToLeBytes v) (by omega)
    have len : (a.data.toList.take start ++ u64ToLeBytes v).length = start + 8 := by
      rw [List.length_append, List.length_take, eight]
      omega
    change (DslLifecycle.applyWordsBytes (patch a off.toNat (u64ToLeBytes v)) rest).data.toList = _
    rw [here, ih _ (start + 8) later (by rw [patch_size]; omega), one, eight, List.take_left' len,
      List.drop_append, List.drop_of_length_le (by omega), len, List.nil_append, List.drop_drop,
      show start + 8 + (start + 8 + 8 * rest.length - (start + 8)) = start + 8 + 8 * rest.length by omega]
    simp only [List.flatMap_cons, List.length_cons, List.append_assoc]
    rw [show start + 8 + 8 * rest.length = start + 8 * (rest.length + 1) by omega]

theorem setup_laid (bump : UInt8) (a : SetupRead) : Laid 0 (setupWrites bump a).words := by
  refine ⟨rfl, ?_⟩
  repeat' first | exact trivial | refine ⟨rfl, ?_⟩

theorem setup_length (bump : UInt8) (a : SetupRead) : (setupWrites bump a).words.length = 51 := rfl

theorem bytes_of_word (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64ToLeBytes (Writes.packU8s b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [u64ToLeBytes, Writes.packU8s, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply UInt8.toBitVec_inj.mp
    ext i bound
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp

theorem configRecords : ConfigRecords := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  have facts := checked r.read
  have sat := r.sat _ (List.mem_cons_self ..)
  have size : (d.c.acctOrEmpty d.config.key).data.size = 408 := size_of_exact d 0 (sat.exactSize _ rfl)
  have live : (d.c.acctOrEmpty d.config.key).lamports ≠ 0 := sat.lamports rfl
  obtain ⟨found, has⟩ : ∃ found, d.c.accts d.config.key = some found := by
    cases h : d.c.accts d.config.key with
    | some found => exact ⟨found, rfl⟩
    | none =>
      simp only [Chain.acctOrEmpty, h] at live
      exact absurd rfl live
  have old : d.c.acctOrEmpty d.config.key = found := by simp [Chain.acctOrEmpty, has]
  rw [old] at size live
  have new := r.wrote.written _ (List.mem_singleton.mpr rfl) found has
  have after : d.config.after = afterWrites found (setupWrites (rewardAuthority.bump d.inputs) a).words := by
    change (d.after.acctOrEmpty d.config.key).data = _
    have run : d.after = LeanSVM.Verify.removeEmptied d.c d.committed := by
      obtain ⟨post, run⟩ := ok
      unfold Attempt.after
      rw [run]
    rw [run]
    simp only [Chain.acctOrEmpty, LeanSVM.Verify.removeEmptied, new, live, false_and, ↓reduceIte]
  refine ⟨_, canonical d r.address, ?_⟩
  rw [after, TypedRecord.afterWrites_eq, laid_toList _ _ 0 (setup_laid _ _) (by rw [setup_length, size]; decide),
    setup_length, List.take_zero, List.nil_append,
    List.drop_of_length_le (by simp [show found.data.data.size = 408 from size]), List.append_nil]
  rw [facts.read]
  have quoteData : (d.inputs.acct Setup.quoteMint).data = d.quoteMint.old.data := rfl
  have targetData : (d.inputs.acct Setup.targetMint).data = d.targetMint.old.data := rfl
  have marketData : (d.inputs.acct Setup.market).data = d.market.old.data := rfl
  have data : d.inputs.ix = d.ix := (saw d).data
  simp only [setupWrites, Writes.putU8sInWord, Writes.putPubkey, Writes.putPubkeyWords, Writes.put, Writes.nil,
    List.flatMap_cons, List.flatMap_nil, bytes_of_word, quoteData, targetData, marketData, data]
  have key_core : d.inputs.key Setup.core = d.core.key := key_eq d 1
  have key_dex : d.inputs.key Setup.dex = d.dex.key := key_eq d 2
  have key_market : d.inputs.key Setup.market = d.market.key := key_eq d 3
  have key_quoteMint : d.inputs.key Setup.quoteMint = d.quoteMint.key := key_eq d 5
  have key_quoteVault : d.inputs.key Setup.quoteVault = d.quoteVault.key := key_eq d 6
  have key_targetMint : d.inputs.key Setup.targetMint = d.targetMint.key := key_eq d 7
  have key_targetEscrow : d.inputs.key Setup.targetEscrow = d.targetEscrow.key := key_eq d 8
  have key_token : d.inputs.key Setup.token = d.token.key := key_eq d 9
  have magic : u32ToLeBytes MAGIC_REWARD = [82, 69, 87, 77] := rfl
  have zero : pubkeyToBytes Pubkey.zero = u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 ++ u64ToLeBytes 0 := rfl
  unfold record
  rw [magic, zero]
  simp only [pubkeyToBytes, key_core, key_dex, key_market, key_quoteMint, key_quoteVault,
    key_targetMint, key_targetEscrow, key_token, List.append_assoc, List.append_nil,
    List.cons_append, List.nil_append]
  rfl

theorem nothingElseChanges : NothingElseChanges := by
  intro d ok
  obtain ⟨a, r⟩ := ran d ok
  obtain ⟨found, has⟩ : ∃ found, d.c.accts d.config.key = some found := by
    cases h : d.c.accts d.config.key with
    | some found => exact ⟨found, rfl⟩
    | none =>
      have sat := r.sat _ (List.mem_cons_self ..)
      have live : (d.c.acctOrEmpty d.config.key).lamports ≠ 0 := sat.lamports rfl
      simp only [Chain.acctOrEmpty, h] at live
      exact absurd rfl live
  have new := r.wrote.written _ (List.mem_singleton.mpr rfl) found has
  refine ⟨?_, fun k out => r.wrote.others k (by simpa using out), r.calls⟩
  have old : d.config.old = found := by
    change d.c.acctOrEmpty d.config.key = found
    simp [Chain.acctOrEmpty, has]
  have committed : d.config.committed = d.committed.acctOrEmpty d.config.key := rfl
  have now : d.committed.acctOrEmpty d.config.key =
      { found with data := afterWrites found (setupWrites (rewardAuthority.bump d.inputs) a).words } := by
    simp only [Chain.acctOrEmpty, new]
  rw [committed, now, old]

private theorem tenOnly : Call.ExactlyThisManyAccounts := by
  intro d ok
  obtain ⟨st, post, same, stack, now, time, none, caller, privileges, lens, rent, policy, unlinked, run, after,
    recorded⟩ := d.ran ok
  rw [routed _ _ _ _ _ st d.fits same d.opcode.1 d.opcode.2] at run
  exact (CheckedDispatch.exactly_ok d.fits same run (by decide)).1

theorem nothingLeftOut : NothingLeftOut := by
  refine ⟨fun d ok => ?_, tenOnly⟩
  obtain ⟨a, r⟩ := ran d ok
  exact ⟨r.count, r.long⟩

/-- What the handler reads of a ready setup. -/
def readOf (d : Call) : SetupRead :=
  { epochSlots := byteArrayReadU64 d.inputs.ix 1, minBatch := byteArrayReadU64 d.inputs.ix 9,
    rate := byteArrayReadU64 d.inputs.ix 17,
    quoteDecimals := byteArrayRead (d.inputs.acct Setup.quoteMint).data 44,
    targetDecimals := byteArrayRead (d.inputs.acct Setup.targetMint).data 44,
    quoteFreeze := byteArrayReadU32 (d.inputs.acct Setup.quoteMint).data 46,
    allowFreeze := byteArrayRead (d.inputs.acct Setup.dex).data Percolator.Rec.Dex.allowFreezeOff.toNat,
    marketId := byteArrayReadU64 (d.inputs.acct Setup.market).data Percolator.Rec.Market.marketIdOff.toNat,
    coreKey := d.inputs.key Setup.core, dexKey := d.inputs.key Setup.dex, marketKey := d.inputs.key Setup.market,
    quoteMintKey := d.inputs.key Setup.quoteMint, quoteVaultKey := d.inputs.key Setup.quoteVault,
    targetMintKey := d.inputs.key Setup.targetMint, targetEscrowKey := d.inputs.key Setup.targetEscrow,
    tokenKey := d.inputs.key Setup.token }

theorem read_ok {d : Call} (R : Ready d) : setupRead.eval d.inputs = .ok (readOf d) := by
  obtain ⟨qLive, -, -, qMint, qOwner, qAmount, qDelegate, qState, qClose, qNative⟩ := R.vaults.2.1
  obtain ⟨tLive, -, -, tMint, tOwner, tAmount, tDelegate, tState, tClose, tNative⟩ := R.vaults.2.2
  svm_query_ok [setupRead, emptyVault, LeanSVM.Verify.DslPubkeyQuery.readKey,
    LeanSVM.Verify.DslPubkeyQuery.pubkeyField]
  exact ⟨decide_eq_true R.market.2.2.2.1, decide_eq_true R.dex.2.2.2,
    decide_eq_true R.market.2.2.2.2, ⟨lamports_ok qLive, decide_eq_true qMint, decide_eq_true qOwner,
    qAmount, qDelegate,
    qState, qClose, qNative⟩, ⟨lamports_ok tLive, decide_eq_true tMint, decide_eq_true tOwner, tAmount, tDelegate,
    tState,
    tClose,
    tNative⟩,
    R.mints.1.2.2, R.mints.2.1.2.2, R.mints.2.2.1, rfl⟩

theorem count_ok {d : Call} (R : Ready d) : (setupCheck (readOf d) d.c.slot).eval = .ok () := by
  have data : d.inputs.ix = d.ix := (saw d).data
  have token : (readOf d).tokenKey = splTokenProgId := R.vaults.1
  have target : isWrappedSol (readOf d).targetMintKey = false := by
    have no := R.mints.2.2.2.1
    exact Bool.eq_false_iff.mpr fun yes => no (eq_of_beq yes)
  have quote : ((readOf d).quoteFreeze == 0 || (readOf d).allowFreeze == 1) = true := by
    rcases R.mints.2.2.2.2 with free | allowed
    · have h : (readOf d).quoteFreeze = 0 := free
      simp [h]
    · have h : (readOf d).allowFreeze = 1 := allowed
      simp [h]
  obtain ⟨a, b, c, e, f, g⟩ := R.numbers
  have slots : (MIN_EPOCH_SLOTS ≤ (readOf d).epochSlots && (readOf d).epochSlots ≤ MAX_EPOCH_SLOTS) = true := by
    have x : (readOf d).epochSlots = d.epochSlots := congrArg (byteArrayReadU64 · 1) data
    rw [x]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a, decide_eq_true b⟩
  have batch : (1 ≤ (readOf d).minBatch && (readOf d).minBatch ≤ 4611686018427) = true := by
    have x : (readOf d).minBatch = d.minBatch := congrArg (byteArrayReadU64 · 9) data
    rw [x]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true c, decide_eq_true e⟩
  have rate : (MIN_RATE_E6 ≤ (readOf d).rate && (readOf d).rate ≤ MAX_RATE_E6) = true := by
    have x : (readOf d).rate = d.rate := congrArg (byteArrayReadU64 · 17) data
    rw [x]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true f, decide_eq_true g⟩
  unfold setupCheck
  simp only [Bind.bind, Query.Scalar.bind, Query.Scalar.require, Except.bind, target, Bool.not_false, quote, slots,
    batch, rate, ↓reduceIte,
    show isAllowedTokenProgram (readOf d).tokenKey = true from beq_iff_eq.mpr token]

theorem setUpWorks : SetUpWorks := by
  intro d R
  have address : rewardAuthority.matchesPda d.inputs = true := by
    obtain ⟨bump, found⟩ := R.authority
    refine (rewardAuthority.matchesPda_iff d.inputs).mpr ?_
    have same : rewardAuthority.canonical d.inputs = some (pubkeyToBytes d.authority.key, bump) :=
      (search d).trans found
    have eq : rewardAuthority.bump d.inputs = bump := by
      unfold PdaCheck.bump
      rw [same]
      rfl
    rw [eq]
    exact same
  have sizes : ∀ (i : Fin 10) (w : UInt64), (d.inputs.acct i).data.size = w.toNat →
      UInt64.ofNat (d.inputs.acct i).data.size = w := fun i w h => by rw [h, UInt64.ofNat_toNat]
  have configSize := sizes 0 RewOff.size R.config.2.2.2.2.1
  have dexSize := sizes 2 Percolator.Rec.Dex.size R.dex.2.1
  have marketSize := sizes 3 Percolator.Rec.Market.size R.market.2.1
  have quoteSize := sizes 5 82 R.mints.1.2.1
  have vaultSize := sizes 6 165 R.vaults.2.1.2.2.1
  have targetSize := sizes 7 82 R.mints.2.1.2.1
  have escrowSize := sizes 8 165 R.vaults.2.2.2.2.1
  have token : d.inputs.key Setup.token = splTokenProgId := R.vaults.1
  have program : d.inputs.pid = d.pid := (saw d).program
  have spl : ∀ i : Fin 10, (d.inputs.acct i).owner = splTokenProgId →
      (d.inputs.acct i).owner = d.inputs.key Setup.token := fun _ h => h.trans token.symm
  have le : ∀ w : UInt64, w ≤ w := fun _ => UInt64.le_refl _
  have sat : ∀ q ∈ (initReward (rewardAuthority.gate.signer d.inputs) d.c.slot).specs, q.2.Sat d.inputs q.1 := by
    refine List.forall_mem_cons.2 ⟨
      { writable := fun _ => ((saw d).writable 0).trans R.config.2.1
        signer := fun _ => ((saw d).signer 0).trans (decide_eq_true R.config.1)
        owner := R.config.2.2.1.trans program.symm
        magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => by
          cases h
          exact R.config.2.2.2.2.2
        lamports := fun _ => R.config.2.2.2.1
        minSize := fun _ => configSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact configSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := R.dex.1
        tag := fun _ _ h => by
          cases h
          exact R.dex.2.2.1
        lamports := fun _ => R.funded _ (List.mem_cons_self ..)
        minSize := fun _ => dexSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact dexSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        owner := R.market.1
        tag := fun _ _ h => by
          cases h
          exact R.market.2.2.1
        lamports := fun _ => R.funded _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        minSize := fun _ => marketSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact marketSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => (nomatch h)
        owner := spl 5 R.mints.1.1
        lamports := fun _ => R.funded _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        minSize := fun _ => quoteSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact quoteSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => (nomatch h)
        owner := spl 6 R.vaults.2.1.2.1
        lamports := fun _ => R.funded _ (by
          iterate 3 apply List.mem_cons_of_mem
          exact List.mem_cons_self ..)
        minSize := fun _ => vaultSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact vaultSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => (nomatch h)
        owner := spl 7 R.mints.2.1.1
        lamports := fun _ => R.funded _ (by
          iterate 4 apply List.mem_cons_of_mem
          exact List.mem_cons_self ..)
        minSize := fun _ => targetSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact targetSize },
      List.forall_mem_cons.2 ⟨
      { writable := fun h => (nomatch h), signer := fun h => (nomatch h), magic := fun _ _ h => (nomatch h)
        tag := fun _ _ h => (nomatch h)
        owner := spl 8 R.vaults.2.2.2.1
        lamports := fun _ => R.funded _ (by
          iterate 5 apply List.mem_cons_of_mem
          exact List.mem_cons_self ..)
        minSize := fun _ => escrowSize ▸ le _
        exactSize := fun _ h => by
          cases h
          exact escrowSize },
      fun _ none => (nomatch none)⟩⟩⟩⟩⟩⟩⟩
  have data : d.inputs.ix = d.ix := (saw d).data
  have read : setupRead.eval d.inputs = .ok (readOf d) := read_ok R
  have computed : (setupCheck (readOf d) d.c.slot).eval = .ok () := count_ok R
  exact d.meets_pda_routed initReward routed (fun _ => setup_safe _ _) (fun _ => setup_bounded _ _)
    (fun _ _ _ _ => rfl) (fun _ _ no => nomatch no) (data ▸ (show (25 : UInt64).toNat ≤ d.ix.size from R.usual.2.2))
    ⟨R.usual.1, R.usual.2.1, sat, _, (), read, computed⟩ ⟨trivial, trivial, trivial, trivial⟩ address

theorem promises : Promises :=
  ⟨setUpOnce, marketPaysThisReward, vaultsAreEmpty, mintsAreUsable, numbersInRange, configRecords, nothingElseChanges,
    nothingLeftOut, setUpWorks⟩

end Percolator.Reward.Proofs.InitReward
