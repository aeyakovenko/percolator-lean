import Percolator.Governance.Proofs.History
import Percolator.Governance.Proofs.Tally

/-!
# The vault of a realm holds every stake

The balance of a vault depends on token accounts, so this is an induction over the chains themselves.
-/
set_option autoImplicit false

namespace Percolator.Governance.Proofs.History
open LeanSVM LeanSVM.Verify Percolator.GovernanceModule Percolator.Governance.Audit

variable {pid : Pubkey} {signers : List Pubkey} {c c' : Chain}

/-- An account that is not frozen may be. -/
theorem still {a : ChainAcct} {mint authority : Pubkey} (only : OnlyFor a mint authority) :
    StillOnlyFor a mint authority :=
  ⟨⟨only.1.1, only.1.2.1, .inl only.1.2.2⟩, only.2⟩

/-- `e` is an escrow of a realm that names the vault `V`. -/
def Backed (f : Pubkey → Rec) (V e : Pubkey) : Prop :=
  ∃ E R, f e = .escrow E ∧ f E.realm = .realm R ∧ R.escrowVault = V

/-- The vaults, and what is owed out of each of them. -/
structure Full (pid : Pubkey) (c : Chain) : Prop where
  realm : ∀ e E, at_ pid c e = .escrow E → ∃ R, at_ pid c E.realm = .realm R
  vault : ∀ r R, at_ pid c r = .realm R → ∃ authority, AtCanonical (vaultSeeds r) pid authority ∧
    StillOnlyFor (c.acctOrEmpty R.escrowVault) R.mint authority
  covers : ∀ V (escrows : List Pubkey), escrows.Nodup → (∀ e ∈ escrows, Backed (at_ pid c) V e) →
    (escrows.map (coinsAt (at_ pid c))).sum ≤ (c.acctOrEmpty V).splAmount.toNat

/-- `b` is `a` with maybe more coins and lamports. -/
def Kept (a b : ChainAcct) : Prop :=
  (∀ mint authority, StillOnlyFor a mint authority → StillOnlyFor b mint authority) ∧
    a.splAmount.toNat ≤ b.splAmount.toNat

theorem Kept.of_untouched {a b : ChainAcct} (same : Untouched a b) : Kept a b := by
  obtain ⟨same, more⟩ := same
  refine ⟨fun mint authority only => ?_, by rw [same]; exact Nat.le_refl _⟩
  obtain ⟨⟨owner, size, state⟩, lamports, rest⟩ := only
  refine ⟨⟨by rw [same]; exact owner, by rw [same]; exact size, by rw [same]; exact state⟩, fun zero => lamports ?_,
    by rw [same]; exact rest⟩
  have := more (by omega)
  rw [zero] at this
  exact UInt64.toNat_inj.mp (Nat.le_zero.mp this)

/-! ### Sums over escrows -/

theorem sum_same {f g : Pubkey → Nat} (keys : List Pubkey) (each : ∀ k ∈ keys, f k = g k) :
    (keys.map f).sum = (keys.map g).sum := by
  rw [List.map_congr_left each]

/-- One key taken out of a sum. -/
theorem sum_without (g : Pubkey → Nat) (e : Pubkey) {keys : List Pubkey} (distinct : keys.Nodup) :
    ∃ rest : List Pubkey, rest.Nodup ∧ (∀ x ∈ rest, x ∈ keys ∧ x ≠ e) ∧
      (keys.map g).sum ≤ (rest.map g).sum + g e := by
  induction keys with
  | nil => exact ⟨[], distinct, nofun, Nat.zero_le _⟩
  | cons k keys ih =>
    obtain ⟨notIn, distinct⟩ := List.nodup_cons.mp distinct
    by_cases here : k = e
    · subst here
      refine ⟨keys, distinct, fun x listed => ⟨List.mem_cons_of_mem _ listed, fun eq => notIn (eq ▸ listed)⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨rest, distinct', within, sum⟩ := ih distinct
      refine ⟨k :: rest, List.nodup_cons.mpr ⟨fun listed => notIn (within k listed).1, distinct'⟩, fun x listed => ?_,
        ?_⟩
      · rcases List.mem_cons.mp listed with rfl | listed
        · exact ⟨List.mem_cons_self, here⟩
        · exact ⟨List.mem_cons_of_mem _ (within x listed).1, (within x listed).2⟩
      · simp only [List.map_cons, List.sum_cons]
        omega

/-! ### One instruction -/

/-- An escrow afterwards was an escrow with the same realm and coins, unless the instruction locks or unlocks. -/
def SameStakes (f g : Pubkey → Rec) : Prop :=
  ∀ e F, g e = .escrow F → ∃ E, f e = .escrow E ∧ E.realm = F.realm ∧ E.amount = F.amount

theorem SameStakes.coins {f g : Pubkey → Rec} (same : SameStakes f g) (e : Pubkey) :
    coinsAt g e ≤ coinsAt f e := by
  cases seen : g e with
  | escrow F =>
    obtain ⟨E, was, -, amount⟩ := same e F seen
    unfold coinsAt
    rw [seen, was]
    change F.amount.toNat ≤ E.amount.toNat
    rw [amount]
    exact Nat.le_refl _
  | _ =>
    unfold coinsAt
    rw [seen]
    exact Nat.zero_le _

theorem same_stakes_put {f : Pubkey → Rec} {k : Pubkey} {r : Rec} (not : ∀ F, r ≠ .escrow F) :
    SameStakes f (put f k r) := fun _ F seen =>
  ⟨F, ((put_eq seen).resolve_left fun here => not F here.2).2, rfl, rfl⟩

theorem SameStakes.trans {f g h : Pubkey → Rec} (first : SameStakes f g) (second : SameStakes g h) :
    SameStakes f h := fun e F seen => by
  obtain ⟨G, mid, realm, amount⟩ := second e F seen
  obtain ⟨E, was, realm', amount'⟩ := first e G mid
  exact ⟨E, was, realm'.trans realm, amount'.trans amount⟩

/-- What is not a lock or an unlock: the stakes and the token accounts stay. -/
theorem Full.quiet (full : Full pid c) (change : Change pid signers c c') (coins : CoinsStay c c')
    (same : SameStakes (at_ pid c) (at_ pid c'))
    (realms : ∀ r S, at_ pid c' r = .realm S → (∃ R, at_ pid c r = .realm R ∧ R.escrowVault = S.escrowVault ∧
      R.mint = S.mint) ∨ (at_ pid c r = .none ∧ ∃ authority, AtCanonical (vaultSeeds r) pid authority ∧
        StillOnlyFor (c.acctOrEmpty S.escrowVault) S.mint authority)) : Full pid c' := by
  have kept {V mint authority : Pubkey} (only : StillOnlyFor (c.acctOrEmpty V) mint authority) :
      Kept (c.acctOrEmpty V) (c'.acctOrEmpty V) := .of_untouched (coins V only.1.1)
  constructor
  · intro e F seen
    obtain ⟨E, was, realm, -⟩ := same e F seen
    obtain ⟨R, there⟩ := full.realm e E was
    obtain ⟨S, now, -⟩ := change.realm there
    exact ⟨S, realm ▸ now⟩
  · intro r S seen
    rcases realms r S seen with ⟨R, was, vault, mint⟩ | ⟨-, authority, address, only⟩
    · obtain ⟨authority, address, only⟩ := full.vault r R was
      rw [vault, mint] at only
      exact ⟨authority, address, (kept only).1 _ _ only⟩
    · exact ⟨authority, address, (kept only).1 _ _ only⟩
  · intro V escrows distinct backed
    have before (e : Pubkey) (listed : e ∈ escrows) : Backed (at_ pid c) V e := by
      obtain ⟨F, S, seen, realmNow, vault⟩ := backed e listed
      obtain ⟨E, was, realm, -⟩ := same e F seen
      obtain ⟨R, there⟩ := full.realm e E was
      rw [← realm] at realmNow
      rcases realms _ S realmNow with ⟨R', was', vault', -⟩ | ⟨free, -⟩
      · exact ⟨E, R', was, was', vault'.trans vault⟩
      · exact nomatch there.symm.trans free
    have sum := full.covers V escrows distinct before
    have less := sum_le escrows fun e _ => same.coins e
    cases escrows with
    | nil => exact Nat.zero_le _
    | cons e rest =>
      obtain ⟨E, R, -, there, vault⟩ := before e List.mem_cons_self
      obtain ⟨authority, -, only⟩ := full.vault _ R there
      rw [vault] at only
      exact Nat.le_trans less (Nat.le_trans sum (kept only).2)

/-- A realm after an instruction that opens none was there, with the same vault and mint. -/
theorem realms_same (change : Change pid signers c c') (none_ : ∀ r S, at_ pid c' r = .realm S →
    ∃ R, at_ pid c r = .realm R) (r : Pubkey) (S : GovRealm) (seen : at_ pid c' r = .realm S) :
    ∃ R, at_ pid c r = .realm R ∧ R.escrowVault = S.escrowVault ∧ R.mint = S.mint := by
  obtain ⟨R, was⟩ := none_ r S seen
  obtain ⟨S', now, onward⟩ := change.realm was
  obtain rfl := Rec.realm.inj (seen.symm.trans now)
  exact ⟨R, was, by rw [onward.1], by rw [onward.1]⟩

theorem realm_put {f : Pubkey → Rec} {k : Pubkey} {r : Rec} (not : ∀ S, r ≠ .realm S) {x : Pubkey} {S : GovRealm}
    (seen : put f k r x = .realm S) : f x = .realm S := ((put_eq seen).resolve_left fun here => not S here.2).2

/-- An escrow of a realm with the vault `V` gets the content `F`. The vault keeps up with it, and no other vault
loses anything. -/
theorem Full.moves (full : Full pid c) {e r V : Pubkey} {R : GovRealm} {F : VoteEscrow}
    (realm : at_ pid c r = .realm R) (vault : R.escrowVault = V)
    (old : at_ pid c e = .none ∨ ∃ E, at_ pid c e = .escrow E ∧ E.realm = r) (inRealm : F.realm = r)
    (now : at_ pid c' = put (at_ pid c) e (.escrow F))
    (keeps : ∀ x X, at_ pid c x = .realm X → ∀ authority, AtCanonical (vaultSeeds x) pid authority →
      StillOnlyFor (c.acctOrEmpty X.escrowVault) X.mint authority →
      StillOnlyFor (c'.acctOrEmpty X.escrowVault) X.mint authority)
    (others : ∀ x X, at_ pid c x = .realm X → X.escrowVault ≠ V →
      (c.acctOrEmpty X.escrowVault).splAmount.toNat ≤ (c'.acctOrEmpty X.escrowVault).splAmount.toNat)
    (enough : (c.acctOrEmpty V).splAmount.toNat + F.amount.toNat ≤
      (c'.acctOrEmpty V).splAmount.toNat + coinsAt (at_ pid c) e) : Full pid c' := by
  have notRealm {x : Pubkey} {X : GovRealm} (is : at_ pid c x = .realm X) : x ≠ e := fun same => by
    subst same
    rcases old with free | ⟨_, was, -⟩
    · exact nomatch is.symm.trans free
    · exact nomatch is.symm.trans was
  have realms {x : Pubkey} {X : GovRealm} (is : at_ pid c x = .realm X) : at_ pid c' x = .realm X := by
    rw [now, put_other _ _ (notRealm is), is]
  have back {x : Pubkey} {X : GovRealm} (is : at_ pid c' x = .realm X) : at_ pid c x = .realm X := by
    rw [now] at is
    exact realm_put (by nofun) is
  have rest {x : Pubkey} (other : x ≠ e) : at_ pid c' x = at_ pid c x := by rw [now, put_other _ _ other]
  have before {W x : Pubkey} (other : x ≠ e) (backed : Backed (at_ pid c') W x) : Backed (at_ pid c) W x := by
    obtain ⟨E, X, is, there, names⟩ := backed
    exact ⟨E, X, (rest other).symm.trans is, back there, names⟩
  have coins {x : Pubkey} (other : x ≠ e) : coinsAt (at_ pid c') x = coinsAt (at_ pid c) x := by
    unfold coinsAt
    rw [rest other]
  constructor
  · intro x E is
    by_cases here : x = e
    · subst here
      rw [now, put_same] at is
      obtain rfl := Rec.escrow.inj is
      exact ⟨R, inRealm ▸ realms realm⟩
    · rw [rest here] at is
      obtain ⟨X, there⟩ := full.realm x E is
      exact ⟨X, realms there⟩
  · intro x X is
    obtain ⟨authority, address, only⟩ := full.vault x X (back is)
    exact ⟨authority, address, keeps x X (back is) authority address only⟩
  · intro W escrows distinct backed
    by_cases same : W = V
    · subst same
      obtain ⟨less, distinct', within, sum⟩ := sum_without (coinsAt (at_ pid c')) e distinct
      have mine : coinsAt (at_ pid c') e = F.amount.toNat := by
        unfold coinsAt
        rw [now, put_same]
      have eq := sum_same (f := coinsAt (at_ pid c')) (g := coinsAt (at_ pid c)) less fun x listed =>
        coins (within x listed).2
      have backed' (x : Pubkey) (listed : x ∈ less) : Backed (at_ pid c) W x :=
        before (within x listed).2 (backed x (within x listed).1)
      have was : (less.map (coinsAt (at_ pid c))).sum + coinsAt (at_ pid c) e ≤ (c.acctOrEmpty W).splAmount.toNat := by
        rcases old with free | ⟨E, there, itsRealm⟩
        · have none_ : coinsAt (at_ pid c) e = 0 := by
            unfold coinsAt
            rw [free]
          rw [none_]
          exact full.covers W less distinct' backed'
        · have := full.covers W (e :: less)
            (List.nodup_cons.mpr ⟨fun listed => (within e listed).2 rfl, distinct'⟩) (by
              intro x listed
              rcases List.mem_cons.mp listed with rfl | listed
              · exact ⟨E, R, there, itsRealm ▸ realm, vault⟩
              · exact backed' x listed)
          simp only [List.map_cons, List.sum_cons] at this
          omega
      omega
    · have apart (x : Pubkey) (listed : x ∈ escrows) : x ≠ e := by
        intro here
        subst here
        obtain ⟨E, X, is, there, names⟩ := backed x listed
        rw [now, put_same] at is
        obtain rfl := Rec.escrow.inj is
        have there := back there
        rw [inRealm, realm] at there
        obtain rfl := Rec.realm.inj there
        exact same (names.symm.trans vault)
      rw [sum_same escrows fun x listed => coins (apart x listed)]
      have old := full.covers W escrows distinct fun x listed => before (apart x listed) (backed x listed)
      cases escrows with
      | nil => exact Nat.zero_le _
      | cons x rest =>
        obtain ⟨E, X, -, there, names⟩ := backed x List.mem_cons_self
        subst names
        exact Nat.le_trans old (others _ X (back there) same)

/-- Only the balance of a token account changed, and it was for one authority only: it still is. -/
theorem OnlyBalance.onlyFor {a b : ChainAcct} (same : OnlyBalance a b) {mint authority : Pubkey}
    (only : StillOnlyFor a mint authority) : StillOnlyFor b mint authority := by
  obtain ⟨owner, size, lamports, bytes⟩ := same
  obtain ⟨⟨owner', size', state⟩, live, isMint, isOwner, delegate, close, native⟩ := only
  have word {off : Nat} (away : off + 4 ≤ 64 ∨ 72 ≤ off) : byteArrayReadU32 b.data off = byteArrayReadU32 a.data off :=
    byteArrayReadU32_eq_of_bytes fun i small => bytes _ (by omega)
  have key {off : Nat} (away : off + 32 ≤ 64 ∨ 72 ≤ off) :
      byteArrayReadPubkey b.data off = byteArrayReadPubkey a.data off :=
    byteArrayReadPubkey_eq_of_bytes fun i small => bytes _ (by omega)
  exact ⟨⟨owner.trans owner', size.trans size', state.imp (bytes 108 (by omega)).trans
      (bytes 108 (by omega)).trans⟩, by rwa [lamports native],
    (key (by omega)).trans isMint, (key (by omega)).trans isOwner, (word (by omega)).trans delegate,
    (word (by omega)).trans close, (word (by omega)).trans native⟩

/-- Nobody but the program signs for the vault authorities. -/
def Unsigned (pid : Pubkey) (signers : List Pubkey) (c : Chain) : Prop :=
  ∀ realm R k, at_ pid c realm = .realm R → AtCanonical (vaultSeeds realm) pid k → k ∉ signers

theorem Full.after (full : Full pid c) (change : Change pid signers c c') (unsigned : Unsigned pid signers c) :
    Full pid c' := by
  have was {r : Pubkey} {R : GovRealm} (is : at_ pid c r = .realm R) : ∃ R, at_ pid c r = .realm R := ⟨R, is⟩
  have whole := change
  cases change with
  | @openRealm r authority R free _ now address vault coins =>
    refine full.quiet whole coins (now ▸ same_stakes_put (by nofun)) fun x X is => ?_
    rw [now] at is
    rcases put_eq is with ⟨rfl, new⟩ | ⟨-, is⟩
    · obtain rfl := Rec.realm.inj new
      exact .inr ⟨free, authority, address, still vault⟩
    · exact .inl ⟨X, is, rfl, rfl⟩
  | @lock r e mint from_ voter R E held amount realm signed old _ inRealm sum now paid apart others =>
    -- the source belongs to the voter, who signs, so it is no vault
    have noVault {x : Pubkey} {X : GovRealm} (is : at_ pid c x = .realm X) : X.escrowVault ≠ from_ := by
      intro here
      obtain ⟨authority, address, only⟩ := full.vault x X is
      rw [here] at only
      rcases paid.allowed with owner | ⟨delegate, -⟩
      · exact unsigned x X authority is address (only.2.2.2.1.symm.trans owner ▸ signed)
      · exact absurd (only.2.2.2.2.1.symm.trans delegate) (by decide)
    have same {x : Pubkey} {X : GovRealm} (is : at_ pid c x = .realm X) (other : X.escrowVault ≠ R.escrowVault) :
        c'.acctOrEmpty X.escrowVault = c.acctOrEmpty X.escrowVault := by
      obtain ⟨_, -, only⟩ := full.vault x X is
      exact others _ only.1.1 (noVault is) other
    refine full.moves realm rfl (old.imp And.left fun ⟨E₀, was, _, _, itsRealm, _⟩ =>
      ⟨E₀, was, itsRealm.symm.trans inRealm⟩) inRealm now (fun x X is authority _ only => ?_)
      (fun x X is other => by rw [same is other]; exact Nat.le_refl _) ?_
    · by_cases here : X.escrowVault = R.escrowVault
      · rw [here] at only ⊢
        exact OnlyBalance.onlyFor paid.destinationBytes only
      · rwa [same is here]
    · have before : held = coinsAt (at_ pid c) e := by
        unfold coinsAt
        rcases old with ⟨free, zero⟩ | ⟨E₀, was, had, -⟩
        · rw [free, zero]
        · rw [was, had]
      have := paid.arrived
      omega
  | @unlock r e mint to authority R E amount realm old inRealm _ _ enough now paid apart others =>
    have gives : OnlyBalance (c.acctOrEmpty R.escrowVault) (c'.acctOrEmpty R.escrowVault) := by
      obtain ⟨_, -, only⟩ := full.vault r R realm
      exact paid.sourceByOwner only.2.2.2.2.1
    have other_ {x : Pubkey} {X : GovRealm} (is : at_ pid c x = .realm X) (other : X.escrowVault ≠ R.escrowVault) :
        OnlyBalance (c.acctOrEmpty X.escrowVault) (c'.acctOrEmpty X.escrowVault) ∧
          (c.acctOrEmpty X.escrowVault).splAmount.toNat ≤ (c'.acctOrEmpty X.escrowVault).splAmount.toNat := by
      by_cases here : X.escrowVault = to
      · rw [here]
        exact ⟨paid.destinationBytes, by rw [paid.arrived]; exact Nat.le_add_right _ _⟩
      · obtain ⟨_, -, only⟩ := full.vault x X is
        rw [others _ only.1.1 here other]
        exact ⟨⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩, Nat.le_refl _⟩
    refine full.moves realm rfl (.inr ⟨E, old, inRealm⟩) (F := { E with amount := E.amount - amount }) inRealm now
      (fun x X is authority _ only => ?_) (fun x X is other => (other_ is other).2) ?_
    · by_cases here : X.escrowVault = R.escrowVault
      · rw [here] at only ⊢
        exact OnlyBalance.onlyFor gives only
      · exact OnlyBalance.onlyFor (other_ is here).1 only
    · have mine : coinsAt (at_ pid c) e = E.amount.toNat := by
        unfold coinsAt
        rw [old]
      have left := paid.left
      change _ + (E.amount - amount).toNat ≤ _
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough), mine]
      omega
  | propose realm _ _ _ _ _ _ _ now coins =>
    refine full.quiet whole coins (now ▸ (same_stakes_put (by nofun)).trans (same_stakes_put (by nofun))) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    rcases put_eq is with ⟨rfl, -⟩ | ⟨-, is⟩
    · exact was realm
    · exact was (realm_put (by nofun) is)
  | @vote k e v p E proposal _ escrow _ _ _ _ _ now coins =>
    refine full.quiet whole coins ?_ fun x X is => .inl (realms_same whole (fun x X is => ?_) x X is)
    · intro x F is
      rw [now] at is
      have is := ((put_eq is).resolve_left fun h => nomatch h.2).2
      rcases put_eq is with ⟨rfl, new⟩ | ⟨-, is⟩
      · obtain rfl := Rec.escrow.inj new
        exact ⟨E, escrow, rfl, rfl⟩
      · exact ⟨F, ((put_eq is).resolve_left fun h => nomatch h.2).2, rfl, rfl⟩
    · rw [now] at is
      exact was (realm_put (by nofun) (realm_put (by nofun) (realm_put (by nofun) is)))
  | decide _ _ now coins =>
    refine full.quiet whole coins (now ▸ same_stakes_put (by nofun)) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    exact was (realm_put (by nofun) is)
  | veto _ _ _ _ _ _ now coins =>
    refine full.quiet whole coins (now ▸ (same_stakes_put (by nofun)).trans (same_stakes_put (by nofun))) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    exact was (realm_put (by nofun) (realm_put (by nofun) is))
  | closeEscrow _ _ _ _ now coins =>
    refine full.quiet whole coins (now ▸ same_stakes_put (by nofun)) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    exact was (realm_put (by nofun) is)
  | closeVote _ _ now coins =>
    refine full.quiet whole coins (now ▸ same_stakes_put (by nofun)) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    exact was (realm_put (by nofun) is)
  | closeProposal _ _ _ now coins =>
    refine full.quiet whole coins (now ▸ same_stakes_put (by nofun)) fun x X is =>
      .inl (realms_same whole (fun x X is => ?_) x X is)
    rw [now] at is
    exact was (realm_put (by nofun) is)

/-! ### Everything else in a history -/

/-- The records stay, and every vault is kept. -/
theorem Full.kept (full : Full pid c) (same : at_ pid c' = at_ pid c)
    (vaults : ∀ r R authority, at_ pid c r = .realm R → AtCanonical (vaultSeeds r) pid authority →
      StillOnlyFor (c.acctOrEmpty R.escrowVault) R.mint authority →
      Kept (c.acctOrEmpty R.escrowVault) (c'.acctOrEmpty R.escrowVault)) : Full pid c' := by
  constructor
  · rw [same]
    exact full.realm
  · rw [same]
    intro r R is
    obtain ⟨authority, address, only⟩ := full.vault r R is
    exact ⟨authority, address, (vaults r R authority is address only).1 _ _ only⟩
  · rw [same]
    intro V escrows distinct backed
    have old := full.covers V escrows distinct backed
    cases escrows with
    | nil => exact Nat.zero_le _
    | cons e rest =>
      obtain ⟨E, R, -, realm, vault⟩ := backed e List.mem_cons_self
      subst vault
      obtain ⟨authority, address, only⟩ := full.vault _ R realm
      exact Nat.le_trans old (vaults _ R authority realm address only).2

/-- What the token program leaves of an account that belongs to an address which only this program can sign for. -/
theorem token_keeps {dep : Deployment} {p k : Pubkey} {mint authority : Pubkey}
    (rules : AgaveExternalIxStep p dep.isOffCurve dep.isProgPda dep.userSigns c c') (token : p = splTokenProgId)
    (alone : OnlyItSigns dep authority) (single : ¬ MultisigShaped (c.acctOrEmpty authority))
    (only : StillOnlyFor (c.acctOrEmpty k) mint authority) : Kept (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  obtain ⟨signers, valid, rule⟩ := rules.splTokenRule token
  cases had : c.accts k with
  | none =>
    have zero := only.2.1
    simp only [Chain.acctOrEmpty, had] at zero
    exact absurd rfl zero
  | some a =>
    have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
    rw [old] at only ⊢
    obtain ⟨isLive, live, -, owner, delegate, close, plain⟩ := only
    rcases (rule k a had).account isLive with ⟨b, now, kept⟩ | signed | ⟨some_, -⟩ | ⟨some_, -⟩ | system | burnt
    · have new : c'.acctOrEmpty k = b := by simp only [Chain.acctOrEmpty, now]
      rw [new]
      refine ⟨fun m authority' only' => ?_, kept.amount.resolve_right fun native => native.1 plain⟩
      obtain ⟨-, -, isMint, isOwner, noDelegate, noClose, notNative⟩ := only'
      refine ⟨kept.still, fun zero => live ?_, kept.mint.trans isMint, kept.owner.trans isOwner,
        kept.delegateOpt.trans noDelegate, kept.closeOpt.trans noClose, kept.native.trans notNative⟩
      have lamports := kept.lamports
      rw [zero] at lamports
      exact UInt64.toNat_inj.mp (Nat.le_zero.mp lamports)
    · rw [owner] at signed
      exact absurd (.inl ⟨alone.1, alone.2.1⟩) (valid _ (signed.resolve_right single))
    · exact absurd delegate some_
    · exact absurd close some_
    · exact absurd (owner.symm.trans system) alone.2.2.2.1
    · exact absurd (owner.symm.trans burnt) alone.2.2.2.2

theorem other_vault {dep : Deployment} {p k : Pubkey} {mint authority : Pubkey}
    (step : EntryStep dep c (.other p) c') (alone : OnlyItSigns dep authority)
    (single : ¬ MultisigShaped (c.acctOrEmpty authority)) (only : StillOnlyFor (c.acctOrEmpty k) mint authority) :
    Kept (c.acctOrEmpty k) (c'.acctOrEmpty k) := by
  cases step with
  | other _ rules _ =>
    by_cases token : p = splTokenProgId
    · exact token_keeps rules token alone single only
    · cases had : c.accts k with
      | none =>
        have zero := only.2.1
        simp only [Chain.acctOrEmpty, had] at zero
        exact absurd rfl zero
      | some a =>
        have old : c.acctOrEmpty k = a := by simp only [Chain.acctOrEmpty, had]
        have owner : a.owner = splTokenProgId := old ▸ only.1.1
        obtain ⟨lam, more, now⟩ := rules.ownerRule k a had fun same => token (same.symm.trans owner)
        have new : c'.acctOrEmpty k = { a with lamports := lam } := by simp only [Chain.acctOrEmpty, now]
        rw [old, new]
        exact .of_untouched ⟨rfl, fun _ => more⟩

/-- An account that is a realm for the proofs is one on the page. -/
theorem realm_of (live : Live pid c) {r : Pubkey} {R : GovRealm} (is : at_ pid c r = .realm R) :
    Audit.IsRealm c pid r := by
  refine ⟨live r (by rw [is]; nofun), ?_⟩
  unfold at_ look at is
  split at is
  · next here => exact here
  all_goals
    repeat' split at is
    all_goals cases is

theorem unsigned {dep : Deployment} (alone : OnlyItSignsForTheVaults dep c) (live : Live dep.progId c)
    {ms : List TxAccMeta} {signers : List Pubkey} {data : ByteArray} {calls : List CpiCall}
    (step : EntryStep dep c (.ours ms signers data calls) c') : Unsigned dep.progId signers c := by
  cases step with
  | ours _ signed =>
    intro realm R k is address listed
    obtain ⟨offCurve, -, never, -⟩ := (alone realm k (realm_of live is) address).1
    rcases signed k listed with ⟨-, on⟩ | ⟨signs, -⟩
    · exact on offCurve
    · exact never signs

theorem full_of_path {dep : Deployment} (program : dep.entrypoint = dispatch) (notSystem : dep.progId ≠ systemProgId)
    (notToken : dep.progId ≠ splTokenProgId) {entries : List TxEntry}
    (path : HistoryPath (fun a e b => OnlyItSignsForTheVaults dep a ∧ EntryStep dep a e b) c entries c')
    (live : Live dep.progId c) (full : Full dep.progId c) :
    Full dep.progId c' := by
  induction path with
  | nil => exact full
  | @entry a b _ e _ both _ ih =>
    obtain ⟨alone, step⟩ := both
    cases e with
    | ours ms signers data calls =>
      obtain ⟨change, after⟩ := ours_step program notToken step live
      exact ih after (full.after change (unsigned alone live step))
    | other p =>
      obtain ⟨same, after⟩ := other_step notSystem step live
      refine ih after (full.kept same fun r _ authority is address only => ?_)
      obtain ⟨ours, single⟩ := alone r authority (realm_of live is) address
      exact other_vault step ours single only
  | @reap a _ _ _ ih =>
    obtain ⟨same, after⟩ := reap_step live
    refine ih after (full.kept same fun _ R _ _ _ only => .of_untouched (.same ?_))
    cases had : a.accts R.escrowVault with
    | none =>
      have zero := only.2.1
      simp only [Chain.acctOrEmpty, had] at zero
      exact absurd rfl zero
    | some x =>
      have old : a.acctOrEmpty R.escrowVault = x := by simp only [Chain.acctOrEmpty, had]
      have kept := reapZeroLamportAccounts_accts_some.mpr ⟨had, old ▸ only.2.1⟩
      rw [old]
      simp only [Chain.acctOrEmpty, kept]
  | @time a b _ _ _ accts _ ih =>
    have same (k : Pubkey) : b.acctOrEmpty k = a.acctOrEmpty k := by simp only [Chain.acctOrEmpty, accts]
    have all : at_ dep.progId b = at_ dep.progId a := funext fun k => congrArg (look dep.progId) (same k)
    refine ih (fun k there => ?_) (full.kept all fun _ _ _ _ _ _ => .of_untouched (.same (same _)))
    rw [all] at there
    rw [same k]
    exact live k there

/-! ### The sentences -/

theorem theVaultHoldsEveryStake : TheVaultHoldsEveryStake := by
  intro dep c realm on is r vault
  obtain ⟨program, notSystem, notToken, c₀, _, fresh, path⟩ := on
  have none_ (k : Pubkey) : at_ dep.progId c₀ k = .none := look_foreign (fresh.unowned k)
  have full : Full dep.progId c := full_of_path program notSystem notToken path
    (fun k there => absurd (none_ k) there)
    ⟨fun e _ there => (nomatch there.symm.trans (none_ e)), fun x _ there => (nomatch there.symm.trans (none_ x)),
      fun V escrows _ backed => by
        cases escrows with
        | nil => exact Nat.zero_le _
        | cons e _ =>
          obtain ⟨_, _, there, -⟩ := backed e List.mem_cons_self
          exact nomatch there.symm.trans (none_ e)⟩
  have there : at_ dep.progId c realm = .realm r := look_realm (Is.of_record is)
  refine ⟨full.vault realm r there, fun escrows distinct each => ?_⟩
  have escrow (e : Pubkey) (listed : e ∈ escrows) : at_ dep.progId c e = .escrow (Audit.escrowAt c e) :=
    look_escrow (Is.of_record (each e listed).1)
  refine Nat.le_trans (Nat.le_of_eq (sum_same escrows fun e listed => ?_))
    (full.covers r.escrowVault escrows distinct fun e listed =>
      ⟨_, r, escrow e listed, (each e listed).2 ▸ there, rfl⟩)
  unfold coinsAt
  rw [escrow e listed]

theorem onlyTheOwnerChangesAnEscrow : OnlyTheOwnerChangesAnEscrow := by
  intro dep c c' entry k on step is
  have live := (OnChain.good on).1
  have was : at_ dep.progId c k = .escrow (Audit.escrowAt c k) := look_escrow (Is.of_record is)
  have still (after : Live dep.progId c') (now : at_ dep.progId c' k = .escrow (Audit.escrowAt c k)) :
      Audit.IsEscrow c' dep.progId k ∧ Audit.escrowAt c' k = Audit.escrowAt c k := by
    obtain ⟨there, same⟩ := of_escrow_at after now
    exact ⟨there, same.symm⟩
  cases entry with
  | ours ms signers data calls =>
    obtain ⟨change, after⟩ := ours_step on.1.1 on.2 step live
    by_cases same : at_ dep.progId c' k = .escrow (Audit.escrowAt c k)
    · exact .inl (still after same)
    · exact .inr ⟨ms, signers, data, calls, rfl, change.ownerSigned was same⟩
  | other p =>
    obtain ⟨same, after⟩ := other_step on.1.2.1 step live
    exact .inl (still after (by rw [same, was]))

theorem historyPromises : HistoryPromises :=
  ⟨described, onlyTheOwnerChangesAnEscrow, theVaultHoldsEveryStake, noDoubleVote, votedCoinsStay, everyCoinCountsOnce,
    votesAtTheirAddress, oneProposalPerNumber, whatPassedStays, aVetoHitsItsTarget, kindsAreKnown,
    Tally.tallyIsTheVotes⟩

end Percolator.Governance.Proofs.History
