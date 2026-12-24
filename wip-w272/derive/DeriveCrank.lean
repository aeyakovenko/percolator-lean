import OldCrank
import Percolator.HistoryEffect
import Percolator.Oracles.Proofs.AdapterHistory

/-! The old sentences about a crank of the oracle adapter (`OldCrank.lean`), from the page `AdapterCrank`.

- About the price: all of them with their old text. `Age` and `Steps` speak of two inner functions of the program, which
  the page does not name. They are `young` and `steps` in `Proofs/AdapterCrank.lean`.
- About the program: `CrankedNow` and `SignsNow` are `Cranked` and `SignsOnlyAsItself` with one thing changed: they speak
  of a call of the deployed program whose first byte is 1, in place of its inner function `crankAdapter`. `someCrank` is
  the old `Example`, the same way. -/
set_option autoImplicit false

namespace DeriveCrank
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler Percolator Percolator.Oracle
open Percolator.OracleAdapter LeanSVM.Verify.HandlerContract LeanSVM.Verify.DslPdaQuery LeanSVM.Verify.DslPdaExt
open LeanSVM.Verify.ConstructiveChainAuto
open Percolator.Oracles Percolator.Oracles.Audit Percolator.Core.Audit.PriceAnswers

/-! ### The price -/

/-- The eleven arguments of the old sentences, as the page's `Facts`. -/
def facts (base : Side) (basePyth hasQuote : Bool) (quote : Side) (quotePyth : Bool) (a : Average) (lim : CrankLimits)
    (m : CrankMarket) (fundBps : UInt64) (now : Now) : AdapterCrank.Facts :=
  { side := fun q => if q then quote else base, pyth := fun q => if q then quotePyth else basePyth, hasQuote := hasQuote,
    average := a, limits := lim, market := m, fundingBps := fundBps, now := now }

theorem age : OldCrank.Age := fun pyth now time maxAge =>
  Proofs.AdapterCrank.young (facts ⟨0, false, 0, 0, 0, 0, 0⟩ false false ⟨0, false, 0, 0, 0, 0, 0⟩ false ⟨0, 0⟩ ⟨maxAge, 0, false, false, 0⟩
    ⟨0, 0, 0, 0, false⟩ 0 now) pyth time

theorem steps : OldCrank.Steps := by
  intro m target fundBps slot u h
  exact Proofs.AdapterCrank.steps (x := facts ⟨0, false, 0, 0, 0, 0, 0⟩ false false ⟨0, false, 0, 0, 0, 0, 0⟩ false ⟨0, 0⟩ ⟨0, 0, false, false, 0⟩ m fundBps
    ⟨slot, 0⟩) h

theorem good_iff (x : AdapterCrank.Facts) (q : Bool) :
    OldCrank.Good (x.side q) (x.pyth q) x.limits x.now ↔ x.Good q := by
  constructor
  · intro g
    exact ⟨g.looked, g.live, (Proofs.AdapterCrank.young x _ _).mp g.fresh, g.priced, g.narrow⟩
  · intro ⟨looked, live, fresh, priced, narrow⟩
    exact ⟨looked, live, (Proofs.AdapterCrank.young x _ _).mpr fresh, priced, narrow⟩

theorem base_iff (x : AdapterCrank.Facts) (b : UInt64) :
    OldCrank.Base (x.side false) (x.pyth false) x.average x.limits x.now b ↔ x.Base b := by
  unfold OldCrank.Base AdapterCrank.Facts.Base
  dsimp only
  cases x.limits.hybrid
  · simp only [Bool.false_eq_true, ↓reduceIte, good_iff]
  · simp only [↓reduceIte]

theorem old_price (x : AdapterCrank.Facts) (p : UInt64) : x.Price p ↔ ∃ b,
    OldCrank.Base (x.side false) (x.pyth false) x.average x.limits x.now b ∧ (0 < b.toNat ∧ b ≤ MAX_PRICE) ∧
    (0 < p.toNat ∧ p ≤ MAX_PRICE) ∧ if x.hasQuote then OldCrank.Good (x.side true) (x.pyth true) x.limits x.now ∧
      p.toNat = b.toNat * 1000000 / (x.side true).price.toNat else p = b := by
  unfold AdapterCrank.Facts.Price
  simp only [base_iff, good_iff]

theorem one_price {x : AdapterCrank.Facts} {p q : UInt64} (hp : x.Price p) (hq : x.Price q) : p = q := by
  obtain ⟨b, base, _, _, is⟩ := hp
  obtain ⟨b', base', _, _, is'⟩ := hq
  have same : b = b' := by
    unfold AdapterCrank.Facts.Base at base base'
    dsimp only at base base'
    split at base
    · rename_i hy
      rw [ite_eq_left hy] at base'
      exact base.2.1.trans base'.2.1.symm
    · rename_i hy
      rw [ite_eq_right hy] at base'
      exact base.2.trans base'.2.symm
  subst same
  split at is
  · rename_i h
    rw [ite_eq_left h] at is'
    exact UInt64.toNat_inj.mp (is.2.trans is'.2.symm)
  · rename_i h
    rw [ite_eq_right h] at is'
    exact is.trans is'.symm

section
variable (page : AdapterCrank.Promises)
include page

theorem source : OldCrank.PriceSource := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u h
  let x := facts base basePyth hasQuote quote quotePyth a lim m fundBps now
  obtain ⟨p, price, _, _⟩ := page.1 x u h
  -- the step that ran was for the page's price, since there is only one
  have ran := h
  unfold adapterCrank at ran
  obtain ⟨t, ht, rest⟩ := Scalar.eval_ok_bind.mp ran
  obtain ⟨_, _, hs⟩ := Scalar.eval_ok_bind.mp rest
  have again : x.Price t := by
    -- the same inputs with an empty market and no mark limit still take this price
    let y : AdapterCrank.Facts := { x with market := ⟨1, 0, 0, 0, true⟩ }
    have goes : y.decides = .ok ⟨t, 0, 0⟩ := by
      unfold AdapterCrank.Facts.decides adapterCrank
      exact Scalar.eval_ok_bind.mpr ⟨t, ht, Scalar.eval_ok_bind.mpr ⟨(), Scalar.eval_ok_require.mpr rfl, rfl⟩⟩
    obtain ⟨p', price', _, gets⟩ := page.1 y _ goes
    unfold AdapterCrank.Facts.Gets at gets
    have same : t = p' := congrArg Update.mark (show (⟨t, 0, 0⟩ : Update) = ⟨p', 0, 0⟩ from gets)
    exact same ▸ price'
  obtain ⟨b, hb, _, ⟨some_, most⟩, is⟩ := (old_price x t).mp again
  exact ⟨b, t, hb, hs, some_, most, is⟩

theorem possible : OldCrank.Possible := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now conf mark move rate
  let x := facts base basePyth hasQuote quote quotePyth a lim m fundBps now
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨p, price, ⟨first, moves⟩, _⟩ := page.1 x u h
    obtain ⟨b, hb, ⟨b0, bm⟩, ⟨p0, pm⟩, is⟩ := (old_price x p).mp price
    exact ⟨b, p, hb, b0, bm, p0, pm, first, moves, is⟩
  · rintro ⟨b, p, hb, b0, bm, p0, pm, first, moves, is⟩
    exact page.2.1 x p ⟨conf, mark, move, rate⟩ ((old_price x p).mpr ⟨b, hb, ⟨b0, bm⟩, ⟨p0, pm⟩, is⟩) ⟨first, moves⟩

theorem firstPrice : OldCrank.FirstPrice := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u none_ h
  let x := facts base basePyth hasQuote quote quotePyth a lim m fundBps now
  obtain ⟨p, price, ⟨first, _⟩, gets⟩ := page.1 x u h
  obtain ⟨empty, least⟩ := first none_
  unfold AdapterCrank.Facts.Gets at gets
  dsimp only at gets
  rw [ite_eq_left empty] at gets
  subst gets
  obtain ⟨b, hb, _, _, is⟩ := (old_price x p).mp price
  refine ⟨b, hb, empty, least, rfl, rfl, ?_⟩
  change if hasQuote = true then _ else _ at is
  split at is
  · rename_i yes
    rw [ite_eq_left yes]
    exact is.2
  · rename_i no
    rw [ite_eq_right no]
    exact is

theorem notBefore : OldCrank.NotBeforeFirstPublication := by
  intro base basePyth hasQuote quote quotePyth a lim m fundBps now u nothing h
  let x := facts base basePyth hasQuote quote quotePyth a lim m fundBps now
  obtain ⟨p, price, _, _⟩ := page.1 x u h
  obtain ⟨b, hb, ⟨some_, _⟩, _⟩ := (old_price x p).mp price
  have zero : b ≠ 0 := fun z => absurd (z ▸ some_) (by decide)
  change OldCrank.Base base basePyth a lim now b at hb
  unfold OldCrank.Base at hb
  cases hy : lim.hybrid
  · rw [hy] at hb nothing
    rw [ite_eq_right Bool.false_ne_true] at hb
    cases sm : lim.smoothed
    · rw [sm] at nothing
      exact Bool.false_ne_true (nothing.symm.trans hb.1.live)
    · rw [sm] at nothing hb
      exact zero (hb.2.trans nothing)
  · rw [hy] at hb nothing
    exact hb.2.2.1 nothing
end

theorem liveIsNewest : OldCrank.LiveIsNewest := fun _ _ _ _ sound good => (sound.2 good.live).1

theorem seenGrows (page : AdapterRecord.Promises) : OldCrank.SeenGrows := by
  intro s r slot
  rw [page.2.2.2.1 s r slot]
  split
  · exact UInt64.le_refl _
  split
  · exact UInt64.le_refl _
  rename_i new
  split
  all_goals exact UInt64.not_lt.mp new

/-! ### The program -/

/-- The old `Cranked`, of the deployed program: a call whose first byte is 1. -/
def CrankedNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    byteArrayRead ix 0 = 1 → EntryStep d c (.ours ms sg ix calls) c' →
    ∃ (x : Query.Inputs (Fin 4)) (u : Update) (made : CpiCall),
      Saw x c ms sg ix d.progId ∧ (x.acct 0).owner = d.progId ∧ UInt64.ofNat (x.acct 0).data.size = Rec.Adapter.size ∧
      byteArrayReadU32 (x.acct 0).data (0 : UInt64).toNat = MAGIC_ADAPTER ∧
      x.key 3 = (Key.field 0 Rec.Adapter.percProgOff).get x ∧ x.key 1 = (Key.field 0 Rec.Adapter.marketOff).get x ∧
      (Key.field 1 Percolator.Rec.Market.dexOff).get x = (Key.field 0 Rec.Adapter.dexOff).get x ∧
      OldRecord.wordAt (x.acct 1).data Percolator.Rec.Market.marketIdOff =
        OldRecord.wordAt (x.acct 0).data Rec.Adapter.marketIdOff ∧
      (x.acct 1).owner = x.key 3 ∧ x.writable 1 = true ∧
      UInt64.ofNat (x.acct 1).data.size = Percolator.Rec.Market.size ∧
          byteArrayReadU32 (x.acct 1).data (0 : UInt64).toNat = MAGIC_MARKET ∧
      (OldCrank.decision (x.acct 0).data (x.acct 1).data ⟨c.slot, c.unixTimestamp⟩).eval = .ok u ∧
      calls = [made] ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (OldCrank.callData u) ∧
      WroteBut c c' d.progId [] [x.key 1]

/-- The old `SignsOnlyAsItself`, the same way. -/
def SignsNow : Prop :=
  ∀ (d : Deployment), d.entrypoint = Oracle.Adapter.dispatch →
  ∀ (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (calls : List CpiCall),
    byteArrayRead ix 0 = 1 → EntryStep d c (.ours ms sg ix calls) c' →
    ∃ x : Query.Inputs (Fin 4), Saw x c ms sg ix d.progId ∧
      ∀ made ∈ calls, ∀ key writable, made.hasAccount key writable true →
        key ∈ sg ∨ pdaMatchesBytes (keySeeds TAG_ORAC_AUTH (x.key 0)
          (byteArrayRead (x.acct 0).data Rec.Adapter.pdaBumpOff.toNat)) d.progId key = true

theorem not_empty {ix : ByteArray} (one : byteArrayRead ix 0 = 1) : 0 < ix.size := by
  refine Nat.pos_of_ne_zero fun none_ => ?_
  unfold byteArrayRead at one
  rw [dite_eq_right (by omega)] at one
  exact absurd one (by decide)

theorem saw (d : AdapterCrank.Crank) : Saw d.inputs d.c d.metas d.sg d.ix d.pid :=
  ⟨(Saw.of_inputs (n := 4) (c := d.c) (ms := d.metas) (sg := d.sg) (ix := d.ix) (pid := d.pid) d.enough).keys,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

/-- An account that was there before an instruction of ours is there after it (as in `DeriveRecord`). -/
theorem stays_there (all : List TxAccMeta) (specs_ : List SerializedAccSpec) (post : SvmState) (k : Pubkey) :
    ∀ (ms : List TxAccMeta) (specs : List SerializedAccSpec) (idx : Nat) (acc : Pubkey → Option ChainAcct),
      acc k ≠ none → commitIxAcctsGo all specs_ post idx ms specs acc k ≠ none
  | [], _, _, _, there => by unfold commitIxAcctsGo; exact there
  | _ :: _, [], _, _, there => by unfold commitIxAcctsGo; exact there
  | m :: ms, spec :: specs, idx, acc, there => by
    unfold commitIxAcctsGo
    refine stays_there all specs_ post k ms specs (idx + 1) _ ?_
    split
    · dsimp only
      split
      · exact nofun
      · exact there
    · exact there

/-- What `OnlyChanges` leaves, in the old words. -/
theorem wroteBut {d : AdapterCrank.Crank} (ok : d.ok) (only : d.OnlyChanges [d.market.key]) :
    WroteBut d.c d.committed d.pid [] [d.market.key] := by
  obtain ⟨post, is⟩ := Percolator.HistoryKit.committed_eq ok
  refine ⟨nofun, nofun, fun k a get _ out => ?_, fun k _ out => only k out, ?_⟩
  · have there : d.committed.accts k ≠ none := by
      rw [is]
      exact stays_there _ _ post k _ _ 0 _ (by rw [get]; exact nofun)
    have same := only k out
    cases now : d.committed.accts k with
    | none => exact absurd now there
    | some b =>
      unfold Chain.acctOrEmpty at same
      rw [now, get] at same
      exact congrArg some same
  · rw [is]
    rfl

theorem small (d : AdapterCrank.Crank) (i : Nat) (lt : i < d.metas.length) :
    (d.c.acctOrEmpty (d.metas[i]).key).data.size < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (d.fits.2.1 _ (List.getElem_mem lt))

section
variable (page : AdapterCrank.Promises)
include page

/-- A step of the program whose first byte is 1 is a crank of the page. -/
theorem crank_of {dep : Deployment} (entry : dep.entrypoint = Oracle.Adapter.dispatch) {c c' : Chain}
    {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {calls : List CpiCall} (one : byteArrayRead ix 0 = 1)
    (step : EntryStep dep c (.ours ms sg ix calls) c') : ∃ d : AdapterCrank.Crank, d.ok ∧ d.c = c ∧ d.metas = ms ∧
      d.sg = sg ∧ d.ix = ix ∧ d.pid = dep.progId ∧ d.committed = c' ∧ d.calls = calls := by
  obtain ⟨progId, start, offCurve, progPda, user, pda⟩ := dep
  dsimp only at entry
  subst entry
  have made : ∃ a : Attempt Oracle.Adapter.dispatch 1 0, a.c = c ∧ a.pid = progId ∧ a.sg = sg ∧ a.ix = ix ∧
      a.metas = ms ∧ a.ok ∧ a.committed = c' ∧ a.calls = calls :=
    Attempt.ofStepAt (n := 0) step ⟨not_empty one, one⟩ (Nat.zero_le _)
  obtain ⟨a, h1, h2, h3, h4, h5, ok, h6, h7⟩ := made
  exact ⟨{ a with enough := page.2.2.1.1 a ok }, ok, h1, h5, h3, h4, h2, h6, h7⟩

theorem cranked : CrankedNow := by
  intro dep entry c c' ms sg ix calls one step
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := crank_of page entry one step
  rw [← pid]
  obtain ⟨⟨_, adapter, market, writable, same, _⟩, _⟩ := (page.2.2.1.2 d).1 ok
  obtain ⟨u, made, decided, calls, is⟩ := page.2.2.2.2.1 d ok
  have sized {a : ChainAcct} {n : UInt64} (is : a.data.size = n.toNat) : UInt64.ofNat a.data.size = n := by
    rw [is, UInt64.ofNat_toNat]
  exact ⟨d.inputs, u, made, saw d, adapter.2.1, sized adapter.2.2.1, adapter.2.2.2, (congrArg (·.1) same).symm,
    (congrArg (·.2.1) same).symm, (congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm, market.2.1, writable,
    sized market.2.2.1, market.2.2.2, decided, calls, is, wroteBut ok (page.2.2.2.2.2.1 d ok)⟩

theorem signsOnlyAsItself : SignsNow := by
  intro dep entry c c' ms sg ix calls one step
  obtain ⟨d, ok, rfl, rfl, rfl, rfl, pid, rfl, rfl⟩ := crank_of page entry one step
  rw [← pid]
  refine ⟨d.inputs, saw d, fun made listed key writable signed => ?_⟩
  obtain ⟨u, made', _, calls, is⟩ := page.2.2.2.2.1 d ok
  rw [calls] at listed
  rw [List.mem_singleton.mp listed] at signed
  unfold CpiCall.hasAccount at signed
  rw [is.2.1] at signed
  have who : key = d.authority.key := by
    have listed : (pubkeyToBytes key, writable, true) = (pubkeyToBytes d.market.key, true, false) ∨
        (pubkeyToBytes key, writable, true) = (pubkeyToBytes d.authority.key, false, true) := by
      simpa [AdapterCrank.Crank.asked] using signed
    rcases listed with no | yes
    · exact absurd (congrArg (·.2.2) no) Bool.noConfusion
    · exact pubkeyToBytes_injective (congrArg (·.1) yes)
  subst who
  rcases ((page.2.2.1.2 d).1 ok).2 with itself | signer
  · exact .inr ((Proofs.AdapterCrankPromises.address_iff _ _ _ _).mpr itself)
  · exact .inl signer

omit page in
/-- The old conditions, on what the program sees, are the page's. -/
theorem allowed_new {d : AdapterCrank.Crank} {x : Query.Inputs (Fin 4)} {u : Update}
    (sees : Saw x d.c d.metas d.sg d.ix d.pid) (unique : ((d.metas.take 4).map TxAccMeta.key).Nodup)
    (may : OldCrank.Crankable x ⟨d.c.slot, d.c.unixTimestamp⟩ u) : (∀ i, x.key i = d.inputs.key i) ∧ d.Allowed ∧
      d.SignsAsItself ∧ d.market.old.executable = false ∧ d.facts.decides = .ok u := by
  have keys : ∀ i, x.key i = d.inputs.key i := by
    have listed := sees.keys.symm.trans (saw d).keys
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq] at listed
    obtain ⟨zero, one, two, three, -⟩ := listed
    intro i
    match i with
    | 0 => exact zero
    | 1 => exact one
    | 2 => exact two
    | 3 => exact three
  have accts : ∀ i, x.acct i = d.inputs.acct i := fun i => by rw [sees.acct i, (saw d).acct i, keys]
  have flags : ∀ i, x.writable i = d.inputs.writable i := fun i => by rw [sees.writable i, (saw d).writable i, keys]
  obtain ⟨funded, adapter, core, named, sameMarket, market, held, writable, authority, decided⟩ := may
  have core : x.key 3 = byteArrayReadPubkey (x.acct 0).data Rec.Adapter.percProgOff.toNat := core
  have named : x.key 1 = byteArrayReadPubkey (x.acct 0).data Rec.Adapter.marketOff.toNat := named
  have dex : byteArrayReadPubkey (x.acct 1).data Percolator.Rec.Market.dexOff.toNat =
    byteArrayReadPubkey (x.acct 0).data Rec.Adapter.dexOff.toNat := sameMarket.1
  have id := sameMarket.2
  rw [accts] at funded adapter core named authority
  rw [accts, accts] at dex id decided
  rw [accts] at market held
  rw [accts, flags] at writable
  rw [keys] at core named market
  rw [keys, keys] at authority
  rw [sees.program] at adapter authority
  refine ⟨keys, ⟨?_, ⟨funded, adapter⟩, ⟨held, market⟩, writable.1, ?_, u, decided⟩, ?_, writable.2, decided⟩
  · rw [← Proofs.AdapterCrankPromises.four_keys d]
    exact unique
  · exact Prod.ext core.symm (Prod.ext named.symm (Prod.ext dex.symm id.symm))
  · exact Proofs.AdapterCrankPromises.of_canonical authority

/-- A crank of the page that succeeds is what the old `Works` promised. -/
theorem worked {dep : Deployment} (entry : dep.entrypoint = Oracle.Adapter.dispatch) {d : AdapterCrank.Crank}
    (pid : d.pid = dep.progId) (signed : ExtendedSignerOk dep.isOffCurve dep.userSigns dep.pdaSigns d.sg)
    {x : Query.Inputs (Fin 4)} (keys : ∀ i, x.key i = d.inputs.key i) {u : Update} (decided : d.facts.decides = .ok u)
    (ok : d.ok) : ∃ c' made, EntryStep dep d.c (.ours d.metas d.sg d.ix [made]) c' ∧
      made.Is (x.key 3) (asked (x.key 1) (x.key 2)) (OldCrank.callData u) ∧
      WroteBut d.c c' dep.progId [] [x.key 1] := by
  obtain ⟨u', made, decided', calls, is⟩ := page.2.2.2.2.1 d ok
  obtain rfl : u = u' := Except.ok.inj (decided.symm.trans decided')
  have wrote := wroteBut ok (page.2.2.2.2.2.1 d ok)
  refine ⟨d.committed, made, ?_, ?_, ?_⟩
  · rw [← calls]
    obtain ⟨post, run⟩ := ok
    have stop : d.committed = commitIx d.c d.metas d.sg post := by
      unfold Attempt.committed
      rw [run]
    have made_ : d.calls = post.cpiCalls := by
      unfold Attempt.calls
      rw [run]
    rw [stop, made_]
    have policy := d.policy
    have run : dep.entrypoint ACC_MEM_LO (Handler.start d.c d.metas d.sg d.ix dep.progId d.cpi d.linked d.returns) =
        .ok () post := by
      rw [entry, ← pid]
      exact run
    rw [pid] at policy
    exact .ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) policy signed d.fits d.unlinked run rfl
  · rw [keys, keys, keys]
    exact is
  · rw [keys, ← pid]
    exact wrote

theorem works : OldCrank.Works := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signed bounds op long count unique x u sees may accepts
  let d : AdapterCrank.Crank :=
    { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked, returns := returns,
      enough := count, fits := bounds, opcode := ⟨long, op⟩, policy := policy, unlinked := unlinked }
  obtain ⟨keys, allowed, itself, plain, decided⟩ := allowed_new (d := d) sees unique may
  refine worked page entry (d := d) rfl signed keys decided ((page.2.2.1.2 d).2 allowed itself ⟨plain, fun u' is => ?_⟩)
  obtain rfl : u = u' := Except.ok.inj (decided.symm.trans is)
  have here := accepts c ⟨nofun, nofun, fun _ _ get _ => get, fun _ _ => rfl, rfl⟩
  rw [keys, keys, keys] at here
  exact here

theorem succeedsWithTheRealCore : OldCrank.SucceedsWithTheRealCore := by
  intro dep entry cpi linked returns policy unlinked c ms sg ix signed bounds op long count unique x u sees may takes
    answers
  let d : AdapterCrank.Crank :=
    { c := c, pid := dep.progId, sg := sg, ix := ix, metas := ms, cpi := cpi, linked := linked, returns := returns,
      enough := count, fits := bounds, opcode := ⟨long, op⟩, policy := policy, unlinked := unlinked }
  obtain ⟨keys, allowed, itself, plain, decided⟩ := allowed_new (d := d) sees unique may
  refine worked page entry (d := d) rfl signed keys decided (page.2.2.2.1 d allowed itself ⟨plain, fun u' is => ?_⟩)
  obtain rfl : u = u' := Except.ok.inj (decided.symm.trans is)
  rw [keys, keys, keys] at takes answers
  exact ⟨takes, answers⟩

/-! ### Examples -/

theorem someCrank (feed : UInt8) (afterHours : Bool)
    (listed : (feed, afterHours) ∈ [(FEED_CUSTOM, false), (FEED_PYTH_V2, false), (FEED_CUSTOM, true)]) :
    ∃ (dep : Deployment) (c c' : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (made : CpiCall)
      (x : Query.Inputs (Fin 4)), dep.entrypoint = Oracle.Adapter.dispatch ∧ byteArrayRead ix 0 = 1 ∧
      EntryStep dep c (.ours ms sg ix [made]) c' ∧ Saw x c ms sg ix dep.progId ∧
      let adp := (x.acct 0).data
      CanonicalBump (AdapterInit.seeds (x.key 0)) dep.progId (x.key 2)
        (byteArrayRead adp Rec.Adapter.pdaBumpOff.toNat) ∧
      byteArrayRead adp Rec.Adapter.feedTypeOff.toNat = feed ∧
      (byteArrayRead adp Rec.Adapter.flagsOff.toNat &&& FLAG_HYBRID_AH != 0) = afterHours ∧
      freshAt (feed == FEED_PYTH_V2) ⟨c.slot, c.unixTimestamp⟩
        (OldRecord.wordAt adp (Rec.Adapter.baseSeenOff + SideOff.time))
        (OldRecord.wordAt adp Rec.Adapter.maxFeedAgeOff) = !afterHours := by
  obtain ⟨d, ok, own, format, hybrid, young⟩ := page.2.2.2.2.2.2.1 _ listed
  dsimp only at format hybrid young
  obtain ⟨u, _, decided, _⟩ := page.2.2.2.2.1 d ok
  let dep : Deployment := ⟨d.pid, Oracle.Adapter.dispatch, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩
  obtain ⟨c', made, step, _⟩ := worked page (dep := dep) rfl (d := d) rfl (fun _ _ => Or.inl ⟨trivial, fun f => f⟩)
    (x := d.inputs) (fun _ => rfl) decided ok
  refine ⟨dep, d.c, c', d.metas, d.sg, d.ix, made, d.inputs, rfl, d.opcode.2, step, saw d, own, format, hybrid, ?_⟩
  have old := (Proofs.AdapterCrank.young d.facts (d.facts.pyth false) (d.facts.side false).time).trans young
  have pyth : d.facts.pyth false = (feed == FEED_PYTH_V2) := by
    rw [← format]
    rfl
  rw [pyth] at old
  change freshAt (feed == FEED_PYTH_V2) d.facts.now (d.facts.side false).time d.facts.limits.maxAge = !afterHours
  cases afterHours
  · exact old.mpr rfl
  · exact Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true (old.mp yes).symm

#eval LeanSVM.Verify.Hygiene.auditNamespace "DeriveCrank."

theorem realExample : OldCrank.RealExample := by
  obtain ⟨d, allowed, own, ⟨plain, real⟩, deployed⟩ := page.2.2.2.2.2.2.2
  obtain ⟨unique, adapter, market, writable, same, u, decided⟩ := allowed
  obtain ⟨takes, answers⟩ := real u decided
  refine ⟨⟨d.pid, Oracle.Adapter.dispatch, fun _ => False, fun _ => False, fun _ => True, fun _ => True⟩, d.cpi, d.linked,
    d.c, d.metas, d.sg, d.ix, d.inputs, u, rfl, deployed, d.policy, d.unlinked,
    fun _ _ => Or.inl ⟨trivial, fun f => f⟩, d.fits, d.opcode.2, d.opcode.1, d.enough, ?_, saw d, ?_, takes, answers⟩
  · rw [Proofs.AdapterCrankPromises.four_keys d]
    exact unique
  · exact ⟨adapter.1, adapter.2, (congrArg (·.1) same).symm, (congrArg (·.2.1) same).symm,
      ⟨(congrArg (·.2.2.1) same).symm, (congrArg (·.2.2.2) same).symm⟩, market.2, market.1, ⟨writable, plain⟩, own,
      decided⟩
end

end DeriveCrank

#print axioms DeriveCrank.realExample
#print axioms DeriveCrank.succeedsWithTheRealCore
#print axioms DeriveCrank.cranked
#print axioms DeriveCrank.source
#print axioms DeriveCrank.possible
