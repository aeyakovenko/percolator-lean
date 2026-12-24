import LeanSVM.Verify.WitnessAuto
import Percolator.Matchers.Proofs.LimitPromises

/-! # Histories of a book: `InitBook`, `PlaceOrder`, then `FillOrders` or a second, linked order -/
set_option autoImplicit false

namespace Percolator.LimitBook.Proofs.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.LimitBook Percolator.LimitBook.Audit

abbrev pid : Pubkey := ⟨1, 0, 0, 0⟩
abbrev book : Pubkey := ⟨2, 0, 0, 0⟩
abbrev owner : Pubkey := ⟨3, 0, 0, 0⟩
abbrev percolator : Pubkey := ⟨4, 0, 0, 0⟩
abbrev dex : Pubkey := ⟨5, 0, 0, 0⟩
abbrev portfolio : Pubkey := ⟨6, 0, 0, 0⟩

def patch (buf : List UInt8) (off : Nat) (val : List UInt8) : List UInt8 :=
  buf.take off ++ val ++ buf.drop (off + val.length)

def bookAcct (who : Pubkey) : ChainAcct := ⟨book, who, 1, ⟨⟨List.replicate 896 0⟩⟩, false⟩

def dexAcct : ChainAcct :=
  ⟨dex, percolator, 1, ⟨⟨patch (List.replicate DexOff.size.toNat 0) 0 (u32ToLeBytes MAGIC_DEX)⟩⟩, false⟩

def portfolioAcct : ChainAcct :=
  let b := patch (List.replicate PflOff.size.toNat 0) 0 (u32ToLeBytes MAGIC_PORTFOLIO)
  let b := patch b PflOff.dex.toNat (pubkeyToBytes dex)
  let b := patch b PflOff.owner.toNat (pubkeyToBytes owner)
  ⟨portfolio, percolator, 1, ⟨⟨patch b PflOff.matcherCtx.toNat (pubkeyToBytes book)⟩⟩, false⟩

/-- The instructions account while Percolator's `TradeWithMatcher` runs, naming this DEX, portfolio and book. -/
def sysvarAcct : ChainAcct :=
  let b := patch (List.replicate 330 0) 0 [1, 0, 4, 0]
  let b := patch b 4 [8, 0]
  let b := patch b (4 + 3) (pubkeyToBytes dex)
  let b := patch b (4 + 102) (pubkeyToBytes portfolio)
  let b := patch b (4 + 168) (pubkeyToBytes book)
  let b := patch b (4 + 2 + 8 * 33) (pubkeyToBytes percolator)
  let b := patch b (4 + 34 + 8 * 33) [20, 0, 23]
  ⟨instructionsAccount, ⟨9, 0, 0, 0⟩, 1, ⟨⟨b⟩⟩, false⟩

def chain (who : Pubkey) : Chain := WitnessAuto.mkChain 10 [bookAcct who, dexAcct, portfolioAcct, sysvarAcct]

def dep : Deployment := Deployment.anyone pid entry (fun _ => False) (fun _ => False)

/-- Offer: take up to 300 of market 1, buying, mark 1_000_000, band 5 percent. -/
def fillData : ByteArray :=
  ⟨#[2, 1] ++ (List.replicate 14 0).toArray ++ (u64ToLeBytes 10).toArray ++ (u64ToLeBytes 77).toArray ++
    #[0, 1, 0, 0, 0, 0, 0, 0] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 300).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 1000000).toArray ++ (u64ToLeBytes 500).toArray⟩

/-- A limit order: sell 500 of market 1 at 1_000_000. -/
def placeData : ByteArray :=
  ⟨#[1, 0, 0, 0, 0, 0xFF] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 1000000).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 0).toArray⟩

/-- What a later instruction needs of a chain: the accounts that it names are as in `old`, except for data of the
same length. -/
def Same (old new : Chain) : Prop :=
  ∀ k, ∃ data, new.acctOrEmpty k = { old.acctOrEmpty k with data } ∧ data.size = (old.acctOrEmpty k).data.size

theorem specs_same {c c' : Chain} (same : Same c c') (all : List TxAccMeta) (sg : List Pubkey) :
    ∀ (ms : List TxAccMeta) (seen : List Pubkey),
      txAccSpecsAux c' all sg seen ms = txAccSpecsAux c all sg seen ms := by
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m rest ih =>
    intro seen
    obtain ⟨data, eq, size⟩ := same m.key
    simp only [txAccSpecsAux, ih, eq, size]

theorem bounds_same {c c' : Chain} (same : Same c c') {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (small : AgaveTxBounds c ms sg ix) : AgaveTxBounds c' ms sg ix := by
  obtain ⟨count, sizes, total⟩ := small
  refine ⟨count, fun m hm => ?_, ?_⟩
  · obtain ⟨data, eq, size⟩ := same m.key
    rw [eq]
    change data.size + _ < _
    rw [size]
    exact sizes m hm
  · unfold txAccSpecs at total ⊢
    rw [specs_same same]
    exact total

theorem bounds_of {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (count : ms.length ≤ 255) (sizes : ∀ m ∈ ms, (c.acctOrEmpty m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)
    (total : ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) :
    AgaveTxBounds c ms sg ix := ⟨count, sizes, total⟩

/-- A successful instruction is an entry of the history. -/
theorem stepped {op : UInt8} {n : Nat} (d : Attempt entry op n) (ours : d.pid = pid)
    (ok : d.ok) :
    EntryStep dep d.c (.ours d.metas d.sg d.ix d.calls) d.committed := by
  obtain ⟨post, run⟩ := ok
  have committed : d.committed = commitIx d.c d.metas d.sg post := by
    unfold Attempt.committed; rw [run]
  have calls : d.calls = post.cpiCalls := by
    unfold Attempt.calls; rw [run]
  rw [committed, calls]
  refine EntryStep.ours (cpi := d.cpi) (linked := d.linked) (returns := d.returns) ?_
    (fun k _ => Or.inl ⟨trivial, id⟩) d.fits d.unlinked ?_ rfl
  · show CpiPolicyNested pid d.cpi
    exact ours ▸ d.policy
  · show entry ACC_MEM_LO { serializeTxWithCpi d.c d.metas d.sg d.ix pid d.cpi with
        linkedCalleeProgs := d.linked, cpiReturnDataHandler := d.returns } = _
    rw [← ours]
    exact run

/-- After a successful call that writes only the book's data, later calls find the accounts as before. -/
theorem same_after {op : UInt8} {n : Nat} (d : Attempt entry op n) (ok : d.ok)
    (acct : AttemptAccount ByteArray) (isBook : acct.key = book) (new : acct.new = d.after.acctOrEmpty book)
    (old : acct.old = d.c.acctOrEmpty book) (data : acct.OnlyDataChanges) (only : d.OnlyChanges [acct.key]) :
    Same d.c d.committed ∧ d.committed.acctOrEmpty book = acct.new := by
  obtain ⟨live, eq, size⟩ := data
  have stays : (d.after.acctOrEmpty book).lamports ≠ 0 := by
    rw [← new, eq]; exact live
  have after := committed_after d ok book stays
  refine ⟨fun k => ?_, by rw [← after, new]⟩
  by_cases h : k = book
  · subst h
    refine ⟨acct.new.data, ?_, ?_⟩
    · rw [← after, ← new, ← old]; exact eq
    · rw [← old]; exact size
  · refine ⟨(d.c.acctOrEmpty k).data, ?_, rfl⟩
    rw [only k (by simpa [isBook] using h)]

/-- The program gets the book account, zeroed. -/
theorem assigned : EntryStep dep (chain systemProgId) (.other systemProgId) (chain pid) := by
  refine EntryStep.other (by decide) ?_ rfl
  have head : ∀ who, (chain who).accts book = some (bookAcct who) := fun _ => rfl
  have rest : ∀ who k, k ≠ book → (chain who).accts k = (chain systemProgId).accts k := fun who k h => by
    have miss : ((bookAcct who).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    have miss' : ((bookAcct systemProgId).key == k) = false := beq_false_of_ne (fun e => h e.symm)
    simp only [chain, WitnessAuto.mkChain_accts, List.find?_cons, miss, miss']
  refine ⟨Nat.le_refl _, fun k a found notSystem => ?_, fun target k a' _ before found owned i _ => ?_,
    fun h => absurd h (by decide)⟩
  · by_cases h : k = book
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      exact absurd rfl notSystem
    · exact ⟨a.lamports, Nat.le_refl _, (rest _ k h).trans found⟩
  · by_cases h : k = book
    · subst h
      cases Option.some.inj ((head _).symm.trans found)
      change byteArrayRead ⟨⟨List.replicate 896 0⟩⟩ i = 0
      unfold byteArrayRead
      split
      · exact List.getElem_replicate ..
      · rfl
    · rw [rest _ k h] at found
      rcases before with none | ⟨a, was, other⟩
      · rw [none] at found; cases found
      · cases Option.some.inj (was.symm.trans found)
        exact absurd owned other

/-- No account belongs to the program before it is given the book. -/
theorem fresh (k : Pubkey) : ((chain systemProgId).acctOrEmpty k).owner ≠ dep.progId := by
  unfold Chain.acctOrEmpty chain
  rw [WitnessAuto.mkChain_accts]
  cases found : [bookAcct systemProgId, dexAcct, portfolioAcct, sysvarAcct].find? (fun a => a.key == k) with
  | none => show systemProgId ≠ pid; decide
  | some a =>
    have member := List.mem_of_find?_eq_some found
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> (dsimp only; decide +kernel)

def initCall : Init where
  c := chain pid
  pid := pid
  sg := [book, owner]
  ix := ⟨#[0]⟩
  metas := [⟨book, true⟩, ⟨owner, false⟩, ⟨percolator, false⟩, ⟨dex, false⟩]
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := by decide
  fits := by
    refine bounds_of (by decide) (fun m hm => ?_) (by decide +kernel)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel
  opcode := by decide
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem init_allowed : initCall.Allowed := by
  refine ⟨rfl, by change [book, owner, percolator, dex].Nodup; decide, ?_, ?_, ?_, ?_, ?_⟩
  · change book ∈ [book, owner]; decide
  · change owner ∈ [book, owner]; decide
  · change metaIsWritable initCall.metas book = true; decide
  · exact ⟨by decide +kernel, rfl, List.length_replicate .., by decide +kernel⟩
  · exact ⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩

theorem init_ok : initCall.ok := works.1 _ init_allowed

theorem initialized : Same (chain pid) initCall.committed ∧ initCall.committed.acctOrEmpty book = initCall.book.new ∧
    (∀ k, k ≠ book → initCall.committed.acctOrEmpty k = (chain pid).acctOrEmpty k) ∧
    byteArrayReadU32 initCall.book.new.data 0 = Head.marker ∧
    (view initCall.book.new.data).head.owner = owner ∧
    (view initCall.book.new.data).head.percolatorProg = percolator ∧
    (view initCall.book.new.data).head.dex = dex ∧ IsBook initCall.book.new pid := by
  obtain ⟨effect1, data1, only1⟩ := effects.1 _ init_ok
  obtain ⟨same1, book1⟩ := same_after initCall init_ok initCall.book rfl rfl rfl data1 only1
  obtain ⟨marker1, head1, empty1, _⟩ := effect1
  refine ⟨same1, book1, fun k h => ?_, marker1, by rw [head1]; rfl, by rw [head1]; rfl, by rw [head1]; rfl, ?_⟩
  · have one : k ∉ [initCall.book.key] := fun m => h (List.mem_singleton.1 m)
    exact only1 k one
  · obtain ⟨live, eq, size⟩ := data1
    refine ⟨?_, ?_, ?_, marker1⟩
    · rw [eq]; exact live
    · rw [eq]; rfl
    · rw [size]; exact List.length_replicate ..

def placeCall : Place :=
    { c := initCall.committed, pid := pid, sg := [owner], ix := placeData,
      metas := [⟨book, true⟩, ⟨owner, false⟩], cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
      enough := Nat.le_refl 2
      fits := bounds_same initialized.1 (bounds_of (by decide) (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> decide +kernel) (by decide +kernel))
      opcode := by decide
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }

/-- After `InitBook` and `PlaceOrder`. -/
theorem placed : placeCall.ok ∧ Same initCall.committed placeCall.committed ∧
    placeCall.committed.acctOrEmpty book = placeCall.book.new ∧
    (∀ k, k ≠ book → placeCall.committed.acctOrEmpty k = (chain pid).acctOrEmpty k) ∧
    IsBook placeCall.book.new pid ∧ (view placeCall.book.new.data).head = (view initCall.book.new.data).head ∧
    (view placeCall.book.new.data).order 0 = Place.order placeCall.req := by
  obtain ⟨same1, book1, others1, marker1, head1o, head1p, head1d, isBook1⟩ := initialized
  have old2 : placeCall.book.old = initCall.book.new := book1
  have book2 : IsBook placeCall.book.old pid := old2 ▸ isBook1
  have allowed2 : placeCall.Allowed := by
    refine ⟨rfl, by change [book, owner].Nodup; decide, by change 54 ≤ placeData.size; decide,
      ⟨?_, ?_, book2, ?_⟩, ?_, ?_, ?_⟩
    · change owner ∈ [owner]; decide
    · change metaIsWritable [⟨book, true⟩, ⟨owner, false⟩] book = true; decide
    · rw [old2]; exact head1o
    · change (Request.readBytes placeData).slot.toNat < 8; decide +kernel
    · change GoodParams (Request.readBytes placeData); unfold GoodParams; decide +kernel
    · intro linked
      exact absurd (show (Request.readBytes placeData).link = NONE by decide +kernel) linked
  have ok2 : placeCall.ok := works.2.2.2.1 _ allowed2
  obtain ⟨effect2, data2, only2⟩ := effects.2.1 _ ok2
  obtain ⟨same2, book3⟩ := same_after placeCall ok2 placeCall.book rfl rfl rfl data2 only2
  obtain ⟨marker2, head2, _, orders2⟩ := effect2
  refine ⟨ok2, same2, book3, fun k h => ?_, ?_, by rw [head2, old2], ?_⟩
  · have two : k ∉ [placeCall.book.key] := fun m => h (List.mem_singleton.1 m)
    exact (only2 k two).trans (others1 k h)
  · obtain ⟨live, eq, size⟩ := data2
    refine ⟨?_, ?_, ?_, marker2.trans book2.2.2.2⟩
    · rw [eq]; exact live
    · rw [eq]; exact book2.2.1
    · rw [size]; exact book2.2.2.1
  · rw [orders2 0 (by decide)]
    have slot : placeCall.req.slot.toNat = 0 := by
      change (Request.readBytes placeData).slot.toNat = 0; decide +kernel
    have link : placeCall.req.link = NONE := by
      change (Request.readBytes placeData).link = NONE; decide +kernel
    simp only [link, ite_true, slot, Audit.set]

/-- A second order, in slot 1, linked to the one in slot 0. -/
def linkData : ByteArray :=
  ⟨#[1, 1, 0, 0, 0, 0] ++ (u64ToLeBytes 1).toArray ++ (u64ToLeBytes 1000000).toArray ++
    (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 500).toArray ++ (u64ToLeBytes 0).toArray ++ (u64ToLeBytes 0).toArray⟩

def linkCall : Place :=
  { c := placeCall.committed, pid := pid, sg := [owner], ix := linkData,
    metas := [⟨book, true⟩, ⟨owner, false⟩], cpi := defaultCpiHandler, linked := [], returns := fun _ _ => none,
    enough := Nat.le_refl 2
    fits := bounds_same placed.2.1 (bounds_same initialized.1 (bounds_of (by decide) (fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> decide +kernel) (by decide +kernel)))
    opcode := by decide
    policy := defaultCpiHandler_satisfies_cpiPolicyNested _
    unlinked := unlinked_nil }

/-- The premises of `LinksAreMutual`, with an order that is linked. -/
theorem linkedOrder : ∃ (dep : Deployment) (c : Chain) (k : Pubkey) (i : Nat), Reached entry dep c ∧
    IsBook (c.acctOrEmpty k) dep.progId ∧ i < 8 ∧ ((view (c.acctOrEmpty k).data).order i).active ≠ 0 ∧
    ((view (c.acctOrEmpty k).data).order i).link ≠ NONE := by
  obtain ⟨ok2, same2, book3, -, isBook2, head2, first⟩ := placed
  have old3 : linkCall.book.old = placeCall.book.new := book3
  have slot : linkCall.req.slot.toNat = 1 := by
    change (Request.readBytes linkData).slot.toNat = 1; decide +kernel
  have link : linkCall.req.link = 0 := by
    change (Request.readBytes linkData).link = 0; decide +kernel
  have first_ : (view linkCall.book.old.data).order 0 = Place.order placeCall.req := by rw [old3, first]
  have allowed : linkCall.Allowed := by
    refine ⟨rfl, by change [book, owner].Nodup; decide, by change 54 ≤ linkData.size; decide,
      ⟨?_, ?_, old3 ▸ isBook2, ?_⟩, by rw [slot]; decide, ?_, ?_⟩
    · change owner ∈ [owner]; decide
    · change metaIsWritable [⟨book, true⟩, ⟨owner, false⟩] book = true; decide
    · rw [old3, head2]; exact initialized.2.2.2.2.1
    · change GoodParams (Request.readBytes linkData); unfold GoodParams; decide +kernel
    · intro _
      have zero : linkCall.req.link.toNat = 0 := by rw [link]; rfl
      rw [zero, slot, first_]
      refine ⟨by decide, by decide, (show (1 : UInt8) ≠ 0 by decide), ?_, Or.inl ?_⟩
      · change (Request.readBytes placeData).market = (Request.readBytes linkData).market; decide +kernel
      · change (Request.readBytes placeData).link = NONE; decide +kernel
  have ok3 : linkCall.ok := works.2.2.2.1 _ allowed
  obtain ⟨effect3, data3, only3⟩ := effects.2.1 _ ok3
  obtain ⟨-, book4⟩ := same_after linkCall ok3 linkCall.book rfl rfl rfl data3 only3
  obtain ⟨marker3, _, _, orders3⟩ := effect3
  have reached : Reached entry dep linkCall.committed :=
    ⟨rfl, by decide, chain systemProgId, _, fresh,
      .entry assigned (.entry (stepped initCall rfl init_ok) (.entry (stepped placeCall rfl ok2)
        (.entry (stepped linkCall rfl ok3) (.nil _))))⟩
  have isBook3 : IsBook linkCall.book.new pid := by
    obtain ⟨live, eq, size⟩ := data3
    have before : IsBook linkCall.book.old pid := old3 ▸ isBook2
    refine ⟨?_, ?_, ?_, marker3.trans before.2.2.2⟩
    · rw [eq]; exact live
    · rw [eq]; exact before.2.1
    · rw [size]; exact before.2.2.1
  have second : (view linkCall.book.new.data).order 1 = Place.order linkCall.req := by
    rw [orders3 1 (by decide)]
    have other : linkCall.req.link ≠ NONE := by rw [link]; decide
    have zero : linkCall.req.link.toNat = 0 := by rw [link]; rfl
    rw [ite_eq_right other]
    simp only [zero, slot, Audit.set, ite_eq_right (show (1 : Nat) ≠ 0 by decide), ite_true]
  refine ⟨dep, linkCall.committed, book, 1, reached, ?_, by decide, ?_, ?_⟩
  · rw [book4]; exact isBook3
  · rw [book4, second]; exact (show (1 : UInt8) ≠ 0 by decide)
  · rw [book4, second]
    change linkCall.req.link ≠ NONE
    rw [link]; decide

/-- A fill that gets a size, on the history. -/
theorem filledOnce : ∃ (d : Fill) (slot : Nat → Nat), Reached entry dep d.c ∧ Stepped dep d ∧ d.pid = dep.progId ∧
    (∀ o ∈ d.offers, o.band ≤ BPS_DEN) ∧ d.Allowed ∧ d.ok ∧ d.book.key = book ∧ IsBook d.book.old pid ∧
    (view d.book.old.data).head.owner = owner ∧ Attributes d slot ∧
    0 < d.count ∧ 0 < ((view d.book.new.data).quote 0).qty := by
  obtain ⟨same1, book1, others1, marker1, head1o, head1p, head1d, isBook1⟩ := initialized
  obtain ⟨ok2, same2, book3, others2, isBook2, head2, first2⟩ := placed
  -- `FillOrders`
  let fillCall : Fill :=
    { c := placeCall.committed, pid := pid, sg := [], ix := fillData,
      metas := [⟨book, true⟩, ⟨instructionsAccount, false⟩, ⟨portfolio, false⟩], cpi := defaultCpiHandler,
      linked := [], returns := fun _ _ => none, enough := Nat.le_refl 3
      fits := bounds_same same2 (bounds_same same1 (bounds_of (by decide) (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl <;> decide +kernel) (by decide +kernel)))
      opcode := by decide
      policy := defaultCpiHandler_satisfies_cpiPolicyNested _
      unlinked := unlinked_nil }
  have old3 : fillCall.book.old = placeCall.book.new := book3
  have book4 : IsBook fillCall.book.old pid := old3 ▸ isBook2
  have head3 : (view fillCall.book.old.data).head = (view initCall.book.new.data).head := by rw [old3, head2]
  have others : ∀ k, k ≠ book → fillCall.c.acctOrEmpty k = (chain pid).acctOrEmpty k := others2
  have pfl : fillCall.portfolio.old = portfolioAcct := others portfolio (by decide)
  have sys : fillCall.sysvar.old = sysvarAcct := others instructionsAccount (by decide)
  have band : ∀ o ∈ fillCall.offers, o.band ≤ BPS_DEN := by
    change ∀ o ∈ [Offer.readBytesAt fillData 32], o.band ≤ BPS_DEN
    intro o ho
    rw [List.mem_singleton.1 ho]
    decide +kernel
  have first : (view fillCall.book.old.data).order 0 = Place.order placeCall.req := by rw [old3, first2]
  have allowed3 : fillCall.Allowed := by
    refine ⟨rfl, by change [book, instructionsAccount, portfolio].Nodup; decide,
      by change 80 ≤ fillData.size; decide, by change 32 + 1 * 48 ≤ fillData.size; decide,
      by change 1 ≤ 1; decide, by change 1 ≤ 8; decide, ?_, book4, ?_, ?_⟩
    · change metaIsWritable [⟨book, true⟩, ⟨instructionsAccount, false⟩, ⟨portfolio, false⟩] book = true; decide
    · have h : (view fillCall.book.old.data).head.owner = owner ∧
          (view fillCall.book.old.data).head.percolatorProg = percolator ∧
          (view fillCall.book.old.data).head.dex = dex := by
        rw [head3]
        exact ⟨head1o, head1p, head1d⟩
      unfold Fill.FromPercolator
      simp only [h.1, h.2.1, h.2.2, pfl, sys]
      refine ⟨⟨by decide +kernel, rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
        by decide +kernel, by change _ = book; decide +kernel, rfl, ?_⟩
      change CallerIs sysvarAcct.data percolator dex portfolio book
      unfold CallerIs
      decide +kernel
    · refine ⟨[⟨1000000, 300⟩], filled fillCall.now (view fillCall.book.old.data).order 0 300, ?_⟩
      change Answers fillCall.now _ [Offer.readBytesAt fillData 32] _ _
      refine ⟨_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, 0, by decide, ?_,
        fun k hk => absurd hk (Nat.not_lt_zero k), ?_, by decide, rfl⟩, rfl⟩
      · rw [first]
        change Eligible (byteArrayReadU64 fillData 16) (Place.order (Request.readBytes placeData))
          (Offer.readBytesAt fillData 32) 1000000
        unfold Eligible
        refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel), ?_,
          fun h => absurd (by decide +kernel) h, fun h => absurd (by decide +kernel) h,
          fun h => absurd (by decide +kernel) h, ?_, by decide +kernel, by decide +kernel,
          fun _ => by decide +kernel, fun h => absurd (by decide +kernel) h, ?_⟩
        · decide +kernel
        · unfold Price
          rw [ite_eq_left (by decide +kernel)]
          exact ⟨by decide +kernel, by decide +kernel⟩
        · exact fun h => absurd h (by decide +kernel)
      · rw [first]
        change (300 : UInt64) = min (Offer.readBytesAt fillData 32).maxQty
          (cap (Place.order (Request.readBytes placeData)))
        decide +kernel
  have reached : Reached entry dep fillCall.c :=
    ⟨rfl, by decide, chain systemProgId, _, fresh,
      .entry assigned (.entry (stepped initCall rfl init_ok) (.entry (stepped placeCall rfl ok2) (.nil _)))⟩
  have ok3 : fillCall.ok := fillWorks dep fillCall reached rfl band allowed3
  obtain ⟨slot, attributed⟩ := limitAndSize fillCall ok3
  have owns : (view fillCall.book.old.data).head.owner = owner := by rw [head3]; exact head1o
  exact ⟨fillCall, slot, reached, ⟨rfl, stepped fillCall rfl ok3⟩, rfl, band, allowed3, ok3, rfl, book4, owns,
    attributed, by change 0 < 1; decide, (attributed.1 0 (by change 0 < 1; decide)).2.2.1⟩

theorem someFill : Audit.SomeFill := by
  obtain ⟨d, _, reached, -, ours, band, allowed, ok, -, -, -, -, count, size⟩ := filledOnce
  exact ⟨dep, d, reached, ours, band, allowed, ok, 0, count, size⟩

/-- The premises of `NeverBeyondSize`, with a fill in the row that takes something from an order. -/
theorem filledRow : ∃ (dep : Deployment) (c c' : Chain) (k : Pubkey) (fills : List (Fill × (Nat → Nat))) (i : Nat),
    Reached entry dep c ∧ IsBook (c.acctOrEmpty k) dep.progId ∧
    FillRow dep (view (c.acctOrEmpty k).data).head.owner k c fills c' ∧ i < 8 ∧
    0 < (fills.map fun f => taken f.1 f.2 i).sum := by
  obtain ⟨d, slot, reached, step, -, -, -, -, key, isBook, owns, attributed, count, size⟩ := filledOnce
  have here : d.c.acctOrEmpty book = d.book.old := by rw [← key]; rfl
  refine ⟨dep, d.c, d.committed, book, [(d, slot)], slot 0, reached, ?_, ?_, (attributed.1 0 count).1, ?_⟩
  · rw [here]; exact isBook
  · rw [here, owns]
    exact ⟨⟨_, .nil _⟩, step, key, attributed, _, .nil _⟩
  · have listed : ((view d.book.new.data).quote 0).qty.toNat ∈
        ((List.range d.count).filter (slot · = slot 0)).map fun j => ((view d.book.new.data).quote j).qty.toNat :=
      List.mem_map.2 ⟨0, List.mem_filter.2 ⟨List.mem_range.2 count, by simp⟩, rfl⟩
    have : 0 < ((view d.book.new.data).quote 0).qty.toNat := UInt64.lt_iff_toNat_lt.1 size
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, taken]
    have part : ∀ (l : List Nat), ∀ x ∈ l, x ≤ l.sum := fun l => by
      induction l with
      | nil => exact fun _ h => nomatch h
      | cons a rest ih =>
        intro x h
        rw [List.sum_cons]
        rcases List.mem_cons.1 h with rfl | h
        · exact Nat.le_add_right ..
        · exact Nat.le_trans (ih x h) (Nat.le_add_left ..)
    exact Nat.lt_of_lt_of_le this (part _ _ listed)

end Percolator.LimitBook.Proofs.Example
