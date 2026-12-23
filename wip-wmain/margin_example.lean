/- Check of sentence 4's inequality on real bytes. Append to trade_promises_v9.lean and run with lake env lean. -/
namespace Percolator.Core.Audit.TradeText.Example
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.TradeText

def zeros (n : Nat) : List UInt8 := List.replicate n 0
/-- `data` with the bytes `v` written at `at_`. -/
def put (data : List UInt8) (at_ : Nat) (v : List UInt8) : List UInt8 := data.take at_ ++ v ++ data.drop (at_ + v.length)
def word (data : List UInt8) (at_ : Nat) (v : UInt64) : List UInt8 := put data at_ (u64ToLeBytes v)

def p : Pubkey := ⟨1, 0, 0, 0⟩
def k : Pubkey := ⟨2, 0, 0, 0⟩
/-- An active market at mark 100 with 10% initial margin, which owes 1000 and has the money. -/
def marketData : ByteArray :=
  let d := put (zeros Rec.Market.size.toNat) 4 [STATUS_ACTIVE]
  ⟨⟨word (word (word (word (word (word d 208 1000) 280 100000000) 320 10000000) 336 10000000) 360 1000000) 376 1000⟩⟩
/-- A portfolio with 10 contracts long, an unpaid gain of 1000, and `money` as cash. -/
def portfolioData (money : UInt64) : ByteArray :=
  let d := word (zeros Rec.Portfolio.accountSize.toNat) 104 money
  let d := put d 136 [1, SIDE_LONG]
  ⟨⟨word (word (put d 152 (pubkeyToBytes k)) 184 10000000) 200 1000⟩⟩
def chain (money : UInt64) : Chain :=
  { accts := fun key => if key = p then some { key := p, data := portfolioData money, lamports := 1, owner := p }
      else if key = k then some { key := k, data := marketData, lamports := 1, owner := p } else none
    keysConsistent := by
      intro key a h
      split at h
      · cases h; simp [*]
      · split at h
        · cases h; simp [*]
        · cases h }

def holds (money : UInt64) : Bool :=
  decide ((initialMargins (chain money) p : Int) ≤ cash (chain money) p + credit (chain money) p)

#eval (initialMargins (chain 0) p, credit (chain 0) p, cash (chain 99999000) p)
-- enough exactly, and one unit short
#guard holds 99999000
#guard !holds 99998999
end Percolator.Core.Audit.TradeText.Example
