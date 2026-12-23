import Percolator.Matchers.Impl.OracleAmmCreate

/-!
# Percolator.Matchers.Audit.OracleAmmParams

The limits on the quoting parameters a context is created with, about `paramsOk`.
-/

set_option autoImplicit false

namespace Percolator.Matchers.Audit.OracleAmmParams

open LeanSVM Percolator Percolator.OracleAmmMatcher Percolator.OracleAmmMatcher.Dsl

/-- The 16-bit parameters packed into the two words of `AmmParams`. -/
def cross (p : AmmParams) : Nat := p.packed.toNat % 65536
def toxic (p : AmmParams) : Nat := p.packed.toNat / 65536 % 65536
def basis (p : AmmParams) : Nat := p.packed.toNat / 4294967296 % 65536
def quad (p : AmmParams) : Nat := p.packed.toNat / 281474976710656
def vol (p : AmmParams) : Nat := p.volDecay.toNat % 65536

/-- **Accepted parameters are inside these limits.** In bps unless said otherwise. -/
structure Within (p : AmmParams) : Prop where
  base      : 1 ≤ p.base.toNat ∧ p.base.toNat ≤ 10000
  reduce    : p.reduce.toNat ≤ p.base.toNat
  crossBase : cross p ≤ p.base.toNat
  skew      : p.skew.toNat ≤ 10000 ∧ p.skew.toNat + cross p ≤ p.base.toNat + p.reduce.toNat
  impact    : p.impact.toNat ≤ 10000 ∧ quad p ≤ 10000
  surcharge : toxic p ≤ 10000 ∧ basis p ≤ 50000 ∧ vol p ≤ 50000
  confMult  : 10000 ≤ p.confMult.toNat ∧ p.confMult.toNat ≤ 50000
  maxUtil   : 1 ≤ p.maxUtil.toNat ∧ p.maxUtil.toNat ≤ 20000
  cooldown  : p.cooldown ≤ MAX_AMM_COOLDOWN

def ParamsPromise : Prop := ∀ p, paramsOk p = true → Within p

end Percolator.Matchers.Audit.OracleAmmParams
