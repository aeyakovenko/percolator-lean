import Percolator.Spec
import Percolator.Verify.KeeperCadenceBridge

namespace Percolator.Program

private def deriveAdlU64 (oi : U64) (r : U64) : U64 :=
  if oi == 0 then 0 else (oi * ADL_ONE) / r

private def postAdlRawAddU64 (qty : U64) (r : U64) (oi : U64) : U64 :=
  if oi == 0 then 0 else qty * r / oi

private def legEffectiveQty (rawB : U64) (adl' : U64) : U64 :=
  if adl' == 0 then 0 else (rawB * adl') / ADL_ONE

private def syncLegMargins (leg : Leg) (rawAdd : U64) : Leg :=
  let adl' := deriveAdlU64 leg.oi leg.r
  let eff := legEffectiveQty rawAdd adl'
  { leg with cachedMm := eff, cachedIm := eff, lockedMm := eff }

private def handleLiquidate (op : Op) (state : State) : State :=
  match op with
  | Op.Liquidate _ =>
    let leg := state.legs[op.legId]
    let remOi := leg.oi - op.qty
    let adlShort := deriveAdlU64 remOi leg.r
    if adlShort == 0 then
      { state with legs := state.legs.insert op.legId { leg with oi := 0 } }
    else
      state
  | _ => state

end Percolator.Program
