import Percolator.EwmaOracle
import Percolator.Oracles.Audit.EwmaCrank
import Percolator.Oracles.Audit.EwmaCrankProgram
import Percolator.Oracles.Audit.EwmaSettle
import Percolator.Oracles.Audit.EwmaLatch
import Percolator.Oracles.Audit.EwmaInit

/-!
# Percolator.Oracles.Audit.EwmaOracle

What the `EwmaOracle` program promises, under `AgaveTxBounds`. Examples that the premises hold are in
`Proofs/EwmaCrankExample` and `Proofs/EwmaExample`.
- Op 0 (`Init`): `EwmaInit`.
- Op 1 (`Crank`, `[1, kind]`): `EwmaCrankProgram` (what one crank did) and `EwmaCrank` (the price).
- Op 2 (`TriggerSettle`, `[2, kind]`): `EwmaSettle`.
- A settle price is final: `EwmaLatch`.
- Unknown (`op ≥ 3`) or empty opcodes are refused before any call (here).

## Named Trust Assumptions
- **`ClockSysvar`:** Runtime Clock sysvar supplies `c.slot` and `unixTimestamp`.
- **`CoreOracleCpi`:** Op 1 invokes `UpdateOracle` via PDA `["ewma", cfg, bump]`.
-/
namespace Percolator.Oracles.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open Percolator Percolator.OracleAdapter Percolator.EwmaOracle

abbrev runEwma (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Chain :=
  executeChainTxn c pid Percolator.EwmaOracle.dispatch ms sg ix

abbrev ewmaOk (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) : Bool :=
  Contract.succeeded (Percolator.EwmaOracle.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid))

abbrev ewmaDispatchWith (c : Chain) (pid : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (cpiH : VerifyCpiHandler) : SvmStep Unit :=
  Percolator.EwmaOracle.dispatch ACC_MEM_LO
    { serializeTx c ms sg ix pid with cpiHandler := cpiH }

/-- **Unknown instructions are refused.** Empty instruction data or any opcode `≥ 3`
    fails pre-CPI with zero account state change. -/
def EwmaUnknownOpRejects : Prop :=
  ∀ (c : Chain) (pid : Pubkey) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (cpiH : VerifyCpiHandler),
    AgaveTxBounds c ms sg ix →
    (ix.size = 0 ∨ 3 ≤ byteArrayRead ix 0) →
    (∃ e t, ewmaDispatchWith c pid ms sg ix cpiH = .err e t ∧ t.cpiTrace = []) ∧
    ewmaOk c pid ms sg ix = false ∧
    (runEwma c pid ms sg ix).accts = c.accts

/-- Everything the `EwmaOracle` pages say. -/
@[irreducible] def EwmaOraclePromises : Prop :=
  EwmaInit.InitPromises ∧
  EwmaCrankProgram.CrankProgram ∧
  EwmaCrank.CrankPromises ∧
  EwmaSettle.SettlePromises ∧
  EwmaLatch.SettlePriceIsFinal ∧ EwmaLatch.SettingsFixed ∧
  EwmaUnknownOpRejects

end Percolator.Oracles.Audit
