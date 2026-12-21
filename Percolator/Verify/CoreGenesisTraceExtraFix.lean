import Percolator.Verify.TypedChainComposition
import Percolator.Core.Abi.Fixtures

/-!
# Frozen PDA Fixtures for `CoreGenesisTraceExtraWitness` (`percolator-lean#229`)

Isolates the two 256-bump SHA-256 `decide +kernel` PDA uniqueness proofs (`twmTrackedWorld` and
`t22TrackedWorld`) in a small frozen fixture leaf so downstream trace-witness files compile in
seconds without re-running SHA-256 kernel evaluation.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceExtraFix

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Core.Abi
open Percolator.Verify.TypedChainComposition

/-! ## 1. Tracked Classic-SPL `TypedWorld` for Op 23 (`TradeWithMatcher`) Witness -/

private abbrev twmProgId : Pubkey := ⟨1, 0, 0, 0⟩

def twmTrackedDexKey : Pubkey := ⟨100, 0, 0, 0⟩
def twmTrackedVaultKey : Pubkey :=
  ⟨6873592846414701808, 11444679756400395781, 18429931388099630124, 7006415804708179368⟩
def twmVaultSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT twmTrackedDexKey bump

private theorem twmVault_valid :
    pdaDerive (twmVaultSeeds 254) (pubkeyToBytes twmProgId) = pubkeyToBytes twmTrackedVaultKey ∧
    ConcreteIsOffCurvePda twmTrackedVaultKey :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def twmBumpCheck (bump : UInt8) : Bool :=
  bump == 254 ||
    LeanSVM.Verify.createProgramAddress (twmVaultSeeds bump) twmProgId != twmTrackedVaultKey

private theorem twmBumps_checked :
    (List.range 256).all (fun n => twmBumpCheck (UInt8.ofNat n)) = true := by
  decide +kernel

def twmTrackedWorld : TypedWorld where
  progId := twmProgId
  dexKey := twmTrackedDexKey
  vaultKey := twmTrackedVaultKey
  vaultBump := 254
  allowedSigners := fun k => k ≠ twmTrackedVaultKey
  allowedInboundPdas := fun k => k ≠ twmTrackedVaultKey
  hVaultOff := twmVault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := twmVault_valid.1
  vaultSeedDomain := fun seeds => ∃ bump, seeds = twmVaultSeeds bump
  hVaultInDomain := ⟨254, rfl⟩
  hVaultUnique := by
    rintro _ ⟨bump, rfl⟩ hDer
    have checked := List.all_eq_true.mp twmBumps_checked bump.toNat
      (List.mem_range.mpr bump.toNat_lt)
    have hKey : LeanSVM.Verify.createProgramAddress (twmVaultSeeds bump) twmProgId =
        twmTrackedVaultKey := by
      unfold LeanSVM.Verify.createProgramAddress
      rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
    exact congrArg twmVaultSeeds (by simpa [twmBumpCheck, hKey] using checked)
  hProgNe2022 := by decide

/-! ## 2. Tracked Classic-SPL `TypedWorld` for Token-2022 Step Witness -/

def t22TrackedDexKey : Pubkey := ⟨201, 0, 0, 0⟩
def t22TrackedVaultKey : Pubkey :=
  ⟨17878054390284113073, 11110165075604652537, 10187885817211429871, 5707845699770272641⟩
def t22VaultSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT t22TrackedDexKey bump
def t22AltSeeds (bump : UInt8) : List UInt8 :=
  pda3SeedsBytes TAG_DEX_VAULT abiDexKey bump

private theorem t22Vault_valid :
    pdaDerive (t22VaultSeeds 254) (pubkeyToBytes abiVaultPid) = pubkeyToBytes t22TrackedVaultKey ∧
    ConcreteIsOffCurvePda t22TrackedVaultKey :=
  createProgramAddress_isValidPda _ _ _ (by decide) (by decide)

private def t22BumpCheck (bump : UInt8) : Bool :=
  (bump == 254 ||
    LeanSVM.Verify.createProgramAddress (t22VaultSeeds bump) abiVaultPid != t22TrackedVaultKey) &&
  (LeanSVM.Verify.createProgramAddress (t22AltSeeds bump) abiVaultPid != t22TrackedVaultKey)

private theorem t22Bumps_checked :
    (List.range 256).all (fun n => t22BumpCheck (UInt8.ofNat n)) = true := by
  decide +kernel

def t22TrackedWorld : TypedWorld where
  progId := abiVaultPid
  dexKey := t22TrackedDexKey
  vaultKey := t22TrackedVaultKey
  vaultBump := 254
  allowedSigners := fun k => k ≠ t22TrackedVaultKey
  allowedInboundPdas := fun k => k ≠ t22TrackedVaultKey
  hVaultOff := t22Vault_valid.2
  hVaultNotInbound := fun h => h rfl
  hVaultDerived := t22Vault_valid.1
  vaultSeedDomain := fun seeds =>
    (∃ bump, seeds = t22VaultSeeds bump) ∨ (∃ bump, seeds = t22AltSeeds bump)
  hVaultInDomain := Or.inl ⟨254, rfl⟩
  hVaultUnique := by
    rintro _ (⟨bump, rfl⟩ | ⟨bump, rfl⟩) hDer
    · have checked := (Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp t22Bumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt))
      have hKey : LeanSVM.Verify.createProgramAddress (t22VaultSeeds bump) abiVaultPid =
          t22TrackedVaultKey := by
        unfold LeanSVM.Verify.createProgramAddress
        rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
      exact congrArg t22VaultSeeds (by simpa [hKey] using checked.1)
    · have checked := (Bool.and_eq_true _ _).mp
        (List.all_eq_true.mp t22Bumps_checked bump.toNat (List.mem_range.mpr bump.toNat_lt))
      have hKey : LeanSVM.Verify.createProgramAddress (t22AltSeeds bump) abiVaultPid =
          t22TrackedVaultKey := by
        unfold LeanSVM.Verify.createProgramAddress
        rw [← pdaDerive_eq_createProgramAddressBytes, hDer, bytesToPubkey_pubkeyToBytes]
      exact absurd hKey (by simpa using checked.2)
  hProgNe2022 := by decide

end Percolator.Verify.CoreGenesisTraceExtraFix

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceExtraFix."
