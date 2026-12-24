# Percolator Insurance Module (`Percolator.InsuranceModule`): audit guide

The program for pools that own a market's insurance or its loss buffer. Depositors hold shares. Nobody has a key to a
pool: the market names the pool's address as the one that may take the money out.

**Before you deposit:** `InitPool` accepts any program as Core. Read `percolatorProg` in the pool and check that it is
the Core you mean.

## What to read

| What | Where |
|---|---|
| The list of all promises, [`InsurancePromises`](./Audit/InsuranceAll.lean#L16) | [`Audit/InsuranceAll.lean`](./Audit/InsuranceAll.lean) |
| `InitPool` (op 0 insurance, op 7 buffer) | [`Audit/InsuranceInitPool.lean`](./Audit/InsuranceInitPool.lean) |
| `Deposit` (op 1) | [`Audit/InsuranceDeposit.lean`](./Audit/InsuranceDeposit.lean) |
| `Withdraw` (op 2 insurance, op 8 buffer) | [`Audit/InsuranceWithdraw.lean`](./Audit/InsuranceWithdraw.lean) |
| `CloseReceipt` (op 3) | [`Audit/InsuranceClose.lean`](./Audit/InsuranceClose.lean) |
| `RequestWithdraw` (op 4) | [`Audit/InsuranceRequest.lean`](./Audit/InsuranceRequest.lean) |
| `CancelWithdraw` (op 5) | [`Audit/InsuranceCancel.lean`](./Audit/InsuranceCancel.lean) |
| `Forfeit` (op 6) | [`Audit/InsuranceForfeit.lean`](./Audit/InsuranceForfeit.lean) |
| Since when shares earn, all operations | [`Audit/InsuranceEarning.lean`](./Audit/InsuranceEarning.lean) |
| Over any history: shares are covered, my receipt stays mine, a pool's rules stay | [`Audit/InsuranceHistory.lean`](./Audit/InsuranceHistory.lean) |
| The two records | [`Impl/Records.lean`](./Impl/Records.lean) |
| The handlers | [`Impl/`](./Impl) |
| Account layouts and instruction bytes as plain numbers | [`Abi/Insurance.lean`](./Abi/Insurance.lean) |

Each page says who may do what, exactly when the call succeeds, what changes, and that nothing else changes. Each ends
with examples that work, so no promise is empty. The proofs need no reading: Lean checks them.
[`insurance_promises`](./Proofs/InsuranceAll.lean#L10) proves the whole list.

A call that does not succeed changes nothing: Solana undoes it. An opcode that is not in the table is refused
(`certified_insuranceModule_unknown_opcode_rejects` in
[the leaf](../Verify/TypedCertifiedInsuranceModule.lean)).

```bash
lake build --wfail Percolator.Insurance.Abi.Insurance Percolator.Insurance.Proofs.InsuranceAll
```

- **Certified ELF:** `build/insurance_module.so` (`46,640` B, SHA-256 `9c4d01fa3585b64f334c6bffa59105fbedf78e4e9278c44e01e4fc8e405a7cdb`)

## Not proved

- That the real Core accepts every deposit and every payout that is allowed. The pages take its acceptance as a
  condition. When a withdrawal succeeds with the real Core, the money arrives and Core stays solvent
  ([`Withdraw.ThePayoutArrives`](./Audit/InsuranceWithdraw.lean#L194)).
- That a successful deposit moves exactly `amount` into the vault and raises the market's cash by it, with the real Core.
- What a share is worth over a whole history of transactions. One deposit and one withdrawal are proved
  ([`Deposit.OnlyRoundingIsLost`](./Audit/InsuranceDeposit.lean#L121),
  [`Withdraw.OthersDoNotLose`](./Audit/InsuranceWithdraw.lean#L161)).
- That over a whole history the total of a pool covers the shares of all its receipts, that the first 1000 shares stay
  locked, and that a receipt never changes when its owner did not sign.

## What you must know

1. **Lent insurance.** A market can lend insurance to winners. While it does, nobody can deposit into its insurance pool,
   and a withdrawal pays your part of the cash that is there, not of what is lent. It is repaid when losing portfolios
   are refreshed, which anybody can do.
2. **Losses.** A pool pays for losses that traders cannot. The proofs are about fair shares of what is there, not about
   keeping your deposit whole.
3. **First deposit.** It locks 1000 shares that belong to nobody, and one more for each unit of cash that was already
   there.
4. **SPL Token only.** Pools use the classic token program, no Token-2022.
5. **Trust.** The proofs are about the model of the Solana runtime in `LeanSVM` and the certified ELF. Validators, the
   network and whoever builds the transactions are outside.
