# Percolator Reward: what is promised

A reward turns the quote fees that a market pays it into a sealed auction: bidders put a target token in during an
epoch, the tokens are burned, and each bidder gets their part of the fees. The program is `Percolator/Reward/Impl/`.
To audit it, read the files of `Percolator/Reward/Audit/`: the proofs in `Proofs/` are checked by Lean and need not
be read.

## One file per instruction

| File | Instruction | Says |
|---|---|---|
| `InitReward.lean` | 0, set up a reward | who can, what is checked and recorded, that it happens once |
| `StartEpoch.lean` | 1, open an epoch | when it works and when not, the one call to Core, where the fees go |
| `SubmitBid.lean` | 2, bid | when it works and when not, that exactly the bid moves and is counted |
| `SettleEpoch.lean` | 3, settle | anybody can, what bidders are owed, that the bids are burned, the next rate |
| `ClaimQuote.lean` | 4, claim | the bidder gets exactly their share, once |
| `ClaimArrives.lean` | 1 | the quote vault gets exactly the claim, if the Core is Percolator Core |

`Records.lean` has the three account layouts.

## Over any history (`History.lean`)

Any number of transactions, of this and other programs, from a chain on which the program owns nothing.

Without trusting any Core: a reward stays and its settings never change (1); the Core never gets the escrow (2);
receipts never add up to more than their epoch counted (3); open receipts are owed no more than the reward records
(4).

About money and exits, with the premises below: the quote vault covers all debts (5); the escrow holds the bids of a
running epoch (6); anybody can settle an epoch that is over (7); a bidder can always collect (8).

## What sentences 5 to 8 assume

- The reward names Percolator Core, and Core is deployed there. Whoever sets a reward up chooses the Core: read it
  before you bid.
- Every program that this one calls keeps SPL Token's rule: it takes no tokens without the signature that owns them.
  That includes that nobody freezes a token account. A quote mint like USDC has a freeze authority: a frozen vault
  cannot pay, and these sentences say nothing about that.
- Nobody outside the program signs for one of the program's addresses (`ProgramAddresses`).
- No other reward has this reward's authority (`OwnAuthority`). Two that do would be a SHA-256 collision.
- The reward program is not SPL Token and not the System program.

Sentences 7 and 8 also ask what the one call needs: the accounts are writable where the call writes, the token accounts
are not frozen, the bids to burn are in the balance and the supply, and the bidder's account can hold the receipt's
lamports within 64 bits.

These premises can hold together with a running epoch: `Proofs/HistoryWitness.lean` shows it. It takes that the
program's addresses do not include Core's vault, which only a SHA-256 collision would break.

## Risks that are not bugs

- A bid cannot be taken back, later bids lower what it gets, and a small bid can get nothing.
- Whoever issues the target token can print more of it.
- If the quote mint has a freeze authority, its issuer can stop all claims.
- Rounding leaves dust in the quote vault for good.
- A market that is closed and created again is a new market: the old reward takes nothing from it.

## Not covered

Bids by a delegate of the source, calls that another program makes for you, and what else is in your transaction.
