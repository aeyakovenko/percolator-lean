# #398: a broke trader's claims pay first (design only)

**Recommendation: do not build it now.** With a second portfolio for the risk, or for the claim, the rule is avoided with no trick at all. It only catches traders who keep both in one. That case is real (the gain held off their takeover), but it costs new portfolio fields, a lean-svm change and most money promises. Instead add to the warning: "with two accounts no design stops this". If built, build (a).

| Where to keep the claim of M | New bytes | |
|---|---|---|
| (a) Note "owes M: x" on the place that the closing empties | 16 per place | Simplest that works; other markets untouched |
| (b) Field in the market records | 8+ | M knows how much, not from whom |
| (c) M owns a claim portfolio in N | an account per market, two new calls | Moving an open claim hurts N; junk claims can fill its 8 places |

**The catch.** A gain on an open position is not a fixed claim. If N turns against Tom before it pays, the gain is used up. Freezing 70 for M would make Tom's lock, then N's buffer, pay instead. So M gets **the first of what N pays**, not a sure 70.

**How (a) works**
- Order: losses of now, then notes (older market first), then locks, then free money. Any market's payment counts.
- A note is never more than the unpaid gains left.
- M winds down as today and never waits. The note ends when M is resolved, so M can be closed as today.
- The place stays taken while noted, and the portfolio cannot be closed.
- M's buffer advances what it does today. Winners in M are never worse off; with an empty buffer they gain only if N pays before M resolves.

**Still open:** the second account, and moving an open claim to it by opposite positions in N. **Closed:** clearing dead positions, takeover (neither makes a loss), an old price in N, and a resolved N (if Op 17 holds M's share back).

**The promise**
> When your position is closed as broke, what it could not pay is noted against your unpaid gains elsewhere. What those markets pay you goes to that market first, and its buffer gets its advance back. They owe exactly what they owed before.
>
> WARNING: a later loss there can use the gain up. A trader with two accounts is not affected. A noted gain counts in full against a takeover until it is paid, then only the rest does.

**Lean** (`design398.lean`, compiles, guards on 70/100/30). **Hole left:** a trade that pays Tom and erases the note passes. The trade's own money sentence must say "less the dues"; I did not write it.

**Changes:** Portfolio 3, 4, 8, 9, 11, 13, 15, 16; `Sane`; `ClaimCall`; ClearPosition 2; trade money; Headline 1d, 4a and "pays no loss"; Exit; Never 5.

**Work:** about 150-250 Core lines (of 4,038). The walk must pass a closed M, and paying notes likely needs more walk state: lean-svm. `Rec.Leg` is in 109 proof files. Much larger than #440's two market fields (61 files); no basis for a duration. CU not measured.

**Cheaper:** cancel claims of closed positions up to the missing amount. No new bytes, closing only. M gets nothing; Tom no longer keeps all 100.

**Yours to decide**
1. Build at all?
2. "The first of what N pays" instead of a sure 70?
3. Should a note instead follow Tom's future gains, after the old one is used up?
4. Note ends when M is resolved, Tom keeping the rest: acceptable?
5. Stop noted gains counting as credit for opening (I say yes)? Takeover stays as it is.
