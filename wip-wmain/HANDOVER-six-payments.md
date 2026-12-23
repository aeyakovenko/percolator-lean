# Hand-over: Core Ops 6, 8, 24, 9, 25, 21 (core-386-wmain 9d6229a8)

Compute units, LiteSVM 0.18.2, one successful call of 40,000 on built accounts (tool: cu-six/, built without --certify
from the same source; portfolio with no position). Deployed numbers from Percolator/Core/AUDIT.md (other fixtures).

| Op | new   | deployed |
|----|-------|----------|
| 6  | 1,914 | 1,755    |
| 8  | 1,917 | 1,765    |
| 24 | 1,918 | 1,778    |
| 9  | 2,030 | 1,860    |
| 25 | 2,031 | 1,873    |
| 21 | 2,035 | 1,872    |

Old sentences from new ones: OldFromNew.lean (compiles). Left over: (1) no new sentence says the mint account belongs
to SPL Token; (2) success needs exactly 7 accounts and lamports in both token accounts; (3) owner-who-is-delegate is
no longer excluded on a success (and Works does not promise it); (4) wrapped SOL only: token amounts assume
FundedTransfer, slightly more than the old `funded`.

To do at the switch: one line per op that Core.dispatch sends the opcode to the new entry, and the proof of that link,
so that the six Promises speak about Core.dispatch. The operations count as done only then.
