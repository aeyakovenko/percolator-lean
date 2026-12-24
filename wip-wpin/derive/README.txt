OldAuditPages.lean: the sentences that left Core's CreateMarket, Resolve and Portfolio pages with main 5a123f64, with their old text, from the sentences that stay.
WithdrawBooked.lean: a trial, the page is unchanged. WithdrawCollateral 7 (TheMoneyIsThere) from 1, 4, 5, 6 and one clause that 4 would have to say too.
OldPayoutPages.lean: the whole old pages PotPayout (Ops 9, 25) and ClaimReward (Op 21), with their old text, from the one page PotPayout that main has since f47ef30a.
OldMoneyIsThere.lean: on a258b087. TheMoneyIsThere of Withdraw, PayIn, PotPayout, OwnerOps (2), CreateMarket, Resolve (2), old text, each only from the sentences that stay on its page. Audit passed (24 theorems). Replaces WithdrawBooked.lean.
OldKeepsSane.lean: on 87438493. The ten sentences KeepsSane/StaysSane of Cranks (3), Resolve (2), CreateMarket, InitDex, PayIn, PotPayout and Withdraw, old text, each only from Headline.KeepsSane (0b). Audit passed (11 theorems).
OldTokensArrive.lean: on d4994d42. TokensArrive of PayIn and PotPayout and WhatItDoes of TradeOp23, old text, each only from the sentences that stay on its page. Audit passed (3 theorems).
OldPortfolioMoney.lean: on 2534bbf1. MoneyIsThere (old 9) and HeaderStays (old 6) of Portfolio, old text, from the sentences that stay and Headline.KeepsSane. Audit passed (13 theorems).
OldTakeoverMoney.lean: on 31bce2fa. OnlyTheseAccounts (12) of Takeover, old text, from the sentences that stay and Headline.KeepsSane. Audit passed (2 theorems).
OldClearMoney.lean: on 44bdab28. ClosesOnePosition of ClearPosition, old text, from the new one and OnlyIf. Audit passed (9 theorems).
OldTradeMoney.lean: on 1716eb6e. MoneyIsThere (old 9) and the old NothingElseChanges with Sane (11) of Trade, for every successful call of Op 11 and Op 23, from the two pages and Headline.KeepsSane. Audit passed (28 theorems).
