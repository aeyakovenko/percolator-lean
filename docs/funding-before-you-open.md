# Funding for the time before you opened (#461): a note, not a promise

Funding that is not yet charged is paid by whoever holds when a price update charges it. Today's program stays; the page
`Core/Audit/Funding.lean` says how much that can be.

The design we would build if the sentence "you pay funding only for the time you hold" is wanted:

- A position's index is noted as the market's index and the funding that is pending now, per side and times the side's
  factor. Funding is computed to the current slot whenever a position is read. It is never charged by a price update.
- A position then pays exactly from when it opens to when it closes. The sentences about trade, exit and takeover stay
  as they are. No leg needs a new field. Price updates get simpler: no share of the price step, no rest that is carried.
- The cost: funding builds up between two price updates and comes on top of the price step. So the sentences about what
  one step can cost (`Headline` 4d, 4h and 4i) need a funding term. A bound for that term needs one new market word, the
  time of the last price, and a margin condition at market creation that refuses some markets.
