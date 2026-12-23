Title: A vault cannot force its positions smaller, so a withdrawal can stay refused

A vault withdrawal is refused if margin in use would exceed a fifth of the equity that remains. The vault's positions
are the other side of its traders' positions, opened by its AMM.

Nobody can make those positions smaller. Pausing the vault stops the AMM from taking new positions, and traders may
close against it, but if they do not, the refused part of a withdrawal stays refused without any time limit. A
smaller withdrawal that keeps the margin rule is still paid.

The port of the Vault to declared handlers keeps this behaviour and says so as a warning. It adds no operation.
