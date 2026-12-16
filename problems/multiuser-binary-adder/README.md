# The zero-error binary adder with three or more users

Status: open

For h users sending binary words, all coordinatewise integer sums must be distinct across message tuples. Seek a strict gap between the supremum of log product sizes per coordinate and the vanishing-error entropy benchmark H(Bin(h,1/2)) for every h≥3. Background includes [Bross and Blake](https://doi.org/10.1109/18.651062) and [Balogh et al.](https://arxiv.org/abs/2312.11723).

## Approach

Argument to develop. Globally complementing any subset of the users preserves unique decoding by exchanging messages between two input tuples. In a random orientation the event of all bits being equal in a coordinate has probability q=2^(1−h). Mark those events in an exponential tilt. Conditional on the marks with orientations, users are independent. Compare the output entropy on the remaining coordinates against all orientations, using the relative entropy cost of the signed sum bias. Separately average the unconditioned log probability score over every orientation except the one used for marking. This gives a negative slope for the all-equal frequency and might combine with the positive slope of the conditional bound to force a gap.
