---
status: active
summary: The binary block family lies on the orbit of 22. Decimal delay benchmarks and the limits of the alternating digit sum leave the 196 problem open.
---

# Lychrel numbers and the decimal 196 problem

## Verified obstructions

- The binary words formed by concatenating `10`, k ones, `01`, and k zeros for k ≥ 2 already occur at indices 4(k−1) in [OEIS A058042](https://oeis.org/A058042). The four-step recurrence therefore describes tails of one known nonpalindromic orbit. See Johns and Wiegold, [The Palindrome Problem in Base 2](https://www.jstor.org/stable/3620206).
- [OEIS A281506](https://oeis.org/A281506) records the 261-step delay of 1186060307891929990 and its 119-digit endpoint. [OEIS A340397](https://oeis.org/A340397) documents 289-step examples. For 196 itself, [Walker](https://www.fourmilab.ch/documents/threeyears/threeyears.html) reported 2,415,836 steps without a palindrome in 1990.
- Modulo 11, reversing decimal digits negates an even-length input and preserves an odd-length input since 10 is congruent to −1. The first step from 196 gives 887 and the next gives 1675. The following sum is 7436, divisible by 11. All subsequent sums retain residue zero, which also occurs for palindromes of both parities (11 and 121).

## Surviving leads

A proof excluding palindromes on the remaining orbit of 196 needs information beyond this residue. A digit-block recurrence would need to establish entry from 196, closure across carries and digit growth, and exclusion of palindromes at every intermediate step.
