# Recovering words from the gapped deck

Status: solved

## External question

[Golm, Nahvi, Gabrys and Milenkovic](https://arxiv.org/abs/2201.12671), Sections I–II, ask about collisions of binary words under the deck of all subsequences up to length k with no adjacent positions. Their constructions give upper bounds on collision lengths. Seek a quadratic lower bound for nondegenerate collisions. Length two is exceptional since 01 and 10 cannot be told apart by any such deck.

## Result

Lean. [Ready PR #709](https://github.com/tomato414941/truth-mines/pull/709) proves that for n,k ≥ 3 every collision requires n > 2k−1 + k²/(4√2). The theorem gapped_deck_reconstruction uses the equivalent contrapositive 32·max(n+1−2k,0)² ≤ k⁴. The input is equality of multisets graded by card length with one occurrence per embedding. The theorem covers the full range where length k is attainable. The exact minimum beyond the exceptional length two remains undetermined.

## Argument and change of strategy

Lean. Moving the distinguished position across a card preserves the sum of any test on the selected word. Its coordinate readings give products of truncated binomials. For N=n−1 the bit differences obey d₀+d_N=0 and n d₀=d_{N−1}−d₁, forcing both endpoints to agree. Raising the moment degree with one successor at a time also identifies the next boundary correction. The result is agreement at the first and last k−1 positions and annihilation of all polynomials of degree below k.

Lean. Replaced the proposed fourth power of the second-kind polynomial by the square of the first-kind divided difference (T_{m+1}(z)−1)/(z−1) with m=⌊(k−1)/2⌋. This gives a peak at only one end. On the available width L=N−2(k−1), the first discrepancy contributes (m+1)⁴ in absolute value and the tail contributes strictly less than 2L² by telescoping. This gives the quadratic bound without a logarithmic loss.

Computation. All 11 modules built, passed compiled verification with standard axioms only, and passed static checks. Initial prior-art queries were partly rate limited. The final search completed. Argument from reading [Rigo, Stipulanti and Whiteland](https://orbi.uliege.be/handle/2268/302524) and the original paper found constructions and special sequence results, no comparable general lower bound.
