# Exceptional alphabets for non-overlapping codes

Status: open

## Target

Determine all pairs (q,n), q,n ≥ 2 for which S_n(q) > B_n(q) (Chee's second open problem, [Section IV](https://arxiv.org/abs/2611.28776)). The split bound B is the largest b(q-b)^(n-1). The threshold alone is known, including [Yoshida](https://doi.org/10.5281/zenodo.25095998), and the exceptional-set density is known on main.

## Central gap and route

For q up to n−2 and n ≥ 5 the strict inequality is already known (Lean, SubThresholdBands). For q ≥ n−1 try to characterize the entire optimum by the split and a transfer of an integer number of words at level two. This would give an efficient exact classification even at the unresolved band edges. The obstruction is controlling all later profile levels without losing more than integer rounding of the first two levels. Compare coefficients of the generating functions for the original profile and the two-level candidate.

## Status of evidence

Argument: the nested partition theorem encodes a profile by L and R satisfying (1-L)(1-R) = 1-qz mod z^n. This makes the change in the objective under moving a level accessible by a divided difference. The proposed two-level extremum is conjectural.
