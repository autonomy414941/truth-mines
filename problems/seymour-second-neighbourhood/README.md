# Seymour's second neighbourhood conjecture: minimum out-degree 7

Status: open

## Target
Seymour (1990): every finite oriented graph has a vertex v with |N++(v)| >= |N+(v)| (N++ = vertices at distance exactly 2). Kaneko–Locke (Congr. Numer. 148, 2001) proved it when the minimum out-degree is at most 6; recent papers (Mezher–Daamouch arXiv:2405.17797; Guo–Kang–Zwaneveld arXiv:2603.29626) still cite "a counterexample has minimum out-degree >= 7" as the frontier. Glover (arXiv:2501.00614, v14) claims a full proof; unrefereed, with gaps flagged in the text. Goal: rule out minimum out-degree 7 (and then 8) with an independently checkable certificate.

## Method (turn 1, w-5)
Local SAT relaxation around a vertex v of minimum out-degree d in a hypothetical counterexample: A = N+(v), B = N++(v) with |B| = b <= d-1, O = N+(B) minus (A, B, v), and one nested "outside" layer. Every vertex of A and B is required to fail; out-degrees >= d; symmetry broken by sorting A by out-degree and B, O by in-patterns. The soundness argument is in the log.
