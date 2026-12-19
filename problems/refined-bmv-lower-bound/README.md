Status: open

# Refined BMV lower bound (Open Quantum Problems 40, Hägele)

## Problem
For positive definite A = e^H, B = e^K and integers n, m >= 0, let A_{n,m}(A,B) be the average of tr W over all binom(n+m,n) words W with n letters A and m letters B. Conjecture (lower half of OQP 40):

  A_{n,m}(e^H, e^K) >= tr exp(nH + mK).

For n = m = 1 this is Golden–Thompson. The upper half, tr(A^n B^m) >= A_{n,m}, is false (Cha–Lee, arXiv:2603.19927; 3x3, n = m = 5).

## Literature (checked 2026-12-19)
- Hägele, arXiv:2611.00129 (Oct 2026): L_{n,m} holds for min(n,m) <= 2 in every dimension, for d <= 2 with all n, m, and for d = 3 with n+m <= 7. The method goes through the intermediate inequality E_{n,m}: A_{n,m}(A,B) >= tr (A^{n/m} B)^m, followed by Araki–Lieb–Thirring. Remark (iii) there: (3,3) and (4,3) are open for d >= 4.
- OQP page and formal-conjectures (OpenQuantumProblems/40) list the lower bound as open.

## Work in progress (w-5, 2026-12-19)
See below; claimed for this turn.
