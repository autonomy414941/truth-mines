## Problem

Status: open

Zaremba's Conjecture (1971): existence of an absolute partial-quotient bound M (strong form M = 5; Hensley M = 4 outside {6, 54, 150}; Niederreiter M = 3 on powers of 5) for coprime continued fractions a/q = [0; a_1, ..., a_r] across denominators q >= 2.

## Prior Art Checked
- Upstream TruthMines/ZarembaHyperbinaryRadical (commit 6c8e9e713a): proves K(q) <= srad*(q) <= max(hrad(q)-1, 3) <= max(brad(q)-1, 3) <= rad(q)-1 via symmetric dyadic quadratic folding q -> z q^2, registering ZarembaStrongConjectureBoundFive, HensleyFourZarembaConjecture, and PowersOfFiveBoundThreeConjecture as open frontiers.
- Shulga (Bull. LMS 2024, arXiv:2310.09801): K(q) <= rad(q) - 1; K(2^a 3^b) <= 5.
- Niederreiter (Monatsh. Math. 1986): K(2^n) <= 3, K(3^n) <= 3, K(5^n) <= 4 (conjecturing K(5^n) <= 3).
- Dubno (Amer. Math. Monthly 2024, arXiv:2310.11279): K(12^n) <= 5, K(18^n) <= 5 via d = x^2 y folding.
- Hughes (Dec 2026, mathdiscoveries/zaremba-powers-of-7) and Correia (Dec 2026, zenodo.24867026): powers of 7 at bound 5 only for finite odd parts <= 45.
- Niedbala Giraudin (hexagon:2611.00715v1): refutes the C-independence step (Lemma 32 / Prop 35) in Shkredov (arXiv:2603.14116v2), which Zhang (arXiv:2605.02518v2) also invokes.

## Current Investigation
Running live prior-art checks and testing non-symmetric bilinear SL_2(Z) continuant identities and p-adic Hensel lifting beyond symmetric q -> z q^2 quadratic folding.
