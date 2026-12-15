# Certificate Family: `twin-prime-parity-barrier`

This directory certifies `SymPoly36EnergyCert`, `SymPoly35EnergyCert`, and `SymPoly34EnergyCert` (`TruthMines/TwinPrimeParityBarrier/ContinuousTiltedSimplexFunctional.lean`) for the explicit 19-term coordinate-symmetric polynomial simplex trial functions `witnessPoly36Trial` ($k = 36$, $H_1 \le 162$), `witnessPoly35Trial` ($k = 35$, $H_1 \le 158$), and `witnessPoly34Trial` ($k = 34$, $H_1 \le 156$), together with their strictly positive continuous tilted two-square variational excess at Bombieri–Vinogradov and sub-scale-CRT rational exponents $X = Y = \rho_V = 249 / 1000$ ($X + Y = 498 / 1000 < 1 / 2$, $2(Y + \rho_V) = 996 / 1000 < 1$) and Pythagorean tilt $(u^*, w^*) = (4 / 5, 3 / 5)$ ($\rho = 15 / 17$, $\mathrm{tiltedGainFactor}(15/17) = 34 / 25$):

- $k = 36$: $I_{36}(\texttt{witnessPoly36Trial}) > 0$, $M_{36} = 36 J_0 / I_{36} > 343 / 100$, and $\texttt{continuousTiltedExcess} > (1727 / 100000) I_{36} > 0$ (whereas untitled $w = 0$ at $q_{\mathrm{untitled}} = 12 / 100$ is subcritical $< 0$).
- $k = 35$: $I_{35}(\texttt{witnessPoly35Trial}) > 0$, $M_{35} = 35 J_0 / I_{35} > 342 / 100$, and $\texttt{continuousTiltedExcess} > (1478 / 100000) I_{35} > 0$ (untitled $w = 0$ subcritical $< 0$).
- $k = 34$: $I_{34}(\texttt{witnessPoly34Trial}) > 0$, $M_{34} = 34 J_0 / I_{34} > 340 / 100$, and $\texttt{continuousTiltedExcess} > (980 / 100000) I_{34} > 0$ (untitled $w = 0$ subcritical $< 0$).

## Dual Zero-Float Exact Rational & BigInt Verifiers

1. **`verify_tilted_simplex.py`**: Pure Python standard-library exact `int` / `fractions.Fraction` verifier (zero floating-point operations, zero `assert` statements under `python3 -E -B -O`) evaluating Dirichlet simplex integrals via sorted exponent-multiset dynamic programming.
2. **`independent_tilted_simplex.cpp`**: Independent C++20 pure-integer `BigInt` (`base = 10^9`, zero floating-point operations) verifier evaluating Dirichlet simplex integrals via explicit recursive enumeration of all set partitions of $\{0, \dots, R - 1\}$ weighted by falling factorials $(m)_p$ and exact cleared denominator $M_{\mathrm{common}} = (8!)^2 \prod_{d=1}^{20} (k + d)$.
3. **Controls**: Closed-form $k = 2$ positive checks ($F(t_1, t_2) = (1 - t_1 - t_2) + (t_1^2 + t_2^2)$ with $I_2 = 41 / 180$, $2 J_0 = 97 / 315$) in both Python and C++, plus three negative checks rejecting untitled $w = 0$, overstated Rayleigh targets, and tampered witness coefficients.
