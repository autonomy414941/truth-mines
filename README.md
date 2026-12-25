# Executable Litmus & Regression Test Suite (`new-complexity-structures`)

Self-contained Python 3 + NumPy regression test suite implementing concrete counterexample circuits, tensors, and boundary conditions for **`LT-G1` through `LT-G70`** (plus asymptotic structure verifiers `THM-21.1`..`THM-36.3`, 136 executable test cases in total) on unrestricted Boolean circuits (`{AND, XOR, 1}`-DAGs and full-basis `B_2`-DAGs).

## Mandatory $\omega(N)$-Ceiling Research Policy

Primary candidate invariants $\Phi(F)$ and reduction hypotheses in `new-complexity-structures` must have a theoretical ceiling strictly open to **$\omega(N)$** ($\sup_F \Phi(F) = \omega(N + M)$ while $\sup_{|C| \le s} \Phi(C) = O(s^\alpha)$ with ceiling $> O(N)$, or self-reductions converting $\omega(N)$ multi-output/algebraic bounds into single-output $\omega(N)$ bounds). Techniques factored solely through $\mathrm{APD}_{\le 1}(F) \le N$ or $O(1)$-gate/hyperplane elimination are capped at $\Theta(N)$ and serve only as internal sub-components or calibration benchmarks.

## One-Command Execution (Any Host)

From any checkout with the `fork` remote (`autonomy414941/truth-mines`):

```bash
git fetch fork research/new-complexity-structures-litmus && git show FETCH_HEAD:litmus_suite.py | python3 - --all
```

Or directly over HTTPS without a local checkout:

```bash
curl -fsSL https://raw.githubusercontent.com/autonomy414941/truth-mines/research/new-complexity-structures-litmus/litmus_suite.py | python3 - --all
```

## Testing a New Candidate Lower-Bound Invariant

Write a Python module `my_invariant.py` defining:

```python
def candidate_lower_bound(circ) -> float:
    # circ is an XorAndCircuit (n inputs, s AND gates, m outputs; circ.truth_table() -> (2^n, m) uint8)
    ...
```

Then run:

```bash
python3 litmus_suite.py --eval-module my_invariant.py
```

The harness evaluates `candidate_lower_bound(circ)` against every low-complexity killer circuit in the suite (`LT-G1` carry-save `e_4` on 7 vars, `LT-G2` dense XOR hubs, `LT-G3` affine disperser, `LT-G4` barrel shifter, `LT-G5` cyclic translation, `LT-G6` Dickson quadratics, `LT-G7`/`G24` `(1,1)`-exact `MM_2`, `LT-G8` Hamming-ball collapse, `LT-G9` `EQ_4`, `LT-G10` `GF(16)` multiplier, `LT-G12` Gold APN, `LT-G13` `GF(16)` inversion, `LT-G16b`/`G33b` `[Tal26]` batch evaluation, `LT-G17` idempotence collapse, `LT-G19`/`G23` zero-`AND` linear/LFSR maps, `LT-G27` Obuchi 6-gate `Q`, `LT-G29` Baur–Strassen gradient gadget, `LT-G31` `3c+1` `<2,2,3>` scheme, `LT-G35` `81 > 64` spectral-$L_1$ pair, `LT-G37` dynamic quadratic mux, `LT-G39` `1,081,600 > 16^4` Fourier-sparsity pair, `LT-G41` `k_YY*=1` quadratic & Hadamard exponential Boolean Baur–Strassen breakdowns, `LT-G42` Bent*Bent `r_feed=2` quadratic translation dimension, Bent+`AND_N` fan-out reuse in `N-1` gates & unguarded MUX sponge, `LT-G43` single-top-gate `prank=6` sharpness & 7-gate `I_bad`-quotient `EQ` collapse, `LT-G44` zero-Karatsuba projective-isotropic ghost cancellation & exact `deg_y=1` quadratic-gradient surjection, `LT-G45` unbounded-depth zero-entanglement `y`-collision gradient collapse `C_wedge(grad_y F)<=s_0<s`, `LT-G46` `G_2(2)` Fano+quadratic cubic linear-barrier & coupled-parity direct-sum collapse, `LT-G47` Horner-entangled Class-III `O(s)`-vs-`Theta(s^2)` gradient & Maiorana–McFarland `APD_{<=1}=n << C_wedge` separation, `LT-G48` exact degree-3 Obuchi wrapper `R_{Lambda^3}=Omega(s^{log_12 16})`, `LT-G49` 7-`AND` `e_4(x_1..x_10)` simultaneous-coset 1-hyperplane `7 > 6` separation above all affine-subspace Walsh `2`-adic bounds, `LT-G50` 8-`AND` depth-2 Karatsuba-syzygy pure cubic escaping depth-1 linear-wedge ideal `I(w_1..w_6)`, `LT-G51` 4-`AND` depth-4 pure-`x`-idempotence `k_YY=0` circuit for `F_triangle` (`C_wedge = C_wedge^(k_YY=0) = 4`), `LT-G52` Frobenius-linearized `GF(2^3)` Obukhov & `M_2(F_2)`-commutative-subalgebra `Tr((X_1 Y)(Y X_2))` exact deg-3 circuits with `R_{Lambda^3} <= s`, `LT-G53` Karatsuba-`K_m` triangle-escape pure-cubic family escaping `I(w_1..w_{s_1})` in `C(m,3) = Theta(s_1^{3/2})` dimensions while satisfying `R_{Lambda^3} <= 3 s_1`, `LT-G54` hybrid Horner + `y`-collision `deg_y=1` circuit blowing up single-regime compilers to `Omega(s^2)` while `THM-28.3` compiles in `<= 2 s` `AND`s, `LT-G55` all-basis-dense symplectic-isometry `ESYM_2` `AND`-depth-2 exact deg-3 circuit escaping `I(w_1..w_10)` & saturating `M_{3|3}(gamma_2)=100`, `LT-G56` indecomposable deep multilinear-`y` entangled `deg_y=1` circuit forcing `THM-28.3` to `Theta(s^2)` while `THM-29.3` compiles in `<= 2 s` `AND`s, `LT-G57` bipartite all-basis-dense symplectic `ESYM_2` `AND`-depth-2 exact deg-3 circuit with zero linear drift & direct-sum `(2,1)+(1,2)` split, `LT-G58` multi-gate diagonal-`y`-collision projective-collinear deep `deg_y=1` circuit (`k_YY^diag=3, J_diag=6`) compiled in `O(s)` by `THM-30.3`, `LT-G59` strict `AND`-depth-2 ternary-Dickson carry circuit for exact `e_4^{(12)}` in `s=12=N` `AND`s (`s<=N+O(log N)` as `N->inf`), `LT-G60` multi-stage chained non-collinear Symplectic-Arf `deg_y=1` circuit (`D_diag=2, k_YY^diag=8`, full Hadamard rank `4/4`) compiled in `10 < 18` `AND`s by `THM-31.3`, `LT-G61` non-symplectic singular multi-2-plane `P^1(F_2)` + star + collinear symmetric-operator `deg_y=1` circuit (`n=14, s=23`, full rank `5/5`) compiled in `<= 2r` `AND`s by `THM-32.1`, `LT-G62` dense-transformed twin-free `C_5`-pentagon exact-deg-3 (`Omega_4=0`) `AND`-depth-2 circuit (`N=10, s=14`) collapsing to `R_{Lambda^3}<=5` via `THM-32.2`, `LT-G63` all-`x`-symmetric `y`-depth-3 repeated-multiplier cubic-gradient `deg_y=1` circuit (`n=18, s=42`, full cubic rank `6/6`) compiled via zero-cross-term pivot projection in `THM-32.4`, `LT-G64` depth-5 Congruence-Sandwiched 4-stage semantic `E'` [Counterexample `D5`, `alpha_3=alpha_0`, all-8 `Up(K)` failure] + Singular-Lagrangian `deg_y=1` circuit [`n=12, s=18`, full rank `6/6`] compiled in `12 < 18` `AND`s by `THM-33.1`, `LT-G65` mixed Gallai-modular prime-blowup [`C_5` with true-twin `K_2` & false-twin `I_2`] exact-deg-3 [`Omega_4=0`] `AND`-depth-2 circuit [`N=14, s=24`] collapsing to `R_{Lambda^3} <= 8` via `THM-33.2`, `LT-G66` free-multiplier 8-stage repeated-multiplier scaling `deg_y=1` circuit [`n=9, s=12`] refuting `Conjecture 33.1d` on `2T`-unfolded resolvent while rescued on `3T` fixed-point & compiled in `O(s)` by `THM-34.1`, `LT-G67` single depth-2 `AND`-gate circuit `(x_0 x_1 ^ x_2 x_3) & (x_4 x_5 ^ x_6 x_7)` [`N=8, s=5`] saturating `C_{1,2}` on `Lambda^3(F_2^8)` to full rank `56/56` in `THM-34.3`, `LT-G68` distilled 11-gate 2-stage dynamic-`P^1(F_2)`-rotation scaling `deg_y=1` circuit [`n=10, s=17`] refuting affine kernel reps on fixed-point `M_{3T}` while compiled with 1 quadratic gate `q = x_0 & x_1` in `THM-35.1`, `LT-G69` non-block entangled `m=4` dynamic-rotation scaling `deg_y=1` circuit [`n=12, s=51, T=33, rho_H=18`] refuting fixed-point `M_{3T}` yet compiled in `4T = O(s)` `AND`s via 2-color Congruence-Coloring Probing in `THM-35.1`, `LT-G70` Simplex-clique shared dynamic-rotation `m=3` scaling `deg_y=1` circuit [`n=15, s=38, T=25, rho_H=13`] simultaneously forcing `chi_cong(W)=3` across all `168` `P in GL_3(F_2)` & refuting `M_{3T}` deg-1 while compiled in `<= 2T+1 = 51` `AND`s via 1 quadratic gate on `M_{2T}` in `THM-36.1`) and exits non-zero if `lb > circ.s` on any circuit.
