# Sharp Geometric Rigidity of Fan's System $D_2^{(1)}(H)$ and Projective Conic Rigidity

This directory formalizes the sharp geometric rigidity of Fan's projected odd-characteristic MDS linear system $D_2^{(1)}(H)$ at the exact threshold $N = 6 = N_{\mathrm{Fan}} - 1$ (one point below Fan's zero-kernel theorem `gl:zero-kernel` in `arXiv:2610.03740v2`), together with the underlying coordinate-free projective conic rigidity theorem and the all-dimension ($d \ge 2$) Cremona linear vanishing law.

Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Mathematical summary

Let $K$ be any field with $(2 : K) \ne 0$ and let $v : \mathrm{Fin}\,6 \to K^3$ be a 6-arc in $\mathrm{PG}(2, K)$ (every triple of distinct vectors is linearly independent). Fan's homogeneous linear system $D_2^{(1)}(v)$ has unknowns $x_{\{i, j\}}$ on unordered pairs ($i < j$) and imposes, for every vertex $u \in \mathrm{Fin}\,6$ and every 2-matching $\{(a, b), (c, d)\}$ on four distinct vertices disjoint from $u$,
$$x_{\{a,c\}} \alpha_{\{a,c\}}(v_u) - x_{\{a,d\}} \alpha_{\{a,d\}}(v_u) - x_{\{b,c\}} \alpha_{\{b,c\}}(v_u) + x_{\{b,d\}} \alpha_{\{b,d\}}(v_u) = 0,$$
where $\alpha_{\{i,j\}}(v_u) = \det(v_u, v_{\min(i,j)}, v_{\max(i,j)})$.

1. **Coordinate-free Projective Conic Rigidity** (`sumInSpan_iff_liesOnConic` in `ProjectiveConicRigidity.lean`):
   Over any field $K$ with $(2 : K) \ne 0$, a 6-arc $w$ in $\mathrm{PG}(2, K)$ lies on a nonzero conic if and only if the projective sum-in-span system
   $$c_i + c_j \in \operatorname{span}_K\{w_i, w_j\} \qquad (i \ne j)$$
   admits a nontrivial solution (one not of the form $c_i \in K \cdot w_i$ for all $i$).

2. **All-Dimension Cremona Linear Vanishing Law** (`cremona_linear_vanishing_of_sumInSpan` in `ProjectiveConicRigidity.lean`):
   For any $d \ge 2$, the simplex-face sum-in-span relations on $e_0, \dots, e_d$ and a non-simplex point $x = (1, x_1, \dots, x_d)$ force the Cremona image $Y_m = x_m^{-1}$ to satisfy the 3-term linear equations
   $$(a_{k, 0} - a_{j, 0}) Y_0 + (a_{0, j} - a_{k, j}) Y_j - (a_{0, k} - a_{j, k}) Y_k = 0 \qquad (j \ne k \text{ nonzero}).$$

3. **Sharp Geometric Rigidity of $D_2^{(1)}(v)$ at $N = 6$** (`fanKernelD21_nonzero_implies_liesOnConic` in `FanKernelRigidity.lean`):
   Over any field $K$ with $(2 : K) \ne 0$, if a 6-arc $v$ in $\mathrm{PG}(2, K)$ has $\ker D_2^{(1)}(v) \ne \{0\}$, then $v$ lies on a nonzero conic. The proof reduces to a standard frame, decomposes each $u$-slice additively as $x_{i, j} \det(v_u, v_i, v_j) = b_{u, i} + b_{u, j}$, pushes forward along the explicit Gale dual $w$ to construct a nontrivial solution to $C_i + C_j \in \operatorname{span}_K\{w_i, w_j\}$, invokes projective conic rigidity, and uses the self-duality of the framed conic determinant (`framedConicDet a b c d = framedConicDet a c b d`).

4. **Complete Characteristic-3 Characterization** (`fanKernelD21_nonzero_iff_liesOnConic_char_three` and `fanKernelD21_nonzero_of_momentCurve_char_three` in `FanKernelRigidity.lean`):
   Over any field $K$ of characteristic $3$, a 6-arc $v$ in $\mathrm{PG}(2, K)$ satisfies
   $$\ker D_2^{(1)}(v) \ne \{0\} \iff v \text{ lies on a nonzero conic}.$$
   The converse is witnessed explicitly by the homogeneous Pullagurla kernel vector $X_{i, j} = 2 E_2(\mathrm{univ} \setminus \{i, j\}) / (u_j w_i - u_i w_j)$ on the projective conic parameterization $(w_i^2, u_i w_i, u_i^2)$, whose 4-term matching sum equals $6 (u_a w_b - u_b w_a)(u_c w_d - u_d w_c) u_u w_u (u_u w_k + u_k w_u)$ identically over $\mathbb{Z}$.

## File inventory

- `ProjectiveConicRigidity.lean`: `det3`, `IsArc6`, `QuadForm3`, `LiesOnConic`, `HasNontrivialSumInSpan`, projective invariance, standard framing (`exists_frame_transform`), `framedConicDet`, `sumInSpan_iff_liesOnConic`, and `cremona_linear_vanishing_of_sumInSpan`.
- `FanKernelRigidity.lean`: `InFanKernelD21`, exact equivalence with Fan's inherited-order system (`exists_nonzero_inFanKernelD21_iff_ordered`), projective invariance, 5-point additive decomposition (`exists_additive_of_matching_zero`), explicit Gale dual (`galeDualFramed`), `fanKernelD21_nonzero_implies_liesOnConic`, homogeneous Pullagurla kernel vector (`pullagurlaHomVec`), `fanKernelD21_nonzero_of_momentCurve_char_three`, and `fanKernelD21_nonzero_iff_liesOnConic_char_three`.
- `Main.lean`: package root re-exporting all four headline theorems.
- `Statement.lean`: extracted core vocabulary (`det3`, `IsArc6`, `QuadForm3`, `LiesOnConic`, `IsSkew6`, `fanEntry`, `InFanKernelD21`) and `Claim.fanSystemD21ConicRigidity`.
- `Solution.lean`: public proof `fanSystemD21ConicRigidity : Claim.fanSystemD21ConicRigidity`.

## Verification

```sh
lake build TruthMines.Results.FanSystemConicRigidity.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/FanSystemConicRigidity/*.lean
```
