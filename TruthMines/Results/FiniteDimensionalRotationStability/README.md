# Finite-dimensional stability of rotations: the quartic extension obstruction and its tensor powers

This directory formalizes, over Mathlib's `PiLp 4 (fun _ : Fin 3 => 𝕜)` (the space $\ell_4^3$) for every `RCLike` field `𝕜` (so both $\mathbb R$ and $\mathbb C$), the explicit quartic case of the even-exponent obstruction in `experiments/finite-dimensional-rotation-stability/README.md` (Theorem 3, "A pair of planes" and "A rational lower bound for the quartic example").

Put $c_j = \binom{5}{j}^{1/4}$ and define
$J_e(s,t) = (c_j(s+jt))_{j=0,2,4}$ and $J_o(s,t) = (c_j(s+jt))_{j=1,3,5}$ as linear maps $\mathbb F^2 \to \ell_4^3$.

`Claim.quarticPlaneIsometryExtensionObstruction` (in `Statement.lean`, proved by `quarticPlaneIsometryExtensionObstruction` in `Solution.lean`) states and proves:

1. `evenPlane_injective`, `oddPlane_injective`: both maps are injective.
2. `norm_oddPlane_eq_norm_evenPlane`: $\|J_o z\|_4 = \|J_e z\|_4$ for all $z \in \mathbb F^2$, so $u = J_o J_e^{-1}$ is a linear isometry between two planes of $\ell_4^3$. The proof is the vanishing fifth signed binomial difference of $|s+jt|^4$, which is a quartic polynomial in $j$, and it also holds for complex $s, t$.
3. `extension_opNorm_pow_four_ge`: every continuous linear $T : \ell_4^3 \to \ell_4^3$ with $T \circ J_e = J_o$ satisfies $\|T\|^4 \ge 68608/66929$. The proof follows the certificate in the source. It uses the test vectors $J_e(s,1) \pm \tfrac12 e_0$ for $s = -7, -3, -2, -1$ with weights $1, 25, 16, 10$, the tangent inequality $\|y+w\|^4 \ge y^4 + 4y^3\operatorname{Re} w$, and the cubic identity $\sum_s b_s (s+j)^3 = 30(j-1)(j-3)(j-5)$, which vanishes at the odd nodes.
4. `not_exists_contractive_extension`: consequently no contraction of $\ell_4^3$ extends $u$. In particular, no isometry of $\ell_4^3$ extends $u$.

`Claim.quarticTensorPowerExtensionGrowth` (in `Statement.lean`, proved by `quarticTensorPowerExtensionGrowth` in `Solution.lean` from `tensor_extension_opNorm_pow_four_ge` in `TensorPowers.lean`) is the tensor-power family. Identify $\ell_4^{3^h}$ with `PiLp 4` over the words `Fin h → Fin 3`, so that the elementary tensor of $f_1, \dots, f_h \in \ell_4^3$ is $w \mapsto \prod_l f_l(w_l)$. Every continuous linear $T$ on $\ell_4^{3^h}$ with $T(J_e z_1 \otimes \dots \otimes J_e z_h) = J_o z_1 \otimes \dots \otimes J_o z_h$ for all $z_l \in \mathbb F^2$ satisfies $\|T\|^4 \ge (68608/66929)^h$. So the least norm of an extension of $u^{\otimes h}$ grows like a positive power of the dimension $3^h$. The proof tensorizes the certificate directly and does not use Hahn–Banach. The test vectors are the tensor products of $J_e(s_l,1) + a_l e_0$ with product weights. The multilinear expansion over subsets of slots isolates the main term. Every other term contains $e_0$ in some slot, and the cubic identity in that slot cancels it after summing over the offsets.

## Not formalized here

- The exact multiplicativity $\lambda_k^h$ of the extension constant, and the fact that $u^{\otimes h}$ is an isometry on the span of the elementary tensors $J_e z_1 \otimes \dots \otimes J_e z_h$ (which follows slot by slot from item 2).
- Theorem 1, the orbit-defect estimate $d_{\rm BM}(X,\ell_2^n) \le (1-\delta_X^2)^{-1/2}$. It needs Haar averaging over the compact isometry group of a finite-dimensional normed space.
- Theorem 2 and its corollary for exponents off the even integers. They need Riesz–Thorin interpolation, which is not in Mathlib, and finite atomic Plotkin–Rudin equimeasurability.
- The $p = \infty$ shear extension. It needs extreme points of the dual ball of a subspace of $\ell_\infty^n$.

## Verification

```bash
lake build TruthMines.Results.FiniteDimensionalRotationStability.Solution
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/FiniteDimensionalRotationStability/*.lean
python3 -E -B -O experiments/finite-dimensional-rotation-stability/verify.py
```

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`.
