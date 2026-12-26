# Modular isomorphism varieties in characteristic two

This directory formalizes a self-contained, general-field resolution of Problem 5.6 of Diego García-Lucas and Leo Margolis, *On the Modular Isomorphism Problem for groups of nilpotency class 2 with cyclic center* (`arXiv:2306.06957`), together with the complete `GL_{2r}(F)` parity classification of the characteristic-2 polynomial varieties `V_F(g_{r,k}, h_r)` studied by Chih-Chiang Kao and Wei-Liang Sun, *Rational point counts arising in the modular isomorphism problem* (`arXiv:2611.38589`). Every theorem holds over every field `F` of characteristic `2` (finite, infinite, algebraic, transcendental, or imperfect) and every `r >= 1`, using only elementary linear algebra over `F`, Frobenius descent to `ZMod 2`, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source problem and scope

For a field `F` of characteristic `2`, an integer `r >= 1`, and an integer `k` with `0 <= k <= r`, define the quadratic and cubic forms on `Fin (2 * r) -> F` with coordinates `(x_1, y_1, ..., x_r, y_r)` by:

```text
evalHyperbolic x = sum_{i = 1}^{r} x_i * y_i
evalShifted k x  = sum_{i = 1}^{k} (x_i^2 + y_i^2) + evalHyperbolic x
evalElliptic x   = evalShifted 1 x = x_1^2 + y_1^2 + evalHyperbolic x
evalCubic x      = sum_{i = 1}^{r} x_i * y_i * (x_i + y_i)
```

Write `commonZeros q` for the common zero locus `{x | q x = 0 /\ evalCubic x = 0}` in `Fin (2 * r) -> F`. In `arXiv:2306.06957`, García-Lucas and Margolis reduced the Modular Isomorphism Problem for a family of nilpotency class-2 `2`-groups with cyclic center to the `GL_{2r}(F)`-equivalence of `commonZeros evalHyperbolic` and `commonZeros evalElliptic`, and posed Problem 5.6 asking whether these two varieties are linearly non-equivalent over every field `F` of characteristic `2` containing a root of `w^2 + w + 1 = 0` for all `r >= 2`.

In `arXiv:2611.38589`, Kao and Sun proved the finite-field case (Theorem A) by evaluating `|V_{F_q}(g_{r,k}, h_r)|` with character sums, which already suffices for the Modular Isomorphism Problem via the finite-field reduction of García-Lucas and del Río. In Remark 4.3 they also gave an explicit linear involution over finite fields (`parityStepEquiv` here), whose formula maps `V_F(g_{r,k}, h_r)` onto `V_F(g_{r,k+2}, h_r)` over any field `F` of characteristic `2`, while Problem 5.6 over arbitrary (for instance transcendental or imperfect) fields of characteristic `2` remained open.

The proof in this directory settles Problem 5.6 and the full `GL_{2r}(F)` parity classification over every field `F` of characteristic `2` and every `r >= 1`, without character sums, algebraic closure, or algebraic geometry.

## Proof method

The non-equivalence proof separates `commonZeros evalHyperbolic` from `commonZeros evalElliptic` by the existence of an `r`-dimensional `F`-linear subspace inside the variety.

1. The coordinate `r`-plane `hyperbolicSubspace F r = {v | forall i, v (Sum.inl i) = 0}` lies inside `variety (shiftedQuad 0)` over every field `F`.
2. Let `L` be any `r`-dimensional `F`-linear subspace contained in `variety (shiftedQuad k)` over a characteristic-2 field `F`. Polarizing `shiftedQuad k (u + v)` shows that `L` is isotropic for the standard symplectic form `sympForm`, so nondegeneracy (`finrank_sympOrth_add`) forces `sympOrth L = L`.
3. Polarizing `cubicForm (u + t • v)` shows that `L` is closed under coordinatewise squaring `coordSq` (`coordSq_mem_of_isotropic`). If `F` has an element `t` distinct from `0` and `1`, eliminating `sympForm (coordSq v) u` between `t = 1` and `t` yields `sympForm (coordSq u) v = 0` for all `v` in `L`, hence `coordSq u` lies in `sympOrth L = L`. If `F` has only `0` and `1`, then `coordSq u = u` directly.
4. Selecting a pivot coordinate set `J` of size `r` (`exists_pivot_proj_bijective`) produces a canonical basis of `L` whose coordinate vectors are fixed by `coordSq`, so every entry satisfies `c^2 = c` and lies in `{0, 1}`. Lifting this basis along the injective ring homomorphism `ZMod.castHom (dvd_refl 2) F` gives an `r`-dimensional `shiftedQuad k`-isotropic subspace over `ZMod 2` (`exists_zmod2_isotropic_subspace`).
5. Over `ZMod 2`, any quadratic form `shiftedQuad k` admitting an `r`-dimensional isotropic subspace has `2^(2 * r - 1) + 2^(r - 1)` zeros (`card_zmod2_shiftedQuad_zero_of_isotropic`). Direct induction on `r >= 1` shows that `shiftedQuad 1` has `2^(2 * r - 1) - 2^(r - 1)` zeros (`card_zmod2_ellipticQuad_zero`). Since `2^(r - 1) >= 1`, no `r`-dimensional subspace lies in `variety (shiftedQuad 1)`.
6. Combining this obstruction with Kao and Sun's explicit involution `parityStepEquiv` yields the complete `GL_{2r}(F)` parity classification for all `0 <= kLeft, kRight <= r` and `r >= 1`.

## Main results

Every theorem below depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

- `no_halfDim_subspace_in_elliptic_variety` (in `MainTheorems.lean`): over every field `F` of characteristic `2` and every `r >= 1`, `commonZeros evalElliptic` contains no `r`-dimensional `F`-linear subspace.
- `no_linearEquiv_modularIsomorphism_varieties` (in `MainTheorems.lean`): over every field `F` of characteristic `2` and every `r >= 1`, no `F`-linear automorphism of `Fin (2 * r) -> F` maps `commonZeros evalHyperbolic` onto `commonZeros evalElliptic`.
- `garciaLucas_margolis_problem_5_6` (in `MainTheorems.lean`): exact resolution of Problem 5.6 of `arXiv:2306.06957` for every field `F` of characteristic `2` containing a root of `w^2 + w + 1 = 0` and every `r >= 2`.
- `linearEquiv_shiftedVarieties_iff_parity` (in `MainTheorems.lean`): for every field `F` of characteristic `2`, every `r >= 1`, and all `kLeft, kRight <= r`, `commonZeros (evalShifted kLeft)` and `commonZeros (evalShifted kRight)` are `GL_{2r}(F)`-equivalent if and only if `kLeft % 2 = kRight % 2`.

## File inventory

- `Defs.lean`: defines `PairVec`, `coordEquiv`, the polynomial forms on `PairVec F r` and `Fin (2 * r) -> F`, transport lemmas between both representations, and Kao and Sun's linear involution `parityStepEquiv` with `exists_linearEquiv_of_parity_eq`.
- `FrobeniusDescent.lean`: proves characteristic-2 polarization of `shiftedQuad` and `cubicForm`, nondegeneracy of `sympForm`, closure under `coordSq`, pivot basis selection, descent to `ZMod 2`, exact `ZMod 2` zero counts, `not_exists_isotropic_subspace_ellipticQuad`, and `no_linearEquiv_hyperbolic_elliptic`.
- `MainTheorems.lean`: exports the four main theorems directly on `Fin (2 * r) -> F`.
- `Statement.lean` and `Solution.lean`: declare and prove all seven headline claims (four universe-polymorphic theorems and three `Type 0` wrappers). The unproved open follow-up definition `CharPPolynomialVarietyFiniteFieldLinearReduction` from the retired `Questions.lean` workflow is omitted from `Statement.lean` and retained below as prose.

## Open follow-up question (prose only; retired from Lean declarations)

- `CharPPolynomialVarietyFiniteFieldLinearReduction`: asks whether `GL_n(F)`-equivalence of the common zero sets of two finite sets of `ZMod p`-polynomials over an arbitrary field `F` of prime characteristic `p` always implies `GL_n(E)`-equivalence over some finite field `E` of characteristic `p`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.ModularIsomorphismVarieties.Solution
python3 -B tools/verify_lean.py --json TruthMines/Results/ModularIsomorphismVarieties/*.lean
```
