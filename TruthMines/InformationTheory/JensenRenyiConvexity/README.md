# Joint convexity of the Jensen–Rényi divergence (classical)

This directory formalizes the classical joint convexity classification and convexity-defect bounds
for the Jensen–Rényi divergence in Lean 4. It covers probability vectors on a finite alphabet `ι`
with `d = Fintype.card ι` symbols, natural logarithms, and the equal-weight entropy difference

$$J_\alpha(P,Q)=H_\alpha\left(\tfrac{P+Q}{2}\right)-\tfrac12\bigl(H_\alpha(P)+H_\alpha(Q)\bigr),\qquad H_\alpha(P)=\frac{\log\sum_i P_i^\alpha}{1-\alpha},$$

where `H_1` is the Shannon entropy (`Real.negMulLog`, so `0 log 0 = 0`).

## Results

With `L_b(m) = b⁻¹ log cosh((b/2) log m)` (`logCoshGap`):

- **Theorem 1, classical** (`jensenRenyi_convexOn_iff`). If `d ≥ 3` and `α > 0`, then `J_α` is jointly convex on pairs of probability vectors if and only if `α = 1`. At `α = 1` the proof writes `J_1` as a sum of relative entropies to the midpoint and uses joint convexity of `x log(x/y)`. For `α ≠ 1` it gives explicit three-symbol witnesses.
- **Refutation of Ben Hamza–Krim** (`exists_not_convexOn_jensenRenyi_fixed_left`, `exists_gt_jensenRenyi_point_masses`). For `0 < α < 1` and `d ≥ 3`, `q ↦ J_α(p, q)` is not convex for some fixed `p`. Some pair also has a larger value than every pair of point masses, refuting Propositions 1–2 of Ben Hamza and Krim (*EMMCVPR 2003*, `doi:10.1007/978-3-540-45063-4_10`) and He, Ben Hamza, and Krim (*IEEE Trans. Signal Process.* 51 (2003), `doi:10.1109/TSP.2003.810305`).
- **Theorem 2, classical** (`maxConvexityDefect_bounds_of_lt_one`, `maxJensenRenyi_bounds_of_lt_one`, `maxConvexityDefect_bounds_of_one_lt`). Let `d ≥ 2`. `D_α(d)` is the supremum of the joint-convexity defects of finite mixtures, and `M_α(d)` is the supremum of `J_α`.
  - For `0 < α < 1`: `L_{1-α}(d-1) ≤ D_α(d) ≤ log 2 + L_{1-α}(d)` and `log 2 + L_{1-α}(d-1) ≤ M_α(d) ≤ log 2 + L_{1-α}(d)`.
  - For `α > 1`: `L_{α-1}(⌊d/2⌋) ≤ D_α(d) ≤ ½ log d + α log 2/(α-1)`.
- **Asymptotics** (`exists_abs_maxConvexityDefect_sub_le`). For each fixed `α > 0` with `α ≠ 1`, `D_α(d) = ½ log d + O_α(1)`, uniformly over all alphabets with `d ≥ 2`.

`Statement.lean` and `Theorem.lean` declare and prove these results as
`jensenRenyiJointConvexityClassification_proved`, `benHamzaKrimConvexityRefuted_proved`,
`jensenRenyiConvexityDefectBounds_proved`, and `jensenRenyiConvexityDefectAsymptotics_proved`.

## Files

1. `Statement.lean`: probability vectors, Rényi entropy, `J_α`, `L_b`, the defect set and its supremum `D_α`, the value set and its supremum `M_α`, uniform distributions on finsets, and all headline `Claim.*` propositions.
2. `Proof/Basic.lean`: power-sum bounds, the uniform and point-mass computations, and bounds on `L_b`.
3. `Proof/JointConvexity.lean`: Theorem 1 and the refutation of Ben Hamza–Krim.
4. `Proof/DefectBounds.lean`: the range `0 ≤ H_α ≤ log d` and pairwise bounds on `J_α`. It uses `(x + y)^α ≤ x^α + y^α` below one and the max-norm argument above one.
5. `Proof/FailureSize.lean`: finite mixtures, the explicit lower-bound witnesses, Theorem 2 and the asymptotics.
6. `Theorem.lean`: concept gateway proving all four headline claims from `Statement.lean`.
7. Landmark record: [landmarks/jensen-renyi-convexity.json](../../../landmarks/jensen-renyi-convexity.json).

## Not formalized

- The quantum statements: states as density matrices, Lindblad's joint convexity of quantum relative entropy, and operator monotonicity for the upper bounds. The lower bounds and the classical upper bounds formalized here are the diagonal cases.
- The interior-of-the-simplex form of Theorem 1, which perturbs each witness by `(1-η)X + ηI/d`.
- The dimension-two case, which remains open.

## Verification

From the repository root:

```bash
lake build TruthMines.InformationTheory.JensenRenyiConvexity.Theorem
python3 -E -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/InformationTheory/JensenRenyiConvexity/Statement.lean \
  TruthMines/InformationTheory/JensenRenyiConvexity/Theorem.lean \
  TruthMines/InformationTheory/JensenRenyiConvexity/Proof/Basic.lean \
  TruthMines/InformationTheory/JensenRenyiConvexity/Proof/JointConvexity.lean \
  TruthMines/InformationTheory/JensenRenyiConvexity/Proof/DefectBounds.lean \
  TruthMines/InformationTheory/JensenRenyiConvexity/Proof/FailureSize.lean
python3 tools/check_concepts.py
```

The proofs use no `sorry` and no `native_decide`. They depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Consolidation Note

Original formalization by `tomato414941` (`TruthMines/JensenRenyiConvexity/`), consolidated into `TruthMines/Results/JensenRenyiConvexity/` in PR #1533, and migrated to the concept layout at `TruthMines/InformationTheory/JensenRenyiConvexity/`.
