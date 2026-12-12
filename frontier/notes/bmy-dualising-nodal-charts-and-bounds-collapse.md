---
status: active
related: [effective-mordell-conjecture, szpiro-conjecture, vojta-conjecture, abc-conjecture]
---

# Complete-Intersection Dualising/Nodal Charts and Scheme-Level Bogomolov–Miyaoka–Yau Reductions

Checked on 2026-12-11 against Levent Alpöge's December 7, 2026 41-statement archive (`BogomolovMiyaokaYau.lean` in `http://alpo.ge/statements_only.tar.gz`, mirror `https://huggingface.co/datasets/nielsr/alpoge-lean-statements`) and prior-art venues via `tools/check_prior_art.py`.

Alpöge's `BogomolovMiyaokaYau.Statement` formalizes the arithmetic Bogomolov–Miyaoka–Yau / Parshin–Zhang inequality on semistable integral models `f : 𝒳 ⟶ Spec (𝓞 E)` of smooth projective curves `C / F` of genus `g ≥ 2` as a seven-clause conjunction (`ComputableBounds`, `SectionIdentities`, `DegreeIdentities`, `NodeIdentities`, `RankEq`, `FibreIdentities`, `GlobalModel`) built on complete-intersection dualising/nodal open charts (`IsChart`, `IsDualising`, `IsNodal`, `NodeRing`) and étale nodal thickness neighborhoods (`IsNode`, `IsThick`, `Node`, `nu`, `tau`).

## Verified unconditional settlements and reductions (`TruthMines/BmyDualisingNodalChartsAndBoundsCollapse/`)

1. **Complete-intersection dualising derivations and `NodeRing` chart witnesses**:
   - For every commutative ring `A`, `n : ℕ`, and relation tuple `f : Fin n → MvPolynomial (Fin (n + 1)) A`, `p ↦ jacobianWith f p` is an `A`-derivation (`alpogeJacobianDerivation`) vanishing on every `f k` (`alpogeJacobianWith_relation_eq_zero`) and stabilizing `Ideal.span (Set.range f)` (`alpogeJacobianWith_mem_ideal_span`). Consequently, every complete-intersection presentation `P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)` induces a unique `A`-derivation on `B` realizing `P`'s Jacobian formula (`existsUnique_derivation_of_presentation`).
   - On `NodeRing b = A[X₀, X₁] / (X₀ X₁ - b)`, the canonical planar Jacobian derivation `X₀ ∂₀ - X₁ ∂₁` maps `X̄₀ ↦ X̄₀` and `X̄₁ ↦ -X̄₁`, making `algebraMap A (NodeRing b ⧸ Ideal.span (Set.range δ_b))` surjective and certifying `IsDualising ∧ IsNodal` unconditionally over every commutative ring `A` and every `b : A` (`nodeRing_isDualising_and_isNodal`).
2. **Unconditional sub-clause settlements in `NodeIdentities` and `SectionIdentities` and 5-to-3 scheme-level collapse of `BoundsWith`**:
   - In any étale nodal neighborhood `IsNode f y b`, `X̄₀ · X̄₁ = algebraMap A (NodeRing b) b` lies in the prime ideal `(v z).asIdeal`, forcing `b ∈ (f y).asIdeal` (`alpogeBmyIsNode_mem_base_ideal`), excluding every unit `b ∈ Aˣ` (`not_alpogeBmyIsNode_of_isUnit`), and proving `IsThick f P y m → 0 < m` unconditionally (`alpogeBmyIsThick_pos`).
   - Transporting `(𝓞 E)`-scalars across the pullback square `IsModel.fibre` proves that each local generator image `{restrict C i U h a • power E m ϑ | a : Γ(𝒳, U)}` is already an `(𝓞 E)`-submodule, settling Clause 2 of `SectionIdentities` unconditionally (`alpogeBmyGlobalSections_mem_iff_forall_isGenerator`), deducing the forward (`→`) direction of Clause 3 from Clause 1 + `IsModel.nodes` (`alpogeBmyGlobalSections_local_witness_of_chart_uniqueness`), and collapsing `SectionIdentities` from 5 clauses to 4 (`alpogeBmySectionIdentities_iff_four_clauses`).
   - Using well-founded attainment on `ℕ∞` (`csInf_mem`) together with `1 / (m : ℝ) ≤ 1` for all `m : ℕ` (`m = 0` included in Lean's total division) and `0 ≤ tau C l ≤ 2 * C.genus - 2` proves `tau C l ≤ ((min (2g - 2) (3 * nu C l)).toNat : ℝ)` on the full scheme-setting objects without assuming `NodeIdentities` (`alpogeBmyTau_le_min_toNat_of_nu_ne_zero`), collapsing `BoundsWith` from 5 clauses to 3 (`alpogeBmyBoundsWith_iff_three_clauses`) and `Statement` to `AlpogeBmyStatementReduced` (`alpogeBmyStatement_iff_reduced`).
3. **Conditional positive-rank persistence of `GlobalSections` (`genus_one_obstruction_to_bmyRankEq`)**:
   - Any non-zero `1`-form `ω ∈ GlobalSections C' f i 1` on an integral nodal model `IsModel C' f i` has a non-zero `m`-th tensor power inside `GlobalSections C' f i m` (`alpogeBmyPower_ne_zero`, `alpogeBmyGlobalSections_power_mem`). Under the hypotheses `finrank (𝓞 E) (GlobalSections C' f i 1) = 1` and `Module.Finite (𝓞 E) (GlobalSections C' f i m)`, this conditionally forces `1 ≤ finrank (𝓞 E) (GlobalSections C' f i m)` for every `m : ℕ` (so `finrank ≠ (2m - 1)(1 - 1) = 0` for `m ≥ 2`). Because `C'.genus` in `SmoothCurve` is defined separately from differentials on `GlobalSections`, exhibiting an unconditional genus-`1` counterexample to extending `RankEq` requires additionally constructing a concrete `g = 1` model satisfying these hypotheses.

## Verified obstructions

- **All-characteristic cusp barrier to `IsDualising → IsNodal` and separate cusp witnesses (`not_alpogeIsNodal_smul_cuspDualisingDerivation`, `alpogeIsNodal_cuspEulerDerivation`)**:
  On the planar cusp `CuspRing k = k[X₀, X₁] / (X₀² - X₁³)` over any nontrivial commutative ring `k`, every `CuspRing k`-multiple `c • δ_cusp` of the canonical planar dualising derivation has image inside `(X̄₀, X̄₁²)`, admitting two distinct `k`-algebra morphisms `(X₀, X₁) ↦ (0, ε)` and `(X₀, X₁) ↦ (0, 0)` into `DualNumber k` that agree modulo `(ε)` (where `(ε)² = 0`) and refuting `FormallyUnramified` (`IsNodal`). In addition, whenever `6 ∈ kˣ`, the weighted `(3, 2)` Euler derivation `3 X₀ ∂₀ + 2 X₁ ∂₁` **is** `IsNodal` on `CuspRing k`. Thus `IsDualising` does not imply `IsNodal`, and `CuspRing k` admits each predicate `IsDualising` and `IsNodal` separately (while leaving open whether another complete-intersection presentation witnesses `IsDualising` for `cuspEulerDerivation k`).

## Next open hypotheses

1. Prove Clause 1 of `SectionIdentities` (generic-point inclusion `genericPoint C.X ∈ i ⁻¹ᵁ U`, injectivity of `restrict C i U h`, and uniqueness of the dualising generator `ϑ`) from flatness + geometric reducedness of `IsModel` and openness of dense generic fibers.
2. Prove uniqueness of nodal thickness `IsThick f (f y).asIdeal y m → IsThick f (f y).asIdeal y m' → m' = m` in `NodeIdentitiesReduced` by comparing the Fitting ideal / Kähler cotangent length `(f y).asIdeal / (π^m)` under étale base change over a Dedekind domain `A`.
3. Construct an explicit genus-`1` `SmoothCurve` and integral `IsModel` satisfying `finrank (𝓞 E) (GlobalSections C' f i 1) = 1` and `Module.Finite` at `m = 2`, and test whether `¬ IsDualising (cuspEulerDerivation k)` holds across all `n`-variable complete-intersection presentations of `CuspRing k`.
