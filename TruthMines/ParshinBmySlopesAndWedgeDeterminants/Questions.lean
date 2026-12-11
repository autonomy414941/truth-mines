/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Projective
import TruthMines.Frontier
import TruthMines.ParshinBmySlopesAndWedgeDeterminants.ParshinNodalSlopeEnvelope
import TruthMines.ParshinBmySlopesAndWedgeDeterminants.SlWedgeQuasiNormAndLatticeIndex

/-!
# Named Questions and Frontier for Parshin–Zhang Nodal Slope Infima, Free-Lattice Exterior-Power `wedgeIndex`, and Fixed-Measure $\mathrm{SL}_n(\mathbb{C})$ $L^{2/m}$ `detDegree`

This module registers the pure-kernel settled theorems in
`TruthMines.ParshinBmySlopesAndWedgeDeterminants` motivated by `BogomolovMiyaokaYau.lean`
(lines 167–299) in Levent Alpöge's December 2026 release, strictly scoped to the hypotheses
proved:
- Hodge-index variational characterization of `bmyRho`, capped comparison
  `0 ≤ bmyLocalTau ≤ min(2g - 2, 3 * bmyLocalNu)` for the `ℕ∞`/`sInf` local-model infima (including
  empty local-model families where `nu = ⊤` and `tau = 2g - 2`), the unconditional derivation of
  the two coarse `nu` bounds of `BoundsWith` from the two refined `tau` bounds with the same
  additive constant `A`, and low-genus (`g ≤ 1`) degeneracy;
- exterior-power lattice-quotient identity `alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ span ξ)` for
  **free** `𝓞 E`-lattices `(M, b)` equipped with a global `𝓞 E`-basis;
- Complex Hadamard conditional $L^{2/m}$ quasi-norm positivity and rational-frame
  (`\mathrm{GL}_n(E)`) `bmyAbstractDetDegree` measure-scaling / change-of-frame invariance for free
  `𝓞 E`-lattices `(M, b)` on a **fixed** family of measure spaces `(Ω, μ σ)` (fixed coordinate)
  assuming positive finite `bmyAbstractWedgeNorm`; and
- the open frontier question removing `Module.Free (𝓞 E) M` for non-free Steinitz projective
  `𝓞 E`-lattices of rank `n` when `h_E > 1`.
-/

set_option autoImplicit false

namespace TruthMines.ParshinBmySlopesAndWedgeDeterminants

open scoped BigOperators ENNReal Matrix NNReal NumberField
open MeasureTheory Module NumberField

/-! ## Settled questions -/

/-- **Parshin–Zhang Nodal Slope Hodge-Index Variational Law, Local-Model Infimum `tau → nu`
`BoundsWith` Reduction, and Low-Genus (`g ≤ 1`) Degeneracy (`BogomolovMiyaokaYau.lean`
lines 242–299)**:
(1) for every genus `g ≥ 1` and `s ≥ 0`, `bmyRho g s` is the exact minimum (`IsLeast`) of
`y ↦ (2g - 2)(1 - y) + 3 s y^2` on `[0, 1]` and is concave on `[0, ∞)`;
(2) for `g ≥ 2` and positive integer node thicknesses `m_i ≥ 1`, `bmyRho g (∑ 1 / m_i) < 2g - 2`
and strictly sharpens `min(2g - 2, 3 ν)` whenever some `m_i ≥ 2` or `g - 1 < 3 ν`;
(3) for every `g ≥ 1` and every local-model family `(M, NodeOf, thick)` (including empty families
where `bmyLocalNu = ⊤` and `bmyLocalTau = 2g - 2`), `0 ≤ bmyLocalTau ≤ min(2g - 2, 3 * bmyLocalNu)`,
and for `g ≥ 2`, `ε ≥ 0`, `{l | nu l ≠ 0}.Finite`, and `N l ≥ 0` on `{l | nu l ≠ 0}`, the two
refined `tau` inequalities unconditionally imply the two coarse `nu` inequalities of `BoundsWith`
with the **same** additive constant `A`; and
(4) at `g = 1`, `bmyRho 1 s = 0` identically for `s ≥ 0`, while at `g = 0`,
`bmyRho 0 s = -2 - 1 / (3 s) < -2` for `s > 0`. -/
@[open_question, search_keys "BogomolovMiyaokaYau" "Parshin nodal slope" "Zhang Gross-Schoen" "Hodge index variational" "local model infima tau nu BoundsWith" "Alpoge"]
def ParshinNodalSlopeEnvelopeAndBoundsDominance : Prop :=
  (∀ (g : ℕ), 1 ≤ g →
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (bmyRho g) ∧
      ∀ s : ℝ, 0 ≤ s → IsLeast (bmySlopeQuadratic g s '' Set.Icc (0 : ℝ) 1) (bmyRho g s)) ∧
  (∀ (g ν : ℕ), 2 ≤ g → ∀ (m : Fin ν → ℕ), (∀ i : Fin ν, 1 ≤ m i) →
    bmyRho g (nodeReciprocalSum m) < 2 * (g : ℝ) - 2 ∧
      (((∃ i : Fin ν, 2 ≤ m i) ∨ ((g : ℝ) - 1 < 3 * (ν : ℝ))) →
        bmyRho g (nodeReciprocalSum m) < min (2 * (g : ℝ) - 2) (3 * (ν : ℝ)))) ∧
  (∀ (L : Type) (g : ℕ), 2 ≤ g →
    ∀ (ε A κ δ Δ : ℝ), 0 ≤ ε →
      ∀ (M : L → Type) (NodeOf : ∀ l : L, M l → Type)
        (thick : ∀ (l : L) (m : M l), NodeOf l m → ℕ) (N : L → ℝ),
        {l : L | bmyLocalNu (NodeOf l) ≠ 0}.Finite →
        (∀ l : L, bmyLocalNu (NodeOf l) ≠ 0 → 0 ≤ N l) →
        κ ≤ (2 * (g : ℝ) - 2 + ε) * Δ +
          (∑ᶠ (l : L) (_ : bmyLocalNu (NodeOf l) ≠ 0),
            (bmyLocalTau g (NodeOf l) (thick l) + ε) * N l) + A →
        δ ≤ (4 * (g : ℝ) + 2 + ε) * Δ +
          (∑ᶠ (l : L) (_ : bmyLocalNu (NodeOf l) ≠ 0),
            (((2 * (g : ℝ) + 1) / ((g : ℝ) - 1)) *
              bmyLocalTau g (NodeOf l) (thick l) + ε) * N l) + A →
        (∀ l : L,
          0 ≤ bmyLocalTau g (NodeOf l) (thick l) ∧
            bmyLocalTau g (NodeOf l) (thick l) ≤
              (((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * bmyLocalNu (NodeOf l))).toNat : ℕ) : ℝ)) ∧
          κ ≤ (2 * (g : ℝ) - 2 + ε) * Δ +
            (1 + ε) * (∑ᶠ l : L,
              (((min ((2 * g - 2 : ℕ) : ℕ∞) (3 * bmyLocalNu (NodeOf l))).toNat : ℕ) : ℝ) * N l) +
            A ∧
          δ ≤ (4 * (g : ℝ) + 2 + ε) *
            (Δ + ∑ᶠ (l : L) (_ : bmyLocalNu (NodeOf l) ≠ 0), N l) + A) ∧
  ((∀ s : ℝ, 0 ≤ s → bmyRho 1 s = 0) ∧
    (∀ s : ℝ, 0 < s → bmyRho 0 s = -2 - 1 / (3 * s) ∧ bmyRho 0 s < -2))

/-- Unconditional proof of `ParshinNodalSlopeEnvelopeAndBoundsDominance`. -/
theorem parshinNodalSlopeEnvelopeAndBoundsDominance_proved :
    ParshinNodalSlopeEnvelopeAndBoundsDominance := by
  refine ⟨fun g hg => ⟨bmyRho_concaveOn_Ici hg, fun _ hs => bmyRho_isLeast_quadratic hg hs⟩,
    ?_, ?_,
    ⟨fun _ hs => bmyRho_genus_one_eq_zero hs,
      fun _ hs => bmyRho_genus_zero_eq_and_lt_neg_two hs⟩⟩
  · intro g ν hg m hm
    exact ⟨bmyRho_lt_two_mul_genus_sub_two hg (nodeReciprocalSum_bounds hm).1,
      bmyRho_nodeReciprocalSum_lt_min hg hm⟩
  · intro L g hg ε A κ δ Δ hε M NodeOf thick N hFin hN hκ hδ
    have hg1 : 1 ≤ g := by omega
    refine ⟨fun l => ?_,
      bmy_tau_infima_imply_nu_bounds hg hε M NodeOf thick N hFin hN hκ hδ⟩
    have hc := bmyLocalTau_nonneg_and_le_cap hg1 (NodeOf l) (thick l)
    exact ⟨hc.1, hc.2.1⟩

/-- **Free-Lattice Exterior-Power `alpogeWedgeIndex` Quotient Identity over Arbitrary Number Fields
`E` (cf. `BogomolovMiyaokaYau.lean` lines 184, 206, scoped to free `𝓞 E`-lattices `(M, b)`)**:
for every number field `E`, every free `𝓞 E`-module `M` equipped with a global basis
`b : Module.Basis (Fin n) (𝓞 E) M`, and every `𝓞 E`-linearly independent tuple `ξ : Fin n → M`,
`alpogeWedgeIndex (𝓞 E) ξ = Nat.card (⋀[𝓞 E]^n M ⧸ 𝓞 E · (ξ_0 ∧ ⋯ ∧ ξ_{n-1}))` satisfies
`alpogeWedgeIndex (𝓞 E) ξ ≠ 0`,
`alpogeWedgeIndex (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and
`(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖`. -/
@[open_question, search_keys "free lattice exterior power wedgeIndex" "ring of integers lattice index" "BogomolovMiyaokaYau" "Smith normal form" "Alpoge"]
def ExteriorPowerWedgeIndexLatticeQuotientIdentity : Prop :=
  ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M]
    (n : ℕ) (b : Module.Basis (Fin n) (𝓞 E) M) (ξ : Fin n → M),
    LinearIndependent (𝓞 E) ξ →
      alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
        alpogeWedgeIndex (𝓞 E) ξ =
          Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
        (alpogeWedgeIndex (𝓞 E) ξ : ℝ) =
          ∏ σ : E →+* ℂ, ‖σ ((b.det ξ : 𝓞 E) : E)‖

/-- Unconditional proof of `ExteriorPowerWedgeIndexLatticeQuotientIdentity`. -/
theorem exteriorPowerWedgeIndexLatticeQuotientIdentity_proved :
    ExteriorPowerWedgeIndexLatticeQuotientIdentity := by
  intro E _ _ _ _ _ _ b ξ hξ
  obtain ⟨_, hne, hquot, hprod⟩ :=
    alpogeWedgeIndex_ringOfIntegers_eq_lattice_quotient_card E b hξ
  exact ⟨hne, hquot, hprod⟩

/-- **Complex Hadamard Conditional $L^{2/m}$ Quasi-Norm Lower Bound and Free-Lattice / Fixed-Measure
Rational-Frame (`\mathrm{GL}_n(E)`) `bmyAbstractDetDegree` Invariance (cf. `BogomolovMiyaokaYau.lean`
lines 167–190, 211, scoped to free `𝓞 E`-lattices and a fixed measure space / fixed coordinate)**:
(1) for every `n : ℕ` and `A : Matrix (Fin n) (Fin n) ℂ`, `‖A.det‖^2 ≤ ∏_i ∑_j ‖A_{i,j}‖^2`, so on
a fixed measure space `(Ω, μ)`, every Euclidean lower bound
`(bmyAbstractIntegral μ 1 m s c)^{m/2} ≥ δ₀ ‖c‖₂` forces
`(δ₀ : ℝ≥0∞)^n ≤ bmyAbstractWedgeNorm μ 1 m s` across all `m ≥ 1` (including `m ≥ 3` where
`2 / m < 1`); and
(2) for every number field `E`, free `𝓞 E`-lattice `(M, b)` (`n ≥ 1`), `m ≥ 1`, `0 < a`, and
**arbitrary** `𝓞 E`-linearly independent tuples `ξ, ξ' : Fin n → M` (with rational transition
matrix `freeLatticeTransitionMatrix E b ξ ξ' ∈ GL_n(E)`, requiring no integral transition matrix),
on a fixed family of measure spaces `(Ω, μ σ)` (fixed coordinate) assuming positive finite
`bmyAbstractWedgeNorm (μ σ) 1 m (s σ)`, archimedean $\mathrm{SL}_n(\mathbb{C})$ determinant
covariance cancels `alpogeWedgeIndex (𝓞 E)` across `σ : E →+* ℂ` to yield
`bmyAbstractDetDegree E μ m 1 ξ' s' = bmyAbstractDetDegree E μ m a ξ s + [E : ℚ] * (n * m / 2 * Real.log a)`. -/
@[open_question, search_keys "SL_n wedgeNorm" "L^(2/m) pluricanonical quasi-norm" "Complex Hadamard determinant" "free lattice rational frame detDegree invariance" "BogomolovMiyaokaYau" "Alpoge"]
def SlWedgeQuasiNormPositivityAndDetDegreeInvariance : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (m n : ℕ)
    (s : Fin n → Ω → ℂ) (δ₀ : ℝ≥0),
    (∀ c : Fin n → ℂ,
      ENNReal.ofReal ((δ₀ : ℝ) * Real.sqrt (∑ j : Fin n, ‖c j‖ ^ 2)) ≤
        (bmyAbstractIntegral μ 1 m s c) ^ ((m : ℝ) / 2)) →
      (δ₀ : ℝ≥0∞) ^ n ≤ bmyAbstractWedgeNorm μ 1 m s) ∧
  (∀ (E M Ω : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M]
    [MeasurableSpace Ω] (m n : ℕ), 1 ≤ m → 1 ≤ n →
    ∀ (b : Module.Basis (Fin n) (𝓞 E) M) (μ : (E →+* ℂ) → Measure Ω) (a : ℝ≥0), 0 < a →
      ∀ (ξ ξ' : Fin n → M), LinearIndependent (𝓞 E) ξ → LinearIndependent (𝓞 E) ξ' →
        ∀ (s : (E →+* ℂ) → Fin n → Ω → ℂ),
          (∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ 0) →
          (∀ σ : E →+* ℂ, bmyAbstractWedgeNorm (μ σ) 1 m (s σ) ≠ ⊤) →
            bmyAbstractDetDegree E μ m 1 ξ'
              (fun σ => matrixTransformSections
                ((freeLatticeTransitionMatrix E b ξ ξ').map σ) (s σ)) =
            bmyAbstractDetDegree E μ m a ξ s +
              (Module.finrank ℚ E : ℝ) * (((n : ℝ) * (m : ℝ)) / 2 * Real.log (a : ℝ)))

/-- Unconditional proof of `SlWedgeQuasiNormPositivityAndDetDegreeInvariance`. -/
theorem slWedgeQuasiNormPositivityAndDetDegreeInvariance_proved :
    SlWedgeQuasiNormPositivityAndDetDegreeInvariance :=
  ⟨fun _ A => complex_hadamard_det_sq_le A,
   fun _ _ μ m _ s δ₀ hlow => bmyAbstractWedgeNorm_ge_of_euclidean_lower_bound μ m s δ₀ hlow,
   fun E _ _ _ _ _ _ _ _ _ hm hn b μ _a ha _ _ hξ hξ' s h0 htop =>
    bmyAbstractDetDegree_free_lattice_frames E hm hn b μ ha hξ hξ' s h0 htop⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question — Steinitz Non-Free Projective `𝓞 E`-Lattice `wedgeIndex` Identity
(`BogomolovMiyaokaYau.lean` lines 178, 184, 206)**:
over a number field `E` of class number `h_E > 1`, a finitely generated projective `𝓞 E`-module
`M` of rank `n` (`Module.finrank (𝓞 E) M = n`, such as `GlobalSections C f i m` carrying a
non-trivial Steinitz ideal class `[I] ∈ Cl(𝓞 E)`) need not admit a global `𝓞 E`-basis. Does
Alpöge's exterior-power index `alpogeWedgeIndex (𝓞 E) ξ` still equal the full module quotient
cardinality `Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))` (with `alpogeWedgeIndex (𝓞 E) ξ ≠ 0`)
for every `𝓞 E`-linearly independent `n`-tuple `ξ : Fin n → M` without assuming `Module.Free (𝓞 E) M`? -/
@[open_question, search_keys "Steinitz class exterior power" "Dedekind projective lattice index" "alpogeWedgeIndex" "DegreeIdentities" "BogomolovMiyaokaYau" "Alpoge"]
def ProjectiveDedekindWedgeIndexQuotientIdentity : Prop :=
  ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M]
    [Module.Finite (𝓞 E) M] [Module.Projective (𝓞 E) M] (n : ℕ),
    Module.finrank (𝓞 E) M = n →
      ∀ ξ : Fin n → M, LinearIndependent (𝓞 E) ξ →
        alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
          alpogeWedgeIndex (𝓞 E) ξ =
            Nat.card (M ⧸ Submodule.span (𝓞 E) (Set.range ξ))

end TruthMines.ParshinBmySlopesAndWedgeDeterminants
