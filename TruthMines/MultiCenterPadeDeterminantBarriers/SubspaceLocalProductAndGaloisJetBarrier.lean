import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.ClassNumber
import TruthMines.NumberFieldSubexponentialAbc.AdelicDeterminantBound

/-!
# Exact `EffectiveSubspace` Local-Product Identities and Single-Point Galois Jet Barrier

In the 41 Lean 4 statement files publicly released by Levent Alpöge on December 7, 2026,
`EffectiveSubspace.lean` (`ExplicitBounds.SubspaceTheorem.exists_hyperplane_of_singleBound`) and
`EffectiveRoth.lean` (`ExplicitBounds.RothTheorem.lt_abs_sub_of_log_le`) formulate effective
Diophantine approximation thresholds over number fields `K` and over `ℚ` respectively.

This module formalizes both statements verbatim (with zero weakening of hypotheses, quantifiers, or
explicit threshold functions) and proves two structural bridges connecting `EffectiveSubspace` and
`EffectiveRoth` to the `{0, 1, ∞}` multi-center Hermite–Padé determinant barrier:

1. **Exact Non-Archimedean `{0, 1, ∞}` Three-Cusp Local-Product and Gain Identity
   (`threeCusp_subspace_nonarch_local_product_and_gain_eq`)**:
   For the three cusp linear forms `threeCuspForms = ![![1, 0], ![0, 1], ![1, -1]]` evaluated on
   `x = ![z, 1]` (`z ∈ K \ {0, 1}`) and the adaptive frame selector
   `threeCuspFiniteFrame z v = if v (z - 1) < 1 then ![1, 2] else ![0, 1]` at any finite place `v`
   of an algebraic number field `K`, the selected pair of linear forms is `K`-linearly independent,
   its normalized local Subspace product equals `min (v z) (min (v (z - 1)) ((v z)⁻¹))`, and its
   negative logarithm equals the exact sum of `{0, 1, ∞}` cusp proximity gains
   `max 0 (-Real.log (v z)) + max 0 (-Real.log (v (z - 1))) + max 0 (-Real.log (v z⁻¹))`.
2. **Base-Field Specialization `leftHandSide` & Threshold Exponent Collapse
   (`baseField_subspace_rational_exponent_collapse`, `baseField_subspace_roth_form_leftHandSide_collapse`)**:
   Because `EffectiveSubspaceStatement` constrains the linear forms `L : Fin R → Fin r → K` to have
   coefficients in the **same** field `K` as `x : Fin r → K`, embedding a reduced rational pair
   `x_K = ![(p : K), (q : K)]` (`gcd(|p|, q) = 1`, `q > 0`) into an extension `K` of degree
   `d = [K : ℚ]` preserves `affineHeight x_K = log max(|p|, q)` while evaluating
   `rothBaseForms α = (![1, 0], ![0, 1], ![1, -α])` (`α ∈ K`) with `T = ∅` and frame `![1, 2]` at a
   target infinite place `w₀` (and `![0, 1]` at `w ≠ w₀`) yields the exact closed-form `leftHandSide`
   `(min(|p|, q) / max(|p|, q)) ^ (d - w₀.mult) * ((q / max(|p|, q)) ^ 2 * w₀(p / q - α)) ^ w₀.mult`,
   so satisfying the Subspace inequality at a real place `w₀` (`w₀.mult = 1`) with
   `c₀ * max(|p|, q) ≤ min(|p|, q)` (`0 < c₀`) requires
   `c₀ ^ (d + 1) * w₀(p / q - α) ≤ max(|p|, q) ^ (-d * (2 + 1 / (n + 1)))`.
3. **Galois-Orbit Multiplicity Multiplication and Single-Point Jet Exponent Barrier
   (`galois_irreducible_pow_dvd_of_rootMultiplicity`, `single_point_galois_jet_exponent_barrier`)**:
   For an irreducible polynomial `f ∈ ℚ[X]` of degree `d` with root `α ∈ ℝ`, any integer polynomial
   jet `G ∈ ℤ[X]` of degree `≤ D_rem` vanishing at `α` to order `≥ M_rem ≥ 1` and non-vanishing at
   `p / q` (`q ≥ 1`) satisfies `f ^ M_rem ∣ G.map (Int.castRingHom ℚ)`, forcing `d * M_rem ≤ D_rem`,
   `(d : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ)`, and `(q : ℝ) ^ (-(D_rem : ℝ)) ≤ |G(p / q)|`.
-/

set_option autoImplicit false

namespace TruthMines.MultiCenterPadeDeterminantBarriers

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Verbatim Formalizations of `EffectiveSubspace.Statement` and `EffectiveRoth.Statement` -/

/-- Archimedean sup-norm `⨆ i, w (x i)` from Alpöge's `EffectiveSubspace.lean` (2026-12-07). -/
noncomputable def infiniteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (w : NumberField.InfinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, w (x i)

/-- Non-archimedean sup-norm `⨆ i, v (x i)` from Alpöge's `EffectiveSubspace.lean` (2026-12-07). -/
noncomputable def finiteNorm {K : Type} [Field K] [NumberField K] {n : ℕ}
    (v : NumberField.FinitePlace K) (x : Fin n → K) : ℝ :=
  ⨆ i : Fin n, v (x i)

/-- Multiplicative projective height relative to `K` (named `relativeLogHeight` in
`EffectiveSubspace.lean`). -/
noncomputable def relativeLogHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K, infiniteNorm w x ^ w.mult) *
    ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v x

/-- Absolute logarithmic projective height `log (relativeLogHeight x) / [K : ℚ]` (named
`affineHeight` in `EffectiveSubspace.lean`). -/
noncomputable def affineHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : ℝ :=
  Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

/-- Inhomogeneous logarithmic height of a linear form `l : Fin n → K` (`EffectiveSubspace.lean`). -/
noncomputable def formHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (l : Fin n → K) : ℝ :=
  affineHeight (Fin.cons 1 l : Fin (n + 1) → K)

/-- Maximum form height across a finite family `L : Fin R → Fin n → K` (`EffectiveSubspace.lean`). -/
noncomputable def listHeight {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) : ℝ :=
  ⨆ r : Fin R, formHeight (L r)

/-- Normalized Subspace double product across all infinite places and `v ∈ T`
(`EffectiveSubspace.lean`). -/
noncomputable def leftHandSide {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  (∏ w : NumberField.InfinitePlace K,
      ∏ i : Fin n, (w (L (fI w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult) *
    ∏ v ∈ T, ∏ i : Fin n, v (L (fF v i) ⬝ᵥ x) / finiteNorm v x

/-- Local linear-independence frame hypothesis (`EffectiveSubspace.lean`). -/
def Frames {K : Type} [Field K] [NumberField K] {n R : ℕ}
    (L : Fin R → Fin n → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin n → Fin R)
    (fF : NumberField.FinitePlace K → Fin n → Fin R) : Prop :=
  (∀ w, LinearIndependent K fun i => L (fI w i)) ∧
    ∀ v ∈ T, LinearIndependent K fun i => L (fF v i)

/-- Single-exponential height threshold `singleBound` (`EffectiveSubspace.lean`). -/
def singleBound (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 70) *
    ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7))

/-- Verbatim proposition `EffectiveSubspace.Statement` (`exists_hyperplane_of_singleBound`) from
Alpöge's `EffectiveSubspace.lean` (2026-12-07). -/
def EffectiveSubspaceStatement : Prop :=
  ∀ (r R n : ℕ) (K : Type) [Field K] [NumberField K]
    (L : Fin R → Fin r → K) (T : Finset (NumberField.FinitePlace K))
    (fI : NumberField.InfinitePlace K → Fin r → Fin R)
    (fF : NumberField.FinitePlace K → Fin r → Fin R),
    2 ≤ r → Frames L T fI fF →
    ∀ (x : Fin r → K), x ≠ 0 →
      leftHandSide L T fI fF x ≤
        Real.exp (-((r : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x) →
      (singleBound r R (Module.finrank ℚ K) n : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr K : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight x →
      ∃ y : Fin r → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
        affineHeight y ≤ (4 : ℝ) ^ r * ((r : ℝ) + 1) ^ 2 * (1 + listHeight L)

/-- Verbatim threshold `rothExplicitThreshold` from Alpöge's `EffectiveRoth.lean` (2026-12-07). -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Verbatim proposition `EffectiveRoth.Statement` from Alpöge's `EffectiveRoth.lean` (2026-12-07). -/
def EffectiveRothStatement : Prop :=
  ∀ (n : ℕ) (f : ℤ[X]), 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (x y : ℤ), 0 < y →
        (rothExplicitThreshold f.natDegree n : ℝ) *
          (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) →
        (y : ℝ) ^ (-(2 : ℝ) - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|

/-! ## Section 2: Height Bridge and Exact `{0, 1, ∞}` Three-Cusp Local-Product Identity -/

theorem relativeLogHeight_eq_mulHeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x :=
  (NumberField.mulHeight_eq hx).symm

theorem affineHeight_eq_logHeight_div {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) :
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [affineHeight, relativeLogHeight_eq_mulHeight hx, Height.logHeight_eq_log_mulHeight]

lemma iSup_pair_one_eq_max {K : Type} [Field K] (φ : AbsoluteValue K ℝ) (z : K) :
    (⨆ i : Fin 2, φ (![z, (1 : K)] i)) = max (φ z) 1 := by
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp
    · simp [map_one]
  · refine max_le ?_ ?_
    · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp)
    · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [map_one])

lemma finiteNorm_pair_one {K : Type} [Field K] [NumberField K]
    (v : NumberField.FinitePlace K) (z : K) :
    finiteNorm v ![z, 1] = max (v z) 1 :=
  iSup_pair_one_eq_max v.val z

/-- Canonical `{0, ∞, 1}` linear forms `(X₀, X₁, X₀ - X₁)` on `K²`. -/
def threeCuspForms {K : Type} [Field K] : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, -1]]

/-- Adaptive non-archimedean frame selector for `{0, 1, ∞}` on `x = ![z, 1]`: selects `(X₁, X₀ - X₁)`
when `z` is `v`-adically close to `1`, and `(X₀, X₁)` otherwise (covering proximity to `0`, proximity
to `∞`, and neutral places). -/
noncomputable def threeCuspFiniteFrame {K : Type} [Field K] [NumberField K]
    (z : K) (v : NumberField.FinitePlace K) : Fin 2 → Fin 3 :=
  if v (z - 1) < 1 then ![1, 2] else ![0, 1]

/-- **Exact Non-Archimedean `{0, 1, ∞}` Three-Cusp Local-Product and Gain Identity**:
At every finite place `v` of `K` and every `z ∈ K \ {0, 1}`:
1. `threeCuspForms ∘ threeCuspFiniteFrame z v` is `K`-linearly independent,
2. the local normalized Subspace factor `∏ i : Fin 2, v (L_{v,i}(z, 1)) / finiteNorm v ![z, 1]`
   equals `min (v z) (min (v (z - 1)) ((v z)⁻¹))`, and
3. its negative logarithm decomposes identically into the sum of the `{0, 1, ∞}` cusp proximity gains
   `max 0 (-Real.log (v z)) + max 0 (-Real.log (v (z - 1))) + max 0 (-Real.log (v z⁻¹))`. -/
theorem threeCusp_subspace_nonarch_local_product_and_gain_eq
    {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K)
    {z : K} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    let fF := threeCuspFiniteFrame z v
    LinearIndependent K (fun i : Fin 2 => (threeCuspForms : Fin 3 → Fin 2 → K) (fF i)) ∧
      (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
          finiteNorm v ![z, 1]) =
        min (v z) (min (v (z - 1)) ((v z)⁻¹)) ∧
      -Real.log (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
          finiteNorm v ![z, 1]) =
        max 0 (-Real.log (v z)) + max 0 (-Real.log (v (z - 1))) +
          max 0 (-Real.log (v z⁻¹)) := by
  intro fF
  have hvz_pos : 0 < v z := AbsoluteValue.pos v.val hz0
  have hvz1_pos : 0 < v (z - 1) := AbsoluteValue.pos v.val (sub_ne_zero.mpr hz1)
  have hvz_inv : v z⁻¹ = (v z)⁻¹ := map_inv₀ v.val z
  have hdot0 : (threeCuspForms : Fin 3 → Fin 2 → K) 0 ⬝ᵥ ![z, 1] = z := by
    change ∑ i : Fin 2, (threeCuspForms : Fin 3 → Fin 2 → K) 0 i * (![z, (1 : K)] i) = z
    simp [threeCuspForms, Fin.sum_univ_two]
  have hdot1 : (threeCuspForms : Fin 3 → Fin 2 → K) 1 ⬝ᵥ ![z, 1] = 1 := by
    change ∑ i : Fin 2, (threeCuspForms : Fin 3 → Fin 2 → K) 1 i * (![z, (1 : K)] i) = 1
    simp [threeCuspForms, Fin.sum_univ_two]
  have hdot2 : (threeCuspForms : Fin 3 → Fin 2 → K) 2 ⬝ᵥ ![z, 1] = z - 1 := by
    change ∑ i : Fin 2, (threeCuspForms : Fin 3 → Fin 2 → K) 2 i * (![z, (1 : K)] i) = z - 1
    simp [threeCuspForms, Fin.sum_univ_two]
    ring
  have hli : LinearIndependent K (fun i : Fin 2 => (threeCuspForms : Fin 3 → Fin 2 → K) (fF i)) := by
    dsimp only [fF, threeCuspFiniteFrame]
    split_ifs
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, threeCuspForms] at h0 h1
      fin_cases i
      · simpa [h0] using h1
      · exact h0
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, threeCuspForms] at h0 h1
      fin_cases i
      · exact h0
      · exact h1
  refine ⟨hli, ?_⟩
  by_cases h1 : v (z - 1) < 1
  · -- Proximity to cusp 1: ultrametric triangle inequality forces v z = 1
    have hvz_le1 : v z ≤ 1 := by
      calc
        v z = v ((z - 1) + 1) := by ring_nf
        _ ≤ max (v (z - 1)) (v 1) := NumberField.FinitePlace.add_le v (z - 1) 1
        _ = 1 := by rw [map_one]; exact max_eq_right h1.le
    have h1_le_max : (1 : ℝ) ≤ max (v z) (v (z - 1)) := by
      calc
        (1 : ℝ) = v 1 := (map_one v.val).symm
        _ = v (z + -(z - 1)) := by ring_nf
        _ ≤ max (v z) (v (-(z - 1))) := NumberField.FinitePlace.add_le v z (-(z - 1))
        _ = max (v z) (v (z - 1)) := by rw [map_neg_eq_map]
    have hvz_eq1 : v z = 1 := by
      rcases le_max_iff.mp h1_le_max with hge | hge
      · exact le_antisymm hvz_le1 hge
      · linarith
    have hprod :
        (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
            finiteNorm v ![z, 1]) = v (z - 1) := by
      dsimp only [fF, threeCuspFiniteFrame]
      simp only [h1, ↓reduceIte, Fin.prod_univ_two, finiteNorm_pair_one, hvz_eq1, max_self,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdot1, hdot2, map_one]
      ring
    have hmin : min (v z) (min (v (z - 1)) ((v z)⁻¹)) = v (z - 1) := by
      rw [hvz_eq1, inv_one, min_eq_left h1.le, min_eq_right h1.le]
    refine ⟨hprod.trans hmin.symm, ?_⟩
    rw [hprod, hvz_inv, hvz_eq1, inv_one, Real.log_one, neg_zero, max_self]
    have hlog_pos : 0 ≤ -Real.log (v (z - 1)) := by
      linarith [Real.log_neg hvz1_pos h1]
    rw [max_eq_right hlog_pos]
    ring
  · -- Complement ¬ (v (z - 1) < 1), i.e., 1 ≤ v (z - 1), frame = ![0, 1]
    have h1_le : 1 ≤ v (z - 1) := le_of_not_gt h1
    have hprod_raw :
        (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
            finiteNorm v ![z, 1]) = v z / (max (v z) 1) ^ 2 := by
      dsimp only [fF, threeCuspFiniteFrame]
      simp only [h1, ↓reduceIte, Fin.prod_univ_two, finiteNorm_pair_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hdot0, hdot1, map_one]
      ring
    by_cases hvz1 : v z ≤ 1
    · -- Proximity to cusp 0 (or neutral v z = 1): ultrametric forces v (z - 1) = 1
      have hvz1_le1 : v (z - 1) ≤ 1 := by
        calc
          v (z - 1) = v (z + (-1 : K)) := by ring_nf
          _ ≤ max (v z) (v (-1 : K)) := NumberField.FinitePlace.add_le v z (-1)
          _ = max (v z) 1 := by rw [map_neg_eq_map, map_one]
          _ = 1 := max_eq_right hvz1
      have hvz1_eq1 : v (z - 1) = 1 := le_antisymm hvz1_le1 h1_le
      have hinv_ge1 : 1 ≤ (v z)⁻¹ := one_le_inv₀ hvz_pos |>.mpr hvz1
      have hprod :
          (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
              finiteNorm v ![z, 1]) = v z := by
        rw [hprod_raw, max_eq_right hvz1]
        ring
      have hmin : min (v z) (min (v (z - 1)) ((v z)⁻¹)) = v z := by
        rw [hvz1_eq1, min_eq_left hinv_ge1, min_eq_left hvz1]
      refine ⟨hprod.trans hmin.symm, ?_⟩
      rw [hprod, hvz1_eq1, hvz_inv, Real.log_one, neg_zero, max_self, Real.log_inv]
      have hlog_le0 : Real.log (v z) ≤ 0 := Real.log_nonpos hvz_pos.le hvz1
      have hmax0 : max 0 (-Real.log (v z)) = -Real.log (v z) :=
        max_eq_right (by linarith)
      have hmax_inv : max 0 (- -Real.log (v z)) = 0 :=
        max_eq_left (by linarith)
      rw [hmax0, hmax_inv]
      ring
    · -- Proximity to cusp ∞: 1 < v z, ultrametric forces v (z - 1) = v z > 1
      have hvz_gt1 : 1 < v z := lt_of_not_ge hvz1
      have hprod :
          (∏ i : Fin 2, v ((threeCuspForms : Fin 3 → Fin 2 → K) (fF i) ⬝ᵥ ![z, 1]) /
              finiteNorm v ![z, 1]) = (v z)⁻¹ := by
        rw [hprod_raw, max_eq_left hvz_gt1.le]
        field_simp [hvz_pos.ne']
      have hinv_lt1 : (v z)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hvz_gt1
      have hmin : min (v z) (min (v (z - 1)) ((v z)⁻¹)) = (v z)⁻¹ := by
        have hmin1 : min (v (z - 1)) ((v z)⁻¹) = (v z)⁻¹ :=
          min_eq_right (hinv_lt1.le.trans h1_le)
        rw [hmin1]
        exact min_eq_right (hinv_lt1.le.trans hvz_gt1.le)
      refine ⟨hprod.trans hmin.symm, ?_⟩
      rw [hprod, hvz_inv, Real.log_inv]
      have hlog_z_pos : 0 < Real.log (v z) := Real.log_pos hvz_gt1
      have hlog_z1_nn : 0 ≤ Real.log (v (z - 1)) := Real.log_nonneg h1_le
      have hm1 : max 0 (-Real.log (v z)) = 0 := max_eq_left (by linarith)
      have hm2 : max 0 (-Real.log (v (z - 1))) = 0 := max_eq_left (by linarith)
      have hm3 : max 0 (- -Real.log (v z)) = Real.log (v z) := by
        rw [neg_neg]
        exact max_eq_right hlog_z_pos.le
      rw [hm1, hm2, hm3]
      ring

/-! ## Section 3: Base-Field Rational Embedding `leftHandSide` & Exponent-Collapse Identities -/

/-- **Bézout Degree-Invariance of `affineHeight` for Diagonally Embedded Coprime Rationals**:
For every number field `K` (`[Field K] [NumberField K]`) and every coprime pair `(p : ℤ, q : ℕ)`
with `0 < q` and `Nat.Coprime p.natAbs q`, embedding `x_K = ![(p : K), (q : K)]` into `K` preserves
`affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ))`, while multiplying the decay exponent
on the right-hand side of `EffectiveSubspaceStatement` by `[K : ℚ]`:
`Real.exp (-(2 + 1 / (n + 1)) * [K : ℚ] * affineHeight x_K) = (max |p| q) ^ (-[K : ℚ] * (2 + 1 / (n + 1)))`. -/
theorem baseField_subspace_rational_exponent_collapse
    (K : Type) [Field K] [NumberField K] (n : ℕ) {p : ℤ} {q : ℕ}
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    let x_K : Fin 2 → K := ![(p : K), (q : K)]
    affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ)) ∧
      Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) =
        (max (p.natAbs : ℝ) (q : ℝ)) ^
          (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1)))) := by
  intro x_K
  have hinf : ∀ w : NumberField.InfinitePlace K,
      infiniteNorm w x_K = max (p.natAbs : ℝ) (q : ℝ) := by
    intro w
    unfold infiniteNorm
    have hp : w (p : K) = (p.natAbs : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hq_val : w (q : K) = (q : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [x_K, hp]
      · simp [x_K, hq_val]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K, hp])
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K, hq_val])
  have hfin : ∀ v : NumberField.FinitePlace K, finiteNorm v x_K = 1 := by
    intro v
    have hnat_le : ∀ k : ℕ, v (k : K) ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        exact (NumberField.FinitePlace.add_le v (k : K) 1).trans (max_le ih (by simp))
    have hint_le : ∀ m : ℤ, v (m : K) ≤ 1 := by
      intro m
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, Int.cast_natCast]
        exact hnat_le m.natAbs
      · rw [hm, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]
        exact hnat_le m.natAbs
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · dsimp only [x_K]; exact hint_le p
      · dsimp only [x_K]; simpa using hint_le (q : ℤ)
    · have hbez : p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) = 1 := by
        have hgcd : Int.gcd p (q : ℤ) = 1 := by
          simpa [Int.gcd] using hcop
        have h1 := Int.gcd_eq_gcd_ab p (q : ℤ)
        rw [hgcd] at h1
        exact_mod_cast h1.symm
      have hbezK :
          ((p : K) * (Int.gcdA p (q : ℤ) : K)) + ((q : K) * (Int.gcdB p (q : ℤ) : K)) = 1 := by
        exact_mod_cast hbez
      have h1_le :
          (1 : ℝ) ≤ max (v ((p : K) * (Int.gcdA p (q : ℤ) : K)))
                        (v ((q : K) * (Int.gcdB p (q : ℤ) : K))) := by
        calc
          (1 : ℝ) = v 1 := (map_one v.val).symm
          _ = v (((p : K) * (Int.gcdA p (q : ℤ) : K)) +
                 ((q : K) * (Int.gcdB p (q : ℤ) : K))) := by rw [hbezK]
          _ ≤ max _ _ := NumberField.FinitePlace.add_le v _ _
      refine h1_le.trans (max_le ?_ ?_)
      · rw [map_mul]
        calc
          v (p : K) * v (Int.gcdA p (q : ℤ) : K)
            ≤ v (p : K) * 1 := mul_le_mul_of_nonneg_left (hint_le _) (AbsoluteValue.nonneg _ _)
          _ = v (p : K) := mul_one _
          _ ≤ finiteNorm v x_K := Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K])
      · rw [map_mul]
        calc
          v (q : K) * v (Int.gcdB p (q : ℤ) : K)
            ≤ v (q : K) * 1 := mul_le_mul_of_nonneg_left (hint_le _) (AbsoluteValue.nonneg _ _)
          _ = v (q : K) := mul_one _
          _ ≤ finiteNorm v x_K := Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K])
  have hM_pos : 0 < max (p.natAbs : ℝ) (q : ℝ) :=
    lt_of_lt_of_le (by exact_mod_cast hq) (le_max_right _ _)
  have hrel :
      relativeLogHeight x_K = (max (p.natAbs : ℝ) (q : ℝ)) ^ (Module.finrank ℚ K) := by
    unfold relativeLogHeight
    simp only [hinf, hfin, finprod_one, mul_one]
    rw [Finset.prod_pow_eq_pow_sum, ← NumberField.totalWeight_eq_sum_mult,
      NumberField.totalWeight_eq_finrank]
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have haff : affineHeight x_K = Real.log (max (p.natAbs : ℝ) (q : ℝ)) := by
    unfold affineHeight
    rw [hrel, Real.log_pow, mul_div_cancel_left₀ _ hfin_pos.ne']
  refine ⟨haff, ?_⟩
  rw [haff, Real.rpow_def_of_pos hM_pos]
  congr 1
  ring

/-- Linear forms `(X₀, X₁, X₀ - α X₁)` over `K` testing rational approximations `p / q` to `α ∈ K`. -/
def rothBaseForms {K : Type} [Field K] (α : K) : Fin 3 → Fin 2 → K :=
  ![![1, 0], ![0, 1], ![1, -α]]

/-- Frame selector choosing `(X₁, X₀ - α X₁)` at the target infinite place `w₀` and `(X₀, X₁)` at all
other infinite places `w ≠ w₀`. -/
noncomputable def rothBaseFrame {K : Type} [Field K] [NumberField K]
    (w₀ w : NumberField.InfinitePlace K) : Fin 2 → Fin 3 :=
  if w = w₀ then ![1, 2] else ![0, 1]

/-- **Exact `leftHandSide` Identity and `[K : ℚ]`-Scaled Approximation Requirement Under Base Change**:
For any algebraic number field `K`, any `α ∈ K`, any target infinite place `w₀`, and any coprime pair
`(p : ℤ, q : ℕ)` (`0 < q`), evaluating `EffectiveSubspace` at `L = rothBaseForms α`, `T = ∅`, and
`fI = rothBaseFrame w₀` on `x_K = ![(p : K), (q : K)]` satisfies `Frames L ∅ fI (fun _ => ![0, 1])`
and the exact normalized-form product identity
`leftHandSide L ∅ fI (fun _ => ![0, 1]) x_K = (min |p| q / max |p| q) ^ ([K : ℚ] - w₀.mult) * ((q / max |p| q) ^ 2 * w₀(p / q - α)) ^ w₀.mult`.
In particular, when `w₀.mult = 1` and `c₀ * max |p| q ≤ min |p| q` (`0 < c₀`), the `EffectiveSubspace`
hypothesis `leftHandSide ≤ exp (-(2 + 1/(n+1)) * [K : ℚ] * affineHeight x_K)` forces
`c₀ ^ ([K : ℚ] + 1) * w₀((p : K) / (q : K) - α) ≤ (max |p| q) ^ (-[K : ℚ] * (2 + 1 / (n + 1)))`. -/
theorem baseField_subspace_roth_form_leftHandSide_collapse
    (K : Type) [Field K] [NumberField K] (α : K) (w₀ : NumberField.InfinitePlace K)
    (n : ℕ) {p : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) :
    let x_K : Fin 2 → K := ![(p : K), (q : K)]
    let M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
    let m : ℝ := min (p.natAbs : ℝ) (q : ℝ)
    let fI := rothBaseFrame w₀
    let fF : NumberField.FinitePlace K → Fin 2 → Fin 3 := fun _ => ![0, 1]
    Frames (rothBaseForms α) ∅ fI fF ∧
    leftHandSide (rothBaseForms α) ∅ fI fF x_K =
      (m / M) ^ (Module.finrank ℚ K - w₀.mult) *
        (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) ^ w₀.mult ∧
    (w₀.mult = 1 → ∀ c₀ : ℝ, 0 < c₀ → c₀ * M ≤ m →
      leftHandSide (rothBaseForms α) ∅ fI fF x_K ≤
        Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) →
      c₀ ^ (Module.finrank ℚ K + 1) * w₀ ((p : K) / (q : K) - α) ≤
        M ^ (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1))))) := by
  intro x_K M m fI fF
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM_pos : 0 < M := lt_of_lt_of_le hq_pos (le_max_right _ _)
  have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hinf : ∀ w : NumberField.InfinitePlace K, infiniteNorm w x_K = M := by
    intro w
    unfold infiniteNorm
    have hp : w (p : K) = (p.natAbs : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have hq_val : w (q : K) = (q : ℝ) := by
      rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · simp [x_K, M, hp]
      · simp [x_K, M, hq_val]
    · refine max_le ?_ ?_
      · exact Finite.le_ciSup_of_le (0 : Fin 2) (by simp [x_K, hp])
      · exact Finite.le_ciSup_of_le (1 : Fin 2) (by simp [x_K, hq_val])
  have hframes : Frames (rothBaseForms α) ∅ fI fF := by
    refine ⟨fun w => ?_, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
    dsimp only [fI, rothBaseFrame]
    split_ifs
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, rothBaseForms] at h0 h1
      fin_cases i
      · simpa [h0] using h1
      · exact h0
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, rothBaseForms] at h0 h1
      fin_cases i
      · exact h0
      · exact h1
  have hlhs :
      leftHandSide (rothBaseForms α) ∅ fI fF x_K =
        (m / M) ^ (Module.finrank ℚ K - w₀.mult) *
          (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) ^ w₀.mult := by
    unfold leftHandSide
    rw [Finset.prod_empty, mul_one]
    have hdot0 : rothBaseForms α 0 ⬝ᵥ x_K = (p : K) := by
      change ∑ i : Fin 2, rothBaseForms α 0 i * x_K i = (p : K)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
    have hdot1 : rothBaseForms α 1 ⬝ᵥ x_K = (q : K) := by
      change ∑ i : Fin 2, rothBaseForms α 1 i * x_K i = (q : K)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
    have hdot2 : rothBaseForms α 2 ⬝ᵥ x_K = (q : K) * ((p : K) / (q : K) - α) := by
      change ∑ i : Fin 2, rothBaseForms α 2 i * x_K i = (q : K) * ((p : K) / (q : K) - α)
      simp [rothBaseForms, x_K, Fin.sum_univ_two]
      field_simp [hqK_ne]
      ring
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), mul_comm]
    congr 1
    · have hterm : ∀ w ∈ Finset.univ.erase w₀,
          (∏ i : Fin 2, (w (rothBaseForms α (fI w i) ⬝ᵥ x_K) / infiniteNorm w x_K) ^ w.mult) =
            (m / M) ^ w.mult := by
        intro w hw
        have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
        have hp : w (p : K) = (p.natAbs : ℝ) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast, Complex.norm_intCast]
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hq_val : w (q : K) = (q : ℝ) := by
          rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast, Complex.norm_natCast]
        dsimp only [fI, rothBaseFrame]
        simp only [hne, ↓reduceIte]
        rw [Fin.prod_univ_two, hinf w, ← mul_pow]
        congr 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdot0, hdot1, hp, hq_val]
        have hmm : (p.natAbs : ℝ) * (q : ℝ) = m * M := (min_mul_max _ _).symm
        calc
          (p.natAbs : ℝ) / M * ((q : ℝ) / M) = ((p.natAbs : ℝ) * (q : ℝ)) / (M * M) :=
            div_mul_div_comm _ _ _ _
          _ = (m * M) / (M * M) := by rw [hmm]
          _ = m / M := mul_div_mul_right m M hM_pos.ne'
      rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum]
      have hsum_all : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K := by
        rw [← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
      have hadd := Finset.add_sum_erase Finset.univ (fun w : NumberField.InfinitePlace K => w.mult)
        (Finset.mem_univ w₀)
      have hsub : (∑ w ∈ Finset.univ.erase w₀, w.mult) = Module.finrank ℚ K - w₀.mult := by omega
      rw [hsub]
    · have hq0 : w₀ (q : K) = (q : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w₀ (q : K), map_natCast, Complex.norm_natCast]
      dsimp only [fI, rothBaseFrame]
      simp only [↓reduceIte]
      rw [Fin.prod_univ_two, hinf w₀, ← mul_pow]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdot1, hdot2, map_mul, hq0]
      ring
  refine ⟨hframes, hlhs, fun hmult c₀ hc₀ hc_le hle => ?_⟩
  have hrhs := (baseField_subspace_rational_exponent_collapse K n hq hcop).2
  change Real.exp (-((2 : ℝ) + 1 / ((n : ℝ) + 1)) * (Module.finrank ℚ K : ℝ) * affineHeight x_K) =
    M ^ (-((Module.finrank ℚ K : ℝ) * ((2 : ℝ) + 1 / ((n : ℝ) + 1)))) at hrhs
  rw [hlhs, hmult, pow_one] at hle
  rw [hrhs] at hle
  have hc_div : c₀ ≤ m / M := (le_div_iff₀ hM_pos).mpr hc_le
  have hmq : m ≤ (q : ℝ) := min_le_right _ _
  have hc_q : c₀ ≤ (q : ℝ) / M := hc_div.trans (div_le_div_of_nonneg_right hmq hM_pos.le)
  have hd_ge1 : 1 ≤ Module.finrank ℚ K := Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))
  have hpow1 : c₀ ^ (Module.finrank ℚ K - 1) ≤ (m / M) ^ (Module.finrank ℚ K - 1) :=
    pow_le_pow_left₀ hc₀.le hc_div _
  have hpow2 : c₀ ^ 2 ≤ ((q : ℝ) / M) ^ 2 := pow_le_pow_left₀ hc₀.le hc_q 2
  have hw_nn : 0 ≤ w₀ ((p : K) / (q : K) - α) := AbsoluteValue.nonneg w₀.val _
  have hprod_le :
      c₀ ^ (Module.finrank ℚ K - 1) * (c₀ ^ 2 * w₀ ((p : K) / (q : K) - α)) ≤
        (m / M) ^ (Module.finrank ℚ K - 1) *
          (((q : ℝ) / M) ^ 2 * w₀ ((p : K) / (q : K) - α)) := by
    refine mul_le_mul hpow1 (mul_le_mul_of_nonneg_right hpow2 hw_nn)
      (mul_nonneg (by positivity) hw_nn)
      (pow_nonneg (div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hM_pos.le) _)
  have hcexp :
      c₀ ^ (Module.finrank ℚ K + 1) * w₀ ((p : K) / (q : K) - α) =
        c₀ ^ (Module.finrank ℚ K - 1) * (c₀ ^ 2 * w₀ ((p : K) / (q : K) - α)) := by
    rw [← mul_assoc, ← pow_add, show Module.finrank ℚ K - 1 + 2 = Module.finrank ℚ K + 1 by omega]
  rw [hcexp]
  exact hprod_le.trans hle

/-! ## Section 4: Galois-Orbit Multiplicity Multiplication and Single-Point Jet Exponent Barrier -/

/-- **Galois-Orbit Multiplicity Multiplication**:
Over `ℚ`, if `f ∈ ℚ[X]` is irreducible with root `α` in a characteristic-zero extension field `E`,
every polynomial `G ∈ ℚ[X]` vanishing at `α` to multiplicity at least `M` is divisible by `f ^ M`
in `ℚ[X]`. -/
theorem galois_irreducible_pow_dvd_of_rootMultiplicity
    {E : Type*} [Field E] [Algebra ℚ E]
    {f : ℚ[X]} (hf : Irreducible f) {α : E} (hα : Polynomial.aeval α f = 0) :
    ∀ {M : ℕ} {G : ℚ[X]},
      M ≤ (G.map (algebraMap ℚ E)).rootMultiplicity α →
      f ^ M ∣ G := by
  have hf_ne : f ≠ 0 := hf.ne_zero
  have hf_map_ne : f.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hf_ne
  have hf_sep : (f.map (algebraMap ℚ E)).Separable := hf.separable.map
  have hf_eval : (f.map (algebraMap ℚ E)).IsRoot α := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hα
  have hf_mult_one : (f.map (algebraMap ℚ E)).rootMultiplicity α = 1 := by
    have hle1 : (f.map (algebraMap ℚ E)).rootMultiplicity α ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ (f.map (algebraMap ℚ E)).rootMultiplicity α := by omega
      have hdvd2 : (Polynomial.X - Polynomial.C α) ^ 2 ∣ f.map (algebraMap ℚ E) :=
        (pow_dvd_pow _ h2).trans (Polynomial.pow_rootMultiplicity_dvd _ α)
      rcases hdvd2 with ⟨h, hh⟩
      have hdvd_f : Polynomial.X - Polynomial.C α ∣ f.map (algebraMap ℚ E) :=
        ⟨(Polynomial.X - Polynomial.C α) * h, by rw [hh]; ring⟩
      have hdvd_df : Polynomial.X - Polynomial.C α ∣
          Polynomial.derivative (f.map (algebraMap ℚ E)) := by
        rw [hh, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
        refine ⟨Polynomial.C 2 * h + (Polynomial.X - Polynomial.C α) * Polynomial.derivative h, ?_⟩
        norm_num
        ring
      have hu : IsUnit (Polynomial.X - Polynomial.C α) := hf_sep.isUnit_of_dvd' hdvd_f hdvd_df
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_X_sub_C] at hdeg0
      omega
    have hpos : 0 < (f.map (algebraMap ℚ E)).rootMultiplicity α :=
      (Polynomial.rootMultiplicity_pos hf_map_ne).mpr hf_eval
    omega
  have _halg : IsAlgebraic ℚ α := ⟨f, hf_ne, hα⟩
  have hmin_dvd : f ∣ minpoly ℚ α ∨ Associated f (minpoly ℚ α) := by
    have hdvd : minpoly ℚ α ∣ f := minpoly.dvd ℚ α hα
    rcases hf.dvd_iff.mp hdvd with hunit | hassoc
    · exact False.elim ((minpoly.not_isUnit ℚ α) hunit)
    · exact Or.inr hassoc
  have hf_dvd_min : f ∣ minpoly ℚ α := by
    rcases hmin_dvd with h | hassoc
    · exact h
    · exact hassoc.dvd
  intro M
  induction M with
  | zero =>
    intro G _
    simp
  | succ M ih =>
    intro G hM
    by_cases hG0 : G = 0
    · subst hG0; exact dvd_zero _
    · have hG_map_ne : G.map (algebraMap ℚ E) ≠ 0 := Polynomial.map_ne_zero hG0
      have hrootG : Polynomial.aeval α G = 0 := by
        have hpos : 0 < (G.map (algebraMap ℚ E)).rootMultiplicity α := by omega
        have hr := (Polynomial.rootMultiplicity_pos hG_map_ne).mp hpos
        rwa [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
      have hf_dvd_G : f ∣ G := hf_dvd_min.trans (minpoly.dvd ℚ α hrootG)
      rcases hf_dvd_G with ⟨Q, rfl⟩
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hG0
      have hmult_mul :
          ((f * Q).map (algebraMap ℚ E)).rootMultiplicity α =
            (f.map (algebraMap ℚ E)).rootMultiplicity α +
              (Q.map (algebraMap ℚ E)).rootMultiplicity α := by
        rw [Polynomial.map_mul]
        exact Polynomial.rootMultiplicity_mul (mul_ne_zero hf_map_ne (Polynomial.map_ne_zero hQ0))
      rw [hmult_mul, hf_mult_one] at hM
      have hQ_dvd : f ^ M ∣ Q := ih (by omega)
      rw [pow_succ']
      exact mul_dvd_mul_left f hQ_dvd

/-- **Single-Point Galois–Liouville Jet Exponent Barrier**:
Let `f ∈ ℚ[X]` be irreducible of degree `d = f.natDegree` with real root `α ∈ ℝ`, and let `G ∈ ℤ[X]`
be any integer polynomial of degree `≤ D_rem` satisfying `M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α`
(`1 ≤ M_rem`) and `Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0` (`1 ≤ q`). Then:
1. `d * M_rem ≤ D_rem` (any sub-Liouville degree budget `D_rem < d * M_rem` forces `G = 0`),
2. `(d : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ)`, and
3. `(q : ℝ) ^ (-(D_rem : ℝ)) ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G|`. -/
theorem single_point_galois_jet_exponent_barrier
    {f : ℚ[X]} (hf : Irreducible f) {α : ℝ} (hα : Polynomial.aeval α f = 0)
    {G : ℤ[X]} {D_rem M_rem : ℕ} (hM : 1 ≤ M_rem) (hdeg : G.natDegree ≤ D_rem)
    (hmult : M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α)
    {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hG_ne_at_pq : Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0) :
    f.natDegree * M_rem ≤ D_rem ∧
      (f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ) ∧
      (q : ℝ) ^ (-(D_rem : ℝ)) ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G| := by
  have hG0 : G ≠ 0 := by
    intro h0
    apply hG_ne_at_pq
    simp [h0]
  let GQ : ℚ[X] := G.map (Int.castRingHom ℚ)
  have hGQ_ne : GQ ≠ 0 := fun h0 =>
    hG0 (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [GQ] using h0))
  have hmap_eq : GQ.map (algebraMap ℚ ℝ) = G.map (Int.castRingHom ℝ) := by
    dsimp only [GQ]
    rw [Polynomial.map_map]
    congr 1
  have hdvd : f ^ M_rem ∣ GQ := by
    refine galois_irreducible_pow_dvd_of_rootMultiplicity hf hα ?_
    rwa [hmap_eq]
  have hdeg_le : (f ^ M_rem).natDegree ≤ GQ.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hGQ_ne
  rw [Polynomial.natDegree_pow, mul_comm] at hdeg_le
  have hGQ_deg : GQ.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective G
  have hdM : f.natDegree * M_rem ≤ D_rem := by
    linarith [hdeg_le, hGQ_deg, hdeg]
  have hM_pos : (0 : ℝ) < (M_rem : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have hratio : (f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    exact_mod_cast hdM
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hq)
  have hqD_pos : (0 : ℝ) < (q : ℝ) ^ D_rem := pow_pos hq_pos D_rem
  let N : ℤ := ∑ i ∈ G.support, G.coeff i * p ^ i * (q : ℤ) ^ (D_rem - i)
  have hN_eq :
      (q : ℝ) ^ D_rem * Polynomial.aeval ((p : ℝ) / (q : ℝ)) G = (N : ℝ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    dsimp only [N]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ D_rem := (Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg
    have hpow_split : (q : ℝ) ^ D_rem = (q : ℝ) ^ i * (q : ℝ) ^ (D_rem - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [div_pow, hpow_split]
    have hqi_ne : (q : ℝ) ^ i ≠ 0 := (pow_pos hq_pos i).ne'
    simp only [eq_intCast]
    field_simp [hqi_ne]
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hmul_ne : (q : ℝ) ^ D_rem * Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0 :=
      mul_ne_zero hqD_pos.ne' hG_ne_at_pq
    rw [hN_eq, hN0, Int.cast_zero] at hmul_ne
    exact hmul_ne rfl
  have hN_abs_ge1 : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    have h2 : (1 : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast h1
    rwa [Int.cast_abs] at h2
  have hliouv : (q : ℝ) ^ (-(D_rem : ℝ)) ≤ |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G| := by
    rw [Real.rpow_neg hq_pos.le, Real.rpow_natCast, inv_eq_one_div, div_le_iff₀' hqD_pos]
    calc
      (1 : ℝ) ≤ |(N : ℝ)| := hN_abs_ge1
      _ = |(q : ℝ) ^ D_rem * Polynomial.aeval ((p : ℝ) / (q : ℝ)) G| := by rw [← hN_eq]
      _ = (q : ℝ) ^ D_rem * |Polynomial.aeval ((p : ℝ) / (q : ℝ)) G| := by
        rw [abs_mul, abs_of_pos hqD_pos]
  exact ⟨hdM, hratio, hliouv⟩

end TruthMines.MultiCenterPadeDeterminantBarriers
