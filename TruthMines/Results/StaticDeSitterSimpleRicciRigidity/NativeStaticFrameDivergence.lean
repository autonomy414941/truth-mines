/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticCartan
import TruthMines.Core.Geometry.Lorentzian.ConnectionCoefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual weighted frame divergences

The spatial auxiliary vectors of the static divergence identity are
genuine tangent fields. Their fourth algebraic components are used
in inner products only. The divergence calculations differentiate
the fields' three spatial components using the native connection. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

namespace StaticWeylFrame
variable {S : CompactOrientedStaticDeSitterTriple M} {U : Set M}
  (F : StaticWeylFrame S U)

local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

def frameField (a : Fin 3 → M → ℝ) : Fld := fun p => ∑ i, a i p • F.e i p

/-- Ordinary trace in the actual orthonormal frame. -/
theorem expansion_frame {p : M} (hp : p ∈ U) (X : Fld) :
    NullOptics.expansion S.cov X p =
      ∑ i, S.g.form p (S.cov X p (F.e i p)) (F.e i p) := by
  let b := F.basisAt p hp
  have hb (i : Fin 3) : b i = F.e i p := F.basisAt_apply p hp i
  unfold NullOptics.expansion
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change ∑ i, LinearMap.toMatrix b b (S.cov X p).toLinearMap i i = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, ← hb]
  let w := S.cov X p (b i)
  change b.repr w i = S.g.form p w (b i)
  have h : S.g.form p w (b i) = b.repr w i := calc
    _ = S.g.form p (∑ j, b.repr w j • b j) (b i) :=
      congrArg (fun z => S.g.form p z (b i)) (b.sum_repr w).symm
    _ = ∑ j, b.repr w j * (if j = i then 1 else 0) := by
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, hb,
        F.orthonormal p hp]
    _ = _ := by simp [mul_ite]
  exact h.symm

theorem frameField_mdifferentiableAt (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (a : Fin 3 → M → ℝ) (ha : ∀ i, MDifferentiableAt I3 𝓘(ℝ,ℝ) (a i) p) :
    MDifferentiableAt I3 I3.tangent (T% (F.frameField a)) p :=
  MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i => a i • F.e i)
    (fun i _ => (ha i).smul_section
      (((F.smooth i p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)))

/-- Divergence of a genuine field expressed by actual scalar coefficients. -/
theorem expansion_frameField (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (a : Fin 3 → M → ℝ) (ha : ∀ i, MDifferentiableAt I3 𝓘(ℝ,ℝ) (a i) p) :
    NullOptics.expansion S.cov (F.frameField a) p =
      ∑ i, (F.directional i (a i) p + a i p * ∑ j, F.h i j p) := by
  have hd (i : Fin 3) := ConnectionCoefficients.differentiate_coefficients S.cov
    (F.e i p) (F.frameField a) F.e a (F.frameField_mdifferentiableAt hU hp a ha)
    (fun j => ((F.smooth j p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ha (Filter.EventuallyEq.rfl)
  rw [F.expansion_frame hp]
  have he (i : Fin 3) :
      S.g.form p (S.cov (F.frameField a) p (F.e i p)) (F.e i p) =
        F.directional i (a i) p + ∑ j, a j p * F.h j i p := by
    rw [hd i]
    simp only [map_sum, _root_.sum_apply, map_add, add_apply, map_smul, smul_apply,
      smul_eq_mul, F.orthonormal p hp, Finset.sum_add_distrib, mul_ite]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, mul_zero]
    change (∑ j, a j p * F.h j i p) + F.directional i (a i) p = _
    ring
  simp only [he, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => a j p * F.h j i p)]

def weightedDiv (a : Fin 3 → M → ℝ) (p : M) : ℝ :=
  ∑ i, (F.directional i (a i) p + a i p * (F.v i p + ∑ j, F.h i j p))

/-- The coefficient expression is the true native divergence divided by
the original positive lapse, for the literal lapse-weighted field. -/
theorem weightedDiv_eq_expansion (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hV : 0 < S.V p) (a : Fin 3 → M → ℝ)
    (ha : ∀ i, MDifferentiableAt I3 𝓘(ℝ,ℝ) (a i) p) :
    NullOptics.expansion S.cov (S.V • F.frameField a) p =
      S.V p * F.weightedDiv a p := by
  have hv := (S.V_smooth p).mdifferentiableAt (by simp)
  have he : S.V • F.frameField a = F.frameField (fun i => S.V * a i) := by
    funext q
    change S.V q • (∑ i, a i q • F.e i q) =
      ∑ i, (S.V q * a i q) • F.e i q
    simp only [Finset.smul_sum, mul_smul]
  rw [he, F.expansion_frameField hU hp _ (fun i => hv.mul (ha i))]
  unfold weightedDiv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hvi : F.directional i S.V p = S.V p * F.v i p := by
    unfold v
    field_simp [hV.ne']
  unfold directional
  rw [mvfderiv_mul hv (ha i)]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  change S.V p * F.directional i (a i) p + a i p * F.directional i S.V p +
    S.V p * a i p * ∑ j, F.h i j p = _
  rw [hvi]
  unfold directional
  ring

/-- EZ2's three auxiliary spatial vectors, in the actual eigenframe. -/
def xi (k : Fin 3) : Fin 3 → M → ℝ :=
  ![![-F.v 0, -F.h 1 2, -F.h 2 1],
    ![-F.h 0 2, -F.v 1, -F.h 2 0],
    ![-F.h 0 1, -F.h 1 0, -F.v 2]] k

/-- The auxiliary fourth coordinates are algebraic connection scalars,
not additional tangent directions. -/
def xiExtra (k : Fin 3) : M → ℝ :=
  ![F.connection 0 1 2, -F.connection 1 0 2, F.connection 2 0 1] k

def xiDot (i j : Fin 3) (p : M) : ℝ :=
  (∑ l, F.xi i l p * F.xi j l p) + F.xiExtra i p * F.xiExtra j p

theorem xi_mdifferentiableAt (hU : IsOpen U) {p : M} (hp : p ∈ U) (hV : S.V p ≠ 0)
    (k i : Fin 3) : MDifferentiableAt I3 𝓘(ℝ,ℝ) (F.xi k i) p := by
  have hv (i : Fin 3) := (F.v_mdifferentiableAt hU hp hV i).neg
  have hh (i j : Fin 3) :=
    (((F.h_smooth hU i j p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)).neg
  fin_cases k <;> fin_cases i <;> simp [xi] <;> first | exact hv _ | exact hh _ _

private theorem directional_neg (i : Fin 3) (f : M → ℝ) (p : M) :
    F.directional i (-f) p = -F.directional i f p := by
  unfold directional
  rw [mvfderiv_neg, neg_apply]

/-- Three genuine weighted divergence identities of the spatial auxiliary
vectors in the source; the fourth-coordinate terms arise from Cartan. -/
theorem xi_weightedDiv (hU : IsOpen U) {p : M} (hp : p ∈ U) (hV : 0 < S.V p) :
    F.weightedDiv (F.xi 0) p =
        2 * F.ell 0 p + 2 * S.Λ/3 - F.xiDot 0 1 p - F.xiDot 0 2 p + F.xiDot 1 2 p ∧
    F.weightedDiv (F.xi 1) p =
        2 * F.ell 1 p + 2 * S.Λ/3 - F.xiDot 1 0 p - F.xiDot 1 2 p + F.xiDot 0 2 p ∧
    F.weightedDiv (F.xi 2) p =
        2 * F.ell 2 p + 2 * S.Λ/3 - F.xiDot 2 0 p - F.xiDot 2 1 p + F.xiDot 0 1 p := by
  have hk₀ := F.sectional_h_equation hU hp (i := 1) (j := 2) (k := 0)
    (by decide) (by decide) (by decide)
  have hk₁ := F.sectional_h_equation hU hp (i := 0) (j := 2) (k := 1)
    (by decide) (by decide) (by decide)
  have hk₂ := F.sectional_h_equation hU hp (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide)
  rw [F.sectional_eq hU hp (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)] at hk₀
  rw [F.sectional_eq hU hp (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)] at hk₁
  rw [F.sectional_eq hU hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)] at hk₂
  rw [F.connection_skew hU hp 1 2 0, F.connection_skew hU hp 2 1 0] at hk₀
  rw [F.connection_skew hU hp 0 2 1] at hk₁
  have hv₀ := F.v_directional_diag hU hp hV 0
  have hv₁ := F.v_directional_diag hU hp hV 1
  have hv₂ := F.v_directional_diag hU hp hV 2
  rw [Fin.sum_univ_three, F.connection_diag_zero hU hp 0 0,
    F.connection_skew hU hp 0 0 1, F.connection_skew hU hp 0 0 2] at hv₀
  rw [Fin.sum_univ_three, F.connection_diag_zero hU hp 1 1,
    F.connection_skew hU hp 1 1 0, F.connection_skew hU hp 1 1 2] at hv₁
  rw [Fin.sum_univ_three, F.connection_diag_zero hU hp 2 2,
    F.connection_skew hU hp 2 2 0, F.connection_skew hU hp 2 2 1] at hv₂
  have hz (i : Fin 3) : F.h i i p = 0 := F.connection_diag_zero hU hp i i
  change F.directional 0 (F.v 0) p = -(F.ell 0 p + S.Λ/3) - (F.v 0 p)^2 +
    (F.v 0 p*0 + F.v 1 p*(-F.h 1 0 p) + F.v 2 p*(-F.h 2 0 p)) at hv₀
  change F.directional 1 (F.v 1) p = -(F.ell 1 p + S.Λ/3) - (F.v 1 p)^2 +
    (F.v 0 p*(-F.h 0 1 p) + F.v 1 p*0 + F.v 2 p*(-F.h 2 1 p)) at hv₁
  change F.directional 2 (F.v 2) p = -(F.ell 2 p + S.Λ/3) - (F.v 2 p)^2 +
    (F.v 0 p*(-F.h 0 2 p) + F.v 1 p*(-F.h 1 2 p) + F.v 2 p*0) at hv₂
  constructor
  · simp [weightedDiv, xiDot, xi, xiExtra, Fin.sum_univ_three, F.directional_neg, hz]
    linear_combination -hv₀ - hk₀
  constructor
  · simp [weightedDiv, xiDot, xi, xiExtra, Fin.sum_univ_three, F.directional_neg, hz]
    linear_combination -hv₁ - hk₁
  · simp [weightedDiv, xiDot, xi, xiExtra, Fin.sum_univ_three, F.directional_neg, hz]
    linear_combination -hv₂ - hk₂

end StaticWeylFrame
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
