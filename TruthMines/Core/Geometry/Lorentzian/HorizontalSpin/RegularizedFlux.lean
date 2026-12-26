/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.DiracCurrent
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Smooth regularized Dirac energy in three dimensions

The fourth root of |ψ|²+τ² gives the correct boundary scale even at zeros
of the spinor. We retain the derivative of the nonconstant regularizer τ.
The identity below is Lin, *Cylindrical geometry and exterior
classification*, paper II, §15, equation (spin-energy), derived from the
ordinary untwisted spatial Dirac current and actual connection divergence.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
open scoped TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

/-- The correction in the conformal spinor square completion. -/
def correction (θ : Triple) (i : Fin 3) (ψ : Spinor) : Spinor :=
  (3 * θ i) • ψ + cliff i * symbol θ * ψ

/-- Exact coefficient of the quadratic correction, with the three
spatial Clifford generators of square −1. -/
theorem correction_square (θ : Triple) (ψ : Spinor) :
    (∑ i, Quaternion.normSq (correction θ i ψ)) = 6 * Quaternion.normSq ψ * (∑ i, (θ i)^2) := by
  simp [Fin.sum_univ_three,correction,Quaternion.normSq_def',cliff_eq,symbol]
  ring

/-- The mixed energy term. The Clifford current involves the full Dirac
contraction, not just a componentwise upper bound. -/
theorem correction_mixed (θ : Triple) (ψ : Spinor) (S : Fin 3 → Spinor) :
    (∑ i, ⟪S i,correction θ i ψ⟫) =
      ∑ i, θ i * (3 * ⟪S i,ψ⟫ + ⟪cliff i * (∑ j, cliff j * S j),ψ⟫) := by
  simp [Fin.sum_univ_three,correction,Quaternion.inner_def,cliff_eq,symbol]
  ring

theorem corrected_square_expansion (θ : Triple) (ψ : Spinor) (S : Fin 3 → Spinor) :
    (∑ i, Quaternion.normSq (S i - correction θ i ψ)) =
      (∑ i, Quaternion.normSq (S i)) + 6 * Quaternion.normSq ψ * (∑ i, (θ i)^2) -
        2 * (∑ i, θ i * (3 * ⟪S i,ψ⟫ + ⟪cliff i * (∑ j, cliff j * S j),ψ⟫)) := by
  calc
    _ = (∑ i, (Quaternion.normSq (S i) + Quaternion.normSq (correction θ i ψ) -
        2 * ⟪S i,correction θ i ψ⟫)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Quaternion.inner_self]
      rw [inner_sub_left,inner_sub_right,inner_sub_right,
        real_inner_comm (correction θ i ψ) (S i)]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
                  correction_square,correction_mixed]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
local notation "SmoothReal" f => ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f

private theorem dir_mul_real (X : Field) (a b : M → ℝ)
    (ha : SmoothReal a) (hb : SmoothReal b) (p : M) :
    dir X (fun q => a q * b q) p = a p * dir X b p + dir X a p * b p := by
  simpa only [smul_eq_mul] using dir_smul X a b ha hb p

open FramedGeometry

/-- Use two positive square roots rather than a singular spinor norm. -/

def regularizer (ψ : M → Spinor) (τ : M → ℝ) (p : M) : ℝ :=
  Real.sqrt (Real.sqrt (spinNormSq ψ p + τ p ^ 2))

theorem regularizer_pos (ψ : M → Spinor) (τ : M → ℝ) (p : M) (ht : 0 < τ p) :
    0 < regularizer ψ τ p := by
  have hn : 0 ≤ spinNormSq ψ p := real_inner_self_nonneg
  exact Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos hn (sq_pos_of_pos ht)))

theorem regularizer_fourth (ψ : M → Spinor) (τ : M → ℝ) (p : M) :
    regularizer ψ τ p ^ 4 = spinNormSq ψ p + τ p ^ 2 := by
  have hn : 0 ≤ spinNormSq ψ p := real_inner_self_nonneg
  have h := Real.sq_sqrt (add_nonneg hn (sq_nonneg (τ p)))
  have h' := Real.sq_sqrt (Real.sqrt_nonneg (spinNormSq ψ p + τ p ^ 2))
  unfold regularizer
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,h',h]

theorem regularizer_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) :
    SmoothReal (regularizer ψ τ) := by
  let u := fun p => spinNormSq ψ p + τ p^2
  have hu : SmoothReal u := (inner_smooth _ _ hψ hψ).add (hτ.pow 2)
  intro p
  have hn : 0 ≤ spinNormSq ψ p := real_inner_self_nonneg
  have hp : 0 < u p := add_pos_of_nonneg_of_pos hn (sq_pos_of_pos (ht p))
  have hs : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (fun q => Real.sqrt (u q)) p :=
    (Real.contDiffAt_sqrt hp.ne').contMDiffAt.comp p (hu p)
  exact (Real.contDiffAt_sqrt (Real.sqrt_pos_of_pos hp).ne').contMDiffAt.comp p hs

/-- Smooth reciprocal multiplier, well-defined even where ψ vanishes. -/
def multiplier (ψ : M → Spinor) (τ : M → ℝ) (p : M) : ℝ :=
  (regularizer ψ τ p ^ 2)⁻¹

theorem multiplier_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) :
    SmoothReal (multiplier ψ τ) := by
  exact ((regularizer_smooth ψ hψ τ hτ ht).pow 2).inv₀
    (fun p => pow_ne_zero 2 (regularizer_pos ψ τ p (ht p)).ne')

namespace FramedGeometry
variable (A : FramedGeometry E M)

/-- The components of d log f, written as df/f since f is positive. -/
def theta (ψ : M → Spinor) (τ : M → ℝ) (p : M) : Triple :=
  fun i => dir (A.frame i) (regularizer ψ τ) p / regularizer ψ τ p

/-- The smooth corrected covariant derivative in the energy identity. -/
def correctedDerivative (ψ : M → Spinor) (τ : M → ℝ) (p : M) (i : Fin 3) : Spinor :=
  A.spinAlong (A.frame i) ψ p - correction (A.theta ψ τ p) i (ψ p)

/-- Actual weighted vector current for applying the geometric boundary
divergence theorem. -/
def weightedCurrent (ψ : M → Spinor) (τ : M → ℝ) : Field :=
  A.fieldOf (fun i q => multiplier ψ τ q * A.currentComponent ψ i q)

theorem weightedCurrent_smooth (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) :
    CMDiff ∞ (T% (A.weightedCurrent ψ τ)) :=
  A.fieldOf_smooth _ (fun i => (multiplier_smooth ψ hψ τ hτ ht).mul
      (A.currentComponent_smooth ψ hψ i))

theorem weightedCurrent_eq (ψ : M → Spinor) (τ : M → ℝ) (p : M) :
    A.weightedCurrent ψ τ p = multiplier ψ τ p • A.diracCurrent ψ p := by
  simp [weightedCurrent,diracCurrent,fieldOf,Finset.smul_sum,mul_smul]

private theorem derivative_fourth (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p)
    (p : M) (i : Fin 3) :
    dir (A.frame i) (spinNormSq ψ) p =
      4 * regularizer ψ τ p ^ 4 * A.theta ψ τ p i -
        2 * τ p * dir (A.frame i) τ p := by
  let f := regularizer ψ τ
  let X := A.frame i
  have hf : SmoothReal f := regularizer_smooth ψ hψ τ hτ ht
  have hf2 : SmoothReal (fun q => f q*f q) := by
    change SmoothReal (f*f)
    exact hf.mul hf
  have ht2 : SmoothReal (fun q => τ q*τ q) := by
    change SmoothReal (τ*τ)
    exact hτ.mul hτ
  have he : (fun q => (f q * f q) * (f q * f q)) =
      fun q => spinNormSq ψ q + τ q * τ q := by
    funext q
    simpa [f,pow_succ,pow_one,mul_assoc] using regularizer_fourth ψ τ q
  have h := congrArg (fun g : M → ℝ => dir X g p) he
  have hU : SmoothReal (spinNormSq ψ) := inner_smooth _ _ hψ hψ
  rw [dir_mul_real X _ _ hf2 hf2 p,
    dir_mul_real X f f hf hf p,dir_add X (spinNormSq ψ) _ hU ht2 p,
    dir_mul_real X τ τ hτ hτ p] at h
  have hp := regularizer_pos ψ τ p (ht p)
  change 0 < f p at hp
  change dir X (spinNormSq ψ) p = 4 * f p^4 * (dir X f p / f p) - 2*τ p*dir X τ p
  rw [eq_sub_iff_add_eq,← mul_div_assoc,eq_div_iff hp.ne']
  linear_combination - f p * h

private theorem derivative_multiplier (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p)
    (p : M) (i : Fin 3) :
    dir (A.frame i) (multiplier ψ τ) p =
      -2 * multiplier ψ τ p * A.theta ψ τ p i := by
  let f := regularizer ψ τ
  let a := multiplier ψ τ
  let X := A.frame i
  have hf : SmoothReal f := regularizer_smooth ψ hψ τ hτ ht
  have ha : SmoothReal a := multiplier_smooth ψ hψ τ hτ ht
  have hf2 : SmoothReal (fun q => f q*f q) := by
    change SmoothReal (f*f)
    exact hf.mul hf
  have he : (fun q => a q * (f q * f q)) = fun _ => (1:ℝ) := by
    funext q
    simp only [a,multiplier,f, pow_two]
    exact inv_mul_cancel₀ (mul_ne_zero (regularizer_pos ψ τ q (ht q)).ne'
      (regularizer_pos ψ τ q (ht q)).ne')
  have h := congrArg (fun g : M → ℝ => dir X g p) he
  rw [dir_mul_real X _ _ ha hf2 p,dir_mul_real X f f hf hf p, dir_const] at h
  have hp := regularizer_pos ψ τ p (ht p)
  change 0 < f p at hp
  change dir X a p = -2 * a p * (dir X f p / f p)
  rw [← mul_div_assoc,eq_div_iff hp.ne']
  apply mul_right_cancel₀ hp.ne'
  linear_combination h

theorem weighted_divergence_formula (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) (p : M) :
    NullOptics.expansion A.cov (A.weightedCurrent ψ τ) p =
      multiplier ψ τ p * (2 * A.gradientNormSq ψ p - 2 * spinNormSq (A.dirac ψ) p +
        A.scalarCurvature p / 2 * spinNormSq ψ p -
        2 * ∑ i, A.theta ψ τ p i * A.currentComponent ψ i p) := by
  let a := multiplier ψ τ
  let J := A.currentComponent ψ
  have ha : SmoothReal a := multiplier_smooth ψ hψ τ hτ ht
  have hJ (i : Fin 3) : SmoothReal (J i) := A.currentComponent_smooth ψ hψ i
  have hv (i : Fin 3) : SmoothReal (fun q => a q*J i q) := by
    change SmoothReal (a*J i)
    exact ha.mul (hJ i)
  unfold weightedCurrent
  rw [A.divergence_fieldOf _ hv]
  have hd (i : Fin 3) :
      dir (A.frame i) (fun q => a q * J i q) p =
        a p * dir (A.frame i) (J i) p - 2 * a p * A.theta ψ τ p i * J i p := by
    rw [dir_mul_real _ a (J i) ha (hJ i),A.derivative_multiplier ψ hψ τ hτ ht]
    ring
  simp only [hd]
  have he : (∑ i, (a p * dir (A.frame i) (J i) p -
      2 * a p * A.theta ψ τ p i * J i p +
      ∑ j, A.gamma p (A.frame i p) i j * (a p * J j p))) =
        a p * NullOptics.expansion A.cov (A.diracCurrent ψ) p -
          a p * (2 * ∑ i, A.theta ψ τ p i * J i p) := by
    rw [diracCurrent,A.divergence_fieldOf J hJ]
    simp only [Fin.sum_univ_three]
    ring
  rw [he,A.unweighted_dirac_energy ψ hψ]
  ring

set_option maxHeartbeats 1000000 in
/-- Exact regularized spatial energy, including the variable τ term,
and the divergence of the genuine smooth weighted Dirac current. This
identity has no assumption that ψ is nonvanishing or solves Dψ=0. -/
theorem regularized_dirac_energy (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) (p : M) :
    4 * (∑ i, (dir (A.frame i) (regularizer ψ τ) p)^2) +
      A.scalarCurvature p / 2 * regularizer ψ τ p^2 +
      multiplier ψ τ p *
        (2 * (∑ i, Quaternion.normSq (A.correctedDerivative ψ τ p i)) +
          (4/3) * ∑ i, (dir (A.frame i) τ p - 3 * τ p * A.theta ψ τ p i)^2) =
      multiplier ψ τ p *
        (2 * spinNormSq (A.dirac ψ) p + (4/3) * ∑ i, (dir (A.frame i) τ p)^2 +
          A.scalarCurvature p / 2 * τ p^2) +
      NullOptics.expansion A.cov (A.weightedCurrent ψ τ) p := by
  let f := regularizer ψ τ p
  let a := multiplier ψ τ p
  let θ := A.theta ψ τ p
  let S := fun i => A.spinAlong (A.frame i) ψ p
  let Dψ := A.dirac ψ p
  have hp : 0 < f := regularizer_pos ψ τ p (ht p)
  have ha : a * f^2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hp.ne')
  have h4 : f^4 = spinNormSq ψ p + τ p^2 := regularizer_fourth ψ τ p
  have hθ (i : Fin 3) : dir (A.frame i) (regularizer ψ τ) p = f * θ i := by
    change _ = f * (_ / f)
    field_simp
  have hU (i : Fin 3) : 2 * ⟪S i, ψ p⟫ =
      4 * f^4 * θ i - 2 * τ p * dir (A.frame i) τ p :=
    (A.normSq_dir ψ hψ p i).symm.trans (A.derivative_fourth ψ hψ τ hτ ht p i)
  have hJ (i : Fin 3) : A.currentComponent ψ i p = 2 * ⟪S i,ψ p⟫ + 2 * ⟪cliff i * Dψ,ψ p⟫ := by
    rw [A.currentComponent_eq ψ hψ,inner_add_left]
    ring
  have hsq := corrected_square_expansion θ (ψ p) S
  simp only [← Quaternion.inner_self] at hsq
  change (∑ i, ⟪A.correctedDerivative ψ τ p i,A.correctedDerivative ψ τ p i⟫) =
    A.gradientNormSq ψ p + 6 * spinNormSq ψ p * (∑ i, θ i^2) -
      2 * ∑ i, θ i * (3 * ⟪S i,ψ p⟫ + ⟪cliff i * Dψ,ψ p⟫) at hsq
  simp only [← Quaternion.inner_self]
  rw [A.weighted_divergence_formula ψ hψ τ hτ ht,hsq]
  simp only [hJ,hθ,Fin.sum_univ_three]
  -- This is the exact square completion, with no inequality or omitted
  -- terms. The derivatives of τ cancel after using d(f^4)=dU+2τdτ.
  have hu0 := hU 0
  have hu1 := hU 1
  have hu2 := hU 2
  change _ = _
  linear_combination
    -4*a*θ 0*hu0 - 4*a*θ 1*hu1 - 4*a*θ 2*hu2 +
    a*(A.scalarCurvature p/2-12*(θ 0^2+θ 1^2+θ 2^2))*h4 -
    f^2*(4*(θ 0^2+θ 1^2+θ 2^2)+A.scalarCurvature p/2)*ha

/-- The full regularized energy density from the pointwise spin identity. -/
def regularizedEnergyDensity (ψ : M → Spinor) (τ : M → ℝ) (p : M) : ℝ :=
  4 * (∑ i, (dir (A.frame i) (regularizer ψ τ) p)^2) +
    A.scalarCurvature p / 2 * regularizer ψ τ p^2 +
    multiplier ψ τ p *
      (2 * (∑ i, Quaternion.normSq (A.correctedDerivative ψ τ p i)) +
        (4/3) * ∑ i, (dir (A.frame i) τ p - 3 * τ p * A.theta ψ τ p i)^2)

/-- The source and Dirac-error density from the same identity. -/
def regularizedSourceDensity (ψ : M → Spinor) (τ : M → ℝ) (p : M) : ℝ :=
  multiplier ψ τ p *
    (2 * spinNormSq (A.dirac ψ) p + (4/3) * ∑ i, (dir (A.frame i) τ p)^2 +
      A.scalarCurvature p / 2 * τ p^2)

theorem regularized_energy_balance (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (hτ : SmoothReal τ) (ht : ∀ p, 0 < τ p) (p : M) :
    A.regularizedEnergyDensity ψ τ p - A.regularizedSourceDensity ψ τ p =
      NullOptics.expansion A.cov (A.weightedCurrent ψ τ) p :=
  by
    have h : A.regularizedEnergyDensity ψ τ p =
        A.regularizedSourceDensity ψ τ p + NullOptics.expansion A.cov (A.weightedCurrent ψ τ) p :=
      A.regularized_dirac_energy ψ hψ τ hτ ht p
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
