module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TruthMines.Core.Analysis.FluidKinetic.HydrodynamicFields
public import TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb.Matrix

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak formulation and conservation laws for the 3D Landau–Coulomb operator

For a potential exponent `γ : ℝ`, velocity density `f : V3 → ℝ`, and test function `φ : V3 → ℝ`,
the weak 3D Landau collision operator pairing is

`⟨Q_L^γ(f, f), φ⟩ = -½ ∬ ⟨∇φ(v) - ∇φ(w), a^γ(v - w) (f(w) ∇f(v) - f(v) ∇f(w))⟩ dv dw`.

When `f > 0`, the flux difference equals `f(v) f(w) (∇ log f(v) - ∇ log f(w))`, recovering the
classical logarithmic form `landauLogWeakPairing`.

## Main results

* `landauFlux_swap`: antisymmetry `F(w, v) = -F(v, w)` of the pairwise diffusive flux.
* `landauWeakIntegrand_eq_log`: agreement with the logarithmic weak form when `f > 0`.
* `landauWeakPairing_eq_neg_integral_flux`: equivalence between the symmetrized weak form and the
  unsymmetrized product-integral pairing `-∬ ⟨∇φ(v), F(v, w)⟩ dv dw`.
* `landauWeakPairing_const`, `landauWeakPairing_inner`, `landauWeakPairing_coord`,
  `landauWeakPairing_norm_sq`, `landauWeakPairing_collisionInvariant`: exact conservation of mass,
  momentum, kinetic energy, and all affine-plus-quadratic collision invariants.
* `landauWeakPairing_translate`, `landauWeakPairing_linearIsometryEquiv`: Galilean (translation)
  and orthogonal (`O(3)`) invariance.

## References

* L. D. Landau, *Die kinetische Gleichung für den Fall Coulombscher Wechselwirkung*,
  Phys. Z. Sowjetunion 10 (1936), 154–164.
* C. Villani, *A review of mathematical topics in collisional kinetic theory*, Chapter 2,
  Section 1.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-- Pairwise Landau diffusive flux `a^γ(v - w) (f(w) ∇f(v) - f(v) ∇f(w))`. -/
def landauFlux (γ : ℝ) (f : V3 → ℝ) (p : V3 × V3) : V3 :=
  landauMatrixVec γ (p.1 - p.2) (f p.2 • gradient f p.1 - f p.1 • gradient f p.2)

/-- Bilinear weak Landau integrand
`-½ ⟨∇φ(v) - ∇φ(w), a^γ(v - w) (f(w) ∇f(v) - f(v) ∇f(w))⟩`. -/
def landauWeakIntegrand (γ : ℝ) (f φ : V3 → ℝ) (p : V3 × V3) : ℝ :=
  -(2⁻¹ : ℝ) * ⟪gradient φ p.1 - gradient φ p.2, landauFlux γ f p⟫

/-- The weak 3D Landau collision operator pairing `⟨Q_L^γ(f, f), φ⟩`. -/
def landauWeakPairing (γ : ℝ) (f φ : V3 → ℝ) : ℝ :=
  ∫ p : V3 × V3, landauWeakIntegrand γ f φ p

/-- Logarithmic weak Landau integrand
`-½ f(v) f(w) ⟨∇φ(v) - ∇φ(w), a^γ(v - w) (∇ log f(v) - ∇ log f(w))⟩`. -/
def landauLogWeakIntegrand (γ : ℝ) (f φ : V3 → ℝ) (p : V3 × V3) : ℝ :=
  -(2⁻¹ : ℝ) * (f p.1 * f p.2) *
    ⟪gradient φ p.1 - gradient φ p.2,
      landauMatrixVec γ (p.1 - p.2)
        (gradient (fun v => Real.log (f v)) p.1 - gradient (fun v => Real.log (f v)) p.2)⟫

/-- The logarithmic weak Landau pairing (agreeing with `landauWeakPairing` when `f > 0`). -/
def landauLogWeakPairing (γ : ℝ) (f φ : V3 → ℝ) : ℝ :=
  ∫ p : V3 × V3, landauLogWeakIntegrand γ f φ p

/-! ### Symmetry, logarithmic form, and divergence-form bridge -/

theorem landauMatrixVec_neg_left (γ : ℝ) (z ξ : V3) :
    landauMatrixVec γ (-z) ξ = landauMatrixVec γ z ξ := by
  simp [landauMatrixVec]

theorem landauMatrixVec_neg_right (γ : ℝ) (z ξ : V3) :
    landauMatrixVec γ z (-ξ) = -landauMatrixVec γ z ξ := by
  rw [landauMatrixVec_eq, landauMatrixVec_eq, inner_neg_right, smul_neg, neg_smul, sub_neg_eq_add]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem landauFlux_swap (γ : ℝ) (f : V3 → ℝ) (p : V3 × V3) :
    landauFlux γ f p.swap = -landauFlux γ f p := by
  unfold landauFlux
  simp only [Prod.fst_swap, Prod.snd_swap]
  have h1 : p.2 - p.1 = -(p.1 - p.2) := by abel
  have h2 : f p.1 • gradient f p.2 - f p.2 • gradient f p.1 =
      -(f p.2 • gradient f p.1 - f p.1 • gradient f p.2) := by abel
  rw [h1, h2, landauMatrixVec_neg_left, landauMatrixVec_neg_right]

theorem landauWeakIntegrand_swap (γ : ℝ) (f φ : V3 → ℝ) (p : V3 × V3) :
    landauWeakIntegrand γ f φ p.swap = landauWeakIntegrand γ f φ p := by
  unfold landauWeakIntegrand
  rw [landauFlux_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have h : gradient φ p.2 - gradient φ p.1 = -(gradient φ p.1 - gradient φ p.2) := by abel
  rw [h, inner_neg_left, inner_neg_right, neg_neg]

theorem gradient_log_eq {f : V3 → ℝ} {v : V3} (hf : DifferentiableAt ℝ f v) (hpos : f v ≠ 0) :
    gradient (fun w => Real.log (f w)) v = (f v)⁻¹ • gradient f v := by
  have hg := hf.hasGradientAt
  have hlog : HasGradientAt (fun w => Real.log (f w)) ((f v)⁻¹ • gradient f v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := (Real.hasDerivAt_log hpos).comp_hasFDerivAt v hg.hasFDerivAt
    refine hd.congr_fderiv (map_smul (InnerProductSpace.toDual ℝ V3) (f v)⁻¹ (gradient f v)).symm
  exact hlog.gradient

theorem landauFlux_eq_log {γ : ℝ} {f : V3 → ℝ} {p : V3 × V3}
    (hf1 : DifferentiableAt ℝ f p.1) (hf2 : DifferentiableAt ℝ f p.2)
    (hp1 : f p.1 ≠ 0) (hp2 : f p.2 ≠ 0) :
    landauFlux γ f p = (f p.1 * f p.2) •
      landauMatrixVec γ (p.1 - p.2)
        (gradient (fun v => Real.log (f v)) p.1 - gradient (fun v => Real.log (f v)) p.2) := by
  unfold landauFlux
  rw [gradient_log_eq hf1 hp1, gradient_log_eq hf2 hp2]
  have h : (f p.1 * f p.2) • ((f p.1)⁻¹ • gradient f p.1 - (f p.2)⁻¹ • gradient f p.2) =
      f p.2 • gradient f p.1 - f p.1 • gradient f p.2 := by
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : f p.1 * f p.2 * (f p.1)⁻¹ = f p.2 := by field_simp
    have h2 : f p.1 * f p.2 * (f p.2)⁻¹ = f p.1 := by field_simp
    rw [h1, h2]
  rw [← h, landauMatrixVec_eq, landauMatrixVec_eq, real_inner_smul_right]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem landauWeakIntegrand_eq_log {γ : ℝ} {f φ : V3 → ℝ} {p : V3 × V3}
    (hf1 : DifferentiableAt ℝ f p.1) (hf2 : DifferentiableAt ℝ f p.2)
    (hp1 : f p.1 ≠ 0) (hp2 : f p.2 ≠ 0) :
    landauWeakIntegrand γ f φ p = landauLogWeakIntegrand γ f φ p := by
  unfold landauWeakIntegrand landauLogWeakIntegrand
  rw [landauFlux_eq_log hf1 hf2 hp1 hp2, real_inner_smul_right]
  ring

theorem landauWeakPairing_eq_log {γ : ℝ} {f φ : V3 → ℝ}
    (hf : Differentiable ℝ f) (hpos : ∀ v, f v ≠ 0) :
    landauWeakPairing γ f φ = landauLogWeakPairing γ f φ :=
  integral_congr_ae (ae_of_all _ fun p =>
    landauWeakIntegrand_eq_log (hf p.1) (hf p.2) (hpos p.1) (hpos p.2))

/-- Bridge between the symmetrized weak formulation and the unsymmetrized divergence-form pairing
`-∬ ⟨∇φ(v), a^γ(v - w) (f(w) ∇f(v) - f(v) ∇f(w))⟩ dv dw`. -/
theorem landauWeakPairing_eq_neg_integral_flux {γ : ℝ} {f φ : V3 → ℝ}
    (hint : Integrable (fun p : V3 × V3 => ⟪gradient φ p.1, landauFlux γ f p⟫)) :
    landauWeakPairing γ f φ =
      -∫ p : V3 × V3, ⟪gradient φ p.1, landauFlux γ f p⟫ := by
  let eSwap : V3 × V3 ≃ᵐ V3 × V3 := MeasurableEquiv.prodComm
  have hswap_mp : MeasurePreserving eSwap volume volume := Measure.measurePreserving_swap
  have hswap : Integrable (fun p : V3 × V3 => ⟪gradient φ p.2, landauFlux γ f p⟫) := by
    have hs := hswap_mp.integrable_comp_emb eSwap.measurableEmbedding |>.2 hint
    refine hs.neg.congr (ae_of_all _ fun p => ?_)
    change -⟪gradient φ p.2, landauFlux γ f p.swap⟫ = _
    rw [landauFlux_swap, inner_neg_right, neg_neg]
  have heq_int : ∫ p : V3 × V3, ⟪gradient φ p.2, landauFlux γ f p⟫ =
      -∫ p : V3 × V3, ⟪gradient φ p.1, landauFlux γ f p⟫ := by
    rw [← hswap_mp.integral_comp'
      (g := fun p : V3 × V3 => ⟪gradient φ p.1, landauFlux γ f p⟫)]
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    change ⟪gradient φ p.2, landauFlux γ f p⟫ = -⟪gradient φ p.2, landauFlux γ f p.swap⟫
    rw [landauFlux_swap, inner_neg_right, neg_neg]
  unfold landauWeakPairing landauWeakIntegrand
  have hsplit : (fun p : V3 × V3 => -(2⁻¹ : ℝ) * ⟪gradient φ p.1 - gradient φ p.2, landauFlux γ f p⟫) =
      fun p : V3 × V3 => -(2⁻¹ : ℝ) * (⟪gradient φ p.1, landauFlux γ f p⟫ -
        ⟪gradient φ p.2, landauFlux γ f p⟫) := by
    ext p; rw [inner_sub_left]
  rw [hsplit, integral_const_mul, integral_sub hint hswap, heq_int]
  ring

/-! ### Exact conservation laws -/

theorem gradient_const_val (c : ℝ) (v : V3) : gradient (fun _ : V3 => c) v = 0 := by
  simp [(hasGradientAt_const v c).gradient]

theorem gradient_inner_val (b v : V3) : gradient (fun w : V3 => ⟪b, w⟫) v = b := by
  have h : HasGradientAt (fun w : V3 => ⟪b, w⟫) b v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ b).hasFDerivAt
  exact h.gradient

theorem gradient_norm_sq_val (v : V3) : gradient (fun w : V3 => ‖w‖ ^ 2) v = (2 : ℝ) • v := by
  have h : HasGradientAt (fun w : V3 => ‖w‖ ^ 2) ((2 : ℝ) • v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd := hasFDerivAt_norm_sq v
    convert hd using 1
    ext x
    simp [InnerProductSpace.toDual_apply_apply]
  exact h.gradient

theorem gradient_collisionInvariant (a : ℝ) (b : V3) (c : ℝ) (v : V3) :
    gradient (fun w : V3 => a + ⟪b, w⟫ + c * ‖w‖ ^ 2) v = b + (2 * c) • v := by
  have h1 : HasGradientAt (fun _ : V3 => a) 0 v := hasGradientAt_const v a
  have h2 : HasGradientAt (fun w : V3 => ⟪b, w⟫) b v := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ b).hasFDerivAt
  have h3 : HasGradientAt (fun w : V3 => c * ‖w‖ ^ 2) ((2 * c) • v) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasFDerivAt_norm_sq v).const_mul c using 1
    ext x
    simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  have hsum : HasGradientAt (fun w : V3 => a + ⟪b, w⟫ + c * ‖w‖ ^ 2) (b + (2 * c) • v) v := by
    rw [hasGradientAt_iff_hasFDerivAt] at h1 h2 h3 ⊢
    refine ((h1.add h2).add h3).congr_fderiv ?_
    ext x
    simp
  exact hsum.gradient

/-- Every affine-plus-quadratic collision invariant `a + ⟨b, v⟩ + c ‖v‖²` annihilates the weak
Landau integrand pointwise. -/
theorem landauWeakIntegrand_collisionInvariant (γ : ℝ) (f : V3 → ℝ)
    (a : ℝ) (b : V3) (c : ℝ) (p : V3 × V3) :
    landauWeakIntegrand γ f (fun w => a + ⟪b, w⟫ + c * ‖w‖ ^ 2) p = 0 := by
  unfold landauWeakIntegrand landauFlux
  rw [gradient_collisionInvariant, gradient_collisionInvariant]
  have hsub : b + (2 * c) • p.1 - (b + (2 * c) • p.2) = (2 * c) • (p.1 - p.2) := by
    rw [smul_sub]; abel
  rw [hsub, real_inner_smul_left]
  set ξ : V3 := f p.2 • gradient f p.1 - f p.1 • gradient f p.2
  have horth : ⟪p.1 - p.2, landauMatrixVec γ (p.1 - p.2) ξ⟫ = 0 := by
    rw [landauMatrixVec_eq, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [horth, mul_zero, mul_zero]

/-- **Exact conservation of all collision invariants** (mass, momentum, and kinetic energy). -/
theorem landauWeakPairing_collisionInvariant (γ : ℝ) (f : V3 → ℝ) (a : ℝ) (b : V3) (c : ℝ) :
    landauWeakPairing γ f (fun w => a + ⟪b, w⟫ + c * ‖w‖ ^ 2) = 0 := by
  simp [landauWeakPairing, landauWeakIntegrand_collisionInvariant]

/-- **Conservation of mass:** `⟨Q_L^γ(f, f), 1⟩ = 0`. -/
theorem landauWeakPairing_const (γ : ℝ) (f : V3 → ℝ) (a : ℝ) :
    landauWeakPairing γ f (fun _ => a) = 0 := by
  simpa using landauWeakPairing_collisionInvariant γ f a 0 0

/-- **Conservation of momentum** along any direction `b ∈ ℝ³`: `⟨Q_L^γ(f, f), ⟨b, ·⟩⟩ = 0`. -/
theorem landauWeakPairing_inner (γ : ℝ) (f : V3 → ℝ) (b : V3) :
    landauWeakPairing γ f (fun w => ⟪b, w⟫) = 0 := by
  simpa using landauWeakPairing_collisionInvariant γ f 0 b 0

/-- **Conservation of coordinate momentum:** `⟨Q_L^γ(f, f), v ↦ v_i⟩ = 0`. -/
theorem landauWeakPairing_coord (γ : ℝ) (f : V3 → ℝ) (i : Fin 3) :
    landauWeakPairing γ f (fun w => w i) = 0 := by
  have heq : (fun w : V3 => w i) = fun w : V3 => ⟪EuclideanSpace.single i 1, w⟫ := by
    ext w
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [heq]
  exact landauWeakPairing_inner γ f _

/-- **Conservation of kinetic energy:** `⟨Q_L^γ(f, f), ‖·‖²⟩ = 0`. -/
theorem landauWeakPairing_norm_sq (γ : ℝ) (f : V3 → ℝ) :
    landauWeakPairing γ f (fun w => ‖w‖ ^ 2) = 0 := by
  simpa using landauWeakPairing_collisionInvariant γ f 0 0 1

/-! ### Galilean (translation) and orthogonal (`O(3)`) invariance -/

theorem gradient_comp_sub (g : V3 → ℝ) (u v : V3) :
    gradient (fun w => g (w - u)) v = gradient g (v - u) := by
  by_cases h : DifferentiableAt ℝ g (v - u)
  · have hg : HasGradientAt (fun w => g (w - u)) (gradient g (v - u)) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := h.hasGradientAt.hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const u)
      refine hd.congr_fderiv ?_
      ext x
      simp
    exact hg.gradient
  · have h' : ¬ DifferentiableAt ℝ (fun w => g (w - u)) v := by
      intro hd
      have hd' : DifferentiableAt ℝ (fun w => g (w - u)) (id (v - u) + u) := by
        simpa [sub_add_cancel] using hd
      have hc := hd'.comp (v - u) ((differentiableAt_id).add_const u)
      exact h (by simpa [Function.comp_def, add_sub_cancel_right] using hc)
    simp [gradient, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h']

theorem gradient_comp_linearIsometryEquiv (O : V3 ≃ₗᵢ[ℝ] V3) (g : V3 → ℝ) (v : V3) :
    gradient (fun w => g (O w)) v = O.symm (gradient g (O v)) := by
  by_cases h : DifferentiableAt ℝ g (O v)
  · have hg : HasGradientAt (fun w => g (O w)) (O.symm (gradient g (O v))) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hd := h.hasGradientAt.hasFDerivAt.comp v O.toContinuousLinearMap.hasFDerivAt
      refine hd.congr_fderiv ?_
      ext x
      change ⟪gradient g (O v), O x⟫ = ⟪O.symm (gradient g (O v)), x⟫
      rw [← O.inner_map_map (O.symm (gradient g (O v))) x, O.apply_symm_apply]
    exact hg.gradient
  · have h' : ¬ DifferentiableAt ℝ (fun w => g (O w)) v := by
      intro hd
      have hd' : DifferentiableAt ℝ (fun w => g (O w))
          (O.symm.toContinuousLinearMap (O v)) := by
        simpa using hd
      have hc := hd'.comp (O v) O.symm.toContinuousLinearMap.differentiableAt
      exact h (by simpa [Function.comp_def] using hc)
    simp [gradient, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h']

/-- **Galilean (translation) invariance** of the weak Landau pairing. -/
theorem landauWeakPairing_translate (γ : ℝ) (f φ : V3 → ℝ) (u : V3) :
    landauWeakPairing γ (fun w => f (w - u)) (fun w => φ (w - u)) =
      landauWeakPairing γ f φ := by
  unfold landauWeakPairing landauWeakIntegrand landauFlux
  let e : V3 × V3 ≃ᵐ V3 × V3 :=
    (MeasurableEquiv.addRight u).prodCongr (MeasurableEquiv.addRight u)
  have he : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume u).prod (measurePreserving_add_right volume u)
  rw [← he.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hsub : p.1 + u - (p.2 + u) = p.1 - p.2 := by abel
  have hep : e p = (p.1 + u, p.2 + u) := rfl
  dsimp only
  rw [hep]
  simp only [gradient_comp_sub, add_sub_cancel_right, hsub]

theorem landauMatrixVec_linearIsometryEquiv (γ : ℝ) (O : V3 ≃ₗᵢ[ℝ] V3) (z ξ : V3) :
    landauMatrixVec γ (O z) (O ξ) = O (landauMatrixVec γ z ξ) := by
  rw [landauMatrixVec_eq, landauMatrixVec_eq, O.norm_map, O.inner_map_map,
    O.map_smul, O.map_sub, O.map_smul, O.map_smul]

/-- **Orthogonal (`O(3)`) invariance** of the weak Landau pairing. -/
theorem landauWeakPairing_linearIsometryEquiv (γ : ℝ) (f φ : V3 → ℝ) (O : V3 ≃ₗᵢ[ℝ] V3) :
    landauWeakPairing γ (fun w => f (O w)) (fun w => φ (O w)) =
      landauWeakPairing γ f φ := by
  unfold landauWeakPairing landauWeakIntegrand landauFlux
  have hO : MeasurePreserving O volume volume := O.measurePreserving
  let e : V3 × V3 ≃ᵐ V3 × V3 :=
    O.toHomeomorph.toMeasurableEquiv.prodCongr O.toHomeomorph.toMeasurableEquiv
  have hOO : MeasurePreserving e volume volume := hO.prod hO
  rw [← hOO.integral_comp'
    (g := fun p : V3 × V3 => -(2⁻¹ : ℝ) * ⟪gradient φ p.1 - gradient φ p.2,
      landauMatrixVec γ (p.1 - p.2) (f p.2 • gradient f p.1 - f p.1 • gradient f p.2)⟫)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hep : e p = (O p.1, O p.2) := rfl
  dsimp only
  rw [hep]
  simp only [gradient_comp_linearIsometryEquiv, ← O.symm.map_sub, ← O.symm.map_smul]
  have hsub : p.1 - p.2 = O.symm (O p.1 - O p.2) := by
    rw [O.symm.map_sub, O.symm_apply_apply, O.symm_apply_apply]
  have hmv := landauMatrixVec_linearIsometryEquiv γ O.symm (O p.1 - O p.2)
    (f (O p.2) • gradient f (O p.1) - f (O p.1) • gradient f (O p.2))
  rw [← hsub] at hmv
  rw [hmv, O.symm.inner_map_map]

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
