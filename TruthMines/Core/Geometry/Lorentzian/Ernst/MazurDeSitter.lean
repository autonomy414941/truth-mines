module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.ErnstEquations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cosmological (`Λ ≥ 0`) Mazur–de Sitter Divergence Identity

Generalizes `Ernst.mazur_identity_on` and `Ernst.current_conservation_iff`
to stationary axisymmetric Einstein spacetimes solving `Ric(g) = Λ g` (`Λ ≥ 0`).

In any circular orbit chart with common geometric area-volume weight `μ ≥ 0`
(for example `μ = ρ e^{2a}` in conformal rectangle coordinates on `[0, π]²`,
where `s = -2 Λ μ ≤ 0` for `Λ ≥ 0`):

1. The `SL(2, ℝ)/SO(2)` matrix current `J = Φ⁻¹ dΦ` satisfies
   `weightedDivergence e w J = sourceMatrix (s x) (u x)`
   if and only if the cosmological Ernst norm residual
   `normResidual e w f u x - (f x)² * s x = 0` and conservative twist residual
   `twistResidual e w f u x = 0` both vanish.
2. Comparing any two `C²` Ernst–de Sitter solutions `(f₁, u₁)` and `(f₂, u₂)`
   sharing the same orbit weights `(e, w)` and cosmological source `s`, the
   hyperbolic trace deviation `σ = trace(Φ₂ Φ₁⁻¹) - 2 = ((f₂ - f₁)² + (u₂ - u₁)²)/(f₁ f₂)`
   satisfies the exact Mazur–de Sitter divergence identity:
   `weightedLaplacian e w σ = -2 s (u₂ - u₁)² / (f₁ f₂) + ∑ i, w_i * ‖U₂ (J₂,i - J₁,i) U₁⁻¹‖_F²`.
3. For `Λ ≥ 0` (`s ≤ 0`) and nonnegative weights `w_i ≥ 0`, BOTH the coset
   Frobenius square AND the cosmological twist-difference term `-2 s (u₂ - u₁)² / (f₁ f₂)`
   are nonnegative (`4 Λ μ (u₂ - u₁)² / (f₁ f₂) ≥ 0`), making `σ` unconditionally
   subharmonic (`0 ≤ weightedLaplacian e w σ`) and strictly forcing `u₁ = u₂`
   wherever `Λ μ > 0` and `weightedLaplacian e w σ = 0`.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Matrix Set Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Matrix source on the right-hand side of `div(w J)` induced by a scalar
cosmological norm-equation source `s` (with `s = -2 Λ μ ≤ 0` for `Λ ≥ 0`, `μ ≥ 0`)
and vanishing conservative twist residual. -/
@[expose] public def sourceMatrix (s u : ℝ) : Mat :=
  !![-s, -(2 * u * s); 0, s]

/-- Scalar Ernst–de Sitter norm residual with cosmological source `s`
(`s = 0` recovers `normResidual`). -/
@[expose] public def einsteinNormResidual
    (e : ι → E) (w : ι → E → ℝ) (s f u : E → ℝ) (x : E) : ℝ :=
  normResidual e w f u x - (f x) ^ 2 * s x

/-- Exact relative trace of the cosmological source matrix difference
`sourceMatrix s u₂ - sourceMatrix s u₁` conjugated between `potential f₂ u₂`
and `inversePotential f₁ u₁`: yields `-2 s (u₂ - u₁)² / (f₁ f₂)` (`= +4 Λ μ (u₂ - u₁)² / (f₁ f₂) ≥ 0`
when `s = -2 Λ μ ≤ 0`). -/
public theorem trace_relative_source_eq {f₁ f₂ : ℝ} (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0)
    (s u₁ u₂ : ℝ) :
    trace (potential f₂ u₂ * (sourceMatrix s u₂ - sourceMatrix s u₁) *
      inversePotential f₁ u₁) =
      -(2 * s) * (u₂ - u₁) ^ 2 / (f₁ * f₂) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    potential, inversePotential, sourceMatrix]
  field_simp [h₁, h₂]
  ring

private theorem d_mul_mat (v : E) {A B : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    directional v (fun y => A y * B y) x =
      directional v A x * B x + A x * directional v B x := by
  unfold directional
  rw [fderiv_fun_mul' hA hB]
  exact add_comm _ _

private theorem d_sub_mat (v : E) {A B : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    directional v (fun y => A y - B y) x = directional v A x - directional v B x := by
  unfold directional
  rw [fderiv_fun_sub hA hB]
  rfl

private theorem d_trace_mat (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) :
    directional v (fun y => trace (A y)) x = trace (directional v A x) := by
  let L : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (α := ℝ) (n := Fin 2) (R := ℝ)).toContinuousLinearMap
  exact directional_compL v L hA

private theorem d_symm_mat (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x)
    (he : (fun y => (A y)ᵀ) =ᶠ[𝓝 x] A) : (directional v A x)ᵀ = directional v A x := by
  let T : Mat →L[ℝ] Mat := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact (directional_compL v T hA).symm.trans (directional_congr v he)

private theorem d_trace_sub_two_mat (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) :
    directional v (fun y => trace (A y) - 2) x = trace (directional v A x) := by
  let L : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (α := ℝ) (n := Fin 2) (R := ℝ)).toContinuousLinearMap
  have hh : DifferentiableAt ℝ (fun y => trace (A y)) x := L.differentiableAt.comp x hA
  unfold directional
  rw [fderiv_fun_sub hh (differentiableAt_const (2 : ℝ)), _root_.sub_apply]
  change directional v (fun y => trace (A y)) x - directional v (fun _ : E => (2 : ℝ)) x =
    trace (directional v A x)
  rw [directional_const, sub_zero, d_trace_mat v hA]

private theorem d_inverse_mat {A B : E → Mat} {x v : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hAB : (fun y => A y * B y) =ᶠ[𝓝 x] (fun _ => 1)) (hBA : B x * A x = 1) :
    directional v B x = -(B x * directional v A x * B x) := by
  have h := (directional_congr v hAB).trans (directional_const (1 : Mat))
  rw [d_mul_mat v hA hB] at h
  have h' := congrArg (fun T : Mat => B x * T) h
  rw [mul_add, ← Matrix.mul_assoc (B x) (directional v A x),
    ← Matrix.mul_assoc (B x) (A x), hBA, one_mul, mul_zero] at h'
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h')

private theorem derivative_relative_mat (v : E) {A₁ A₂ B₁ B₂ : E → Mat} {x : E}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x) (hB₁ : DifferentiableAt ℝ B₁ x)
    (h₁ : (fun y => A₁ y * B₁ y) =ᶠ[𝓝 x] (fun _ => 1))
    (h₁' : B₁ x * A₁ x = 1) (h₂ : A₂ x * B₂ x = 1) :
    directional v (fun y => A₂ y * B₁ y) x =
      A₂ x * (B₂ x * directional v A₂ x - B₁ x * directional v A₁ x) * B₁ x := by
  rw [d_mul_mat v hA₂ hB₁, d_inverse_mat hA₁ hB₁ h₁ h₁', mul_sub, sub_mul,
    ← Matrix.mul_assoc (A₂ x) (B₂ x), h₂, one_mul]
  noncomm_ring

private theorem potential_inverse_pair_mat {f : ℝ} (hf : f ≠ 0) (u : ℝ) :
    potential f u * inversePotential f u = 1 ∧ inversePotential f u * potential f u = 1 := by
  rw [← potential_inv hf]
  have hu : IsUnit (potential f u).det := by rw [potential_det hf]; exact isUnit_one
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

private theorem left_current_adjoint_mat (A B H : Mat) (hA : Aᵀ = A)
    (hH : Hᵀ = H) (hAB : A * B = 1) :
    A * (B * H) = (B * H)ᵀ * A := by
  have hAtBt : Bᵀ * A = 1 := by
    rw [← hA, ← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  rw [← Matrix.mul_assoc A B H, hAB, one_mul, Matrix.transpose_mul, hH, Matrix.mul_assoc, hAtBt, mul_one]

private theorem right_current_adjoint_mat (A B J : Mat) (hAB : A * B = 1) (hBA : B * A = 1)
    (hJ : A * J = Jᵀ * A) : J * B = B * Jᵀ := by
  calc
    _ = B * (A * J) * B := by rw [← Matrix.mul_assoc B A J, hBA, one_mul]
    _ = _ := by rw [hJ, Matrix.mul_assoc B, Matrix.mul_assoc Jᵀ A B, hAB, mul_one]

private theorem trace_current_cross_mat (A B J₁ J₂ D : Mat)
    (h₂ : A * J₂ = J₂ᵀ * A) (h₁ : J₁ * B = B * J₁ᵀ) :
    trace ((A * J₂) * D * B - A * D * J₁ * B) = trace (A * D * B * (J₂ - J₁)ᵀ) := by
  rw [Matrix.transpose_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h₂]
  congr 1
  · rw [Matrix.mul_assoc (J₂ᵀ) A D, Matrix.mul_assoc (J₂ᵀ) (A * D) B, Matrix.trace_mul_comm]
  · rw [Matrix.mul_assoc (A * D) J₁ B, h₁, ← Matrix.mul_assoc]

private theorem trace_weighted_leibniz_mat {A B K : E → Mat} {x v : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (hK : DifferentiableAt ℝ K x)
    (J₁ J₂ D : Mat) (weight : ℝ)
    (hdA : directional v A x = A x * J₂)
    (hdB : directional v B x = -(J₁ * B x))
    (hKx : K x = weight • D)
    (h₂ : A x * J₂ = J₂ᵀ * A x) (h₁ : J₁ * B x = B x * J₁ᵀ) :
    directional v (fun y => trace (A y * K y * B y)) x =
      trace (A x * directional v K x * B x) + weight * trace (A x * D * B x * (J₂ - J₁)ᵀ) := by
  have hAK : DifferentiableAt ℝ (fun y => A y * K y) x := hA.mul hK
  have hAKB : DifferentiableAt ℝ (fun y => A y * K y * B y) x := hAK.mul hB
  rw [d_trace_mat v hAKB, d_mul_mat v hAK hB, d_mul_mat v hA hK, hdA, hdB]
  let S := directional v K x
  let a := A x
  let b := B x
  have hm : ((a * J₂ * K x + a * S) * b + a * K x * -(J₁ * b)) =
      a * S * b + (a * J₂ * K x * b - a * K x * J₁ * b) := by noncomm_ring
  rw [hm, hKx, Matrix.trace_add]
  have hsm :
      (a * J₂ * (weight • D) * b - a * (weight • D) * J₁ * b) =
        weight • (a * J₂ * D * b - a * D * J₁ * b) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hsm, Matrix.trace_smul, trace_current_cross_mat a b J₁ J₂ D h₂ h₁]
  rfl

omit [Fintype ι] in
private theorem diff_weighted_current_mat (e : ι → E) (w : ι → E → ℝ) {A B : E → Mat} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hB : DifferentiableAt ℝ B x)
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (i : ι) :
    DifferentiableAt ℝ (fun y => w i y • (B y * directional (e i) A y)) x :=
  (hw i).smul (hB.mul ((directional_contDiffAt (n := 1) (e i) hA).differentiableAt (by simp)))

/-- The exact Mazur–de Sitter identity for any pair of `C²` Ernst–de Sitter
solutions `(f₁, u₁)` and `(f₂, u₂)` sharing the same orbit weights `(e, w)` and
cosmological scalar source `s` (`div(w J_k) = sourceMatrix s u_k`). -/
public theorem mazur_de_sitter_identity_on
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (s f₁ u₁ f₂ u₂ : E → ℝ)
    (hf₁ : ContDiffOn ℝ 2 f₁ U) (hu₁ : ContDiffOn ℝ 2 u₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hp₁ : ∀ x ∈ U, 0 < f₁ x) (hp₂ : ∀ x ∈ U, 0 < f₂ x)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (h₁ : ∀ x ∈ U, weightedDivergence e w (current e f₁ u₁) x = sourceMatrix (s x) (u₁ x))
    (h₂ : ∀ x ∈ U, weightedDivergence e w (current e f₂ u₂) x = sourceMatrix (s x) (u₂ x))
    {x : E} (hx : x ∈ U) :
    weightedLaplacian e w (deviation f₁ u₁ f₂ u₂) x =
      -(2 * s x) * (u₂ x - u₁ x) ^ 2 / (f₁ x * f₂ x) +
      ∑ i, w i x * squareEnergy
        (upperFactor (f₂ x) (u₂ x) * (current e f₂ u₂ i x - current e f₁ u₁ i x) *
          inverseUpperFactor (f₁ x) (u₁ x)) := by
  let A₁ (y : E) := potential (f₁ y) (u₁ y)
  let A₂ (y : E) := potential (f₂ y) (u₂ y)
  let B₁ (y : E) := inversePotential (f₁ y) (u₁ y)
  let B₂ (y : E) := inversePotential (f₂ y) (u₂ y)
  let J₁ := current e f₁ u₁
  let J₂ := current e f₂ u₂
  let K (i : ι) (y : E) := w i y • (J₂ i y - J₁ i y)
  let d₀ := deviation f₁ u₁ f₂ u₂
  have hA₁ (y : E) (hy : y ∈ U) : ContDiffAt ℝ 2 A₁ y :=
    potential_contDiffAt (hf₁.contDiffAt (hU.mem_nhds hy)) (hu₁.contDiffAt (hU.mem_nhds hy))
      (ne_of_gt (hp₁ y hy))
  have hA₂ (y : E) (hy : y ∈ U) : ContDiffAt ℝ 2 A₂ y :=
    potential_contDiffAt (hf₂.contDiffAt (hU.mem_nhds hy)) (hu₂.contDiffAt (hU.mem_nhds hy))
      (ne_of_gt (hp₂ y hy))
  have hB₁ (y : E) (hy : y ∈ U) : DifferentiableAt ℝ B₁ y :=
    (inversePotential_contDiffAt (hf₁.contDiffAt (hU.mem_nhds hy)) (hu₁.contDiffAt (hU.mem_nhds hy))
      (ne_of_gt (hp₁ y hy))).differentiableAt (by decide)
  have hAB₁ (y : E) (hy : y ∈ U) : A₁ y * B₁ y = 1 ∧ B₁ y * A₁ y = 1 :=
    potential_inverse_pair_mat (ne_of_gt (hp₁ y hy)) (u₁ y)
  have hAB₂ (y : E) (hy : y ∈ U) : A₂ y * B₂ y = 1 ∧ B₂ y * A₂ y = 1 :=
    potential_inverse_pair_mat (ne_of_gt (hp₂ y hy)) (u₂ y)
  have hEv₁ (y : E) (hy : y ∈ U) : (fun z => A₁ z * B₁ z) =ᶠ[𝓝 y] (fun _ => 1) :=
    Filter.Eventually.mono (hU.mem_nhds hy) fun z hz => (hAB₁ z hz).1
  have hW (i : ι) : DifferentiableAt ℝ (w i) x := (hw i).differentiableAt (hU.mem_nhds hx)
  have hW₁ (i : ι) : DifferentiableAt ℝ (fun y => w i y • J₁ i y) x :=
    diff_weighted_current_mat e w (hA₁ x hx) (hB₁ x hx) hW i
  have hW₂ (i : ι) : DifferentiableAt ℝ (fun y => w i y • J₂ i y) x :=
    diff_weighted_current_mat e w (hA₂ x hx)
      ((inversePotential_contDiffAt (hf₂.contDiffAt (hU.mem_nhds hx))
        (hu₂.contDiffAt (hU.mem_nhds hx)) (ne_of_gt (hp₂ x hx))).differentiableAt (by decide))
      hW i
  have hK (i : ι) : DifferentiableAt ℝ (K i) x := by
    have hd : DifferentiableAt ℝ (fun y => w i y • J₂ i y - w i y • J₁ i y) x :=
      (hW₂ i).sub (hW₁ i)
    convert hd using 1
    funext y
    exact smul_sub _ _ _
  have hFlux (i : ι) :
      (fun y => w i y • directional (e i) d₀ y) =ᶠ[𝓝 x]
        (fun y => trace (A₂ y * K i y * B₁ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hd₁ := (hA₁ y hy).differentiableAt (by decide)
    have hd₂ := (hA₂ y hy).differentiableAt (by decide)
    have hd : DifferentiableAt ℝ (fun z => A₂ z * B₁ z) y := hd₂.mul (hB₁ y hy)
    change w i y • directional (e i) (fun z => trace (A₂ z * B₁ z) - 2) y =
      trace (A₂ y * (w i y • (J₂ i y - J₁ i y)) * B₁ y)
    rw [d_trace_sub_two_mat (e i) hd,
      derivative_relative_mat (e i) hd₁ hd₂ (hB₁ y hy) (hEv₁ y hy) (hAB₁ y hy).2 (hAB₂ y hy).1]
    change w i y • trace (A₂ y * (J₂ i y - J₁ i y) * B₁ y) = _
    rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul]
  have hTrace (i : ι) :
      directional (e i) (fun y => trace (A₂ y * K i y * B₁ y)) x =
        trace (A₂ x * directional (e i) (K i) x * B₁ x) +
          w i x * squareEnergy
            (upperFactor (f₂ x) (u₂ x) * (J₂ i x - J₁ i x) * inverseUpperFactor (f₁ x) (u₁ x)) := by
    have hd₁ := (hA₁ x hx).differentiableAt (by decide)
    have hd₂ := (hA₂ x hx).differentiableAt (by decide)
    have hsym₁ : (A₁ x)ᵀ = A₁ x := (potential_isSymm _ _).eq
    have hsym₂ : (A₂ x)ᵀ = A₂ x := (potential_isSymm _ _).eq
    have hS₁ : (directional (e i) A₁ x)ᵀ = directional (e i) A₁ x :=
      d_symm_mat (e i) hd₁ (Eventually.of_forall fun y => (potential_isSymm _ _).eq)
    have hS₂ : (directional (e i) A₂ x)ᵀ = directional (e i) A₂ x :=
      d_symm_mat (e i) hd₂ (Eventually.of_forall fun y => (potential_isSymm _ _).eq)
    have hleft₁ : A₁ x * J₁ i x = (J₁ i x)ᵀ * A₁ x :=
      left_current_adjoint_mat _ _ _ hsym₁ hS₁ (hAB₁ x hx).1
    have hleft₂ : A₂ x * J₂ i x = (J₂ i x)ᵀ * A₂ x :=
      left_current_adjoint_mat _ _ _ hsym₂ hS₂ (hAB₂ x hx).1
    have hright₁ := right_current_adjoint_mat _ _ _ (hAB₁ x hx).1 (hAB₁ x hx).2 hleft₁
    have hDA : directional (e i) A₂ x = A₂ x * J₂ i x := by
      change _ = A₂ x * (B₂ x * directional (e i) A₂ x)
      rw [← Matrix.mul_assoc, (hAB₂ x hx).1, one_mul]
    have hDB : directional (e i) B₁ x = -(J₁ i x * B₁ x) :=
      d_inverse_mat hd₁ (hB₁ x hx) (hEv₁ x hx) (hAB₁ x hx).2
    rw [trace_weighted_leibniz_mat hd₂ (hB₁ x hx) (hK i) (J₁ i x) (J₂ i x) (J₂ i x - J₁ i x)
      (w i x) hDA hDB rfl hleft₂ hright₁]
    change _ + w i x * trace (potential (f₂ x) (u₂ x) * (J₂ i x - J₁ i x) *
      inversePotential (f₁ x) (u₁ x) * (J₂ i x - J₁ i x)ᵀ) = _
    rw [relative_current_trace_eq_squares (hp₁ x hx) (hp₂ x hx)]
  have hKSum : ∑ i, directional (e i) (K i) x =
      sourceMatrix (s x) (u₂ x) - sourceMatrix (s x) (u₁ x) := calc
    _ = ∑ i, (directional (e i) (fun y => w i y • J₂ i y) x -
      directional (e i) (fun y => w i y • J₁ i y) x) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [K, smul_sub]
        exact d_sub_mat (e i) (hW₂ i) (hW₁ i)
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      change weightedDivergence e w J₂ x - weightedDivergence e w J₁ x = _
      rw [h₂ x hx, h₁ x hx]
  have hTraceSum : ∑ i, trace (A₂ x * directional (e i) (K i) x * B₁ x) =
      -(2 * s x) * (u₂ x - u₁ x) ^ 2 / (f₁ x * f₂ x) := calc
    _ = trace (∑ i, A₂ x * directional (e i) (K i) x * B₁ x) := (Matrix.trace_sum _ _).symm
    _ = trace (A₂ x * (∑ i, directional (e i) (K i) x) * B₁ x) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      rw [hKSum]
      exact trace_relative_source_eq (ne_of_gt (hp₁ x hx)) (ne_of_gt (hp₂ x hx))
        (s x) (u₁ x) (u₂ x)
  unfold weightedLaplacian weightedDivergence
  simp only [show deviation f₁ u₁ f₂ u₂ = d₀ from rfl]
  simp_rw [fun i => directional_congr (e i) (hFlux i), hTrace, Finset.sum_add_distrib, hTraceSum]
  rfl

/-- Nonnegativity (subharmonicity of the Mazur deviation `σ`) for `Λ ≥ 0`
(`s x ≤ 0`) and nonnegative orbit-space weights `0 ≤ w i x`. -/
public theorem mazur_de_sitter_subharmonic_on
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (s f₁ u₁ f₂ u₂ : E → ℝ)
    (hf₁ : ContDiffOn ℝ 2 f₁ U) (hu₁ : ContDiffOn ℝ 2 u₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hp₁ : ∀ x ∈ U, 0 < f₁ x) (hp₂ : ∀ x ∈ U, 0 < f₂ x)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (h₁ : ∀ x ∈ U, weightedDivergence e w (current e f₁ u₁) x = sourceMatrix (s x) (u₁ x))
    (h₂ : ∀ x ∈ U, weightedDivergence e w (current e f₂ u₂) x = sourceMatrix (s x) (u₂ x))
    {x : E} (hx : x ∈ U) (hs : s x ≤ 0) (hweight : ∀ i, 0 ≤ w i x) :
    0 ≤ weightedLaplacian e w (deviation f₁ u₁ f₂ u₂) x := by
  rw [mazur_de_sitter_identity_on e w hU s f₁ u₁ f₂ u₂ hf₁ hu₁ hf₂ hu₂ hp₁ hp₂ hw h₁ h₂ hx]
  have hterm₁ : 0 ≤ -(2 * s x) * (u₂ x - u₁ x) ^ 2 / (f₁ x * f₂ x) := by
    apply div_nonneg
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact mul_nonneg (hp₁ x hx).le (hp₂ x hx).le
  have hterm₂ : 0 ≤ ∑ i, w i x * squareEnergy
      (upperFactor (f₂ x) (u₂ x) * (current e f₂ u₂ i x - current e f₁ u₁ i x) *
        inverseUpperFactor (f₁ x) (u₁ x)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hweight i) (squareEnergy_nonneg _))
  linarith

/-- Strict cosmological twist rigidity for `Λ > 0` (`s x < 0`): wherever
`weightedLaplacian e w σ ≤ 0` (e.g. at an interior maximum or when `σ ≡ 0`),
the two twist potentials must agree (`u₂ x = u₁ x`) pointwise. -/
public theorem mazur_de_sitter_twist_eq_of_laplacian_nonpos
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (s f₁ u₁ f₂ u₂ : E → ℝ)
    (hf₁ : ContDiffOn ℝ 2 f₁ U) (hu₁ : ContDiffOn ℝ 2 u₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hp₁ : ∀ x ∈ U, 0 < f₁ x) (hp₂ : ∀ x ∈ U, 0 < f₂ x)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (h₁ : ∀ x ∈ U, weightedDivergence e w (current e f₁ u₁) x = sourceMatrix (s x) (u₁ x))
    (h₂ : ∀ x ∈ U, weightedDivergence e w (current e f₂ u₂) x = sourceMatrix (s x) (u₂ x))
    {x : E} (hx : x ∈ U) (hs : s x < 0) (hweight : ∀ i, 0 ≤ w i x)
    (hlap : weightedLaplacian e w (deviation f₁ u₁ f₂ u₂) x ≤ 0) :
    u₂ x = u₁ x := by
  rw [mazur_de_sitter_identity_on e w hU s f₁ u₁ f₂ u₂ hf₁ hu₁ hf₂ hu₂ hp₁ hp₂ hw h₁ h₂ hx] at hlap
  have hterm₂ : 0 ≤ ∑ i, w i x * squareEnergy
      (upperFactor (f₂ x) (u₂ x) * (current e f₂ u₂ i x - current e f₁ u₁ i x) *
        inverseUpperFactor (f₁ x) (u₁ x)) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hweight i) (squareEnergy_nonneg _))
  have hle : -(2 * s x) * (u₂ x - u₁ x) ^ 2 / (f₁ x * f₂ x) ≤ 0 := by linarith
  have hfprod : 0 < f₁ x * f₂ x := mul_pos (hp₁ x hx) (hp₂ x hx)
  have hnum_le : -(2 * s x) * (u₂ x - u₁ x) ^ 2 ≤ 0 := by
    by_contra! hpos
    exact not_lt_of_ge hle (div_pos hpos hfprod)
  have hspos : 0 < -(2 * s x) := by linarith
  have hsq : (u₂ x - u₁ x) ^ 2 = 0 := by
    nlinarith [sq_nonneg (u₂ x - u₁ x)]
  linarith [sq_eq_zero_iff.mp hsq]

/-! ### Equivalence between cosmological matrix-current source and scalar Ernst–de Sitter residuals -/

private def logFluxDS (e : ι → E) (f : E → ℝ) (i : ι) (x : E) : ℝ :=
  directional (e i) f x / f x

private theorem dr_inv_ds (v : E) {a : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (h : a x ≠ 0) :
    directional v (fun y => (a y)⁻¹) x = -(directional v a x) / (a x) ^ 2 := by
  change (fderiv ℝ (Inv.inv ∘ a) x) v = _
  rw [((hasFDerivAt_inv' (𝕜 := ℝ) h).comp x ha.hasFDerivAt).fderiv]
  change -((a x)⁻¹ * directional v a x * (a x)⁻¹) = _
  field_simp

private theorem diff_div_ds {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (h : b x ≠ 0) :
    DifferentiableAt ℝ (fun y => a y / b y) x := by
  have hi : DifferentiableAt ℝ (fun y => (b y)⁻¹) x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hb
  simp only [div_eq_mul_inv]
  exact ha.mul hi

private theorem dr_div_ds (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (h : b x ≠ 0) :
    directional v (fun y => a y / b y) x =
      (directional v a x * b x - a x * directional v b x) / (b x) ^ 2 := by
  simp_rw [div_eq_mul_inv]
  have hb' : DifferentiableAt ℝ (fun y => (b y)⁻¹) x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hb
  rw [directional_mul_real v ha hb', dr_inv_ds v hb h]
  field_simp
  ring

private theorem d_entry_ds (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) (i j : Fin 2) :
    directional v (fun y => A y i j) x = directional v A x i j :=
  directional_compL v (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap hA

private theorem potential_differentiableAt_ds {f u : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (h : f x ≠ 0) :
    DifferentiableAt ℝ (fun y => potential (f y) (u y)) x := by
  let a (y : E) := 1 / f y
  let b (y : E) := u y / f y
  let c (y : E) := f y + (u y) ^ 2 / f y
  let B (i j : Fin 2) : Mat := Matrix.single i j 1
  have he : (fun y => potential (f y) (u y)) = fun y =>
      (a y • B 0 0 + b y • B 0 1) + (b y • B 1 0 + c y • B 1 1) := by
    funext y; ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, B, potential]
  have ha : DifferentiableAt ℝ a x := diff_div_ds (a := fun _ => 1) (differentiableAt_const _) hf h
  have hb : DifferentiableAt ℝ b x := diff_div_ds hu hf h
  have hc : DifferentiableAt ℝ c x := hf.add (diff_div_ds (hu.pow 2) hf h)
  rw [he]
  exact ((ha.smul_const _).add (hb.smul_const _)).add ((hb.smul_const _).add (hc.smul_const _))

omit [Fintype ι] in
private theorem current_formula_ds (e : ι → E) {f u : E → ℝ} {x : E} (i : ι)
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (h : f x ≠ 0) :
    current e f u i x =
      let L := logFluxDS e f i x
      let K := twistFlux e f u i x
      !![-L - u x * K, ((f x)^2 - (u x)^2) * K - 2 * u x * L;
         K, L + u x * K] := by
  let P (y : E) := potential (f y) (u y)
  have hP : DifferentiableAt ℝ P x := potential_differentiableAt_ds hf hu h
  have h1 : DifferentiableAt ℝ (fun _ : E => (1 : ℝ)) x := differentiableAt_const _
  have d11 : directional (e i) P x 0 0 = -(directional (e i) f x) / (f x) ^ 2 := by
    rw [← d_entry_ds (e i) hP]; change directional (e i) (fun y => 1 / f y) x = _
    rw [dr_div_ds (e i) h1 hf h]; simp [directional]
  have d12 : directional (e i) P x 0 1 =
      (directional (e i) u x * f x - u x * directional (e i) f x) / (f x) ^ 2 := by
    rw [← d_entry_ds (e i) hP]; exact dr_div_ds (e i) hu hf h
  have d21 : directional (e i) P x 1 0 = directional (e i) P x 0 1 := by
    rw [← d_entry_ds (e i) hP, ← d_entry_ds (e i) hP]; rfl
  have d22 : directional (e i) P x 1 1 =
      directional (e i) f x +
        (2 * u x * directional (e i) u x * f x - (u x)^2 * directional (e i) f x) / (f x)^2 := by
    rw [← d_entry_ds (e i) hP]; change directional (e i) (fun y => f y + (u y)^2 / f y) x = _
    have hu₂ : DifferentiableAt ℝ (fun y => (u y)^2) x := hu.pow 2
    have hud : DifferentiableAt ℝ (fun y => (u y)^2 / f y) x := diff_div_ds hu₂ hf h
    rw [directional_add_real (e i) hf hud, dr_div_ds (e i) hu₂ hf h, directional_sq_real (e i) hu]
  unfold current
  change inversePotential (f x) (u x) * directional (e i) P x = _
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [inversePotential, Matrix.mul_apply, Fin.sum_univ_two, d11, d12, d21, d22, logFluxDS, twistFlux] <;>
    field_simp <;> ring

private theorem div_entry_ds (e : ι → E) (w : ι → E → ℝ) {J : ι → E → Mat} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hJ : ∀ i, DifferentiableAt ℝ (J i) x)
    (a b : Fin 2) :
    weightedDivergence e w J x a b =
      weightedDivergence e w (fun i y => J i y a b) x := by
  let L : Mat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  unfold weightedDivergence
  change L (∑ i, directional (e i) (fun y => w i y • J i y) x) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (d_entry_ds (e i) ((hw i).smul (hJ i)) a b).symm

private theorem div_add_ds (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y + B i y) x =
      weightedDivergence e w A x + weightedDivergence e w B x := by
  unfold weightedDivergence; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_add]; exact directional_add_real (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_sub_ds (e : ι → E) (w : ι → E → ℝ) {A B : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) :
    weightedDivergence e w (fun i y => A i y - B i y) x =
      weightedDivergence e w A x - weightedDivergence e w B x := by
  unfold weightedDivergence; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_sub]; exact directional_sub_real (e i) ((hw i).mul (hA i)) ((hw i).mul (hB i))

private theorem div_mul_ds (e : ι → E) (w : ι → E → ℝ) {a : E → ℝ} {J : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (ha : DifferentiableAt ℝ a x)
    (hJ : ∀ i, DifferentiableAt ℝ (J i) x) :
    weightedDivergence e w (fun i y => a y * J i y) x =
      a x * weightedDivergence e w J x + ∑ i, w i x * directional (e i) a x * J i x := by
  unfold weightedDivergence; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, mul_left_comm (w i _) (a _)]
  have h : DifferentiableAt ℝ (fun y => w i y * J i y) x := (hw i).mul (hJ i)
  rw [directional_mul_real (e i) ha h]; ring

private theorem div_neg_ds (e : ι → E) (w : ι → E → ℝ) {J : ι → E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hJ : ∀ i, DifferentiableAt ℝ (J i) x) :
    weightedDivergence e w (fun i y => -J i y) x = -weightedDivergence e w J x := by
  have hz : weightedDivergence e w (fun _ _ => (0 : ℝ)) x = 0 := by simp [weightedDivergence, directional]
  simpa only [zero_sub, hz] using
    div_sub_ds e w (A := fun _ _ => (0 : ℝ)) (B := J) hw (fun _ => differentiableAt_const _) hJ

private theorem div_log_add_twist_ds (e : ι → E) (w : ι → E → ℝ) {f u : E → ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hf : ContDiffAt ℝ 2 f x) (h : f x ≠ 0) :
    weightedDivergence e w (logFluxDS e f) x +
      ∑ i, w i x * directional (e i) u x * twistFlux e f u i x =
        normResidual e w f u x / (f x) ^ 2 := by
  have hf' := hf.differentiableAt (by decide)
  let a (y : E) := (f y)⁻¹
  have ha : DifferentiableAt ℝ a x := (differentiableAt_inv (𝕜 := ℝ) h).comp x hf'
  have hDf (i : ι) : DifferentiableAt ℝ (directional (e i) f) x :=
    (directional_contDiffAt (n := 1) (e i) hf).differentiableAt (by decide)
  have he : logFluxDS e f = fun i y => a y * directional (e i) f y := by
    funext i y; simp only [logFluxDS, a, div_eq_mul_inv, mul_comm]
  rw [he, div_mul_ds e w hw ha hDf]
  have hsum : ∑ i, w i x * directional (e i) a x * directional (e i) f x =
      (-1 / (f x)^2) * ∑ i, w i x * (directional (e i) f x)^2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a = (fun y => (f y)⁻¹) from rfl, dr_inv_ds (e i) hf' h]; ring
  have hsum₂ : ∑ i, w i x * directional (e i) u x * twistFlux e f u i x =
      (1 / (f x)^2) * ∑ i, w i x * (directional (e i) u x)^2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    unfold twistFlux; ring
  rw [hsum, hsum₂]
  change (f x)⁻¹ * weightedLaplacian e w f x + _ + _ = _
  unfold normResidual; field_simp; ring

/-- On the positive-norm orbit space (`0 < f`), the cosmological matrix-current
source equation `weightedDivergence e w (current e f u) = sourceMatrix s u` holds
if and only if both scalar Ernst–de Sitter residuals vanish
(`einsteinNormResidual e w s f u = 0` and `twistResidual e w f u = 0`). -/
public theorem current_divergence_eq_source_iff
    (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (s f u : E → ℝ) (hf : ContDiffOn ℝ 2 f U) (hu : ContDiffOn ℝ 2 u U)
    (hp : ∀ y ∈ U, 0 < f y) (hw : ∀ i, DifferentiableOn ℝ (w i) U) {x : E} (hx : x ∈ U) :
    weightedDivergence e w (current e f u) x = sourceMatrix (s x) (u x) ↔
      einsteinNormResidual e w s f u x = 0 ∧ twistResidual e w f u x = 0 := by
  let L := logFluxDS e f
  let K := twistFlux e f u
  let a (y : E) := (f y)^2 - (u y)^2
  let b (y : E) := 2 * u y
  let n := twistResidual e w f u x
  let m := normResidual e w f u x / (f x)^2
  let W := weightedDivergence (F := ℝ) e w
  let C (i : ι) (y : E) : Mat :=
    !![-(L i y + u y * K i y), a y * K i y - b y * L i y; K i y, L i y + u y * K i y]
  have hfₓ := hf.contDiffAt (hU.mem_nhds hx)
  have huₓ := hu.contDiffAt (hU.mem_nhds hx)
  have hf0 := ne_of_gt (hp x hx)
  have hfd := hfₓ.differentiableAt (by decide)
  have hud := huₓ.differentiableAt (by decide)
  have hW (i : ι) := (hw i).differentiableAt (hU.mem_nhds hx)
  have hL (i : ι) : DifferentiableAt ℝ (L i) x :=
    diff_div_ds ((directional_contDiffAt (n := 1) (e i) hfₓ).differentiableAt (by decide)) hfd hf0
  have hK (i : ι) : DifferentiableAt ℝ (K i) x :=
    diff_div_ds ((directional_contDiffAt (n := 1) (e i) huₓ).differentiableAt (by decide))
      (hfd.pow 2) (pow_ne_zero _ hf0)
  have ha : DifferentiableAt ℝ a x := (hfd.pow 2).sub (hud.pow 2)
  have hb : DifferentiableAt ℝ b x := (differentiableAt_const (2 : ℝ)).mul hud
  have hJ (i : ι) : DifferentiableAt ℝ (current e f u i) x :=
    ((inversePotential_contDiffAt hfₓ huₓ hf0).differentiableAt (by decide)).mul
      ((directional_contDiffAt (n := 1) (e i) (potential_contDiffAt hfₓ huₓ hf0)).differentiableAt (by decide))
  have hC (i : ι) : current e f u i =ᶠ[𝓝 x] C i := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [current_formula_ds e (f := f) (u := u) (x := y) i
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
      ((hu.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide)) (ne_of_gt (hp y hy))]
    change !![-L i y - u y * K i y, a y * K i y - b y * L i y; K i y, L i y + u y * K i y] = _
    rw [show -L i y - u y * K i y = -(L i y + u y * K i y) by ring]
  have hm : W L x + ∑ i, w i x * directional (e i) u x * K i x = m :=
    div_log_add_twist_ds e w (f := f) (u := u) hW hfₓ hf0
  have huK (i : ι) : DifferentiableAt ℝ (fun y => u y * K i y) x := hud.mul (hK i)
  have hM : W (fun i y => L i y + u y * K i y) x = m + u x * n := by
    dsimp only [W] at *
    rw [div_add_ds e w hW hL huK, div_mul_ds e w hW hud hK]
    change weightedDivergence e w L x + (u x * n + ∑ i, w i x * directional (e i) u x * K i x) = _
    rw [← hm]; ring
  have hda (i : ι) : directional (e i) a x =
      2 * f x * directional (e i) f x - 2 * u x * directional (e i) u x := by
    unfold a
    have hf₂ : DifferentiableAt ℝ (fun y => (f y)^2) x := hfd.pow 2
    have hu₂ : DifferentiableAt ℝ (fun y => (u y)^2) x := hud.pow 2
    rw [directional_sub_real (e i) hf₂ hu₂, directional_sq_real (e i) hfd,
      directional_sq_real (e i) hud]
  have hdb (i : ι) : directional (e i) b x = 2 * directional (e i) u x := by
    unfold b; rw [directional_mul_real (e i) (differentiableAt_const _) hud]; simp [directional]
  have hCross :
      (∑ i, w i x * directional (e i) a x * K i x) -
        (∑ i, w i x * directional (e i) b x * L i x) =
      -(2 * u x) * ∑ i, w i x * directional (e i) u x * K i x := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hda i, hdb i]; unfold L K logFluxDS twistFlux; field_simp; ring
  have hMN : W (fun i y => a y * K i y - b y * L i y) x = a x * n - 2 * u x * m := by
    dsimp only [W] at *
    have haK (i : ι) : DifferentiableAt ℝ (fun y => a y * K i y) x := ha.mul (hK i)
    have hbL (i : ι) : DifferentiableAt ℝ (fun y => b y * L i y) x := hb.mul (hL i)
    rw [div_sub_ds e w hW haK hbL, div_mul_ds e w hW ha hK, div_mul_ds e w hW hb hL]
    let s₁ := ∑ i, w i x * directional (e i) a x * K i x
    let t₁ := ∑ i, w i x * directional (e i) b x * L i x
    change (a x * n + s₁) - (2 * u x * weightedDivergence e w L x + t₁) = _
    calc
      _ = a x * n - 2 * u x * weightedDivergence e w L x + (s₁ - t₁) := by ring
      _ = a x * n - 2 * u x * (weightedDivergence e w L x +
          ∑ i, w i x * directional (e i) u x * K i x) := by
            rw [show s₁ - t₁ = _ from hCross]; ring
      _ = _ := by rw [hm]
  have hEntry (j k : Fin 2) :
      weightedDivergence e w (current e f u) x j k = W (fun i y => C i y j k) x := by
    rw [div_entry_ds e w hW hJ]
    unfold W weightedDivergence
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold directional
    have hh : (fun y => w i y • current e f u i y j k) =ᶠ[𝓝 x]
        (fun y => w i y • C i y j k) :=
      Filter.Eventually.mono (hC i) fun y hy => congrArg (fun A : Mat => w i y • A j k) hy
    rw [hh.fderiv_eq]
  have hMat : weightedDivergence e w (current e f u) x =
      !![-(m + u x * n), a x * n - 2 * u x * m; n, m + u x * n] := by
    ext j k; rw [hEntry j k]; fin_cases j <;> fin_cases k
    · change W (fun i y => -(L i y + u y * K i y)) x = -(m + u x * n)
      have hL₁ (i : ι) : DifferentiableAt ℝ (fun y => L i y + u y * K i y) x := (hL i).add (huK i)
      change weightedDivergence e w (fun i y => -(L i y + u y * K i y)) x = _
      rw [div_neg_ds e w hW hL₁]
      exact congrArg Neg.neg hM
    · exact hMN
    · rfl
    · exact hM
  rw [hMat]
  have hf2 : (f x) ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  constructor
  · intro h
    have hn : n = 0 := by simpa [sourceMatrix] using congrFun (congrFun h 1) 0
    have hd : m + u x * n = s x := by simpa [sourceMatrix] using congrFun (congrFun h 1) 1
    rw [hn, mul_zero, add_zero] at hd
    refine ⟨?_, hn⟩
    unfold einsteinNormResidual
    dsimp only [m] at hd
    rw [(div_eq_iff hf2).mp hd]
    ring
  · rintro ⟨hnorm, hn⟩
    unfold einsteinNormResidual at hnorm
    have hm_eq : m = s x := by
      dsimp only [m]
      rw [sub_eq_zero.mp hnorm, mul_div_cancel_left₀ _ hf2]
    change n = 0 at hn
    rw [hm_eq, hn]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [sourceMatrix]

end
end TruthMines.Core.Geometry.Lorentzian.Ernst
