module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.MazurMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NoncommRing

/-!
# The weighted vacuum Mazur divergence identity

All derivatives are Fréchet derivatives of the actual orbit-space fields.
The finite direction family allows the ordinary half-plane chart, or the
meridional chart with its pullback weights. The divergence of the
matrix current is the Ernst equation, not an assumed comparison identity.
-/

namespace TruthMines.Core.Geometry.Lorentzian.Ernst

open Matrix Set Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A genuine directional derivative of a field. -/
@[expose] public def directional (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

variable {ι : Type*} [Fintype ι]

/-- Divergence of a flux in the given coordinate directions and density weights. -/
@[expose] public def weightedDivergence (e : ι → E) (w : ι → E → ℝ) (J : ι → E → F) (x : E) : F :=
  ∑ i, directional (e i) (fun y => w i y • J i y) x

/-- Actual weighted second-order operator on an orbit-space scalar field. -/
@[expose] public def weightedLaplacian (e : ι → E) (w : ι → E → ℝ) (f : E → ℝ) (x : E) : ℝ :=
  weightedDivergence e w (fun i => directional (e i) f) x

/-- The left matrix current of an Ernst field. The explicit inverse is
the actual matrix inverse wherever the norm is positive. -/
@[expose] public def current (e : ι → E) (f u : E → ℝ) (i : ι) (x : E) : Mat :=
  inversePotential (f x) (u x) * directional (e i) (fun y => potential (f y) (u y)) x

/-- The invariant trace-distance scalar of two norm and twist fields. -/
@[expose] public def deviation (f₁ u₁ f₂ u₂ : E → ℝ) (x : E) : ℝ :=
  trace (potential (f₂ x) (u₂ x) * inversePotential (f₁ x) (u₁ x)) - 2

/-- Eventually equal fields have the same true directional derivative at the base point. -/
public theorem directional_congr (v : E) {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) :
    directional v f x = directional v g x := by
  unfold directional
  rw [h.fderiv_eq]

/-- The sum rule for true real directional derivatives. -/
public theorem directional_add_real (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y + b y) x = directional v a x + directional v b x := by
  rw [directional, fderiv_fun_add ha hb]
  rfl

/-- The difference rule for true real directional derivatives. -/
public theorem directional_sub_real (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y - b y) x = directional v a x - directional v b x := by
  rw [directional, fderiv_fun_sub ha hb]
  rfl

/-- The product rule for true real directional derivatives. -/
public theorem directional_mul_real (v : E) {a b : E → ℝ} {x : E}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    directional v (fun y => a y * b y) x = directional v a x * b x + a x * directional v b x := by
  unfold directional
  rw [fderiv_fun_mul ha hb]
  change a x * (fderiv ℝ b x) v + b x * (fderiv ℝ a x) v = _
  ring

/-- The square rule for true real directional derivatives. -/
public theorem directional_sq_real (v : E) {a : E → ℝ} {x : E} (ha : DifferentiableAt ℝ a x) :
    directional v (fun y => (a y) ^ 2) x = 2 * a x * directional v a x := by
  simp_rw [pow_two]
  rw [directional_mul_real v ha ha]
  ring

/-- Fixed continuous linear observables commute with the true directional derivative. -/
public theorem directional_compL (v : E) (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    directional v (fun y => L (f y)) x = L (directional v f x) := by
  exact congrArg (fun K : E →L[ℝ] G => K v) (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem d_mul (v : E) {A B : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    directional v (fun y => A y * B y) x =
      directional v A x * B x + A x * directional v B x := by
  unfold directional
  rw [fderiv_fun_mul' hA hB]
  exact add_comm _ _

private theorem d_sub (v : E) {A B : E → Mat} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    directional v (fun y => A y - B y) x = directional v A x - directional v B x := by
  unfold directional
  rw [fderiv_fun_sub hA hB]
  rfl

/-- The true directional derivative of a constant field vanishes. -/
public theorem directional_const {v : E} {x : E} (c : F) : directional v (fun _ => c) x = 0 := by
  simp [directional]

/-- Taking one true directional derivative loses one order of differentiability. -/
public theorem directional_contDiffAt {n : ℕ∞ω} (v : E) {f : E → F} {x : E}
    (h : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (directional v f) x :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp x h.fderiv_right_succ

private theorem d_inverse {A B : E → Mat} {x v : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (hAB : (fun y => A y * B y) =ᶠ[𝓝 x] (fun _ => 1)) (hBA : B x * A x = 1) :
    directional v B x = -(B x * directional v A x * B x) := by
  have h := (directional_congr v hAB).trans (directional_const (1 : Mat))
  rw [d_mul v hA hB] at h
  have h' := congrArg (fun T : Mat => B x * T) h
  rw [mul_add, ← Matrix.mul_assoc (B x) (directional v A x),
    ← Matrix.mul_assoc (B x) (A x), hBA, one_mul, mul_zero] at h'
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h')

private theorem d_trace (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) :
    directional v (fun y => trace (A y)) x = trace (directional v A x) := by
  let L : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (α := ℝ) (n := Fin 2) (R := ℝ)).toContinuousLinearMap
  exact directional_compL v L hA

private theorem d_symm (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x)
    (he : (fun y => (A y)ᵀ) =ᶠ[𝓝 x] A) : (directional v A x)ᵀ = directional v A x := by
  let T : Mat →L[ℝ] Mat := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact (directional_compL v T hA).symm.trans (directional_congr v he)

private theorem d_trace_sub_two (v : E) {A : E → Mat} {x : E} (hA : DifferentiableAt ℝ A x) :
    directional v (fun y => trace (A y) - 2) x = trace (directional v A x) := by
  let L : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap (α := ℝ) (n := Fin 2) (R := ℝ)).toContinuousLinearMap
  have hh : DifferentiableAt ℝ (fun y => trace (A y)) x := L.differentiableAt.comp x hA
  unfold directional
  rw [fderiv_fun_sub hh (differentiableAt_const (2 : ℝ)), _root_.sub_apply]
  change directional v (fun y => trace (A y)) x - directional v (fun _ : E => (2 : ℝ)) x =
    trace (directional v A x)
  rw [directional_const, sub_zero, d_trace v hA]

omit [Fintype ι] in
private theorem diff_weighted_current (e : ι → E) (w : ι → E → ℝ) {A B : E → Mat} {x : E}
    (hA : ContDiffAt ℝ 2 A x) (hB : DifferentiableAt ℝ B x) (hw : ∀ i, DifferentiableAt ℝ (w i) x) (i : ι) :
    DifferentiableAt ℝ (fun y => w i y • (B y * directional (e i) A y)) x := by
  exact (hw i).smul (hB.mul ((directional_contDiffAt (n := 1) (e i) hA).differentiableAt (by simp)))

private theorem trace_current_cross (A B J₁ J₂ D : Mat)
    (h₂ : A * J₂ = J₂ᵀ * A) (h₁ : J₁ * B = B * J₁ᵀ) :
    trace ((A * J₂) * D * B - A * D * J₁ * B) = trace (A * D * B * (J₂ - J₁)ᵀ) := by
  rw [Matrix.transpose_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h₂]
  congr 1
  · rw [Matrix.mul_assoc (J₂ᵀ) A D, Matrix.mul_assoc (J₂ᵀ) (A * D) B, Matrix.trace_mul_comm]
  · rw [Matrix.mul_assoc (A * D) J₁ B, h₁, ← Matrix.mul_assoc]

private theorem trace_weighted_leibniz {A B K : E → Mat} {x v : E}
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
  rw [d_trace v hAKB, d_mul v hAK hB, d_mul v hA hK, hdA, hdB]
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
  rw [hsm, Matrix.trace_smul, trace_current_cross a b J₁ J₂ D h₂ h₁]
  rfl

private theorem left_current_adjoint (A B H : Mat) (hA : Aᵀ = A)
    (hH : Hᵀ = H) (hAB : A * B = 1) :
    A * (B * H) = (B * H)ᵀ * A := by
  have hAtBt : Bᵀ * A = 1 := by
    rw [← hA, ← Matrix.transpose_mul, hAB, Matrix.transpose_one]
  rw [← Matrix.mul_assoc A B H, hAB, one_mul, Matrix.transpose_mul, hH, Matrix.mul_assoc, hAtBt, mul_one]

private theorem right_current_adjoint (A B J : Mat) (hAB : A * B = 1) (hBA : B * A = 1)
    (hJ : A * J = Jᵀ * A) : J * B = B * Jᵀ := by
  calc
    _ = B * (A * J) * B := by rw [← Matrix.mul_assoc B A J, hBA, one_mul]
    _ = _ := by rw [hJ, Matrix.mul_assoc B, Matrix.mul_assoc Jᵀ A B, hAB, mul_one]

private theorem derivative_relative (v : E) {A₁ A₂ B₁ B₂ : E → Mat} {x : E}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x) (hB₁ : DifferentiableAt ℝ B₁ x)
    (h₁ : (fun y => A₁ y * B₁ y) =ᶠ[𝓝 x] (fun _ => 1))
    (h₁' : B₁ x * A₁ x = 1) (h₂ : A₂ x * B₂ x = 1) :
    directional v (fun y => A₂ y * B₁ y) x =
      A₂ x * (B₂ x * directional v A₂ x - B₁ x * directional v A₁ x) * B₁ x := by
  rw [d_mul v hA₂ hB₁, d_inverse hA₁ hB₁ h₁ h₁', mul_sub, sub_mul, ← Matrix.mul_assoc (A₂ x) (B₂ x), h₂, one_mul]
  noncomm_ring

private theorem contDiffAt_matrix_entries {n : ℕ∞ω} {A : E → Mat} {x : E}
    (h : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) :
    ContDiffAt ℝ n A x := by
  let B (i j : Fin 2) : Mat := Matrix.single i j 1
  have hA : A = fun y => (A y 0 0 • B 0 0 + A y 0 1 • B 0 1) +
      (A y 1 0 • B 1 0 + A y 1 1 • B 1 1) := by
    funext y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  rw [hA]
  exact (((h 0 0).smul contDiffAt_const).add ((h 0 1).smul contDiffAt_const)).add
    (((h 1 0).smul contDiffAt_const).add ((h 1 1).smul contDiffAt_const))

/-- The Ernst matrix is smooth wherever its norm is nonzero. -/
public theorem potential_contDiffAt {n : ℕ∞ω} {f u : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hu : ContDiffAt ℝ n u x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => potential (f y) (u y)) x := by
  apply contDiffAt_matrix_entries
  intro i j
  have h₀ : ContDiffAt ℝ n (fun y => 1 / f y) x := contDiffAt_const.div hf h
  have h₁ : ContDiffAt ℝ n (fun y => u y / f y) x := hu.div hf h
  have h₂ := hf.add ((hu.pow 2).div hf h)
  fin_cases i <;> fin_cases j
  · simpa [potential] using h₀
  · simpa [potential] using h₁
  · simpa [potential] using h₁
  · simpa [potential] using h₂

/-- Its genuine inverse formula has the same smoothness. -/
public theorem inversePotential_contDiffAt {n : ℕ∞ω} {f u : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ n f x) (hu : ContDiffAt ℝ n u x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => inversePotential (f y) (u y)) x := by
  apply contDiffAt_matrix_entries
  intro i j
  have h₀ : ContDiffAt ℝ n (fun y => 1 / f y) x := contDiffAt_const.div hf h
  have h₁ : ContDiffAt ℝ n (fun y => -u y / f y) x := hu.neg.div hf h
  have h₂ := hf.add ((hu.pow 2).div hf h)
  fin_cases i <;> fin_cases j
  · simpa [inversePotential] using h₂
  · simpa [inversePotential] using h₁
  · simpa [inversePotential] using h₁
  · simpa [inversePotential] using h₀

private theorem potential_inverse_pair {f : ℝ} (hf : f ≠ 0) (u : ℝ) :
    potential f u * inversePotential f u = 1 ∧ inversePotential f u * potential f u = 1 := by
  rw [← potential_inv hf]
  have hu : IsUnit (potential f u).det := by rw [potential_det hf]; exact isUnit_one
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

/-- The vacuum Mazur identity, including its nonnegative Frobenius energy
for nonnegative orbit-space coefficients. This holds for every pair of
smooth Ernst solutions, not only Kerr or infinitesimal perturbations. -/
public theorem mazur_identity_on (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (f₁ u₁ f₂ u₂ : E → ℝ) (hf₁ : ContDiffOn ℝ 2 f₁ U) (hu₁ : ContDiffOn ℝ 2 u₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hp₁ : ∀ x ∈ U, 0 < f₁ x) (hp₂ : ∀ x ∈ U, 0 < f₂ x)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (h₁ : ∀ x ∈ U, weightedDivergence e w (current e f₁ u₁) x = 0)
    (h₂ : ∀ x ∈ U, weightedDivergence e w (current e f₂ u₂) x = 0)
    {x : E} (hx : x ∈ U) :
    weightedLaplacian e w (deviation f₁ u₁ f₂ u₂) x =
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
  have hB₂ (y : E) (hy : y ∈ U) : DifferentiableAt ℝ B₂ y :=
    (inversePotential_contDiffAt (hf₂.contDiffAt (hU.mem_nhds hy)) (hu₂.contDiffAt (hU.mem_nhds hy))
      (ne_of_gt (hp₂ y hy))).differentiableAt (by decide)
  have hAB₁ (y : E) (hy : y ∈ U) : A₁ y * B₁ y = 1 ∧ B₁ y * A₁ y = 1 :=
    potential_inverse_pair (ne_of_gt (hp₁ y hy)) (u₁ y)
  have hAB₂ (y : E) (hy : y ∈ U) : A₂ y * B₂ y = 1 ∧ B₂ y * A₂ y = 1 :=
    potential_inverse_pair (ne_of_gt (hp₂ y hy)) (u₂ y)
  have hEv₁ (y : E) (hy : y ∈ U) : (fun z => A₁ z * B₁ z) =ᶠ[𝓝 y] (fun _ => 1) := by
    have hh : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
    exact hh.mono fun z hz => (hAB₁ z hz).1
  have hW (i : ι) : DifferentiableAt ℝ (w i) x := (hw i).differentiableAt (hU.mem_nhds hx)
  have hW₁ (i : ι) : DifferentiableAt ℝ (fun y => w i y • J₁ i y) x :=
    diff_weighted_current e w (hA₁ x hx) (hB₁ x hx) hW i
  have hW₂ (i : ι) : DifferentiableAt ℝ (fun y => w i y • J₂ i y) x :=
    diff_weighted_current e w (hA₂ x hx) (hB₂ x hx) hW i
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
    rw [d_trace_sub_two (e i) hd,
      derivative_relative (e i) hd₁ hd₂ (hB₁ y hy) (hEv₁ y hy) (hAB₁ y hy).2 (hAB₂ y hy).1]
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
      d_symm (e i) hd₁ (Eventually.of_forall fun y => (potential_isSymm _ _).eq)
    have hS₂ : (directional (e i) A₂ x)ᵀ = directional (e i) A₂ x :=
      d_symm (e i) hd₂ (Eventually.of_forall fun y => (potential_isSymm _ _).eq)
    have hleft₁ : A₁ x * J₁ i x = (J₁ i x)ᵀ * A₁ x :=
      left_current_adjoint _ _ _ hsym₁ hS₁ (hAB₁ x hx).1
    have hleft₂ : A₂ x * J₂ i x = (J₂ i x)ᵀ * A₂ x :=
      left_current_adjoint _ _ _ hsym₂ hS₂ (hAB₂ x hx).1
    have hright₁ := right_current_adjoint _ _ _ (hAB₁ x hx).1 (hAB₁ x hx).2 hleft₁
    have hDA : directional (e i) A₂ x = A₂ x * J₂ i x := by
      change _ = A₂ x * (B₂ x * directional (e i) A₂ x)
      rw [← Matrix.mul_assoc, (hAB₂ x hx).1, one_mul]
    have hDB : directional (e i) B₁ x = -(J₁ i x * B₁ x) :=
      d_inverse hd₁ (hB₁ x hx) (hEv₁ x hx) (hAB₁ x hx).2
    rw [trace_weighted_leibniz hd₂ (hB₁ x hx) (hK i) (J₁ i x) (J₂ i x) (J₂ i x - J₁ i x)
      (w i x) hDA hDB rfl hleft₂ hright₁]
    change _ + w i x * trace (potential (f₂ x) (u₂ x) * (J₂ i x - J₁ i x) *
      inversePotential (f₁ x) (u₁ x) * (J₂ i x - J₁ i x)ᵀ) = _
    rw [relative_current_trace_eq_squares (hp₁ x hx) (hp₂ x hx)]
  have hKSum : ∑ i, directional (e i) (K i) x = 0 := calc
    _ = ∑ i, (directional (e i) (fun y => w i y • J₂ i y) x -
      directional (e i) (fun y => w i y • J₁ i y) x) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [K, smul_sub]
        exact d_sub (e i) (hW₂ i) (hW₁ i)
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      change weightedDivergence e w J₂ x - weightedDivergence e w J₁ x = 0
      rw [h₂ x hx, h₁ x hx, sub_self]
  have hTraceSum : ∑ i, trace (A₂ x * directional (e i) (K i) x * B₁ x) = 0 := calc
    _ = trace (∑ i, A₂ x * directional (e i) (K i) x * B₁ x) := (Matrix.trace_sum _ _).symm
    _ = trace (A₂ x * (∑ i, directional (e i) (K i) x) * B₁ x) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = 0 := by rw [hKSum, mul_zero, zero_mul, Matrix.trace_zero]
  unfold weightedLaplacian weightedDivergence
  simp only [show deviation f₁ u₁ f₂ u₂ = d₀ from rfl]
  simp_rw [fun i => directional_congr (e i) (hFlux i), hTrace, Finset.sum_add_distrib, hTraceSum, zero_add]
  rfl

/-- Positivity consequence of the identity on ordinary and pulled-back
Weyl charts with nonnegative coefficients. -/
public theorem mazur_subharmonic_on (e : ι → E) (w : ι → E → ℝ) {U : Set E} (hU : IsOpen U)
    (f₁ u₁ f₂ u₂ : E → ℝ) (hf₁ : ContDiffOn ℝ 2 f₁ U) (hu₁ : ContDiffOn ℝ 2 u₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (hp₁ : ∀ x ∈ U, 0 < f₁ x) (hp₂ : ∀ x ∈ U, 0 < f₂ x)
    (hw : ∀ i, DifferentiableOn ℝ (w i) U)
    (h₁ : ∀ x ∈ U, weightedDivergence e w (current e f₁ u₁) x = 0)
    (h₂ : ∀ x ∈ U, weightedDivergence e w (current e f₂ u₂) x = 0)
    {x : E} (hx : x ∈ U) (hweight : ∀ i, 0 ≤ w i x) :
    0 ≤ weightedLaplacian e w (deviation f₁ u₁ f₂ u₂) x := by
  rw [mazur_identity_on e w hU f₁ u₁ f₂ u₂ hf₁ hu₁ hf₂ hu₂ hp₁ hp₂ hw h₁ h₂ hx]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hweight i) (squareEnergy_nonneg _))

end
end TruthMines.Core.Geometry.Lorentzian.Ernst
