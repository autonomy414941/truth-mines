module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.PicardLindelof
public import TruthMines.DegenerateErgoregionKillingExtension.Defs

/-!
# Four-Dimensional Coordinate Calculus, Diffeomorphism Pullback, Killing Identities, and Geodesic ODEs

Foundational 4D differential-geometric and ODE lemmas on `Vec4 = Fin 4 → ℝ`:
* Coordinate partial-derivative rules (`pderiv4`), Schwarz symmetry (`pderiv4_comm`), matrix-inverse
  differentiation (`pderiv4_matrix_inv_entry4`), smoothness of `christoffel4`, `riemann4`, and
  `ricci4`, and zero-extension across coordinate hyperplanes.
* Diffeomorphism pullback invariance of `christoffel4`, `riemann4`, and `ricci4`
  (`ricci4_pullback_on`).
* Lowered self-acceleration identity `(∇_K K)♭ = -½ d(g(K, K))` for Killing vector fields.
* Covariant-to-Hamiltonian geodesic reduction and Picard–Lindelöf maximal affine geodesic global
  parameterization (`maximal_geodesic_eq_univ_of_compact_spatial_and_vel_bound`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Coordinate projections, basis vectors, and `pderiv4` rules -/

/-- Continuous linear projection `x ↦ x μ` on `Vec4 = Fin 4 → ℝ`. -/
def coordCLM4 (μ : Fin 4) : Vec4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj μ

@[simp] lemma coordCLM4_apply (μ : Fin 4) (x : Vec4) :
    coordCLM4 μ x = x μ := rfl

lemma hasFDerivAt_coord4 (μ : Fin 4) (x : Vec4) :
    HasFDerivAt (fun z : Vec4 => z μ) (coordCLM4 μ) x :=
  (coordCLM4 μ).hasFDerivAt

lemma differentiableAt_coord4 (μ : Fin 4) (x : Vec4) :
    DifferentiableAt ℝ (fun z : Vec4 => z μ) x :=
  (coordCLM4 μ).differentiableAt

lemma contDiff_coord4 {n : WithTop ℕ∞} (μ : Fin 4) :
    ContDiff ℝ n (fun z : Vec4 => z μ) :=
  (coordCLM4 μ).contDiff

lemma contDiffOn_coord4 {n : WithTop ℕ∞} (μ : Fin 4) (Ω : Set Vec4) :
    ContDiffOn ℝ n (fun z : Vec4 => z μ) Ω :=
  (contDiff_coord4 μ).contDiffOn

lemma contDiffAt_coord4 {n : WithTop ℕ∞} (μ : Fin 4) (x : Vec4) :
    ContDiffAt ℝ n (fun z : Vec4 => z μ) x :=
  (contDiff_coord4 μ).contDiffAt

@[simp] lemma basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := rfl

@[simp] lemma mkVec4_zero (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] lemma mkVec4_one (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] lemma mkVec4_two (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] lemma mkVec4_three (x₀ x₁ x₂ x₃ : ℝ) : mkVec4 x₀ x₁ x₂ x₃ 3 = x₃ := rfl

@[simp] lemma mkVec3_zero (q₀ q₁ q₂ : ℝ) : mkVec3 q₀ q₁ q₂ 0 = q₀ := rfl
@[simp] lemma mkVec3_one (q₀ q₁ q₂ : ℝ) : mkVec3 q₀ q₁ q₂ 1 = q₁ := rfl
@[simp] lemma mkVec3_two (q₀ q₁ q₂ : ℝ) : mkVec3 q₀ q₁ q₂ 2 = q₂ := rfl

lemma shift_basisVec4_apply (x : Vec4) (μ ν : Fin 4) (t : ℝ) :
    (x + t • basisVec4 μ) ν = x ν + if ν = μ then t else 0 := by
  simp [basisVec4_apply]

lemma vec4_eq_sum_basisVec4 (v : Vec4) :
    v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
  ext ν
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply]
  fin_cases ν <;> simp

lemma fderiv_apply_eq_sum_pderiv4 (f : Vec4 → ℝ) (x v : Vec4) :
    fderiv ℝ f x v = ∑ μ : Fin 4, v μ * pderiv4 μ f x := by
  conv_lhs => rw [vec4_eq_sum_basisVec4 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

lemma pderiv4_eq_of_eventuallyEq {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h : f₁ =ᶠ[nhds x] f₂) (μ : Fin 4) :
    pderiv4 μ f₁ x = pderiv4 μ f₂ x := by
  unfold pderiv4
  rw [h.fderiv_eq]

lemma pderiv4_const (μ : Fin 4) (c : ℝ) (x : Vec4) :
    pderiv4 μ (fun _ : Vec4 => c) x = 0 := by
  simp [pderiv4]

lemma pderiv4_coord (μ ν : Fin 4) (x : Vec4) :
    pderiv4 μ (fun z : Vec4 => z ν) x = if ν = μ then 1 else 0 := by
  unfold pderiv4
  rw [(hasFDerivAt_coord4 ν x).fderiv]
  exact basisVec4_apply μ ν

lemma hasDerivAt_shift_basisVec4 (x : Vec4) (μ : Fin 4) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • basisVec4 μ) (basisVec4 μ) t₀ := by
  simpa [one_smul] using ((hasDerivAt_id t₀).smul_const (basisVec4 μ)).const_add x

lemma pderiv4_eq_of_hasDerivAt {f : Vec4 → ℝ} {x : Vec4} {μ : Fin 4} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • basisVec4 μ)) d 0) :
    pderiv4 μ f x = d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • basisVec4 μ) (basisVec4 μ) 0 :=
    hasDerivAt_shift_basisVec4 x μ 0
  have h0 : x + (0 : ℝ) • basisVec4 μ = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • basisVec4 μ) := by
    rw [h0]; exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • basisVec4 μ)) (pderiv4 μ f x) 0 :=
    hf'.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

lemma pderiv4_eq_zero_of_indep {f : Vec4 → ℝ} {x : Vec4} {μ : Fin 4}
    (hf : DifferentiableAt ℝ f x)
    (hind : ∀ t : ℝ, f (x + t • basisVec4 μ) = f x) :
    pderiv4 μ f x = 0 := by
  apply pderiv4_eq_of_hasDerivAt hf
  have hfn : (fun t : ℝ => f (x + t • basisVec4 μ)) = fun _ : ℝ => f x := funext hind
  rw [hfn]
  exact hasDerivAt_const 0 (f x)

lemma pderiv4_add {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z + f₂ z) x = pderiv4 μ f₁ x + pderiv4 μ f₂ x := by
  unfold pderiv4
  rw [fderiv_fun_add h₁ h₂]
  simp

lemma pderiv4_sub {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z - f₂ z) x = pderiv4 μ f₁ x - pderiv4 μ f₂ x := by
  unfold pderiv4
  rw [fderiv_fun_sub h₁ h₂]
  simp

lemma pderiv4_neg {f : Vec4 → ℝ} {x : Vec4} (μ : Fin 4) :
    pderiv4 μ (fun z => -f z) x = -pderiv4 μ f x := by
  unfold pderiv4
  rw [fderiv_fun_neg]
  simp

lemma pderiv4_const_mul {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (c : ℝ) (μ : Fin 4) :
    pderiv4 μ (fun z => c * f z) x = c * pderiv4 μ f x := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp

lemma pderiv4_mul {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z * f₂ z) x =
      pderiv4 μ f₁ x * f₂ x + f₁ x * pderiv4 μ f₂ x := by
  unfold pderiv4
  rw [fderiv_fun_mul h₁ h₂]
  simp
  ring

lemma pderiv4_pow {f : Vec4 → ℝ} {x : Vec4}
    (hf : DifferentiableAt ℝ f x) (n : ℕ) (μ : Fin 4) :
    pderiv4 μ (fun z => f z ^ n) x = (n : ℝ) * f x ^ (n - 1) * pderiv4 μ f x := by
  unfold pderiv4
  rw [(hf.hasFDerivAt.pow n).fderiv]
  simp [mul_assoc]

lemma pderiv4_div {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x)
    (hne : f₂ x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z / f₂ z) x =
      (pderiv4 μ f₁ x * f₂ x - f₁ x * pderiv4 μ f₂ x) / (f₂ x) ^ 2 := by
  have hdiv : (fun z => f₁ z / f₂ z) = fun z => f₁ z * (f₂ z)⁻¹ := by
    ext z; exact div_eq_mul_inv _ _
  rw [hdiv, pderiv4_mul h₁ (h₂.fun_inv hne) μ]
  have hinv : pderiv4 μ (fun z => (f₂ z)⁻¹) x = -pderiv4 μ f₂ x / (f₂ x) ^ 2 := by
    apply pderiv4_eq_of_hasDerivAt (h₂.fun_inv hne)
    have hd2 : HasDerivAt (fun t : ℝ => f₂ (x + t • basisVec4 μ)) (pderiv4 μ f₂ x) 0 := by
      have h0 : x + (0 : ℝ) • basisVec4 μ = x := by simp
      have hf' : HasFDerivAt f₂ (fderiv ℝ f₂ x) (x + (0 : ℝ) • basisVec4 μ) := by
        rw [h0]; exact h₂.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x μ 0)
    have h0' : f₂ (x + (0 : ℝ) • basisVec4 μ) ≠ 0 := by simpa using hne
    simpa [neg_div] using hd2.fun_inv h0'
  rw [hinv]
  field_simp [hne]
  ring

lemma pderiv4_sum {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (μ : Fin 4) :
    pderiv4 μ (fun z => ∑ a ∈ s, f a z) x = ∑ a ∈ s, pderiv4 μ (f a) x := by
  unfold pderiv4
  have hd : HasFDerivAt (fun z => ∑ a ∈ s, f a z) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma pderiv4_comm (μ ν : Fin 4) {f : Vec4 → ℝ} {x : Vec4} (hf : ContDiffAt ℝ 2 f x) :
    pderiv4 μ (pderiv4 ν f) x = pderiv4 ν (pderiv4 μ f) x := by
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have heval : ∀ k l : Fin 4,
      pderiv4 k (pderiv4 l f) x = fderiv ℝ (fderiv ℝ f) x (basisVec4 k) (basisVec4 l) := by
    intro k l
    let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 l)
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (basisVec4 k) = _
    rw [(ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    rfl
  rw [heval μ ν, heval ν μ]
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  exact (hf.isSymmSndFDerivAt hmin).eq (basisVec4 μ) (basisVec4 ν)

/-- Chain rule for a scalar function `f : Vec4 → ℝ` along a differentiable curve `γ : ℝ → Vec4`. -/
lemma hasDerivAt_comp_vec4_curve {f : Vec4 → ℝ} {γ : ℝ → Vec4} {v : Vec4} {s : ℝ}
    (hf : DifferentiableAt ℝ f (γ s))
    (hγ : ∀ μ : Fin 4, HasDerivAt (fun t => γ t μ) (v μ) s) :
    HasDerivAt (fun t => f (γ t)) (∑ μ : Fin 4, v μ * pderiv4 μ f (γ s)) s := by
  have hγ_vec : HasDerivAt γ v s := by
    have heq : γ = fun t => ∑ μ : Fin 4, (γ t μ) • basisVec4 μ := by
      ext t ν; exact congr_fun (vec4_eq_sum_basisVec4 (γ t)) ν
    have hv_eq : v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := vec4_eq_sum_basisVec4 v
    rw [heq, hv_eq]
    exact HasDerivAt.fun_sum fun μ _ => (hγ μ).smul_const (basisVec4 μ)
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt s hγ_vec
  rwa [fderiv_apply_eq_sum_pderiv4] at hcomp

/-! ### 2. Smoothness of `4 × 4` matrix inverses, curvature tensors, and diffeomorphism pullback -/

lemma contDiffAt_pderiv4 {k n : ℕ∞ω} (μ : Fin 4) {f : Vec4 → ℝ} {x : Vec4}
    (hf : ContDiffAt ℝ k f x) (hm : n + 1 ≤ k) :
    ContDiffAt ℝ n (pderiv4 μ f) x := by
  let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)
  exact ev.contDiff.contDiffAt.comp x (hf.fderiv_right (m := n) hm)

lemma contDiffOn_pderiv4_top (μ : Fin 4) {f : Vec4 → ℝ} {Ω : Set Vec4}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) Ω := by
  intro x hx
  have hfx : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (hΩ.mem_nhds hx)
  exact (contDiffAt_pderiv4 μ hfx (by simp)).contDiffWithinAt

lemma differentiableAt_matrix_det4 {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hM : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => M z a b) x) :
    DifferentiableAt ℝ (fun z => (M z).det) x := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M z (σ 0) 0 * M z (σ 1) 1 * M z (σ 2) 2 * M z (σ 3) 3) := by
    ext z
    simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [heq]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3)).const_mul _

lemma contDiffAt_matrix_det4 {n : ℕ∞ω} {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hM : ∀ a b : Fin 4, ContDiffAt ℝ n (fun z => M z a b) x) :
    ContDiffAt ℝ n (fun z => (M z).det) x := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (M z (σ 0) 0 * M z (σ 1) 1 * M z (σ 2) 2 * M z (σ 3) 3) := by
    ext z
    simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => ?_
  exact contDiffAt_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))

lemma differentiableAt_matrix_inv_entry4 {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hM : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => M z a b) x)
    (hdet : IsUnit (M x).det) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => (M z)⁻¹ i j) x := by
  have heq : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    ext z; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet1 : DifferentiableAt ℝ (fun z => (M z).det) x :=
    differentiableAt_matrix_det4 hM
  have hdet2 : DifferentiableAt ℝ (fun z => ((M z).updateRow j (Pi.single i 1)).det) x := by
    refine differentiableAt_matrix_det4 fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact differentiableAt_const _
    · simp only [Matrix.updateRow_ne ha]
      exact hM a b
  exact (hdet1.inv (isUnit_iff_ne_zero.mp hdet)).mul hdet2

lemma contDiffAt_matrix_inv_entry4 {n : ℕ∞ω} {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hM : ∀ a b : Fin 4, ContDiffAt ℝ n (fun z => M z a b) x)
    (hdet : (M x).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ n (fun z => (M z)⁻¹ i j) x := by
  have heq : (fun z => (M z)⁻¹ i j) =
      fun z => ((M z).det)⁻¹ * ((M z).updateRow j (Pi.single i 1)).det := by
    ext z; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet1 : ContDiffAt ℝ n (fun z => (M z).det) x :=
    contDiffAt_matrix_det4 hM
  have hdet2 : ContDiffAt ℝ n (fun z => ((M z).updateRow j (Pi.single i 1)).det) x := by
    refine contDiffAt_matrix_det4 fun a b => ?_
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiffAt_const
    · simp only [Matrix.updateRow_ne ha]
      exact hM a b
  exact (hdet1.inv hdet).mul hdet2

lemma pderiv4_matrix_inv_entry4 {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ} {x : Vec4}
    (hdet : IsUnit (M x).det)
    (hM : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => M z p q) x)
    (m i j : Fin 4) :
    pderiv4 m (fun z => (M z)⁻¹ i j) x =
      - ∑ p : Fin 4, ∑ q : Fin 4,
          (M x)⁻¹ i p * pderiv4 m (fun z => M z p q) x * (M x)⁻¹ q j := by
  have hdet_ne : (M x).det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hcont : ContinuousAt (fun z => (M z).det) x := (differentiableAt_matrix_det4 hM).continuousAt
  have hmul_one : ∀ q : Fin 4,
      pderiv4 m (fun z => ∑ p : Fin 4, (M z)⁻¹ i p * M z p q) x = 0 := by
    intro q
    have hev : (fun z => ∑ p : Fin 4, (M z)⁻¹ i p * M z p q) =ᶠ[nhds x]
        (fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i q) := by
      filter_upwards [hcont.eventually_ne hdet_ne] with z hz
      have hu : IsUnit (M z).det := isUnit_iff_ne_zero.mpr hz
      have := congr_arg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i q)
        (Matrix.nonsing_inv_mul (M z) hu)
      simpa [Matrix.mul_apply] using this
    rw [pderiv4_eq_of_eventuallyEq hev m, pderiv4_const]
  have hexp : ∀ q : Fin 4,
      (∑ p : Fin 4, pderiv4 m (fun z => (M z)⁻¹ i p) x * M x p q) =
        - (∑ p : Fin 4, (M x)⁻¹ i p * pderiv4 m (fun z => M z p q) x) := by
    intro q
    have h0 := hmul_one q
    rw [pderiv4_sum univ (fun p _ =>
      (differentiableAt_matrix_inv_entry4 hM hdet i p).fun_mul (hM p q)) m] at h0
    have hterms : (∑ p : Fin 4, pderiv4 m (fun z => (M z)⁻¹ i p * M z p q) x) =
        ∑ p : Fin 4, (pderiv4 m (fun z => (M z)⁻¹ i p) x * M x p q +
          (M x)⁻¹ i p * pderiv4 m (fun z => M z p q) x) :=
      sum_congr rfl fun p _ =>
        pderiv4_mul (differentiableAt_matrix_inv_entry4 hM hdet i p) (hM p q) m
    rw [hterms, sum_add_distrib] at h0
    linarith
  have hright : (M x) * (M x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (M x) hdet
  calc
    pderiv4 m (fun z => (M z)⁻¹ i j) x
        = ∑ p : Fin 4, pderiv4 m (fun z => (M z)⁻¹ i p) x * ((M x) * (M x)⁻¹) p j := by
          rw [hright]
          simp [Matrix.one_apply]
    _ = ∑ q : Fin 4, (∑ p : Fin 4, pderiv4 m (fun z => (M z)⁻¹ i p) x * M x p q) * (M x)⁻¹ q j := by
          simp_rw [Matrix.mul_apply, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    _ = ∑ q : Fin 4, (- ∑ p : Fin 4, (M x)⁻¹ i p * pderiv4 m (fun z => M z p q) x) * (M x)⁻¹ q j := by
          refine sum_congr rfl fun q _ => by rw [hexp q]
    _ = - ∑ p : Fin 4, ∑ q : Fin 4,
          (M x)⁻¹ i p * pderiv4 m (fun z => M z p q) x * (M x)⁻¹ q j := by
          simp_rw [neg_mul, sum_neg_distrib, sum_mul]
          rw [sum_comm]

lemma contDiffOn_christoffel4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (σ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ μ ν) Ω := by
  intro x hx
  have hgat : ∀ a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => g z a b) x :=
    fun a b => (hg a b).contDiffAt (hΩ.mem_nhds hx)
  have hdg : ∀ u a b : Fin 4, ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 u (fun z => g z a b)) x :=
    fun u a b => (contDiffOn_pderiv4_top u hΩ (hg a b)).contDiffAt (hΩ.mem_nhds hx)
  unfold christoffel4
  refine (contDiffAt_const.mul (ContDiffAt.sum fun ρ _ => ?_)).contDiffWithinAt
  exact (contDiffAt_matrix_inv_entry4 hgat (hdet x hx) σ ρ).mul
    (((hdg μ ν ρ).add (hdg ν μ ρ)).sub (hdg ρ μ ν))

lemma contDiffOn_riemann4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (σ ρ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x σ ρ μ ν) Ω := by
  have hchris : ∀ a b c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x a b c) Ω :=
    fun a b c => contDiffOn_christoffel4 hΩ hg hdet a b c
  unfold riemann4
  refine ((contDiffOn_pderiv4_top μ hΩ (hchris σ ν ρ)).sub
    (contDiffOn_pderiv4_top ν hΩ (hchris σ μ ρ))).add ?_
  exact ContDiffOn.sum fun lam _ =>
    ((hchris σ μ lam).mul (hchris lam ν ρ)).sub ((hchris σ ν lam).mul (hchris lam μ ρ))

lemma contDiffOn_ricci4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ricci4 g x μ ν) Ω := by
  unfold ricci4
  exact ContDiffOn.sum fun σ _ => contDiffOn_riemann4 hΩ hg hdet σ μ σ ν

lemma eq_zero_on_of_eq_zero_off_coord_zero4 {F : Vec4 → ℝ} {Ω : Set Vec4} (μ : Fin 4)
    (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω)
    (hzero : ∀ x ∈ Ω, x μ ≠ 0 → F x = 0) :
    ∀ x ∈ Ω, F x = 0 := by
  intro x hx
  by_cases hxμ : x μ ≠ 0
  · exact hzero x hx hxμ
  · have hxμ0 : x μ = 0 := not_ne_iff.mp hxμ
    let γ : ℝ → Vec4 := fun t => x + t • basisVec4 μ
    have hγ_cont : Continuous γ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = x := by simp [γ]
    have hF_at : ContinuousAt F (γ 0) := by
      rw [hγ0]; exact hF.continuousAt (hΩ.mem_nhds hx)
    have htend : Tendsto (F ∘ γ) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (F x)) := by
      have hc : ContinuousAt (F ∘ γ) 0 := hF_at.comp hγ_cont.continuousAt
      simpa [Function.comp, hγ0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hev_mem : ∀ᶠ t : ℝ in nhds (0 : ℝ), γ t ∈ Ω := by
      have hopen_pre : IsOpen (γ ⁻¹' Ω) := hΩ.preimage hγ_cont
      exact hopen_pre.mem_nhds (by simpa [hγ0] using hx)
    have hev0 : (F ∘ γ) =ᶠ[nhdsWithin (0 : ℝ) ({0}ᶜ)] fun _ => (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hev_mem, self_mem_nhdsWithin] with t htΩ ht0
      have hcoord : (γ t) μ = t := by
        have := shift_basisVec4_apply x μ μ t
        simp [γ, hxμ0]
      exact hzero (γ t) htΩ (by rw [hcoord]; exact ht0)
    have htend0 : Tendsto (F ∘ γ) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds 0) :=
      tendsto_const_nhds.congr' hev0.symm
    exact tendsto_nhds_unique htend htend0

/-- Jacobian matrix `(DΦ)_x` with entries `∂_a Φ^m(x)`. -/
def jacobianMat4 (Φ : Vec4 → Vec4) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun m a => pderiv4 a (fun z => Φ z m) x

/-- Diffeomorphism pullback `(Φ^* T)_x = (DΦ)_xᵀ T(Φ(x)) (DΦ)_x` of a covariant `(0, 2)` field. -/
def pullbackSym2_4 (Φ : Vec4 → Vec4) (T : Sym2Field4) : Sym2Field4 :=
  fun x => (jacobianMat4 Φ x).transpose * T (Φ x) * jacobianMat4 Φ x

lemma pullbackSym2_4_apply (Φ : Vec4 → Vec4) (T : Sym2Field4) (x : Vec4) (a b : Fin 4) :
    pullbackSym2_4 Φ T x a b =
      ∑ m : Fin 4, ∑ n : Fin 4, jacobianMat4 Φ x m a * T (Φ x) m n * jacobianMat4 Φ x n b := by
  simp only [pullbackSym2_4, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma jacobianMat4_eq_fderiv_apply {Φ : Vec4 → Vec4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (m a : Fin 4) :
    jacobianMat4 Φ x m a = (fderiv ℝ Φ x (basisVec4 a)) m := by
  unfold jacobianMat4 pderiv4
  have hd : HasFDerivAt (fun z => coordCLM4 m (Φ z))
      ((coordCLM4 m).comp (fderiv ℝ Φ x)) x :=
    (coordCLM4 m).hasFDerivAt.comp x hΦ.hasFDerivAt
  change fderiv ℝ (fun z => coordCLM4 m (Φ z)) x (basisVec4 a) = _
  rw [hd.fderiv]
  rfl

lemma pderiv4_comp_vec4 {f : Vec4 → ℝ} {Φ : Vec4 → Vec4} {x : Vec4}
    (hf : DifferentiableAt ℝ f (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (a : Fin 4) :
    pderiv4 a (fun z => f (Φ z)) x =
      ∑ m : Fin 4, pderiv4 m f (Φ x) * jacobianMat4 Φ x m a := by
  unfold pderiv4
  have hd : HasFDerivAt (fun z => f (Φ z))
      ((fderiv ℝ f (Φ x)).comp (fderiv ℝ Φ x)) x :=
    hf.hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_apply_eq_sum_pderiv4 f (Φ x) (fderiv ℝ Φ x (basisVec4 a))]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← jacobianMat4_eq_fderiv_apply hΦ m a, mul_comm]
  rfl

lemma inv_pullbackSym2_4 {Φ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hJ : IsUnit (jacobianMat4 Φ x).det) (hG : IsUnit (g (Φ x)).det) :
    (pullbackSym2_4 Φ g x)⁻¹ =
      (jacobianMat4 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat4 Φ x)⁻¹).transpose := by
  unfold pullbackSym2_4
  apply Matrix.inv_eq_right_inv
  have h1 : jacobianMat4 Φ x * (jacobianMat4 Φ x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hJ
  have h2 : g (Φ x) * (g (Φ x))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hG
  have h3 : (jacobianMat4 Φ x).transpose * ((jacobianMat4 Φ x)⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hJ, Matrix.transpose_one]
  calc
    ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x) *
        ((jacobianMat4 Φ x)⁻¹ * (g (Φ x))⁻¹ * ((jacobianMat4 Φ x)⁻¹).transpose)
      = (jacobianMat4 Φ x).transpose * g (Φ x) *
          (jacobianMat4 Φ x * (jacobianMat4 Φ x)⁻¹) *
          (g (Φ x))⁻¹ * ((jacobianMat4 Φ x)⁻¹).transpose := by
            simp only [Matrix.mul_assoc]
    _ = (jacobianMat4 Φ x).transpose * (g (Φ x) * (g (Φ x))⁻¹) *
          ((jacobianMat4 Φ x)⁻¹).transpose := by
            rw [h1, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = 1 := by
            rw [h2, Matrix.mul_one, h3]

lemma inv_pullbackSym2_4_apply {Φ : Vec4 → Vec4} {g : Sym2Field4} {x : Vec4}
    (hJ : IsUnit (jacobianMat4 Φ x).det) (hG : IsUnit (g (Φ x)).det) (a b : Fin 4) :
    (pullbackSym2_4 Φ g x)⁻¹ a b =
      ∑ p : Fin 4, ∑ q : Fin 4,
        (jacobianMat4 Φ x)⁻¹ a p * (g (Φ x))⁻¹ p q * (jacobianMat4 Φ x)⁻¹ b q := by
  rw [inv_pullbackSym2_4 hJ hG]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma christoffel4_symm_on {g : Sym2Field4} {V : Set Vec4}
    (hV : IsOpen V) (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    {z : Vec4} (hz : z ∈ V) (c a b : Fin 4) :
    christoffel4 g z c a b = christoffel4 g z c b a := by
  have hev : (fun w => g w a b) =ᶠ[nhds z] (fun w => g w b a) := by
    filter_upwards [hV.mem_nhds hz] with w hw
    have := congr_fun (congr_fun (hg_symm w hw) b) a
    simpa [Matrix.transpose_apply] using this
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pderiv4_eq_of_eventuallyEq hev d]
  ring

lemma christoffel4_pullback_on {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 2 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (c a b : Fin 4) :
    christoffel4 (pullbackSym2_4 Φ g) x c a b =
      ∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ c k *
        ((∑ p : Fin 4, ∑ q : Fin 4,
            christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
         pderiv4 a (pderiv4 b (fun z => Φ z k)) x) := by
  have hΦx2 : ContDiffAt ℝ 2 Φ x := hΦ.contDiffAt (hU.mem_nhds hx)
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (hΦx2.of_le one_le_two).differentiableAt one_ne_zero
  have hg_diff : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) (Φ x) :=
    fun p q => ((hg p q).contDiffAt (hV.mem_nhds (hmaps hx))).differentiableAt one_ne_zero
  have hJ_diff : ∀ m d : Fin 4, DifferentiableAt ℝ (fun z => jacobianMat4 Φ z m d) x := by
    intro m d
    have hcm : ContDiffAt ℝ 2 (fun z => Φ z m) x := (coordCLM4 m).contDiff.contDiffAt.comp x hΦx2
    exact (contDiffAt_pderiv4 (n := 1) d hcm (by norm_num)).differentiableAt one_ne_zero
  have hd_gpb : ∀ u v w : Fin 4,
      pderiv4 u (fun z => pullbackSym2_4 Φ g z v w) x =
        ∑ m : Fin 4, ∑ n : Fin 4,
          (pderiv4 u (pderiv4 v (fun z => Φ z m)) x * g (Φ x) m n * jacobianMat4 Φ x n w +
           jacobianMat4 Φ x m v *
             (∑ r : Fin 4, pderiv4 r (fun z => g z m n) (Φ x) * jacobianMat4 Φ x r u) *
             jacobianMat4 Φ x n w +
           jacobianMat4 Φ x m v * g (Φ x) m n * pderiv4 u (pderiv4 w (fun z => Φ z n)) x) := by
    intro u v w
    have hfn : (fun z => pullbackSym2_4 Φ g z v w) =
        fun z => ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ z m v * g (Φ z) m n * jacobianMat4 Φ z n w := by
      ext z; exact pullbackSym2_4_apply Φ g z v w
    rw [hfn]
    have hg_comp_diff : ∀ m n : Fin 4, DifferentiableAt ℝ (fun z => g (Φ z) m n) x :=
      fun m n => (hg_diff m n).comp x hΦ_diff
    rw [pderiv4_sum univ (fun m _ => DifferentiableAt.fun_sum fun n _ =>
      ((hJ_diff m v).fun_mul (hg_comp_diff m n)).fun_mul (hJ_diff n w)) u]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv4_sum univ (fun n _ =>
      ((hJ_diff m v).fun_mul (hg_comp_diff m n)).fun_mul (hJ_diff n w)) u]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pderiv4_mul ((hJ_diff m v).fun_mul (hg_comp_diff m n)) (hJ_diff n w) u,
        pderiv4_mul (hJ_diff m v) (hg_comp_diff m n) u,
        pderiv4_comp_vec4 (hg_diff m n) hΦ_diff u]
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    ring
  have hcomm : ∀ k u v : Fin 4,
      pderiv4 u (pderiv4 v (fun z => Φ z k)) x = pderiv4 v (pderiv4 u (fun z => Φ z k)) x :=
    fun k u v => pderiv4_comm u v ((coordCLM4 k).contDiff.contDiffAt.comp x hΦx2)
  have hgs_V : ∀ z ∈ V, ∀ m n : Fin 4, g z m n = g z n m := fun z hz m n => by
    have := congr_fun (congr_fun (hg_symm z hz) n) m
    simpa [Matrix.transpose_apply] using this
  have hgs : ∀ m n : Fin 4, g (Φ x) m n = g (Φ x) n m := hgs_V (Φ x) (hmaps hx)
  have hdg_symm : ∀ r m n : Fin 4,
      pderiv4 r (fun z => g z m n) (Φ x) = pderiv4 r (fun z => g z n m) (Φ x) := by
    intro r m n
    have hev : (fun z => g z m n) =ᶠ[nhds (Φ x)] (fun z => g z n m) := by
      filter_upwards [hV.mem_nhds (hmaps hx)] with z hz
      exact hgs_V z hz m n
    exact pderiv4_eq_of_eventuallyEq hev r
  have hKJ : ∀ s l : Fin 4,
      (∑ d : Fin 4, (jacobianMat4 Φ x)⁻¹ d s * jacobianMat4 Φ x l d) =
        if s = l then 1 else 0 := fun s l => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat4 Φ x) hJ) l) s
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc
      (∑ d : Fin 4, (jacobianMat4 Φ x)⁻¹ d s * jacobianMat4 Φ x l d)
        = ∑ d : Fin 4, jacobianMat4 Φ x l d * (jacobianMat4 Φ x)⁻¹ d s :=
            Finset.sum_congr rfl fun d _ => mul_comm _ _
      _ = if l = s then 1 else 0 := this
      _ = if s = l then 1 else 0 := by simp [eq_comm]
  have hGinvG : ∀ k m : Fin 4,
      (∑ l : Fin 4, (g (Φ x))⁻¹ k l * g (Φ x) m l) = if k = m then 1 else 0 := fun k m => by
    have := congr_fun (congr_fun (Matrix.nonsing_inv_mul (g (Φ x)) hG) k) m
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => by rw [hgs m l]
  have hkoszul : ∀ d : Fin 4,
      pderiv4 a (fun z => pullbackSym2_4 Φ g z b d) x +
      pderiv4 b (fun z => pullbackSym2_4 Φ g z a d) x -
      pderiv4 d (fun z => pullbackSym2_4 Φ g z a b) x =
        ∑ l : Fin 4, jacobianMat4 Φ x l d *
          (2 * (∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x * g (Φ x) m l) +
           ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat4 Φ x p a * jacobianMat4 Φ x q b *
             (pderiv4 p (fun z => g z q l) (Φ x) +
              pderiv4 q (fun z => g z p l) (Φ x) -
              pderiv4 l (fun z => g z p q) (Φ x))) := by
    intro d
    rw [hd_gpb a b d, hd_gpb b a d, hd_gpb d a b]
    simp only [Fin.sum_univ_four]
    simp_rw [hcomm _ d a, hcomm _ d b, hcomm _ b a,
      hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2,
      hdg_symm _ 1 0, hdg_symm _ 2 0, hdg_symm _ 3 0,
      hdg_symm _ 2 1, hdg_symm _ 3 1, hdg_symm _ 3 2]
    ring
  unfold christoffel4
  simp_rw [hkoszul, inv_pullbackSym2_4_apply hJ hG]
  have hcollapse :
      (∑ d : Fin 4,
        (∑ k : Fin 4, ∑ s : Fin 4,
          (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat4 Φ x)⁻¹ d s) *
        ∑ l : Fin 4, jacobianMat4 Φ x l d *
          (2 * (∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x * g (Φ x) m l) +
           ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat4 Φ x p a * jacobianMat4 Φ x q b *
             (pderiv4 p (fun z => g z q l) (Φ x) +
              pderiv4 q (fun z => g z p l) (Φ x) -
              pderiv4 l (fun z => g z p q) (Φ x)))) =
      ∑ k : Fin 4, ∑ l : Fin 4,
        (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l *
          (2 * (∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x * g (Φ x) m l) +
           ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat4 Φ x p a * jacobianMat4 Φ x q b *
             (pderiv4 p (fun z => g z q l) (Φ x) +
              pderiv4 q (fun z => g z p l) (Φ x) -
              pderiv4 l (fun z => g z p q) (Φ x))) := by
    let Term : Fin 4 → ℝ := fun l =>
      2 * (∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x * g (Φ x) m l) +
      ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat4 Φ x p a * jacobianMat4 Φ x q b *
        (pderiv4 p (fun z => g z q l) (Φ x) +
         pderiv4 q (fun z => g z p l) (Φ x) -
         pderiv4 l (fun z => g z p q) (Φ x))
    change (∑ d : Fin 4, (∑ k : Fin 4, ∑ s : Fin 4,
        (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat4 Φ x)⁻¹ d s) *
        ∑ l : Fin 4, jacobianMat4 Φ x l d * Term l) =
      ∑ k : Fin 4, ∑ l : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l * Term l
    calc
      (∑ d : Fin 4, (∑ k : Fin 4, ∑ s : Fin 4,
          (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * (jacobianMat4 Φ x)⁻¹ d s) *
          ∑ l : Fin 4, jacobianMat4 Φ x l d * Term l)
        = ∑ k : Fin 4, ∑ l : Fin 4, ∑ s : Fin 4,
            (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k s * Term l *
              (∑ d : Fin 4, (jacobianMat4 Φ x)⁻¹ d s * jacobianMat4 Φ x l d) := by
          simp only [Fin.sum_univ_four]
          ring
      _ = ∑ k : Fin 4, ∑ l : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l * Term l := by
          simp_rw [hKJ]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          simp
  rw [hcollapse, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm_k :
      (1 / 2 : ℝ) * (∑ l : Fin 4, (jacobianMat4 Φ x)⁻¹ c k * (g (Φ x))⁻¹ k l *
        (2 * (∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x * g (Φ x) m l) +
         ∑ p : Fin 4, ∑ q : Fin 4, jacobianMat4 Φ x p a * jacobianMat4 Φ x q b *
           (pderiv4 p (fun z => g z q l) (Φ x) +
            pderiv4 q (fun z => g z p l) (Φ x) -
            pderiv4 l (fun z => g z p q) (Φ x)))) =
      (jacobianMat4 Φ x)⁻¹ c k *
        ((∑ p : Fin 4, ∑ q : Fin 4,
            ((1 / 2 : ℝ) * ∑ l : Fin 4, (g (Φ x))⁻¹ k l *
              (pderiv4 p (fun z => g z q l) (Φ x) +
               pderiv4 q (fun z => g z p l) (Φ x) -
               pderiv4 l (fun z => g z p q) (Φ x))) *
            jacobianMat4 Φ x p a * jacobianMat4 Φ x q b) +
         ∑ m : Fin 4, pderiv4 a (pderiv4 b (fun z => Φ z m)) x *
           (∑ l : Fin 4, (g (Φ x))⁻¹ k l * g (Φ x) m l)) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hterm_k]
  simp_rw [hGinvG]
  congr 2
  simp [mul_ite]

lemma differentiableAt_christoffel4_on {g : Sym2Field4} {V : Set Vec4} {z : Vec4}
    (hV : IsOpen V)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => g w p q) V)
    (hz : z ∈ V) (hG : IsUnit (g z).det) (k p q : Fin 4) :
    DifferentiableAt ℝ (fun w => christoffel4 g w k p q) z := by
  unfold christoffel4
  have hg2 : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun w => g w a b) z :=
    fun a b => (hg a b).contDiffAt (hV.mem_nhds hz)
  have hg1 : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g w a b) z :=
    fun a b => ((hg2 a b).of_le one_le_two).differentiableAt one_ne_zero
  have hdg1 : ∀ u a b : Fin 4, DifferentiableAt ℝ (fun w => pderiv4 u (fun v => g v a b) w) z :=
    fun u a b => (contDiffAt_pderiv4 (n := 1) u (hg2 a b) (by norm_num)).differentiableAt one_ne_zero
  refine (DifferentiableAt.fun_sum fun d _ => ?_).const_mul _
  exact (differentiableAt_matrix_inv_entry4 hg1 hG k d).fun_mul
    (((hdg1 p q d).add (hdg1 q p d)).sub (hdg1 d p q))

lemma riemann4_pullback_on {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (c i m j : Fin 4) :
    riemann4 (pullbackSym2_4 Φ g) x c i m j =
      ∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
        ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
          riemann4 g (Φ x) r p s q *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
  have hΦ2 : ContDiffOn ℝ 2 Φ U := hΦ.of_le (by norm_num)
  have hg1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g z p q) V :=
    fun p q => (hg p q).of_le one_le_two
  have hΦx3 : ContDiffAt ℝ 3 Φ x := hΦ.contDiffAt (hU.mem_nhds hx)
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (hΦx3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiableAt one_ne_zero
  have hJ_cd2 : ∀ y ∈ U, ∀ k a : Fin 4, ContDiffAt ℝ 2 (fun z => jacobianMat4 Φ z k a) y := by
    intro y hy k a
    unfold jacobianMat4
    have hcy : ContDiffAt ℝ 3 (fun z => Φ z k) y :=
      (coordCLM4 k).contDiff.contDiffAt.comp y (hΦ.contDiffAt (hU.mem_nhds hy))
    exact contDiffAt_pderiv4 (n := 2) a hcy (by norm_num)
  have hJ_diff_x : ∀ k a : Fin 4, DifferentiableAt ℝ (fun z => jacobianMat4 Φ z k a) x :=
    fun k a => ((hJ_cd2 x hx k a).of_le one_le_two).differentiableAt one_ne_zero
  have hddΦ_diff : ∀ k a b : Fin 4,
      DifferentiableAt ℝ (fun z => pderiv4 a (pderiv4 b (fun w => Φ w k)) z) x :=
    fun k a b =>
      (contDiffAt_pderiv4 (n := 1) a (hJ_cd2 x hx k b) (by norm_num)).differentiableAt one_ne_zero
  let Γtilde : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun y k a b =>
    (∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ y) k p q * jacobianMat4 Φ y p a * jacobianMat4 Φ y q b) +
    pderiv4 a (pderiv4 b (fun w => Φ w k)) y
  have hcontJ : ContinuousAt (fun y => (jacobianMat4 Φ y).det) x :=
    (differentiableAt_matrix_det4 hJ_diff_x).continuousAt
  have hg_diff_Φx : ∀ p q : Fin 4, DifferentiableAt ℝ (fun z => g z p q) (Φ x) :=
    fun p q =>
      (((hg p q).contDiffAt (hV.mem_nhds (hmaps hx))).of_le one_le_two).differentiableAt one_ne_zero
  have hcontG : ContinuousAt (fun y => (g (Φ y)).det) x :=
    (differentiableAt_matrix_det4 fun p q => (hg_diff_Φx p q).comp x hΦ_diff).continuousAt
  have hev_chris : ∀ a b : Fin 4,
      (fun y => christoffel4 (pullbackSym2_4 Φ g) y c a b) =ᶠ[nhds x]
      (fun y => ∑ k : Fin 4, (jacobianMat4 Φ y)⁻¹ c k * Γtilde y k a b) := by
    intro a b
    filter_upwards [hU.mem_nhds hx,
                    hcontJ.eventually_ne (isUnit_iff_ne_zero.mp hJ),
                    hcontG.eventually_ne (isUnit_iff_ne_zero.mp hG)] with y hyU hyJ hyG
    exact christoffel4_pullback_on hU hV hmaps hΦ2 hg1 hg_symm hyU
      (isUnit_iff_ne_zero.mpr hyJ) (isUnit_iff_ne_zero.mpr hyG) c a b
  have hc_comp_diff : ∀ k p q : Fin 4,
      DifferentiableAt ℝ (fun y => christoffel4 g (Φ y) k p q) x :=
    fun k p q =>
      (differentiableAt_christoffel4_on hV hg (hmaps hx) hG k p q).comp x hΦ_diff
  have hΓt_diff : ∀ k a b : Fin 4, DifferentiableAt ℝ (fun y => Γtilde y k a b) x := by
    intro k a b
    refine (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => ?_).add
      (hddΦ_diff k a b)
    exact ((hc_comp_diff k p q).fun_mul (hJ_diff_x p a)).fun_mul (hJ_diff_x q b)
  have hdΓt : ∀ u k a b : Fin 4,
      pderiv4 u (fun y => Γtilde y k a b) x =
        (∑ p : Fin 4, ∑ q : Fin 4,
          ((∑ s : Fin 4, pderiv4 s (fun z => christoffel4 g z k p q) (Φ x) * jacobianMat4 Φ x s u) *
             jacobianMat4 Φ x p a * jacobianMat4 Φ x q b +
           christoffel4 g (Φ x) k p q * pderiv4 u (pderiv4 a (fun w => Φ w p)) x *
             jacobianMat4 Φ x q b +
           christoffel4 g (Φ x) k p q * jacobianMat4 Φ x p a *
             pderiv4 u (pderiv4 b (fun w => Φ w q)) x)) +
        pderiv4 u (pderiv4 a (pderiv4 b (fun w => Φ w k))) x := by
    intro u k a b
    dsimp only [Γtilde]
    rw [pderiv4_add
      (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((hc_comp_diff k p q).fun_mul (hJ_diff_x p a)).fun_mul (hJ_diff_x q b))
      (hddΦ_diff k a b) u]
    congr 1
    rw [pderiv4_sum univ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
      ((hc_comp_diff k p q).fun_mul (hJ_diff_x p a)).fun_mul (hJ_diff_x q b)) u]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv4_sum univ (fun q _ =>
      ((hc_comp_diff k p q).fun_mul (hJ_diff_x p a)).fun_mul (hJ_diff_x q b)) u]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv4_mul ((hc_comp_diff k p q).fun_mul (hJ_diff_x p a)) (hJ_diff_x q b) u,
        pderiv4_mul (hc_comp_diff k p q) (hJ_diff_x p a) u,
        pderiv4_comp_vec4 (differentiableAt_christoffel4_on hV hg (hmaps hx) hG k p q) hΦ_diff u]
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    ring
  have hJK_entry : ∀ t k : Fin 4,
      (∑ l : Fin 4, jacobianMat4 Φ x t l * (jacobianMat4 Φ x)⁻¹ l k) =
        if t = k then 1 else 0 := fun t k => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat4 Φ x) hJ) t) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hhalf : ∀ u v : Fin 4,
      pderiv4 u (fun y => christoffel4 (pullbackSym2_4 Φ g) y c v i) x +
      (∑ l : Fin 4, christoffel4 (pullbackSym2_4 Φ g) x c u l *
        christoffel4 (pullbackSym2_4 Φ g) x l v i) =
      ∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
        (pderiv4 u (fun y => Γtilde y r v i) x +
         ∑ s : Fin 4, ∑ t : Fin 4,
           christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * Γtilde x t v i) := by
    intro u v
    rw [pderiv4_eq_of_eventuallyEq (hev_chris v i) u]
    rw [pderiv4_sum univ (fun k _ =>
      (differentiableAt_matrix_inv_entry4 hJ_diff_x hJ c k).fun_mul (hΓt_diff k v i)) u]
    have hd_sum :
        (∑ k : Fin 4, pderiv4 u (fun y => (jacobianMat4 Φ y)⁻¹ c k * Γtilde y k v i) x) =
        ∑ k : Fin 4,
          ((- ∑ r : Fin 4, ∑ l : Fin 4,
              (jacobianMat4 Φ x)⁻¹ c r * pderiv4 u (pderiv4 l (fun w => Φ w r)) x *
                (jacobianMat4 Φ x)⁻¹ l k) * Γtilde x k v i +
           (jacobianMat4 Φ x)⁻¹ c k * pderiv4 u (fun y => Γtilde y k v i) x) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pderiv4_mul (differentiableAt_matrix_inv_entry4 hJ_diff_x hJ c k)
            (hΓt_diff k v i) u,
          pderiv4_matrix_inv_entry4 hJ hJ_diff_x u c k]
      rfl
    rw [hd_sum]
    simp_rw [christoffel4_pullback_on hU hV hmaps hΦ2 hg1 hg_symm hx hJ hG]
    change (∑ k : Fin 4,
          ((- ∑ r : Fin 4, ∑ l : Fin 4,
              (jacobianMat4 Φ x)⁻¹ c r * pderiv4 u (pderiv4 l (fun w => Φ w r)) x *
                (jacobianMat4 Φ x)⁻¹ l k) * Γtilde x k v i +
           (jacobianMat4 Φ x)⁻¹ c k * pderiv4 u (fun y => Γtilde y k v i) x)) +
        (∑ l : Fin 4,
          (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
            ((∑ s : Fin 4, ∑ t : Fin 4,
                christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * jacobianMat4 Φ x t l) +
             pderiv4 u (pderiv4 l (fun w => Φ w r)) x)) *
          (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) = _
    have hprod_collapse :
        (∑ l : Fin 4,
          (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
            ((∑ s : Fin 4, ∑ t : Fin 4,
                christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * jacobianMat4 Φ x t l) +
             pderiv4 u (pderiv4 l (fun w => Φ w r)) x)) *
          (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) =
        (∑ k : Fin 4,
          (∑ r : Fin 4, ∑ l : Fin 4,
            (jacobianMat4 Φ x)⁻¹ c r * pderiv4 u (pderiv4 l (fun w => Φ w r)) x *
              (jacobianMat4 Φ x)⁻¹ l k) * Γtilde x k v i) +
        ∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
          (∑ s : Fin 4, ∑ t : Fin 4,
            christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * Γtilde x t v i) := by
      let C1 : Fin 4 → Fin 4 → ℝ := fun r l =>
        ∑ s : Fin 4, ∑ t : Fin 4,
          christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * jacobianMat4 Φ x t l
      let C2 : Fin 4 → Fin 4 → ℝ := fun r l => pderiv4 u (pderiv4 l (fun w => Φ w r)) x
      change (∑ l : Fin 4, (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r * (C1 r l + C2 r l)) *
          (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) =
        (∑ k : Fin 4, (∑ r : Fin 4, ∑ l : Fin 4,
            (jacobianMat4 Φ x)⁻¹ c r * C2 r l * (jacobianMat4 Φ x)⁻¹ l k) * Γtilde x k v i) +
        ∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
          (∑ s : Fin 4, ∑ t : Fin 4,
            christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * Γtilde x t v i)
      have hsplit2 :
          (∑ l : Fin 4, (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r * (C1 r l + C2 r l)) *
              (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) =
          (∑ k : Fin 4, (∑ r : Fin 4, ∑ l : Fin 4,
              (jacobianMat4 Φ x)⁻¹ c r * C2 r l * (jacobianMat4 Φ x)⁻¹ l k) * Γtilde x k v i) +
          (∑ l : Fin 4, (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r * C1 r l) *
              (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) := by
        simp only [Fin.sum_univ_four]
        ring
      have hsplit1 :
          (∑ l : Fin 4, (∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r * C1 r l) *
              (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) =
          ∑ r : Fin 4, (jacobianMat4 Φ x)⁻¹ c r *
            (∑ l : Fin 4, C1 r l * (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hsplit2, hsplit1]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      dsimp only [C1]
      have hinner_r :
          (∑ l : Fin 4,
            (∑ s : Fin 4, ∑ t : Fin 4,
              christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * jacobianMat4 Φ x t l) *
            (∑ k : Fin 4, (jacobianMat4 Φ x)⁻¹ l k * Γtilde x k v i)) =
          ∑ s : Fin 4, ∑ t : Fin 4, ∑ k : Fin 4,
            christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u * Γtilde x k v i *
              (∑ l : Fin 4, jacobianMat4 Φ x t l * (jacobianMat4 Φ x)⁻¹ l k) := by
        simp only [Fin.sum_univ_four]
        ring
      rw [hinner_r]
      simp_rw [hJK_entry]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      simp [mul_ite]
    rw [hprod_collapse]
    simp only [neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add]
    abel
  have hcurv_eq :
      riemann4 (pullbackSym2_4 Φ g) x c i m j =
        (pderiv4 m (fun y => christoffel4 (pullbackSym2_4 Φ g) y c j i) x +
         ∑ l : Fin 4, christoffel4 (pullbackSym2_4 Φ g) x c m l *
           christoffel4 (pullbackSym2_4 Φ g) x l j i) -
        (pderiv4 j (fun y => christoffel4 (pullbackSym2_4 Φ g) y c m i) x +
         ∑ l : Fin 4, christoffel4 (pullbackSym2_4 Φ g) x c j l *
           christoffel4 (pullbackSym2_4 Φ g) x l m i) := by
    unfold riemann4
    rw [Finset.sum_sub_distrib]
    ring
  rw [hcurv_eq, hhalf m j, hhalf j m, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub]
  congr 1
  rw [hdΓt m r j i, hdΓt j r m i]
  dsimp only [Γtilde]
  have hcomm2 : ∀ k u v : Fin 4,
      pderiv4 u (pderiv4 v (fun w => Φ w k)) x = pderiv4 v (pderiv4 u (fun w => Φ w k)) x :=
    fun k u v => pderiv4_comm u v
      ((coordCLM4 k).contDiff.contDiffAt.comp x (hΦx3.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
  have hcomm3 :
      pderiv4 m (pderiv4 j (pderiv4 i (fun w => Φ w r))) x =
        pderiv4 j (pderiv4 m (pderiv4 i (fun w => Φ w r))) x :=
    pderiv4_comm m j (hJ_cd2 x hx r i)
  have hcd_symm : ∀ s a b : Fin 4,
      pderiv4 s (fun z => christoffel4 g z r a b) (Φ x) =
        pderiv4 s (fun z => christoffel4 g z r b a) (Φ x) := by
    intro s a b
    have hev : (fun z => christoffel4 g z r a b) =ᶠ[nhds (Φ x)]
        (fun z => christoffel4 g z r b a) := by
      filter_upwards [hV.mem_nhds (hmaps hx)] with z hz
      exact christoffel4_symm_on hV hg_symm hz r a b
    exact pderiv4_eq_of_eventuallyEq hev s
  rw [hcomm3]
  have hcancel_dd :
      (∑ p : Fin 4, ∑ q : Fin 4,
        ((∑ s : Fin 4, pderiv4 s (fun z => christoffel4 g z r p q) (Φ x) * jacobianMat4 Φ x s m) *
           jacobianMat4 Φ x p j * jacobianMat4 Φ x q i +
         christoffel4 g (Φ x) r p q * pderiv4 m (pderiv4 j (fun w => Φ w p)) x *
           jacobianMat4 Φ x q i +
         christoffel4 g (Φ x) r p q * jacobianMat4 Φ x p j *
           pderiv4 m (pderiv4 i (fun w => Φ w q)) x) +
       pderiv4 j (pderiv4 m (pderiv4 i (fun w => Φ w r))) x +
       ∑ s : Fin 4, ∑ t : Fin 4,
         christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s m *
           ((∑ p : Fin 4, ∑ q : Fin 4,
               christoffel4 g (Φ x) t p q * jacobianMat4 Φ x p j * jacobianMat4 Φ x q i) +
            pderiv4 j (pderiv4 i (fun w => Φ w t)) x)) -
      (∑ p : Fin 4, ∑ q : Fin 4,
        ((∑ s : Fin 4, pderiv4 s (fun z => christoffel4 g z r p q) (Φ x) * jacobianMat4 Φ x s j) *
           jacobianMat4 Φ x p m * jacobianMat4 Φ x q i +
         christoffel4 g (Φ x) r p q * pderiv4 j (pderiv4 m (fun w => Φ w p)) x *
           jacobianMat4 Φ x q i +
         christoffel4 g (Φ x) r p q * jacobianMat4 Φ x p m *
           pderiv4 j (pderiv4 i (fun w => Φ w q)) x) +
       pderiv4 j (pderiv4 m (pderiv4 i (fun w => Φ w r))) x +
       ∑ s : Fin 4, ∑ t : Fin 4,
         christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s j *
           ((∑ p : Fin 4, ∑ q : Fin 4,
               christoffel4 g (Φ x) t p q * jacobianMat4 Φ x p m * jacobianMat4 Φ x q i) +
            pderiv4 m (pderiv4 i (fun w => Φ w t)) x)) =
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j -
       ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s j * jacobianMat4 Φ x q m) +
      (∑ s : Fin 4, ∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j -
       ∑ s : Fin 4, ∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s j * jacobianMat4 Φ x q m) := by
    have h1 :
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r p q * pderiv4 m (pderiv4 j (fun w => Φ w p)) x *
            jacobianMat4 Φ x q i) =
        ∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r p q * pderiv4 j (pderiv4 m (fun w => Φ w p)) x *
            jacobianMat4 Φ x q i := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hcomm2 p m j]
    have h2 :
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r p q * jacobianMat4 Φ x p j *
            pderiv4 m (pderiv4 i (fun w => Φ w q)) x) =
        ∑ s : Fin 4, ∑ t : Fin 4,
          christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s j *
            pderiv4 m (pderiv4 i (fun w => Φ w t)) x := rfl
    have h3 :
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r p q * jacobianMat4 Φ x p m *
            pderiv4 j (pderiv4 i (fun w => Φ w q)) x) =
        ∑ s : Fin 4, ∑ t : Fin 4,
          christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s m *
            pderiv4 j (pderiv4 i (fun w => Φ w t)) x := rfl
    have hd1 : ∀ u v : Fin 4,
        (∑ p : Fin 4, ∑ q : Fin 4,
          (∑ s : Fin 4, pderiv4 s (fun z => christoffel4 g z r p q) (Φ x) * jacobianMat4 Φ x s u) *
            jacobianMat4 Φ x p v * jacobianMat4 Φ x q i) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
          pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s u * jacobianMat4 Φ x q v := by
      intro u v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hcd_symm s q p]
      ring
    have hq1 : ∀ u v : Fin 4,
        (∑ s : Fin 4, ∑ t : Fin 4,
          christoffel4 g (Φ x) r s t * jacobianMat4 Φ x s u *
            (∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g (Φ x) t p q * jacobianMat4 Φ x p v * jacobianMat4 Φ x q i)) =
        ∑ s : Fin 4, ∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s u * jacobianMat4 Φ x q v := by
      intro u v
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [Finset.sum_add_distrib, mul_add]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, hd1 m j, hd1 j m, hq1 m j, hq1 j m]
    linarith
  rw [hcancel_dd]
  have hd_swap :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s j * jacobianMat4 Φ x q m) =
      ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        pderiv4 q (fun z => christoffel4 g z r s p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun q _ => by ring
  have hd_keep :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j) =
      ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        pderiv4 s (fun z => christoffel4 g z r q p) (Φ x) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hq_keep :
      (∑ s : Fin 4, ∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j) =
      ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        (∑ t : Fin 4, christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
    have h1 : ∀ s : Fin 4,
        (∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j) =
        ∑ p : Fin 4, ∑ q : Fin 4,
          (∑ t : Fin 4, christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p) *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Finset.sum_mul]
    simp_rw [h1]
    rw [Finset.sum_comm]
  have hq_swap :
      (∑ s : Fin 4, ∑ t : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        christoffel4 g (Φ x) r s t * christoffel4 g (Φ x) t q p *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s j * jacobianMat4 Φ x q m) =
      ∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
        (∑ t : Fin 4, christoffel4 g (Φ x) r q t * christoffel4 g (Φ x) t s p) *
          jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
    have h1 : ∀ q : Fin 4,
        (∑ t : Fin 4, ∑ p : Fin 4, ∑ s : Fin 4,
          christoffel4 g (Φ x) r q t * christoffel4 g (Φ x) t s p *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x q j * jacobianMat4 Φ x s m) =
        ∑ p : Fin 4, ∑ s : Fin 4,
          (∑ t : Fin 4, christoffel4 g (Φ x) r q t * christoffel4 g (Φ x) t s p) *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j := by
      intro q
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hd_swap, hd_keep, hq_keep, hq_swap]
  unfold riemann4
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun q _ => by ring

lemma ricci4_pullback_on {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4} {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det) (i j : Fin 4) :
    ricci4 (pullbackSym2_4 Φ g) x i j =
      ∑ p : Fin 4, ∑ q : Fin 4,
        ricci4 g (Φ x) p q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j := by
  have hKJ : ∀ r s : Fin 4,
      (∑ m : Fin 4, (jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m) =
        if r = s then 1 else 0 := fun r s => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (jacobianMat4 Φ x) hJ) s) r
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    calc
      (∑ m : Fin 4, (jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m)
        = ∑ m : Fin 4, jacobianMat4 Φ x s m * (jacobianMat4 Φ x)⁻¹ m r :=
            Finset.sum_congr rfl fun m _ => mul_comm _ _
      _ = if s = r then 1 else 0 := this
      _ = if r = s then 1 else 0 := by simp [eq_comm]
  unfold ricci4
  simp_rw [riemann4_pullback_on hU hV hmaps hΦ hg hg_symm hx hJ hG]
  have hinner : ∀ m r : Fin 4,
      (jacobianMat4 Φ x)⁻¹ m r *
        (∑ p : Fin 4, ∑ s : Fin 4, ∑ q : Fin 4,
          riemann4 g (Φ x) r p s q *
            jacobianMat4 Φ x p i * jacobianMat4 Φ x s m * jacobianMat4 Φ x q j) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        (riemann4 g (Φ x) r p s q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) *
          ((jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m) := by
    intro m r
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap_r :
      (∑ r : Fin 4, ∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
        (riemann4 g (Φ x) r p s q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) *
          ((jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m)) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
        (riemann4 g (Φ x) r p s q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) *
          (∑ m : Fin 4, (jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m) := by
    have hm : ∀ r : Fin 4,
        (∑ m : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
          (riemann4 g (Φ x) r p s q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) *
            ((jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m)) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ s : Fin 4,
          (riemann4 g (Φ x) r p s q * jacobianMat4 Φ x p i * jacobianMat4 Φ x q j) *
            (∑ m : Fin 4, (jacobianMat4 Φ x)⁻¹ m r * jacobianMat4 Φ x s m) := by
      intro r
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  rw [hswap_r]
  simp_rw [hKJ]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]

/-- If `(Φ^* g)` has vanishing Ricci tensor at `x ∈ U` and `DΦ(x)` is nonsingular, then `Ric(g)`
vanishes at `Φ x`. -/
lemma ricci4_eq_zero_of_pullback_eq_zero {Φ : Vec4 → Vec4} {g : Sym2Field4} {U V : Set Vec4}
    {x : Vec4}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo Φ U V)
    (hΦ : ContDiffOn ℝ 3 Φ U)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun z => g z p q) V)
    (hg_symm : ∀ z ∈ V, (g z).IsSymm)
    (hx : x ∈ U)
    (hJ : IsUnit (jacobianMat4 Φ x).det)
    (hG : IsUnit (g (Φ x)).det)
    (hpb : ∀ i j : Fin 4, ricci4 (pullbackSym2_4 Φ g) x i j = 0) :
    ∀ p q : Fin 4, ricci4 g (Φ x) p q = 0 := by
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q => ricci4 g (Φ x) p q
  let J : Matrix (Fin 4) (Fin 4) ℝ := jacobianMat4 Φ x
  have hmat : J.transpose * R * J = 0 := by
    ext i j
    rw [Matrix.zero_apply]
    calc
      (J.transpose * R * J) i j
          = ∑ p : Fin 4, ∑ q : Fin 4, ricci4 g (Φ x) p q * J p i * J q j := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      _ = ricci4 (pullbackSym2_4 Φ g) x i j :=
            (ricci4_pullback_on hU hV hmaps hΦ hg hg_symm hx hJ hG i j).symm
      _ = 0 := hpb i j
  have hJt : (J⁻¹).transpose * J.transpose = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv J hJ, Matrix.transpose_one]
  have hR0 : R = 0 := by
    calc
      R = ((J⁻¹).transpose * J.transpose) * R * (J * J⁻¹) := by
            rw [hJt, Matrix.mul_nonsing_inv J hJ, Matrix.one_mul, Matrix.mul_one]
      _ = (J⁻¹).transpose * (J.transpose * R * J) * J⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [hmat, Matrix.mul_zero, Matrix.zero_mul]
  intro p q
  exact congr_fun (congr_fun hR0 p) q

/-! ### 3. Killing self-acceleration identity and covariant-to-Hamiltonian geodesic equations -/

/-- For any smooth Lorentzian metric `g` and Killing field `K` on `Ω`, the lowered self-covariant
derivative satisfies `g_{νσ} (∇_K K)^σ = -½ ∂_ν (g(K, K))`. -/
lemma covDerivVec4_self_killing_lower {g : Sym2Field4} {K : VecField4} {Ω : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω) (hK : IsKillingField4 K g Ω)
    {x : Vec4} (hx : x ∈ Ω) (ν : Fin 4) :
    (∑ σ : Fin 4, g x ν σ * covDerivVec4 g K K x σ) =
      -(1 / 2 : ℝ) * pderiv4 ν (killingNorm4 K g) x := by
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hK_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => K z a) x := fun a =>
    (((hK.smooth a).contDiffAt (hg.open_domain.mem_nhds hx)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hdet_ne : (g x).det ≠ 0 := ne_of_lt (hg.lorentzian x hx).det_neg
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian x hx).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hGinv : ∀ ρ : Fin 4,
      (∑ σ : Fin 4, g x ν σ * (g x)⁻¹ σ ρ) = if ν = ρ then 1 else 0 := fun ρ => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g x) hu) ν) ρ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hchris_low : ∀ μ ρ : Fin 4,
      (∑ σ : Fin 4, g x ν σ * christoffel4 g x σ μ ρ) =
        (1 / 2 : ℝ) * (pderiv4 μ (fun y => g y ρ ν) x +
          pderiv4 ρ (fun y => g y μ ν) x -
          pderiv4 ν (fun y => g y μ ρ) x) := by
    intro μ ρ
    unfold christoffel4
    have hsum :
        (∑ σ : Fin 4, g x ν σ *
          ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (pderiv4 μ (fun y => g y ρ τ) x +
             pderiv4 ρ (fun y => g y μ τ) x -
             pderiv4 τ (fun y => g y μ ρ) x))) =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (∑ σ : Fin 4, g x ν σ * (g x)⁻¹ σ τ) *
            (pderiv4 μ (fun y => g y ρ τ) x +
             pderiv4 ρ (fun y => g y μ τ) x -
             pderiv4 τ (fun y => g y μ ρ) x) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsum]
    simp_rw [hGinv]
    simp
  have hd_norm :
      pderiv4 ν (killingNorm4 K g) x =
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          (pderiv4 ν (fun y => K y μ) x * g x μ ρ * K x ρ +
           K x μ * pderiv4 ν (fun y => g y μ ρ) x * K x ρ +
           K x μ * g x μ ρ * pderiv4 ν (fun y => K y ρ) x) := by
    unfold killingNorm4 quadForm4 bilinForm4
    rw [pderiv4_sum univ (fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
      ((hK_diff μ).fun_mul (hg_diff μ ρ)).fun_mul (hK_diff ρ)) ν]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [pderiv4_sum univ (fun ρ _ =>
      ((hK_diff μ).fun_mul (hg_diff μ ρ)).fun_mul (hK_diff ρ)) ν]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul ((hK_diff μ).fun_mul (hg_diff μ ρ)) (hK_diff ρ) ν,
        pderiv4_mul (hK_diff μ) (hg_diff μ ρ) ν]
    ring
  have hlie : ∀ μ : Fin 4,
      (∑ ρ : Fin 4, K x ρ * pderiv4 ρ (fun y => g y μ ν) x) =
        -(∑ ρ : Fin 4, g x ρ ν * pderiv4 μ (fun y => K y ρ) x) -
         (∑ ρ : Fin 4, g x μ ρ * pderiv4 ν (fun y => K y ρ) x) := by
    intro μ
    have h0 := hK.killing x hx μ ν
    unfold lieDerivMetric4 at h0
    linarith
  unfold covDerivVec4 covDerivAlongVec4
  have hsplit :
      (∑ σ : Fin 4, g x ν σ *
        ((∑ μ : Fin 4, K x μ * pderiv4 μ (fun y => K y σ) x) +
         (∑ μ : Fin 4, ∑ ρ : Fin 4, christoffel4 g x σ μ ρ * K x μ * K x ρ))) =
      (∑ μ : Fin 4, K x μ * ∑ σ : Fin 4, g x ν σ * pderiv4 μ (fun y => K y σ) x) +
      (∑ μ : Fin 4, ∑ ρ : Fin 4, K x μ * K x ρ *
        (∑ σ : Fin 4, g x ν σ * christoffel4 g x σ μ ρ)) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hsplit]
  simp_rw [hchris_low]
  have halg :
      (∑ μ : Fin 4, K x μ * ∑ σ : Fin 4, g x ν σ * pderiv4 μ (fun y => K y σ) x) +
      (∑ μ : Fin 4, ∑ ρ : Fin 4, K x μ * K x ρ *
        ((1 / 2 : ℝ) * (pderiv4 μ (fun y => g y ρ ν) x +
          pderiv4 ρ (fun y => g y μ ν) x -
          pderiv4 ν (fun y => g y μ ρ) x))) =
      (∑ μ : Fin 4, K x μ *
        ((∑ σ : Fin 4, g x σ ν * pderiv4 μ (fun y => K y σ) x) +
         (∑ ρ : Fin 4, K x ρ * pderiv4 ρ (fun y => g y μ ν) x))) -
      (1 / 2 : ℝ) * (∑ μ : Fin 4, ∑ ρ : Fin 4,
        K x μ * pderiv4 ν (fun y => g y μ ρ) x * K x ρ) := by
    simp only [Fin.sum_univ_four]
    fin_cases ν <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      simp only [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
      ring
  rw [halg]
  simp_rw [hlie]
  rw [hd_norm]
  simp only [Fin.sum_univ_four]
  fin_cases ν <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    simp only [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]
    ring

/-- If `K` is a Killing vector field on `Ω` and `d(g(K, K))(x) = 0` at `x ∈ Ω`, then
`(∇_K K)(x) = 0`. -/
lemma covDerivVec4_self_eq_zero_of_pderiv_killingNorm_zero
    {g : Sym2Field4} {K : VecField4} {Ω : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω) (hK : IsKillingField4 K g Ω)
    {x : Vec4} (hx : x ∈ Ω)
    (hd0 : ∀ ν : Fin 4, pderiv4 ν (killingNorm4 K g) x = 0) :
    covDerivVec4 g K K x = 0 := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian x hx).det_neg)
  have hlow : ∀ ν : Fin 4, (∑ σ : Fin 4, g x ν σ * covDerivVec4 g K K x σ) = 0 := by
    intro ν
    rw [covDerivVec4_self_killing_lower hg hK hx ν, hd0 ν, mul_zero]
  ext τ
  have hinv_mul : ((g x)⁻¹ * g x) = 1 := Matrix.nonsing_inv_mul (g x) hu
  have hτ :
      covDerivVec4 g K K x τ =
        ∑ ν : Fin 4, (g x)⁻¹ τ ν * (∑ σ : Fin 4, g x ν σ * covDerivVec4 g K K x σ) := by
    calc
      covDerivVec4 g K K x τ
          = ∑ σ : Fin 4, ((g x)⁻¹ * g x) τ σ * covDerivVec4 g K K x σ := by
              rw [hinv_mul]; simp [Matrix.one_apply]
      _ = ∑ ν : Fin 4, (g x)⁻¹ τ ν * (∑ σ : Fin 4, g x ν σ * covDerivVec4 g K K x σ) := by
              simp only [Matrix.mul_apply, Fin.sum_univ_four]
              ring
  rw [hτ]
  simp [hlow]

/-- Covariant-to-Hamiltonian reduction for any `C²` affinely parametrized geodesic `γ : I → E`
of a smooth Lorentzian metric `g` on `E`: defining `v(t) = γ̇(t)` and `p_α(t) = g_{αμ}(γ(t)) v^μ(t)`,
one has `v^μ = g^{μν} p_ν`, `g(v, v) = g^{μν} p_μ p_ν`, and Hamilton's momentum ODE
`ṗ_α(s) = -½ (∂_α g^{μν})(γ(s)) p_μ(s) p_ν(s)`. -/
lemma hamilton_eq_of_isAffineGeodesicOn4
    {g : Sym2Field4} {E : Set Vec4} {I : Set ℝ} {γ : ℝ → Vec4}
    (hg : IsSmoothLorentzianMetric4 g E)
    (hγ : IsAffineGeodesicOn4 g E I γ)
    {s : ℝ} (hs : s ∈ I) :
    let v : ℝ → Vec4 := fun t μ => deriv (fun u => γ u μ) t
    let p : ℝ → Vec4 := fun t α => ∑ μ : Fin 4, g (γ t) α μ * v t μ
    (∀ μ : Fin 4, HasDerivAt (fun u => γ u μ) (v s μ) s) ∧
    (∀ μ : Fin 4, v s μ = ∑ ν : Fin 4, (g (γ s))⁻¹ μ ν * p s ν) ∧
    (quadForm4 (g (γ s)) (v s) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (g (γ s))⁻¹ μ ν * p s μ * p s ν) ∧
    (∀ α : Fin 4,
      HasDerivAt (fun t => p t α)
        (-(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          pderiv4 α (fun x => (g x)⁻¹ μ ν) (γ s) * p s μ * p s ν) s) := by
  intro v p
  have hxE : γ s ∈ E := hγ.in_domain s hs
  have hu : IsUnit (g (γ s)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian (γ s) hxE).det_neg)
  have hgs : ∀ a b : Fin 4, g (γ s) a b = g (γ s) b a := fun a b => by
    have := congr_fun (congr_fun (hg.lorentzian (γ s) hxE).symm b) a
    simpa [Matrix.transpose_apply] using this
  have hγ_cd2 : ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun u => γ u μ) s :=
    fun μ => (hγ.smooth_curve μ).contDiffAt (hγ.open_interval.mem_nhds hs)
  have hγ_hd1 : ∀ μ : Fin 4, HasDerivAt (fun u => γ u μ) (v s μ) s := fun μ =>
    (((hγ_cd2 μ).of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hγ_hd2 : ∀ μ : Fin 4,
      HasDerivAt (fun t => v t μ) (deriv (fun t => deriv (fun u => γ u μ) t) s) s := by
    intro μ
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hcd1 : ContDiffAt ℝ 1 (ev1 ∘ fderiv ℝ (fun u => γ u μ)) s :=
      ev1.contDiff.contDiffAt.comp s ((hγ_cd2 μ).fderiv_right (m := 1) (by norm_num))
    have heq_d : (ev1 ∘ fderiv ℝ (fun u => γ u μ)) = deriv (fun u => γ u μ) := by
      ext t; rfl
    rw [heq_d] at hcd1
    exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
  have hv_from_p : ∀ μ : Fin 4, v s μ = ∑ ν : Fin 4, (g (γ s))⁻¹ μ ν * p s ν := by
    intro μ
    have hinv_mul : ((g (γ s))⁻¹ * g (γ s)) = 1 := Matrix.nonsing_inv_mul (g (γ s)) hu
    calc
      v s μ = ∑ ρ : Fin 4, ((g (γ s))⁻¹ * g (γ s)) μ ρ * v s ρ := by
              rw [hinv_mul]; simp [Matrix.one_apply]
      _ = ∑ ν : Fin 4, (g (γ s))⁻¹ μ ν * p s ν := by
              dsimp only [p]
              simp only [Matrix.mul_apply, Fin.sum_univ_four]
              ring
  have hquad_eq :
      quadForm4 (g (γ s)) (v s) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (g (γ s))⁻¹ μ ν * p s μ * p s ν := by
    unfold quadForm4 bilinForm4
    have h1 :
        (∑ μ : Fin 4, ∑ ρ : Fin 4, v s μ * g (γ s) μ ρ * v s ρ) =
        ∑ μ : Fin 4, v s μ * p s μ := by
      simp only [Fin.sum_univ_four, p]
      ring
    rw [h1]
    simp_rw [hv_from_p]
    simp only [Fin.sum_univ_four]
    ring
  refine ⟨hγ_hd1, hv_from_p, hquad_eq, ?_⟩
  intro α
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) (γ s) := fun a b =>
    (((hg.smooth a b).contDiffAt (hg.open_domain.mem_nhds hxE)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hterm_hd : ∀ μ : Fin 4,
      HasDerivAt (fun t => g (γ t) α μ * v t μ)
        ((∑ ρ : Fin 4, v s ρ * pderiv4 ρ (fun x => g x α μ) (γ s)) * v s μ +
         g (γ s) α μ * deriv (fun t => deriv (fun u => γ u μ) t) s) s := by
    intro μ
    exact (hasDerivAt_comp_vec4_curve (hg_diff α μ) hγ_hd1).mul (hγ_hd2 μ)
  have hsum_hd :
      HasDerivAt (fun t => p t α)
        (∑ μ : Fin 4,
          ((∑ ρ : Fin 4, v s ρ * pderiv4 ρ (fun x => g x α μ) (γ s)) * v s μ +
           g (γ s) α μ * deriv (fun t => deriv (fun u => γ u μ) t) s)) s :=
    HasDerivAt.fun_sum fun μ _ => hterm_hd μ
  have haccel : ∀ μ : Fin 4,
      deriv (fun t => deriv (fun u => γ u μ) t) s =
        - ∑ ρ : Fin 4, ∑ τ : Fin 4, christoffel4 g (γ s) μ ρ τ * v s ρ * v s τ := by
    intro μ
    have h0 := congr_fun (hγ.accel_zero s hs) μ
    unfold geodesicAccel4 at h0
    dsimp only [Pi.zero_apply] at h0
    dsimp only [v]
    linarith
  have hGinv : ∀ σ : Fin 4,
      (∑ μ : Fin 4, g (γ s) α μ * (g (γ s))⁻¹ μ σ) = if α = σ then 1 else 0 := fun σ => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv (g (γ s)) hu) α) σ
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hchris_low : ∀ ρ τ : Fin 4,
      (∑ μ : Fin 4, g (γ s) α μ * christoffel4 g (γ s) μ ρ τ) =
        (1 / 2 : ℝ) * (pderiv4 ρ (fun x => g x τ α) (γ s) +
          pderiv4 τ (fun x => g x ρ α) (γ s) -
          pderiv4 α (fun x => g x ρ τ) (γ s)) := by
    intro ρ τ
    unfold christoffel4
    have hsum :
        (∑ μ : Fin 4, g (γ s) α μ *
          ((1 / 2 : ℝ) * ∑ σ : Fin 4, (g (γ s))⁻¹ μ σ *
            (pderiv4 ρ (fun x => g x τ σ) (γ s) +
             pderiv4 τ (fun x => g x ρ σ) (γ s) -
             pderiv4 σ (fun x => g x ρ τ) (γ s)))) =
        (1 / 2 : ℝ) * ∑ σ : Fin 4,
          (∑ μ : Fin 4, g (γ s) α μ * (g (γ s))⁻¹ μ σ) *
            (pderiv4 ρ (fun x => g x τ σ) (γ s) +
             pderiv4 τ (fun x => g x ρ σ) (γ s) -
             pderiv4 σ (fun x => g x ρ τ) (γ s)) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsum]
    simp_rw [hGinv]
    simp
  have hdg_symm : ∀ r a b : Fin 4,
      pderiv4 r (fun x => g x a b) (γ s) = pderiv4 r (fun x => g x b a) (γ s) := by
    intro r a b
    have hev : (fun x => g x a b) =ᶠ[nhds (γ s)] (fun x => g x b a) := by
      filter_upwards [hg.open_domain.mem_nhds hxE] with z hz
      have := congr_fun (congr_fun (hg.lorentzian z hz).symm b) a
      simpa [Matrix.transpose_apply] using this
    exact pderiv4_eq_of_eventuallyEq hev r
  have hrhs_eq :
      (∑ μ : Fin 4,
        ((∑ ρ : Fin 4, v s ρ * pderiv4 ρ (fun x => g x α μ) (γ s)) * v s μ +
         g (γ s) α μ * deriv (fun t => deriv (fun u => γ u μ) t) s)) =
      -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        pderiv4 α (fun x => (g x)⁻¹ μ ν) (γ s) * p s μ * p s ν := by
    simp_rw [haccel]
    have hstep1 :
        (∑ μ : Fin 4,
          ((∑ ρ : Fin 4, v s ρ * pderiv4 ρ (fun x => g x α μ) (γ s)) * v s μ +
           g (γ s) α μ * (- ∑ ρ : Fin 4, ∑ τ : Fin 4,
             christoffel4 g (γ s) μ ρ τ * v s ρ * v s τ))) =
        (∑ ρ : Fin 4, ∑ μ : Fin 4, v s ρ * v s μ * pderiv4 ρ (fun x => g x α μ) (γ s)) -
        (∑ ρ : Fin 4, ∑ τ : Fin 4, v s ρ * v s τ *
          (∑ μ : Fin 4, g (γ s) α μ * christoffel4 g (γ s) μ ρ τ)) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hstep1]
    simp_rw [hchris_low]
    have hstep2 :
        (∑ ρ : Fin 4, ∑ μ : Fin 4, v s ρ * v s μ * pderiv4 ρ (fun x => g x α μ) (γ s)) -
        (∑ ρ : Fin 4, ∑ τ : Fin 4, v s ρ * v s τ *
          ((1 / 2 : ℝ) * (pderiv4 ρ (fun x => g x τ α) (γ s) +
            pderiv4 τ (fun x => g x ρ α) (γ s) -
            pderiv4 α (fun x => g x ρ τ) (γ s)))) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ τ : Fin 4,
          pderiv4 α (fun x => g x ρ τ) (γ s) * v s ρ * v s τ := by
      simp only [Fin.sum_univ_four]
      fin_cases α <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        simp_rw [hdg_symm _ 0 1, hdg_symm _ 0 2, hdg_symm _ 0 3,
                 hdg_symm _ 1 2, hdg_symm _ 1 3, hdg_symm _ 2 3]
        ring
    rw [hstep2]
    simp_rw [pderiv4_matrix_inv_entry4 hu hg_diff α]
    have hginv_symm : ∀ a b : Fin 4, (g (γ s))⁻¹ a b = (g (γ s))⁻¹ b a := by
      intro a b
      have hsymm_mat : ((g (γ s))⁻¹).IsSymm := by
        unfold Matrix.IsSymm
        rw [Matrix.transpose_nonsing_inv, (hg.lorentzian (γ s) hxE).symm]
      have := congr_fun (congr_fun hsymm_mat b) a
      simpa [Matrix.transpose_apply] using this
    simp_rw [hv_from_p]
    simp only [Fin.sum_univ_four]
    simp_rw [hginv_symm 0 1, hginv_symm 0 2, hginv_symm 0 3,
             hginv_symm 1 2, hginv_symm 1 3, hginv_symm 2 3]
    ring
  rwa [hrhs_eq] at hsum_hd

end TruthMines.DegenerateErgoregionKillingExtension
