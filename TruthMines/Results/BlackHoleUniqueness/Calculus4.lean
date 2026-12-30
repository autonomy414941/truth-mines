module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
public import TruthMines.Results.BlackHoleUniqueness.Defs
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.ChartJet

/-!
# Four-dimensional coordinate calculus, diffeomorphism pullback, and hyperplane extension

Foundational 4D calculus and tensor transformation lemmas on `Vec4 = EuclideanSpace ℝ (Fin 4)`:
* Coordinate partial-derivative rules (`pderiv4`), directional 1D reduction (`pderiv4_eq_of_hasDerivAt`),
  Schwarz symmetry (`pderiv4_comm`), and matrix-inverse differentiation (`pderiv4_matrix_inv_entry4`).
* Smoothness of `christoffel4`, `riemann4`, and `ricci4` on open domains (`contDiffOn_ricci4`) and
  zero-extension across coordinate hyperplanes (`eq_zero_on_of_eq_zero_off_coord_zero4`).
* Local diffeomorphism pullback invariance of `IsLorentzianMatrix4`, `christoffel4`, `riemann4`,
  and `ricci4` on open domains (`isLorentzianMatrix4_conj`, `ricci4_pullback_on`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

open TruthMines.Core.Geometry.Lorentzian

/-! ### 1. Coordinate projections, basis vectors, and `pderiv4` rules -/

/-- Continuous linear projection `x ↦ x μ` on `Vec4`. -/
def coordCLM4 (μ : Fin 4) : Vec4 →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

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

lemma basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  simp [basisVec4, PiLp.single_apply, eq_comm]

lemma shift_basisVec4_apply (x : Vec4) (μ ν : Fin 4) (t : ℝ) :
    (x + t • basisVec4 μ) ν = x ν + if ν = μ then t else 0 := by
  simp [basisVec4_apply]

lemma vec4_eq_sum_basisVec4 (v : Vec4) :
    v = ∑ μ : Fin 4, (v μ) • basisVec4 μ := by
  ext ν
  simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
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

/-- Reduction of `pderiv4 μ f x` to a 1D `HasDerivAt` along `t ↦ x + t • basisVec4 μ` at `t = 0`. -/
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

lemma pderiv4_sum {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ} {x : Vec4}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (μ : Fin 4) :
    pderiv4 μ (fun z => ∑ a ∈ s, f a z) x = ∑ a ∈ s, pderiv4 μ (f a) x := by
  unfold pderiv4
  have hd : HasFDerivAt (fun z => ∑ a ∈ s, f a z) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [hd.fderiv, _root_.sum_apply]

lemma pderiv4_comm (μ ν : Fin 4) {f : Vec4 → ℝ} {x : Vec4} (hf : ContDiffAt ℝ 2 f x) :
    pderiv4 μ (pderiv4 ν f) x = pderiv4 ν (pderiv4 μ f) x :=
  TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.chartJet_comm hf μ ν

/-- Christoffel symbols agree for metrics with the same germ on an open chart. -/
lemma christoffel4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ x ∈ U, g₁ x = g₂ x) {x : Vec4} (hx : x ∈ U) (c a b : Fin 4) :
    christoffel4 g₁ x c a b = christoffel4 g₂ x c a b := by
  unfold christoffel4
  rw [heq x hx]
  congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
  have hpd : ∀ u p q : Fin 4,
      pderiv4 u (fun z => g₁ z p q) x = pderiv4 u (fun z => g₂ z p q) x := fun u p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ u
    filter_upwards [hU.mem_nhds hx] with z hz
    exact congr_fun (congr_fun (heq z hz) p) q
  rw [hpd a b ρ, hpd b a ρ, hpd ρ a b]

/-- Interchanging the two curvature directions negates the coordinate Riemann endomorphism. -/
theorem riemann4_skew_directions (h : Sym2Field4) (x : Vec4) (a b i j : Fin 4) :
    riemann4 h x a b i j = -riemann4 h x a b j i := by
  unfold riemann4
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- The Riemann tensor is local in every coordinate, before taking a contraction. -/
theorem riemann4_congr_open {h k : Sym2Field4} {O : Set Vec4} (op : IsOpen O)
    (eq : ∀y∈O,h y=k y) {x : Vec4} (hx:x∈O) (s b i j : Fin 4) :
    riemann4 h x s b i j=riemann4 k x s b i j := by
  have ge (a b d : Fin 4) : (fun y=>christoffel4 h y a b d) =ᶠ[𝓝 x]
      (fun y=>christoffel4 k y a b d) :=
    Filter.mem_of_superset (op.mem_nhds hx) fun y hy=>christoffel4_congr_open op eq hy a b d
  unfold riemann4
  rw [pderiv4_eq_of_eventuallyEq (ge s j b) i,pderiv4_eq_of_eventuallyEq (ge s i b) j]
  simp_rw [christoffel4_congr_open op eq hx]

/-- The Ricci contraction agrees for metrics equal on the open coordinate neighborhood. -/
lemma ricci4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ y ∈ U, g₁ y = g₂ y) {x : Vec4} (hx : x ∈ U)
    (μ ν : Fin 4) :
    ricci4 g₁ x μ ν = ricci4 g₂ x μ ν := by
  exact Finset.sum_congr rfl fun σ _ => riemann4_congr_open hU heq hx σ μ σ ν

/-! ### 2. Smoothness of `4 × 4` matrix inverses, curvature tensors, and hyperplane extension -/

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
  exact Coordinate.smooth_christoffel basisVec4 hΩ hg hdet σ μ ν

lemma contDiffOn_riemann4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (σ ρ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x σ ρ μ ν) Ω := by
  exact Coordinate.smooth_riemann basisVec4 hΩ hg hdet σ ρ μ ν

lemma contDiffOn_ricci4 {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ricci4 g x μ ν) Ω := by
  exact Coordinate.smooth_ricci basisVec4 hΩ hg hdet μ ν

/-- Any continuous function `F` on an open set `Ω ⊆ ℝ⁴` that vanishes away from a coordinate
hyperplane `{x | x μ = 0}` vanishes everywhere on `Ω`. -/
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
        simpa [γ, hxμ0] using this
      exact hzero (γ t) htΩ (by rw [hcoord]; exact ht0)
    have htend0 : Tendsto (F ∘ γ) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds 0) :=
      tendsto_const_nhds.congr' hev0.symm
    exact tendsto_nhds_unique htend htend0

/-! ### 3. Local diffeomorphism pullback of 4D Lorentzian metrics and Ricci curvature -/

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
  calc
    _ = ∑ m : Fin 4, jacobianMat4 Φ x m a * pderiv4 m f (Φ x) :=
      Coordinate.partialAlong_comp_at basisVec4 coordCLM4 vec4_eq_sum_basisVec4 hΦ hf a
    _ = _ := Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- Congruence `Jᵀ M J` by any nonsingular `4 × 4` matrix `J` preserves `IsLorentzianMatrix4`. -/
lemma isLorentzianMatrix4_conj {M J : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzianMatrix4 M) (hJ : IsUnit J.det) :
    IsLorentzianMatrix4 (J.transpose * M * J) := by
  let mapInv : Vec4 → Vec4 := fun w =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm (J⁻¹.mulVec (WithLp.equiv 2 (Fin 4 → ℝ) w))
  have hmulVec : ∀ w : Vec4, ∀ μ : Fin 4, ( ∑ ν : Fin 4, J μ ν * mapInv w ν ) = w μ := by
    intro w μ
    have h1 : J.mulVec (J⁻¹.mulVec (WithLp.equiv 2 (Fin 4 → ℝ) w)) =
        WithLp.equiv 2 (Fin 4 → ℝ) w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJ, Matrix.one_mulVec]
    exact congr_fun h1 μ
  have hquad : ∀ w : Vec4, quadForm4 (J.transpose * M * J) (mapInv w) = quadForm4 M w := by
    intro w
    unfold quadForm4 bilinForm4
    have hlhs :
        (∑ a : Fin 4, ∑ b : Fin 4, (J.transpose * M * J) a b * mapInv w a * mapInv w b) =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          M μ ν * (∑ a : Fin 4, J μ a * mapInv w a) * (∑ b : Fin 4, J ν b * mapInv w b) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hlhs]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [hmulVec w μ, hmulVec w ν]
  have hmap_lin : ∀ (c₁ c₂ c₃ : ℝ) (e₁ e₂ e₃ : Vec4),
      mapInv (c₁ • e₁ + c₂ • e₂ + c₃ • e₃) =
        c₁ • mapInv e₁ + c₂ • mapInv e₂ + c₃ • mapInv e₃ := by
    intro c₁ c₂ c₃ e₁ e₂ e₃
    ext a
    simp only [mapInv, WithLp.equiv_symm_apply, WithLp.equiv_apply, PiLp.add_apply,
      PiLp.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, smul_eq_mul]
    ring
  refine
    { isSymm := by
        ext a b
        simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four]
        have hs : ∀ μ ν : Fin 4, M μ ν = M ν μ := fun μ ν => by
          have := congr_fun (congr_fun hM.isSymm ν) μ
          simpa [Matrix.transpose_apply] using this
        simp_rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
        ring
      det_neg := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
        have hJ2 : 0 < J.det ^ 2 := sq_pos_of_ne_zero (isUnit_iff_ne_zero.mp hJ)
        nlinarith [hM.det_neg, hJ2]
      timelike_exists := by
        rcases hM.timelike_exists with ⟨t, ht⟩
        exact ⟨mapInv t, by rw [hquad t]; exact ht⟩
      spacelike3_exists := by
        rcases hM.spacelike3_exists with ⟨e₁, e₂, e₃, he⟩
        refine ⟨mapInv e₁, mapInv e₂, mapInv e₃, fun c₁ c₂ c₃ hc => ?_⟩
        rw [← hmap_lin c₁ c₂ c₃ e₁ e₂ e₃, hquad]
        exact he c₁ c₂ c₃ hc }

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
  exact Coordinate.christoffel_symm basisVec4 hV hg_symm hz c a b

/-- Local transformation law of `christoffel4` under `pullbackSym2_4` on open domains `U → V`. -/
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
  have hJ' : (jacobianMat4 Φ x).det ≠ 0 := isUnit_iff_ne_zero.mp hJ
  have hG' : (g (Φ x)).det ≠ 0 := isUnit_iff_ne_zero.mp hG
  have hdet : (pullbackSym2_4 Φ g x).det ≠ 0 := by
    simp only [pullbackSym2_4,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ' hG') hJ'
  exact Coordinate.christoffel_pullback_inverse_c2 basisVec4 coordCLM4 vec4_eq_sum_basisVec4
    hU hV hΦ hmaps (fun i j => (hg i j).differentiableOn one_ne_zero) hg_symm
    (g := pullbackSym2_4 Φ g) (fun _ _ => rfl) hx hdet hG' hJ' c a b

lemma differentiableAt_christoffel4_on {g : Sym2Field4} {V : Set Vec4} {z : Vec4}
    (hV : IsOpen V)
    (hg : ∀ p q : Fin 4, ContDiffOn ℝ 2 (fun w => g w p q) V)
    (hz : z ∈ V) (hG : IsUnit (g z).det) (k p q : Fin 4) :
    DifferentiableAt ℝ (fun w => christoffel4 g w k p q) z := by
  exact (Coordinate.christoffel_c1_at basisVec4
    (fun i j => (hg i j).contDiffAt (hV.mem_nhds hz)) (isUnit_iff_ne_zero.mp hG) k p q).differentiableAt one_ne_zero

/-- Tensorial `(1, 3)` transformation law of `riemann4` under `pullbackSym2_4` on open domains
`U → V`. -/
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
  have hJ' : (jacobianMat4 Φ x).det ≠ 0 := isUnit_iff_ne_zero.mp hJ
  have hG' : (g (Φ x)).det ≠ 0 := isUnit_iff_ne_zero.mp hG
  have hdet : (pullbackSym2_4 Φ g x).det ≠ 0 := by
    simp only [pullbackSym2_4,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ' hG') hJ'
  have hpbg : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => pullbackSym2_4 Φ g z a b) U :=
    Coordinate.pullback_contDiffOn_c2 basisVec4 coordCLM4 hU hΦ hmaps hg
  exact Coordinate.riemann_pullback_inverse_c3 basisVec4 coordCLM4 vec4_eq_sum_basisVec4
    hU hV hΦ hmaps hg hg_symm hpbg (fun _ _ => rfl) hx hdet hG' c i m j

/-- Tensorial `(0, 2)` pullback law of `ricci4` under `pullbackSym2_4` on open domains `U → V`:
`Ric(Φ* g)(x) = (Φ* Ric(g))(x)`. -/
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
  have hJ' : (jacobianMat4 Φ x).det ≠ 0 := isUnit_iff_ne_zero.mp hJ
  have hG' : (g (Φ x)).det ≠ 0 := isUnit_iff_ne_zero.mp hG
  have hdet : (pullbackSym2_4 Φ g x).det ≠ 0 := by
    simp only [pullbackSym2_4,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ' hG') hJ'
  have hpbg : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => pullbackSym2_4 Φ g z a b) U :=
    Coordinate.pullback_contDiffOn_c2 basisVec4 coordCLM4 hU hΦ hmaps hg
  exact Coordinate.ricci_pullback_c3 basisVec4 coordCLM4 vec4_eq_sum_basisVec4
    hU hV hΦ hmaps hg hg_symm hpbg (fun _ _ => rfl) hx hdet hG' i j

/-- In adapted horizon coordinates where `H = {x ∈ Ω | x 1 = 0}`, `det g(x) ≠ 0`, and row `0` of
`g(x)` on `H` has the null-generator form `(0, g_{01}(x), 0, 0)` with `g_{01}(x) ≠ 0`, the level
set `H` is an embedded smooth regular null hypersurface (`gradNormSq4 g (· 1) = 0`) to which
`horizonGeneratorVec4 = ∂_v = e₀` is everywhere null normal (`K^♭ = g_{01} dx¹`). -/
lemma embedded_null_hypersurface_coord1 {g : Sym2Field4} {Ω H : Set Vec4}
    (hH_eq : H = {x ∈ Ω | x 1 = 0})
    (hdet : ∀ x ∈ H, (g x).det ≠ 0)
    (hrow0 : ∀ x ∈ H, g x 0 0 = 0 ∧ g x 0 1 ≠ 0 ∧ g x 0 2 = 0 ∧ g x 0 3 = 0) :
    ∃ f : Vec4 → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f Ω ∧
      H = {x ∈ Ω | f x = 0} ∧
      (∀ x ∈ H, ∃ μ : Fin 4, pderiv4 μ f x ≠ 0) ∧
      (∀ x ∈ H, gradNormSq4 g f x = 0) ∧
      (∀ x ∈ H, ∃ α : ℝ, α ≠ 0 ∧
        ∀ ν : Fin 4,
          (∑ μ : Fin 4, g x μ ν * horizonGeneratorVec4 x μ) = α * pderiv4 ν f x) := by
  refine ⟨fun x : Vec4 => x 1, contDiffOn_coord4 1 Ω, hH_eq, ?_, ?_, ?_⟩
  · intro x _
    refine ⟨1, ?_⟩
    rw [pderiv4_coord]
    norm_num
  · intro x hx
    obtain ⟨h00, h01, h02, h03⟩ := hrow0 x hx
    have hmul : g x * (g x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    have hprod01 : (g x * (g x)⁻¹) 0 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 := by
      rw [hmul]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h00, h02, h03, zero_mul, zero_add, add_zero,
      Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hprod01
    have hinv11 : (g x)⁻¹ 1 1 = 0 := (mul_eq_zero.mp hprod01).resolve_left h01
    unfold gradNormSq4
    simp [pderiv4_coord, hinv11]
  · intro x hx
    obtain ⟨h00, h01, h02, h03⟩ := hrow0 x hx
    refine ⟨g x 0 1, h01, fun ν => ?_⟩
    unfold horizonGeneratorVec4
    fin_cases ν <;> simp [pderiv4_coord, basisVec4_apply, h00, h02, h03]

end TruthMines.BlackHoleUniqueness
