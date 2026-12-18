module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TruthMines.VacuumTrappedSurfaces.Defs

/-!
# Exact 3D nonlinear compensated-structure identities for vacuum initial data

This module proves the three exact algebraic and differential identities that eliminate the
codimension-1 trace loss for `(g, k) ∈ (L^∞ ∩ H^{3/2}) × H^{1/2}` under the 3D Einstein
vacuum constraint equations without any symmetry assumptions:

1. **Scalar-curvature divergence decomposition (`div_harmonicVec3_eq_scalarCurvature_add`)**:
   For `W^m(g) := g^{ij} Γ^m_{ij} - g^{im} Γ^j_{ij}`,
   `∑_m ∂_m W^m(g) = R(g) + Q(g⁻¹, ∂g)` where `Q` is purely quadratic in `∂g` (no second
   derivatives of `g` remain).
2. **Momentum-constraint Euclidean divergence & double normal contraction
   (`div_momentumFlux3_eq`, `momentumFlux3_normal_contraction`)**:
   For the mixed momentum tensor `π̃_i^b := g^{bc} k_{ic} - (tr_g k) δ_{ib}`, the vacuum
   momentum constraint yields a purely bilinear `(∂g) * k` Euclidean divergence while its double
   normal scalar contraction on `S` equals `-|dF|_g² tr_{S,g} k`.
3. **Chart-free mean-curvature normal-derivative cancellation & curl reduction
   (`compensatedNormalForm3_normal_eq_zero`, `christoffel_normal_compensated_eq`,
   `curlGrad3_div_eq_zero`)**:
   On any `C²` level-set surface `S = {F = 0}` with Euclidean unit normal `n`,
   `-P_g^{ab} Γ^c_{ab}(g) n_c` decomposes into `-(1/2) (W(g) · n)` plus a linear functional
   evaluated purely on the intrinsic tangential gradient `∇_T^S (g - e)`, whose components are
   exact normal traces of the divergence-free vector fields `(∇_e h_{ab}) × e_m`.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ContDiff

namespace TruthMines.VacuumTrappedSurfaces

/-! ### Partial-derivative calculus helpers on `Vec3` -/

lemma pderiv3_const (i : Fin 3) (c : ℝ) (x : Vec3) :
    pderiv3 i (fun _ => c) x = 0 := by
  simp [pderiv3]

lemma pderiv3_add (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 i (fun y => f y + g y) x = pderiv3 i f x + pderiv3 i g x := by
  simp [pderiv3, fderiv_fun_add hf hg]

lemma pderiv3_sub (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 i (fun y => f y - g y) x = pderiv3 i f x - pderiv3 i g x := by
  simp [pderiv3, fderiv_fun_sub hf hg]

lemma pderiv3_mul (i : Fin 3) {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv3 i (fun y => f y * g y) x = pderiv3 i f x * g x + f x * pderiv3 i g x := by
  simp [pderiv3, fderiv_fun_mul hf hg]
  ring

lemma pderiv3_sum {ι : Type*} (s : Finset ι) (i : Fin 3) {f : ι → Vec3 → ℝ} {x : Vec3}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pderiv3 i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, pderiv3 i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderiv3]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun y => ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum fun b hb => hf b (mem_insert_of_mem hb)
    simp only [sum_insert ha]
    rw [pderiv3_add i hfa hfs, ih (fun b hb => hf b (mem_insert_of_mem hb))]

lemma pderiv3_comm (i j : Fin 3) {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) :
    pderiv3 i (pderiv3 j f) x = pderiv3 j (pderiv3 i f) x := by
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) h12).differentiableAt one_ne_zero
  have heval : ∀ k l : Fin 3,
      pderiv3 k (pderiv3 l f) x = fderiv ℝ (fderiv ℝ f) x (basisVec3 k) (basisVec3 l) := by
    intro k l
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 l)
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (basisVec3 k) = _
    rw [(ev.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    rfl
  rw [heval i j, heval j i]
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp
  exact (hf.isSymmSndFDerivAt hmin).eq (basisVec3 i) (basisVec3 j)

/-! ### Differentiability and derivative of the `3 × 3` inverse metric -/

lemma inv_symm_of_posDef3 {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosDef) (a b : Fin 3) :
    M⁻¹ a b = M⁻¹ b a := by
  have := hM.inv.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congr_arg (fun A => A a b) this.symm

lemma differentiableAt_det3 {g : Sym2Field3} {x : Vec3}
    (hg : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x) :
    DifferentiableAt ℝ (fun y => (g y).det) x := by
  have hdet : (fun y => (g y).det) =
      fun y =>
        g y 0 0 * g y 1 1 * g y 2 2 - g y 0 0 * g y 1 2 * g y 2 1 -
        g y 0 1 * g y 1 0 * g y 2 2 + g y 0 1 * g y 1 2 * g y 2 0 +
        g y 0 2 * g y 1 0 * g y 2 1 - g y 0 2 * g y 1 1 * g y 2 0 := by
    ext y
    exact Matrix.det_fin_three (g y)
  rw [hdet]
  exact (((((((hg 0 0).fun_mul (hg 1 1)).fun_mul (hg 2 2)).sub
    (((hg 0 0).fun_mul (hg 1 2)).fun_mul (hg 2 1))).sub
    (((hg 0 1).fun_mul (hg 1 0)).fun_mul (hg 2 2))).add
    (((hg 0 1).fun_mul (hg 1 2)).fun_mul (hg 2 0))).add
    (((hg 0 2).fun_mul (hg 1 0)).fun_mul (hg 2 1))).sub
    (((hg 0 2).fun_mul (hg 1 1)).fun_mul (hg 2 0))

lemma differentiableAt_inv_entry3 {g : Sym2Field3} {x : Vec3}
    (hpos : (g x).PosDef)
    (hg : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x)
    (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := by
  have hdet_ne : (g x).det ≠ 0 := ne_of_gt hpos.det_pos
  have hadj : DifferentiableAt ℝ (fun y => (g y).adjugate i j) x := by
    fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.adjugate_fin_three, Matrix.of_apply]
      first
      | exact ((hg _ _).fun_mul (hg _ _)).sub ((hg _ _).fun_mul (hg _ _))
      | exact (((hg _ _).fun_mul (hg _ _)).neg).add ((hg _ _).fun_mul (hg _ _))
  have hinv_eq : (fun y => (g y)⁻¹ i j) =ᶠ[nhds x]
      (fun y => ((g y).det)⁻¹ * (g y).adjugate i j) := by
    have hcont : ContinuousAt (fun y => (g y).det) x := (differentiableAt_det3 hg).continuousAt
    filter_upwards [hcont.eventually_ne hdet_ne] with y _
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact (((differentiableAt_det3 hg).inv hdet_ne).fun_mul hadj).congr_of_eventuallyEq hinv_eq

lemma pderiv3_inv_entry3 {g : Sym2Field3} {x : Vec3}
    (hpos : (g x).PosDef)
    (hg : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x)
    (m i j : Fin 3) :
    pderiv3 m (fun y => (g y)⁻¹ i j) x =
      - ∑ p : Fin 3, ∑ q : Fin 3,
          (g x)⁻¹ i p * pderiv3 m (fun y => g y p q) x * (g x)⁻¹ q j := by
  have hdet_ne : (g x).det ≠ 0 := ne_of_gt hpos.det_pos
  have hcont : ContinuousAt (fun y => (g y).det) x := (differentiableAt_det3 hg).continuousAt
  have hmul_one : ∀ q : Fin 3,
      pderiv3 m (fun y => ∑ p : Fin 3, (g y)⁻¹ i p * g y p q) x = 0 := by
    intro q
    have hev : (fun y => ∑ p : Fin 3, (g y)⁻¹ i p * g y p q) =ᶠ[nhds x]
        (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i q) := by
      filter_upwards [hcont.eventually_ne hdet_ne] with y hy
      have hu : IsUnit (g y).det := isUnit_iff_ne_zero.mpr hy
      have := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i q)
        (Matrix.nonsing_inv_mul (g y) hu)
      simpa [Matrix.mul_apply] using this
    have hdf : fderiv ℝ (fun y => ∑ p : Fin 3, (g y)⁻¹ i p * g y p q) x =
        fderiv ℝ (fun _ : Vec3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i q) x :=
      Filter.EventuallyEq.fderiv_eq hev
    simp [pderiv3, hdf]
  have hexp : ∀ q : Fin 3,
      (∑ p : Fin 3, pderiv3 m (fun y => (g y)⁻¹ i p) x * g x p q) =
        - (∑ p : Fin 3, (g x)⁻¹ i p * pderiv3 m (fun y => g y p q) x) := by
    intro q
    have h0 := hmul_one q
    rw [pderiv3_sum univ m (fun p _ =>
      (differentiableAt_inv_entry3 hpos hg i p).fun_mul (hg p q))] at h0
    have hterms : (∑ p : Fin 3, pderiv3 m (fun y => (g y)⁻¹ i p * g y p q) x) =
        ∑ p : Fin 3, (pderiv3 m (fun y => (g y)⁻¹ i p) x * g x p q +
          (g x)⁻¹ i p * pderiv3 m (fun y => g y p q) x) :=
      sum_congr rfl fun p _ => pderiv3_mul m (differentiableAt_inv_entry3 hpos hg i p) (hg p q)
    rw [hterms, sum_add_distrib] at h0
    linarith
  have hright : ((g x) * (g x)⁻¹) = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet_ne)
  calc
    pderiv3 m (fun y => (g y)⁻¹ i j) x
        = ∑ p : Fin 3, pderiv3 m (fun y => (g y)⁻¹ i p) x * ((g x) * (g x)⁻¹) p j := by
          rw [hright]
          simp [Matrix.one_apply]
    _ = ∑ q : Fin 3, (∑ p : Fin 3, pderiv3 m (fun y => (g y)⁻¹ i p) x * g x p q) * (g x)⁻¹ q j := by
          simp_rw [Matrix.mul_apply, mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
    _ = ∑ q : Fin 3, (- ∑ p : Fin 3, (g x)⁻¹ i p * pderiv3 m (fun y => g y p q) x) * (g x)⁻¹ q j := by
          refine sum_congr rfl fun q _ => by rw [hexp q]
    _ = - ∑ p : Fin 3, ∑ q : Fin 3,
          (g x)⁻¹ i p * pderiv3 m (fun y => g y p q) x * (g x)⁻¹ q j := by
          simp_rw [neg_mul, sum_neg_distrib, sum_mul]
          rw [sum_comm]

/-! ### 1. Harmonic-gauge vector field & scalar-curvature divergence decomposition -/

/-- Harmonic-gauge vector field `W^m(g)(x) = g^{ij}(x) Γ^m_{ij}(x) - g^{im}(x) Γ^j_{ij}(x)`. -/
def harmonicVec3 (g : Sym2Field3) (x : Vec3) (m : Fin 3) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i j * christoffel3 g x m i j) -
  (∑ i : Fin 3, ∑ j : Fin 3, (g x)⁻¹ i m * christoffel3 g x j i j)

/-- Purely quadratic first-derivative remainder `Q(g)(x) = div_e W(g)(x) - R(g)(x)`. -/
def harmonicQuadRem3 (g : Sym2Field3) (x : Vec3) : ℝ :=
  (∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    (pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j -
     pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j)) -
  (∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ l : Fin 3,
    (g x)⁻¹ i j *
      (christoffel3 g x m m l * christoffel3 g x l i j -
       christoffel3 g x m j l * christoffel3 g x l i m))

lemma differentiableAt_christoffel3 {g : Sym2Field3} {x : Vec3}
    (hpos : (g x).PosDef)
    (hg2 : ∀ p q : Fin 3, ContDiffAt ℝ 2 (fun y => g y p q) x)
    (c a b : Fin 3) :
    DifferentiableAt ℝ (fun y => christoffel3 g y c a b) x := by
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hg1 : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (hg2 p q).differentiableAt two_ne_zero
  have hpd : ∀ k p q : Fin 3, DifferentiableAt ℝ (pderiv3 k (fun y => g y p q)) x := by
    intro k p q
    let ev : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 k)
    exact ev.differentiableAt.comp x
      (((hg2 p q).fderiv_right (m := 1) h12).differentiableAt one_ne_zero)
  unfold christoffel3
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun d _ => ?_
  exact (differentiableAt_inv_entry3 hpos hg1 c d).fun_mul
    (((hpd a b d).add (hpd b a d)).sub (hpd d a b))

/-- Exact 3D scalar-curvature divergence identity: `∑_m ∂_m W^m(g) = R(g) + Q(g)`,
eliminating all second derivatives of `g` outside `R(g)`. -/
theorem div_harmonicVec3_eq_scalarCurvature_add {g : Sym2Field3} {x : Vec3}
    (hpos : (g x).PosDef)
    (hg2 : ∀ p q : Fin 3, ContDiffAt ℝ 2 (fun y => g y p q) x) :
    (∑ m : Fin 3, pderiv3 m (fun y => harmonicVec3 g y m) x) =
      scalarCurvature3 g x + harmonicQuadRem3 g x := by
  have hg1 : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x :=
    fun p q => (hg2 p q).differentiableAt two_ne_zero
  have hd_inv : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => (g y)⁻¹ p q) x :=
    differentiableAt_inv_entry3 hpos hg1
  have hd_chr : ∀ c a b : Fin 3, DifferentiableAt ℝ (fun y => christoffel3 g y c a b) x :=
    differentiableAt_christoffel3 hpos hg2
  have hstep : ∀ m : Fin 3,
      pderiv3 m (fun y => harmonicVec3 g y m) x =
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 m (fun y => (g y)⁻¹ i j) x * christoffel3 g x m i j +
           (g x)⁻¹ i j * pderiv3 m (fun y => christoffel3 g y m i j) x)) -
        (∑ i : Fin 3, ∑ j : Fin 3,
          (pderiv3 m (fun y => (g y)⁻¹ i m) x * christoffel3 g x j i j +
           (g x)⁻¹ i m * pderiv3 m (fun y => christoffel3 g y j i j) x)) := by
    intro m
    unfold harmonicVec3
    rw [pderiv3_sub m
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hd_inv i j).fun_mul (hd_chr m i j))
      (DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hd_inv i m).fun_mul (hd_chr j i j))]
    congr 1
    · rw [pderiv3_sum univ m (fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hd_inv i j).fun_mul (hd_chr m i j))]
      refine sum_congr rfl fun i _ => ?_
      rw [pderiv3_sum univ m (fun j _ => (hd_inv i j).fun_mul (hd_chr m i j))]
      exact sum_congr rfl fun j _ => pderiv3_mul m (hd_inv i j) (hd_chr m i j)
    · rw [pderiv3_sum univ m (fun i _ => DifferentiableAt.fun_sum fun j _ =>
        (hd_inv i m).fun_mul (hd_chr j i j))]
      refine sum_congr rfl fun i _ => ?_
      rw [pderiv3_sum univ m (fun j _ => (hd_inv i m).fun_mul (hd_chr j i j))]
      exact sum_congr rfl fun j _ => pderiv3_mul m (hd_inv i m) (hd_chr j i j)
  simp_rw [hstep]
  unfold scalarCurvature3 ricci3 harmonicQuadRem3
  simp only [mul_add, mul_sum, mul_sub, sum_add_distrib, sum_sub_distrib]
  have hswap1 :
      (∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (g x)⁻¹ i j * pderiv3 m (fun y => christoffel3 g y m i j) x) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
        (g x)⁻¹ i j * pderiv3 m (fun y => christoffel3 g y m i j) x) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hswap2 :
      (∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (g x)⁻¹ i m * pderiv3 m (fun y => christoffel3 g y j i j) x) =
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
        (g x)⁻¹ i j * pderiv3 j (fun y => christoffel3 g y m i m) x) := by
    rw [sum_comm]
  linarith [hswap1, hswap2]

/-! ### 2. Momentum-constraint Euclidean divergence & surface-trace identity -/

/-- Mixed momentum tensor `π̃_i^b(x) = g^{bc}(x) k_{ic}(x) - (tr_g k(x)) δ_{ib}`. -/
def momentumFlux3 (g k : Sym2Field3) (x : Vec3) (i b : Fin 3) : ℝ :=
  (∑ c : Fin 3, (g x)⁻¹ b c * k x i c) - if i = b then covTrace3 g k x else 0

/-- Contravariant momentum tensor `π^{cd}(x) = g^{cp}(x) π̃_p^d(x)`. -/
def momentumUp3 (g k : Sym2Field3) (x : Vec3) (c d : Fin 3) : ℝ :=
  ∑ p : Fin 3, (g x)⁻¹ c p * momentumFlux3 g k x p d

private lemma momentumFlux_normal_algebraic
    (G K : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (r : ℝ)
    (hr : r ≠ 0)
    (hr_sq : r ^ 2 = ∑ a : Fin 3, ∑ b : Fin 3, G a b * v a * v b)
    (hG : ∀ a b : Fin 3, G a b = G b a) :
    (∑ i : Fin 3, ∑ b : Fin 3,
      ((∑ c : Fin 3, G b c * K i c) -
        if i = b then (∑ p : Fin 3, ∑ q : Fin 3, G p q * K p q) else 0) *
      (∑ e : Fin 3, G i e * v e) * v b) =
    - r ^ 2 * (∑ a : Fin 3, ∑ b : Fin 3,
      (G a b - ((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r)) * K a b) := by
  have hL :
      (∑ i : Fin 3, ∑ b : Fin 3,
        ((∑ c : Fin 3, G b c * K i c) -
          if i = b then (∑ p : Fin 3, ∑ q : Fin 3, G p q * K p q) else 0) *
        (∑ e : Fin 3, G i e * v e) * v b) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        (∑ e : Fin 3, G a e * v e) * (∑ f : Fin 3, G b f * v f) * K a b) -
      (∑ p : Fin 3, ∑ q : Fin 3, G p q * K p q) * r ^ 2 := by
    simp_rw [sub_mul, sum_sub_distrib]
    congr 1
    · simp only [Fin.sum_univ_three, hG 1 0, hG 2 0, hG 2 1]
      ring
    · rw [hr_sq]
      simp_rw [ite_mul, zero_mul]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      simp only [Fin.sum_univ_three]
      ring
  have hR :
      - r ^ 2 * (∑ a : Fin 3, ∑ b : Fin 3,
        (G a b - ((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r)) * K a b) =
      (∑ a : Fin 3, ∑ b : Fin 3,
        (∑ e : Fin 3, G a e * v e) * (∑ f : Fin 3, G b f * v f) * K a b) -
      (∑ p : Fin 3, ∑ q : Fin 3, G p q * K p q) * r ^ 2 := by
    have hsplitR :
        - r ^ 2 * (∑ a : Fin 3, ∑ b : Fin 3,
          (G a b - ((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r)) * K a b) =
        (∑ a : Fin 3, ∑ b : Fin 3,
          r ^ 2 * (((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r) * K a b)) -
        (∑ a : Fin 3, ∑ b : Fin 3, r ^ 2 * (G a b * K a b)) := by
      have : (∑ a : Fin 3, ∑ b : Fin 3,
          (G a b - ((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r)) * K a b) =
          (∑ a : Fin 3, ∑ b : Fin 3, G a b * K a b) -
          (∑ a : Fin 3, ∑ b : Fin 3,
            ((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r) * K a b) := by
        simp_rw [sub_mul, sum_sub_distrib]
      rw [this, neg_mul, mul_sub]
      simp_rw [mul_sum]
      ring
    have hsum2 :
        (∑ a : Fin 3, ∑ b : Fin 3,
          r ^ 2 * (((∑ e : Fin 3, G a e * v e) / r) * ((∑ f : Fin 3, G b f * v f) / r) * K a b)) =
        (∑ a : Fin 3, ∑ b : Fin 3,
          (∑ e : Fin 3, G a e * v e) * (∑ f : Fin 3, G b f * v f) * K a b) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => by field_simp [hr]
    have hsum1 :
        (∑ a : Fin 3, ∑ b : Fin 3, r ^ 2 * (G a b * K a b)) =
        (∑ a : Fin 3, ∑ b : Fin 3, G a b * K a b) * r ^ 2 := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun b _ => by ring
    rw [hsplitR, hsum2, hsum1]
  rw [hL, hR]

/-- Exact algebraic normal contraction of `π̃_i^b` on `S = {F = 0}`:
`∑_{i,b} π̃_i^b (g⁻¹ dF)_i dF_b = - |dF|_g² tr_{S,g} k`. -/
theorem momentumFlux3_normal_contraction (g k : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3)
    (hgn : 0 < gradNorm3 g F x) (hsym : (g x).PosDef) :
    (∑ i : Fin 3, ∑ b : Fin 3,
      momentumFlux3 g k x i b * (∑ e : Fin 3, (g x)⁻¹ i e * pderiv3 e F x) * pderiv3 b F x) =
      - (gradNorm3 g F x) ^ 2 * surfaceTrace3 g k F x := by
  have hgn_ne : gradNorm3 g F x ≠ 0 := ne_of_gt hgn
  have hgn_sq : (gradNorm3 g F x) ^ 2 =
      ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x := by
    unfold gradNorm3
    refine Real.sq_sqrt ?_
    by_contra hneg
    have hle : (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x) ≤ 0 :=
      le_of_not_ge hneg
    have h0 := Real.sqrt_eq_zero_of_nonpos hle
    unfold gradNorm3 at hgn
    linarith
  exact momentumFlux_normal_algebraic (fun a b => (g x)⁻¹ a b) (fun a b => k x a b)
    (fun a => pderiv3 a F x) (gradNorm3 g F x) hgn_ne hgn_sq (inv_symm_of_posDef3 hsym)

/-- Symbolic algebraic core of the momentum-flux divergence identity. -/
private lemma momentumFlux_algebraic_core
    (G K : Fin 3 → Fin 3 → ℝ)
    (dg dk : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hG : ∀ a b, G a b = G b a)
    (hK : ∀ a b, K a b = K b a)
    (hdg : ∀ a b m, dg a b m = dg b a m)
    (hdk : ∀ a b m, dk a b m = dk b a m)
    (i : Fin 3) :
    (∑ b : Fin 3, ∑ c : Fin 3,
      ((- ∑ p : Fin 3, ∑ q : Fin 3, G b p * dg p q b * G q c) * K i c + G b c * dk i c b)) =
    (∑ a : Fin 3, ∑ b : Fin 3, G a b *
      (dk b i a -
       (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) -
       (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c))) +
    (1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
      (∑ p : Fin 3, G c p * ((∑ q : Fin 3, G d q * K p q) -
        if p = d then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0))) -
    (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
      ((∑ c : Fin 3, G b c * K i c) -
        if i = b then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0)) := by
  have h_dk :
      (∑ b : Fin 3, ∑ c : Fin 3, G b c * dk i c b) =
      (∑ a : Fin 3, ∑ b : Fin 3, G a b * dk b i a) :=
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hdk i b a]
  have h_C1 :
      (∑ a : Fin 3, ∑ b : Fin 3, G a b *
        ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) =
      (∑ b : Fin 3, ∑ c : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G b p * dg p q b * G q c) * K i c) -
      (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
        (∑ c : Fin 3, G b c * K i c)) := by
    let e1 : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun ⟨a, b, c, d⟩ => ⟨a, c, b, d⟩
        invFun := fun ⟨a, c, b, d⟩ => ⟨a, b, c, d⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have h1 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (1 / 2 : ℝ) * (G a b * G c d * dg b d a * K c i)) =
        (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ c : Fin 3,
          (∑ p : Fin 3, ∑ q : Fin 3, G b p * dg p q b * G q c) * K i c) := by
      simp_rw [sum_mul, mul_sum]
      simp_rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e1]
      refine Fintype.sum_congr _ _ fun ⟨a, b, c, d⟩ => ?_
      simp only [e1, Equiv.coe_fn_mk]
      rw [hG b d, hK b i]
      ring
    have h2 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (1 / 2 : ℝ) * (G a b * G c d * dg a d b * K c i)) =
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (1 / 2 : ℝ) * (G a b * G c d * dg b d a * K c i)) := by
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
        sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      rw [hG b a]
    let e3 : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun ⟨a, b, c, d⟩ => ⟨b, c, d, a⟩
        invFun := fun ⟨b, c, d, a⟩ => ⟨a, b, c, d⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have h3 :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          (1 / 2 : ℝ) * (G a b * G c d * dg a b d * K c i)) =
        (1 / 2 : ℝ) * (∑ d : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, G a b * dg a b d *
          (∑ c : Fin 3, G d c * K i c)) := by
      simp_rw [mul_sum]
      simp_rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e3]
      refine Fintype.sum_congr _ _ fun ⟨a, b, c, d⟩ => ?_
      simp only [e3, Equiv.coe_fn_mk]
      rw [hG d a, hK d i]
      ring
    have hsplit :
        (∑ a : Fin 3, ∑ b : Fin 3, G a b *
          ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) =
        (∑ a, ∑ b, ∑ c, ∑ d, (1 / 2 : ℝ) * (G a b * G c d * dg b d a * K c i)) +
        (∑ a, ∑ b, ∑ c, ∑ d, (1 / 2 : ℝ) * (G a b * G c d * dg a d b * K c i)) -
        (∑ a, ∑ b, ∑ c, ∑ d, (1 / 2 : ℝ) * (G a b * G c d * dg a b d * K c i)) := by
      have h_in :
          (∑ a : Fin 3, ∑ b : Fin 3, G a b *
            ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) =
          ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            ((1 / 2 : ℝ) * (G a b * G c d * dg b d a * K c i) +
             (1 / 2 : ℝ) * (G a b * G c d * dg a d b * K c i) -
             (1 / 2 : ℝ) * (G a b * G c d * dg a b d * K c i)) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum, sum_mul, mul_sum]
        exact sum_congr rfl fun d _ => by ring
      rw [h_in]
      simp only [sum_sub_distrib, sum_add_distrib]
    linarith [hsplit, h1, h2, h3]
  have h_C2 :
      (∑ a : Fin 3, ∑ b : Fin 3, G a b *
        ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c) =
      (1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
        (∑ p : Fin 3, G c p * (∑ q : Fin 3, G d q * K p q))) := by
    let e4 : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun ⟨a, b, c, d⟩ => ⟨d, c, b, a⟩
        invFun := fun ⟨a, b, c, d⟩ => ⟨d, c, b, a⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hanti :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          G a b * G c d * dg i d a * K b c) =
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          G a b * G c d * dg a i d * K b c) := by
      simp_rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e4]
      refine Fintype.sum_congr _ _ fun ⟨a, b, c, d⟩ => ?_
      simp only [e4, Equiv.coe_fn_mk]
      rw [hG b a, hG d c, hdg i a d, hK c b]
      ring
    let e4' : (Fin 3 × Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
      { toFun := fun ⟨a, b, c, d⟩ => ⟨a, c, d, b⟩
        invFun := fun ⟨a, c, d, b⟩ => ⟨a, b, c, d⟩
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hmid :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          G a b * G c d * dg a d i * K b c) =
        (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
          (∑ p : Fin 3, G c p * (∑ q : Fin 3, G d q * K p q))) := by
      simp_rw [mul_sum]
      simp_rw [← Fintype.sum_prod_type']
      rw [← Equiv.sum_comp e4']
      refine Fintype.sum_congr _ _ fun ⟨a, b, c, d⟩ => ?_
      simp only [e4', Equiv.coe_fn_mk]
      rw [hG d b]
      ring
    have hsplit2 :
        (∑ a : Fin 3, ∑ b : Fin 3, G a b *
          ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c) =
        (1 / 2 : ℝ) * ((∑ a, ∑ b, ∑ c, ∑ d, G a b * G c d * dg i d a * K b c) +
            (∑ a, ∑ b, ∑ c, ∑ d, G a b * G c d * dg a d i * K b c) -
            (∑ a, ∑ b, ∑ c, ∑ d, G a b * G c d * dg a i d * K b c)) := by
      have h_in2 :
          (∑ a : Fin 3, ∑ b : Fin 3, G a b *
            ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c) =
          (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (G a b * G c d * dg i d a * K b c +
             G a b * G c d * dg a d i * K b c -
             G a b * G c d * dg a i d * K b c) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum, sum_mul, mul_sum, mul_sum]
        exact sum_congr rfl fun d _ => by ring
      rw [h_in2]
      simp only [sum_sub_distrib, sum_add_distrib]
    linarith [hsplit2, hanti, hmid]
  have h_tr_eq :
      (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
        (∑ p : Fin 3, G c p * (if p = d then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0))) =
      (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
        (if i = b then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0)) := by
    have hL_tr :
        (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
          (∑ p : Fin 3, G c p * (if p = d then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0))) =
        (∑ p : Fin 3, ∑ q : Fin 3, dg p q i * (G p q * (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s))) := by
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    have hR_tr :
        (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
          (if i = b then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0)) =
        (∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q i) * (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) := by
      simp_rw [← sum_mul]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rw [hL_tr, hR_tr]
    simp_rw [sum_mul]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have h_lhs_split :
      (∑ b : Fin 3, ∑ c : Fin 3,
        ((- ∑ p : Fin 3, ∑ q : Fin 3, G b p * dg p q b * G q c) * K i c + G b c * dk i c b)) =
      - (∑ b : Fin 3, ∑ c : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G b p * dg p q b * G q c) * K i c) +
      (∑ b : Fin 3, ∑ c : Fin 3, G b c * dk i c b) := by
    simp_rw [neg_mul, sum_add_distrib, sum_neg_distrib]
  have h_rhs1 :
      (∑ a : Fin 3, ∑ b : Fin 3, G a b *
        (dk b i a -
         (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) -
         (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c))) =
      (∑ a : Fin 3, ∑ b : Fin 3, G a b * dk b i a) -
      (∑ a : Fin 3, ∑ b : Fin 3, G a b *
        ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg b d a + dg a d b - dg a b d)) * K c i) -
      (∑ a : Fin 3, ∑ b : Fin 3, G a b *
        ∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (dg i d a + dg a d i - dg a i d)) * K b c) := by
    simp_rw [mul_sub, sum_sub_distrib]
  have h_rhs2 :
      (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
        (∑ p : Fin 3, G c p * ((∑ q : Fin 3, G d q * K p q) -
          if p = d then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0))) =
      (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
        (∑ p : Fin 3, G c p * (∑ q : Fin 3, G d q * K p q))) -
      (∑ c : Fin 3, ∑ d : Fin 3, dg c d i *
        (∑ p : Fin 3, G c p * (if p = d then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0))) := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sub, sum_sub_distrib]
  have h_rhs3 :
      (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
        ((∑ c : Fin 3, G b c * K i c) -
          if i = b then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0)) =
      (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b * (∑ c : Fin 3, G b c * K i c)) -
      (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, G p q * dg p q b *
        (if i = b then (∑ r : Fin 3, ∑ s : Fin 3, G r s * K r s) else 0)) := by
    simp_rw [mul_sub, sum_sub_distrib]
  linarith [h_lhs_split, h_rhs1, h_rhs2, h_rhs3, h_dk, h_C1, h_C2, h_tr_eq]

/-- Exact Euclidean divergence of `π̃_i^b`: under the vacuum momentum constraint
`covDiv3 g k x i - ∂_i(tr_g k)(x) = 0`, `∑_b ∂_b π̃_i^b` reduces to a pure bilinear form
in `∂g` and `k`. -/
theorem div_momentumFlux3_eq {g k : Sym2Field3} {x : Vec3}
    (hpos : (g x).PosDef)
    (hgsym_ev : ∀ p q : Fin 3, (fun y => g y p q) =ᶠ[nhds x] (fun y => g y q p))
    (hksym_ev : ∀ p q : Fin 3, (fun y => k y p q) =ᶠ[nhds x] (fun y => k y q p))
    (hg1 : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => g y p q) x)
    (hk1 : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => k y p q) x)
    (i : Fin 3) :
    (∑ b : Fin 3, pderiv3 b (fun y => momentumFlux3 g k y i b) x) =
      (covDiv3 g k x i - pderiv3 i (covTrace3 g k) x) +
      (1 / 2 : ℝ) * (∑ c : Fin 3, ∑ d : Fin 3,
        pderiv3 i (fun y => g y c d) x * momentumUp3 g k x c d) -
      (1 / 2 : ℝ) * (∑ b : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
        (g x)⁻¹ p q * pderiv3 b (fun y => g y p q) x * momentumFlux3 g k x i b) := by
  have hd_inv : ∀ p q : Fin 3, DifferentiableAt ℝ (fun y => (g y)⁻¹ p q) x :=
    differentiableAt_inv_entry3 hpos hg1
  have hd_tr : DifferentiableAt ℝ (covTrace3 g k) x := by
    unfold covTrace3
    exact DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
      (hd_inv p q).fun_mul (hk1 p q)
  have hstep : ∀ b : Fin 3,
      pderiv3 b (fun y => momentumFlux3 g k y i b) x =
        (∑ c : Fin 3,
          (pderiv3 b (fun y => (g y)⁻¹ b c) x * k x i c +
           (g x)⁻¹ b c * pderiv3 b (fun y => k y i c) x)) -
        if i = b then pderiv3 b (covTrace3 g k) x else 0 := by
    intro b
    unfold momentumFlux3
    have hsum_d : DifferentiableAt ℝ (fun y => ∑ c : Fin 3, (g y)⁻¹ b c * k y i c) x :=
      DifferentiableAt.fun_sum fun c _ => (hd_inv b c).fun_mul (hk1 i c)
    by_cases hib : i = b
    · subst hib
      simp only [↓reduceIte]
      rw [pderiv3_sub i hsum_d hd_tr,
        pderiv3_sum univ i (fun c _ => (hd_inv i c).fun_mul (hk1 i c))]
      congr 1
      exact sum_congr rfl fun c _ => pderiv3_mul i (hd_inv i c) (hk1 i c)
    · simp only [hib, ↓reduceIte, sub_zero]
      rw [pderiv3_sum univ b (fun c _ => (hd_inv b c).fun_mul (hk1 i c))]
      exact sum_congr rfl fun c _ => pderiv3_mul b (hd_inv b c) (hk1 i c)
  have hK : ∀ a b : Fin 3, k x a b = k x b a := fun a b => (hksym_ev a b).self_of_nhds
  have hdg : ∀ a b m : Fin 3,
      pderiv3 m (fun y => g y a b) x = pderiv3 m (fun y => g y b a) x := by
    intro a b m
    simp [pderiv3, Filter.EventuallyEq.fderiv_eq (hgsym_ev a b)]
  have hdk : ∀ a b m : Fin 3,
      pderiv3 m (fun y => k y a b) x = pderiv3 m (fun y => k y b a) x := by
    intro a b m
    simp [pderiv3, Filter.EventuallyEq.fderiv_eq (hksym_ev a b)]
  simp_rw [hstep, sum_sub_distrib]
  have hite : (∑ b : Fin 3, if i = b then pderiv3 b (covTrace3 g k) x else 0) =
      pderiv3 i (covTrace3 g k) x := by simp
  rw [hite]
  simp_rw [pderiv3_inv_entry3 hpos hg1]
  have hcore := momentumFlux_algebraic_core (fun a b => (g x)⁻¹ a b) (fun a b => k x a b)
    (fun a b m => pderiv3 m (fun y => g y a b) x)
    (fun a b m => pderiv3 m (fun y => k y a b) x)
    (inv_symm_of_posDef3 hpos) hK hdg hdk i
  unfold covDiv3 christoffel3 momentumUp3 momentumFlux3 covTrace3
  linarith [hcore]

/-! ### 3. Chart-free mean-curvature normal-derivative cancellation & curl reduction -/

/-- Multilinear algebraic functional `Ψ(G, n, D)` encoding
`- (σ_n² G^{ab} - (G n)^a (G n)^b) Γ(G, D)^c_{ab} n_c + (1/2) σ_n² W(G, D)^m n_m`,
where `D a b k` stands for `∂_k g_{ab}` and `σ_n² = nᵀ G n`. -/
def compensatedNormalForm3 (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (D : Fin 3 → Fin 3 → Fin 3 → ℝ) : ℝ :=
  let V : Fin 3 → ℝ := fun a => ∑ e : Fin 3, G a e * n e
  let s2 : ℝ := ∑ a : Fin 3, n a * V a
  let gamma : Fin 3 → Fin 3 → Fin 3 → ℝ := fun c a b =>
    (1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (D b d a + D a d b - D a b d)
  let Wn : ℝ := ∑ m : Fin 3,
    ((∑ p : Fin 3, ∑ q : Fin 3, G p q * gamma m p q) -
     (∑ p : Fin 3, ∑ q : Fin 3, G p m * gamma q p q)) * n m
  (- ∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * (∑ c : Fin 3, gamma c a b * n c)) +
  (1 / 2 : ℝ) * s2 * Wn

lemma compensatedNormalForm3_add (G : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (D₁ D₂ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    compensatedNormalForm3 G n (fun a b k => D₁ a b k + D₂ a b k) =
      compensatedNormalForm3 G n D₁ + compensatedNormalForm3 G n D₂ := by
  unfold compensatedNormalForm3
  dsimp only
  set gamma1 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun c a b =>
    (1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (D₁ b d a + D₁ a d b - D₁ a b d)
  set gamma2 : Fin 3 → Fin 3 → Fin 3 → ℝ := fun c a b =>
    (1 / 2 : ℝ) * ∑ d : Fin 3, G c d * (D₂ b d a + D₂ a d b - D₂ a b d)
  have hgam : ∀ c a b : Fin 3,
      (1 / 2 : ℝ) * (∑ d : Fin 3, G c d *
        ((D₁ b d a + D₂ b d a) + (D₁ a d b + D₂ a d b) - (D₁ a b d + D₂ a b d))) =
      gamma1 c a b + gamma2 c a b := by
    intro c a b
    dsimp only [gamma1, gamma2]
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun d _ => by ring
  simp only [hgam, mul_add, add_mul, sum_add_distrib, sub_add_sub_comm, sub_mul, sum_sub_distrib]
  ring

/-- Key universal normal-cancellation lemma: `compensatedNormalForm3 G n D` vanishes identically
on every purely normal tensor `D a b k = S a b * n k` with symmetric `G`. -/
theorem compensatedNormalForm3_normal_eq_zero
    (G S : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    (hG : ∀ a b, G a b = G b a) :
    compensatedNormalForm3 G n (fun a b k => S a b * n k) = 0 := by
  unfold compensatedNormalForm3
  dsimp only
  set V : Fin 3 → ℝ := fun a => ∑ e : Fin 3, G a e * n e
  set s2 : ℝ := ∑ a : Fin 3, n a * V a
  set SV : Fin 3 → ℝ := fun a => ∑ d : Fin 3, S a d * V d
  have hV_sym : ∀ d : Fin 3, (∑ c : Fin 3, G c d * n c) = V d := fun d =>
    sum_congr rfl fun c _ => by rw [hG c d]
  have hgam_n : ∀ a b : Fin 3,
      (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d *
        (S b d * n a + S a d * n b - S a b * n d)) * n c) =
      (1 / 2 : ℝ) * (n a * SV b + n b * SV a - s2 * S a b) := by
    intro a b
    calc
      (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d *
          (S b d * n a + S a d * n b - S a b * n d)) * n c)
          = (1 / 2 : ℝ) * ∑ d : Fin 3, (∑ c : Fin 3, G c d * n c) *
              (S b d * n a + S a d * n b - S a b * n d) := by
            simp only [mul_sum, sum_mul]
            rw [sum_comm]
            exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by ring
      _ = (1 / 2 : ℝ) * ∑ d : Fin 3, V d * (S b d * n a + S a d * n b - S a b * n d) := by
            simp_rw [hV_sym]
      _ = (1 / 2 : ℝ) * (n a * SV b + n b * SV a - s2 * S a b) := by
            congr 1
            dsimp only [SV, s2]
            simp_rw [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul]
            congr 1
            · congr 1 <;> (refine sum_congr rfl fun d _ => by ring)
            · refine sum_congr rfl fun d _ => by ring
  have hP_n_right : ∀ a : Fin 3, (∑ b : Fin 3, (s2 * G a b - V a * V b) * n b) = 0 := by
    intro a
    simp_rw [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    have hs2_comm : (∑ b : Fin 3, V b * n b) = s2 :=
      sum_congr rfl fun b _ => mul_comm (V b) (n b)
    change s2 * V a - V a * (∑ b : Fin 3, V b * n b) = 0
    rw [hs2_comm]
    ring
  have hP_n_left : ∀ b : Fin 3, (∑ a : Fin 3, (s2 * G a b - V a * V b) * n a) = 0 := by
    intro b
    have := hP_n_right b
    convert this using 1
    refine sum_congr rfl fun a _ => ?_
    rw [hG a b]
    ring
  have hTerm1 :
      (- ∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) *
        (∑ c : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G c d *
          (S b d * n a + S a d * n b - S a b * n d)) * n c)) =
      (1 / 2 : ℝ) * s2 * (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * S a b) := by
    simp_rw [hgam_n]
    have hA : (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * (n a * SV b)) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun b _ => ?_
      have : (∑ a : Fin 3, (s2 * G a b - V a * V b) * (n a * SV b)) =
          (∑ a : Fin 3, (s2 * G a b - V a * V b) * n a) * SV b := by
        rw [sum_mul]
        exact sum_congr rfl fun a _ => by ring
      rw [this, hP_n_left b, zero_mul]
    have hB : (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * (n b * SV a)) = 0 := by
      refine sum_eq_zero fun a _ => ?_
      have : (∑ b : Fin 3, (s2 * G a b - V a * V b) * (n b * SV a)) =
          (∑ b : Fin 3, (s2 * G a b - V a * V b) * n b) * SV a := by
        rw [sum_mul]
        exact sum_congr rfl fun b _ => by ring
      rw [this, hP_n_right a, zero_mul]
    have hsplit :
        (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) *
          ((1 / 2 : ℝ) * (n a * SV b + n b * SV a - s2 * S a b))) =
        (1 / 2 : ℝ) * (∑ a, ∑ b, (s2 * G a b - V a * V b) * (n a * SV b)) +
        (1 / 2 : ℝ) * (∑ a, ∑ b, (s2 * G a b - V a * V b) * (n b * SV a)) -
        (1 / 2 : ℝ) * s2 * (∑ a, ∑ b, (s2 * G a b - V a * V b) * S a b) := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
      congr 1
      · congr 1 <;>
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    linarith [hsplit, hA, hB]
  have hWn :
      (∑ m : Fin 3,
        ((∑ p : Fin 3, ∑ q : Fin 3, G p q *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d * (S q d * n p + S p d * n q - S p q * n d))) -
         (∑ p : Fin 3, ∑ q : Fin 3, G p m *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d)))) * n m) =
      - (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * S a b) := by
    have hW1 :
        (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p q *
          ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d * (S q d * n p + S p d * n q - S p q * n d))) * n m) =
        (∑ a : Fin 3, ∑ b : Fin 3, V a * V b * S a b) -
        (1 / 2 : ℝ) * s2 * (∑ a : Fin 3, ∑ b : Fin 3, G a b * S a b) := by
      have hpull :
          (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p q *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d * (S q d * n p + S p d * n q - S p q * n d))) * n m) =
          ∑ p : Fin 3, ∑ q : Fin 3, G p q *
            (∑ m : Fin 3, ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d *
              (S q d * n p + S p d * n q - S p q * n d)) * n m) := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun q _ => sum_congr rfl fun m _ =>
          sum_congr rfl fun d _ => by ring
      rw [hpull]
      simp_rw [hgam_n]
      have hW1a : (∑ p : Fin 3, ∑ q : Fin 3, G p q * (n p * SV q)) =
          ∑ a : Fin 3, ∑ b : Fin 3, V a * V b * S a b := by
        dsimp only [SV]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        have : (∑ p : Fin 3, G p q * (n p * (S q d * V d))) =
            (∑ p : Fin 3, G q p * n p) * V d * S q d := by
          simp_rw [sum_mul]
          refine sum_congr rfl fun p _ => by rw [hG p q]; ring
        rw [this]
      have hW1b : (∑ p : Fin 3, ∑ q : Fin 3, G p q * (n q * SV p)) =
          (∑ p : Fin 3, ∑ q : Fin 3, G p q * (n p * SV q)) := by
        rw [sum_comm]
        exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [hG q p]
      have hsplit1 :
          (∑ p : Fin 3, ∑ q : Fin 3, G p q * ((1 / 2 : ℝ) * (n p * SV q + n q * SV p - s2 * S p q))) =
          (1 / 2 : ℝ) * (∑ p, ∑ q, G p q * (n p * SV q)) +
          (1 / 2 : ℝ) * (∑ p, ∑ q, G p q * (n q * SV p)) -
          (1 / 2 : ℝ) * s2 * (∑ p, ∑ q, G p q * S p q) := by
        simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
        congr 1
        · congr 1 <;>
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
        · exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
      linarith [hsplit1, hW1a, hW1b]
    have hW2 :
        (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p m *
          ((1 / 2 : ℝ) * ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d))) * n m) =
        (1 / 2 : ℝ) * s2 * (∑ a : Fin 3, ∑ b : Fin 3, G a b * S a b) := by
      have hpull2 :
          (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p m *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d))) * n m) =
          (1 / 2 : ℝ) * ∑ p : Fin 3, V p *
            (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d)) := by
        dsimp only [V]
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun d _ => sum_congr rfl fun m _ => by ring
      rw [hpull2]
      have hanti2 : ∀ p : Fin 3,
          (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S p d * n q - S p q * n d)) = 0 := by
        intro p
        simp_rw [mul_sub, sum_sub_distrib]
        have : (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S p d * n q)) =
            (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S p q * n d)) := by
          rw [sum_comm]
          exact sum_congr rfl fun d _ => sum_congr rfl fun q _ => by rw [hG d q]
        linarith
      have hrem2 : ∀ p : Fin 3,
          (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d)) =
          n p * (∑ q : Fin 3, ∑ d : Fin 3, G q d * S q d) := by
        intro p
        have hsp :
            (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d)) =
            n p * (∑ q : Fin 3, ∑ d : Fin 3, G q d * S q d) +
            (∑ q : Fin 3, ∑ d : Fin 3, G q d * (S p d * n q - S p q * n d)) := by
          simp_rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun q _ => sum_congr rfl fun d _ => by ring
        rw [hsp, hanti2 p, add_zero]
      simp_rw [hrem2, ← mul_assoc, ← sum_mul]
      have hs2_comm : (∑ p : Fin 3, V p * n p) = s2 :=
        sum_congr rfl fun p _ => mul_comm (V p) (n p)
      rw [hs2_comm]
      ring
    have hsub_P :
        (∑ a : Fin 3, ∑ b : Fin 3, (s2 * G a b - V a * V b) * S a b) =
        s2 * (∑ a : Fin 3, ∑ b : Fin 3, G a b * S a b) -
        (∑ a : Fin 3, ∑ b : Fin 3, V a * V b * S a b) := by
      simp_rw [sub_mul, sum_sub_distrib, mul_sum, mul_assoc]
    have hWn_split :
        (∑ m : Fin 3,
          ((∑ p : Fin 3, ∑ q : Fin 3, G p q *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d * (S q d * n p + S p d * n q - S p q * n d))) -
           (∑ p : Fin 3, ∑ q : Fin 3, G p m *
              ((1 / 2 : ℝ) * ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d)))) * n m) =
        (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p q *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G m d * (S q d * n p + S p d * n q - S p q * n d))) * n m) -
        (∑ m : Fin 3, (∑ p : Fin 3, ∑ q : Fin 3, G p m *
            ((1 / 2 : ℝ) * ∑ d : Fin 3, G q d * (S q d * n p + S p d * n q - S p q * n d))) * n m) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun m _ => sub_mul _ _ _
    rw [hWn_split, hW1, hW2, hsub_P]
    ring
  rw [hTerm1, hWn]
  ring

/-- Intrinsic tangential derivative `(∇_T^S f)_k = ∂_k f(x) - n_k (n · ∇_e f(x))` along a
surface with Euclidean unit normal `n`. -/
def tangentialGrad3 (n : Fin 3 → ℝ) (f : Vec3 → ℝ) (x : Vec3) (k : Fin 3) : ℝ :=
  pderiv3 k f x - n k * ∑ p : Fin 3, n p * pderiv3 p f x

/-- Exact chart-free mean-curvature normal-derivative cancellation on any `C²` level-set surface:
at every point `x` with `|dF|_g > 0` and Euclidean unit normal `n` (`∑_p n_p² = 1`),
the Christoffel contraction `-P_g^{ab} Γ^c_{ab}(g) n_c` equals `-(1/2) (W(g) · n)` plus
`σ_n⁻¹² compensatedNormalForm3 (g x)⁻¹ n` evaluated purely on the tangential gradient of `g - e`. -/
theorem christoffel_normal_compensated_eq (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3)
    (hpos : (g x).PosDef)
    (hn_nz : ∑ p : Fin 3, (pderiv3 p F x) ^ 2 ≠ 0) :
    let rF : ℝ := Real.sqrt (∑ p : Fin 3, (pderiv3 p F x) ^ 2)
    let n : Fin 3 → ℝ := fun a => pderiv3 a F x / rF
    let s2 : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * n a * n b
    (- ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
        (∑ c : Fin 3, christoffel3 g x c a b * n c)) =
      - (1 / 2 : ℝ) * (∑ m : Fin 3, harmonicVec3 g x m * n m) +
      s2⁻¹ * compensatedNormalForm3 (fun a b => (g x)⁻¹ a b) n
        (fun a b k => tangentialGrad3 n (fun y => (g y - euclidMetric3 y) a b) x k) := by
  intro rF n s2
  have hrF_pos : 0 < rF := Real.sqrt_pos.mpr (lt_of_le_of_ne
    (sum_nonneg fun p _ => sq_nonneg _) (Ne.symm hn_nz))
  have hrF_ne : rF ≠ 0 := ne_of_gt hrF_pos
  have hgn_eq : gradNorm3 g F x = rF * Real.sqrt s2 := by
    unfold gradNorm3
    have hpull : (∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ a b * pderiv3 a F x * pderiv3 b F x) =
        rF ^ 2 * s2 := by
      dsimp only [s2, n]
      simp_rw [mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      field_simp [hrF_ne]
    rw [hpull, Real.sqrt_mul (sq_nonneg rF), Real.sqrt_sq (le_of_lt hrF_pos)]
  have hs2_pos : 0 < s2 := by
    have hne : n ≠ 0 := by
      intro h0
      have hn_unit : ∑ p : Fin 3, (n p) ^ 2 = 1 := by
        dsimp only [n, rF]
        simp_rw [div_pow, ← sum_div]
        rw [Real.sq_sqrt (sum_nonneg fun p _ => sq_nonneg _), div_self hn_nz]
      have : ∑ p : Fin 3, (n p) ^ 2 = 0 := by simp [h0]
      linarith
    have hdot := hpos.inv.dotProduct_mulVec_pos hne
    convert hdot using 1
    simp [s2, dotProduct, Matrix.mulVec, mul_sum, mul_left_comm, mul_comm]
  have hs2_ne : s2 ≠ 0 := ne_of_gt hs2_pos
  have hproj : ∀ a b : Fin 3,
      tangentialProj3 g F x a b =
        s2⁻¹ * (s2 * (g x)⁻¹ a b -
          (∑ e : Fin 3, (g x)⁻¹ a e * n e) * (∑ e : Fin 3, (g x)⁻¹ b e * n e)) := by
    intro a b
    unfold tangentialProj3 unitNormal3
    rw [hgn_eq]
    have hsqrt_ne : Real.sqrt s2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs2_pos)
    have hnum : ∀ c : Fin 3,
        (∑ e : Fin 3, (g x)⁻¹ c e * pderiv3 e F x) = rF * (∑ e : Fin 3, (g x)⁻¹ c e * n e) := by
      intro c
      dsimp only [n]
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      field_simp [hrF_ne]
    rw [hnum a, hnum b]
    field_simp [hrF_ne, hsqrt_ne, hs2_ne]
    rw [Real.sq_sqrt (le_of_lt hs2_pos)]
    ring
  let Dg : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b k => pderiv3 k (fun y => g y a b) x
  let DT : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b k => tangentialGrad3 n (fun y => (g y - euclidMetric3 y) a b) x k
  let S : Fin 3 → Fin 3 → ℝ := fun a b => ∑ p : Fin 3, n p * Dg a b p
  have hDg_split : Dg = (fun a b k => DT a b k + S a b * n k) := by
    ext a b k
    dsimp only [Dg, DT, S, tangentialGrad3]
    have hdiff_p : ∀ p : Fin 3,
        pderiv3 p (fun y => (g y - euclidMetric3 y) a b) x = pderiv3 p (fun y => g y a b) x := by
      intro p
      change fderiv ℝ (fun y : Vec3 => g y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) x (basisVec3 p) = _
      rw [fderiv_sub_const]
      rfl
    simp_rw [hdiff_p]
    ring
  have hform_Dg :
      compensatedNormalForm3 (fun a b => (g x)⁻¹ a b) n Dg =
        s2 * ((- ∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
            (∑ c : Fin 3, christoffel3 g x c a b * n c)) +
          (1 / 2 : ℝ) * (∑ m : Fin 3, harmonicVec3 g x m * n m)) := by
    have hs2_alt : (∑ a : Fin 3, n a * (∑ e : Fin 3, (g x)⁻¹ a e * n e)) = s2 := by
      dsimp only [s2]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    have hproj_sum :
        s2 * (∑ a : Fin 3, ∑ b : Fin 3, tangentialProj3 g F x a b *
          (∑ c : Fin 3, christoffel3 g x c a b * n c)) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (s2 * (g x)⁻¹ a b - (∑ e : Fin 3, (g x)⁻¹ a e * n e) * (∑ e : Fin 3, (g x)⁻¹ b e * n e)) *
          (∑ c : Fin 3, christoffel3 g x c a b * n c) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [hproj a b, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs2_ne, one_mul]
    unfold compensatedNormalForm3 harmonicVec3 christoffel3
    dsimp only [Dg]
    rw [hs2_alt]
    unfold christoffel3 at hproj_sum
    linarith [hproj_sum]
  have hform_split :
      compensatedNormalForm3 (fun a b => (g x)⁻¹ a b) n Dg =
        compensatedNormalForm3 (fun a b => (g x)⁻¹ a b) n DT := by
    rw [hDg_split, compensatedNormalForm3_add,
      compensatedNormalForm3_normal_eq_zero (fun a b => (g x)⁻¹ a b) S n
        (inv_symm_of_posDef3 hpos),
      add_zero]
  rw [← hform_split, hform_Dg]
  field_simp [hs2_ne]
  ring

/-- `m`-th curl-of-gradient vector field `X^{(m)}(h)(x) = (∇_e h(x)) × e_m` in `ℝ³`,
whose Euclidean divergence vanishes identically and whose normal traces recover `∇_T^S h`. -/
def curlGrad3 (m : Fin 3) (h : Vec3 → ℝ) (x : Vec3) (b : Fin 3) : ℝ :=
  match m, b with
  | 0, 0 => 0
  | 0, 1 => pderiv3 2 h x
  | 0, 2 => - pderiv3 1 h x
  | 1, 0 => - pderiv3 2 h x
  | 1, 1 => 0
  | 1, 2 => pderiv3 0 h x
  | 2, 0 => pderiv3 1 h x
  | 2, 1 => - pderiv3 0 h x
  | 2, 2 => 0

/-- Every `curlGrad3 m h` is identically divergence-free (`∑_b ∂_b (curlGrad3 m h · b) = 0`)
for any `C²` scalar function `h : Vec3 → ℝ`. -/
theorem curlGrad3_div_eq_zero (m : Fin 3) {h : Vec3 → ℝ} {x : Vec3}
    (hh : ContDiffAt ℝ 2 h x) :
    ∑ b : Fin 3, pderiv3 b (fun y => curlGrad3 m h y b) x = 0 := by
  have hneg : ∀ i j : Fin 3,
      pderiv3 i (fun y => - pderiv3 j h y) x = - pderiv3 i (pderiv3 j h) x := by
    intro i j
    change fderiv ℝ (- pderiv3 j h) x (basisVec3 i) = - pderiv3 i (pderiv3 j h) x
    rw [fderiv_neg]
    rfl
  have h01 := pderiv3_comm 0 1 hh
  have h02 := pderiv3_comm 0 2 hh
  have h12 := pderiv3_comm 1 2 hh
  fin_cases m <;>
  · simp only [Fin.sum_univ_three, curlGrad3, pderiv3_const, hneg]
    linarith

/-! ### 4. Coordinate partial-derivative and squared Euclidean-norm helpers on `ℝ³` -/

lemma hasFDerivAt_coord3 (j : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 => y j) (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt

lemma differentiableAt_coord3 (j : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 => y j) x :=
  (hasFDerivAt_coord3 j x).differentiableAt

lemma contDiff_coord3 {n : ℕ∞ω} (j : Fin 3) :
    ContDiff ℝ n (fun y : Vec3 => y j) :=
  (EuclideanSpace.proj j : Vec3 →L[ℝ] ℝ).contDiff

lemma pderiv3_coord3 (i j : Fin 3) (x : Vec3) :
    pderiv3 i (fun y : Vec3 => y j) x = if i = j then 1 else 0 := by
  unfold pderiv3
  rw [(hasFDerivAt_coord3 j x).fderiv]
  simp [basisVec3, EuclideanSpace.single, eq_comm]

lemma pderiv3_const_mul (i : Fin 3) (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (_hf : DifferentiableAt ℝ f x) :
    pderiv3 i (fun y => c * f y) x = c * pderiv3 i f x := by
  unfold pderiv3
  rw [fderiv_const_mul _hf]
  rfl

lemma pderiv3_neg (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    pderiv3 i (fun y => - f y) x = - pderiv3 i f x := by
  change fderiv ℝ (-f) x (basisVec3 i) = - pderiv3 i f x
  rw [fderiv_neg]
  rfl

lemma pderiv3_sq (i : Fin 3) {f : Vec3 → ℝ} {x : Vec3} (hf : DifferentiableAt ℝ f x) :
    pderiv3 i (fun y => (f y) ^ 2) x = 2 * f x * pderiv3 i f x := by
  have hsq : (fun y => (f y) ^ 2) = fun y => f y * f y := by ext y; ring
  rw [hsq, pderiv3_mul i hf hf]
  ring

/-- Squared Euclidean norm `∑_{p=0}^2 (y_p)²` on `ℝ³`. -/
def gaussSq3 (y : Vec3) : ℝ :=
  ∑ p : Fin 3, (y p) ^ 2

lemma gaussSq3_eq_norm_sq (y : Vec3) : gaussSq3 y = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [gaussSq3, Real.norm_eq_abs, sq_abs]

lemma sq_le_gaussSq3 (y : Vec3) (p : Fin 3) : (y p) ^ 2 ≤ gaussSq3 y :=
  single_le_sum (fun q _ => sq_nonneg (y q)) (mem_univ p)

lemma contDiff_gaussSq3 {n : ℕ∞ω} : ContDiff ℝ n gaussSq3 :=
  ContDiff.sum fun p _ => (contDiff_coord3 p).pow 2

end TruthMines.VacuumTrappedSurfaces
