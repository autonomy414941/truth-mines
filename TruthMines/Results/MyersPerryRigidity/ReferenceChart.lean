module
public import TruthMines.Results.MyersPerryRigidity.ReferenceData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.PullbackCurvature5

/-! Dense ingoing coordinates. The angular endpoints are needed for
density only. We never invert either spin or the horizon polynomial. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref
open Real

def belt : Set Vec5 := {y | 0 < y 1 ∧ 0 < y 2 ∧ y 2 < 1}
def domain : Set Vec5 := coords ⁻¹' {x | 0 < r x}

theorem open_belt : IsOpen belt :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous continuous_const))

theorem open_ref : IsOpen domain := open_domain.preimage coords.continuous

/-- From (v,R,z,φ,ψ) to (t= v−R, R n). -/
def cart (y : Vec5) : E :=
  ![y 0 - y 1,
    y 1 * √(y 2) * cos (y 3), y 1 * √(y 2) * sin (y 3),
    y 1 * √(1-y 2) * cos (y 4), y 1 * √(1-y 2) * sin (y 4)]

def ingoing : Vec5 → Vec5 := coords.symm ∘ cart

@[simp] theorem coords_ingoing (y : Vec5) : coords (ingoing y) = cart y :=
  coords.apply_symm_apply _

theorem continuous_cart : Continuous cart := by
  apply continuous_pi
  intro i
  have hc (j : I) : Continuous (fun y : Vec5 => y j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  fin_cases i <;> simp [cart] <;> fun_prop

theorem smooth_ingoing : ContDiffOn ℝ ∞ ingoing belt := by
  apply coords.symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro i
  have hc (j : I) : ContDiffOn ℝ ∞ (fun y : Vec5 => y j) belt :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn
  have h := (hc 2).sqrt (fun _ hy => hy.2.1.ne')
  have k := ((contDiffOn_const (c := (1 : ℝ))).sub (hc 2)).sqrt
    (fun _ hy => (sub_pos.mpr hy.2.2).ne')
  fin_cases i
  · exact (hc 0).sub (hc 1)
  · exact ((hc 1).mul h).mul (hc 3).cos
  · exact ((hc 1).mul h).mul (hc 3).sin
  · exact ((hc 1).mul k).mul (hc 4).cos
  · exact ((hc 1).mul k).mul (hc 4).sin

theorem r_cart {y : Vec5} (hy : y ∈ belt) : r (cart y) = y 1 := by
  have h : r (cart y) ^ 2 = y 1 ^ 2 := by
    rw [r_sq]
    simp [cart, mul_pow, Real.sq_sqrt hy.2.1.le, Real.sq_sqrt (sub_pos.mpr hy.2.2).le]
    linear_combination
      (y 1)^2*y 2 * (sin_sq_add_cos_sq (y 3)) +
      (y 1)^2*(1-y 2) * (sin_sq_add_cos_sq (y 4))
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) hy.1.le).mp h

theorem maps : MapsTo ingoing belt domain := by
  intro y hy
  change 0 < r (coords (ingoing y))
  rw [coords_ingoing, r_cart hy]
  exact hy.1

private theorem polar {R x y : ℝ} (hR : 0 ≤ R) (h : R^2 = x^2 + y^2) :
    ∃ θ, R * cos θ = x ∧ R * sin θ = y := by
  let z : ℂ := ⟨x,y⟩
  have he : R = ‖z‖ := by
    apply (sq_eq_sq₀ hR (norm_nonneg _)).mp
    rw [h, Complex.sq_norm]
    simp [Complex.normSq_apply, z, sq]
  rw [he]
  exact ⟨z.arg, Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

theorem dense : domain ⊆ closure (ingoing '' belt) := by
  intro x hx
  let X := coords x
  have h : 0 < r X := hx
  let z := (X 1 ^ 2 + X 2 ^ 2) / r X ^ 2
  have hz : 0 ≤ z := by unfold z; positivity
  have hm : r X ^ 2 * z = X 1 ^ 2 + X 2 ^ 2 := mul_div_cancel₀ _ (by positivity)
  have hn : r X ^ 2 * (1-z) = X 3 ^ 2 + X 4 ^ 2 := by linarith [r_sq X]
  have hc : 0 ≤ 1-z := nonneg_of_mul_nonneg_right (hn.symm ▸
    (show 0 ≤ X 3 ^ 2 + X 4 ^ 2 by positivity)) (by positivity)
  obtain ⟨φ,h₁,h₂⟩ := polar (R := r X * √z) (by positivity)
    (by rw [mul_pow, sq_sqrt hz, hm] : (r X * √z)^2 = X 1 ^ 2 + X 2 ^ 2)
  obtain ⟨ψ,h₃,h₄⟩ := polar (R := r X * √(1-z)) (by positivity)
    (by rw [mul_pow, sq_sqrt hc, hn] : (r X * √(1-z))^2 = X 3 ^ 2 + X 4 ^ 2)
  let F : ℝ → Vec5 := fun t => coords.symm ![X 0 + r X, r X, t, φ, ψ]
  have hf : Continuous F := by
    refine coords.symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hi : MapsTo F (Ioo 0 1) belt := fun t ht => ⟨h, ht⟩
  have he : ingoing (F z) = x := by
    apply coords.injective
    rw [coords_ingoing]
    change cart (coords.symm ![X 0 + r X, r X, z, φ, ψ]) = X
    ext i
    fin_cases i <;> simp [coords, cart, h₁, h₂, h₃, h₄]
  have ht : z ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨hz,sub_nonneg.mp hc⟩
  rw [← he]
  have hcont : Continuous ingoing := coords.symm.continuous.comp continuous_cart
  exact (mapsTo_image ingoing belt).closure hcont (hi.closure hf ht)

/-- The four direction cosines are p,q,h,k with p²+q²=z and h²+k²=1−z. -/
def jac (R z p q h k : ℝ) : Matrix I I ℝ :=
  !![1, -1, 0, 0, 0;
     0, p, R*p/(2*z), -R*q, 0;
     0, q, R*q/(2*z), R*p, 0;
     0, h, -R*h/(2*(1-z)), 0, -R*k;
     0, k, -R*k/(2*(1-z)), 0, R*h]

private theorem sqrt_rate {u : ℝ} (h : 0 < u) : 1 / (2 * √u) = √u/(2*u) := by
  field_simp
  nlinarith [sq_sqrt h.le]

theorem n_cart {y : Vec5} (hy : y ∈ belt) :
    n (cart y) = ![0, √(y 2)*cos (y 3), √(y 2)*sin (y 3),
      √(1-y 2)*cos (y 4), √(1-y 2)*sin (y 4)] := by
  ext i
  unfold n
  rw [r_cart hy]
  fin_cases i <;> simp [cart, mul_assoc, mul_div_cancel_left₀ _ hy.1.ne']

theorem n_squares {y : Vec5} (hy : y ∈ belt) :
    (n (cart y) 1)^2 + (n (cart y) 2)^2 = y 2 ∧
    (n (cart y) 3)^2 + (n (cart y) 4)^2 = 1-y 2 := by
  rw [n_cart hy]
  simp [mul_pow, sq_sqrt hy.2.1.le, sq_sqrt (sub_pos.mpr hy.2.2).le,
    ← mul_add, cos_sq_add_sin_sq]

theorem jacobian {y : Vec5} (hy : y ∈ belt) :
    jacobianMat5 ingoing y = jac (y 1) (y 2) (n (cart y) 1) (n (cart y) 2)
      (n (cart y) 3) (n (cart y) 4) := by
  have hp (i : I) : HasFDerivAt (fun w : Vec5 => w i) (proj5CLM i) y :=
    (proj5CLM i).hasFDerivAt
  have h := (hp 2).sqrt hy.2.1.ne'
  have k := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).sub (hp 2)).sqrt
    (sub_pos.mpr hy.2.2).ne'
  rw [n_cart hy]
  ext i j
  change fderiv ℝ (fun w => cart w i) y (basisVec5 j) = _
  fin_cases i
  · erw [((hp 0).sub (hp 1)).fderiv]
    fin_cases j <;> simp [proj5CLM, basisVec5, jac]
  · change fderiv ℝ (fun w : Vec5 => w 1 * √(w 2) * cos (w 3)) y _ = _
    erw [(((hp 1).mul h).mul (hp 3).cos).fderiv]
    fin_cases j <;> simp [proj5CLM, basisVec5, jac, sqrt_rate hy.2.1] <;> ring
  · change fderiv ℝ (fun w : Vec5 => w 1 * √(w 2) * sin (w 3)) y _ = _
    erw [(((hp 1).mul h).mul (hp 3).sin).fderiv]
    fin_cases j <;> simp [proj5CLM, basisVec5, jac, sqrt_rate hy.2.1] <;> ring
  · change fderiv ℝ (fun w : Vec5 => w 1 * √(1-w 2) * cos (w 4)) y _ = _
    erw [(((hp 1).mul k).mul (hp 4).cos).fderiv]
    fin_cases j <;> simp [proj5CLM, basisVec5, jac,
      sqrt_rate (sub_pos.mpr hy.2.2)] <;> ring
  · change fderiv ℝ (fun w : Vec5 => w 1 * √(1-w 2) * sin (w 4)) y _ = _
    erw [(((hp 1).mul k).mul (hp 4).sin).fderiv]
    fin_cases j <;> simp [proj5CLM, basisVec5, jac,
      sqrt_rate (sub_pos.mpr hy.2.2)] <;> ring

theorem jac_det {R z p q h k : ℝ} (hz : 0 < z) (hc : z < 1)
    (hp : p^2 + q^2 = z) (hh : h^2 + k^2 = 1-z) :
    (jac R z p q h k).det = R^3/2 := by
  have hcz := sub_pos.mpr hc
  calc
    _ = R^3*(p^2+q^2)*(h^2+k^2)/(2*z*(1-z)) := by
      rw [det_succ_column_zero]
      simp [Fin.sum_univ_five, jac]
      rw [det_succ_column_zero]
      simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, of_apply, Fin.succAbove, Fin.lt_def, Fin.isValue]
      norm_num
      field_simp
      ring
    _ = _ := by rw [hp, hh]; field_simp

theorem ingoing_det {y : Vec5} (hy : y ∈ belt) :
    (jacobianMat5 ingoing y).det = y 1 ^ 3 / 2 := by
  rw [jacobian hy]
  exact jac_det hy.2.1 hy.2.2 (n_squares hy).1 (n_squares hy).2

end Ref

end TruthMines.Results.MyersPerryRigidity
