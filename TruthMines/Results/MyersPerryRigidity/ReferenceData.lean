module
public import TruthMines.Results.MyersPerryRigidity.VacuumBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cartesian calculations for the all-spin reference witness. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

/-- Spatial direction, extended by a zero time component. -/
def n (x : E) : E := fun i => if i = 0 then 0 else x i / r x

def omega (a b : ℝ) (x : E) : ℝ :=
  r x ^ 2 + a^2 * (n x 3 ^ 2 + n x 4 ^ 2) + b^2 * (n x 1 ^ 2 + n x 2 ^ 2)

def mass (a b : ℝ) := (1 + a^2) * (1 + b^2)

theorem r_sq (x : E) :
    r x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  unfold r
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_four]
  rfl

@[simp] theorem n_time (x : E) : n x 0 = 0 := by simp [n]

theorem unit {x : E} (hx : 0 < r x) :
    n x 1 ^ 2 + n x 2 ^ 2 + n x 3 ^ 2 + n x 4 ^ 2 = 1 := by
  simp [n]
  field_simp
  linear_combination -(r_sq x)

theorem omega_pos {x : E} (hx : 0 < r x) (a b : ℝ) : 0 < omega a b x := by
  unfold omega
  positivity

theorem continuous_r : Continuous r := by
  unfold r
  fun_prop

theorem open_domain : IsOpen {x | 0 < r x} := isOpen_lt continuous_const continuous_r

@[simp] theorem r_shift (t : ℝ) (x : E) : r (shift t x) = r x := by
  simp [r, shift, e]

theorem stationary (a b t : ℝ) (x : E) :
    reference a b (shift t x) = reference a b x := by
  ext i j
  have h (k : I) : (if k = 0 then 0 else shift t x k / r x) =
      if k = 0 then 0 else x k / r x := by
    by_cases hk : k = 0 <;> simp [shift, e, hk]
  simp only [reference, r_shift, h]
  simp [shift, e, Pi.single_apply]

theorem symmetric (a b : ℝ) (x : E) : (reference a b x).IsSymm := by
  ext i j
  simp only [transpose_apply, reference]
  ring

theorem smooth_r : ContDiffOn ℝ ∞ r {x | 0 < r x} := by
  unfold r
  apply ContDiffOn.sqrt (by fun_prop)
  intro x hx
  exact (Real.sqrt_pos.mp hx).ne'

theorem D_r {x : E} (hx : 0 < r x) (i : I) : D i r x = n x i := by
  have hp (j : I) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : I => ℝ) j x
  have hs : 0 < ∑ j : Fin 4, x j.succ ^ 2 := Real.sqrt_pos.mp hx
  have hd := HasFDerivAt.fun_sum (u := Finset.univ)
    (A := fun (j : Fin 4) (y : E) => y j.succ ^ 2)
    (fun j _ => (hp j.succ).pow 2)
  unfold D TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong r
  rw [(hd.sqrt hs.ne').fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> norm_num [e, Pi.single_apply, n, r, Fin.sum_univ_four] <;> ring

theorem smooth (a b : ℝ) (i j : I) :
    ContDiffOn ℝ ∞ (fun x => reference a b x i j) {x | 0 < r x} := by
  have hd (k : I) : ContDiffOn ℝ ∞ (fun x : E => if k = 0 then 0 else x k / r x)
      {x | 0 < r x} := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact contDiffOn_const
    · simp only [ite_eq_right hk]
      exact ContDiffOn.div (by fun_prop) smooth_r (fun x hx => (show 0 < r x from hx).ne')
  have hr := smooth_r
  have hn : ∀ x ∈ {x | 0 < r x}, r x ≠ 0 := fun x hx => (show 0 < r x from hx).ne'
  have ho : ∀ x ∈ {x | 0 < r x},
      r x ^ 2 + a^2 * ((x 3 / r x) ^ 2 + (x 4 / r x) ^ 2) +
        b^2 * ((x 1 / r x) ^ 2 + (x 2 / r x) ^ 2) ≠ 0 := by
    intro x hx
    change 0 < r x at hx
    simpa [omega, n] using (omega_pos hx a b).ne'
  dsimp only [reference]
  fun_prop (disch := assumption)

/-- The derivative of each direction cosine, and the spin covector. -/
def dn (x : E) (k : I) : E := fun j => (e k j - n x k * n x j) / r x

def spin (a b : ℝ) (x : E) : E := fun j =>
  a * (n x 1 * dn x 2 j - n x 2 * dn x 1 j) +
  b * (n x 3 * dn x 4 j - n x 4 * dn x 3 j)

def dv (x : E) : E := e 0 + n x

theorem decomposition (a b : ℝ) (x : E) :
    reference a b x =
      (-1 : ℝ) • vecMulVec (dv x) (dv x) +
      vecMulVec (n x) (dv x - spin a b x) + vecMulVec (dv x - spin a b x) (n x) +
      (r x ^ 2 + a^2) • (vecMulVec (dn x 1) (dn x 1) + vecMulVec (dn x 2) (dn x 2)) +
      (r x ^ 2 + b^2) • (vecMulVec (dn x 3) (dn x 3) + vecMulVec (dn x 4) (dn x 4)) +
      (mass a b / omega a b x) • vecMulVec (dv x - spin a b x) (dv x - spin a b x) := by
  ext i j
  have he (k l : I) : e k l = e l k := by simp [e, Pi.single_apply, eq_comm]
  simp [reference, dv, dn, spin, omega, n, mass, vecMulVec, he, mul_assoc]
  ring_nf

theorem form_dot (m : Matrix I I ℝ) (u v : E) :
    form m u v = u ⬝ᵥ m *ᵥ v := by
  simp [form, dotProduct, mulVec, Finset.mul_sum, mul_left_comm, mul_comm]

theorem form_pair (p q u v : E) :
    form (vecMulVec p q) u v = (p ⬝ᵥ u) * (q ⬝ᵥ v) := by
  simp [form, dotProduct, vecMulVec, Finset.mul_sum, mul_left_comm, mul_comm]
  exact Finset.sum_comm

theorem form_add (m l : Matrix I I ℝ) (u v : E) :
    form (m+l) u v = form m u v + form l u v := by
  simp [form, add_mul, Finset.sum_add_distrib]

theorem form_scale (d : ℝ) (m : Matrix I I ℝ) (u v : E) :
    form (d • m) u v = d * form m u v := by
  simp [form, Finset.mul_sum, mul_assoc]

theorem evaluate (a b : ℝ) (x u v : E) :
    form (reference a b x) u v =
      -(dv x ⬝ᵥ u) * (dv x ⬝ᵥ v) +
      (n x ⬝ᵥ u) * (dv x ⬝ᵥ v - spin a b x ⬝ᵥ v) +
      (dv x ⬝ᵥ u - spin a b x ⬝ᵥ u) * (n x ⬝ᵥ v) +
      (r x ^ 2 + a^2) * ((dn x 1 ⬝ᵥ u) * (dn x 1 ⬝ᵥ v) +
        (dn x 2 ⬝ᵥ u) * (dn x 2 ⬝ᵥ v)) +
      (r x ^ 2 + b^2) * ((dn x 3 ⬝ᵥ u) * (dn x 3 ⬝ᵥ v) +
        (dn x 4 ⬝ᵥ u) * (dn x 4 ⬝ᵥ v)) +
      mass a b / omega a b x * ((dv x ⬝ᵥ u - spin a b x ⬝ᵥ u) *
        (dv x ⬝ᵥ v - spin a b x ⬝ᵥ v)) := by
  rw [decomposition]
  simp only [form_add, form_scale, form_pair, sub_dotProduct, neg_mul, one_mul]

theorem dn_apply (x u : E) (i : I) :
    dn x i ⬝ᵥ u = (u i - n x i * (n x ⬝ᵥ u)) / r x := by
  simp only [dn, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp [e, Pi.single_apply]

theorem spin_apply (a b : ℝ) (x u : E) :
    spin a b x ⬝ᵥ u =
      a * (n x 1 * (dn x 2 ⬝ᵥ u) - n x 2 * (dn x 1 ⬝ᵥ u)) +
      b * (n x 3 * (dn x 4 ⬝ᵥ u) - n x 4 * (dn x 3 ⬝ᵥ u)) := by
  simp only [spin, dotProduct, add_mul, sub_mul, mul_assoc, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem dv_apply (x u : E) : dv x ⬝ᵥ u = u 0 + n x ⬝ᵥ u := by
  simp [dv, add_dotProduct, e]

/-- Completing one rotating plane leaves a strictly positive radial
coefficient if the projection of n to this plane is nonzero. -/
theorem plane {R : ℝ} (hR : 0 < R) (a t p q d f : ℝ) :
    R^2/(R^2+a^2)*(p^2+q^2)*t^2 ≤
      (p^2+q^2)*t^2 - 2*t*a*(p*f-q*d) + (R^2+a^2)*(d^2+f^2) := by
  apply le_of_sub_nonneg
  convert (show 0 ≤ (R^2+a^2)*((d+a*q*t/(R^2+a^2))^2 + (f-a*p*t/(R^2+a^2))^2)
    by positivity) using 1
  field_simp
  ring

theorem spatial (a b : ℝ) {x : E} (hx : 0 < r x) (u : E) (hu : u 0 = 0) (hne : u ≠ 0) :
    0 < form (reference a b x) u u := by
  have hmu : 0 < mass a b := by unfold mass; positivity
  have hs := omega_pos hx a b
  rw [evaluate, dv_apply, hu, zero_add]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg (by positivity) (mul_self_nonneg _))
  by_cases ht : n x ⬝ᵥ u = 0
  · simp only [ht, neg_zero, zero_mul, mul_zero, add_zero, zero_add, dn_apply, sub_zero]
    have h : 0 < (u 1)^2 + (u 2)^2 ∨ 0 < (u 3)^2 + (u 4)^2 := by
      by_contra! hh
      exact hne (by ext i; fin_cases i <;> simp <;> nlinarith)
    simp only [← pow_two, div_pow, ← add_div]
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hp := plane hx a (n x ⬝ᵥ u) (n x 1) (n x 2) (dn x 1 ⬝ᵥ u) (dn x 2 ⬝ᵥ u)
  have hq := plane hx b (n x ⬝ᵥ u) (n x 3) (n x 4) (dn x 3 ⬝ᵥ u) (dn x 4 ⬝ᵥ u)
  have h : 0 < n x 1 ^ 2 + n x 2 ^ 2 ∨ 0 < n x 3 ^ 2 + n x 4 ^ 2 := by
    by_contra! hh
    linarith [unit hx]
  rw [spin_apply]
  have haux : 0 <
      r x ^ 2 / (r x ^ 2 + a^2) * (n x 1 ^ 2 + n x 2 ^ 2) * (n x ⬝ᵥ u)^2 +
      r x ^ 2 / (r x ^ 2 + b^2) * (n x 3 ^ 2 + n x 4 ^ 2) * (n x ⬝ᵥ u)^2 := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  linarith only [hp, hq, haux, congrArg (fun t => t * (n x ⬝ᵥ u)^2) (unit hx)]

end Ref

end TruthMines.Results.MyersPerryRigidity
