module

public import TruthMines.Results.MetricVoting.Four.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The singleton lottery

Weight the first two names more heavily, splitting the remainder proportionally.
The first three possible top choices then tie in the pair bound. Truncation to
one or two supported candidates handles the case of a negative remainder.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

/-- The family inequality with the realizability restriction temporarily removed. -/
def Envelope (L : ℝ) : Prop :=
  ∀ x y z u b : ℝ, 0 ≤ u → u ≤ z → z ≤ y → y ≤ x → x+y+z+u = 1 → 0 < z+u →
    b*(1-x)*(z+u) = (z+u)^2-z*u →
    1-x^2-y^2-z^2-u^2 ≤
      2*L*(1-z-(x-z)*(y+b*(z+u))-(y-z)*b)

variable {L x y z u : ℝ}

private theorem first_only (hL : (1:ℝ)/2 ≤ L) (hu : 0 ≤ u) (hz : u ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) (ht : x+y+z+u = 1)
    (hh : 1-x ≤ L*(x-y)) : Response L x y z u 1 0 0 0 := by
  have hn : 0 ≤ L := by linarith
  have h₁ : L*x ≤ L := mul_le_of_le_one_right hn (by linarith)
  have h₂ : L*z ≤ L*y := by gcongr
  have h₃ : L*u ≤ L*z := by gcongr
  constructor <;> norm_num <;> linarith

private theorem first_two (hL : (1:ℝ)/2 ≤ L) (hu : 0 ≤ u) (hz : u ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) (ht : x+y+z+u = 1)
    (hh : L*(x-y) < 1-x)
    (hcut : (z+u)*(1-x-L*(x-y)) ≤ L*(y-z)*(2-x-y)) :
    ∃ p q, Response L x y z u p q 0 0 := by
  have hn : 0 ≤ L := by linarith
  have hxy := mul_nonneg hn (sub_nonneg.mpr hx)
  have hr : 0 < 1-x := by linarith
  have hm : 0 < 2-x-y := by linarith
  let q := (1-x-L*(x-y))/(2-x-y)
  let p := 1-q
  have eq : q * (2-x-y) = 1-x-L*(x-y) := div_mul_cancel₀ _ hm.ne'
  have ep : p * (2-x-y) = 1-y+L*(x-y) := by unfold p; linarith
  have hq : 0 < q := div_pos (by linarith) hm
  have hp : 0 < p := pos_of_mul_pos_left (ep.symm ▸ (by linarith : 0 < 1-y+L*(x-y))) hm.le
  have he : p + q = 1 := sub_add_cancel _ _
  have htq : q*(z+u) ≤ L*(y-z) := by
    apply le_of_mul_le_mul_right _ hm
    rw [mul_right_comm,eq,mul_comm (1-x-L*(x-y))]
    exact hcut
  have hratio : z+u ≤ L*(x+y) := by
    apply le_of_mul_le_mul_right _ hr
    have hz' : 0 ≤ L*z*(2-x-y) := mul_nonneg (mul_nonneg hn (hu.trans hz)) hm.le
    linear_combination hcut + hz' + L*(x-y)*ht
  have hpq : x*q ≤ y*p := by
    apply le_of_mul_le_mul_right _ hm
    rw [mul_assoc,mul_assoc y,eq,ep]
    linear_combination (x-y) * hratio - (x-y) * ht
  have ht₀ : (1-y)*q+L*x ≤ L := by
    apply le_of_mul_le_mul_right _ hm
    rw [add_mul,mul_assoc,eq]
    have hbound := mul_le_mul_of_nonneg_right hL (add_nonneg (sq_nonneg (1-x)) (sq_nonneg (1-y)))
    linarith only [hbound,sq_nonneg (x-y)]
  have ht₁ : (1-x)*p+L*y ≤ L := by linarith [show p = 1-q from rfl]
  have hsum : y+z+u = 1-x := by linarith
  have hz' : 0 ≤ z := hu.trans hz
  have hy' : 0 < y := by linarith
  refine ⟨p,q,hp.le,hq.le,le_rfl,le_rfl,by simpa only [add_zero] using he,?_,?_,
    fun _ => rfl,fun _ => rfl,hpq,?_,?_,?_,?_,by simp,?_,?_,?_,?_⟩
  · intro; linarith
  · intro; linarith
  · simpa using mul_nonneg hz' hp.le
  · simpa using mul_nonneg hu hp.le
  · simpa using mul_nonneg hz' hq.le
  · simpa using mul_nonneg hu hq.le
  · linear_combination ht₀ + q * ht
  · linear_combination ht₁ + p * ht
  · linear_combination ht₁ + p * ht + htq
  · have hh' := mul_le_mul_of_nonneg_left hz hn
    linear_combination ht₁ + p * ht + htq + hh'

private theorem regular (hL : (1:ℝ)/2 ≤ L) (hu : 0 ≤ u) (hz : u ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) (ht : x+y+z+u = 1) (env : Envelope L)
    (hh : L*(x-y) < 1-x)
    (hcut : L*(y-z)*(2-x-y) < (z+u)*(1-x-L*(x-y))) :
    ∃ p q r s, Response L x y z u p q r s := by
  have hn : 0 ≤ L := by linarith
  have hz' : 0 ≤ z := hu.trans hz
  have hxy := mul_nonneg hn (sub_nonneg.mpr hx)
  have hyz := mul_nonneg hn (sub_nonneg.mpr hy)
  have hxz := mul_nonneg hn (sub_nonneg.mpr (hy.trans hx))
  have hr : 0 < 1-x := by linarith
  have ht' : 0 < z+u := by
    have h := mul_nonneg hyz (by linarith : 0 ≤ 2-x-y)
    exact pos_of_mul_pos_left (h.trans_lt hcut) (by linarith)
  let p := x+L*(x-z)
  let q := (y*(1-p)+L*(y-z))/(1-x)
  let k := (1-p-q)/(z+u)
  have ep : p = x+L*(x-z) := rfl
  have eq : q*(1-x) = y*(1-p)+L*(y-z) := div_mul_cancel₀ _ hr.ne'
  have ek : k*(z+u) = 1-p-q := div_mul_cancel₀ _ ht'.ne'
  have hp : 0 ≤ p := by linarith
  have hk : 0 ≤ k := by
    refine div_nonneg ?_ ht'.le
    apply le_of_mul_le_mul_right _ hr
    linear_combination hcut + (z+u)*ep + eq + (1-p+L*(y-z))*ht
  have hqk : L*(y-z) = (q-k*y)*(z+u) := by
    linear_combination -eq + y*ek - q*ht
  have hqy : k*y ≤ q := by
    apply le_of_mul_le_mul_right _ ht'
    linarith
  have hq : 0 ≤ q := (mul_nonneg hk (hz'.trans hy)).trans hqy
  have hk' : k ≤ 1 := by
    apply le_of_mul_le_mul_right _ hr
    linear_combination hqy + ek - k*ht + hxz - ep
  have hpx : k*x ≤ p := by
    have h := mul_le_of_le_one_left (hz'.trans (hy.trans hx)) hk'
    linarith
  have hpq : x*q ≤ y*p := by
    apply le_of_mul_le_mul_right _ hr
    have hh' := mul_nonneg (mul_nonneg hn hz') (sub_nonneg.mpr hx)
    linear_combination x*eq - y*ep + hh'
  let b := ((z+u)^2-z*u)/((1-x)*(z+u))
  have eb : b*(1-x)*(z+u) = (z+u)^2-z*u := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (mul_pos hr ht').ne'
  have hv := env x y z u b hu hz hy hx ht ht' eb
  have H : p*(y+z+u)+q*(z+u)+k*z*u + L*z ≤ L := by
    have hd : 2*(x*(y+z+u)+y*(z+u)+z*u) = 1-x^2-y^2-z^2-u^2 := by
      linear_combination (x+y+z+u+1)*ht
    rw [← hd] at hv
    have he : p*(y+z+u)+q*(z+u)+k*z*u =
        x*(y+z+u)+y*(z+u)+z*u + L*((x-z)*(y+b*(z+u))+(y-z)*b) := by
      linear_combination (y+b*(z+u))*ep + b*eq + ((z+u)-b*(1-x))*ek + (k-1)*eb + (b*(1-p)-(z+u))*ht
    linarith
  refine ⟨p,q,k*z,k*u,hp,hq,mul_nonneg hk hz',mul_nonneg hk hu,by linarith,
    ?_,?_,?_,?_,hpq,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro; linarith
  · intro; linarith
  · intro h; rw [h,mul_zero]
  · intro h; rw [h,mul_zero]
  · linarith only [mul_le_mul_of_nonneg_right hpx hz']
  · linarith only [mul_le_mul_of_nonneg_right hpx hu]
  · linarith only [mul_le_mul_of_nonneg_right hqy hz']
  · linarith only [mul_le_mul_of_nonneg_right hqy hu]
  · exact le_of_eq (by ring)
  · linear_combination H + x*ek - p*ht - ep
  · linear_combination H + y*ek - q*ht - eq
  · linarith only [H]
  · linarith only [H,mul_le_mul_of_nonneg_left hz hn]

theorem responses_of_envelope (hL : (1:ℝ)/2 ≤ L) (env : Envelope L) : Responses L := by
  intro x y z u hu hz hy hx ht
  rcases le_or_gt (1-x) (L*(x-y)) with hh | hh
  · exact ⟨1,0,0,0,first_only hL hu hz hy hx ht hh⟩
  rcases le_or_gt ((z+u)*(1-x-L*(x-y))) (L*(y-z)*(2-x-y)) with hcut | hcut
  · obtain ⟨p,q,h⟩ := first_two hL hu hz hy hx ht hh hcut
    exact ⟨p,q,0,0,h⟩
  exact regular hL hu hz hy hx ht env hh hcut

end TruthMines.MetricVoting.Four
