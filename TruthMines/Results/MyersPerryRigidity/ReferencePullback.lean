module
public import TruthMines.Results.MyersPerryRigidity.ReferenceChart
public import TruthMines.Results.MyersPerryRigidity.ReferenceMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Match the two-plane metric to the Cartesian reference on the entire free chart. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

/-- The four coordinate differentials of n applied to each Jacobian column. -/
theorem dr_col {x : E} {R z : ℝ} (hz : 0 < z) (hc : z < 1)
    (hp : n x 1 ^ 2 + n x 2 ^ 2 = z) (hh : n x 3 ^ 2 + n x 4 ^ 2 = 1-z) (i : I) :
    n x ⬝ᵥ (jac R z (n x 1) (n x 2) (n x 3) (n x 4)).col i = e 1 i := by
  have hcz := sub_pos.mpr hc
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_five, jac, Matrix.col, e]
  · nlinarith
  · field_simp
    linear_combination R*(1-z)*hp - R*z*hh
  · ring
  · ring

theorem dn_col {x : E} {z : ℝ} (hx : 0 < r x) (hz : 0 < z) (hc : z < 1)
    (hp : n x 1 ^ 2 + n x 2 ^ 2 = z) (hh : n x 3 ^ 2 + n x 4 ^ 2 = 1-z) (i : I) :
    let v := (jac (r x) z (n x 1) (n x 2) (n x 3) (n x 4)).col i
    dn x 1 ⬝ᵥ v = e 2 i / (2*z) * n x 1 - e 3 i * n x 2 ∧
    dn x 2 ⬝ᵥ v = e 2 i / (2*z) * n x 2 + e 3 i * n x 1 ∧
    dn x 3 ⬝ᵥ v = -e 2 i / (2*(1-z)) * n x 3 - e 4 i * n x 4 ∧
    dn x 4 ⬝ᵥ v = -e 2 i / (2*(1-z)) * n x 4 + e 4 i * n x 3 := by
  have hcz := sub_pos.mpr hc
  simp only [dn_apply, dr_col hz hc hp hh]
  fin_cases i <;> simp [jac, Matrix.col, e] <;>
    split_ands <;> field_simp

theorem plane_dot {p q z : ℝ} (hz : 0 < z) (hp : p^2 + q^2 = z) (u v s t : ℝ) :
    (u/(2*z)*p-s*q)*(v/(2*z)*p-t*q) + (u/(2*z)*q+s*p)*(v/(2*z)*q+t*p) =
      u*v/(4*z) + z*s*t := by
  calc
    _ = (u*v/(4*z^2)+s*t)*(p^2+q^2) := by field_simp; ring
    _ = _ := by rw [hp]; field_simp

theorem plane_spin {p q z : ℝ} (hp : p^2 + q^2 = z) (u s : ℝ) :
    p*(u*q+s*p)-q*(u*p-s*q) = z*s := by rw [← hp]; ring

def turn (a b z : ℝ) (i : I) := a*(z*e 3 i) + b*((1-z)*e 4 i)

set_option maxHeartbeats 850000 in
theorem metric_entry (a b m R : ℝ) {z : ℝ} (hz : 0 < z) (hc : z < 1) (i j : I) :
    metric a b m R z i j =
      -e 0 i * e 0 j + e 1 i * (e 0 j - turn a b z j) + (e 0 i - turn a b z i) * e 1 j +
      (R^2+a^2)*(e 2 i*e 2 j/(4*z) + z*e 3 i*e 3 j) +
      (R^2+b^2)*(e 2 i*e 2 j/(4*(1-z)) + (1-z)*e 4 i*e 4 j) +
      m / sigma a b R z * ((e 0 i - turn a b z i)*(e 0 j - turn a b z j)) := by
  have hcz := sub_pos.mpr hc
  fin_cases i <;> fin_cases j <;>
    simp [metric, block, e, turn, pow_two] <;> try ring1
  unfold sigma
  field_simp
  ring

theorem pullback_jac (a b : ℝ) {x : E} {z : ℝ} (hx : 0 < r x) (hz : 0 < z) (hc : z < 1)
    (hp : n x 1 ^ 2 + n x 2 ^ 2 = z) (hh : n x 3 ^ 2 + n x 4 ^ 2 = 1-z) :
    let J := jac (r x) z (n x 1) (n x 2) (n x 3) (n x 4)
    metric a b (mass a b) (r x) z = Jᵀ * reference a b x * J := by
  intro J
  have hdn := dn_col hx hz hc hp hh
  have hrad (i : I) : n x ⬝ᵥ J.col i = e 1 i := dr_col hz hc hp hh i
  have hv (i : I) : dv x ⬝ᵥ J.col i = e 0 i := by
    rw [dv_apply, hrad]
    fin_cases i <;> simp [J, jac, Matrix.col, e]
  have hspin (i : I) : spin a b x ⬝ᵥ J.col i = turn a b z i := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hdn i
    unfold J
    rw [spin_apply, h₁, h₂, h₃, h₄, plane_spin hp, plane_spin hh]
    rfl
  have he : omega a b x = sigma a b (r x) z := by rw [omega,hp,hh,sigma]
  ext i j
  rw [TruthMines.Core.Geometry.Lorentzian.Coordinate.pullback_entry]
  change _ = form (reference a b x) (J.col i) (J.col j)
  rw [metric_entry _ _ _ _ hz hc, evaluate, he, hv, hv, hrad, hrad, hspin, hspin]
  obtain ⟨p₁,p₂,p₃,p₄⟩ := hdn i
  obtain ⟨q₁,q₂,q₃,q₄⟩ := hdn j
  unfold J
  rw [p₁,p₂,p₃,p₄,q₁,q₂,q₃,q₄,plane_dot hz hp,plane_dot (sub_pos.mpr hc) hh]
  ring

theorem pullback (a b : ℝ) (y : Vec5) (hy : y ∈ belt) :
    model a b (mass a b) y = pullbackSym2_5 ingoing (reference a b ∘ coords) y := by
  have hx : 0 < r (cart y) := (r_cart hy).symm ▸ hy.1
  have h := pullback_jac a b hx hy.2.1 hy.2.2 (n_squares hy).1 (n_squares hy).2
  rw [r_cart hy] at h
  rw [pullbackSym2_5, Function.comp_apply, coords_ingoing, jacobian hy]
  exact h

end Ref

end TruthMines.Results.MyersPerryRigidity
