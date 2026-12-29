module
public import TruthMines.Results.MyersPerryRigidity.ReferenceSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The regular Cartesian vector W = r² Σ grad r on the whole reference domain. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
namespace Ref

def speed (a b R : ℝ) := a*(R^2+b^2)

def Delta (a b : ℝ) (x : E) := delta a b (mass a b) (r x)
def scale (a b : ℝ) (x : E) := r x^2 * omega a b x

def W (a b : ℝ) (x : E) : E :=
  ![mass a b * r x^2,
    Delta a b x * n x 1 - speed a b (r x) * x 2,
    Delta a b x * n x 2 + speed a b (r x) * x 1,
    Delta a b x * n x 3 - speed b a (r x) * x 4,
    Delta a b x * n x 4 + speed b a (r x) * x 3]

variable {x : E} (a b : ℝ)

theorem Delta_pos (hx : 1 < r x) (hab : a^2*b^2 < 1) : 0 < Delta a b x := by
  have he : Delta a b x = (r x^2-1)*(r x^2-a^2*b^2) := by
    unfold Delta delta mass
    ring
  rw [he]
  exact mul_pos (by nlinarith) (by nlinarith)

theorem smooth_W (i : I) : ContDiffOn ℝ ∞ (fun x => W a b x i) {x | 0 < r x} := by
  have hr := smooth_r
  have hn := smooth_n
  fin_cases i <;> simp [W,Delta,delta,speed] <;> fun_prop

theorem smooth_scale : ContDiffOn ℝ ∞ (scale a b) {x | 0 < r x} :=
  (smooth_r.pow 2).mul (smooth_omega a b)

theorem component (hx : 0 < r x) (i : I) (hi : i ≠ 0) : x i = r x * n x i := by
  rw [n,ite_eq_right hi,mul_div_cancel₀ _ hx.ne']

theorem dr_W (hx : 0 < r x) : n x ⬝ᵥ W a b x = Delta a b x := by
  simp only [dotProduct,Fin.sum_univ_five,n_time,zero_mul,zero_add]
  simp [W]
  rw [component hx 1 (by decide),component hx 2 (by decide),
    component hx 3 (by decide),component hx 4 (by decide)]
  linear_combination Delta a b x * (unit hx)

theorem dv_W (hx : 0 < r x) : dv x ⬝ᵥ W a b x = (r x^2+a^2)*(r x^2+b^2) := by
  rw [dv_apply,dr_W a b hx]
  simp [W,Delta,delta]

theorem dn_W (hx : 0 < r x) :
    dn x 1 ⬝ᵥ W a b x = -speed a b (r x)*n x 2 ∧
    dn x 2 ⬝ᵥ W a b x = speed a b (r x)*n x 1 ∧
    dn x 3 ⬝ᵥ W a b x = -speed b a (r x)*n x 4 ∧
    dn x 4 ⬝ᵥ W a b x = speed b a (r x)*n x 3 := by
  simp only [dn_apply,dr_W a b hx]
  simp [W]
  rw [component hx 1 (by decide),component hx 2 (by decide),
    component hx 3 (by decide),component hx 4 (by decide)]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem ingoing_W (hx : 0 < r x) : dv x ⬝ᵥ W a b x - spin a b x ⬝ᵥ W a b x = scale a b x := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dn_W a b hx
  rw [dv_W a b hx,spin_apply,h₁,h₂,h₃,h₄]
  unfold speed scale omega
  linear_combination -(r x^2*(a^2+b^2)+a^2*b^2)*(unit hx)

theorem dual_W (hx : 0 < r x) (X : E) :
    form (reference a b x) X (W a b x) = scale a b x * (n x ⬝ᵥ X) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := dn_W a b hx
  have hω := omega_pos hx a b
  rw [evaluate,ingoing_W a b hx,dr_W a b hx,dv_W a b hx,h₁,h₂,h₃,h₄,spin_apply]
  have hs (p : ℝ) : mass a b / omega a b x * (p * scale a b x) =
      mass a b * r x^2 * p := by unfold scale; field_simp
  rw [hs]
  unfold speed Delta delta
  ring

theorem row_W (hx : 0 < r x) (i : I) :
    (∑ j, reference a b x i j * W a b x j) = scale a b x * D i r x := by
  have he := dual_W a b hx (e i)
  rw [form_dot] at he
  simpa [e, D_r hx, dotProduct, Matrix.mulVec,Pi.single_apply] using he

end Ref

end TruthMines.Results.MyersPerryRigidity
