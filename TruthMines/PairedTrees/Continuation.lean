module

public import TruthMines.PairedTrees.Links

/-! The squared path mass from a mixture of initial ports. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.PairedTrees

open scoped ComplexOrder

namespace Model
open Filter

def asRow {I : Type} (r : I → ℝ) : Matrix Unit I ℂ := Matrix.of fun _ i => (r i : ℂ)

variable {T A : Type} {P : T → Type} [Fintype T] [Fintype A] [∀ t, Fintype (P t)]
variable (a : Model A P)

/-- Cross `s` and continue via `u`, in normalized port coordinates. -/
def advance (s u : Letter T) (r : P s.2 → ℝ) (k : P u.2) : ℝ :=
  ∑ x, ∑ i, r i * a.entry (rev s) x i * a.entry u x k

omit [Fintype T] in
theorem advance_nonneg (s u : Letter T) {r : P s.2 → ℝ} (hr : ∀ i, 0 ≤ r i)
    (k : P u.2) : 0 ≤ a.advance s u r k :=
  sum_nonneg fun _ _ => sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (hr i) (a.entry_nonneg ..)) (a.entry_nonneg ..)

omit [Fintype T] in
theorem advance_row (s u : Letter T) (r : P s.2 → ℝ) :
    asRow (a.advance s u r) = asRow r * turn a.incidence s u := by
  rw [turn, ← Matrix.mul_assoc]
  ext i j
  simp only [Matrix.mul_apply, asRow, incidence, Matrix.of_apply, conjTranspose_apply,
    Complex.star_def, Complex.conj_ofReal, advance, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul]

def cost (n : ℕ) (s : Letter T) (r : P s.2 → ℝ) : ℝ :=
  ((asRow r * paths a.incidence n s * (asRow r)ᴴ) () ()).re

theorem cost_zero (s : Letter T) (r : P s.2 → ℝ) :
    a.cost 0 s r = ∑ i, r i ^ 2 := by
  simp [cost, paths, Matrix.mul_apply, asRow, sq]

theorem cost_succ (n : ℕ) (s : Letter T) (r : P s.2 → ℝ) :
    a.cost (n + 1) s r = ∑ u ∈ univ.erase (rev s), a.cost n u (a.advance s u r) := by
  simp only [cost, paths, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum,
    advance_row, conjTranspose_mul, Matrix.mul_assoc]

theorem cost_vanish (hd : Decay a.incidence) (s : Letter T) (r : P s.2 → ℝ) :
    Tendsto (fun n => a.cost n s r) atTop (nhds 0) := by
  have hc : Continuous (fun X : Matrix (P s.2) (P s.2) ℂ =>
      ((asRow r * X * (asRow r)ᴴ) () ()).re) :=
    Complex.continuous_re.comp (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem
      () ())
  simpa only [cost, Function.comp_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply,
    Complex.zero_re] using (hc.tendsto 0).comp (hd s).tendsto_atTop_zero

end Model

end TruthMines.PairedTrees
