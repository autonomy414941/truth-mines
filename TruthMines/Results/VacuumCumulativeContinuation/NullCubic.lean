module

public import TruthMines.Results.VacuumCumulativeContinuation.NullParts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A signed cubic vanishes to first order in the good curvature components -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

def minorAct (A : A3) (n : Triple) (j : J) :=
  (∑ k, A j k * dot3 n (column A k)) - (inn A A / 2) * n j

/-- The degree-three Cayley–Hamilton identity tested against the spatial
conormal. Trace freeness makes the constant term a third of the cubic. -/
theorem minor_identity (E : STF) (n : Triple) :
    cycle E.val E.val E.val * norm3 n =
      3 * ∑ j, dot3 n (column E.val j) * minorAct E.val n j := by
  norm_num [cycle,norm3,dot3,column,minorAct,inn,STF.val,Fin.sum_univ_three]
  ring

private theorem small_minor {E : A3} {n : Triple} {x : ℝ}
    (he : cap E x) (hn : norm3 n ≤ 1) (j : J) : |minorAct E n j| ≤ 27/2 * x^2 := by
  have hb (k : J) : |dot3 n (column E k)| ≤ 3 * (1*x) :=
    sum_abs3 fun i => bound_mul (direction_bound hn i) (he i k)
  have hs : |inn E E / 2| ≤ 9*x*x/2 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact div_le_div_of_nonneg_right (he.inn_le he) (by norm_num)
  exact (bound_sub (sum_abs3 fun k => bound_mul (he j k) (hb k))
    (bound_mul hs (direction_bound hn j))).trans_eq (by ring)

private theorem cubic_electric {E : STF} {x s : ℝ} {n : Triple}
    (he : cap E.val x) (hn : norm3 n ≤ 1)
    (ha : ∀ j, |dot3 n (column E.val j)| ≤ s)
    (hb : cap (fun i j => (1-norm3 n) * E.val i j) s) :
    |cycle E.val E.val E.val| ≤ 297/2 * s * x^2 := by
  have hx := hb.cycle_le he he
  have e (r : ℝ) (A : A3) : cycle (fun i j => r*A i j) A A = r*cycle A A A := by
    simp only [cycle,Finset.mul_sum,mul_assoc]
  rw [e] at hx
  have hy := bound_mul (le_of_eq (by norm_num : |(3:ℝ)| = 3))
    (sum_abs3 fun j => bound_mul (ha j) (small_minor he hn j))
  rw [← minor_identity] at hy
  have hz := bound_add hx hy
  rw [show (1-norm3 n)*cycle E.val E.val E.val + cycle E.val E.val E.val * norm3 n =
    cycle E.val E.val E.val from by ring] at hz
  exact hz.trans_eq (by ring)

/-- Unlike its unsigned size bound, this estimate can be integrated on null sides. -/
theorem null_cubic {X : Pair} {x : ℝ} {n : Triple} (hn : norm3 n ≤ 1)
    (hx : Caps X x) (hs : ∃ E B, X = blocks E B) :
    |cubic X| ≤ 756 * Real.sqrt (outgoing X n) * x^2 := by
  obtain ⟨E,B,rfl⟩ := hs
  obtain ⟨ha,hb,hc,hd⟩ := outgoing_controls (blocks E B) hn
  have he := cubic_electric (E := E) hx.left hn hc hd
  have hdif := bound_sub (hx.left.coupled_le hb hx.right) (hx.left.coupled_le ha hx.left)
  change |coupled E.val (B.val + rotateCols (-n) E.val) B.val -
      coupled E.val (E.val + rotateCols n B.val) E.val| ≤ _ at hdif
  rw [← coupled_identity] at hdif
  have hz := bound_add (bound_mul (le_of_eq (by norm_num : |(4:ℝ)| = 4)) he)
    (bound_mul (le_of_eq (by norm_num : |(3:ℝ)| = 3)) hdif)
  have eq : 4 * cycle E.val E.val E.val +
      3 * (cycle E.val B.val B.val - cycle E.val E.val E.val) =
      cubic (blocks E B) := by simp only [cubic,blocks];ring
  rw [eq] at hz
  exact hz.trans_eq (by ring)

end TruthMines.Results.VacuumCumulativeContinuation
