module

public import TruthMines.Results.Martin.Tree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Orthogonal signs on the binary Bernoulli shift -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin


def valAt (x : X) (c : Coord) := x c.1 c.2
def chi (d : Freq) (x : X) : ℝ := ∏ c ∈ d, sign (valAt x c)

theorem chi_add (d : Freq) (x y : X) : chi d (x+y) = chi d x * chi d y := by
  simp [chi,valAt,sign_add,Finset.prod_mul_distrib]

theorem chi_square (d : Freq) (x : X) : chi d x * chi d x = 1 := by
  rw [← chi_add,show x+x = 0 by ext; simp [CharTwo.add_self_eq_zero]]
  simp [chi,valAt]

theorem chi_cont (d : Freq) : Continuous (chi d) :=
  continuous_finsetProd _ fun c _ => (continuous_of_discreteTopology (f:=sign)).comp
    ((continuous_apply c.2).comp (continuous_apply c.1))

def spike (i : Coord) : X := fun r j => if (r,j) = i then 1 else 0

theorem chi_spike (d : Freq) (i : Coord) : chi d (spike i) = if i ∈ d then -1 else 1 := by
  unfold chi
  by_cases h : i ∈ d
  · rw [Finset.prod_eq_single_of_mem i h]
    · simp [valAt,spike,h]
    · intro c _ hc
      simp [valAt,spike,hc]
  · rw [Finset.prod_eq_one,ite_eq_right h]
    intro c hc
    have hh : c ≠ i := fun e => h (e ▸ hc)
    simp [valAt,spike,hh]

theorem orthogonal (d e : Freq) :
    (∫ x, chi d x * chi e x ∂fair) = if d = e then 1 else 0 := by
  by_cases h : d = e
  · subst e; simp [chi_square]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  have he (x : X) : chi d (x+spike i) * chi e (x+spike i) = -(chi d x * chi e x) := by
    rw [chi_add,chi_add,chi_spike,chi_spike]
    by_cases hd : i ∈ d <;> by_cases he : i ∈ e <;> simp_all
  have hh := integral_add_right_eq_self (μ:=fair) (fun x => chi d x * chi e x) (spike i)
  simp only [he,integral_neg] at hh
  linarith

theorem chi_push {k : ℕ} (s : Path k) (d : Freq) (x : X) :
    chi d (child k s x) = chi (push s d) x := by
  rw [chi,chi,push,Finset.prod_map]
  rfl

theorem cint {f : X → ℝ} (hf : Continuous f) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def poly (D : Finset Freq) (a : Freq → ℝ) (x : X) := ∑ d ∈ D, a d * chi d x
theorem poly_cont (D : Finset Freq) (a : Freq → ℝ) : Continuous (poly D a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (chi_cont i)

theorem poly_norm (D : Finset Freq) (a : Freq → ℝ) :
    (∫ x, poly D a x ^ 2 ∂fair) = ∑ d ∈ D, a d ^ 2 := by
  have he (x : X) : poly D a x ^ 2 =
      ∑ i ∈ D, ∑ j ∈ D, (a i * a j) * (chi i x * chi j x) := by
    simp only [poly,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp [integral_const_mul,orthogonal,hi,sq]
    · exact fun j _ => cint (continuous_const.mul ((chi_cont i).mul (chi_cont j)))
  · exact fun i _ => cint (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((chi_cont i).mul (chi_cont j)))

end TruthMines.Results.Martin
