module

public import TruthMines.StrictCircle.Separation
public import TruthMines.GraphCompleteness.Incomplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A negative answer to Problem 7.1 of de Boer, Buys and Zuiddam,
arXiv:2404.16763. The increasing ratios (5n+2)/(2n+1) tend to 5/2
while a single finite graph spectral point witnesses a uniform gap
in asymptotic spectrum distance. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.FractionalSpectrum TruthMines.GraphSpectrum TruthMines.GraphCompleteness Filter Topology
namespace TruthMines.StrictCircle

def parameters (n : ℕ) := (↑(5*n+2 : ℕ) : ℝ) / ↑(2*n+1 : ℕ)

theorem increasing : StrictMono parameters := by
  intro i j h
  have p : (i : ℝ) < j := by exact_mod_cast h
  unfold parameters
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem approach : Tendsto parameters atTop (𝓝 (5/2 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => 2 * (2*(n:ℝ)+1)) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have p := (tendsto_const_nhds (x := (5/2:ℝ))).sub ((tendsto_const_nhds (x := (1:ℝ))).div_atTop h)
  rw [sub_zero] at p
  apply p.congr
  intro n
  unfold parameters
  push_cast
  field_simp
  ring

/-- Left continuity fails even for strictly increasing parameters
and a fixed witness in the spectrum. Distance here is the supremum
over the infinite graph spectrum, which extends every finite point. -/
theorem problem_7_1 :
    (∀ n : ℕ, 2 ≤ parameters n ∧ parameters n < 5/2) ∧ StrictMono parameters ∧
    Tendsto parameters atTop (𝓝 (5/2 : ℝ)) ∧
    ∃ (F : Graph → ℝ) (ε : ℝ), Spectral Graph.Small F ∧ 0 < ε ∧
      ∀ n : ℕ, ε ≤ F (fraction 5 2) - F (fraction (5*n+2) (2*n+1)) ∧
        ε ≤ distance (fraction (5*n+2) (2*n+1)) (fraction 5 2) := by
  obtain ⟨F,ε,hF,hε,h⟩ := common_point
  refine ⟨?_,increasing,approach,F,ε,hF,hε,?_⟩
  · intro n
    unfold parameters
    push_cast
    rw [le_div_iff₀ (by positivity),div_lt_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  intro n
  have b := h (5*n+2) (2*n+1) (by omega) (by omega)
  have a := gap_le (small_fraction (5*n+2) (2*n+1)).eligible (small_fraction 5 2).eligible
    hF.upper_spectral
  rw [hF.upper_eq (small_fraction _ _),hF.upper_eq (small_fraction _ _),abs_sub_comm] at a
  exact ⟨by linarith,le_trans (by linarith) ((le_abs_self _).trans a)⟩

end TruthMines.StrictCircle
