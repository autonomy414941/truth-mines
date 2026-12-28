module

public import TruthMines.Results.MetricVoting.ThreeTypes.ThreeLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The nine leader positions and the three lower bounds for every tail name -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Witness

open Finset Mesh
open scoped Classical

variable {J : Type} [Fintype J] {a b c k g D r x y z v ε : ℝ}
  (s : Layout a b c k g D r) (p : Lottery J) (t : J → Site a b c k g D)

include s

theorem heads (x y z v : ℝ) :
    let w := weights p x y z v
    tally w (first t) (.inl 0) = 0 ∧
    tally w (first t) (.inl 1) = x+z+v ∧
    tally w (first t) (.inl 2) = x+v ∧
    tally w (middle t) (.inl 0) = y+z+v ∧
    tally w (middle t) (.inl 1) = 0 ∧
    tally w (middle t) (.inl 2) = y+v*(∑ i, p.prob i * mark (t i).early) ∧
    tally w (last t) (.inl 0) = y+z+v ∧
    tally w (last t) (.inl 1) = z+v ∧
    tally w (last t) (.inl 2) = 0 := by
  let f (i : J) := first t (.inr i)
  let h (i : J) := middle t (.inr i)
  let l (i : J) := last t (.inr i)
  have cond (i : J) : ¬ f i < -1 ∧ f i < 3 ∧ f i < 2 ∧ h i < 4 ∧ ¬ h i < -1 ∧
      (h i < 1.5 ↔ (t i).early) ∧ l i < 3 ∧ l i < 2 ∧ ¬ l i < -1 := by
    obtain ⟨lx,ux,ly,uy,he,_,lz,uz⟩ := positions s t i
    unfold f h l
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,he,by linarith,
      by linarith,by linarith⟩
  have ea (i : I) : first t (.inl i) = ![-1,3,2] i := rfl
  have ec (i : I) : last t (.inl i) = ![3,2,-1] i := rfl
  have eb (i : I) : middle t (.inl i) = ![4,-1,1.5] i := rfl
  unfold f h l at cond
  have ee (j : J) : middle t (.inr j) < 3/2 ↔ (t j).early := by
    rw [show (3:ℝ)/2=1.5 by norm_num]
    exact (cond j).2.2.2.2.2.1
  dsimp only
  norm_num [parts,ea,eb,ec,mark,cond,ee,p.total]

theorem tails (hv : 0 ≤ v) (x y z : ℝ) (j : J) :
    let w := weights p x y z v
    x + v * earlier p (fun i => (t i).x) j ≤ tally w (first t) (.inr j) ∧
    y + z * mark (¬ (t j).early) + v * earlier p (fun i => (t i).y) j ≤
      tally w (middle t) (.inr j) ∧
    z + v * earlier p (fun i => (t i).z) j ≤ tally w (last t) (.inr j) := by
  obtain ⟨lx,ux,ly,uy,_,he,lz,uz⟩ := positions s t j
  have f₁ : -1 < first t (.inr j) := by linarith
  have f₂ : ¬ 3 < first t (.inr j) := by linarith
  have f₃ : ¬ 2 < first t (.inr j) := by linarith
  have h₁ : ¬ 4 < middle t (.inr j) := by linarith
  have h₂ : -1 < middle t (.inr j) := by linarith
  have l₁ : ¬ 3 < last t (.inr j) := by linarith
  have l₂ : ¬ 2 < last t (.inr j) := by linarith
  have l₃ : -1 < last t (.inr j) := by linarith
  have mid : earlier p (fun i => (t i).y) j ≤
      ∑ i, p.prob i * mark (middle t (.inr i) < middle t (.inr j)) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mark_mono (y_lt t)) (p.nonneg i)
  dsimp only
  rw [parts,parts,parts]
  change x + _ ≤ x * mark (-1 < first t (.inr j)) + y * mark (3 < first t (.inr j)) +
      z * mark (2 < first t (.inr j)) + _ ∧
    _ ≤ x * mark (4 < middle t (.inr j)) + y * mark (-1 < middle t (.inr j)) +
      z * mark (1.5 < middle t (.inr j)) + _ ∧
    _ ≤ x * mark (3 < last t (.inr j)) + y * mark (2 < last t (.inr j)) +
      z * mark (-1 < last t (.inr j)) + _
  simp only [f₁,f₂,f₃,h₁,h₂,he,l₁,l₂,l₃,
    show mark True = 1 by simp [mark],show mark False = 0 by simp [mark],mul_one,mul_zero,
    add_zero,zero_add]
  exact ⟨le_rfl,add_le_add_right (mul_le_mul_of_nonneg_left mid hv) _,le_rfl⟩

end TruthMines.MetricVoting.ThreeTypes.Witness
