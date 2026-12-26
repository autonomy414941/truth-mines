module

public import TruthMines.Results.AlphabetReduction.MeanOn
public import TruthMines.Results.AlphabetReduction.EntropyBudget
public import TruthMines.Results.AlphabetReduction.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Locating an inexpensive disputed bit for both physical Hamiltonians. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B Q E R D T : Type}
  [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype T]

variable {n N : ℕ}

/-- Follow a lower-entropy child unless the desired bit has been found. -/
private theorem find_drop (F : Finset (Word N) → ℝ) (hn : 0 < n) (hm : n ≤ N)
    (L : ℝ) (h : ∀ p, F univ - F (fibre p n) ≤ L) :
    ∃ (p : Word N) (i : Fin N), i.val < n ∧
      2 * F (fibre p i.val) - F (branch p i false) - F (branch p i true) ≤
        2 * (L / n) := by
  by_contra! hbad
  have hpath (k : ℕ) (hk : k ≤ n) :
      ∃ p, F (fibre p k) ≤ F univ - k * (L / n) ∧
        (0 < k → F (fibre p k) < F univ - k * (L / n)) := by
    induction k with
    | zero => exact ⟨fun _ => false, by simp [fibre_zero]⟩
    | succ k ih =>
      obtain ⟨p, hp, _⟩ := ih (by omega)
      let i : Fin N := ⟨k,by omega⟩
      have ht := hbad p i hk
      change 2 * (L / n) < 2 * F (fibre p k) - _ - _ at ht
      have hstep : ∃ c, F (branch p i c) < F univ - (↑(k+1) : ℝ) * (L / n) := by
        push_cast
        by_contra! hno
        linarith only [ht, hp, hno false, hno true]
      obtain ⟨c,hc⟩ := hstep
      rw [branch_step] at hc
      exact ⟨_,hc.le,fun _ => hc⟩
  obtain ⟨p,_,hp⟩ := hpath n le_rfl
  have hx := hp hn
  rw [mul_comm (n:ℝ), div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)] at hx
  linarith [h p]

namespace Tester

variable (H : Tester A B Q E T) (C : Code (Word N) A R)

def entropy (s : Finset (Word N)) : ℝ :=
  H.weight.mean fun i => (mix (H.view C i).out s).vonNeumannEntropy

def info (p : Word N) (i : Fin N) (c : Bool) : ℝ :=
  H.weight.mean fun j =>
    cost (mix (H.view C j).out (branch p i c)) (mix (H.view C j).out (fibre p i.val))

theorem view_budget [Nonempty Q] (p : Word N) (k : ℕ) :
    H.entropy C univ - H.entropy C (fibre p k) ≤ 2 * Real.log (Fintype.card Q) := by
  unfold entropy
  rw [← Law.sub]
  apply Law.mean_le
  intro i _
  apply budget
  apply DensityMatrix.ext
  rw [mix_marginal _ _ univ_nonempty (Code.marginal (H.view C i)),
    mix_marginal _ _ (fibre_nonempty p k) (Code.marginal (H.view C i))]

theorem info_sum (p : Word N) (i : Fin N) :
    H.info C p i false + H.info C p i true =
      2 * H.entropy C (fibre p i.val) - H.entropy C (branch p i false) -
        H.entropy C (branch p i true) := by
  unfold info entropy
  rw [← Law.add, ← Law.mul, ← Law.sub, ← Law.sub]
  apply Law.congr
  intro j _
  exact sum_cost (fun c => mix (H.view C j).out (branch p i c)) _
    (mix_branch (H.view C j).out p i)

end Tester

/-- A common query (orientation a) with a small price to pay for going
from the two specified children to their common parent. -/
theorem cheap_query [Nonempty Q] (H : Bool → Tester A B Q E T)
    (C : Code (Word N) A R) (hn : 0 < n) (hm : n ≤ N) :
    ∃ (p : Word N) (i : Fin N) (a : Bool), i.val < n ∧
      (∑ b, (H b).info C p i (xor a b)) / 2 ≤ 2 * Real.log (Fintype.card Q) / n := by
  let F := fun S => ((H false).entropy C S + (H true).entropy C S) / 2
  obtain ⟨p,i,hi,h⟩ := find_drop F hn hm (2 * Real.log (Fintype.card Q)) (fun p => by
    dsimp [F]
    linarith only [(H false).view_budget C p n, (H true).view_budget C p n])
  refine ⟨p,i,?_⟩
  dsimp only [F] at h
  by_contra! he
  have h0 := he false hi
  have h1 := he true hi
  simp only [Fintype.sum_bool, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] at h0 h1
  linarith only [h,h0,h1,(H false).info_sum C p i,(H true).info_sum C p i]

end TruthMines.Results.AlphabetReduction
