import TruthMines.PowerTwists.Denominator

/-!
# Competing dyadic scales

Each scale has an integer cost and a weight. The optimum exponent
is the largest weight-to-cost ratio. The number of independent
choices on the maximizing face gives the logarithmic exponent.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {ι : Type} [Fintype ι]

def grade (w t : ι → ℕ) := ∑ i, w i * t i

def maxima (c w : ι → ℕ) (α : ℝ) :=
  univ.filter (fun i => (w i:ℝ) = α * c i)

lemma mem_maxima {c w : ι → ℕ} {α : ℝ} {i : ι} :
    i ∈ maxima c w α ↔ (w i:ℝ) = α * c i := by simp [maxima]

structure Optimum (c w : ι → ℕ) (α : ℝ) : Prop where
  positive : 0 < α
  cost : ∀ i, 0 < c i
  bound : ∀ i, (w i:ℝ) ≤ α * c i
  attained : (maxima c w α).Nonempty

variable {m r : ℕ}

def expense (r : ℕ) (i : Fin m) := r * place i + padding r i

def weight (i : Fin m) := place i + 1

/-- The power of D in the twist count. -/
def exponent (m r : ℕ) : ℝ :=
  if h : 0 < m then
    univ.sup' (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,h⟩,mem_univ _⟩)
      (fun i => (weight i:ℝ) / expense r i)
  else 0

/-- The power of log D in the twist count. -/
def logarithms (m r : ℕ) :=
  #(maxima (expense r : Fin m → ℕ) weight (exponent m r)) - 1

lemma expense_pos (hr : 0 < r) (i : Fin m) : 0 < expense r i :=
  Nat.add_pos_left (Nat.mul_pos hr (place_pos _)) _

theorem optimum (hm : 0 < m) (hr : 0 < r) :
    Optimum (expense r : Fin m → ℕ) weight (exponent m r) := by
  let v (i : Fin m) := (weight i : ℝ) / expense r i
  have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have he : exponent m r = univ.sup' hn v := dite_eq_left hm
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_sup' hn v
  have hl (i : Fin m) : 0 < (expense r i:ℝ) := Nat.cast_pos.mpr (expense_pos hr _)
  have he' : exponent m r = (weight j:ℝ) / expense r j := he.trans hj'
  refine ⟨?_,expense_pos hr,?_,j,mem_maxima.mpr ((eq_div_iff (hl j).ne').mp he').symm⟩
  · rw [he']
    exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hl _)
  intro i
  rw [← div_le_iff₀ (hl i),he]
  exact le_sup' v (mem_univ _)

theorem slack (hm : 0 < m) (hr : 0 < r) : 1 < exponent m r * r := by
  let i : Fin m := ⟨m-1,by omega⟩
  have hi : place i = m := Nat.sub_add_cancel hm
  have hp : padding r i = 0 := by simp [padding,hi]
  have h := (optimum hm hr).bound i
  simp only [expense,weight,hi,hp,add_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg (α := ℝ) m)
  linarith only [h]

end PowerTwists
