module

public import TruthMines.Results.PowerTwists.Exponents

/-!
# Height, volume and label size of a box
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace PowerTwists

open RationalTwists

variable {m : ℕ}

lemma pow_grade {R : Type} [CommMonoid R] (a : R) (c t : Fin m → ℕ) :
    a ^ grade c t = ∏ i, (a ^ t i) ^ c i := by
  rw [grade,← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i _ => by rw [mul_comm,pow_mul]

def sides (t : Fin m → ℕ) : Option (Fin m) → ℕ
  | none => grade place t
  | some i => t i

lemma sides_pos (hm : 0 < m) {t : Fin m → ℕ} (ht : ∀ i, 0 < t i) :
    ∀ i, 0 < sides t i := by
  rintro (_|i)
  · let i : Fin m := ⟨0,hm⟩
    exact (Nat.mul_pos (place_pos i) (ht i)).trans_le
      (single_le_sum (f := fun i => place i * t i) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact ht i

lemma sum_sides (t : Fin m → ℕ) : ∑ i, sides t i = grade weight t := by
  rw [Fintype.sum_option]
  simp only [sides,grade,weight,add_mul,one_mul,sum_add_distrib]

lemma grade_expense (r : ℕ) (t : Fin m → ℕ) :
    grade (expense r) t = grade place t * r + grade (padding r) t := by
  simp only [grade,expense,add_mul,sum_add_distrib,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

def heightIndex (u : Option (Fin m) → ℕ) := u none + grade place (u ∘ some)

lemma grade_cost (r : ℕ) (u : Option (Fin m) → ℕ) :
    grade (cost r) u = heightIndex u * r + grade (padding r) (u ∘ some) := by
  rw [grade,Fintype.sum_option]
  change r * u none + grade (expense r) (u ∘ some) = _
  rw [grade_expense,heightIndex]
  ring

lemma grade_gain (u : Option (Fin m) → ℕ) :
    grade gain u = heightIndex u + ∑ i, u (some i) := by
  rw [grade,Fintype.sum_option]
  change 1 * u none + grade weight (u ∘ some) = _
  rw [one_mul,← sum_sides,Fintype.sum_option,heightIndex,add_assoc]
  rfl

end PowerTwists
