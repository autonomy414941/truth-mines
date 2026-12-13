import TruthMines.SquarefulTriples.CommonPairs

/-!
# Monochromatic rectangles

Use sixteen colours for a residue modulo four and a pair of signs.
Two applications of the common-neighbour estimate give many rectangles
regardless of the distribution of these colours.
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

abbrev Colour := ZMod 4 × Bool × Bool

variable (c : ℕ → ℕ → Colour) (P Q : Finset ℕ)

lemma most_frequent :
    ∃ j, (1:ℝ)/16 * #P * #Q ≤ edges Q P (fun q p => c p q = j) := by
  classical
  have he : ∑ j : Colour, edges Q P (fun q p => c p q = j) = (#Q : ℝ) * #P := by
    simp_rw [edges_card,← sum_boole]
    rw [sum_comm]
    trans ∑ _ ∈ Q ×ˢ P, (1:ℝ)
    · refine sum_congr rfl fun y _ => ?_
      rw [sum_eq_single_of_mem (c y.2 y.1) (mem_univ _)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
    simp
  by_contra! h
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α := Colour)) (fun j _ => h j)
  rw [he,sum_const,card_univ,nsmul_eq_mul] at ht
  have hc : Fintype.card Colour = 16 := by simp [Colour,ZMod.card]
  rw [hc] at ht
  norm_num at ht
  linarith

abbrev Box := (ℕ × ℕ) × (ℕ × ℕ)

def Mono (j : Colour) (b : Box) : Prop :=
  (c b.1.1 b.2.1 = j ∧ c b.1.2 b.2.1 = j) ∧ (c b.1.1 b.2.2 = j ∧ c b.1.2 b.2.2 = j)

open scoped Classical in
def boxes (j : Colour) := ((pairs P) ×ˢ (pairs Q)).filter (Mono c j)

lemma mem_boxes {j : Colour} {b : Box} :
    b ∈ boxes c P Q j ↔ (b.1 ∈ pairs P ∧ b.2 ∈ pairs Q) ∧ Mono c j b := by
  classical
  simp [boxes]

lemma many_boxes (hp : 512 ≤ (#P : ℝ)) (hq : 2097152 ≤ (#Q : ℝ)) :
    ∃ j, (#P : ℝ)^2 * (#Q : ℝ)^2 / 4194304 ≤ (#(boxes c P Q j) : ℝ) := by
  classical
  obtain ⟨j,hj⟩ := most_frequent c P Q
  refine ⟨j,?_⟩
  have h₁ := common_pairs Q P (fun q p => c p q = j)
    (by linarith : 0 < (#Q:ℝ)) le_rfl (by norm_num : (0:ℝ) < 1/16) (by linarith) hj
  let R (p : ℕ × ℕ) (q : ℕ) := c p.1 q = j ∧ c p.2 q = j
  have hm : (#(pairs P) : ℝ) ≤ (#P:ℝ)^2 := by
    unfold pairs
    rw [sq,← Nat.cast_mul,← card_product]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have he : (1:ℝ)/1024 * #Q * (#P:ℝ)^2 ≤ edges (pairs P) Q R := by
    exact le_trans (by apply le_of_eq; ring) h₁
  have ht := common_pairs (pairs P) Q R (by exact pow_pos (by linarith : (0:ℝ) < #P) 2)
    hm (by norm_num : (0:ℝ) < 1/1024) (by linarith) he
  rw [edges_flip,edges_card] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · ring
  · congr 2

end SquarefulTriples.Rectangles
