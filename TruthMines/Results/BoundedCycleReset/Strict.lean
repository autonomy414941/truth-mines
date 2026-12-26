module

public import TruthMines.Results.BoundedCycleReset.Averages

/-!
# Strict improvement of the stationary score

If no block increases the score, equality holds for all basis
words in the mean, then for every short word in the mean, and
finally for every short word at the zero rotation. This contradicts
the short-variation principle applied to a weighted row.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Results.TwoCycleReset

namespace TruthMines.Results.BoundedCycleReset

variable {Q α ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] {A : Automaton Q α}
    {c : α} {X : ι → Finset Q} {U : Finset (List ℕ)} {m B : ℕ} {u : Fin m → List α}
    {p : ι → ℚ}

def weights (X : ι → Finset Q) (p : ι → ℚ) (x : Q) :=
  ∑ i, if x ∈ X i then p i * Fintype.card Q / #(X i) else 0

lemma weights_sum (X : ι → Finset Q) (p : ι → ℚ) (F : Finset Q) :
    ∑ x ∈ F, weights X p x = test p (scaled X (counts X F)) := by
  unfold weights test
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,inter_comm F]
  unfold scaled counts
  ring

lemma Decomposition.less (H : Decomposition A c X) (hp : ∀ i, 0 < p i)
    {F : Finset Q} (hx : ∃ i, scaled X (counts X F) i < Fintype.card Q) :
    test p (scaled X (counts X F)) < ∑ x, weights X p x := by
  have he (i) : scaled X (counts X univ) i = Fintype.card Q := by
    have hi : (0:ℚ) < #(X i) := by exact_mod_cast H.length_pos i
    simp only [scaled,counts,inter_univ]
    field_simp
  rw [weights_sum]
  obtain ⟨j,hj⟩ := hx
  refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i).le)
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left ?_ (hp j)⟩
  · rw [he]
    exact (H.scaled_bounds F i).2
  rwa [he]

namespace Grid

variable (G : Grid A c X U) (H : Decomposition A c X) (S : Spanning A c X u)
    (hm : 0 < m)
include G

lemma card : (0:ℚ) < #U := by
  obtain ⟨t,ht,_⟩ := G.zero
  exact_mod_cast card_pos.mpr (show U.Nonempty from ⟨t,ht⟩)

include H

lemma ceiling (F : Finset Q) (v : ι → ℚ) (b : ℚ)
    (h : ∀ z : List α, z.length ≤ width Q ι →
      test v (scaled X (counts X (A.preimage F z))) ≤ b)
    (w : List α) (hw : w.length ≤ Fintype.card Q) :
    test v (mean (row A c X w) (scaled X (counts X F))) ≤ b := by
  have he := sum_le_sum (s := U) (fun t ht => h _ (G.short hw ht))
  rw [G.test_sum H,sum_const,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he G.card

include S hm

lemma average (F : Finset Q) (v : ι → ℚ) (b : ℚ)
    (h : ∀ z : List α, z.length ≤ width Q ι →
      test v (scaled X (counts X (A.preimage F z))) ≤ b) :
    test v (mean (trans A c X u) (scaled X (counts X F))) ≤ b := by
  have he := sum_le_sum (s := univ) (fun i _ => G.ceiling H F v b h _ (S.short i))
  rw [basis_sum A c X u hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact le_of_mul_le_mul_left he (by positivity)

lemma improve (C : Chain (trans A c X u) p B) (hs : A.IsSynchronizing)
    (F : Finset Q) (hp : 0 < test p (scaled X (counts X F)))
    (hx : ∃ i, scaled X (counts X F) i < Fintype.card Q) :
    ∃ z : List α, z.length ≤ width Q ι ∧
      test p (scaled X (counts X F)) < test p (scaled X (counts X (A.preimage F z))) := by
  by_contra! h
  let d := scaled X (counts X F)
  have he (i) (_ : i ∈ (univ : Finset (Fin m))) :
      test p (mean (row A c X (u i)) d) ≤ test p d := G.ceiling H F p _ h _ (S.short i)
  have heq : ∀ i, test p (mean (row A c X (u i)) d) = test p d := by
    have hu := basis_sum A c X u hm p d
    rw [C.stationary] at hu
    exact fun i => (sum_eq_sum_iff_of_le he).mp
      (by rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]) i (mem_univ _)
  apply weighted_variation (F := A.preimage F (List.replicate (Fintype.card Q) c))
    hs (weights X p) hp (H.less C.prob hx)
  intro w hw
  obtain ⟨t,ht,ht'⟩ := G.zero
  have hv := G.test_sum H w F p
  rw [S.equal H p d heq w hw] at hv
  have hu := (sum_eq_sum_iff_of_le
    (s := U) (fun r hr => h _ (G.short hw hr))).mp
      (by rwa [sum_const,nsmul_eq_mul]) t ht
  rw [weights_sum]
  simpa only [segment,ht',Nat.add_zero,Automaton.preimage_append] using hu

end Grid
end TruthMines.Results.BoundedCycleReset
