module

public import TruthMines.Results.PartitionSubrank.Center

/-! Every surviving product is a partition summand. In a surviving
column all labels not assigned to the scalar factor must be present. -/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank
open scoped Classical

namespace TruthMines.Results.PartitionSubrank.Pattern
noncomputable section

variable {J A K ι ο : Type} [Field K] {n : ℕ} (L : Pattern n J A) [Fintype J]

def terms (u : J) : Finset (J × Finset (Fin n)) :=
  univ.filter fun p => p.1 ≠ u ∧ ∀ i ∉ p.2, L.row u i ∈ Set.range (L.row p.1)

theorem mem_terms (u : J) (p : J × Finset (Fin n)) :
    p ∈ L.terms u ↔ p.1 ≠ u ∧ ∀ i ∉ p.2, L.row u i ∈ Set.range (L.row p.1) := by
  simp [terms]

variable [Fintype ι]

private def term (T : Tensor n ι ο K) (u : J) (b : A × ι → K)
    (R : J → MvPolynomial (A × ι) K) (p : J × Finset (Fin n)) (x : Fin n → ι) (o : ο) :=
  eval b (diff (L.dirs u x) (inside univ.toList p.2) (R p.1)) *
  eval b (diff (L.dirs u x) (outside univ.toList p.2) (L.column T p.1 o))

private theorem sum_terms (T : Tensor n ι ο K) (u : J) (b : A × ι → K)
    (R : J → MvPolynomial (A × ι) K)
    (hu : ∀ (x : Fin n → A × ι) (l : List (Fin n)), l.length ≤ n →
      eval b (diff x l (R u)) = 0)
    (h : ∀ x o, T x o = ∑ j, eval b (diff (L.dirs u x) univ.toList
      (R j * L.column T j o))) (x : Fin n → ι) (o : ο) :
    T x o = ∑ p ∈ L.terms u, L.term T u b R p x o := by
  rw [h, sum_subset (subset_univ (L.terms u)) (s₂ := univ) (f := fun p => L.term T u b R p x o)
    (by
      intro p _ hp
      rw [mem_terms] at hp
      by_cases hj : p.1 = u
      · unfold term
        have hl : (inside univ.toList p.2).length ≤ n := by
          simpa [inside] using List.length_filter_le (fun i => decide (i ∈ p.2))
            (univ : Finset (Fin n)).toList
        rw [hj,hu _ _ hl,zero_mul]
      push Not at hp
      obtain ⟨i,hi,hi'⟩ := hp hj
      unfold term
      rw [missing (i := i) (x := L.dirs u x) (l := outside univ.toList p.2)
          (by simp [outside,hi]) (L.absent T p.1 _ _ o hi'),map_zero,mul_zero])]
  rw [Fintype.sum_prod_type]
  simp only [product,map_sum,map_mul,term]

theorem deficiency [Infinite K] (hn : 0 < n) (T : Tensor n ι ο K)
    (Q : MvPolynomial (A × ι) K) (hQ : Q ≠ 0)
    (h : ∀ b, eval b Q ≠ 0 → ¬ LinearIndependent K
      (fun j => contract T (fun i a => b (L.row j i,a)))) :
    ∃ u, rank T ≤ (L.terms u).card := by
  have hh (b : A × ι → K) (hb : eval b Q ≠ 0) : ¬ LinearIndependent K
      (fun j o => eval b (L.column T j o)) := by
    intro hi
    have he : (fun j o => eval b (L.column T j o)) =
        fun j => contract T (fun i a => b (L.row j i,a)) := funext fun j => L.eval_column T j b
    rw [he] at hi
    exact h b hb hi
  obtain ⟨c,u,hc,he⟩ := relation (L.column T) Q hQ hh
  refine ⟨u,?_⟩
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let P : Empty → Piece n ι ο K := Empty.elim
    have hz : Represents P T := fun x => isEmptyElim (x ⟨0,hn⟩)
    exact (rank_le hz).trans (by simp)
  | inr hι =>
    obtain ⟨b,D,hD,hu⟩ := center_relation c u hc n
    let R j := C (eval b (D * c j)) - D * c j
    have hr (j) : eval b (R j) = 0 := by simp [R]
    have hs := L.sum_terms T u b R hu (L.center_sum T c he b D u hD)
    have piece (p : J × Finset (Fin n)) :
        ∃ P : Piece n ι ο K, ∀ x o, P.entry x o = L.term T u b R p x o := by
      exact split_derivatives hn (L.key u) b _ (L.column T p.1) (hr p.1)
        (inside univ.toList p.2) (outside univ.toList p.2)
        (by simp [inside,outside])
    choose P hP using piece
    have rep : Represents (fun p : ↥(L.terms u) => P p.val) T := by
      intro x o
      rw [hs]
      simp only [hP]
      exact sum_subtype (L.terms u) (fun _ => Iff.rfl) _
    simpa using rank_le rep

end
end TruthMines.Results.PartitionSubrank.Pattern
