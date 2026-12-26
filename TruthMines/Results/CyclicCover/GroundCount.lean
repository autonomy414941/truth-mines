module

public import TruthMines.Results.CyclicCover.Counting
public import TruthMines.Results.CyclicCover.Zeros

/-! A union bound over the integral covers in nonsplit extensions. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Finset Module
open scoped Classical
noncomputable section

variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Fintype E] [Algebra F E] {s n L : ℕ}

def fullBlocks (A : Fin s → Finset (Fin L)) (i : Fin s) (v : Fin L) : Finset (Fin L) :=
  if v ∈ A i then univ else ∅

theorem full_cost (A : Fin s → Finset (Fin L)) :
    cost (fullBlocks A) = (∑ i, #(A i)) * L := by
  rw [cost,sum_mul]
  apply sum_congr rfl
  intro i _
  simp [fullBlocks, apply_ite card]

theorem ground_count (E : Type) [Field E] [Fintype E] [Algebra F E]
    (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = s*n)
    (hm : Nat.Coprime L (finrank F E)) :
    Fintype.card {x : Fin s → Input L → E //
      ∀ o, contract (extend E (tensor s n b)) x o = 0} ≤
      2^(s*L) * Fintype.card E ^ (s*L^2 - L^2) := by
  let C : Finset (Fin s → Finset (Fin L)) := {A | L ≤ ∑ i, #(A i)}
  let W : (Fin s → Finset (Fin L)) → Finset (Fin s → Input L → E) :=
    fun A => {x | fixedZero (fullBlocks A) x}
  have hw (A) (hA : A ∈ C) : #(W A) ≤ Fintype.card E ^ (s*L^2-L^2) := by
    have hc : L ≤ ∑ i, #(A i) := (mem_filter.mp hA).2
    unfold W
    rw [← Fintype.card_subtype, count_fixed, full_cost, sq L]
    exact Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left (Nat.mul_le_mul_right L hc) _)
  have hc : #C ≤ 2^(s*L) := by
    simpa [Fintype.card_finset,← pow_mul,Nat.mul_comm] using card_le_univ C
  rw [Fintype.card_subtype]
  refine le_trans (b := #(C.biUnion W)) (card_le_card ?_) ?_
  · intro x hx
    let A : Fin s → Finset (Fin L) := fun i => {v | ∀ j, x i (v,j) = 0}
    have he (e : Edge s n L) : ∃ i, e.val i ∈ A i := by
      simpa only [A, mem_filter, mem_univ, true_and] using
        cover_of_zero hL b hm x (mem_filter.mp hx).2 e
    refine mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,integral_cover hp A he⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i v j hj
    by_cases hv : v ∈ A i
    · exact (mem_filter.mp hv).2 j
    · simp [fullBlocks,hv] at hj
  · exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ hw).trans
      (Nat.mul_le_mul_right _ hc))

end
end TruthMines.Results.CyclicCover
