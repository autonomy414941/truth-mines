module

public import TruthMines.Core.Automata.PermutationWords.Placement.Partition

/-!
# A uniform mean for the initial costs

For a target S we count the points of each part that miss S.
Transitivity gives the exact mean on each orbit, and disjointness
of the parts makes the initial total the number of misses.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Core.Automata.PermutationWords.Placement

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {s t : Finset (Finset Q)} {F : Finset Q} {M L r : ℕ}

lemma incidence_misses (G : Permutes A) (hc : A.IsStronglyConnected) (I S : Finset Q) :
    Fintype.card Q * (∑ V ∈ orbit A I, #(V \ S)) =
      #(orbit A I) * #I * (Fintype.card Q - #S) := by
  let T := univ \ S
  have he (V : Finset Q) : #(V \ S) = ∑ x ∈ T, if x ∈ V then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    simp [T,and_comm]
  have hu : #T = Fintype.card Q - #S := by
    rw [show T = univ \ S from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  simp_rw [← card_filter,← G.incidence hc I]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hu,mul_comm]

def missCost (t : Finset (Finset Q)) (S : Finset Q) (C : ℕ) : Table Q :=
  fun I V => if I ∈ t then (C:ℚ) * #(V \ S) else 0

def credit (t : Finset (Finset Q)) (S : Finset Q) (C : ℕ) (I : Finset Q) : ℚ :=
  if I ∈ t then (C:ℚ) * #I * ((Fintype.card Q - #S : ℕ):ℚ) / Fintype.card Q else 0

lemma credit_nonneg (t : Finset (Finset Q)) (S : Finset Q) (C : ℕ) (I) :
    0 ≤ credit t S C I := by
  unfold credit
  split <;> positivity

namespace Groups

variable (H : Groups A F t s M L)
include H

lemma credit_sum (S : Finset Q) (C : ℕ) :
    ∑ I ∈ s, credit t S C I =
      (C:ℚ) * #F * ((Fintype.card Q - #S : ℕ):ℚ) / Fintype.card Q := by
  have hc : ∑ I ∈ t, #I = #F := (card_biUnion H.disjoint).symm.trans (congrArg card H.cover)
  have he : s.filter (fun I => I ∈ t) = t := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr H.sub]
  simp only [credit,← sum_filter,he,div_eq_mul_inv,← sum_mul,← mul_sum,← Nat.cast_sum,hc]

lemma total_misses (G : Permutes A) (S : Finset Q) (C : ℕ) (w : List α) :
    total A s (missCost t S C) w = (C:ℚ) * #(A.image F w \ S) := by
  let f := fun I => A.image I w \ S
  have hdis : (t : Set (Finset Q)).PairwiseDisjoint f := by
    intro I hi J hj hne
    refine disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := A.mem_image.mp (mem_sdiff.mp hx).1
    obtain ⟨z,hz,hzy⟩ := A.mem_image.mp (mem_sdiff.mp hx').1
    exact disjoint_left.mp (H.disjoint hi hj hne) hy (by rwa [← show z = y from G w hzy])
  have he : t.biUnion f = A.image F w \ S := by
    ext x
    rw [mem_biUnion,mem_sdiff,A.mem_image,← H.cover]
    simp only [f,mem_sdiff,A.mem_image,mem_biUnion,id_eq]
    constructor
    · rintro ⟨I,hi,⟨y,hy,hx⟩,hs⟩
      exact ⟨⟨y,⟨I,hi,hy⟩,hx⟩,hs⟩
    rintro ⟨⟨y,⟨I,hi,hy⟩,hx⟩,hs⟩
    exact ⟨I,hi,⟨y,hy,hx⟩,hs⟩
  have hv : s.filter (fun I => I ∈ t) = t := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr H.sub]
  rw [← he,card_biUnion hdis]
  simp only [total,missCost,← sum_filter,hv,f,Nat.cast_sum,mul_sum]

lemma initial_costs [Nonempty Q] (G : Permutes A) (hc : A.IsStronglyConnected)
    (S : Finset Q) (C : ℕ) (hr : #F ≤ r) :
    Costs A s (missCost t S C) (credit t S C) (C*r) ((C*r)*M) L := by
  have hbound (I) (hi : I ∈ s) (V) (hv : V ∈ orbit A I) :
      0 ≤ missCost t S C I V ∧ missCost t S C I V ≤ (↑(C*r:ℕ):ℚ) := by
    have hl := ((card_le_card (sdiff_subset (s := V) (t := S))).trans (G.size hv).le).trans
      ((card_le_card (mem_powerset.mp (H.within hi))).trans hr)
    unfold missCost
    split
    · exact ⟨by positivity,by exact_mod_cast Nat.mul_le_mul_left C hl⟩
    exact ⟨le_rfl,by positivity⟩
  refine ⟨hbound,?_,?_⟩
  · intro I hi
    by_cases hI : I ∈ t
    · have h := sum_le_sum (s := orbit A I) (fun V hv => (hbound I hi V hv).2)
      rw [sum_const,nsmul_eq_mul] at h
      exact h.trans (by exact_mod_cast (Nat.mul_le_mul_right (C*r) (H.small I hI)).trans (le_of_eq (mul_comm ..)))
    simp [missCost,hI]
    positivity
  intro I _ _
  by_cases hI : I ∈ t
  · simp only [missCost,credit,ite_eq_left hI,← mul_sum,← Nat.cast_sum,← mul_div_assoc]
    have hn : (0:ℚ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
    rw [le_div_iff₀ hn]
    have he := incidence_misses G hc I S
    exact_mod_cast (le_of_eq (show C*(∑ V ∈ orbit A I, #(V \ S))*Fintype.card Q =
      #(orbit A I)*(C*#I*(Fintype.card Q - #S)) by
        rw [mul_comm _ (Fintype.card Q),mul_left_comm,he]
        ring))
  simp [missCost,credit,hI]

end Groups
end TruthMines.Core.Automata.PermutationWords.Placement
