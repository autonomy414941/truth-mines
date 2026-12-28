module

public import TruthMines.Results.FanSubfieldObstruction.GlynnLift

/-!
# Eliminating the rows through one center in a Chowdhury kernel

For a face missing the center, its column equation determines the weighted
coordinate on the unique extension through the center. Summing these deleted
face equations at a codimension-two face gives a second boundary condition
entirely on the surviving coordinates. This works in every characteristic.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K] {m r : ℕ}

def away (a : Fin m) (S : Finset (Fin m)) := (univ \ S).erase a

def outsideBoundary (a : Fin m) (f : Finset (Fin m) → K) (S : Finset (Fin m)) : K :=
  ∑ i ∈ away a S, f (insert i S)

private theorem boundary_split (a : Fin m) {S : Finset (Fin m)} (ha : a ∉ S)
    (f : Finset (Fin m) → K) :
    (∑ i ∈ univ \ S, f (insert i S)) = outsideBoundary a f S + f (insert a S) :=
  (sum_erase_add _ _ (mem_sdiff.mpr ⟨mem_univ _,ha⟩)).symm

private theorem away_eq (a : Fin m) (S : Finset (Fin m)) : away a S = univ \ insert a S := by
  ext i
  simp [away]

/-- Deletion separates the equations on faces outside the center from the
second boundary of the punctured weights. The latter sums ordered extensions. -/
theorem boundary_iff_punctured (a : Fin m) (f : Finset (Fin m) → K) :
    (∀ S : Finset (Fin m), S.card = r → ∑ i ∈ univ \ S, f (insert i S) = 0) ↔
    (∀ S : Finset (Fin m), S.card = r → a ∉ S →
      f (insert a S) = -outsideBoundary a f S) ∧
    (∀ T : Finset (Fin m), T.card + 1 = r → a ∉ T →
      outsideBoundary a (outsideBoundary a f) T = 0) := by
  have core (h : ∀ S : Finset (Fin m), S.card = r → a ∉ S →
      f (insert a S) = -outsideBoundary a f S) (T : Finset (Fin m))
      (hc : T.card + 1 = r) (ha : a ∉ T) :
      (∑ i ∈ univ \ insert a T, f (insert i (insert a T))) =
        -outsideBoundary a (outsideBoundary a f) T := by
    rw [outsideBoundary, ← sum_neg_distrib, ← away_eq]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hia,hiT⟩ := mem_erase.mp hi
    rw [insert_comm, h _ (by rw [card_insert_of_notMem (mem_sdiff.mp hiT).2,hc])
      (by simp [hia.symm,ha])]
  constructor
  · intro h
    have off (S : Finset (Fin m)) (hc : S.card = r) (ha : a ∉ S) :
        f (insert a S) = -outsideBoundary a f S := by
      have he := h S hc
      rw [boundary_split a ha] at he
      linear_combination he
    refine ⟨off,fun T hc ha => ?_⟩
    have he := h (insert a T) (by rw [card_insert_of_notMem ha,hc])
    simpa [core off T hc ha] using he
  · rintro ⟨h,z⟩ S hc
    by_cases ha : a ∈ S
    · let T := S.erase a
      have he : insert a T = S := insert_erase ha
      have ht : T.card + 1 = r := by rw [← hc, ← he,card_insert_of_notMem (notMem_erase _ _)]
      rw [← he,core h T ht (notMem_erase _ _), z T ht (notMem_erase _ _),neg_zero]
    · rw [boundary_split a ha,h S hc ha, add_neg_cancel]

/-- Determinant columns automatically vanish on any face meeting their argument set. -/
theorem chowdhury_all_faces {v : Fin m → Fin (r+2) → K} {e : ℕ}
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v e y)
    (U : Finset (Fin m)) (hu : U.card = e) (S : Finset (Fin m)) (hs : S.card = r) :
    (∑ i ∈ univ \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) = 0 := by
  by_cases hd : Disjoint S U
  · exact hy S U hs hu hd
  · obtain ⟨u,hus,huU⟩ := not_disjoint_iff.mp hd
    apply sum_eq_zero
    intro i _
    rw [prod_eq_zero huU (detRow_of_mem v (mem_insert_of_mem hus)),mul_zero]

/-- Every genuine parent satisfies this second boundary solely on rows missing the center. -/
theorem chowdhury_punctured_second_boundary {v : Fin m → Fin (r+2) → K} {e : ℕ}
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v e y)
    (a : Fin m) (U : Finset (Fin m)) (hu : U.card = e)
    (T : Finset (Fin m)) (ht : T.card + 1 = r) (ha : a ∉ T) :
    outsideBoundary a (outsideBoundary a (fun C => y C * ∏ u ∈ U, detRow v u C)) T = 0 :=
  ((boundary_iff_punctured a _).mp (chowdhury_all_faces hy U hu)).2 T ht ha

private theorem outside_congr {a : Fin m} {f g : Finset (Fin m) → K}
    (h : ∀ C, a ∉ C → f C = g C) {S : Finset (Fin m)} (hs : a ∉ S) :
    outsideBoundary a f S = outsideBoundary a g S := by
  apply sum_congr rfl
  intro i hi
  exact h _ (by simp [(mem_erase.mp hi).1.symm,hs])

/-- Off-center weights extend to a parent kernel exactly when every determinant
column gives the same reconstructed center row and its punctured second
boundary vanishes. One nonzero pivot column per face suffices for division. -/
theorem exists_parent_iff_punctured_columns (v : Fin m → Fin (r+2) → K)
    (e : ℕ) (a : Fin m) (x : Finset (Fin m) → K) (pivot : Finset (Fin m) → Finset (Fin m))
    (hp : ∀ S : Finset (Fin m), S.card = r → a ∉ S → (pivot S).card = e ∧
      (∏ u ∈ pivot S, detRow v u (insert a S)) ≠ 0) :
    let D := fun (U C : Finset (Fin m)) => ∏ u ∈ U, detRow v u C
    let b := fun U => outsideBoundary a (fun C => x C * D U C)
    (∃ y, InChowdhuryLeftKernel v e y ∧ ∀ C, a ∉ C → y C = x C) ↔
      (∀ S : Finset (Fin m), S.card = r → a ∉ S → ∀ U : Finset (Fin m), U.card = e →
        b U S * D (pivot S) (insert a S) = b (pivot S) S * D U (insert a S)) ∧
      (∀ T : Finset (Fin m), T.card + 1 = r → a ∉ T → ∀ U : Finset (Fin m), U.card = e →
        outsideBoundary a (b U) T = 0) := by
  dsimp only
  let D := fun (U C : Finset (Fin m)) => ∏ u ∈ U, detRow v u C
  let b := fun U => outsideBoundary a (fun C => x C * D U C)
  have agree (y : Finset (Fin m) → K) (hy : ∀ C, a ∉ C → y C = x C)
      (U S : Finset (Fin m)) (hs : a ∉ S) :
      outsideBoundary a (fun C => y C * D U C) S = b U S :=
    outside_congr (fun C hC => by rw [hy C hC]) hs
  constructor
  · rintro ⟨y,hy,off⟩
    have recov (U : Finset (Fin m)) (hu : U.card = e) (S : Finset (Fin m))
        (hs : S.card = r) (ha : a ∉ S) :
        y (insert a S) * D U (insert a S) = -b U S :=
      (((boundary_iff_punctured a _).mp (chowdhury_all_faces hy U hu)).1 S hs ha).trans
        (congrArg Neg.neg (agree y off U S ha))
    constructor
    · intro S hs ha U hu
      change b U S * D (pivot S) _ = b (pivot S) S * D U _
      linear_combination D U (insert a S) * (-recov (pivot S) (hp S hs ha).1 S hs ha) +
        D (pivot S) (insert a S) * recov U hu S hs ha
    · intro T ht ha U hu
      change outsideBoundary a (b U) T = 0
      rw [← outside_congr (agree y off U) ha]
      exact chowdhury_punctured_second_boundary hy a U hu T ht ha
  · rintro ⟨compat,sec⟩
    let y (C : Finset (Fin m)) : K := if a ∈ C then
      -b (pivot (C.erase a)) (C.erase a) / D (pivot (C.erase a)) C else x C
    have off (C : Finset (Fin m)) (ha : a ∉ C) : y C = x C := ite_eq_right ha
    refine ⟨y,?_,off⟩
    intro S U hs hu _
    exact (boundary_iff_punctured a (fun C => y C * D U C)).mpr (by
      constructor
      · intro R hr ha
        rw [agree y off U R ha]
        simp only [y,mem_insert_self,ite_true,erase_insert ha]
        have eq := compat R hr ha U hu
        change b U R * D (pivot R) (insert a R) = b (pivot R) R * D U (insert a R) at eq
        have hn : D (pivot R) (insert a R) ≠ 0 := (hp R hr ha).2
        field_simp [hn]
        linear_combination eq
      · intro T ht ha
        rw [outside_congr (agree y off U) ha]
        exact sec T ht ha U hu) S hs

end TruthMines.FanSubfieldObstruction
