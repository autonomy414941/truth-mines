module

public import TruthMines.Results.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# Completing a mixed height vector

On each face away from the center the mixed equations impose two of the
three binary moments. The squared pivot determines the missing row uniquely.
The remaining obstruction consists of the three moments on each face through
the center. In particular these forms can be evaluated without computing a
kernel of the parent matrix.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity
variable {K : Type*} [Field K] {m r : ℕ}

noncomputable def undoWeight (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (x : Finset (Fin m) → K) (C : Finset (Fin m)) := x C / detRow v a C ^ 2

noncomputable def deletedRow (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (p : Finset (Fin m) → Fin m) (x : Finset (Fin m) → K) (S : Finset (Fin m)) :=
  -outsideBoundary a (fun C => undoWeight v a x C * detRow v (p S) C ^ 2) S /
    detRow v (p S) (insert a S) ^ 2

/-- Unique candidate parent on the row layer, expressed in the mixed coordinates. -/
noncomputable def heightCompletion (v : Fin m → Fin (r+2) → K) (a : Fin m)
    (p : Finset (Fin m) → Fin m) (x : Finset (Fin m) → K) (C : Finset (Fin m)) : K :=
  if a ∈ C then deletedRow v a p x (C.erase a) else undoWeight v a x C

private theorem face_nonzero {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    {S : Finset (Fin m)} (hs : S.card = r) {a i : Fin m} (ha : a ∉ S)
    (hi : i ∈ away a S) : detRow v a (insert i S) ≠ 0 := by
  obtain ⟨hia,his⟩ := mem_erase.mp hi
  exact detRow_ne_zero_of_isArc hv (by rw [card_insert_of_notMem (mem_sdiff.mp his).2,hs])
    (by simp [hia.symm,ha])

private theorem complete_moments {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    (a : Fin m) (p : Finset (Fin m) → Fin m) (x : Finset (Fin m) → K)
    {S : Finset (Fin m)} (hs : S.card = r) (ha : a ∉ S) (hp : p S ∉ insert a S) :
    let y := heightCompletion v a p x
    faceMoment v y S a a = (∑ i ∈ away a S, x (insert i S)) ∧
    faceMoment v y S a (p S) = (∑ i ∈ away a S,
      x (insert i S) * (detRow v (p S) (insert i S) / detRow v a (insert i S))) ∧
    faceMoment v y S (p S) (p S) = 0 := by
  let y := heightCompletion v a p x
  have he (i : Fin m) (hi : i ∈ away a S) :
      y (insert i S) = undoWeight v a x (insert i S) := by
    have hia := (mem_erase.mp hi).1
    simp [y,heightCompletion,hia.symm,ha]
  have hd := detRow_of_mem v (mem_insert_self a S)
  have center (u z : Fin m) : faceMoment v y S u z =
      (∑ i ∈ away a S, y (insert i S) * detRow v u (insert i S) * detRow v z (insert i S)) +
        y (insert a S) * detRow v u (insert a S) * detRow v z (insert a S) :=
    (sum_erase_add _ _ (mem_sdiff.mpr ⟨mem_univ a,ha⟩)).symm
  change faceMoment v y S a a = _ ∧ faceMoment v y S a (p S) = _ ∧ faceMoment v y S (p S) (p S) = _
  simp only [center,hd,mul_zero,zero_mul,add_zero]
  refine ⟨sum_congr rfl fun i hi => ?_,sum_congr rfl fun i hi => ?_,?_⟩
  · rw [he i hi,undoWeight]
    field_simp [face_nonzero hv hs ha hi]
  · rw [he i hi,undoWeight]
    field_simp [face_nonzero hv hs ha hi]
  · have hdet := detRow_ne_zero_of_isArc hv (by rw [card_insert_of_notMem ha,hs]) hp
    have hrow : y (insert a S) = deletedRow v a p x S := by
      simp [y,heightCompletion,ha]
    rw [hrow,deletedRow,mul_assoc _ (detRow v (p S) (insert a S)),← sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 hdet)]
    rw [← sub_eq_add_neg,sub_eq_zero]
    unfold outsideBoundary
    apply sum_congr rfl
    intro i hi
    simp only [he i hi,pow_two,mul_assoc]

/-- Exact extension test in the mixed coordinates. The functions `c,p` give two
distinct complement labels on each face, with `c` equal to the center off it. -/
theorem heightCompletion_kernel_iff {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    (hm : r+3 ≤ m) (a : Fin m) (c p : Finset (Fin m) → Fin m)
    (hp : ∀ S, S.card = r → c S ∉ S ∧ p S ∉ S ∧ c S ≠ p S)
    (hc : ∀ S, S.card = r → a ∉ S → c S = a) (x : Finset (Fin m) → K) :
    let y := heightCompletion v a p x
    InChowdhuryLeftKernel v 2 y ↔ InHeightPencil v a p x ∧
      ∀ S, S.card = r → a ∈ S →
        faceMoment v y S (c S) (c S) = 0 ∧ faceMoment v y S (c S) (p S) = 0 ∧
          faceMoment v y S (p S) (p S) = 0 := by
  dsimp only
  rw [chowdhury_iff_three_moments hv hm c p hp]
  have off (S : Finset (Fin m)) (hs : S.card = r) (ha : a ∉ S) :=
    complete_moments hv a p x hs ha (show p S ∉ insert a S by
      obtain ⟨_,hn,he⟩ := hp S hs
      rw [hc S hs ha] at he
      simp [he.symm,hn])
  constructor
  · intro h
    refine ⟨fun S hs ha => ?_,fun S hs _ => h S hs⟩
    obtain ⟨h1,h2,_⟩ := h S hs
    rw [hc S hs ha] at h1 h2
    obtain ⟨e1,e2,_⟩ := off S hs ha
    exact ⟨e1.symm.trans h1,e2.symm.trans h2⟩
  · rintro ⟨h,hcens⟩ S hs
    by_cases ha : a ∈ S
    · exact hcens S hs ha
    · obtain ⟨h1,h2⟩ := h S hs ha
      obtain ⟨e1,e2,e3⟩ := off S hs ha
      rw [hc S hs ha]
      exact ⟨e1.trans h1,e2.trans h2,e3⟩

/-- Every genuine parent is recovered from its punctured weights on the entire row layer. -/
theorem heightCompletion_puncturedWeight {v : Fin m → Fin (r+2) → K} (hv : IsArc v)
    (hm : r+3 ≤ m) (a : Fin m) (c p : Finset (Fin m) → Fin m)
    (hp : ∀ S, S.card = r → c S ∉ S ∧ p S ∉ S ∧ c S ≠ p S)
    (hc : ∀ S, S.card = r → a ∉ S → c S = a)
    {y : Finset (Fin m) → K} (hy : InChowdhuryLeftKernel v 2 y)
    (C : Finset (Fin m)) (hC : C.card = r+1) :
    heightCompletion v a p (puncturedWeight v a y) C = y C := by
  let w := heightCompletion v a p (puncturedWeight v a y)
  have off (D : Finset (Fin m)) (hD : D.card = r+1) (ha : a ∉ D) : w D = y D := by
    simp [w,heightCompletion,ha,undoWeight,puncturedWeight,detRow_ne_zero_of_isArc hv hD ha]
  by_cases ha : a ∈ C
  · let S := C.erase a
    have has : a ∉ S := notMem_erase _ _
    have hi : insert a S = C := insert_erase ha
    have hs : S.card = r := by simp [S,card_erase_of_mem ha,hC]
    have hpa : p S ∉ insert a S := by
      obtain ⟨_,hn,he⟩ := hp S hs
      rw [hc S hs has] at he
      simp [he.symm,hn]
    have hw := (complete_moments hv a p (puncturedWeight v a y) hs has hpa).2.2
    have hy' := ((chowdhury_iff_three_moments hv hm c p hp y).mp hy S hs).2.2
    have split (f : Finset (Fin m) → K) : faceMoment v f S (p S) (p S) =
        (∑ i ∈ away a S, f (insert i S) * detRow v (p S) (insert i S) *
          detRow v (p S) (insert i S)) + f C * detRow v (p S) C * detRow v (p S) C := by
      rw [← hi]
      exact (sum_erase_add _ _ (mem_sdiff.mpr ⟨mem_univ a,has⟩)).symm
    change faceMoment v w S (p S) (p S) = 0 at hw
    rw [split] at hy' hw
    have hn : detRow v (p S) C ≠ 0 := detRow_ne_zero_of_isArc hv hC (hi ▸ hpa)
    have he (i : Fin m) (h : i ∈ away a S) : w (insert i S) = y (insert i S) := by
      obtain ⟨hia,hiS⟩ := mem_erase.mp h
      exact off _ (by rw [card_insert_of_notMem (mem_sdiff.mp hiS).2,hs]) (by simp [hia.symm,has])
    rw [sum_congr rfl (fun i h => by rw [he i h])] at hw
    apply (mul_right_cancel₀ hn)
    apply (mul_right_cancel₀ hn)
    change w C * _ * _ = y C * _ * _
    linear_combination hw - hy'
  · exact off C hC ha

end TruthMines.FanSubfieldObstruction
