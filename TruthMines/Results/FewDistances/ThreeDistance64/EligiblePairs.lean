module

public import TruthMines.Results.FewDistances.ThreeDistance64.AffineCircuit
public import TruthMines.Results.FewDistances.ThreeDistance64.SixRepresentativePairs

/-! # Pair eligibility for each separately chosen six-point split -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed affine relation determines the eligible opposite-sign pairs. -/
noncomputable def eligibleFixedPairs (w : Fin 5 → ℝ) : Finset (Fin 5 × Fin 5) := by
  classical
  exact Finset.univ.filter (fun p => 0 < w p.1 ∧ w p.2 < 0 ∧ w p.1+w p.2=0)

theorem eligibleFixedPairs_card_le_three (w : Fin 5 → ℝ)
    (hm : ∑ i,w i=0) (hn : ∀ i,w i≠0) : (eligibleFixedPairs w).card ≤ 3 := by
  apply card_le_three_of_eligible_pairs w hm hn
  intro p hp
  exact (Finset.mem_filter.mp hp).2

/-- Appending a sixth equilateral point picks a pair from the fixed list.
The other three foreign representatives lie together on the zero level. -/
theorem exists_eligible_pair_for_sixth (A : Fin 5 → E) (x : E)
    (hdim : Module.finrank ℝ E = 3) {r : ℝ} (hr : 0 < r)
    (heq : ∀ i j, i≠j → ‖A i-A j‖=r) (hxD : ∀ i, ‖x-A i‖=r)
    (w : Fin 5 → ℝ) (hm : ∑ i,w i=0) (hv : ∑ i,w i • A i=0) (hn : ∀ i,w i≠0) :
    ∃ p ∈ eligibleFixedPairs w, ∃ f : E →ₗ[ℝ] ℝ, ∃ b : ℝ, f x+b=1 ∧
      ∀ i, f (A i)+b=if i=p.1 ∨ i=p.2 then 1 else 0 := by
  classical
  let R : Fin 6 → E := Fin.snoc A x
  have hR : ∀ i j,i≠j → ‖R i-R j‖=r := by
    intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · exact fun h => (h rfl).elim
      · intro _
        simpa only [R,Fin.snoc_last,Fin.snoc_castSucc] using hxD j'
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        rw [norm_sub_rev]
        simpa only [R,Fin.snoc_last,Fin.snoc_castSucc] using hxD i'
      · intro hij
        simpa [R] using heq i' j' (fun h => hij (congrArg Fin.castSucc h))
  obtain ⟨S,hS,hLast,f,b,hF⟩ := six_binary_levels R hdim hr hR (Fin.last 5)
  have hFx : f x+b=1 := by simpa only [R,Fin.snoc_last,ite_eq_left hLast] using hF (Fin.last 5)
  have hFA (i : Fin 5) : f (A i)+b=if i.castSucc∈S then 1 else 0 := by
    simpa [R] using hF i.castSucc
  let I := (Finset.univ : Finset (Fin 5)).filter (fun i => i.castSucc∈S)
  have hi (i : Fin 5) : i∈I ↔ i.castSucc∈S := by simp [I]
  have hI : I.image Fin.castSucc = S.erase (Fin.last 5) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i,(hi i).mp hi'⟩
    · intro hz
      refine Fin.lastCases
        (motive := fun z => z ∈ S.erase (Fin.last 5) → z ∈ I.image Fin.castSucc)
        ?_ (fun i => ?_) z hz
      · intro h
        exact ((Finset.mem_erase.mp h).1 rfl).elim
      · intro h
        exact Finset.mem_image.mpr ⟨i,(hi i).mpr (Finset.mem_erase.mp h).2,rfl⟩
  have hIc : I.card=2 := by
    have hs := Finset.card_erase_add_one hLast
    rw [← hI, Finset.card_image_of_injective _ (Fin.castSucc_injective _),hS] at hs
    omega
  have hfv : ∑ i,w i*f (A i)=0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (fun z : E => f z) hv
  have hDot : ∑ i,w i*(f (A i)+b)=0 := by
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hfv,hm,zero_mul,add_zero]
  have hWi : ∑ i ∈ I,w i=0 := by
    change ((Finset.univ : Finset (Fin 5)).filter (fun i => i.castSucc∈S)).sum w=0
    rw [Finset.sum_filter]
    simpa only [hFA,mul_ite,mul_one,mul_zero] using hDot
  obtain ⟨i,j,hij,hIJ⟩ := Finset.card_eq_two.mp hIc
  have hW : w i+w j=0 := by simpa [hIJ,hij,Finset.sum_insert] using hWi
  have hFij (z : Fin 5) : f (A z)+b=if z=i ∨ z=j then 1 else 0 := by
    have hs : z.castSucc∈S ↔ z=i ∨ z=j := by rw [← hi z,hIJ]; simp
    simpa only [hs] using hFA z
  by_cases hp : 0<w i
  · refine ⟨(i,j),?_,f,b,hFx,hFij⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,by linarith,hW⟩
  · have hm' : w i<0 := lt_of_le_of_ne (le_of_not_gt hp) (hn i)
    refine ⟨(j,i),?_,f,b,hFx,?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith,hm',by linarith⟩
    · simpa only [or_comm] using hFij

end TruthMines.FewDistances.ThreeDistance64
