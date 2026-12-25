/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.Measure

/-! # Uniform recurrence on the actual additive principal-adele quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Set Filter Topology Function
open scoped Classical Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

/-- Every neighborhood of zero in the adele ring has a uniform bounded
positive recurrence time modulo the principal adeles. The bound is
obtained by a finite cover of the existing compact representative set. -/
theorem exists_small_principal_multiple (U : Set (Adele K))
    (hU : U∈𝓝 (0:Adele K)) :
    ∃ M : ℕ, 0<M ∧ ∀ x : Adele K,∃ m : ℕ,0<m ∧ m≤M ∧
      ∃ b : K, (m:Adele K)*x+algebraMap K (Adele K) b∈U := by
  obtain ⟨V,hV,_,hneg,hadd⟩ := exists_closed_nhds_zero_neg_eq_add_subset hU
  let W := interior V
  have hW : IsOpen W := isOpen_interior
  have hW0 : (0:Adele K)∈W := mem_interior_iff_mem_nhds.mpr hV
  have hsub : W⊆V := interior_subset
  obtain ⟨S,hS,hcov⟩ := Adele.compact_reps K
  let T (a : Adele K) : Set (Adele K) := (a+·) '' W
  have hT (a : Adele K) : IsOpen (T a) := (Homeomorph.addLeft a).isOpenMap _ hW
  have hScover : S⊆⋃ a,T a := by
    intro x _
    exact mem_iUnion.mpr ⟨x,0,hW0,add_zero _⟩
  obtain ⟨F,hF⟩ := hS.elim_finite_subcover T hT hScover
  let M := F.card+1
  refine ⟨M,Nat.succ_pos _,?_⟩
  intro x
  have hr (j : Fin (M+1)) : ∃ a : K, (j.val:Adele K)*x-algebraMap K (Adele K) a∈S :=
    hcov _
  choose a ha using hr
  let r (j : Fin (M+1)) := (j.val:Adele K)*x-algebraMap K (Adele K) (a j)
  have hc (j : Fin (M+1)) : ∃ f : F,r j∈T f := by
    obtain ⟨f,hf,h⟩ := mem_iUnion₂.mp (hF (ha j))
    exact ⟨⟨f,hf⟩,h⟩
  choose f hf using hc
  have hinj : ¬Injective f := by
    intro hi
    have hcard := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin,Fintype.card_coe] at hcard
    dsimp [M] at hcard
    omega
  obtain ⟨i,j,hij,hn⟩ := not_injective_iff.mp hinj
  have step (i j : Fin (M+1)) (hlt : i<j) (he : f i=f j) :
      ∃ m : ℕ,0<m ∧ m≤M ∧ ∃ b : K,(m:Adele K)*x+algebraMap K (Adele K) b∈U := by
    obtain ⟨w,hw,hi⟩ := hf i
    obtain ⟨z,hz,hj⟩ := hf j
    have hdiff : r j-r i=z-w := by
      rw [← hi,← hj,he]
      change (f j).val+z-((f j).val+w)=z-w
      ring
    have hnW : -w∈V := by
      rw [← hneg]
      change -(-w)∈V
      simpa only [neg_neg] using hsub hw
    have hU' : r j-r i∈U := by
      rw [hdiff,sub_eq_add_neg]
      exact hadd ⟨z,hsub hz,-w,hnW,rfl⟩
    let m := j.val-i.val
    refine ⟨m,by omega,by dsimp [m]; omega,a i-a j,?_⟩
    have hm : (m:Adele K)=(j.val:Adele K)-(i.val:Adele K) :=
      Nat.cast_sub (Nat.le_of_lt hlt)
    convert hU' using 1
    rw [hm,map_sub]
    unfold r
    ring
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact step i j hlt hij
  · exact step j i hlt hij.symm

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
