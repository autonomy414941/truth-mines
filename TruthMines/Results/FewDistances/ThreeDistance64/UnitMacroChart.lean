module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitTransversal
public import TruthMines.Results.FewDistances.ThreeDistance64.AxialChart
public import TruthMines.Results.FewDistances.ThreeDistance64.UnitSourceNorms

/-! # The strictly omitted point and its negative anchor are apices -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open TruthMines.FewDistances.FiniteRatio.SWFive (Apex TransversalMax affine_row_replace_formula)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def apexOrder (i : Fin 4) : Fin 4 ≃ Fin 4 := by
  let f : Fin 4 → Fin 4 := Fin.snoc i.succAbove i
  have hb (j : Fin 3) : f j.castSucc=i.succAbove j := Fin.snoc_castSucc _ _ _
  have ha : f (Fin.last 3)=i := Fin.snoc_last _ _
  have hI : Function.Injective f := by
    intro a b hh
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a,rfl⟩|rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b,rfl⟩|rfl
    · rw [hb,hb] at hh
      exact congrArg Fin.castSucc (Fin.succAbove_right_injective hh)
    · exact (i.succAbove_ne a (by simpa only [hb,ha] using hh)).elim
    · exact (i.succAbove_ne b (by simpa only [ha,hb] using hh.symm)).elim
    · rfl
  exact Equiv.ofBijective f ⟨hI,Finite.surjective_of_injective hI⟩

private theorem apexOrder_base (i : Fin 4) (j : Fin 3) :
    apexOrder i j.castSucc=i.succAbove j := by
  change Fin.snoc (α := fun _ : Fin 4 => Fin 4) i.succAbove i j.castSucc=i.succAbove j
  simp only [Fin.snoc_castSucc]

private theorem apexOrder_apex (i : Fin 4) : apexOrder i (Fin.last 3)=i := by
  change Fin.snoc (α := fun _ : Fin 4 => Fin 4) i.succAbove i (Fin.last 3)=i
  simp only [Fin.snoc_last]

private theorem span_basis_succAbove_differences (B : AffineBasis (Fin 4) ℝ E) (i : Fin 4) :
    Submodule.span ℝ (Set.range (fun j : Fin 3 => B (i.succAbove j)-B i))=⊤ := by
  have hRange : Set.range (fun j : Fin 3 => B (i.succAbove j)-B i)=Set.range (B.basisOf i) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨⟨i.succAbove j,i.succAbove_ne j⟩,B.basisOf_apply _ _⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨k,by change B (i.succAbove k)-B i=_; rw [hk,B.basisOf_apply]; rfl⟩
  rw [hRange,(B.basisOf i).span_eq]

private theorem exists_affineBasis_replace (B : AffineBasis (Fin 4) ℝ E) (x : E) (i : Fin 4)
    (hn : B.coord i x≠0) :
    ∃ B' : AffineBasis (Fin 4) ℝ E,B' i=x ∧ ∀ j,j≠i → B' j=B j := by
  let p : Fin 4 → E := Function.update (fun j => B j) i x
  have hB : (B.toMatrix B).det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (B.isUnit_toMatrix B))
  have hp : (B.toMatrix p).det≠0 := by
    unfold p
    rw [affine_row_replace_formula]
    exact mul_ne_zero hn hB
  have hp' := (B.isUnit_toMatrix_iff p).mp ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp))
  let B' : AffineBasis (Fin 4) ℝ E := ⟨p,hp'.1,hp'.2⟩
  refine ⟨B',?_,?_⟩
  · change Function.update (fun j => B j) i x i=x
    simp only [Function.update_self]
  · intro j hj
    change Function.update (fun j => B j) i x j=B j
    exact Function.update_of_ne hj _ _

/-- Unsaturation forbids the chart's line territory. A strict negative
coordinate yields the apical balance and both nondegenerate spans. -/
theorem UnitOmittedFrame.exists_strict_bipyramid
    {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E}
    (F : UnitOmittedFrame B S C) {U : E} (hU : U∈C) (hstrict : ∀ i,|B.coord i U|<1) :
    ∃ (i : Fin 4) (lam : Fin 3 → ℝ) (α β : ℝ),
      let P (j : Fin 3) := B (i.succAbove j)
      let D := B i
      EquilateralBipyramid P U D 1 ∧ BipyramidBalance P U D lam α β ∧
      Nonempty (AxialChart P U D) ∧
      Submodule.span ℝ (Set.range (fun j => P j-U))=⊤ ∧
      Submodule.span ℝ (Set.range (fun j => P j-D))=⊤ := by
  have hA : ∃ i,Apex (fun j => B.coord j U) i := by
    rcases F.territory hU with h|⟨i,j,h⟩
    · exact h
    · obtain ⟨k,l,hik,hil,hjk,hjl,hkl⟩ :=
        TruthMines.FewDistances.FiniteRatio.SWFive.two_others i j h.1
      have hr := h.2.2.2.2 k hik.symm hjk.symm
      exact False.elim (by simpa [hr] using hstrict k)
  obtain ⟨i,hA⟩ := hA
  let P (j : Fin 3) := B (i.succAbove j)
  let D := B i
  let s := -B.coord i U
  let a (j : Fin 3) := B.coord (i.succAbove j) U
  let α := s/(1+s)
  let β := 1/(1+s)
  let lam (j : Fin 3) := a j/(1+s)
  have hs : 0<s := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hA.1
  have hs' : s<1 := by unfold s; linarith only [(abs_lt.mp (hstrict i)).1]
  have ha (j : Fin 3) : 0<a j ∧ a j≤s := by
    have H := hA.2.2 (i.succAbove j) (i.succAbove_ne j)
    exact ⟨by unfold a; unfold s at hs'; linarith only [H.1,hs'],H.2⟩
  have hSum := B.sum_coord_apply_eq_one U
  rw [Fin.sum_univ_succAbove _ i] at hSum
  have hTotal : (∑ j,a j)=1+s := by
    change B.coord i U+(∑ j,a j)=1 at hSum
    unfold s
    linarith only [hSum]
  have H := B.linear_combination_coord_eq_self U
  rw [Fin.sum_univ_succAbove _ i] at H
  have hRel : U+s • D=∑ j,a j • P j := by
    change (B.coord i U) • D+(∑ j,a j • P j)=U at H
    rw [← H]
    unfold s
    module
  have hS : 0<1+s := by positivity
  have hB : BipyramidBalance P U D lam α β := by
    refine ⟨fun j => div_pos (ha j).1 hS,div_pos hs hS,div_pos one_pos hS,?_,?_,?_,
      fun j => div_le_div_of_nonneg_right (ha j).2 hS.le,
      fun j => div_le_div_of_nonneg_right ((ha j).2.trans hs'.le) hS.le⟩
    · change (∑ j,a j/(1+s))=1
      rw [← Finset.sum_div,hTotal,div_self hS.ne']
    · change s/(1+s)+1/(1+s)=1
      rw [← add_div,add_comm s 1,div_self hS.ne']
    · have hw := congrArg (fun x : E => β • x) hRel
      rw [smul_add,smul_smul,Finset.smul_sum] at hw
      have he : β*s=α := by unfold α β; ring
      rw [he] at hw
      exact hw.trans (Finset.sum_congr rfl (fun j _ => by rw [smul_smul]; congr 1; unfold β lam; ring))
  have hE : EquilateralBipyramid P U D 1 := by
    refine ⟨one_pos,?_,?_,?_,F.crossDistances U hU i⟩
    · intro j k h
      exact F.anchorDistances _ _ (fun he => h (Fin.succAbove_right_injective he))
    · intro j
      exact (norm_sub_rev (P j) U).trans (F.crossDistances U hU (i.succAbove j))
    · intro j
      exact F.anchorDistances _ _ (i.succAbove_ne j)
  obtain ⟨B',hB'i,hB'⟩ := exists_affineBasis_replace B U i (by unfold s at hs; linarith only [hs])
  have hBase (j : Fin 3) : B' (i.succAbove j)=P j := hB' _ (i.succAbove_ne j)
  let A := B'.reindex (apexOrder i).symm
  have hA' (j : Fin 3) : A j.castSucc=P j := by
    unfold A
    rw [AffineBasis.reindex_apply,Equiv.symm_symm,apexOrder_base,hBase]
  have hA'' : A (Fin.last 3)=U := by
    unfold A
    rw [AffineBasis.reindex_apply,Equiv.symm_symm,apexOrder_apex,hB'i]
  have hSpanU := span_basis_succAbove_differences B' i
  simp only [hBase,hB'i] at hSpanU
  exact ⟨i,lam,α,β,hE,hB,⟨axialChartOfBasis hB A hA' hA''⟩,hSpanU,
    span_basis_succAbove_differences B i⟩

end TruthMines.FewDistances.ThreeDistance64
