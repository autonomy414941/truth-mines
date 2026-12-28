module

public import TruthMines.Results.FewDistances.SharpThree.FiveClasses

/-!
# The bound of 26 for arbitrary three-dimensional norms above ratio two.
-/

@[expose] public section

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.LargeRatio
open TruthMines.FewDistances.FiniteRatio.SWSixFiniteFM

theorem five_short_classes_le_twenty_five
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (I : Fin 5→Type) [∀ i,Fintype (I i)]
    (X : ∀ i,I i→E) (inh : ∀ i,Nonempty (I i)) (r : ℝ) (rp : 0<r) (rs : r<1/2)
    (cap : ∀ i,Fintype.card (I i)≤6) (H : SWAssembly.ActualClasses E 5 I X r) :
    ∑ i,Fintype.card (I i)≤25 := by
  classical
  let C (i : Fin 5) : Finset E := Finset.univ.image (X i)
  have inj (i : Fin 5) : Function.Injective (X i) := by
    intro a b same
    by_contra! ne
    have d := H.1 i a b ne
    simp [same] at d
    linarith
  have card (i : Fin 5) : (C i).card=Fintype.card (I i) := by
    simp [C,Finset.card_image_of_injective _ (inj i)]
  have CN (i : Fin 5) : (C i).Nonempty := by
    obtain ⟨a⟩ := inh i
    exact ⟨X i a,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have sh (i : Fin 5) (x) (hx : x∈C i) (y) (hy : y∈C i) (ne : x≠y) : ‖x-y‖=r := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact H.1 i a b (fun e=>ne (congrArg _ e))
  have lg (i j : Fin 5) (ne : i≠j) (x) (hx : x∈C i) (y) (hy : y∈C j) : ‖x-y‖=1 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact H.2 i j ne a b
  simpa only [card] using five_classes_of_size_at_most_six_le_twenty_five dim C CN r rp rs
    (fun i=>(card i).le.trans (cap i)) sh lg

theorem two_distances_ratio_above_two_le_twenty_six_normalized
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (m : ℕ) (P : Fin m→E) (r : ℝ)
    (rp : 0<r) (rs : r<1/2)
    (two : ∀ i j, i≠j → ‖P i-P j‖=r ∨ ‖P i-P j‖=1) : m≤26 := by
  classical
  obtain ⟨n,I,F,X,inh,H,card⟩ := SWLargeFinal.finite_class_index m P r rp rs two
  let _ : ∀ i,Fintype (I i) := F
  have Eq8 (J : Type) [Fintype J] (Z : J→E) (L : ∀ i j,i≠j → ‖Z i-Z j‖=1) :
      Fintype.card J≤8 := SWCube8.three_dimensional_equilateral_card_le_eight dim Z L
  have short7 (P : Fin 7→E) (U : ∀ i j,i≠j → ‖P i-P j‖=1)
      (R : ℝ) (hr : 2<R) (B C : E)
      (PB : ∀ i,‖P i-B‖=R) (PC : ∀ i,‖P i-C‖=R) (BC : ‖C-B‖=R) : False := by
    obtain ⟨o,u,v,w,t,tl,th,H⟩ := SWSeven.seven_equilateral_near_cube dim P U
    obtain ⟨T,TB,chart,_⟩ := SWChart.near_cube_form_has_affine_linear_chart dim P U o u v w t H
    exact SWShortSeven.seven_short_class_from_near_cube T TB.1 TB.2 (o+w) P t R
      ⟨tl,th⟩ hr chart U B C PB PC BC
  have long7 (I : Fin 7→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤8)
      (H : SWAssembly.ActualClasses E 7 I X r) : ∑ i,Fintype.card (I i)≤26 := by
    let rep (i : Fin 7) : I i := Classical.choice (inh i)
    let R (i : Fin 7) := X i (rep i)
    have U (i j) (ne : i≠j) : ‖R i-R j‖=1 := H.2 i j ne _ _
    obtain ⟨o,u,v,w,t,tl,th,H'⟩ := SWSeven.seven_equilateral_near_cube dim R U
    obtain ⟨T,TB,chart,_⟩ := SWChart.near_cube_form_has_affine_linear_chart dim R U o u v w t H'
    have Q := SWLongSeven.seven_actual_classes_from_near_cube T TB.1 TB.2 (o+w) I X rep R
      (fun i=>rfl) r t ⟨rp,rs⟩ ⟨tl,th⟩ chart H.1 H.2 cap
    omega
  have long8 (I : Fin 8→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (H : SWAssembly.ActualClasses E 8 I X r) :
      ∑ i,Fintype.card (I i)≤26 := by
    have Q := SWCube8.eight_long_classes_are_singletons dim I X
      (fun i=>Classical.choice (inh i)) r rp (by linarith) H.1 H.2
    omega
  have long5 (I : Fin 5→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 5 I X r) : ∑ i,Fintype.card (I i)≤26 := by
    exact (five_short_classes_le_twenty_five dim I X inh r rp rs cap H).trans (by decide)
  have long6 (I : Fin 6→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 6 I X r) : ∑ i,Fintype.card (I i)≤26 := by
    let (i : Fin 6) : Nonempty (I i) := inh i
    exact (six_classes_of_a_two_distance_set_le_twenty_six dim I X r rp rs H).trans (by decide)
  rw [←card]
  exact SWAssembly.normalized_short_class_assembly_bound r rp rs 26 (by decide)
    Eq8 short7 long7 long8 long5 long6 n I X inh H

theorem two_distance_finset_ratio_above_two_le_twenty_six
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (S : Finset E) (short long : ℝ) (pos : 0<short)
    (ratio : 2*short<long)
    (two : ∀ x ∈ S, ∀ y ∈ S, x≠y → dist x y=short ∨ dist x y=long) :
    S.card≤26 := by
  classical
  have lpos : 0<long := by linarith
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let P (i : Fin S.card) : E := long⁻¹ • (e i).val
  have diff (i j : Fin S.card) (ne : i≠j) : (e i).val≠(e j).val :=
    Subtype.val_injective.ne (e.injective.ne ne)
  have rP : 0<short/long := div_pos pos lpos
  have rS : short/long<1/2 := by
    rw [div_lt_iff₀ lpos]
    linarith
  apply two_distances_ratio_above_two_le_twenty_six_normalized dim S.card P (short/long) rP rS
  intro i j ne
  dsimp [P]
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lpos),←dist_eq_norm]
  rcases two _ (e i).property _ (e j).property (diff i j ne) with h|h
  · left
    rw [h,div_eq_mul_inv,mul_comm]
  · right
    rw [h,inv_mul_cancel₀ lpos.ne']

end TruthMines.FewDistances.FiniteRatio.SWFive
