module

public import TruthMines.Results.FewDistances.LargeRatio.Five
public import TruthMines.Results.FewDistances.LargeRatio.Six
public import TruthMines.Results.FewDistances.LargeRatio.Seven
public import TruthMines.Results.FewDistances.LargeRatio.Chart
public import TruthMines.Results.FewDistances.LargeRatio.LongSeven
public import TruthMines.Results.FewDistances.LargeRatio.ShortSeven
public import TruthMines.Results.FewDistances.LargeRatio.CubeEight
public import TruthMines.Results.FewDistances.LargeRatio.Quotient
public import TruthMines.Results.FewDistances.LargeRatio.Assembly

@[expose] public section

open Finset
namespace TruthMines.FewDistances.LargeRatio
namespace SWLargeFinal

theorem finite_class_index
    {E : Type} [NormedAddCommGroup E] (m : ℕ) (P : Fin m→E) (r : ℝ)
    (rp : 0<r) (rs : r<1/2)
    (two : ∀ i j,i≠j → ‖P i-P j‖=r ∨ ‖P i-P j‖=1) :
    ∃ n : ℕ, ∃ I : Fin n→Type, ∃ F : ∀ i,Fintype (I i), ∃ X : ∀ i,I i→E,
      (∀ i,Nonempty (I i)) ∧ SWAssembly.ActualClasses E n I X r ∧
      ∑ i,@Fintype.card (I i) (F i)=m := by
  classical
  have d (i j) (ne : i≠j) : dist (P i) (P j)=r ∨ dist (P i) (P j)=1 := by
    simpa only [dist_eq_norm] using two i j ne
  let S := SWQuotient.shortClassSetoid P r rp rs d
  let Q := Quotient S
  let _ : Fintype Q := Fintype.ofFinite Q
  let n := Fintype.card Q
  let e : Fin n ≃ Q := (Fintype.equivFin Q).symm
  let I (i : Fin n) := {p : Fin m // (Quotient.mk S p : Q)=e i}
  let X (i : Fin n) (p : I i) := P p.val
  have two' := SWQuotient.short_class_distance_split P r rp rs d
  have inh (i : Fin n) : Nonempty (I i) := by
    obtain ⟨a,A⟩ := Quotient.exists_rep (e i)
    exact ⟨⟨a,A⟩⟩
  let iso : Fin m ≃ Σ i,I i :=
    { toFun := fun i=>⟨e.symm (Quotient.mk S i),⟨i,(e.apply_symm_apply _).symm⟩⟩
      invFun := fun x=>x.2.val
      left_inv := fun i=>rfl
      right_inv := by
        rintro ⟨i,⟨j,jE⟩⟩
        dsimp
        have J : e.symm (Quotient.mk S j)=i := (congrArg e.symm jE).trans (e.symm_apply_apply i)
        apply Sigma.ext J
        subst i
        rfl }
  refine ⟨n,I,inferInstance,X,inh,⟨?_,?_⟩,?_⟩
  · intro i p q ne
    have B : Quotient.mk S p.val=Quotient.mk S q.val := p.property.trans q.property.symm
    exact (dist_eq_norm ..).symm.trans (two'.1 _ _ B (fun Z=>ne (Subtype.ext Z)))
  · intro i j ne p q
    have B : (Quotient.mk S p.val : Q)≠Quotient.mk S q.val := by
      intro Z
      exact ne (e.injective (p.property.symm.trans (Z.trans q.property)))
    exact (dist_eq_norm ..).symm.trans (two'.2 _ _ B)
  have C := Fintype.card_congr iso
  rw [Fintype.card_fin,Fintype.card_sigma] at C
  exact C.symm

theorem normalized_large_ratio_25 :
    ∃ ε : ℝ, 0<ε ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 → ∀ (m : ℕ) (P : Fin m→E) (r : ℝ),0<r → r<ε →
      (∀ i j,i≠j → ‖P i-P j‖=r ∨ ‖P i-P j‖=1) → m≤25 := by
  classical
  obtain ⟨a,ap,A⟩ := SWFive.five_short_classes_large_ratio_le_twenty_five
  obtain ⟨b,bp,B⟩ := SWSix.six_short_classes_large_ratio_le_twenty_five
  refine ⟨min (1/2) (min a b),lt_min (by norm_num) (lt_min ap bp),?_⟩
  intro E _ _ _ dim m P r rp rt two
  have rs : r<1/2 := rt.trans_le (min_le_left _ _)
  have ra : r<a := rt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rb : r<b := rt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨n,I,F,X,inh,H,card⟩ := finite_class_index m P r rp rs two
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
      (H : SWAssembly.ActualClasses E 7 I X r) : ∑ i,Fintype.card (I i)≤25 := by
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
      ∑ i,Fintype.card (I i)≤25 := by
    have Q := SWCube8.eight_long_classes_are_singletons dim I X
      (fun i=>Classical.choice (inh i)) r rp (by linarith) H.1 H.2
    omega
  have long5 (I : Fin 5→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 5 I X r) : ∑ i,Fintype.card (I i)≤25 := by
    have P (i) : 0<Fintype.card (I i) := Fintype.card_pos_iff.mpr (inh i)
    let s (i : Fin 5) : Fin 6 := ⟨Fintype.card (I i)-1,by have Q:=cap i;omega⟩
    have K (i) : (s i).val+1=Fintype.card (I i) := by dsimp [s]; have J := P i; omega
    let e (i : Fin 5) : Fin ((s i).val+1) ≃ I i :=
      (Fintype.equivFinOfCardEq (K i).symm).symm
    have U := A dim s (fun i j=>X i (e i j)) r rp ra
      (fun i p q ne=>H.1 i _ _ ((e i).injective.ne ne))
      (fun i j ne p q=>H.2 i j ne _ _)
    simpa only [K] using U
  have long6 (I : Fin 6→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 6 I X r) : ∑ i,Fintype.card (I i)≤25 := by
    have P (i) : 0<Fintype.card (I i) := Fintype.card_pos_iff.mpr (inh i)
    let s (i : Fin 6) : Fin 6 := ⟨Fintype.card (I i)-1,by have Q:=cap i;omega⟩
    have K (i) : (s i).val+1=Fintype.card (I i) := by dsimp [s]; have J := P i; omega
    let e (i : Fin 6) : Fin ((s i).val+1) ≃ I i :=
      (Fintype.equivFinOfCardEq (K i).symm).symm
    have U := B dim s (fun i j=>X i (e i j)) r rp rb
      (fun i p q ne=>H.1 i _ _ ((e i).injective.ne ne))
      (fun i j ne p q=>H.2 i j ne _ _)
    simpa only [K] using U
  rw [←card]
  exact SWAssembly.large_ratio_normalized_class_assembly r rp rs Eq8 short7
    long7 long8 long5 long6 n I X inh H


theorem three_dimensional_two_distances_large_ratio_25 :
    ∃ R₀ : ℝ, 3<R₀ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 →
      ∀ (m : ℕ) (P : Fin m→E) (short long : ℝ), 0<short → R₀*short<long →
      (∀ i j,i≠j → ‖P i-P j‖=short ∨ ‖P i-P j‖=long) → m≤25 := by
  obtain ⟨ε,ep,H⟩ := normalized_large_ratio_25
  let R₀ := 4+ε⁻¹
  have R0 : 3<R₀ := by dsimp [R₀]; linarith [inv_pos.mpr ep]
  refine ⟨R₀,R0,?_⟩
  intro E _ _ _ dim m P short long sp big pair
  have lp : 0<long := (mul_pos (by linarith) sp).trans big
  have r0 : 0<short/long := div_pos sp lp
  have rc : short/long<ε := by
    apply (div_lt_iff₀ lp).2
    have Q := mul_lt_mul_of_pos_left big ep
    dsimp [R₀] at Q
    have E0 : ε*((4+ε⁻¹)*short)=4*ε*short+short := by
      have Ei : ε*ε⁻¹=1 := mul_inv_cancel₀ ep.ne'
      calc
        _ = 4*ε*short+(ε*ε⁻¹)*short := by ring
        _ = _ := by rw [Ei,one_mul]
    rw [E0] at Q
    linarith [mul_pos ep sp]
  apply H dim m (fun i=>long⁻¹ • P i) (short/long) r0 rc
  intro i j ne
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp)]
  rcases pair i j ne with h|h
  · exact Or.inl (by rw [h,div_eq_inv_mul])
  · exact Or.inr (by rw [h,inv_mul_cancel₀ lp.ne'])

theorem three_dimensional_two_distances_large_ratio_25_finset :
    ∃ R₀ : ℝ, 3<R₀ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E=3 →
      ∀ (S : Finset E) (short long : ℝ), 0<short → R₀*short<long →
      (∀ p∈S,∀ q∈S,p≠q → ‖p-q‖=short ∨ ‖p-q‖=long) → S.card≤25 := by
  classical
  obtain ⟨R₀,R0,H⟩ := three_dimensional_two_distances_large_ratio_25
  refine ⟨R₀,R0,?_⟩
  intro E _ _ _ dim S short long sp big pair
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact H dim S.card (fun i=>(e i).val) short long sp big
    (fun i j ne => pair _ (e i).property _ (e j).property (fun h=>ne (e.injective (Subtype.ext h))))

end SWLargeFinal
end TruthMines.FewDistances.LargeRatio
