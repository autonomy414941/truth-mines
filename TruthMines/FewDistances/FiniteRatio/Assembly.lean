import TruthMines.FewDistances.FiniteRatio.Octahedral
import TruthMines.FewDistances.LargeRatio.Main

namespace TruthMines.FewDistances.FiniteRatio

variable {α : Type*}

namespace SWSixFiniteFM
open scoped BigOperators

theorem eq_triangle_vectorSpan_rank_ge_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Fin 3→E) (U : ∀ i j,i≠j→‖T i-T j‖=1) :
    2≤Module.finrank ℝ (vectorSpan ℝ (Set.range T)) := by
  let W := vectorSpan ℝ (Set.range T)
  have h (j : Fin 3) : T j-T 0∈W := vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self 0)
  let x : W := ⟨T 1-T 0,h 1⟩
  let y : W := ⟨T 2-T 0,h 2⟩
  have I : LinearIndependent ℝ ![x,y] := by
    rw [linearIndependent_fin2]
    constructor
    · intro H
      have h := congrArg Subtype.val H
      change T 2-T 0=0 at h
      have nu := U 2 0 (by decide)
      simp [h] at nu
    · intro t H
      have e := congrArg Subtype.val H
      change t • (T 2-T 0)=T 1-T 0 at e
      exact TruthMines.FewDistances.LargeRatio.SWSixGeometry.equilateral_triple_not_collinear
        (T 0) (T 2) (T 1) (U 2 0 (by decide)) (U 1 0 (by decide)) (U 1 2 (by decide)) t e.symm
  simpa using I.fintype_card_le_finrank

theorem no_independent_transversal_caps_each
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Fin 4→Finset E) (Ne : ∀ i,(D i).Nonempty)
    (r : ℝ) (pos : 0<r) (small : r<1/2)
    (short : ∀ i,∀ x∈D i,∀ y∈D i,x≠y→‖x-y‖=r)
    (long : ∀ i j,i≠j→∀ x∈D i,∀ y∈D j,‖x-y‖=1)
    (no : ∀ R : Fin 4→E, (∀ i,R i∈D i) → ¬AffineIndependent ℝ R) :
    ∀ i,(D i).card≤3 := by
  classical
  choose R HR using Ne
  let W := vectorSpan ℝ (Set.range R)
  have Wdim : Module.finrank ℝ W≤2 :=
    (finrank_vectorSpan_le_iff_not_affineIndependent ℝ R (n:=2) (by decide)).2 (no R HR)
  have mem (i : Fin 4) (x : E) (hx : x∈D i) : x-R 0∈W := by
    let R' := Function.update R i x
    have up (j : Fin 4) (e : j≠i) : R' j=R j := by simp [R',Function.update_of_ne e]
    have ui : R' i=x := by simp [R']
    have HR' (j) : R' j∈D j := by
      by_cases e : j=i
      · subst j
        simpa [ui] using hx
      · simpa [up j e] using HR j
    let W' := vectorSpan ℝ (Set.range R')
    have W'dim : Module.finrank ℝ W'≤2 :=
      (finrank_vectorSpan_le_iff_not_affineIndependent ℝ R' (n:=2) (by decide)).2 (no R' HR')
    let T (j : Fin 3) := R (i.succAbove j)
    let Wt := vectorSpan ℝ (Set.range T)
    have tdim : 2≤Module.finrank ℝ Wt :=
      eq_triangle_vectorSpan_rank_ge_two T
        (fun j k ne=>long _ _ ((Fin.succAboveEmb i).injective.ne ne) _ (HR _) _ (HR _))
    have Wm : Wt≤W := vectorSpan_mono ℝ (by rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩)
    have W'm : Wt≤W' := vectorSpan_mono ℝ (by
      rintro _ ⟨j,rfl⟩
      exact ⟨i.succAbove j,up _ (Fin.succAbove_ne i j)⟩)
    have eq1 : Wt=W := Submodule.eq_of_le_of_finrank_le Wm (Wdim.trans tdim)
    have eq2 : Wt=W' := Submodule.eq_of_le_of_finrank_le W'm (W'dim.trans tdim)
    let j := i.succAbove 0
    have z1 : x-R j∈W := by
      rw [←eq1,eq2,←ui,←up j (Fin.succAbove_ne i 0)]
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)
    have z2 : R j-R 0∈W := vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self 0)
    rw [show x-R 0=(x-R j)+(R j-R 0) by abel]
    exact W.add_mem z1 z2
  intro i
  by_contra! big
  obtain ⟨F,FP,FC⟩ := Finset.exists_subset_card_eq (show 4≤(D i).card by omega)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe F |>.trans FC)).symm
  let X (j : Fin 4) : W := ⟨(e j).val-R 0,mem i _ (FP (e j).property)⟩
  let j := i.succAbove 0
  let z : W := ⟨R j-R 0,mem j _ (HR j)⟩
  have Xu (a b : Fin 4) (ne : a≠b) : ‖X a-X b‖=r := by
    change ‖((e a).val-R 0)-((e b).val-R 0)‖=r
    rw [show ((e a).val-R 0)-((e b).val-R 0)=(e a).val-(e b).val by abel]
    exact short i _ (FP (e a).property) _ (FP (e b).property)
      (Subtype.val_injective.ne (e.injective.ne ne))
  have zu (k : Fin 4) : ‖z-X k‖=1 := by
    change ‖(R j-R 0)-((e k).val-R 0)‖=1
    rw [show (R j-R 0)-((e k).val-R 0)=R j-(e k).val by abel]
    exact long j i (Fin.succAbove_ne i 0) _ (HR j) _ (FP (e k).property)
  exact TruthMines.FewDistances.LargeRatio.SWSixGeometry.planar_four_with_arbitrary_short_distance_exclusion Wdim
    X r 1 pos (by linarith) Xu z zu

end SWSixFiniteFM

namespace SWSixFiniteFM
open scoped BigOperators

theorem six_short_classes_arbitrary_ratio_le_twenty_six
    {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (C : Fin 6→Finset E) (ne : ∀ i,(C i).Nonempty)
    (r : ℝ) (pos : 0<r) (small : r<1/2) (size : ∀ i,(C i).card≤6)
    (short : ∀ i,∀ x∈C i,∀ y∈C i,x≠y→‖x-y‖=r)
    (long : ∀ i j,i≠j→∀ x∈C i,∀ y∈C j,‖x-y‖=1) :
    (∑ i,(C i).card)≤26 := by
  classical
  let L : Finset (Fin 6) := Finset.univ.filter (fun i=>5≤(C i).card)
  by_cases h : 1 < L.card
  · obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp h
    let rest := ((Finset.univ : Finset (Fin 6)).erase i).erase j
    have mJ : j ∈ (Finset.univ : Finset (Fin 6)).erase i := by simp [ij.symm]
    have restc : rest.card=4 := by
      simp [rest,Finset.card_erase_of_mem mJ,Finset.card_erase_of_mem (Finset.mem_univ i)]
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe rest |>.trans restc)).symm
    let idx (k : Fin 4) : Fin 6 := (e k).val
    have inj : Function.Injective idx := fun _ _ H=>e.injective (Subtype.ext H)
    have idxNe (k : Fin 4) : idx k≠i ∧ idx k≠j := by
      have p := (e k).property
      simp only [rest,Finset.mem_erase,Finset.mem_univ,and_true] at p
      exact ⟨p.2,p.1⟩
    let D (k : Fin 4) := C (idx k)
    have dne (k : Fin 4) : (D k).Nonempty := ne _
    have ds : ∀ k,∀ x∈D k,∀ y∈D k,x≠y→‖x-y‖=r := fun k=>short (idx k)
    have dl : ∀ k l,k≠l→∀ x∈D k,∀ y∈D l,‖x-y‖=1 :=
      fun k l h=>long _ _ (inj.ne h)
    by_cases existsR : ∃ R : Fin 4→E, (∀ k,R k∈D k) ∧ AffineIndependent ℝ R
    · obtain ⟨R,RM,RI⟩ := existsR
      let B : AffineBasis (Fin 4) ℝ E :=
        ⟨R,RI,(RI.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [dim])⟩
      let p (s : Bool) : Fin 6 := if s then j else i
      have Cl (s : Bool) : 5≤(C (p s)).card := by
        cases s
        · simpa [L,p] using hi
        · simpa [L,p] using hj
      have ca (s : Bool) (x : E) (hx : x∈C (p s)) (k : Fin 4) : ‖x-B k‖=1 := by
        cases s
        · exact long i (idx k) (idxNe k).1.symm x hx _ (RM k)
        · exact long j (idx k) (idxNe k).2.symm x hx _ (RM k)
      exact (two_large_four_unit_anchors_impossible dim B
        (fun k l h=>dl k l h _ (RM k) _ (RM l))
        (fun s=>C (p s)) Cl r pos small (fun s=>short (p s)) ca
        (long i j ij)).elim
    · have dep (R : Fin 4→E) (RM : ∀ k,R k∈D k) : ¬AffineIndependent ℝ R :=
        fun RI => existsR ⟨R,RM,RI⟩
      have cb := no_independent_transversal_caps_each D dne r pos small ds dl dep
      have Rbound (k : Fin 6) (hk : k∈rest) : (C k).card≤3 := by
        obtain ⟨l,w⟩ := e.surjective ⟨k,hk⟩
        have ek : idx l=k := congrArg Subtype.val w
        simpa [D,ek] using cb l
      have ss : (∑ k∈rest,(C k).card)≤12 := by
        calc
          _ ≤ ∑ _ ∈ rest, (3:ℕ) := Finset.sum_le_sum Rbound
          _ = _ := by simp [restc]
      have e1 := Finset.sum_erase_add ((Finset.univ : Finset (Fin 6)).erase i)
        (fun k=>(C k).card) mJ
      have e2 := Finset.sum_erase_add (Finset.univ : Finset (Fin 6)) (fun k=>(C k).card)
        (Finset.mem_univ i)
      change (∑ k∈rest,(C k).card)+(C j).card=∑ k∈Finset.univ.erase i,(C k).card at e1
      have si := size i
      have sj := size j
      omega
  · have one : L.card ≤ 1 := by omega
    calc
      _ ≤ ∑ i, (4+if i∈L then 2 else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        have sz := size i
        by_cases t : i∈L
        · simp [t,sz]
        · have t5 : (C i).card<5 := by simpa [L] using t
          have t4 : (C i).card≤4 := by omega
          simp [t,t4]
      _ = 24+2*L.card := by
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_mem,mul_comm]
      _ ≤ 26 := by omega

end SWSixFiniteFM

namespace SWSixFiniteFM

open Finset TruthMines.FewDistances.LargeRatio

theorem six_classes_of_a_two_distance_set_le_twenty_six
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3)
    (I : Fin 6→Type*) [∀ i,Fintype (I i)] [∀ i,Nonempty (I i)]
    (X : ∀ i,I i→E) (r : ℝ) (pos : 0<r) (small : r<1/2)
    (H : SWAssembly.ActualClasses E 6 I X r) :
    (∑ i,Fintype.card (I i))≤26 := by
  classical
  let C (i : Fin 6) := (Finset.univ : Finset (I i)).image (X i)
  have inj (i : Fin 6) : Function.Injective (X i) := by
    intro a b e
    by_contra h
    have eq := H.1 i a b h
    rw [e,sub_self,norm_zero] at eq
    exact pos.ne' eq.symm
  have card (i : Fin 6) : (C i).card=Fintype.card (I i) := by
    simp [C,Finset.card_image_of_injective _ (inj i)]
  have ne (i : Fin 6) : (C i).Nonempty := by simp [C]
  have small_size (i : Fin 6) : Fintype.card (I i)≤6 := by
    by_contra! big
    apply (show ¬((6:ℕ)≤2) by decide)
    apply SWAssembly.seven_sample_blocks_third_class 6 I X (fun j=>Classical.choice (inferInstance : Nonempty (I j)))
      r pos small H
    · intro P U R hr B A PB PA BA
      obtain ⟨o,u,v,w,t,tl,th,h⟩ := SWSeven.seven_equilateral_near_cube dim P U
      obtain ⟨T,TB,chart,_⟩ := SWChart.near_cube_form_has_affine_linear_chart dim P U o u v w t h
      exact SWShortSeven.seven_short_class_from_near_cube T TB.1 TB.2 (o+w) P t R
        ⟨tl,th⟩ hr chart U B A PB PA BA
    · exact ⟨i,by omega⟩
  have ans := six_short_classes_arbitrary_ratio_le_twenty_six dim C ne r pos small
    (fun i=>by rw [card]; exact small_size i)
  have short (i : Fin 6) (x : E) (hx : x∈C i) (y : E) (hy : y∈C i) (diff : x≠y) :
      ‖x-y‖=r := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact H.1 _ _ _ (fun e=>diff (congrArg (X i) e))
  have long (i j : Fin 6) (diff : i≠j) (x : E) (hx : x∈C i) (y : E) (hy : y∈C j) :
      ‖x-y‖=1 := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact H.2 i j diff s t
  simpa only [card] using ans short long

end SWSixFiniteFM

namespace SWSixFiniteFM

open TruthMines.FewDistances.LargeRatio

/-- The normalized upper bound for a two-distance set split into exactly six
nonempty short-distance classes. No restriction on the unit ball is imposed. -/
theorem six_class_finset_le_twenty_six
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (S : Finset E) (classOf : ↥S→Fin 6)
    (surj : Function.Surjective classOf) (short long : ℝ)
    (pos : 0<short) (ratio : 2*short<long)
    (dsmall : ∀ x y : ↥S, x≠y → classOf x=classOf y → dist x.val y.val=short)
    (dlarge : ∀ x y : ↥S, classOf x≠classOf y → dist x.val y.val=long) :
    S.card≤26 := by
  classical
  have lpos : 0<long := by linarith
  let I (i : Fin 6) := {x : ↥S // classOf x=i}
  let X (i : Fin 6) (p : I i) : E := long⁻¹ • p.val.val
  let r := short/long
  letI (i : Fin 6) : Nonempty (I i) := ⟨⟨Classical.choose (surj i),Classical.choose_spec (surj i)⟩⟩
  have rp : 0<r := div_pos pos lpos
  have rsmall : r<1/2 := by
    dsimp [r]
    rw [div_lt_iff₀ lpos]
    linarith
  have normalized (x y : E) :
      ‖long⁻¹ • x-long⁻¹ • y‖=long⁻¹ * dist x y := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lpos),dist_eq_norm]
  have H : SWAssembly.ActualClasses E 6 I X r := by
    constructor
    · intro i a b ne
      have different : a.val≠b.val := fun q=>ne (Subtype.ext q)
      dsimp [X]
      rw [normalized,dsmall _ _ different (a.property.trans b.property.symm)]
      simp [r,div_eq_mul_inv,mul_comm]
    · intro i j ne a b
      have sep : classOf a.val≠classOf b.val :=
        fun eq=>ne (a.property.symm.trans (eq.trans b.property))
      dsimp [X]
      rw [normalized,dlarge _ _ sep,inv_mul_cancel₀ lpos.ne']
  have cap := six_classes_of_a_two_distance_set_le_twenty_six dim I X r rp rsmall H
  let e : (Σ i,I i) ≃ ↥S :=
    { toFun := fun z=>z.2.val
      invFun := fun x=>⟨classOf x,⟨x,rfl⟩⟩
      left_inv := by
        rintro ⟨i,x,hx⟩
        subst i
        rfl
      right_inv := fun _=>rfl }
  have eq := Fintype.card_congr e
  rw [Fintype.card_sigma,Fintype.card_coe] at eq
  rwa [← eq]

end SWSixFiniteFM

#print axioms SWSixFiniteFM.six_class_finset_le_twenty_six



namespace SWSixFiniteFM
open TruthMines.FewDistances.LargeRatio

theorem two_distances_ratio_above_two_le_thirty_normalized
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (m : ℕ) (P : Fin m→E) (r : ℝ)
    (rp : 0<r) (rs : r<1/2)
    (two : ∀ i j, i≠j → ‖P i-P j‖=r ∨ ‖P i-P j‖=1) : m≤30 := by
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
      (H : SWAssembly.ActualClasses E 7 I X r) : ∑ i,Fintype.card (I i)≤30 := by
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
      ∑ i,Fintype.card (I i)≤30 := by
    have Q := SWCube8.eight_long_classes_are_singletons dim I X
      (fun i=>Classical.choice (inh i)) r rp (by linarith) H.1 H.2
    omega
  have long5 (I : Fin 5→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 5 I X r) : ∑ i,Fintype.card (I i)≤30 := by
    have h : (∑ i,Fintype.card (I i))≤∑ _ : Fin 5, (6:ℕ) :=
      Finset.sum_le_sum (fun i _=>cap i)
    simpa using h
  have long6 (I : Fin 6→Type) [∀ i,Fintype (I i)] (X : ∀ i,I i→E)
      (inh : ∀ i,Nonempty (I i)) (cap : ∀ i,Fintype.card (I i)≤6)
      (H : SWAssembly.ActualClasses E 6 I X r) : ∑ i,Fintype.card (I i)≤30 := by
    letI (i : Fin 6) : Nonempty (I i) := inh i
    exact (six_classes_of_a_two_distance_set_le_twenty_six dim I X r rp rs H).trans (by decide)
  rw [←card]
  exact SWAssembly.normalized_short_class_assembly_bound r rp rs 30 (by decide)
    Eq8 short7 long7 long8 long5 long6 n I X inh H

theorem two_distance_finset_ratio_above_two_le_thirty
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (S : Finset E) (short long : ℝ) (pos : 0<short)
    (ratio : 2*short<long)
    (two : ∀ x ∈ S, ∀ y ∈ S, x≠y → dist x y=short ∨ dist x y=long) :
    S.card≤30 := by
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
  apply two_distances_ratio_above_two_le_thirty_normalized dim S.card P (short/long) rP rS
  intro i j ne
  dsimp [P]
  rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lpos),←dist_eq_norm]
  rcases two _ (e i).property _ (e j).property (diff i j ne) with h|h
  · left
    rw [h,div_eq_mul_inv,mul_comm]
  · right
    rw [h,inv_mul_cancel₀ lpos.ne']

#print axioms two_distance_finset_ratio_above_two_le_thirty
end SWSixFiniteFM

end TruthMines.FewDistances.FiniteRatio
