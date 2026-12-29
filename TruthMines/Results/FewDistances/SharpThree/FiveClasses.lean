module

public import TruthMines.Results.FewDistances.SharpThree.Barycentric
public import TruthMines.Results.FewDistances.SharpThree.SquareSections
public import TruthMines.Results.FewDistances.FiniteRatio.Assembly

/-!
# The five-class bound and the maximal-chart exchange.
-/

@[expose] public section

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.FiniteRatio.SWSixFiniteGeom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E} {r : ℝ}

theorem three_half_open_rays_card_le_four
    (C : Finset E) (r : ℝ) (base : E) (u : Fin 3→E)
    (unit : ∀ k,‖u k‖=1)
    (short : ∀ p∈C,∀ q∈C,p≠q → ‖p-q‖=r)
    (cover : ∀ p∈C,p=base ∨ ∃ k : Fin 3,∃ a : ℝ,0<a ∧ a≤r ∧ p=base+a • u k) :
    C.card≤4 := by
  classical
  let P (k : Fin 3) := C.filter (fun p=>∃ a : ℝ,0<a ∧ a≤r ∧ p=base+a • u k)
  have one (k : Fin 3) : (P k).card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨pC,a,a0,ar,pa⟩ := Finset.mem_filter.mp hp
    obtain ⟨qC,b,b0,br,qb⟩ := Finset.mem_filter.mp hq
    by_contra ne
    have H := short p pC q qC ne
    rw [pa,qb,show base+a • u k-(base+b • u k)=(a-b) • u k by module,
      norm_smul,Real.norm_eq_abs,unit k,mul_one] at H
    have Q : |a-b|<r := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  have sub : C⊆insert base ((P 0∪P 1)∪P 2) := by
    intro p hp
    rcases cover p hp with rfl|⟨k,a,a0,ar,pa⟩
    · simp
    · have H : p∈P k := Finset.mem_filter.mpr ⟨hp,⟨a,a0,ar,pa⟩⟩
      fin_cases k
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ (show p∈P 0 from H)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ (show p∈P 1 from H)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (show p∈P 2 from H))
  calc
    _ ≤ (insert base ((P 0∪P 1)∪P 2)).card := Finset.card_le_card sub
    _ ≤ ((P 0∪P 1)∪P 2).card+1 := Finset.card_insert_le ..
    _ ≤ 4 := by
      have X := Finset.card_union_le (P 0) (P 1)
      have Y := Finset.card_union_le (P 0∪P 1) (P 2)
      linarith [one 0,one 1,one 2]

private theorem represent_line (B : AffineBasis (Fin 4) ℝ E)
    (q : E) (i j k l : Fin 4) (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (Q : Line (fun s=>B.coord s q) i j) :
    q = B k+B l-B i+(-B.coord j q) • (B i-B j) := by
  have H := B.linear_combination_coord_eq_self q
  have E : ∑ s,B.coord s q • B s =
      B.coord i q • B i+B.coord j q • B j+B.coord k q • B k+B.coord l q • B l := by
    rw [←distinct_fills_four i j k l ij ik il jk jl kl]
    repeat' rw [Finset.sum_insert (by simp [ij,ik,il,jk,jl,kl])]
    simp
    abel
  have qk : B.coord k q=1 := Q.2.2.2.2 k ik.symm jk.symm
  have ql : B.coord l q=1 := Q.2.2.2.2 l il.symm jl.symm
  rw [E,qk,ql,one_smul,one_smul] at H
  have C : B.coord i q=-1-B.coord j q := by linarith [Q.2.2.2.1]
  rw [C] at H
  linear_combination (norm := module) -H

private theorem represent_apex_ray (B : AffineBasis (Fin 4) ℝ E)
    (q : E) (i j k l : Fin 4) (ij : i≠j) (ik : i≠k) (il : i≠l)
    (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (qi : B.coord i q= -1) (ql : B.coord l q=1) :
    q = B k+B l-B i+(B.coord j q) • (B j-B k) := by
  have H := B.linear_combination_coord_eq_self q
  have E : ∑ s,B.coord s q • B s =
      B.coord i q • B i+B.coord j q • B j+B.coord k q • B k+B.coord l q • B l := by
    rw [←distinct_fills_four i j k l ij ik il jk jl kl]
    repeat' rw [Finset.sum_insert (by simp [ij,ik,il,jk,jl,kl])]
    simp
    abel
  have m := B.sum_coord_apply_eq_one q
  rw [sum_four _ i j k l ij ik il jk jl kl,qi,ql] at m
  have kk : B.coord k q=1-B.coord j q := by linarith
  rw [E,qi,ql,kk] at H
  linear_combination (norm := module) -H

theorem ChartFrame.line_case_card_le_four (h : ChartFrame B S C r)
    (p : E) (hp : p∈C) (i j : Fin 4) (P : Line (fun k=>B.coord k p) i j) :
    C.card≤4 := by
  classical
  obtain ⟨k,l,ik,il,jk,jl,kl⟩ := two_others i j P.1
  let p0 := B k+B l-B i
  have qL (q : E) (hq : q∈C) (Q : ∃ I J,Line (fun s=>B.coord s q) I J) :
      Line (fun s=>B.coord s q) i j := by
    obtain ⟨I,J,Q⟩ := Q
    exact h.line_members_same_negative_pair hp hq P Q
  have rL (q : E) (Q : Line (fun s=>B.coord s q) i j) :
      q=p0+(-B.coord j q) • (B i-B j) :=
    represent_line B q i j k l P.1 ik il jk jl kl Q
  by_cases has : ∃ x∈C,∃ m,Apex (fun s=>B.coord s x) m
  · obtain ⟨x,hx,m,M⟩ := has
    have related := h.apex_meets_line_only_at_related_index hx hp M P
    by_contra! high
    -- Orient the two negative anchors so that the apex index is the first one.
    suffices oriented : ∀ (i j k l : Fin 4), (ij : i≠j) → (ik : i≠k) → (il : i≠l) →
        (jk : j≠k) → (jl : j≠l) → (kl : k≠l) →
        Line (fun s=>B.coord s p) i j → Apex (fun s=>B.coord s x) i → False by
      rcases related with eq|eq
      · exact oriented i j k l P.1 ik il jk jl kl P (eq ▸ M)
      · have PP : Line (fun s=>B.coord s p) j i := ⟨P.1.symm,P.2.2.1,P.2.1,
          by linarith [P.2.2.2.1],fun a A D=>P.2.2.2.2 _ D A⟩
        exact oriented j i k l P.1.symm jk jl ik il kl PP (eq ▸ M)
    intro I J K L IJ IK IL JK JL KL PP MM
    let base := B K+B L-B I
    let dirs : Fin 3→E := ![B J-B K,B J-B L,B I-B J]
    have du (b : Fin 3) : ‖dirs b‖=1 := by
      fin_cases b <;> simp [dirs,h.bl,JK,JL,IJ]
    have pk := (h.line_forces_nonnegative_coordinate hp IJ IK IL JK JL KL PP).2
    have pl := (h.line_forces_nonnegative_coordinate hp IJ IL IK JL JK KL.symm PP).2
    have forms (y : E) (hy : y∈C) (A : Apex (fun s=>B.coord s y) I) :
        ∃ b : Fin 3, b≠2 ∧ ∃ a : ℝ,0≤a ∧ a≤r ∧ y=base+a • dirs b := by
      obtain ⟨f,F,fy,fj,all,_⟩ := h.long_anchor_support hy J
      obtain ⟨yi,or⟩ := apex_line_locks_at_outer_rays _ _ f I J K L IJ IK IL JK JL KL A PP F
        fj fy (all _ (h.subset hp)).2
      have n : 0≤B.coord J y := by linarith [(A.2.2 J IJ.symm).1,yi]
      have ne : y≠p := by
        intro H
        rw [H] at n
        exact (not_lt_of_ge n) PP.2.2.1
      have d := h.short y hy p hp ne
      rcases or with q|q
      · have z := represent_apex_ray B y I J L K IJ IL IK JL JK KL.symm yi q
        have m := B.sum_coord_apply_eq_one y
        change (∑ k,B.coord k y)=1 at m
        rw [sum_four _ I J K L IJ IK IL JK JL KL,yi,q] at m
        have H := pl y p
        have pl1 : B.coord L p=1 := PP.2.2.2.2 L IL.symm JL.symm
        rw [pl1,d] at H
        have c : B.coord J y≤r := by linarith [(abs_le.mp H).1]
        refine ⟨1,by decide,_,n,c,?_⟩
        dsimp [base,dirs]
        linear_combination (norm := module) z
      · have z := represent_apex_ray B y I J K L IJ IK IL JK JL KL yi q
        have m := B.sum_coord_apply_eq_one y
        change (∑ k,B.coord k y)=1 at m
        rw [sum_four _ I J K L IJ IK IL JK JL KL,yi,q] at m
        have H := pk y p
        have pk1 : B.coord K p=1 := PP.2.2.2.2 K IK.symm JK.symm
        rw [pk1,d] at H
        have c : B.coord J y≤r := by linarith [(abs_le.mp H).1]
        exact ⟨0,by decide,_,n,c,z⟩
    obtain ⟨b,bne,a,a0,ar,xr⟩ := forms x hx MM
    have linear (q : E) (hq : q∈C) (Q : Line (fun s=>B.coord s q) I J) :
        ∃ a : ℝ,0<a ∧ a≤r ∧ q=base+a • dirs 2 := by
      let s := -B.coord J q
      have sp : 0<s := neg_pos.mpr Q.2.2.1
      have qr : q=base+s • dirs 2 := represent_line B q I J K L IJ IK IL JK JL KL Q
      obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ (B J-B I)
      have fe' : f (B J-B I)=1 := fe.trans (h.bl _ _ IJ.symm)
      have fd : f (dirs 2)= -1 := by
        change f (B I-B J)=_
        rw [←neg_sub,f.map_neg,fe']
      have fl (p q : E) : f (p-q)≤‖p-q‖ := by
        have V := (le_abs_self (f (p-q))).trans
          ((Real.norm_eq_abs (f (p-q))) ▸ f.le_opNorm (p-q))
        exact V.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right fn (norm_nonneg _))
      have fu : 0≤f (dirs b) := by
        have bf : b=0 ∨ b=1 := by
          have h0 : ∀ j : Fin 3,j≠2 → j=0 ∨ j=1 := by decide
          exact h0 b bne
        rcases bf with rfl|rfl
        · have H := fl (B K) (B I)
          rw [h.bl _ _ IK.symm] at H
          change 0≤f (B J-B K)
          simp only [map_sub] at fe' H ⊢
          linarith
        · have H := fl (B L) (B I)
          rw [h.bl _ _ IL.symm] at H
          change 0≤f (B J-B L)
          simp only [map_sub] at fe' H ⊢
          linarith
      have ne : x≠q := by
        intro E
        have T := (MM.2.2 J IJ.symm).1
        rw [E] at T
        have Fx : -B.coord I x≤1 := MM.2.1
        have F : -B.coord I q≤1 := E ▸ Fx
        have Qj : B.coord J q<0 := Q.2.2.1
        dsimp at T
        linarith
      have H := fl x q
      rw [h.short x hx q hq ne, xr, qr] at H
      rw [show base+a • dirs b-(base+s • dirs 2)=a • dirs b-s • dirs 2 by module,
        map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fd] at H
      exact ⟨s,sp,by nlinarith [mul_nonneg a0 fu],qr⟩
    have cap := three_half_open_rays_card_le_four C r base dirs du h.short (by
      intro q hq
      rcases h.territory hq with ⟨m,H⟩|⟨i,j,H⟩
      · have e := h.apex_same_index hx hq MM H
        rw [←e] at H
        obtain ⟨b,bne,a,a0,ar,hr⟩ := forms q hq H
        rcases a0.eq_or_lt with az|az
        · left
          simpa [←az] using hr
        · exact Or.inr ⟨b,a,az,ar,hr⟩
      · have Q := h.line_members_same_negative_pair hp hq PP H
        obtain ⟨a,ap,ar,aq⟩ := linear q hq Q
        exact Or.inr ⟨2,a,ap,ar,aq⟩)
    omega
  · have two := line_equidistant_card_le_two C (B i-B j) r h.rp h.short (by
      intro a ha b hb
      have L (q : E) (hq : q∈C) : Line (fun s=>B.coord s q) i j := by
        rcases h.territory hq with A|D
        · exact (has ⟨q,hq,A⟩).elim
        · exact qL q hq D
      rw [rL a (L a ha),rL b (L b hb)]
      refine ⟨(-B.coord j a)-(-B.coord j b),?_⟩
      module)
    omega

end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.LargeRatio.SWSixGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : AffineBasis (Fin 4) ℝ E} {S C : Finset E} {r : ℝ}

theorem ChartFrame.pure_apex_single_or_in_plane (h : ChartFrame B S C r)
    (all : ∀ x∈C,∃ i,Apex (fun k=>B.coord k x) i) :
    C.card≤1 ∨ ∃ i,∀ x∈C,B.coord i x= -1 := by
  classical
  by_cases ne : C.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨i,I⟩ := all x hx
    have same (y : E) (hy : y∈C) : Apex (fun k=>B.coord k y) i := by
      obtain ⟨j,J⟩ := all y hy
      have Q := h.apex_same_index hx hy I J
      rwa [Q]
    by_cases small : ∃ y∈C,-B.coord i y<1
    · obtain ⟨y,hy,yt⟩ := small
      have Ay := same y hy
      have yn : 0 < -B.coord i y := by linarith [Ay.1]
      have yp (j : Fin 4) (ji : j≠i) : 0<B.coord j y := by linarith [(Ay.2.2 j ji).1]
      have equal (z : E) (hz : z∈C) : y=z := by
        have Az := same z hz
        have zn : 0 < -B.coord i z := by linarith [Az.1]
        have J := coexistence_apex_height_eq B (S : Set E) h.bm h.diam y z (h.subset hy) (h.subset hz)
          (h.long y hy) i yn zn Ay.2.1 yp
        have zp (j : Fin 4) (ji : j≠i) : 0<B.coord j z := by
          linarith [(Az.2.2 j ji).1,J.1]
        have K := coexistence_apex_height_eq B (S : Set E) h.bm h.diam z y (h.subset hz) (h.subset hy)
          (h.long z hz) i zn yn Az.2.1 zp
        exact J.2 (le_antisymm J.1 K.1) yt
      exact Or.inl (Finset.card_le_one.mpr (fun a ha b hb=>(equal a ha).symm.trans (equal b hb)))
    · right
      push Not at small
      refine ⟨i,fun y hy=>?_⟩
      linarith [small y hy,(same y hy).2.1]
  · left
    simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem affine_coord_linear_nonzero
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (i : Fin 4) :
    (B.coord i).linear≠0 := by
  intro e
  have h := (B.coord i).linear_apply_vsub (B i) (B (if i=0 then 1 else 0))
  rw [e,LinearMap.zero_apply] at h
  have ni : (if i=0 then (1 : Fin 4) else 0)≠i := by split <;> simp_all
  change (0:ℝ)=B.coord i (B i)-B.coord i (B (if i=0 then 1 else 0)) at h
  rw [AffineBasis.coord_apply_eq,AffineBasis.coord_apply_ne _ ni.symm] at h
  norm_num at h

theorem finset_constant_height_short_le_four
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (C : Finset E) (g : E→ₗ[ℝ] ℝ) (gn : g≠0) (c : ℝ)
    (const : ∀ x∈C,g x=c) (r : ℝ) (rp : 0<r)
    (short : ∀ x∈C,∀ y∈C,x≠y→‖x-y‖=r) : C.card≤4 := by
  classical
  by_cases cn : C.Nonempty
  · obtain ⟨o,ho⟩ := cn
    let W := g.ker
    have Wdim : Module.finrank ℝ W≤2 := by
      have H := g.finrank_range_add_finrank_ker
      have nz : g.range ≠ ⊥ := fun h=>gn (LinearMap.range_eq_bot.mp h)
      have rank := (Submodule.one_le_finrank_iff).2 nz
      change Module.finrank ℝ g.ker≤2
      omega
    let Y (x : C) : W := ⟨x.val-o,by change g (x.val-o)=0; rw [map_sub,const _ x.property,const _ ho,sub_self]⟩
    have Yshort (x y : C) (ne : x≠y) : ‖Y x-Y y‖=r := by
      change ‖(x.val-o)-(y.val-o)‖=r
      rw [show (x.val-o)-(y.val-o)=x.val-y.val by abel]
      exact short _ x.property _ y.property (Subtype.val_injective.ne ne)
    simpa using planar_equilateral_card_le_four Wdim Y r rp Yshort
  · simp [Finset.not_nonempty_iff_eq_empty.mp cn]

theorem affine_height_to_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : AffineBasis (Fin 4) ℝ E) (i : Fin 4) (x : E) :
    (B.coord i).linear x=B.coord i x-B.coord i 0 := by
  have h := (B.coord i).linear_apply_vsub x 0
  simpa using h

theorem ChartFrame.cap_four [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (h : ChartFrame B S C r) : C.card≤4 := by
  by_cases ex : ∃ p∈C,∃ i j,Line (fun k=>B.coord k p) i j
  · obtain ⟨p,hp,i,j,P⟩ := ex
    exact h.line_case_card_le_four p hp i j P
  · have all (p : E) (hp : p∈C) : ∃ i,Apex (fun k=>B.coord k p) i := by
      rcases h.territory hp with A|⟨i,j,J⟩
      · exact A
      · exact (ex ⟨p,hp,i,j,J⟩).elim
    rcases h.pure_apex_single_or_in_plane all with unit|⟨i,I⟩
    · exact unit.trans (by decide)
    · apply finset_constant_height_short_le_four dim C (B.coord i).linear
        (affine_coord_linear_nonzero B i) (-1-B.coord i 0) _ r h.rp h.short
      intro p hp
      rw [affine_height_to_linear,I p hp]

theorem ChartFrame.pure_apex_card_le_three_with_large_external
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E=3)
    (h : ChartFrame B S C r)
    (all : ∀ p∈C,∃ i,Apex (fun k=>B.coord k p) i)
    (D : Finset E) (Dc : 5≤D.card)
    (Dshort : ∀ p∈D,∀ q∈D,p≠q→‖p-q‖=r)
    (CD : ∀ p∈D,∀ q∈C,‖p-q‖=1) : C.card≤3 := by
  classical
  rcases h.pure_apex_single_or_in_plane all with U|⟨i,I⟩
  · exact U.trans (by decide)
  · by_contra! big
    let a := (Fintype.equivFin C).symm ∘
      (Fin.castLE (show 4≤Fintype.card C by simpa using (show 4≤C.card by omega)))
    let b := (Fintype.equivFin D).symm ∘
      (Fin.castLE (show 5≤Fintype.card D by simpa using Dc))
    have ai : Function.Injective a := (Fintype.equivFin C).symm.injective.comp (Fin.castLE_injective _)
    have bi : Function.Injective b := (Fintype.equivFin D).symm.injective.comp (Fin.castLE_injective _)
    apply planar_short_square_excludes_large_external_class dim (B.coord i).linear
      (affine_coord_linear_nonzero B i) (fun j=>(a j).val) (fun j=>(b j).val)
      (-1-B.coord i 0) r h.rp h.rs
    · intro j
      rw [affine_height_to_linear,I _ (a j).property]
    · intro j k ne
      exact h.short _ (a j).property _ (a k).property (Subtype.val_injective.ne (ai.ne ne))
    · intro j k ne
      exact Dshort _ (b j).property _ (b k).property (Subtype.val_injective.ne (bi.ne ne))
    · intro j k
      exact CD _ (b j).property _ (a k).property

end TruthMines.FewDistances.FiniteRatio.SWFive

namespace TruthMines.FewDistances.FiniteRatio.SWFive
open TruthMines.FewDistances.FiniteRatio.SWSixFiniteFM

theorem five_classes_of_size_at_most_six_le_twenty_five
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (C : Fin 5→Finset E) (nonempty : ∀ i,(C i).Nonempty)
    (r : ℝ) (rp : 0<r) (rs : r<1/2)
    (size : ∀ i,(C i).card≤6)
    (short : ∀ i,∀ x∈C i,∀ y∈C i,x≠y→‖x-y‖=r)
    (long : ∀ i j,i≠j→∀ x∈C i,∀ y∈C j,‖x-y‖=1) :
    (∑ i,(C i).card)≤25 := by
  classical
  by_contra! huge
  let S : Finset E := Finset.univ.biUnion C
  have cS (i : Fin 5) {x : E} (h : x∈C i) : x∈S :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have existsLabel (x : E) (hx : x∈S) : ∃ i,x∈C i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i,hi⟩
  let label (x : E) : Fin 5 := if hx : x∈S then Classical.choose (existsLabel x hx) else 0
  have labMem (x : E) (hx : x∈S) : x∈C (label x) := by
    simp only [label,dite_eq_left hx]
    exact Classical.choose_spec (existsLabel x hx)
  have lab (i : Fin 5) (x : E) (hx : x∈C i) : label x=i := by
    by_contra Ne
    have L := long (label x) i Ne x (labMem x (cS i hx)) x hx
    simp at L
  have DS : ∀ x∈S,∀ y∈S,‖x-y‖≤1 := by
    intro x hx y hy
    by_cases k : label x=label y
    · by_cases H : x=y
      · simp [H]
      · have hs := short (label x) x (labMem x hx) y (k ▸ labMem y hy) H
        linarith
    · exact (long _ _ k x (labMem x hx) y (labMem y hy)).le
  have sumcap (Q : Finset (Fin 5)) :
      (∑ i,(C i).card) ≤ (∑ i∈Q,(C i).card)+6*(5-Q.card) := by
    have T := Finset.sum_sdiff (Finset.subset_univ Q) (f:=fun i=>(C i).card)
    have bound : (∑ i∈Finset.univ \ Q,(C i).card)≤∑ _∈(Finset.univ \ Q),(6:ℕ) :=
      Finset.sum_le_sum fun i _=>size i
    rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ Q),Finset.card_univ] at bound
    simp at bound
    omega
  have two_other_large (a b c : Fin 5) (ab : a≠b) (ac : a≠c) (bc : b≠c) (sa : (C a).card≤4) :
      5≤(C b).card ∨ 5≤(C c).card := by
    by_contra! N
    have H := sumcap {a,b,c}
    simp [Finset.card_insert_of_notMem,ab,ac,bc] at H
    omega
  have other_large_of_three (a b : Fin 5) (ab : a≠b) (sa : (C a).card≤3) :
      5≤(C b).card := by
    have H := sumcap {a,b}
    simp [Finset.card_insert_of_notMem,ab] at H
    omega
  let D (i : Fin 4) := C i.castSucc
  obtain ⟨R,RM,RI⟩ : ∃ R : Fin 4→E,(∀ i,R i∈D i) ∧ AffineIndependent ℝ R := by
    by_contra! M
    have H := no_independent_transversal_caps_each D (fun i=>nonempty i.castSucc) r rp rs
      (fun i=>short i.castSucc) (fun a b ne=>long a.castSucc b.castSucc ((Fin.castSucc_injective 4).ne ne)) M
    let Q := (Finset.univ : Finset (Fin 5)).erase 4
    have capQ (j : Fin 5) (J : j∈Q) : (C j).card≤3 := by
      have E : j≠4 := Finset.ne_of_mem_erase J
      have lt : j.val<4 := by
        by_contra! h
        exact E (Fin.ext (by have h5 := j.isLt; omega))
      let i : Fin 4 := ⟨j.val,lt⟩
      have eq : i.castSucc=j := Fin.ext rfl
      simpa [D,eq] using H i
    have CQ : Q.card=4 := by simp [Q]
    have sub : (∑ j∈Q,(C j).card)≤∑ _∈Q,(3:ℕ) := Finset.sum_le_sum capQ
    have s := sumcap Q
    rw [Finset.sum_const,CQ] at sub
    rw [CQ] at s
    norm_num at sub s
    omega
  let A : AffineBasis (Fin 4) ℝ E := ⟨R,RI,
    (RI.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by simp [dim])⟩
  have AK (i : Fin 4) : R i∈C i.castSucc := RM i
  obtain ⟨B,M⟩ := maximal_transversal_exists S label A (fun i=>cS _ (AK i)) (by
    intro i j H
    change label (R i)=label (R j) at H
    rw [lab _ _ (AK i),lab _ _ (AK j)] at H
    exact (Fin.castSucc_injective 4) H)
  have frame (B : AffineBasis (Fin 4) ℝ E) (M : TransversalMax S label A B)
      (a : Fin 5) (miss : ∀ j,a≠label (B j)) : ChartFrame B S (C a) r := by
    have inj := M.label_injective
    refine ⟨rp,rs,fun _=>cS a,M.inside,DS,?_,?_,short a,?_⟩
    · intro i j ne
      exact long _ _ (inj.ne ne) _ (labMem _ (M.inside i)) _ (labMem _ (M.inside j))
    · intro x hx i
      exact long a _ (miss i) _ hx _ (labMem _ (M.inside i))
    · intro x hx i
      exact M.cap x (cS a hx) (by intro j; rw [lab _ _ hx]; exact miss j) i
  obtain ⟨a,miss⟩ : ∃ a : Fin 5,∀ j,a≠label (B j) := by
    by_contra! H
    have su : Function.Surjective (label ∘ B) := by
      intro a
      obtain ⟨j,e⟩ := H a
      exact ⟨j,e.symm⟩
    simpa using Fintype.card_le_of_surjective _ su
  let F := frame B M a miss
  have ca : (C a).card≤4 := F.cap_four dim
  have cannot_swap (x : E) (hx : x∈C a) (j : Fin 4) (big : 5≤(C (label (B j))).card)
      (one : |B.coord j x|=1) : False := by
    obtain ⟨B',upd,MB⟩ := M.swap x (cS a hx) (by intro k; rw [lab _ _ hx]; exact miss k) j one
    have miss' (i : Fin 4) : label (B j)≠label (B' i) := by
      rw [upd]
      by_cases H : i=j
      · subst i
        rw [Function.update_self,lab _ _ hx]
        exact (miss j).symm
      · rw [Function.update_of_ne H]
        exact M.label_injective.ne (Ne.symm H)
    have cb := (frame B' MB (label (B j)) miss').cap_four dim
    omega
  have anyTwo (i j : Fin 4) (ne : i≠j) :
      5≤(C (label (B i))).card ∨ 5≤(C (label (B j))).card :=
    two_other_large a _ _ (miss i) (miss j) (M.label_injective.ne ne) ca
  have noLine : ¬ ∃ x∈C a, ∃ i j, Line (fun k=>B.coord k x) i j := by
    rintro ⟨x,hx,i,j,L⟩
    obtain ⟨k,l,ik,il,jk,jl,kl⟩ := two_others i j L.1
    rcases anyTwo k l kl with K|L'
    · exact cannot_swap x hx k K (by have H : B.coord k x=1 := L.2.2.2.2 k ik.symm jk.symm; rw [H]; norm_num)
    · exact cannot_swap x hx l L' (by have H : B.coord l x=1 := L.2.2.2.2 l il.symm jl.symm; rw [H]; norm_num)
  have pure (x : E) (hx : x∈C a) : ∃ i,Apex (fun k=>B.coord k x) i := by
    rcases F.territory hx with A|⟨i,j,J⟩
    · exact A
    · exact (noLine ⟨x,hx,i,j,J⟩).elim
  obtain ⟨b,ab,large⟩ : ∃ b : Fin 5,a≠b ∧ 5≤(C b).card := by
    rcases anyTwo 0 1 (by decide) with B|D
    · exact ⟨_,miss 0,B⟩
    · exact ⟨_,miss 1,D⟩
  have ca3 := F.pure_apex_card_le_three_with_large_external dim pure (C b) large
    (short b) (long b a ab.symm)
  rcases F.pure_apex_single_or_in_plane pure with one|⟨j,J⟩
  · have H := sumcap {a}
    simp at H
    omega
  · obtain ⟨x,hx⟩ := nonempty a
    exact cannot_swap x hx j (other_large_of_three a _ (miss j) ca3) (by rw [J x hx]; norm_num)

end TruthMines.FewDistances.FiniteRatio.SWFive
