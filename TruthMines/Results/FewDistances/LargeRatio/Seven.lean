module

public import TruthMines.Results.FewDistances.LargeRatio.PrismGeometry

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWSeven
open SWSixGeometry SWPrismGeometry
section FacetBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem three_facets_at_pair_impossible [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E) (p q r s t : Fin 7)
    (inj : Function.Injective P) (pq : p≠q)
    (sp : s∉({p,q,r} : Finset (Fin 7))) (tp : t∉({p,q,r} : Finset (Fin 7)))
    (rp : r∉({p,q,s} : Finset (Fin 7))) (ts : t∉({p,q,s} : Finset (Fin 7)))
    (rt : r∉({p,q,t} : Finset (Fin 7))) (st : s∉({p,q,t} : Finset (Fin 7)))
    (R : StrictFacet P {p,q,r}) (S : StrictFacet P {p,q,s}) (T : StrictFacet P {p,q,t}) :
    False := by
  obtain ⟨fr,mr,er,pr⟩ := R
  obtain ⟨fs,ms,es,ps⟩ := S
  obtain ⟨ft,mt,et,pt⟩ := T
  have eval (f : E →ₗ[ℝ] ℝ) (i) : f (P i-P p)=f (P i)-f (P p) := map_sub f _ _
  let X : Fin 4 → E := ![P q-P p,P r-P p,P s-P p,P t-P p]
  have dep : ¬ LinearIndependent ℝ X := by
    intro H
    have C := H.fintype_card_le_finrank
    rw [dim,Fintype.card_fin] at C
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨a,az,j,jne⟩ := dep
  have ar : a 2 * (fr (P s)-mr)+a 3 * (fr (P t)-mr)=0 := by
    have H := congrArg fr az
    rw [map_sum,Fin.sum_univ_four] at H
    simp [X,map_smul,smul_eq_mul,map_sub,er p (by simp),er q (by simp),er r (by simp)] at H
    exact H
  have ass : a 1 * (fs (P r)-ms)+a 3 * (fs (P t)-ms)=0 := by
    have H := congrArg fs az
    rw [map_sum,Fin.sum_univ_four] at H
    simp [X,map_smul,smul_eq_mul,map_sub,es p (by simp),es q (by simp),es s (by simp)] at H
    exact H
  have aT : a 1 * (ft (P r)-mt)+a 2 * (ft (P s)-mt)=0 := by
    have H := congrArg ft az
    rw [map_sum,Fin.sum_univ_four] at H
    simp [X,map_smul,smul_eq_mul,map_sub,et p (by simp),et q (by simp),et t (by simp)] at H
    exact H
  have K := sub_pos.mpr (pr s sp)
  have L := sub_pos.mpr (pr t tp)
  have M := sub_pos.mpr (ps r rp)
  have N := sub_pos.mpr (ps t ts)
  have U := sub_pos.mpr (pt r rt)
  have V := sub_pos.mpr (pt s st)
  have z3 : a 3=0 := by
    rcases lt_trichotomy (a 3) 0 with h | h | h
    · have a1 : 0<a 1 := by
        by_contra! h1
        linarith [mul_nonpos_of_nonpos_of_nonneg h1 M.le,mul_neg_of_neg_of_pos h N]
      have a2 : 0<a 2 := by
        by_contra! h2
        linarith [mul_nonpos_of_nonpos_of_nonneg h2 K.le,mul_neg_of_neg_of_pos h L]
      linarith [mul_pos a1 U,mul_pos a2 V]
    · exact h
    · have a1 : a 1<0 := by
        by_contra! h1
        linarith [mul_nonneg h1 M.le,mul_pos h N]
      have a2 : a 2<0 := by
        by_contra! h2
        linarith [mul_nonneg h2 K.le,mul_pos h L]
      linarith [mul_neg_of_neg_of_pos a1 U,mul_neg_of_neg_of_pos a2 V]
  have z1 : a 1=0 := by
    rw [z3,zero_mul,add_zero] at ass
    exact (mul_eq_zero.mp ass).resolve_right M.ne'
  have z2 : a 2=0 := by
    rw [z3,zero_mul,add_zero] at ar
    exact (mul_eq_zero.mp ar).resolve_right K.ne'
  have z0 : a 0=0 := by
    rw [Fin.sum_univ_four] at az
    simp [X,z1,z2,z3] at az
    exact az.resolve_right (sub_ne_zero.mpr (inj.ne pq.symm))
  apply jne
  fin_cases j <;> assumption

end FacetBasic
theorem strict_facet_pair_from_two
    {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Fin 7 → E)
    (T U : Finset (Fin 7)) (hT : StrictFacet P T) (hU : StrictFacet P U) :
    StrictFacet P (T∩U) := by
  obtain ⟨f,a,fe,fp⟩ := hT
  obtain ⟨g,b,ge,gp⟩ := hU
  refine ⟨f+g,a+b,?_,?_⟩
  · intro i hi
    rcases Finset.mem_inter.mp hi with ⟨h1,h2⟩
    simp [fe i h1,ge i h2]
  · intro i hi
    change a+b<f (P i)+g (P i)
    by_cases x : i∈T <;> by_cases y : i∈U
    · exact (hi (Finset.mem_inter.mpr ⟨x,y⟩)).elim
    · rw [fe _ x]
      linarith [gp i y]
    · rw [ge _ y]
      linarith [fp i x]
    · exact add_lt_add (fp _ x) (gp _ y)

theorem some_pair_not_exposed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (L : ∀ i j, i≠j → ‖P i-P j‖=1) :
    ∃ p q : Fin 7, p≠q ∧ ¬ StrictFacet P {p,q} := by
  classical
  let e : Fin 5 → Fin 7 := Fin.castLE (by decide)
  have ei : Function.Injective e := fun a b h => Fin.ext (congrArg (fun t : Fin 7 => t.val) h)
  let X : Fin 4 → E := fun i => P (e i.succ)-P (e 0)
  have dep : ¬ LinearIndependent ℝ X := by
    intro H
    have C := H.fintype_card_le_finrank
    rw [dim,Fintype.card_fin] at C
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push_neg at dep
  obtain ⟨a,az,j,ane⟩ := dep
  let w : Fin 5 → ℝ := Fin.cases (-∑ i,a i) a
  have sw : ∑ i,w i=0 := by rw [Fin.sum_univ_succ]; simp [w]
  have mz : ∑ i,w i • P (e i)=0 := by
    dsimp [X] at az
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,sub_eq_zero] at az
    rw [Fin.sum_univ_succ]
    simp [w,az,neg_smul]
  have nz : ∃ i,w i≠0 := ⟨j.succ,ane⟩
  have choose_two : ∃ y : Fin 5 → ℝ,
      (∑ i,y i=0) ∧ (∑ i,y i • P (e i)=0) ∧ (positiveIndices y).card=2 := by
    have signs := affine_sign_has_two_each w sw nz (fun p q ppos qneg =>
      equilateral_affine_opposite_weight_bound (P ∘ e) w sw mz
        (fun u v ne => L _ _ (ei.ne ne)) p q ppos qneg)
    have disj : Disjoint (positiveIndices w) (negativeIndices w) := by
      apply Finset.disjoint_left.mpr
      intro i hp hn
      simp [positiveIndices,negativeIndices] at hp hn
      linarith
    have sumP := Finset.card_union_of_disjoint disj
    have U : ((positiveIndices w) ∪ (negativeIndices w)).card≤5 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    by_cases h : (positiveIndices w).card=2
    · exact ⟨w,sw,mz,h⟩
    · use fun i => -w i
      have negE : positiveIndices (fun i => -w i) = negativeIndices w := by
        ext i
        simp [positiveIndices,negativeIndices]
      rw [negE]
      refine ⟨by simp [Finset.sum_neg_distrib,sw],by simp [neg_smul,Finset.sum_neg_distrib,mz],?_⟩
      omega
  obtain ⟨y,ys,ym,ycard⟩ := choose_two
  obtain ⟨i,j,ij,J⟩ := Finset.card_eq_two.mp ycard
  refine ⟨e i,e j,ei.ne ij,?_⟩
  rintro ⟨f,m,fe,fp⟩
  have H (k : Fin 5) : y k*(f (P (e k))-m)≤0 := by
    by_cases hk : e k∈({e i,e j} : Finset (Fin 7))
    · rw [fe _ hk,sub_self,mul_zero]
    · have sign : y k≤0 := by
        by_contra! pos
        have Mem : k ∈ positiveIndices y := by simpa [positiveIndices] using pos
        rw [J] at Mem
        apply hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at Mem ⊢
        exact Mem.imp (congrArg e) (congrArg e)
      exact mul_nonpos_of_nonpos_of_nonneg sign (sub_nonneg.mpr (fp _ hk).le)
  have Y : ∃ k : Fin 5, y k*(f (P (e k))-m)<0 := by
    have neg : ∃ k,y k<0 := by
      by_contra! H0
      have ip : 0<y i := by
        have hi : i ∈ positiveIndices y := by rw [J]; simp
        simpa [positiveIndices] using hi
      have G : (∑ k : Fin 5,(0:ℝ)) < ∑ k,y k :=
        Finset.sum_lt_sum (fun k _ => H0 k) ⟨i,Finset.mem_univ _,ip⟩
      simpa [ys] using G
    obtain ⟨k,kneg⟩ := neg
    have No : e k∉({e i,e j} : Finset (Fin 7)) := by
      intro hk
      have mem : k ∈ positiveIndices y := by
        rw [J]
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
        exact hk.imp (fun q => ei q) (fun q => ei q)
      simp [positiveIndices] at mem
      linarith
    exact ⟨k,mul_neg_of_neg_of_pos kneg (sub_pos.mpr (fp _ No))⟩
  obtain ⟨k,hk⟩ := Y
  have D := Finset.sum_lt_sum (fun i _ => H i) ⟨k,Finset.mem_univ _,hk⟩
  have F := congrArg f ym
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at F
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,F,ys,zero_mul,sub_zero,Finset.sum_const_zero,lt_self_iff_false] at D



theorem facet_erase_two
    (T : Finset (Fin 7)) (c : T.card=3) (p q : Fin 7)
    (pq : p≠q) (hp : p∈T) (hq : q∈T) :
    ∃ r, r≠p ∧ r≠q ∧ T={p,q,r} := by
  have Q : q∈T.erase p := Finset.mem_erase.mpr ⟨Ne.symm pq,hq⟩
  have Eq : ((T.erase p).erase q).card=1 := by
    rw [Finset.card_erase_of_mem Q,Finset.card_erase_of_mem hp,c]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp Eq
  have rm : r∈(T.erase p).erase q := by rw [hr];simp
  have rq := (Finset.mem_erase.mp rm).1
  have rp := (Finset.mem_erase.mp (Finset.mem_erase.mp rm).2).1
  refine ⟨r,rp,rq,?_⟩
  have H := congrArg (fun K : Finset (Fin 7) => insert p (insert q K)) hr
  rw [Finset.insert_erase Q,Finset.insert_erase hp] at H
  exact H

theorem strict_triangles_lt_fourteen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (L : ∀ i j, i≠j → ‖P i-P j‖=1) (F : Finset (Finset (Fin 7)))
    (cardF : ∀ T∈F, T.card=3) (expose : ∀ T∈F, StrictFacet P T) :
    F.card < 14 := by
  classical
  have inj : Function.Injective P := by
    intro i j e
    by_contra h
    simpa [e] using L _ _ h
  let B := (Finset.univ : Finset (Fin 7)).powersetCard 2
  let W (Q : Finset (Fin 7)) := (F.filter fun T => Q⊆T).card
  have B21 : B.card=21 := by decide
  have pair_of (Q : Finset (Fin 7)) (hq : Q∈B) : ∃ p q,p≠q ∧ Q={p,q} :=
    Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
  have two (Q) (hQ : Q∈B) : W Q≤2 := by
    by_contra! gt
    obtain ⟨p,q,pq,rfl⟩ := pair_of Q hQ
    obtain ⟨R,hR,S,hS,T,hT,rs,rt,st⟩ := Finset.two_lt_card.mp gt
    rcases Finset.mem_filter.mp hR with ⟨Rin,Rs⟩
    rcases Finset.mem_filter.mp hS with ⟨Sin,Ss⟩
    rcases Finset.mem_filter.mp hT with ⟨Tin,Ts⟩
    obtain ⟨r,rp,rq,rfl⟩ := facet_erase_two R (cardF _ Rin) p q pq (Rs (by simp)) (Rs (by simp))
    obtain ⟨s,sp,sq,rfl⟩ := facet_erase_two S (cardF _ Sin) p q pq (Ss (by simp)) (Ss (by simp))
    obtain ⟨t,tp,tq,rfl⟩ := facet_erase_two T (cardF _ Tin) p q pq (Ts (by simp)) (Ts (by simp))
    have r_s : r≠s := fun e => rs (by rw [e])
    have r_t : r≠t := fun e => rt (by rw [e])
    have s_t : s≠t := fun e => st (by rw [e])
    exact three_facets_at_pair_impossible dim P p q r s t inj pq
      (by simp [sp,sq,Ne.symm r_s]) (by simp [tp,tq,Ne.symm r_t])
      (by simp [rp,rq,r_s]) (by simp [tp,tq,Ne.symm s_t])
      (by simp [rp,rq,r_t]) (by simp [sp,sq,s_t])
      (expose _ Rin) (expose _ Sin) (expose _ Tin)
  obtain ⟨p,q,pq,NO⟩ := some_pair_not_exposed dim P L
  let Q : Finset (Fin 7) := {p,q}
  have Qin : Q∈B := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_eq_two.mpr ⟨p,q,pq,rfl⟩⟩
  have one : W Q≤1 := by
    by_contra! gt
    obtain ⟨R,hR,S,hS,rs⟩ := Finset.one_lt_card.mp gt
    rcases Finset.mem_filter.mp hR with ⟨Rin,Rs⟩
    rcases Finset.mem_filter.mp hS with ⟨Sin,Ss⟩
    obtain ⟨r,rp,rq,rfl⟩ := facet_erase_two R (cardF _ Rin) p q pq (Rs (by simp [Q])) (Rs (by simp [Q]))
    obtain ⟨s,sp,sq,rfl⟩ := facet_erase_two S (cardF _ Sin) p q pq (Ss (by simp [Q])) (Ss (by simp [Q]))
    have r_s : r≠s := fun e => rs (by rw [e])
    apply NO
    have H := strict_facet_pair_from_two P _ _ (expose _ Rin) (expose _ Sin)
    have Eq : ({p,q,r} : Finset (Fin 7))∩{p,q,s}={p,q} := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨h1,h2⟩
        rcases h1 with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        rcases h2 with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr h2
        exact (r_s (h1.symm.trans h2)).elim
      · rintro (h|h)
        · exact ⟨Or.inl h,Or.inl h⟩
        · exact ⟨Or.inr (Or.inl h),Or.inr (Or.inl h)⟩
    rwa [Eq] at H
  have B20 : (B.erase Q).card=20 := by rw [Finset.card_erase_of_mem Qin,B21]
  have low : ∑ q'∈B.erase Q,W q'≤40 :=
    (Finset.sum_le_sum (fun i hi => two i (Finset.mem_of_mem_erase hi))).trans (by simp [B20])
  have inc : ∑ Q∈B,W Q = 3 * F.card := by
    simp only [W,Finset.card_filter]
    rw [Finset.sum_comm]
    have oneT (T : Finset (Fin 7)) (ht : T∈F) : (∑ Q∈B,if Q⊆T then 1 else 0)=3 := by
      rw [←Finset.card_filter]
      have Eq : B.filter (fun Q => Q⊆T)=T.powersetCard 2 := by
        ext Q
        simp [Finset.mem_filter,Finset.mem_powersetCard,B]
        tauto
      rw [Eq,Finset.card_powersetCard,cardF _ ht]
      decide
    rw [Finset.sum_congr rfl oneT]
    simp [Nat.mul_comm]
  have S := Finset.sum_erase_add B W Qin
  omega


/-- Two normalized height functions with the same strict triangular zero
layer agree. No incidence or inequality of polytope graphs is needed. -/
theorem normalized_height_unique_on_triangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (T : Finset (Fin 7)) (card : T.card=3)
    (f g : E →ₗ[ℝ] ℝ) (a b : ℝ)
    (Zf : ∀ i∈T, f (P i)+a=0) (Zg : ∀ i∈T, g (P i)+b=0)
    (Rf : ∀ i, 0≤f (P i)+a ∧ f (P i)+a≤1)
    (Rg : ∀ i, 0≤g (P i)+b ∧ g (P i)+b≤1)
    (Of : ∃ i,f (P i)+a=1) (Og : ∃ i,g (P i)+b=1) :
    ∀ i,f (P i)+a=g (P i)+b := by
  classical
  obtain ⟨p,q,r,pq,pr,qr,Eq⟩ := Finset.card_eq_three.mp card
  have pm : p∈T := by simp [Eq]
  have qm : q∈T := by simp [Eq]
  have rm : r∈T := by simp [Eq]
  obtain ⟨i,Hi⟩ := Of
  obtain ⟨j,Hj⟩ := Og
  let u := P i-P p
  let v := P q-P p
  let w := P r-P p
  have fu : f u=1 := by dsimp [u]; rw [map_sub]; linarith [Zf p pm]
  have fv : f v=0 := by dsimp [v]; rw [map_sub]; linarith [Zf p pm,Zf q qm]
  have fw : f w=0 := by dsimp [w]; rw [map_sub]; linarith [Zf p pm,Zf r rm]
  have gv : g v=0 := by dsimp [v]; rw [map_sub]; linarith [Zg p pm,Zg q qm]
  have gw : g w=0 := by dsimp [w]; rw [map_sub]; linarith [Zg p pm,Zg r rm]
  let V : Fin 3 → E := ![u,v,w]
  have ind : LinearIndependent ℝ V := by
    rw [Fintype.linearIndependent_iff]
    intro c cz
    rw [Fin.sum_univ_three] at cz
    change c 0 • u+c 1 • v+c 2 • w=0 at cz
    have H := congrArg f cz
    simp [map_add,map_smul,smul_eq_mul,fu,fv,fw] at H
    have M : c 1 • v+c 2 • w=0 := by simpa [H] using cz
    have L : LinearIndependent ℝ (![w,v] : Fin 2 → E) := by
      rw [linearIndependent_fin2]
      constructor
      · intro vz
        change v=0 at vz
        have A := U q p pq.symm
        rw [show P q-P p=v from rfl,vz,norm_zero] at A
        norm_num at A
      · intro t hr
        have bad := equilateral_triple_not_collinear (P p) (P q) (P r)
          (U q p pq.symm) (U r p pr.symm) (U r q qr.symm) t
        exact bad hr.symm
    have B : ∑ k : Fin 2, (![c 2,c 1] : Fin 2 → ℝ) k • (![w,v] : Fin 2 → E) k=0 := by
      rw [Fin.sum_univ_two]
      change c 2 • w+c 1 • v=0
      rwa [add_comm]
    have W := (Fintype.linearIndependent_iff.mp L) _ B
    intro k
    fin_cases k
    · exact H
    · exact W 1
    · exact W 0
  let B := basisOfLinearIndependentOfCardEqFinrank ind (by simpa [dim])
  have Be (k) : B k=V k := coe_basisOfLinearIndependentOfCardEqFinrank ind _ ▸ rfl
  have eq (y : E) : g y=f y*g u := by
    have Hr (k : Fin 3) : g (B k)=f (B k)*g u := by
      rw [Be]
      fin_cases k <;> simp [V,fu,fv,fw,gv,gw]
    let h : E →ₗ[ℝ] ℝ := g-(g u) • f
    have hz : h=0 := by
      apply B.ext
      intro k
      change g (B k)-g u*f (B k)=0
      rw [Hr]
      ring
    have H := DFunLike.congr_fun hz y
    change g y-g u*f y=0 at H
    linarith
  have Ex (k) : g (P k)+b=(f (P k)+a)*g u := by
    have X := eq (P k-P p)
    rw [map_sub,map_sub] at X
    linear_combination X + Zg p pm - (g u)*Zf p pm
  have Gu : g u≤1 := by simpa [Ex i,Hi] using (Rg i).2
  have A : 0≤f (P j)+a := (Rf j).1
  have B' := (Rf j).2
  have C := Ex j
  rw [Hj] at C
  have gu : g u=1 := by
    have Gpos : 0≤g u := by
      by_contra! N
      have N' := mul_nonpos_of_nonneg_of_nonpos A N.le
      linarith
    exact le_antisymm Gu (by linarith [mul_le_mul_of_nonneg_right B' Gpos])
  intro k
  simpa [gu] using (Ex k).symm


/-- In the absence of a supporting four-point plane, indexed two-level
deletions with a norm-bounded height give fourteen distinct triangles. -/
theorem four_face_from_all_supported_deletions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (T : Fin 7 → Bool → Finset (Fin 7))
    (F : Fin 7 → Bool → E →ₗ[ℝ] ℝ) (b : Fin 7 → Bool → ℝ)
    (card : ∀ i s,(T i s).card=3)
    (part : ∀ i s j, j∈T i s ↔ j≠i ∧ F i s (P j)+b i s=0)
    (zeroOne : ∀ i s j,j≠i → F i s (P j)+b i s=0 ∨ F i s (P j)+b i s=1)
    (support : ∀ i s x, |F i s x|≤‖x‖)
    (opp : ∀ i s j, F i (!s) (P j)+b i (!s)=1-(F i s (P j)+b i s)) :
    ∃ Q : Finset (Fin 7), Q.card=4 ∧ StrictFacet P Q := by
  classical
  have one (i s) : ∃ j,j≠i ∧ F i s (P j)+b i s=1 := by
    have NE : (T i (!s)).Nonempty := Finset.card_pos.mp (by rw [card]; decide)
    obtain ⟨j,hj⟩ := NE
    rcases (part i (!s) j).mp hj with ⟨N,Z⟩
    rw [opp] at Z
    exact ⟨j,N,by linarith⟩
  have range (i s j) : 0≤F i s (P j)+b i s ∧ F i s (P j)+b i s≤1 := by
    have Z : (T i s).Nonempty := Finset.card_pos.mp (by rw [card]; decide)
    obtain ⟨p,pm⟩ := Z
    obtain ⟨q,qn,qo⟩ := one i s
    have p0 := ((part i s p).mp pm).2
    have absB (u v : Fin 7) : |F i s (P u-P v)|≤1 := by
      by_cases N : u=v
      · simp [N]
      · exact (support i s _).trans (U _ _ N).le
    have low := absB q j
    have hi := absB j p
    rw [map_sub] at low hi
    have l1 := (le_abs_self _).trans low
    have l2 := (le_abs_self _).trans hi
    exact ⟨by linarith,by linarith⟩
  by_contra! no
  have pos (i s) : 0<F i s (P i)+b i s := by
    by_contra! le0
    have eq0 : F i s (P i)+b i s=0 := le_antisymm le0 (range i s i).1
    have Not : i∉T i s := fun H => ((part i s i).mp H).1 rfl
    apply no (insert i (T i s)) (by rw [Finset.card_insert_of_notMem Not,card])
    refine ⟨F i s,-b i s,?_,?_⟩
    · intro j H
      rcases Finset.mem_insert.mp H with rfl | H
      · linarith
      · linarith [((part i s j).mp H).2]
    · intro j N
      have jni : j≠i := fun eq=>N (by simp [eq])
      have NH : j∉T i s := fun z=>N (Finset.mem_insert_of_mem z)
      rcases zeroOne i s j jni with z | z
      · exact (NH ((part i s j).mpr ⟨jni,z⟩)).elim
      · linarith
  have less (i s) : F i s (P i)+b i s<1 := by linarith [pos i (!s),opp i s i]
  have exposer (i s) : StrictFacet P (T i s) := by
    refine ⟨F i s,-b i s,?_,?_⟩
    · intro j H
      linarith [((part i s j).mp H).2]
    · intro j H
      by_cases eq : j=i
      · rw [eq]
        linarith [pos i s]
      rcases zeroOne i s j eq with z | z
      · exact (H ((part i s j).mpr ⟨eq,z⟩)).elim
      · linarith
  let G (v : Fin 7 × Bool) := T v.1 v.2
  have GI : Function.Injective G := by
    rintro ⟨i,s⟩ ⟨j,t⟩ eq
    change T i s=T j t at eq
    have Z (k) (H : k∈T i s) : F j t (P k)+b j t=0 :=
      ((part j t k).mp (eq ▸ H)).2
    have E' := normalized_height_unique_on_triangle dim P U _ (card i s)
      (F i s) (F j t) (b i s) (b j t) (fun k H=>((part i s k).mp H).2) Z
      (range i s) (range j t) (by obtain ⟨k,_,K⟩:=one i s; exact ⟨k,K⟩)
      (by obtain ⟨k,_,K⟩:=one j t; exact ⟨k,K⟩)
    have ij : i=j := by
      by_contra ne
      rcases zeroOne j t i ne with R | R <;> linarith [E' i,pos i s,less i s]
    subst j
    have st : s=t := by
      by_contra ne
      have Z : t= !s := by cases s <;> cases t <;> first | rfl | exact (ne rfl).elim
      obtain ⟨k,km⟩ := Finset.card_pos.mp (show 0<(T i s).card by rw [card]; decide)
      linarith [E' k,opp i s k,((part i s k).mp km).2,
        show F i (!s) (P k)+b i (!s)=0 by rw [←Z]; exact (E' k).symm.trans (((part i s k).mp km).2)]
    subst t
    rfl
  let FF := (Finset.univ : Finset (Fin 7 × Bool)).image G
  have K : FF.card=14 := by rw [Finset.card_image_of_injective _ GI]; decide
  have D := strict_triangles_lt_fourteen dim P U FF
    (by rintro _ R; obtain ⟨⟨i,s⟩,_,rfl⟩ := Finset.mem_image.mp R; exact card i s)
    (by rintro _ R; obtain ⟨⟨i,s⟩,_,rfl⟩ := Finset.mem_image.mp R; exact exposer i s)
  omega



/-- Every seven-point equilateral set in dimension three either contains an
affine octahedral sextuple or has a strictly exposed four-point plane. -/
theorem seven_equilateral_octa_or_four_face
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1) :
    (∃ a b : Fin 3 → Fin 7, Function.Injective a ∧ Function.Injective b ∧
      (∀ i j,a i≠b j) ∧ ∃ c : E,∀ i,P (a i)+P (b i)=c) ∨
    (∃ Q : Finset (Fin 7),Q.card=4 ∧ StrictFacet P Q) := by
  classical
  let D (i : Fin 7) := ({i} : Finset (Fin 7))ᶜ
  have Dc (i) : (D i).card=6 := by simp [D,Finset.card_compl]
  let e (i : Fin 7) : Fin 6 ≃ ↥(D i) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe (D i)).trans (Dc i))).symm
  let J (i : Fin 7) (j : Fin 6) := (e i j).val
  have Ji (i) : Function.Injective (J i) := fun u v H => (e i).injective (Subtype.ext H)
  have Jr (i j) : (∃ k,J i k=j) ↔ j≠i := by
    constructor
    · rintro ⟨k,rfl⟩
      intro Q
      have h : (e i k).val∈({i} : Finset (Fin 7))ᶜ := (e i k).property
      exact Finset.mem_compl.mp h (Finset.mem_singleton.mpr Q)
    · intro N
      have H : j∈D i := by simp [D,N]
      exact ⟨(e i).symm ⟨j,H⟩,congrArg Subtype.val ((e i).apply_symm_apply _)⟩
  by_cases A : ∃ a b : Fin 3 → Fin 7, Function.Injective a ∧ Function.Injective b ∧
    (∀ i j,a i≠b j) ∧ ∃ c : E,∀ i,P (a i)+P (b i)=c
  · exact Or.inl A
  right
  have data (i : Fin 7) : ∃ S : Finset (Fin 6), S.card=3 ∧ ∃ h : E →ₗ[ℝ] ℝ, ∃ b : ℝ,
      (∀ j,h (P (J i j))+b=(if j∈S then 1 else 0)) ∧ ∀ z, |h z|≤‖z‖ := by
    rcases six_equilateral_support_or_octa dim (P ∘ J i) (fun j k ne => U _ _ ((Ji i).ne ne))
      with H|⟨a,b,ai,bi,NE,c,H⟩
    · exact H
    · exact (A ⟨J i ∘ a,J i ∘ b,(Ji i).comp ai,(Ji i).comp bi,
        fun j k => (Ji i).ne (NE j k),c,H⟩).elim
  choose S Scott using data
  choose h b HH using fun i => (Scott i).2
  let T (i : Fin 7) (s : Bool) := (if s then (S i)ᶜ else S i).image (J i)
  let F (i : Fin 7) (s : Bool) := if s then h i else -h i
  let a (i : Fin 7) (s : Bool) := if s then b i else 1-b i
  have C (i s) : (T i s).card=3 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ (Ji i)]
    cases s
    · exact (Scott i).1
    · simp [Finset.card_compl,(Scott i).1]
  have part (i s j) : j∈T i s ↔ j≠i ∧ F i s (P j)+a i s=0 := by
    by_cases ne : j=i
    · subst j
      simp only [ne_self_iff_false,false_and,iff_false]
      intro H
      rcases Finset.mem_image.mp H with ⟨k,_,hk⟩
      exact ((Jr i i).mp ⟨k,hk⟩) rfl
    obtain ⟨k,rfl⟩ := (Jr _ _).mpr ne
    have equiv : J i k∈T i s ↔ k∈(if s then (S i)ᶜ else S i) := by
      dsimp [T]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨l,L,E⟩
        rwa [(Ji i) E] at L
      · intro H
        exact ⟨k,H,rfl⟩
    rw [equiv,and_iff_right ne]
    have H := (HH i).1 k
    cases s <;> by_cases Hk : k∈S i <;> simp [F,a,Hk] at H ⊢ <;> linarith
  have zeroOne (i s j) (ne : j≠i) : F i s (P j)+a i s=0 ∨ F i s (P j)+a i s=1 := by
    obtain ⟨k,rfl⟩ := (Jr _ _).mpr ne
    have H := (HH i).1 k
    cases s <;> by_cases Hk : k∈S i <;> simp [F,a,Hk] at H ⊢
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  exact four_face_from_all_supported_deletions dim P U T F a C part zeroOne
    (fun i s x => by cases s <;> simpa [F] using (HH i).2 x)
    (fun i s j => by cases s <;> simp [F,a] <;> ring)


theorem balanced_octa_coefficients {a b c : ℝ}
    (A : 0 ≤ a) (B : 0 ≤ b) (C : 0 ≤ c)
    (ab : a+b-c ≤ 1) (bc : b+c-a ≤ 1) (ca : c+a-b ≤ 1)
    (am : 2 ≤ |a-1|+b+c) (bm : 2 ≤ |b-1|+c+a) (cm : 2 ≤ |c-1|+a+b) :
    a=1 ∧ b=1 ∧ c=1 := by
  have S : 3 ≤ a+b+c := by
    by_contra! h
    have H : a < 1 ∧ b < 1 ∧ c < 1 := by
      constructor
      · by_contra! X
        rw [abs_of_nonneg (sub_nonneg.mpr X)] at am
        linarith
      constructor
      · by_contra! X
        rw [abs_of_nonneg (sub_nonneg.mpr X)] at bm
        linarith
      · by_contra! X
        rw [abs_of_nonneg (sub_nonneg.mpr X)] at cm
        linarith
    rw [abs_of_neg (sub_neg.mpr H.1)] at am
    rw [abs_of_neg (sub_neg.mpr H.2.1)] at bm
    rw [abs_of_neg (sub_neg.mpr H.2.2)] at cm
    linarith
  have Sa : 1 ≤ a := by linarith
  have Sb : 1 ≤ b := by linarith
  have Sc : 1 ≤ c := by linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem octave_upper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w x : E) (a b c : ℝ) (C : 0 ≤ c)
    (U : ‖u‖=1/2) (V : ‖v‖=1/2) (W : ‖w‖=1/2)
    (uv : ‖u+v‖=1) (xp : ‖x+u‖=1)
    (rep : x=a • u+b • v+c • w) : a+b-c ≤ 1 := by
  obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ (u+v)
  have absb (y : E) : |f y| ≤ ‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (f.le_opNorm y).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right fn (norm_nonneg y))
  have upper (y : E) := (le_abs_self (f y)).trans (absb y)
  have lower (y : E) : -‖y‖ ≤ f y := by
    linarith [absb y,neg_le_abs (f y)]
  rw [map_add,uv] at fe
  have fub : f u≤1/2 := by simpa only [U] using upper u
  have fvb : f v≤1/2 := by simpa only [V] using upper v
  norm_num at fe
  have fu : f u=1/2 := by linarith
  have fv : f v=1/2 := by linarith
  have fw : -(1/2) ≤ f w := by simpa [W] using lower w
  have fxp := upper (x+u)
  rw [xp,map_add,fu] at fxp
  have fx : f x=a/2+b/2+c*f w := by
    rw [rep,map_add,map_add,map_smul,map_smul,map_smul,fu,fv]
    change a*(1/2)+b*(1/2)+c*f w=_
    ring
  linarith [mul_le_mul_of_nonneg_left fw C]

theorem octave_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w x : E) (a b c : ℝ) (B : 0 ≤ b) (C : 0 ≤ c)
    (U : ‖u‖=1/2) (V : ‖v‖=1/2) (W : ‖w‖=1/2)
    (xm : ‖x-u‖=1)
    (rep : x=a • u+b • v+c • w) : 2 ≤ |a-1|+b+c := by
  have H : x-u=(a-1) • u+b • v+c • w := by
    rw [rep]
    module
  rw [H] at xm
  have T := (norm_add_le ((a-1) • u+b • v) (c • w)).trans
      (add_le_add (norm_add_le ((a-1) • u) (b • v)) (le_refl ‖c • w‖))
  rw [xm,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,U,V,W,abs_of_nonneg B,abs_of_nonneg C] at T
  linarith

theorem octahedron_extra_point_positive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w x : E) (a b c : ℝ) (A : 0 ≤ a) (B : 0 ≤ b) (C : 0 ≤ c)
    (U : ‖u‖=1/2) (V : ‖v‖=1/2) (W : ‖w‖=1/2)
    (uv : ‖u+v‖=1) (vw : ‖v+w‖=1) (wu : ‖w+u‖=1)
    (up : ‖x+u‖=1) (vp : ‖x+v‖=1) (wp : ‖x+w‖=1)
    (um : ‖x-u‖=1) (vm : ‖x-v‖=1) (wm : ‖x-w‖=1)
    (rep : x=a • u+b • v+c • w) : a=1 ∧ b=1 ∧ c=1 := by
  have rep' : x=b • v+c • w+a • u := by rw [rep]; abel
  have rep'' : x=c • w+a • u+b • v := by rw [rep]; abel
  exact balanced_octa_coefficients A B C
    (octave_upper u v w x a b c C U V W uv up rep)
    (octave_upper v w u x b c a A V W U vw vp rep')
    (octave_upper w u v x c a b B W U V wu wp rep'')
    (octave_lower u v w x a b c B C U V W um rep)
    (octave_lower v w u x b c a C A V W U vm rep')
    (octave_lower w u v x c a b A B W U V wm rep'')


/-- One can absorb a coordinate sign into its octahedral axis. -/
noncomputable def orientAxis {E : Type*} [Neg E] (t : ℝ) (e : E) : E :=
  if t < 0 then -e else e

theorem abs_smul_orientAxis
    {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (e : E) :
    |t| • orientAxis t e = t • e := by
  unfold orientAxis
  split
  next h => rw [abs_of_neg h,neg_smul,smul_neg,neg_neg]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem octahedron_extra_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w x : E) (a b c : ℝ)
    (U : ‖u‖=1/2) (V : ‖v‖=1/2) (W : ‖w‖=1/2)
    (uvp : ‖u+v‖=1) (uvm : ‖u-v‖=1)
    (vwp : ‖v+w‖=1) (vwm : ‖v-w‖=1)
    (wup : ‖w+u‖=1) (wum : ‖w-u‖=1)
    (up : ‖x+u‖=1) (vp : ‖x+v‖=1) (wp : ‖x+w‖=1)
    (um : ‖x-u‖=1) (vm : ‖x-v‖=1) (wm : ‖x-w‖=1)
    (rep : x=a • u+b • v+c • w) : |a|=1 ∧ |b|=1 ∧ |c|=1 := by
  have N (t : ℝ) (e : E) : ‖orientAxis t e‖=‖e‖ := by
    unfold orientAxis
    split <;> simp
  have pair (t s : ℝ) (d e : E) (p : ‖d+e‖=1) (m : ‖d-e‖=1) :
      ‖orientAxis t d + orientAxis s e‖=1 := by
    unfold orientAxis
    split <;> split
    · rw [← neg_add,norm_neg,p]
    · rw [show -d+e=-(d-e) by abel,norm_neg,m]
    · simpa only [sub_eq_add_neg] using m
    · exact p
  have plus (t : ℝ) (e : E) (P : ‖x+e‖=1) (M : ‖x-e‖=1) :
      ‖x+orientAxis t e‖=1 := by
    unfold orientAxis
    split
    · simpa only [sub_eq_add_neg] using M
    · exact P
  have minus (t : ℝ) (e : E) (P : ‖x+e‖=1) (M : ‖x-e‖=1) :
      ‖x-orientAxis t e‖=1 := by
    unfold orientAxis
    split
    · simpa only [sub_neg_eq_add] using P
    · simpa only [sub_eq_add_neg] using M
  apply octahedron_extra_point_positive (orientAxis a u) (orientAxis b v)
    (orientAxis c w) x |a| |b| |c| (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    ((N a u).trans U) ((N b v).trans V) ((N c w).trans W)
    (pair a b u v uvp uvm) (pair b c v w vwp vwm) (pair c a w u wup wum)
    (plus a u up um) (plus b v vp vm) (plus c w wp wm)
    (minus a u up um) (minus b v vp vm) (minus c w wp wm)
  simpa only [abs_smul_orientAxis] using rep

/-- The six signed axes and the sum of their positive orientations are
the seven vertices of a cube with one vertex removed. -/
theorem signed_octa_and_extra_cube
    {E : Type*} [AddCommGroup E] (c u v w : E) :
    ({c+u,c-u,c+v,c-v,c+w,c-w,c+(u+v+w)} : Set E) =
    let O := c+u
    let U := v+w
    let V := -u-w
    let W := -u-v
    {O,O+U,O+V,O+U+V,O+W,O+U+W,O+U+V+W} := by
  dsimp
  have a : c+u+(v+w)=c+(u+v+w) := by abel
  have b : c+u+(-u-w)=c-w := by abel
  have d : c+u+(v+w)+(-u-w)=c+v := by abel
  have e : c+u+(-u-v)=c-v := by abel
  have f : c+u+(v+w)+(-u-v)=c+w := by abel
  have g : c+u+(v+w)+(-u-w)+(-u-v)=c-u := by abel
  rw [g,f,d,b,e,a]
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto


theorem set_seven_regroup {X : Type*} (a b c d e f g : X) :
    ({a,b,c,d,e,f,g} : Set X) = {a,b}∪{c,d}∪{e,f}∪{g} := by
  apply Set.ext
  intro x
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

private theorem seven_octa_range_cube
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 7 → E) (a b : Fin 3 → Fin 7) (j : Fin 7)
    (center : E) (u : Fin 3 → E) (x : Fin 3 → ℝ)
    (posa : ∀ i, P (a i) = center + u i)
    (negb : ∀ i, P (b i) = center - u i)
    (hcover : ∀ l : Fin 7, (∃ i, l = a i) ∨ (∃ i, l = b i) ∨ l = j)
    (hv : P j - center = x 0 • u 0 + x 1 • u 1 + x 2 • u 2)
    (X0 : |x 0| = 1) (X1 : |x 1| = 1) (X2 : |x 2| = 1) :
    ∃ o u' v' w' : E, Set.range P =
      ({o, o+u', o+v', o+u'+v', o+w', o+u'+w', o+u'+v'+w'} : Set E) := by
  let w (i : Fin 3) := orientAxis (x i) (u i)
  have XX : P j - center = w 0 + w 1 + w 2 := by
    rw [hv]
    have G (i) : |x i| • w i = x i • u i := abs_smul_orientAxis _ _
    rw [← G 0, ← G 1, ← G 2, X0, X1, X2, one_smul, one_smul, one_smul]
  have extra : P j = center + (w 0 + w 1 + w 2) := by rw [← XX]; abel
  have pair_mem (i : Fin 3) : ({center + w i, center - w i} : Set E) = {P (a i), P (b i)} := by
    rw [posa, negb]
    dsimp [w, orientAxis]
    split
    · rw [sub_neg_eq_add, ← sub_eq_add_neg]
      exact Set.pair_comm _ _
    · rfl
  have range : Set.range P = ({center + w 0, center - w 0, center + w 1, center - w 1,
      center + w 2, center - w 2, center + (w 0 + w 1 + w 2)} : Set E) := by
    have sets : ({center + w 0, center - w 0, center + w 1, center - w 1, center + w 2, center - w 2,
      center + (w 0 + w 1 + w 2)} : Set E) =
      ({center + w 0, center - w 0} ∪ {center + w 1, center - w 1} ∪
       {center + w 2, center - w 2} ∪ {P j}) := by
      rw [extra]
      exact set_seven_regroup _ _ _ _ _ _ _
    rw [sets, pair_mem 0, pair_mem 1, pair_mem 2]
    apply Set.ext
    intro p
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hcover l with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · fin_cases i
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inl (Or.inr (Or.inl rfl))
      · fin_cases i
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
        · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr rfl
    · rintro ((((L | L) | (L | L)) | (L | L)) | L) <;> rw [L] <;> exact Set.mem_range_self _
  refine ⟨center + w 0, w 1 + w 2, -w 0 - w 2, -w 0 - w 1, ?_⟩
  exact range.trans (signed_octa_and_extra_cube center (w 0) (w 1) (w 2))

theorem seven_octa_branch_cube_corner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (a b : Fin 3 → Fin 7) (ai : Function.Injective a) (bi : Function.Injective b)
    (mix : ∀ i j,a i≠b j) (c : E) (pairs : ∀ i,P (a i)+P (b i)=c) :
    ∃ o u v w : E, Set.range P =
      ({o,o+u,o+v,o+u+v,o+w,o+u+w,o+u+v+w} : Set E) := by
  classical
  let center := (1/2 : ℝ) • c
  let u (i : Fin 3) := P (a i)-center
  have posa (i) : P (a i)=center+u i := by dsimp [u]; abel
  have negb (i) : P (b i)=center-u i := by
    have eq : P (b i)=c-P (a i) := eq_sub_of_add_eq (by simpa [add_comm] using pairs i)
    rw [eq]
    dsimp [u,center]
    module
  let k (v : Bool × Fin 3) := if v.1 then a v.2 else b v.2
  have KI : Function.Injective k := by
    rintro ⟨s,i⟩ ⟨t,j⟩ K
    cases s <;> cases t
    · have E := bi K; cases E; rfl
    · exact (mix j i K.symm).elim
    · exact (mix i j K).elim
    · have E := ai K; cases E; rfl
  let S := Finset.univ.image k
  have Sc : S.card=6 := by rw [Finset.card_image_of_injective _ KI]; decide
  have NC : (Sᶜ).card=1 := by rw [Finset.card_compl,Fintype.card_fin,Sc]
  obtain ⟨j,J⟩ := Finset.card_eq_one.mp NC
  have jN : j∉S := Finset.mem_compl.mp (by rw [J]; simp)
  have ja (i) : j≠a i := by
    intro X
    apply jN
    rw [X]
    exact Finset.mem_image.mpr ⟨(true,i),Finset.mem_univ _,rfl⟩
  have jb (i) : j≠b i := by
    intro X
    apply jN
    rw [X]
    exact Finset.mem_image.mpr ⟨(false,i),Finset.mem_univ _,rfl⟩
  have Kspan := five_class_points_span_ambient dim (P ∘ k) center
    (fun i j ne => U _ _ (KI.ne ne)) (by decide)
  have sp : shortOffsetSpan (P ∘ k) center ≤ Submodule.span ℝ (Set.range u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨s,i⟩,rfl⟩,rfl⟩
    have H : u i∈Submodule.span ℝ (Set.range u) := Submodule.subset_span (Set.mem_range_self i)
    cases s
    · change P (b i)-center∈_
      rw [negb]
      rw [show center-u i-center= -u i by abel]
      exact (Submodule.span ℝ (Set.range u)).neg_mem H
    · exact H
  have ind : LinearIndependent ℝ u := linearIndependent_of_top_le_span_of_card_le_finrank
    (Kspan ▸ sp) (by simp [dim])
  let B := basisOfLinearIndependentOfCardEqFinrank ind (by simp [dim])
  have Be (i) : B i=u i := coe_basisOfLinearIndependentOfCardEqFinrank ind _ ▸ rfl
  let v := P j-center
  let x := B.repr v
  have X : v=x 0 • u 0+x 1 • u 1+x 2 • u 2 := by
    have H := B.sum_repr v
    rw [Fin.sum_univ_three,Be,Be,Be] at H
    exact H.symm
  have half (i) : ‖u i‖=1/2 := by
    have H := U (a i) (b i) (mix i i)
    rw [posa,negb,show center+u i-(center-u i)=(2:ℝ) • u i by module,
      norm_smul,Real.norm_eq_abs] at H
    norm_num at H
    linarith
  have plus (i j) : ‖u i+u j‖=1 := by
    have H := U (a i) (b j) (mix i j)
    rw [posa,negb] at H
    convert H using 2; abel
  have minus (i j) (ne : i≠j) : ‖u i-u j‖=1 := by
    have H := U (a i) (a j) (ai.ne ne)
    rw [posa,posa] at H
    convert H using 2; abel
  have vp (i) : ‖v+u i‖=1 := by
    have H := U j (b i) (jb i)
    rw [negb] at H
    dsimp [v]
    convert H using 2; abel
  have vm (i) : ‖v-u i‖=1 := by
    have H := U j (a i) (ja i)
    rw [posa] at H
    dsimp [v]
    convert H using 2; abel
  have ⟨X0,X1,X2⟩ := octahedron_extra_point (u 0) (u 1) (u 2) v (x 0) (x 1) (x 2)
    (half 0) (half 1) (half 2)
    (plus 0 1) (minus 0 1 (by decide)) (plus 1 2) (minus 1 2 (by decide))
    (plus 2 0) (minus 2 0 (by decide))
    (vp 0) (vp 1) (vp 2) (vm 0) (vm 1) (vm 2) X
  have hcover (l : Fin 7) : (∃ i, l = a i) ∨ (∃ i, l = b i) ∨ l = j := by
    by_cases lS : l ∈ S
    · obtain ⟨⟨s, i⟩, _, rfl⟩ := Finset.mem_image.mp lS
      cases s
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
    · have M : l ∈ Sᶜ := Finset.mem_compl.mpr lS
      rw [J, Finset.mem_singleton] at M
      exact Or.inr (Or.inr M)
  exact seven_octa_range_cube P a b j center u x posa negb hcover X X0 X1 X2


/-- Seven-point equilateral normal form in three dimensions. Both
partition mechanisms are proved internally. -/
theorem seven_equilateral_near_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dim : Module.finrank ℝ E=3) (P : Fin 7 → E)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1) :
    ∃ o u v w : E,∃ t : ℝ,0≤t ∧ t≤1 ∧ Set.range P=
      ({o,o+u,o+v,o+u+v,o+t • v+w,o+u+w,o+u+v+w} : Set E) := by
  classical
  rcases seven_equilateral_octa_or_four_face dim P U with ⟨a,b,ai,bi,mix,c,H⟩|⟨S,SC,HS⟩
  · obtain ⟨o,u,v,w,E'⟩ := seven_octa_branch_cube_corner dim P U a b ai bi mix c H
    exact ⟨o,u,v,w,0,le_rfl,zero_le_one,by simpa only [zero_smul,add_zero] using E'⟩
  · obtain ⟨σ,o,u,v,w,t,lo,hi,L⟩ := seven_four_face_near_cube dim P U S SC HS
    refine ⟨o,u,v,w,t,lo,hi,?_⟩
    have range : Set.range (P ∘ σ)=Set.range P := by
      apply Set.Subset.antisymm
      · rintro _ ⟨i,rfl⟩
        exact Set.mem_range_self (σ i)
      · rintro _ ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := σ.surjective i
        exact Set.mem_range_self j
    rw [←range,L]
    ext p
    simp only [Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
    · rintro (H|H|H|H|H|H|H)
      · exact ⟨0,H.symm⟩
      · exact ⟨1,H.symm⟩
      · exact ⟨2,H.symm⟩
      · exact ⟨3,H.symm⟩
      · exact ⟨4,H.symm⟩
      · exact ⟨5,H.symm⟩
      · exact ⟨6,H.symm⟩

end SWSeven
end TruthMines.FewDistances.LargeRatio
