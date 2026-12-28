module

public import TruthMines.Results.FewDistances.ThreeDistance64.AffineCircuit

/-! # Base and apex coordinates of a source equilateral pentad -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators
open TruthMines.FewDistances.LargeRatio.SWSixGeometry
  (positiveIndices negativeIndices posMass equilateral_affine_opposite_weight_bound
    affine_sign_has_two_each)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A source balance uses lambda on the three base points, β on U and α
on D. Thus U is at axial height α and D is at height −β. -/
structure BipyramidBalance (P : Fin 3 → E) (U D : E) (lam : Fin 3 → ℝ) (α β : ℝ) : Prop where
  base_pos : ∀ i,0<lam i
  up_pos : 0<α
  down_pos : 0<β
  base_sum : ∑ i,lam i=1
  apex_sum : α+β=1
  balance : β • U+α • D=∑ i,lam i • P i
  base_le_up : ∀ i,lam i≤α
  base_le_down : ∀ i,lam i≤β

private theorem sign_count_five (w : Fin 5 → ℝ) (h : ∀ i,w i≠0) :
    (positiveIndices w).card+(negativeIndices w).card=5 := by
  have hd : Disjoint (positiveIndices w) (negativeIndices w) := by
    apply Finset.disjoint_left.mpr
    intro i hp hn
    exact (not_lt_of_ge (Finset.mem_filter.mp hn).2.le) (Finset.mem_filter.mp hp).2
  have he : positiveIndices w ∪ negativeIndices w = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    obtain hn|hp := lt_or_gt_of_ne (h i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)
  rw [← Finset.card_union_of_disjoint hd,he,Finset.card_univ,Fintype.card_fin]

private theorem exists_oriented_relation (R : Fin 5 → E) [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E=3) {r : ℝ} (hr : 0<r)
    (heq : ∀ i j,i≠j → ‖R i-R j‖=r)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => R (j.succAbove i))) :
    ∃ w : Fin 5 → ℝ, (∑ i,w i)=0 ∧ (∑ i,w i • R i)=0 ∧
      (∀ i,w i≠0) ∧ (positiveIndices w).card=3 ∧ (negativeIndices w).card=2 ∧
      (∀ i j,0<w i → w j<0 → w i-w j≤posMass w) := by
  obtain ⟨z,hz,hzr,hzn⟩ := fixed_five_nonvanishing_affine_relation R hdim hind
  let B (i : Fin 5) : E := r⁻¹ • R i
  have hBe (i j : Fin 5) (hn : i≠j) : ‖B i-B j‖=1 := by
    change ‖r⁻¹ • R i-r⁻¹ • R j‖=1
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),
      heq _ _ hn,inv_mul_cancel₀ hr.ne']
  have bound (w : Fin 5 → ℝ) (hm : ∑ i,w i=0) (hv : ∑ i,w i • R i=0)
      (i j : Fin 5) (hp : 0<w i) (hn : w j<0) : w i-w j≤posMass w := by
    apply equilateral_affine_opposite_weight_bound B w hm _ hBe i j hp hn
    change (∑ k,w k • (r⁻¹ • R k))=0
    calc
      _ = r⁻¹ • (∑ k,w k • R k) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun k _ => smul_comm _ _ _)
      _ = _ := by rw [hv,smul_zero]
  obtain ⟨hp,hn⟩ := affine_sign_has_two_each z hz ⟨0,hzn 0⟩ (bound z hz hzr)
  have ht := sign_count_five z hzn
  by_cases h3 : (positiveIndices z).card=3
  · exact ⟨z,hz,hzr,hzn,h3,by omega,bound z hz hzr⟩
  · let w (i : Fin 5) := -z i
    have hm : ∑ i,w i=0 := by simp [w,Finset.sum_neg_distrib,hz]
    have hv : ∑ i,w i • R i=0 := by simp [w,neg_smul,Finset.sum_neg_distrib,hzr]
    have hp' : positiveIndices w=negativeIndices z := by ext i; simp [w]
    have hn' : negativeIndices w=positiveIndices z := by ext i; simp [w]
    exact ⟨w,hm,hv,fun i => neg_ne_zero.mpr (hzn i),by rw [hp']; omega,
      by rw [hn']; omega,bound w hm hv⟩

private theorem enumerate_signs (w : Fin 5 → ℝ) (h : ∀ i,w i≠0)
    (hp : (positiveIndices w).card=3) (hn : (negativeIndices w).card=2) :
    ∃ e : Fin 3 ⊕ Fin 2 ≃ Fin 5,
      (∀ i,0<w (e (.inl i))) ∧ (∀ i,w (e (.inr i))<0) := by
  classical
  let ep : ↥(positiveIndices w) ≃ Fin 3 := Finset.equivFinOfCardEq hp
  let en : ↥(negativeIndices w) ≃ Fin 2 := Finset.equivFinOfCardEq hn
  let f : Fin 3 ⊕ Fin 2 → Fin 5 := Sum.elim (fun i => (ep.symm i).val) (fun i => (en.symm i).val)
  have hfP (i) : 0<w (f (.inl i)) := (Finset.mem_filter.mp (ep.symm i).property).2
  have hfN (i) : w (f (.inr i))<0 := (Finset.mem_filter.mp (en.symm i).property).2
  have hfi : Function.Injective f := by
    rintro (i|i) (j|j) hh
    · exact congrArg Sum.inl (ep.symm.injective (Subtype.ext hh))
    · exact ((not_lt_of_ge (hfN j).le) (hh ▸ hfP i)).elim
    · exact ((not_lt_of_ge (hfN i).le) (hh.symm ▸ hfP j)).elim
    · exact congrArg Sum.inr (en.symm.injective (Subtype.ext hh))
  have hfs : Function.Surjective f := by
    intro i
    obtain hm|hm := lt_or_gt_of_ne (h i)
    · let j : ↥(negativeIndices w) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
      exact ⟨Sum.inr (en j),congrArg Subtype.val (en.symm_apply_apply j)⟩
    · let j : ↥(positiveIndices w) := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩⟩
      exact ⟨Sum.inl (ep j),congrArg Subtype.val (ep.symm_apply_apply j)⟩
  exact ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,hfP,hfN⟩

private theorem sum_base_two_apices {M : Type*} [AddCommMonoid M]
    (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (f : Fin 5 → M) :
    (∑ i,f i)=(∑ i : Fin 3,f (e (.inl i)))+f (e (.inr 0))+f (e (.inr 1)) := by
  rw [← e.sum_comp f,Fintype.sum_sum_type,Fin.sum_univ_two,add_assoc]

/-- Five equilateral independent-quad marks admit a positive triangular
base and two apices, all base weights at most either axial height. -/
theorem exists_bipyramid_balance (R : Fin 5 → E) [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E=3) {r : ℝ} (hr : 0<r)
    (heq : ∀ i j,i≠j → ‖R i-R j‖=r)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => R (j.succAbove i))) :
    ∃ (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (lam : Fin 3 → ℝ) (α β : ℝ),
      BipyramidBalance (fun i => R (e (.inl i))) (R (e (.inr 0))) (R (e (.inr 1))) lam α β := by
  obtain ⟨w,hm,hv,hn,hP,hN,hop⟩ := exists_oriented_relation R hdim hr heq hind
  obtain ⟨e,hp,hn'⟩ := enumerate_signs w hn hP hN
  let u := e (.inr 0)
  let d := e (.inr 1)
  let base (i : Fin 3) := e (.inl i)
  let m := ∑ i,w (base i)
  have hmp : 0<m := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hM : posMass w=m := by
    unfold posMass
    rw [sum_base_two_apices e]
    have hh (i : Fin 3) : max (w (base i)) 0=w (base i) := max_eq_left (hp i).le
    change (∑ i,max (w (base i)) 0)+max (w (e (.inr 0))) 0+max (w (e (.inr 1))) 0=m
    simp only [hh,max_eq_right (hn' 0).le,max_eq_right (hn' 1).le,add_zero,m]
  rw [sum_base_two_apices e] at hm hv
  have hl : -w d + -w u=m := by
    change m+w u+w d=0 at hm
    linarith only [hm]
  have hbal : (∑ i,w (base i) • R (base i))=(-w u) • R u+(-w d) • R d := by
    let X := ∑ i,w (base i) • R (base i)
    change X+w u • R u+w d • R d=0 at hv
    change X=(-w u) • R u+(-w d) • R d
    calc
      X = (X+w u • R u+w d • R d)-w u • R u-w d • R d := by abel
      _ = _ := by rw [hv]; simp only [neg_smul]; abel
  let lam (i : Fin 3) := m⁻¹*w (base i)
  let α := m⁻¹*(-w d)
  let β := m⁻¹*(-w u)
  have h₁ : m⁻¹*m=1 := inv_mul_cancel₀ hmp.ne'
  have hAlphaBeta : α+β=1 := by
    change m⁻¹*(-w d)+m⁻¹*(-w u)=1
    rw [← mul_add,hl,h₁]
  refine ⟨e,lam,α,β,?_,?_,?_,?_,hAlphaBeta,?_,?_,?_⟩
  · intro i
    exact mul_pos (inv_pos.mpr hmp) (hp i)
  · exact mul_pos (inv_pos.mpr hmp) (neg_pos.mpr (hn' 1))
  · exact mul_pos (inv_pos.mpr hmp) (neg_pos.mpr (hn' 0))
  · change (∑ i,m⁻¹*w (base i))=1
    rw [← Finset.mul_sum,h₁]
  · have hh := congrArg (fun x : E => m⁻¹ • x) hbal
    simp only [Finset.smul_sum,smul_add,smul_smul] at hh
    exact hh.symm
  · intro i
    have hh := hop (base i) u (hp i) (hn' 0)
    rw [hM] at hh
    have hi := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hmp.le)
    rw [h₁] at hi
    change m⁻¹*w (base i) ≤ m⁻¹*(-w d)
    change m⁻¹*(-w d)+m⁻¹*(-w u)=1 at hAlphaBeta
    linarith only [hi,hAlphaBeta]
  · intro i
    have hh := hop (base i) d (hp i) (hn' 1)
    rw [hM] at hh
    have hi := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hmp.le)
    rw [h₁] at hi
    change m⁻¹*w (base i) ≤ m⁻¹*(-w u)
    change m⁻¹*(-w d)+m⁻¹*(-w u)=1 at hAlphaBeta
    linarith only [hi,hAlphaBeta]

end TruthMines.FewDistances.ThreeDistance64
