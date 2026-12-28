module

public import TruthMines.Results.FewDistances.ThreeDistance64.SourceAngularPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.LocalHeight
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Quantitative normers make the home anchor a local silhouette mark -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_two_anchor_support_with_nearby_margin {S : Set E} {x p q : E} {R : ℝ}
    (hp : p∈S) (hq : q∈S)
    (hdiam : ∀ a∈S,∀ b∈S,‖a-b‖≤R)
    (hxp : ‖x-p‖=R) (hxq : ‖x-q‖=R) :
    ∃ f : StrongDual ℝ E,‖f‖≤1 ∧ f (p-q)=0 ∧ (∀ z∈S,f z≤f x) ∧
      ∀ y : E, R-max ‖p-y‖ ‖q-y‖≤f (x-y) := by
  obtain ⟨f,hf,hfN⟩ := exists_dual_vector'' ℝ (x-p)
  obtain ⟨g,hg,hgN⟩ := exists_dual_vector'' ℝ (x-q)
  have hfx : f (x-p)=R := hfN.trans hxp
  have hgx : g (x-q)=R := hgN.trans hxq
  have hfv : f (p-q)≤0 := by
    have he := dual_eval_le f hf (x-q)
    rw [hxq,show x-q=(x-p)+(p-q) by abel,map_add,hfx] at he
    linarith only [he]
  have hgv : 0≤g (p-q) := by
    have he := dual_eval_le g hg (x-p)
    rw [hxp,show x-p=(x-q)-(p-q) by abel,map_sub,hgx] at he
    linarith only [he]
  obtain ⟨θ,hθ,hθ',hz⟩ := exists_mixing_parameter hfv hgv
  have hpθ := sub_nonneg.mpr hθ'
  refine ⟨blendDual θ f g,norm_blendDual_le_one hθ hθ' hf hg,by simpa only [blendDual_apply] using hz,?_,?_⟩
  · intro z hz
    have h₁ := (dual_eval_le f hf (z-p)).trans (hdiam z hz p hp)
    have h₂ := (dual_eval_le g hg (z-q)).trans (hdiam z hz q hq)
    have hfz : f z≤f x := by rw [← hfx,map_sub,map_sub] at h₁; linarith only [h₁]
    have hgz : g z≤g x := by rw [← hgx,map_sub,map_sub] at h₂; linarith only [h₂]
    rw [blendDual_apply,blendDual_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left hfz hθ) (mul_le_mul_of_nonneg_left hgz hpθ)
  · intro y
    have h₁ := (neg_le_abs _).trans (dual_eval_abs_le f hf (p-y))
    have h₂ := (neg_le_abs _).trans (dual_eval_abs_le g hg (q-y))
    let m := max ‖p-y‖ ‖q-y‖
    have hF : R-m≤f (x-y) := by
      rw [show x-y=(x-p)+(p-y) by abel,map_add,hfx]
      linarith only [h₁,show ‖p-y‖≤m from le_max_left _ _]
    have hG : R-m≤g (x-y) := by
      rw [show x-y=(x-q)+(q-y) by abel,map_add,hgx]
      linarith only [h₂,show ‖q-y‖≤m from le_max_right _ _]
    rw [blendDual_apply]
    change R-m≤_
    linarith only [add_le_add (mul_le_mul_of_nonneg_left hF hθ) (mul_le_mul_of_nonneg_left hG hpθ)]

/-- In the two-dimensional quotient by a nonzero chord, strict
two-thirds normer margins rule out every projected convex relation. -/
theorem outsideHullAlong_of_dual_margins [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E=3)
    {A : Set E} {p e : E} (he : e≠0)
    (hDiam : ∀ x∈A,∀ y∈A,‖x-y‖≤1)
    (hF : ∀ q∈A\{p},∃ f : StrongDual ℝ E,‖f‖≤1 ∧ f e=0 ∧ (2:ℝ)/3<f (q-p)) :
    outsideHullAlong A p e := by
  intro y hy t hp
  let K : Submodule ℝ E := ℝ ∙ e
  let π := K.mkQ
  let V := E ⧸ K
  let S : Set V := π '' (A\{p})
  have hk : Module.finrank ℝ K=1 := finrank_span_singleton he
  have hv : Module.finrank ℝ V=2 := by
    have H := K.finrank_quotient_add_finrank
    rw [hk,hdim] at H
    change Module.finrank ℝ (E ⧸ K)=2
    omega
  have hπe : π e=0 := by
    change e∈LinearMap.ker K.mkQ
    rw [Submodule.ker_mkQ]
    exact Submodule.mem_span_singleton_self _
  have hEq : π p=π y := by
    have H := congrArg π hp
    rw [map_sub,map_smul,hπe,smul_zero] at H
    exact sub_eq_zero.mp H
  have hMem : π p∈convexHull ℝ S := by
    unfold S
    rw [← π.image_convexHull]
    exact ⟨y,hy,hEq.symm⟩
  obtain ⟨ι,hι,z,w,hz,hi,hw,hSum,hComb⟩ := eq_pos_convex_span_of_mem_convexHull hMem
  letI := hι
  have hC' := hi.card_le_finrank_succ
  have hDim : Module.finrank ℝ (vectorSpan ℝ (Set.range z))≤Module.finrank ℝ V := Submodule.finrank_le _
  rw [hv] at hDim
  have hCard : Fintype.card ι≤3 := by omega
  have hLarge : ∃ j : ι, (1:ℝ)/3≤w j := by
    by_contra! hn
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra! h₀
      simp [h₀] at hSum
    have hh : (∑ j,w j)<∑ _j : ι,(1:ℝ)/3 := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hn j)
    rw [hSum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hC : (Fintype.card ι:ℝ)≤3 := by exact_mod_cast hCard
    linarith only [hh,hC]
  obtain ⟨j,hj⟩ := hLarge
  obtain ⟨q,hq,hq'⟩ := hz (Set.mem_range_self j)
  obtain ⟨f,hf,hfe,hMarg⟩ := hF q hq
  have hfK : K≤LinearMap.ker f.toLinearMap := by
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change f (a • e)=0
    rw [map_smul,hfe,smul_zero]
  let g : V →ₗ[ℝ] ℝ := K.liftQ f.toLinearMap hfK
  have hG (x : E) : g (π x)=f x := rfl
  have hB (k : ι) : g (z j-z k)≤1 := by
    obtain ⟨v,hv,hv'⟩ := hz (Set.mem_range_self k)
    rw [← hq',← hv',← map_sub,hG]
    exact (dual_eval_le f hf _).trans (hDiam _ hq.1 _ hv.1)
  have hLin : f (q-p)=∑ k,w k*g (z j-z k) := by
    simp_rw [map_sub,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hSum,one_mul]
    have h := congrArg g hComb
    simp only [map_sum,map_smul,smul_eq_mul,hG] at h
    rw [h,← hq',hG]
  have hW : ∑ k,w k*g (z j-z k)≤1-w j := by
    classical
    have H := Finset.sum_erase_add (Finset.univ : Finset ι) (fun k => w k*g (z j-z k)) (Finset.mem_univ j)
    rw [sub_self,map_zero,mul_zero,add_zero] at H
    rw [← H]
    have hW' := Finset.sum_erase_add (Finset.univ : Finset ι) w (Finset.mem_univ j)
    rw [hSum] at hW'
    calc
      _ ≤ ∑ k∈(Finset.univ : Finset ι).erase j,w k := Finset.sum_le_sum
        (fun k _ => by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB k) (hw k).le)
      _ = _ := by linarith only [hW']
  linarith only [hW,hLin,hj,hMarg]

end TruthMines.FewDistances.ThreeDistance64
