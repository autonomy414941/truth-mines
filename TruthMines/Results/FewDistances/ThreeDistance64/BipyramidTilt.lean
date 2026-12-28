module

public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidBasis
public import TruthMines.Results.FewDistances.ThreeDistance64.TiltCertificate

/-! # A source pentad supplies all admissible tilted supports -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The axial direction is changed by a horizontal combination. -/
noncomputable def tiltAxis (P : Fin 3 → E) (U D : E) (γ : Fin 3 → ℝ) : E :=
  U-D+∑ i,γ i • P i

/-- The top apex shifted back along the tilt axis is a weighted
combination of differences from the base marks. -/
theorem BipyramidBalance.upper_tilt_identity
    {P : Fin 3 → E} {U D : E} {lam : Fin 3 → ℝ} {α β : ℝ}
    (h : BipyramidBalance P U D lam α β) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0) :
    α • (-tiltAxis P U D γ) = ∑ i,(lam i-α*γ i) • (P i-U) := by
  have hU : (∑ i,lam i • P i) = U - α • (U-D) := by
    rw [← h.balance,show β=1-α by linarith [h.apex_sum]]
    module
  have hS : ∑ i,(lam i-α*γ i)=1 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,h.base_sum,hγ,mul_zero,sub_zero]
  symm
  calc
    _ = (∑ i,(lam i-α*γ i) • P i)-U := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hS,one_smul]
    _ = (∑ i,lam i • P i)-α • (∑ i,γ i • P i)-U := by
      simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,Finset.smul_sum]
    _ = _ := by rw [hU]; unfold tiltAxis; module

/-- The corresponding identity at the lower apex. -/
theorem BipyramidBalance.lower_tilt_identity
    {P : Fin 3 → E} {U D : E} {lam : Fin 3 → ℝ} {α β : ℝ}
    (h : BipyramidBalance P U D lam α β) (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0) :
    β • (tiltAxis P U D γ) = ∑ i,(lam i+β*γ i) • (P i-D) := by
  have hD : (∑ i,lam i • P i) = D + β • (U-D) := by
    rw [← h.balance,show α=1-β by linarith [h.apex_sum]]
    module
  have hS : ∑ i,(lam i+β*γ i)=1 := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,h.base_sum,hγ,mul_zero,add_zero]
  symm
  calc
    _ = (∑ i,(lam i+β*γ i) • P i)-D := by
      simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hS,one_smul]
    _ = (∑ i,lam i • P i)+β • (∑ i,γ i • P i)-D := by
      simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
    _ = _ := by rw [hD]; unfold tiltAxis; module

/-- At every strictly admissible tilt, each exterior target has
two diameter normers supporting it with strictly opposite axial signs. -/
theorem BipyramidBalance.opposed_normers_of_strict_tilt
    {P : Fin 3 → E} {U D : E} {lam : Fin 3 → ℝ} {α β R : ℝ}
    (h : BipyramidBalance P U D lam α β) {S : Set E} {x : E}
    (γ : Fin 3 → ℝ) (hγ : ∑ i,γ i=0)
    (hGU : ∀ i,0<lam i-α*γ i) (hGD : ∀ i,0<lam i+β*γ i)
    (hUspan : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hDspan : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤)
    (hR : 0<R) (hx : x∈S) (hU : U∈S) (hD : D∈S) (hP : ∀ i,P i∈S)
    (hdiam : ∀ y∈S,∀ z∈S,‖y-z‖≤R) (hxU : ‖x-U‖=R) (hxD : ‖x-D‖=R) :
    ∃ f g : StrongDual ℝ E, ‖f‖≤1 ∧ ‖g‖≤1 ∧ f (x-D)=R ∧ g (x-U)=R ∧
      0<f (tiltAxis P U D γ) ∧ g (tiltAxis P U D γ)<0 ∧
      (∀ z∈S,f z≤f x) ∧ (∀ z∈S,g z≤g x) := by
  obtain ⟨f,hf,hfD,hfp,hfS⟩ := exists_tilted_anchor_normer (S := S) P
    (fun i => lam i+β*γ i) hR h.down_pos hxD (fun i => hdiam x hx _ (hP i))
    (fun z hz => hdiam z hz D hD) (h.lower_tilt_identity γ hγ) hGD hDspan
  obtain ⟨g,hg,hgU,hgn,hgS⟩ := exists_tilted_anchor_normer (S := S) P
    (fun i => lam i-α*γ i) hR h.up_pos hxU (fun i => hdiam x hx _ (hP i))
    (fun z hz => hdiam z hz U hU) (h.upper_tilt_identity γ hγ) hGU hUspan
  exact ⟨f,g,hf,hg,hfD,hgU,hfp,by simpa only [map_neg,neg_pos] using hgn,hfS,hgS⟩

/-- Endpoints of the admissible polygon can be approached by strict
tilts on the segment from the center. -/
theorem BipyramidBalance.strictly_inside_tilt_segment
    {P : Fin 3 → E} {U D : E} {lam : Fin 3 → ℝ} {α β : ℝ}
    (h : BipyramidBalance P U D lam α β) (γ : Fin 3 → ℝ)
    (hU : ∀ i,0≤lam i-α*γ i) (hD : ∀ i,0≤lam i+β*γ i)
    {θ : ℝ} (hθ : 0≤θ) (hθ' : θ<1) :
    (∀ i,0<lam i-α*(θ*γ i)) ∧ ∀ i,0<lam i+β*(θ*γ i) := by
  constructor
  · intro i
    have hi := strict_combination_before_endpoint (h.base_pos i) (hU i) hθ hθ'
    linarith only [hi]
  · intro i
    have hi := strict_combination_before_endpoint (h.base_pos i) (hD i) hθ hθ'
    linarith only [hi]

end TruthMines.FewDistances.ThreeDistance64
