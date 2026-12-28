module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionNormers

/-! # Mixing diameter supports along both sides of a parallelogram -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mix the supports at a pair of parallel anchors, retaining the
transverse sign provided by their translated pair of anchors. -/
theorem exists_parallel_pair_support {S : Set E} {x p q w m : E} {R ρ : ℝ}
    (hx : x ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hpw : p+w ∈ S) (hqw : q+w ∈ S)
    (hd : ∀ a ∈ S, ∀ b ∈ S, ‖a-b‖ ≤ R)
    (hxp : ‖x-p‖ = R) (hxq : ‖x-q‖ = R)
    (hpm : ‖p-m‖ ≤ ρ) (hqm : ‖q-m‖ ≤ ρ) :
    ∃ F : StrongDual ℝ E, ‖F‖ ≤ 1 ∧ F (p-q) = 0 ∧ 0 ≤ F w ∧
      R-ρ ≤ F (x-m) ∧ ∀ y ∈ S, F y ≤ F x := by
  obtain ⟨f,hf,hfp⟩ := exists_dual_vector'' ℝ (x-p)
  obtain ⟨g,hg,hgq⟩ := exists_dual_vector'' ℝ (x-q)
  have hfe : f (x-p) = R := by simpa [hxp] using hfp
  have hge : g (x-q) = R := by simpa [hxq] using hgq
  have hfpq : f (p-q) ≤ 0 := by
    have he := (dual_eval_le f hf (x-q)).trans (hd x hx q hq)
    rw [show x-q=(x-p)+(p-q) by abel,map_add,hfe] at he
    linarith
  have hgpq : 0 ≤ g (p-q) := by
    have he := (dual_eval_le g hg (x-p)).trans (hd x hx p hp)
    rw [show x-p=(x-q)-(p-q) by abel,map_sub,hge] at he
    linarith
  have hfw : 0 ≤ f w := by
    have he := (dual_eval_le f hf (x-(p+w))).trans (hd x hx (p+w) hpw)
    rw [show x-(p+w)=(x-p)-w by abel,map_sub,hfe] at he
    linarith
  have hgw : 0 ≤ g w := by
    have he := (dual_eval_le g hg (x-(q+w))).trans (hd x hx (q+w) hqw)
    rw [show x-(q+w)=(x-q)-w by abel,map_sub,hge] at he
    linarith
  have hfm : R-ρ ≤ f (x-m) := by
    have he := (abs_le.mp (dual_eval_abs_le f hf (p-m))).1
    rw [show x-m=(x-p)+(p-m) by abel,map_add,hfe]
    linarith
  have hgm : R-ρ ≤ g (x-m) := by
    have he := (abs_le.mp (dual_eval_abs_le g hg (q-m))).1
    rw [show x-m=(x-q)+(q-m) by abel,map_add,hge]
    linarith
  obtain ⟨θ,hθ,hθ',hzero⟩ := exists_mixing_parameter hfpq hgpq
  have hb : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  refine ⟨blendDual θ f g,norm_blendDual_le_one hθ hθ' hf hg,?_,?_,?_,?_⟩
  · rwa [blendDual_apply]
  · rw [blendDual_apply]
    exact add_nonneg (mul_nonneg hθ hfw) (mul_nonneg hb hgw)
  · rw [blendDual_apply]
    linarith only [add_le_add (mul_le_mul_of_nonneg_left hfm hθ)
      (mul_le_mul_of_nonneg_left hgm hb)]
  · intro y hy
    have H := (dual_eval_le f hf (y-p)).trans (hd y hy p hp)
    have G := (dual_eval_le g hg (y-q)).trans (hd y hy q hq)
    rw [← hfe,map_sub,map_sub] at H
    rw [← hge,map_sub,map_sub] at G
    rw [blendDual_apply,blendDual_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [H]) hθ)
      (mul_le_mul_of_nonneg_left (by linarith only [G]) hb)

/-- A target at diameter distance from four parallelogram corners has
a supporting normer killing both side directions and retaining the
central margin. -/
theorem exists_parallelogram_support {S : Set E} {x a u v m : E} {R ρ : ℝ}
    (hx : x ∈ S) (ha : a ∈ S) (hu : a+u ∈ S) (hv : a+v ∈ S) (huv : a+u+v ∈ S)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ‖p-q‖ ≤ R)
    (hxa : ‖x-a‖ = R) (hxu : ‖x-(a+u)‖ = R)
    (hxv : ‖x-(a+v)‖ = R) (hxuv : ‖x-(a+u+v)‖ = R)
    (hma : ‖a-m‖ ≤ ρ) (hmu : ‖a+u-m‖ ≤ ρ)
    (hmv : ‖a+v-m‖ ≤ ρ) (hmuv : ‖a+u+v-m‖ ≤ ρ) :
    ∃ F : StrongDual ℝ E, ‖F‖ ≤ 1 ∧ F u = 0 ∧ F v = 0 ∧
      R-ρ ≤ F (x-m) ∧ ∀ y ∈ S, F y ≤ F x := by
  obtain ⟨L,hL,hLu,hLv,hLm,hLT⟩ :=
    exists_parallel_pair_support (w := v) hx ha hu hv huv hd hxa hxu hma hmu
  have hvo : (a+v)+(-v) ∈ S := by simpa using ha
  have huvo : (a+u+v)+(-v) ∈ S := by simpa using hu
  obtain ⟨H,hH,hHu,hHv,hHm,hHT⟩ :=
    exists_parallel_pair_support (w := -v) hx hv huv hvo huvo hd hxv hxuv hmv hmuv
  rw [show a-(a+u) = -u by abel,map_neg,neg_eq_zero] at hLu
  rw [show a+v-(a+u+v) = -u by abel,map_neg,neg_eq_zero] at hHu
  rw [map_neg] at hHv
  obtain ⟨θ,hθ,hθ',hzero⟩ := exists_mixing_parameter (show H v ≤ 0 by linarith) hLv
  have hb : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  refine ⟨blendDual θ H L,norm_blendDual_le_one hθ hθ' hH hL,?_,?_,?_,?_⟩
  · rw [blendDual_apply,hLu,hHu,mul_zero,mul_zero,add_zero]
  · rwa [blendDual_apply]
  · rw [blendDual_apply]
    linarith only [add_le_add (mul_le_mul_of_nonneg_left hHm hθ)
      (mul_le_mul_of_nonneg_left hLm hb)]
  · intro y hy
    rw [blendDual_apply,blendDual_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hHT y hy) hθ)
      (mul_le_mul_of_nonneg_left (hLT y hy) hb)

end TruthMines.FewDistances.ThreeDistance64
