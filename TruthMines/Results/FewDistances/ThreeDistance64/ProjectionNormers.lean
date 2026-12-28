module

public import TruthMines.Results.FewDistances.ThreeDistance64.MetricReduction

/-! # The mixed normers used in the two-apex projection -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem dual_eval_abs_le (f : StrongDual ℝ E) (hf : ‖f‖ ≤ 1) (z : E) :
    |f z| ≤ ‖z‖ := by
  rw [← Real.norm_eq_abs]
  exact (f.le_opNorm z).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg z))

theorem dual_eval_le (f : StrongDual ℝ E) (hf : ‖f‖ ≤ 1) (z : E) :
    f z ≤ ‖z‖ := (le_abs_self _).trans (dual_eval_abs_le f hf z)

theorem exists_mixing_parameter {s t : ℝ} (hs : s ≤ 0) (ht : 0 ≤ t) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * s + (1 - θ) * t = 0 := by
  by_cases h : 0 < t - s
  · let θ := t / (t - s)
    have hθ : θ * (t - s) = t := div_mul_cancel₀ _ h.ne'
    exact ⟨θ, div_nonneg ht h.le, (div_le_iff₀ h).2 (by linarith), by nlinarith only [hθ]⟩
  · exact ⟨0, le_rfl, by norm_num, by linarith⟩

noncomputable def blendDual (θ : ℝ) (f g : StrongDual ℝ E) : StrongDual ℝ E :=
  θ • f + (1 - θ) • g

theorem blendDual_apply (θ : ℝ) (f g : StrongDual ℝ E) (z : E) :
    blendDual θ f g z = θ * f z + (1 - θ) * g z := by
  simp [blendDual, smul_eq_mul]

theorem norm_blendDual_le_one {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    {f g : StrongDual ℝ E} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) :
    ‖blendDual θ f g‖ ≤ 1 := by
  have hbar : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'
  calc
    _ ≤ ‖θ • f‖ + ‖(1 - θ) • g‖ := norm_add_le _ _
    _ = θ * ‖f‖ + (1 - θ) * ‖g‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hθ, abs_of_nonneg hbar]
    _ ≤ θ * 1 + (1 - θ) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hf hθ) (mul_le_mul_of_nonneg_left hg hbar)
    _ = 1 := by ring

/-- A mark at the diameter from two anchors has a supporting functional
killing the anchor direction, with the midpoint margin used in projection. -/
theorem exists_two_anchor_support {S : Set E} {x p q : E} {R : ℝ}
    (hp : p ∈ S) (hq : q ∈ S)
    (hdiam : ∀ a ∈ S, ∀ b ∈ S, ‖a - b‖ ≤ R)
    (hxp : ‖x - p‖ = R) (hxq : ‖x - q‖ = R) :
    ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ g (p - q) = 0 ∧
      (∀ z ∈ S, g z ≤ g x) ∧
      R - ‖p - q‖ / 2 ≤ g (x - (1 / 2 : ℝ) • (p + q)) := by
  obtain ⟨f, hf, hfEq⟩ := exists_dual_vector'' ℝ (x - p)
  obtain ⟨g, hg, hgEq⟩ := exists_dual_vector'' ℝ (x - q)
  have hfx : f (x - p) = R := by simpa [hxp] using hfEq
  have hgx : g (x - q) = R := by simpa [hxq] using hgEq
  have hfv : f (p - q) ≤ 0 := by
    have he := dual_eval_le f hf (x - q)
    rw [hxq, show x - q = (x - p) + (p - q) by abel, map_add, hfx] at he
    linarith
  have hgv : 0 ≤ g (p - q) := by
    have he := dual_eval_le g hg (x - p)
    rw [hxp, show x - p = (x - q) - (p - q) by abel, map_sub, hgx] at he
    linarith
  obtain ⟨θ,hθ,hθ',hz⟩ := exists_mixing_parameter hfv hgv
  have hbar : 0 ≤ 1 - θ := sub_nonneg.mpr hθ'
  refine ⟨blendDual θ f g, norm_blendDual_le_one hθ hθ' hf hg, ?_, ?_, ?_⟩
  · rw [blendDual_apply]
    exact hz
  · intro z hz'
    have h₁ := (dual_eval_le f hf (z - p)).trans (hdiam z hz' p hp)
    have h₂ := (dual_eval_le g hg (z - q)).trans (hdiam z hz' q hq)
    have hfzx : f z ≤ f x := by
      rw [← hfx, map_sub, map_sub] at h₁
      linarith
    have hgzx : g z ≤ g x := by
      rw [← hgx, map_sub, map_sub] at h₂
      linarith
    rw [blendDual_apply, blendDual_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left hfzx hθ) (mul_le_mul_of_nonneg_left hgzx hbar)
  · let m := (1/2 : ℝ) • (p + q)
    change R - ‖p - q‖ / 2 ≤ blendDual θ f g (x-m)
    have hfm : R - ‖p - q‖ / 2 ≤ f (x - m) := by
      have low := (abs_le.mp (dual_eval_abs_le f hf (p - q))).1
      rw [show x - m = (x - p) + (1/2 : ℝ) • (p - q) by unfold m; module,
        map_add, map_smul, hfx, smul_eq_mul]
      linarith
    have hgm : R - ‖p - q‖ / 2 ≤ g (x - m) := by
      have high := (abs_le.mp (dual_eval_abs_le g hg (p - q))).2
      rw [show x - m = (x - q) - (1/2 : ℝ) • (p - q) by unfold m; module,
        map_sub, map_smul, hgx, smul_eq_mul]
      linarith
    rw [blendDual_apply]
    linarith only [add_le_add (mul_le_mul_of_nonneg_left hfm hθ)
      (mul_le_mul_of_nonneg_left hgm hbar)]

/-- The longer-step normer is nonpositive on the other step of an
ultrametric triple. -/
theorem normer_nonpositive_of_longer_step {x y : E} {f : StrongDual ℝ E}
    (hf : ‖f‖ ≤ 1) (hn : f x = ‖x‖) (hultra : ‖x + y‖ ≤ ‖x‖) : f y ≤ 0 := by
  have he := (dual_eval_le f hf (x + y)).trans hultra
  rw [map_add, hn] at he
  linarith

theorem normalized_longer_step_gap {x y : E} {a b : ℝ} (hb : 0 ≤ b)
    (hultra : ‖x + y‖ ≤ ‖x‖) : a * ‖x‖ ≤ ‖a • x - b • y‖ := by
  obtain ⟨f,hf,hEq⟩ := exists_dual_vector'' ℝ x
  have hfx : f x = ‖x‖ := by simpa using hEq
  have hfneg := normer_nonpositive_of_longer_step hf hfx hultra
  calc
    _ ≤ f (a • x - b • y) := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hfx]
      linarith [mul_nonpos_of_nonneg_of_nonpos hb hfneg]
    _ ≤ _ := dual_eval_le f hf _

end TruthMines.FewDistances.ThreeDistance64
