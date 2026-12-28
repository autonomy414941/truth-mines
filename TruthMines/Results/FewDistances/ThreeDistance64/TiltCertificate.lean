module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionOrder

/-! # Opposed normers imply strict projected position, and preserve orientation -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strict barycentric displacement from a diameter anchor gives a
support with a strict sign on the tilt direction. -/
theorem exists_tilted_anchor_normer {ι : Type*} [Fintype ι]
    {S : Set E} {x p v : E} {R t : ℝ} (u : ι → E) (a : ι → ℝ)
    (hR : 0 < R) (ht : 0 < t) (hxp : ‖x - p‖ = R)
    (hu : ∀ i, ‖x - u i‖ ≤ R) (hS : ∀ z ∈ S, ‖z - p‖ ≤ R)
    (hdir : t • v = ∑ i, a i • (u i - p)) (ha : ∀ i, 0 < a i)
    (hs : Submodule.span ℝ (Set.range (fun i => u i - p)) = ⊤) :
    ∃ f : StrongDual ℝ E, ‖f‖ ≤ 1 ∧ f (x - p) = R ∧ 0 < f v ∧
      ∀ z ∈ S, f z ≤ f x := by
  obtain ⟨f,hf,hfp⟩ := exists_dual_vector'' ℝ (x - p)
  have he : f (x - p) = R := by simpa [hxp] using hfp
  have hnon (i : ι) : 0 ≤ f (u i - p) := by
    have hh := (dual_eval_le f hf (x - u i)).trans (hu i)
    rw [← he, map_sub, map_sub] at hh
    rw [map_sub]
    linarith
  have hpos : 0 < f v := positive_direction_of_strict_weighted_support f _ a ht hdir ha hnon hs
    ⟨x-p, by rw [he]; exact hR⟩
  refine ⟨f,hf,he,hpos,?_⟩
  intro z hz
  have hh := (dual_eval_le f hf (z - p)).trans (hS z hz)
  rw [← he, map_sub, map_sub] at hh
  linarith

/-- Opposed supporting signs force a projected weighted average to be an
actual weighted average. The latter is excluded by the ultrametric. -/
theorem not_projected_weighted_average {ι : Type*}
    (s : Finset ι) (u : ι → E) (a : ι → ℝ) (x v : E)
    (f g : StrongDual ℝ E) (hfp : 0 < f v) (hgn : g v < 0)
    (hf : ∀ i ∈ s, f (u i) ≤ f x) (hg : ∀ i ∈ s, g (u i) ≤ g x)
    (hn : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) (hsum : ∑ i ∈ s, a i = 1)
    (hx : ∀ i ∈ s, x ≠ u i)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ‖u i - u j‖ ≤ max ‖x - u i‖ ‖x - u j‖)
    (q : ℝ) : x - (∑ i ∈ s, a i • u i) ≠ q • v := by
  intro hbalance
  let m := ∑ i ∈ s, a i • u i
  have he (F : StrongDual ℝ E) (hF : ∀ i ∈ s, F (u i) ≤ F x) : F m ≤ F x := by
    calc
      F m = ∑ i ∈ s, a i * F (u i) := by simp [m, map_sum, smul_eq_mul]
      _ ≤ ∑ i ∈ s, a i * F x := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_left (hF i hi) (ha i hi).le)
      _ = F x := by rw [← Finset.sum_mul, hsum, one_mul]
  change x - m = q • v at hbalance
  have heq (F : StrongDual ℝ E) : F x - F m = q * F v := by
    simpa only [map_sub, map_smul, smul_eq_mul] using congrArg (fun z : E => F z) hbalance
  have hf' : 0 ≤ q * f v := by rw [← heq f]; exact sub_nonneg.mpr (he f hf)
  have hg' : 0 ≤ q * g v := by rw [← heq g]; exact sub_nonneg.mpr (he g hg)
  have hq : q = 0 := by
    rcases lt_trichotomy q 0 with hlt | heq' | hgt
    · linarith [mul_neg_of_neg_of_pos hlt hfp]
    · exact heq'
    · linarith [mul_neg_of_pos_of_neg hgt hgn]
  rw [hq, zero_smul] at hbalance
  obtain ⟨F,_,hF⟩ := exists_strict_weighted_support_of_ultrametric s u a x hn ha hsum hx hu
  change F m < F x at hF
  exact (ne_of_lt hF) (congrArg (fun z : E => F z) (sub_eq_zero.mp hbalance)).symm

/-- An affine sign at the initial end of a ray cannot reverse at its far
end unless it vanishes at a parameter strictly less than one. -/
theorem affine_endpoint_nonneg_of_nonzero_before_one {a b : ℝ}
    (ha : 0 < a) (hnz : ∀ θ : ℝ, 0 ≤ θ → θ < 1 → (1-θ)*a + θ*b ≠ 0) : 0 ≤ b := by
  by_contra! hb
  have hden : 0 < a - b := by linarith
  let θ := a / (a - b)
  have h₀ : 0 ≤ θ := div_nonneg ha.le hden.le
  have h₁ : θ < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hm : θ * (a - b) = a := div_mul_cancel₀ _ hden.ne'
  apply hnz θ h₀ h₁
  calc
    _ = a - θ * (a - b) := by ring
    _ = 0 := by rw [hm, sub_self]

theorem strict_combination_before_endpoint {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    0 < (1-θ)*a + θ*b :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hθ') ha) (mul_nonneg hθ hb)

end TruthMines.FewDistances.ThreeDistance64
