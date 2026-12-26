module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Connectedness of the lower-rank ends of rays

In the space of two-sided perturbations at a point, each ray will
meet a compact set of lower-rank splits exactly once. Radial projection
identifies this set with a sphere, connected in dimension at least two.
-/

@[expose] public section

namespace TruthMines.Results.RuskaiAudenaert
open Set Metric Module
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem preconnected_of_image {S : Set E} {f : E → E} (hc : IsCompact S)
    (hf : ContinuousOn f S) (hi : InjOn f S) (hp : IsPreconnected (f '' S)) :
    IsPreconnected S := by
  apply isPreconnected_closed_iff.mpr
  intro u v hu hv hs hsu hsv
  have a := (hc.inter_right hu).image_of_continuousOn (hf.mono inter_subset_left)
  have b := (hc.inter_right hv).image_of_continuousOn (hf.mono inter_subset_left)
  have sub : f '' S ⊆ f '' (S ∩ u) ∪ f '' (S ∩ v) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hs hx).imp (fun h => ⟨x, ⟨hx, h⟩, rfl⟩) (fun h => ⟨x, ⟨hx, h⟩, rfl⟩)
  obtain ⟨x, hx, hxu⟩ := hsu
  obtain ⟨y, hy, hyv⟩ := hsv
  obtain ⟨_, _, ⟨z, ⟨hz, hzu⟩, rfl⟩, ⟨w, ⟨hw, hwv⟩, eq⟩⟩ :=
    isPreconnected_closed_iff.mp hp _ _ a.isClosed b.isClosed sub
      ⟨f x, ⟨x, hx, rfl⟩, ⟨x, ⟨hx, hxu⟩, rfl⟩⟩
      ⟨f y, ⟨y, hy, rfl⟩, ⟨y, ⟨hy, hyv⟩, rfl⟩⟩
  exact ⟨z, hz, hzu, hi hw hz eq ▸ hwv⟩

private def radial (x y : E) := ‖y-x‖⁻¹ • (y-x)

private theorem radial_inj {x : E} {S : Set E} (hx : x ∉ S)
    (ho : ∀ y ∈ S, ∀ z ∈ S, y ∉ openSegment ℝ x z) : InjOn (radial x) S := by
  have pos (y) (hy : y ∈ S) : 0 < ‖y-x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hx (e ▸ hy))
  have no (y) (hy : y ∈ S) (z) (hz : z ∈ S) (e : radial x y = radial x z) :
      ¬ ‖y-x‖ < ‖z-x‖ := by
    intro lt
    have py := pos y hy
    have pz := pos z hz
    have l := (div_lt_one pz).mpr lt
    have h : y-x = (‖y-x‖ / ‖z-x‖) • (z-x) := by
      simpa only [radial, smul_smul, mul_inv_cancel₀ py.ne', one_smul, div_eq_mul_inv]
        using congrArg (‖y-x‖ • ·) e
    apply ho y hy z hz
    refine ⟨1 - ‖y-x‖ / ‖z-x‖, ‖y-x‖ / ‖z-x‖, sub_pos.mpr l, div_pos py pz,
      sub_add_cancel _ _, ?_⟩
    calc
      _ = (‖y-x‖ / ‖z-x‖) • (z-x) + x := by module
      _ = y := by rw [← h, sub_add_cancel]
  intro y hy z hz e
  have eq := le_antisymm (not_lt.mp (no z hz y hy e.symm)) (not_lt.mp (no y hy z hz e))
  unfold radial at e
  rw [← eq] at e
  exact sub_left_inj.mp (smul_right_injective E (inv_ne_zero (pos y hy).ne') e)

theorem radial_preconnected [FiniteDimensional ℝ E] {x : E} {L : Set E}
    (hc : IsCompact L) (hx : x ∉ L)
    (ho : ∀ y ∈ L, ∀ z ∈ L, y ∉ openSegment ℝ x z)
    (W : Submodule ℝ E) (hd : 1 < finrank ℝ W)
    (hit : ∀ v ∈ W, v ≠ 0 → ∃ t : ℝ, 0 < t ∧ x + t • v ∈ L) :
    IsPreconnected (L ∩ {y | y-x ∈ W}) := by
  let S := L ∩ {y | y-x ∈ W}
  have compact : IsCompact S := hc.inter_right
    (W.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
  have nz (y) (hy : y ∈ S) : y-x ≠ 0 :=
    sub_ne_zero.mpr fun h => hx (h ▸ hy.1)
  have hf : ContinuousOn (radial x) S :=
    ((continuous_id.sub continuous_const).norm.continuousOn.inv₀
      (fun y hy => norm_ne_zero_iff.mpr (nz y hy))).smul
      (continuous_id.sub continuous_const).continuousOn
  apply preconnected_of_image compact hf
    (radial_inj (fun h => hx h.1) (fun y hy z hz => ho y hy.1 z hz.1))
  have img : radial x '' S = W.subtype '' sphere (0 : W) 1 := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hw : radial x z ∈ W := W.smul_mem _ hz.2
      refine ⟨⟨_, hw⟩, ?_, rfl⟩
      rw [mem_sphere, dist_zero_right]
      change ‖radial x z‖ = 1
      rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz z hz))]
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere, dist_zero_right] at hv
      change ‖(v : E)‖ = 1 at hv
      obtain ⟨t, ht, h⟩ := hit v v.property (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
      refine ⟨_, ⟨h, ?_⟩, ?_⟩
      · change x + t • (v : E) - x ∈ W
        rw [add_sub_cancel_left]
        exact W.smul_mem _ v.property
      · rw [radial, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          hv, mul_one, inv_smul_smul₀ ht.ne']
        rfl
  change IsPreconnected (radial x '' S)
  rw [img]
  exact (isPreconnected_sphere (one_lt_rank_of_one_lt_finrank hd) 0 1).image W.subtype
    continuous_subtype_val.continuousOn

end
end TruthMines.Results.RuskaiAudenaert
