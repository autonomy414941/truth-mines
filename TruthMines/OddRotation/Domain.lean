module

public import TruthMines.OddRotation.Positive

/-!
# Exhaustion of the ternary period domain by the graph chart
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

def coord (P : Submodule ℝ V) : P →ₗ[ℝ] ℝ × ℝ :=
  ((LinearMap.proj 0).prod (LinearMap.proj 1)).comp P.subtype

theorem coord_bijective {P : Submodule ℝ V}
    (h : positiveSpace P 2) (hP : P ≤ ternary) : Function.Bijective (coord P) := by
  have hi : Function.Injective (coord P) := by
    intro x y hxy
    by_contra hne
    have hz : x.val - y.val ≠ 0 := fun e => hne (Subtype.ext (sub_eq_zero.mp e))
    have hh := h.2 _ (P.sub_mem x.property y.property) hz
    have h₀ : x.val 0 = y.val 0 := congrArg Prod.fst hxy
    have h₁ : x.val 1 = y.val 1 := congrArg Prod.snd hxy
    have hx : x.val 2 = 0 := hP x.property
    have hy : y.val 2 = 0 := hP y.property
    rw [lorentz_apply] at hh
    simp only [Pi.sub_apply, h₀, h₁, hx, hy, sub_self, mul_zero, add_zero] at hh
    nlinarith [sq_nonneg (x.val 3 - y.val 3)]
  have hr : (coord P).range = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [LinearMap.finrank_range_of_inj hi, h.1, finrank_top, finrank_prod, finrank_self]
  refine ⟨hi, fun y => ?_⟩
  exact show y ∈ (coord P).range from hr.symm ▸ (Submodule.mem_top : y ∈ (⊤ : Submodule ℝ _))

theorem period_chart {P : Submodule ℝ V}
    (h : positiveSpace P 2) (hP : P ≤ ternary) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 < 1 ∧ P = period a b := by
  obtain ⟨hi, hs⟩ := coord_bijective h hP
  obtain ⟨u, hu⟩ := hs (1, 0)
  obtain ⟨v, hv⟩ := hs (0, 1)
  have he : P = period (u.val 3) (v.val 3) := by
    apply Submodule.eq_of_le_of_finrank_eq _ (h.1.trans (dim_period _ _).symm)
    intro x hx
    refine mem_period.mpr ⟨?_, hP hx⟩
    have eq : (⟨x,hx⟩ : P) = x 0 • u + x 1 • v := by
      apply hi
      rw [map_add, map_smul, map_smul, hu, hv]
      change (x 0,x 1) = _
      simp
    have h₃ := congrArg (fun p : P => p.val 3) eq
    change x 3 = x 0 * u.val 3 + x 1 * v.val 3 at h₃
    rw [h₃, mul_comm (x 0), mul_comm (x 1)]
  exact ⟨_, _, period_radius (he ▸ h), he⟩

end

end TruthMines.OddRotation
