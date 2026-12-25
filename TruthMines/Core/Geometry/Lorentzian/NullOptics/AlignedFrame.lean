module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! # Aligning the existing signed observer basis with a spacelike axis

An ordinary reflection in the positive orthogonal complement preserves
the indefinite metric and fixes the prescribed observer. This lets the
existing signed basis construction align its first spatial axis with any
specified perpendicular unit vector, without duplicating the positive
observer inner product or requiring a new frame construction.
-/
@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.ObserverFrame
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : M}
local notation "V" => TangentSpace I p

/-- Prescribe the observer and a perpendicular unit spacelike vector in
the true tangent fibre. The original signed frame is transported by a
metric-preserving reflection. -/
theorem observer_basis_signed_pair (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4) {t u : V}
    (ht : g.form p t t = -1) (htu : g.form p t u = 0) (hu : g.form p u u = 1) :
    ∃ b : Module.Basis (Fin 4) ℝ V, b 0 = t ∧ b 1 = u ∧
      ∀ i j, g.form p (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
  obtain ⟨b,hb,hG⟩ := observer_basis_signed g hdim ht
  by_cases h : b 1 = u
  · exact ⟨b,hb,h,hG⟩
  let w := b 1 - u
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have ht1 : g.form p t (b 1) = 0 := by rw [← hb, hG]; norm_num
  have hw_t : g.form p t w = 0 := by simp [w, ht1, htu]
  have hww : 0 < g.form p w w := positive_perpendicular g (by linarith [ht]) hw hw_t
  let a := 2 / g.form p w w
  let R : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - (a • g.form p w).smulRight w
  have act (v : V) : R v = v - (a * g.form p w v) • w := by
    simp [R, smul_eq_mul]
  have mul_a : a * g.form p w w = 2 := by
    exact div_mul_cancel₀ 2 hww.ne'
  have pairing (v : V) : g.form p w (R v) = -g.form p w v := by
    rw [act]
    simp only [map_sub, map_smul, smul_eq_mul]
    calc
      _ = g.form p w v - (a * g.form p w w) * g.form p w v := by ring
      _ = _ := by rw [mul_a]; ring
  have inv (v : V) : R (R v) = v := by
    rw [act (R v), pairing, act v]
    module
  have preserve (v z : V) : g.form p (R v) (R z) = g.form p v z := by
    rw [act v]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [pairing, act z]
    simp only [map_sub, map_smul, smul_eq_mul, g.symmetric p v w]
    ring
  have fix : R t = t := by
    rw [act, g.symmetric p w t, hw_t, mul_zero, zero_smul, sub_zero]
  have b11 : g.form p (b 1) (b 1) = 1 := by rw [hG]; norm_num
  have ww : g.form p w w = 2 * g.form p w (b 1) := by
    simp [w, hu, b11, g.symmetric p u (b 1)]
    ring
  have mult : a * g.form p w (b 1) = 1 := by
    rw [ww] at mul_a
    nlinarith [mul_a]
  have aim : R (b 1) = u := by
    rw [act, mult, one_smul]
    simp [w]
  let L : V ≃ₗ[ℝ] V := LinearEquiv.ofInvolutive R.toLinearMap inv
  let b' := b.map L
  have eq (i : Fin 4) : b' i = R (b i) := rfl
  refine ⟨b', ?_, ?_, ?_⟩
  · rw [eq, hb, fix]
  · rw [eq, aim]
  · intro i j
    rw [eq, eq, preserve, hG]

end TruthMines.Core.Geometry.Lorentzian.ObserverFrame
