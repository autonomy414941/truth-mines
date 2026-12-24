module

public import TruthMines.MixedRamification.Positivity

/-!
# Full transcendental periods for the simultaneous comparison

The same arc avoids the rational orthogonals in either polarization.
The normalization changes by a positive real scalar.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

/-- No rational vector of the six-space is of type (1,1) at the
period. The ambient marked K3 lattice also has the constant part. -/
def Full (q : QuadraticForm ℚ Six) (x y : ℝ ⊗[ℚ] Six) : Prop :=
  ∀ w : Six, (q.baseChange ℝ).polarBilin x (1 ⊗ₜ[ℚ] w) = 0 →
    (q.baseChange ℝ).polarBilin y (1 ⊗ₜ[ℚ] w) = 0 → w = 0

/-- All the comparisons use exactly the same oriented real plane. -/
def HasPeriod (q : QuadraticForm ℚ Six) (a : ℝ) : Prop :=
  ∃ b c : ℝ, 0 < b ∧ 0 < c ∧
    UnitPlane q (b • moving a) (c • project column) ∧
    Full q (b • moving a) (c • project column)

theorem normalize {q : QuadraticForm ℚ Six} {x : ℝ ⊗[ℚ] Six}
    (hx : 0 < q.baseChange ℝ x) :
    q.baseChange ℝ ((Real.sqrt (q.baseChange ℝ x))⁻¹ • x) = 1 := by
  rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

theorem has_period {a : ℝ} (h : a ∈ Set.Ioo (0 : ℝ) 1 \ exceptional) : HasPeriod Q a := by
  let b := (Real.sqrt (Q.baseChange ℝ (moving a)))⁻¹
  let c := (Real.sqrt (Q.baseChange ℝ (project column)))⁻¹
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.2 (moving_positive h.1))
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 column_positive)
  refine ⟨b,c,hb,hc,⟨normalize (moving_positive h.1), normalize column_positive,?_⟩,?_⟩
  · rw [map_smul, map_smul, LinearMap.smul_apply, moving_column, smul_zero, smul_zero]
  intro w hx hy
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hx hy
  exact no_rational_orthogonal h.2 ((mul_eq_zero.mp hx).resolve_left hb.ne')
    ((mul_eq_zero.mp hy).resolve_left hc.ne')

theorem has_period_change {q r : QuadraticForm ℚ Six} {C : Module.End ℚ Six} {a : ℝ}
    (p : HasPeriod q a) (e : Change q r sqrtFive C 5)
    {α β : ℚ} (he : ∀ x, C x = α • x + β • sqrtFive x)
    (hc : 0 < (α : ℝ) + (β : ℝ)*t) : HasPeriod r a := by
  obtain ⟨b,g,hb,hg,hu,hf⟩ := p
  let c := (α : ℝ) + (β : ℝ)*t
  have e₁ : C.baseChange ℝ (b • moving a) = c • b • moving a := by
    rw [baseChange_lincomb he, map_smul, moving_eigen, smul_comm b t, smul_smul (β:ℝ),
      ← add_smul]
  have e₂ : C.baseChange ℝ (g • project column) = c • g • project column := by
    rw [baseChange_lincomb he, map_smul, project_eigen, smul_comm g t, smul_smul (β:ℝ),
      ← add_smul]
  have hp : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  refine ⟨Real.sqrt c * b, Real.sqrt c * g, mul_pos hp hb, mul_pos hp hg, ?_⟩
  rw [mul_smul, mul_smul]
  refine ⟨hu.change e hc e₁ e₂, ?_⟩
  intro w hx hy
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hx hy
  apply hf
  · rw [← e.real_polar, e₁, map_smul, LinearMap.smul_apply,
      (mul_eq_zero.mp hx).resolve_left hp.ne', smul_zero]
  · rw [← e.real_polar, e₂, map_smul, LinearMap.smul_apply,
      (mul_eq_zero.mp hy).resolve_left hp.ne', smul_zero]

end Family

end

end TruthMines.MixedRamification
