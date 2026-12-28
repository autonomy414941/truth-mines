module

public import TruthMines.Results.WilsonWeakCoupling.Entry
public import TruthMines.Results.WilsonWeakCoupling.Mode
public import TruthMines.Results.WilsonWeakCoupling.Saturation

/-!
# A square-root weak-coupling exponent on every cubic SU(2) torus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel
open WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped ENNReal InnerProductSpace

variable {L : ℕ} [NeZero L]

private theorem ground {s v : ℝ} (hv : 0 < v)
    (hn : ∀ g : State L, ‖spatialPhysicalWilsonTransfer (s^2) g‖ ≤ v * ‖g‖)
    {f : State L} (hf : f ≠ 0) (he : spatialPhysicalWilsonTransfer (s^2) f = (v : ℂ) • f) :
    ∃ A : C(Slice L, ℝ), (∀ U, 0 < A U) ∧ (bare L s).step (law L) A = v • A := by
  obtain ⟨F, ⟨W, hw⟩, hrep, hF⟩ := representative hv hf he
  let A : C(Slice L, ℝ) := ⟨_, F.continuous.norm⟩
  have ha (V) : 0 ≤ A V := norm_nonneg (F V)
  obtain ⟨g, _, hg⟩ := exists_gauge_modulus f
  have hg' : (g.1 : Slice L → ℂ) =ᵐ[law L] fun V => (A V : ℂ) := by
    filter_upwards [hg, hrep] with V hv₁ hv₂
    rw [hv₁, hv₂]
    rfl
  have h (U) : v * A U ≤ (bare L s).step (law L) A U := by
    have hc := norm_integral_le_integral_norm (μ := law L)
      (fun V => ((bare L s).K U V : ℂ) * F V)
    rw [hF] at hc
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
      Real.norm_of_nonneg ((bare L s).pos U _).le] at hc
    exact hc
  have heq := saturate hv hn hg' ha h
  refine ⟨A, fun U => ?_, heq⟩
  have hp := (bare L s).step_pos (law L) ha (y := W) (norm_pos_iff.mpr hw) U
  rw [heq, ContinuousMap.smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp hv.le

private theorem gap_from_modes (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] {β r : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (hm : ∀ (v : ℝ), 0 < v →
      (∀ g : gaugeFixed (S := S) (N := N), ‖spatialPhysicalWilsonTransfer β g‖ ≤ v * ‖g‖) →
      ∀ f : gaugeFixed (S := S) (N := N), f ≠ 0 →
        spatialPhysicalWilsonTransfer β f = (v : ℂ) • f →
      ∀ w : ℝ, 0 < w → w < v → ∀ g : gaugeFixed (S := S) (N := N), g ≠ 0 →
        spatialPhysicalWilsonTransfer β g = (w : ℂ) • g → w ≤ r * v) :
    ∃ (Ω : gaugeFixed (S := S) (N := N)) (v : ℝ), ‖Ω‖ = 1 ∧ 0 < v ∧
      spatialPhysicalWilsonTransfer β Ω = (v : ℂ) • Ω ∧
      spectrum ℝ (vacuumRestriction (spatialPhysicalWilsonTransfer β) Ω) ⊆
        Set.Icc 0 (r * v) := by
  let T := transfer N S hβ
  have h := exists_wilson_vacuum N S hβ
  let i := h.choose
  have hi := h.choose_spec.1
  have ht := h.choose_spec.2.1
  have hb := h.choose_spec.2.2
  have hgap := mul_nonneg hr hi.le
  simp only [← op_eq N S hβ] at hm ⊢
  refine ⟨T.basis i, T.value i, T.basis.orthonormal.1 i, hi, T.eigen i,
    T.vacuum_interval i hgap ?_⟩
  intro j hj
  rcases le_or_gt (T.value j) 0 with hw|hw
  · exact hw.trans hgap
  have hlt : T.value j < T.value i :=
    (hb j hj).trans_lt (mul_lt_of_lt_one_left hi (hopfRatio_mem S hβ).2)
  have hn (g) := T.norm_op_le g hi.le (fun k _ => ht k)
  have hnz := T.basis.orthonormal.ne_zero
  exact hm _ hi hn _ (hnz i) (T.eigen i) _ hw hlt _ (hnz j) (T.eigen j)

/-- The relative spectral gap of the isotropic Wilson transfer on the
full Gauss-fixed space of a periodic cubic SU(2) slice is at least
`exp (-10^37 L^3 √β)` for every `β ≥ 1`. The constant is universal.
The bound deteriorates with spatial volume. -/
theorem weak_coupling_gap (L : ℕ) [NeZero L] {β : ℝ} (hβ : 1 ≤ β) :
    ∃ (Ω : gaugeFixed (S := cube L) (N := 2)) (v : ℝ), ‖Ω‖ = 1 ∧ 0 < v ∧
      spatialPhysicalWilsonTransfer β Ω = (v : ℂ) • Ω ∧
      spectrum ℝ (vacuumRestriction (spatialPhysicalWilsonTransfer β) Ω) ⊆
        Set.Icc 0 ((1 - Real.exp (-(10^37 * L^3 * Real.sqrt β))) * v) := by
  have hβ' := zero_le_one.trans hβ
  refine gap_from_modes 2 (cube L) hβ'
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) ?_
  intro v hv hn f hf he w hw hwv g hg heg
  rw [← Real.sq_sqrt hβ'] at hn he heg
  obtain ⟨A, ha, heq⟩ := ground hv hn hf he
  obtain ⟨B, hB, hne⟩ := real_mode hw hg heg
  exact bare_gap (Real.one_le_sqrt.mpr hβ) ha heq hB hne hwv

end TruthMines.WilsonWeakCoupling
