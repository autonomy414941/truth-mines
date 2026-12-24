module

public import TruthMines.Core.Geometry.Lorentzian.NormalLength.RadialPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The exact proper-time comparison on a normal region

The radial squared time is monotone. Its zero set is an initial closed
interval; the proper-time speed there vanishes at interior parameters.
On the remaining positive interval, reverse Schwarz bounds the speed by
the derivative of the radial proper-time potential. Subtract the integral
of the speed and use continuous monotonicity on both intervals. This
handles the null boundary without differentiating a square root at zero.
-/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalCausalPiece
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}
variable {N : NormalChartAt (E := E) (M := M) G p} {T : TimeOrientation G} {r q : M}
variable (P : NormalCausalPiece N T r q)

/-- Actual proper time accumulated from the first parameter. -/
def accumulated (t : ℝ) : ℝ := ∫ s in P.a..t, P.speed s

/-- The difference between the radial proper-time potential and the
length already traveled. -/
def comparison (t : ℝ) : ℝ := P.potential t-P.accumulated t

theorem accumulated_finish : P.accumulated P.b = P.piece.properTime G := rfl

theorem timeSquare_monotone : MonotoneOn P.timeSquare (Icc P.a P.b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _) P.timeSquare_continuousOn
    (fun t ht => (P.hasDerivAt_timeSquare t (Ioo_subset_Icc_self (by
      simpa only [interior_Icc] using ht))).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      have h := Ioo_subset_Icc_self ht
      rw [(P.hasDerivAt_timeSquare t h).deriv]
      exact mul_nonneg (by norm_num) (P.rate_nonneg t h))

theorem accumulated_continuousOn : ContinuousOn P.accumulated (Icc P.a P.b) := by
  have h : IntegrableOn P.speed (uIcc P.a P.b) volume := by
    rw [uIcc_of_le P.piece.ordered.le]
    exact P.speed_continuousOn.integrableOn_Icc
  have H := intervalIntegral.continuousOn_primitive_interval h
  change ContinuousOn (fun x => ∫ t in P.a..x, P.speed t) (uIcc P.a P.b) at H
  rwa [uIcc_of_le P.piece.ordered.le] at H

theorem comparison_continuousOn : ContinuousOn P.comparison (Icc P.a P.b) :=
  (Real.continuous_sqrt.comp_continuousOn P.timeSquare_continuousOn).sub
    P.accumulated_continuousOn

theorem hasDerivAt_accumulated (t : ℝ) (ht : t ∈ Ioo P.a P.b) :
    HasDerivAt P.accumulated (P.speed t) t := by
  have hc := P.speed_continuousOn.mono (Ioo_subset_Icc_self : Ioo P.a P.b ⊆ Icc P.a P.b)
  have hi : IntervalIntegrable P.speed volume P.a t :=
    (P.speed_continuousOn.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo hc t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- On the positive radial interval the exact derivative is the radial
projection rate divided by the potential, minus the actual speed. -/
theorem hasDerivAt_comparison_positive (t : ℝ) (ht : t ∈ Ioo P.a P.b)
    (positive : 0 < P.timeSquare t) :
    HasDerivAt P.comparison (P.rate t/P.potential t-P.speed t) t := by
  have h := ((P.hasDerivAt_timeSquare t (Ioo_subset_Icc_self ht)).sqrt positive.ne').sub
    (P.hasDerivAt_accumulated t ht)
  convert h using 1
  · rfl
  · unfold potential
    have nz : Real.sqrt (P.timeSquare t) ≠ 0 := (Real.sqrt_pos.2 positive).ne'
    field_simp

private theorem comparison_monotone_positive {c d : ℝ}
    (hc : c ∈ Icc P.a P.b) (hd : d ∈ Icc P.a P.b)
    (positive : ∀ t ∈ Ioo c d, 0 < P.timeSquare t) :
    MonotoneOn P.comparison (Icc c d) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (P.comparison_continuousOn.mono (Icc_subset_Icc hc.1 hd.2))
  · intro t ht
    rw [interior_Icc] at ht
    exact (P.hasDerivAt_comparison_positive t (Ioo_subset_Ioo hc.1 hd.2 ht)
      (positive t ht)).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Icc] at ht
  have h := Ioo_subset_Ioo hc.1 hd.2 ht
  rw [(P.hasDerivAt_comparison_positive t h (positive t ht)).deriv]
  exact sub_nonneg_of_le ((le_div_iff₀ (Real.sqrt_pos.2 (positive t ht))).2
    (by simpa only [potential,mul_comm] using P.rate_speed_bound t (Ioo_subset_Icc_self h)))

private theorem comparison_monotone_zero {c d : ℝ}
    (hc : c ∈ Icc P.a P.b) (hd : d ∈ Icc P.a P.b)
    (zero : ∀ t ∈ Icc c d, P.timeSquare t = 0) :
    MonotoneOn P.comparison (Icc c d) := by
  have actual (t : ℝ) (ht : t ∈ Ioo c d) : HasDerivAt P.comparison (0-P.speed t) t := by
    have h := Ioo_subset_Ioo hc.1 hd.2 ht
    have ev : P.potential =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp only [potential,zero s (Ioo_subset_Icc_self hs),Real.sqrt_zero]
    exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ev).sub
      (P.hasDerivAt_accumulated t h)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (P.comparison_continuousOn.mono (Icc_subset_Icc hc.1 hd.2))
  · intro t ht
    rw [interior_Icc] at ht
    exact (actual t ht).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Icc] at ht
  have h := Ioo_subset_Ioo hc.1 hd.2 ht
  rw [(actual t ht).deriv,P.speed_zero_of_timeSquare_zero t h
    (zero t (Ioo_subset_Icc_self ht)),sub_self]

/-- The proper-time potential minus the traveled length is monotone across
the entire original causal piece, even if it begins along a null ray. -/
theorem comparison_monotone : MonotoneOn P.comparison (Icc P.a P.b) := by
  let Z : Set ℝ := Icc P.a P.b ∩ P.timeSquare ⁻¹' ({0}:Set ℝ)
  have closed : IsClosed Z :=
    isClosed_Icc.inter_preimage_val_iff.mp
      (isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp P.timeSquare_continuousOn))
  by_cases hn : Z.Nonempty
  · obtain ⟨c,hc⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isGreatest hn
    have ac := hc.1.1.1
    have cb := hc.1.1.2
    have hc0 : P.timeSquare c = 0 := hc.1.2
    have zero (t : ℝ) (ht : t ∈ Icc P.a c) : P.timeSquare t = 0 := by
      have hi : t ∈ Icc P.a P.b := ⟨ht.1,ht.2.trans cb⟩
      exact le_antisymm ((P.timeSquare_monotone hi hc.1.1 ht.2).trans_eq hc0)
        (P.timeSquare_nonneg t hi)
    have pos (t : ℝ) (ht : t ∈ Ioo c P.b) : 0 < P.timeSquare t := by
      have hi : t ∈ Icc P.a P.b := ⟨ac.trans ht.1.le,ht.2.le⟩
      refine lt_of_le_of_ne (P.timeSquare_nonneg t hi) ?_
      intro h
      exact ht.1.not_ge (hc.2 ⟨hi,h.symm⟩)
    have low := P.comparison_monotone_zero
      (show P.a ∈ Icc P.a P.b from ⟨le_rfl,P.piece.ordered.le⟩) hc.1.1 zero
    have high := P.comparison_monotone_positive hc.1.1
      (show P.b ∈ Icc P.a P.b from ⟨P.piece.ordered.le,le_rfl⟩) pos
    intro s hs t ht st
    by_cases htc : t ≤ c
    · exact low ⟨hs.1,st.trans htc⟩ ⟨ht.1,htc⟩ st
    by_cases hsc : c ≤ s
    · exact high ⟨hsc,hs.2⟩ ⟨hsc.trans st,ht.2⟩ st
    exact (low ⟨hs.1,le_of_not_ge hsc⟩ ⟨ac,le_rfl⟩ (le_of_not_ge hsc)).trans
      (high ⟨le_rfl,cb⟩ ⟨le_of_not_ge htc,ht.2⟩ (le_of_not_ge htc))
  apply P.comparison_monotone_positive ⟨le_rfl,P.piece.ordered.le⟩
    ⟨P.piece.ordered.le,le_rfl⟩
  intro t ht
  have hi := Ioo_subset_Icc_self ht
  exact lt_of_le_of_ne (P.timeSquare_nonneg t hi) (fun eq => hn ⟨t,hi,eq.symm⟩)

/-- The actual proper time of any causal piece starting in the radial
future cone is bounded by the increment of the radial potential. -/
theorem length_le : P.piece.properTime G ≤ P.potential P.b-P.potential P.a := by
  have h := P.comparison_monotone
    (show P.a ∈ Icc P.a P.b from ⟨le_rfl,P.piece.ordered.le⟩)
    (show P.b ∈ Icc P.a P.b from ⟨P.piece.ordered.le,le_rfl⟩) P.piece.ordered.le
  have z : P.accumulated P.a = 0 := by simp [accumulated]
  unfold comparison at h
  rw [z,sub_zero,P.accumulated_finish] at h
  linarith

/-- Equality makes the exact comparison function constant on the piece. -/
theorem comparison_constant (eq : P.piece.properTime G = P.potential P.b-P.potential P.a)
    (t : ℝ) (ht : t ∈ Icc P.a P.b) : P.comparison t = P.comparison P.a := by
  have z : P.accumulated P.a = 0 := by simp [accumulated]
  have hends : P.comparison P.b = P.comparison P.a := by
    unfold comparison
    rw [z,sub_zero,P.accumulated_finish,eq]
    ring
  have h1 := P.comparison_monotone ⟨le_rfl,P.piece.ordered.le⟩ ht ht.1
  have h2 := P.comparison_monotone ht ⟨P.piece.ordered.le,le_rfl⟩ ht.2
  exact le_antisymm (h2.trans_eq hends) h1

/-- A saturating piece has equality in the radial reverse Schwarz bound
at every interior parameter, including at null points. -/
theorem rate_speed_equality (eq : P.piece.properTime G = P.potential P.b-P.potential P.a)
    (t : ℝ) (ht : t ∈ Ioo P.a P.b) : P.potential t*P.speed t = P.rate t := by
  have hi := Ioo_subset_Icc_self ht
  by_cases pos : 0 < P.timeSquare t
  · have ev : P.comparison =ᶠ[𝓝 t] fun _ => P.comparison P.a := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact P.comparison_constant eq s (Ioo_subset_Icc_self hs)
    have d := (hasDerivAt_const t (P.comparison P.a)).congr_of_eventuallyEq ev
    have h := (P.hasDerivAt_comparison_positive t ht pos).unique d
    have h' := sub_eq_zero.mp h
    exact (by rw [mul_comm]; exact ((div_eq_iff (Real.sqrt_pos.2 pos).ne').mp h').symm)
  · have zero : P.timeSquare t = 0 := le_antisymm (le_of_not_gt pos) (P.timeSquare_nonneg t hi)
    have min : IsLocalMin P.timeSquare t := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [zero]
      exact P.timeSquare_nonneg s (Ioo_subset_Icc_self hs)
    have h := min.hasDerivAt_eq_zero (P.hasDerivAt_timeSquare t hi)
    simp only [potential,zero,Real.sqrt_zero,zero_mul]
    linarith

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalCausalPiece
