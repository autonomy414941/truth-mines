import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Unit-Equilateral-Triangle-Avoiding Sets and Upper Banach Density

Formalizes the definitions underlying Optimization Constant `C₁₀₀`: the supremum of the upper
Banach density `d*(E)` over all Lebesgue-measurable subsets `E ⊆ ℝ²` containing no three points
at pairwise Euclidean distance `1`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

open MeasureTheory

/-- The Euclidean plane `ℝ²` equipped with its standard `L²` metric and Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y) ∈ Plane = ℝ²`. -/
def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] theorem mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
@[simp] theorem mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

/-- Three points in `ℝ²` form a unit equilateral triangle when all three pairwise Euclidean
distances equal `1`. -/
def IsUnitEquilateralTriangle (x y z : Plane) : Prop :=
  dist x y = 1 ∧ dist y z = 1 ∧ dist z x = 1

/-- A subset `E ⊆ ℝ²` avoids unit equilateral triangles if no three points of `E` form a unit
equilateral triangle. -/
def AvoidsUnitEquilateralTriangle (E : Set Plane) : Prop :=
  ∀ ⦃x y z : Plane⦄, x ∈ E → y ∈ E → z ∈ E → ¬ IsUnitEquilateralTriangle x y z

/-- Axis-aligned closed square `u + [0, L]²` in `ℝ²` with lower-left corner `u` and side `L`. -/
def squareAt (u : Plane) (L : ℝ) : Set Plane :=
  {p : Plane | ∀ i : Fin 2, u i ≤ p i ∧ p i ≤ u i + L}

/-- Relative Lebesgue area `|E ∩ (u + [0, L]²)| / L²` of `E` inside `squareAt u L`. -/
noncomputable def squareDensityAt (E : Set Plane) (u : Plane) (L : ℝ) : ℝ :=
  (volume (E ∩ squareAt u L)).toReal / (L ^ 2)

/-- Upper Banach density `d*(E) = limsup_{L → ∞} sup_{u ∈ ℝ²} |E ∩ (u + [0, L]²)| / L²`. -/
noncomputable def upperBanachDensity (E : Set Plane) : ℝ :=
  Filter.limsup (fun L : ℝ => ⨆ u : Plane, squareDensityAt E u L) Filter.atTop

/-- Optimization Constant `C₁₀₀`: the supremum of `upperBanachDensity E` over all
Lebesgue-measurable subsets `E ⊆ ℝ²` avoiding unit equilateral triangles. -/
noncomputable def unitEquilateralSupremeDensity : ℝ :=
  sSup {d : ℝ | ∃ E : Set Plane,
    MeasurableSet E ∧ AvoidsUnitEquilateralTriangle E ∧ d = upperBanachDensity E}

theorem avoidsUnitEquilateralTriangle_mono {E F : Set Plane} (hsub : E ⊆ F)
    (hF : AvoidsUnitEquilateralTriangle F) : AvoidsUnitEquilateralTriangle E :=
  fun _ _ _ hx hy hz => hF (hsub hx) (hsub hy) (hsub hz)

theorem isUnitEquilateralTriangle_swap_left {x y z : Plane}
    (h : IsUnitEquilateralTriangle x y z) : IsUnitEquilateralTriangle y x z :=
  ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2.2, by rw [dist_comm]; exact h.2.1⟩

theorem isUnitEquilateralTriangle_swap_right {x y z : Plane}
    (h : IsUnitEquilateralTriangle x y z) : IsUnitEquilateralTriangle x z y :=
  ⟨by rw [dist_comm]; exact h.2.2, by rw [dist_comm]; exact h.2.1, by rw [dist_comm]; exact h.1⟩

/-- Measurability of a coordinate rectangle `{p : Plane | p 0 ∈ s₀ ∧ p 1 ∈ s₁}`. -/
theorem measurableSet_planeBox {s₀ s₁ : Set ℝ}
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) :
    MeasurableSet {p : Plane | p 0 ∈ s₀ ∧ p 1 ∈ s₁} := by
  have hc0 : Continuous (fun p : Plane => p 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun p : Plane => p 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact (hs₀.preimage hc0.measurable).inter (hs₁.preimage hc1.measurable)

/-- Exact Lebesgue volume of a coordinate rectangle `{p : Plane | p 0 ∈ s₀ ∧ p 1 ∈ s₁}`. -/
theorem volume_planeBox {s₀ s₁ : Set ℝ}
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁) :
    volume {p : Plane | p 0 ∈ s₀ ∧ p 1 ∈ s₁} = volume s₀ * volume s₁ := by
  have hm := measurableSet_planeBox hs₀ hs₁
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → Plane) ⁻¹' {p : Plane | p 0 ∈ s₀ ∧ p 1 ∈ s₁} =
      Set.univ.pi ![s₀, s₁] := by
    ext f
    simp [Fin.forall_fin_two]
  rw [hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  rfl

theorem squareAt_eq_planeBox (u : Plane) (L : ℝ) :
    squareAt u L = {p : Plane | p 0 ∈ Set.Icc (u 0) (u 0 + L) ∧ p 1 ∈ Set.Icc (u 1) (u 1 + L)} := by
  ext p
  simp [squareAt, Fin.forall_fin_two]

theorem measurableSet_squareAt (u : Plane) (L : ℝ) : MeasurableSet (squareAt u L) := by
  rw [squareAt_eq_planeBox]
  exact measurableSet_planeBox measurableSet_Icc measurableSet_Icc

theorem volume_squareAt (u : Plane) {L : ℝ} (hL : 0 ≤ L) :
    volume (squareAt u L) = ENNReal.ofReal (L ^ 2) := by
  rw [squareAt_eq_planeBox, volume_planeBox measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc]
  have hsub0 : u 0 + L - u 0 = L := by ring
  have hsub1 : u 1 + L - u 1 = L := by ring
  rw [hsub0, hsub1, ← ENNReal.ofReal_mul hL]
  ring_nf

theorem squareDensityAt_nonneg (E : Set Plane) (u : Plane) (L : ℝ) :
    0 ≤ squareDensityAt E u L := by
  unfold squareDensityAt
  exact div_nonneg ENNReal.toReal_nonneg (sq_nonneg L)

theorem squareDensityAt_le_one (E : Set Plane) (u : Plane) (L : ℝ) :
    squareDensityAt E u L ≤ 1 := by
  unfold squareDensityAt
  by_cases hL : L ≤ 0
  · rcases lt_or_eq_of_le hL with hlt | rfl
    · have hempty : squareAt u L = ∅ := by
        ext p
        simp only [squareAt, Set.mem_empty_iff_false, iff_false]
        change ¬ ∀ i : Fin 2, u i ≤ p i ∧ p i ≤ u i + L
        rw [not_forall]
        exact ⟨0, fun h => by linarith⟩
      simp [hempty]
    · simp
  · push Not at hL
    have hvol := volume_squareAt u (le_of_lt hL)
    have hle : volume (E ∩ squareAt u L) ≤ ENNReal.ofReal (L ^ 2) := by
      rw [← hvol]
      exact measure_mono Set.inter_subset_right
    have hfin : ENNReal.ofReal (L ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hto : (volume (E ∩ squareAt u L)).toReal ≤ L ^ 2 := by
      have h1 := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_ofReal (sq_nonneg L)] at h1
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    exact (div_le_one hL2).mpr hto

theorem iSup_squareDensityAt_nonneg (E : Set Plane) (L : ℝ) :
    0 ≤ ⨆ u : Plane, squareDensityAt E u L :=
  le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr (squareDensityAt_le_one E · L)⟩ 0
    (squareDensityAt_nonneg E 0 L)

theorem iSup_squareDensityAt_le_one (E : Set Plane) (L : ℝ) :
    (⨆ u : Plane, squareDensityAt E u L) ≤ 1 :=
  ciSup_le (squareDensityAt_le_one E · L)

theorem upperBanachDensity_nonneg (E : Set Plane) : 0 ≤ upperBanachDensity E := by
  unfold upperBanachDensity
  refine Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall (iSup_squareDensityAt_nonneg E))) ?_
  exact ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (iSup_squareDensityAt_le_one E))⟩

theorem upperBanachDensity_le_one (E : Set Plane) : upperBanachDensity E ≤ 1 := by
  unfold upperBanachDensity
  refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall (iSup_squareDensityAt_le_one E))
  exact ⟨0, fun a ha => by
    rcases (Filter.eventually_map.mp ha).exists with ⟨L, hL⟩
    exact le_trans (iSup_squareDensityAt_nonneg E L) hL⟩

end TruthMines.UnitEquilateralTriangleDensity
