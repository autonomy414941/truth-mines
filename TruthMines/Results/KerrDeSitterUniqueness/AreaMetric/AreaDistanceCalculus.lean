module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Data.AreaDistance
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CurvatureEnergy
import Mathlib.Tactic

/-! # Length comparison and collapsed boundary arcs in the genuine area metric -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

@[simp] theorem completionDensity_axis (F : Fields) {p : OrbitPlane} (h : F.axial p=0) :
    completionDensity F p=0 := by simp [completionDensity,h]

theorem areaSpeed_sq (μ : ℝ) (F : Fields) {p : OrbitPlane} (h : 0<F.axial p) (v : OrbitPlane) :
    areaSpeed μ F p v ^ 2 = areaMetric μ F p v v := by
  rw [areaSpeed, mul_pow, sq_abs, completionDensity_sq F h,
    Real.sq_sqrt (by positivity)]
  unfold areaMetric
  ring

theorem areaDistance_le {μ : ℝ} {F : Fields} {D : Set OrbitPlane} {p q : OrbitPlane}
    {l : ℝ≥0∞} (h : HasAreaChain μ F D p q l) : areaDistance μ F D p q ≤ l :=
  iInf_le_of_le ⟨l,h⟩ le_rfl

theorem areaDistance_self {μ : ℝ} {F : Fields} {D : Set OrbitPlane} {p : OrbitPlane}
    (h : p∈D) : areaDistance μ F D p p=0 :=
  le_antisymm (areaDistance_le (.stationary h)) bot_le

theorem areaDistance_symm (μ : ℝ) (F : Fields) (D : Set OrbitPlane) (p q : OrbitPlane) :
    areaDistance μ F D p q=areaDistance μ F D q p := by
  apply le_antisymm <;> exact le_iInf (fun z=>areaDistance_le z.property.reverse)

theorem areaDistance_triangle (μ : ℝ) (F : Fields) (D : Set OrbitPlane) (p q r : OrbitPlane) :
    areaDistance μ F D p r ≤ areaDistance μ F D p q + areaDistance μ F D q r := by
  unfold areaDistance
  rw [ENNReal.iInf_add]; apply le_iInf; intro x
  rw [ENNReal.add_iInf]; apply le_iInf; intro y
  exact areaDistance_le (x.property.join y.property)

theorem areaArcLength_axis {μ : ℝ} {F : Fields} {γ : ℝ→OrbitPlane}
    (h : ∀t∈Icc (0:ℝ) 1, F.axial (γ t)=0) : areaArcLength μ F γ=0 := by
  unfold areaArcLength
  apply le_antisymm _ bot_le
  calc _ ≤ ∫⁻ (_t : ℝ) in Icc (0:ℝ) 1, (0:ℝ≥0∞) := by
             apply setLIntegral_mono' measurableSet_Icc
             intro t ht
             simp [areaSpeed,completionDensity_axis F (h t ht)]
       _ = 0 := by simp

/-- A lower bound on every axis-to-axis meridian implies the stated sum of
the two distances, with no assumption that either infimum is achieved. -/
theorem separation_of_meridian_bound {μ : ℝ} {F : Fields} {D L R : Set OrbitPlane}
    {m : ℝ≥0∞} (h : ∀ a∈L, ∀ b∈R, ∀ l, HasAreaChain μ F D a b l → m≤l)
    (p : OrbitPlane) : m ≤ areaDistanceTo μ F D p L + areaDistanceTo μ F D p R := by
  unfold areaDistanceTo
  rw [ENNReal.iInf_add]; apply le_iInf; intro a
  rw [ENNReal.add_iInf]; apply le_iInf; intro b
  calc m ≤ areaDistance μ F D a.val b.val := le_iInf fun r=>h _ a.property _ b.property _ r.property
       _ ≤ areaDistance μ F D a.val p + areaDistance μ F D p b.val := areaDistance_triangle _ _ _ _ _ _
       _ = _ := by rw [areaDistance_symm μ F D a.val p]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
