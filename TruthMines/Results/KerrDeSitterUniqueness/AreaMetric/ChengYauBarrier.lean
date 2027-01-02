module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedMaximum
import Mathlib.Tactic

/-! # The sharp three-dimensional quadratic-distance supersolution

The comparison applies to every smooth upper support of squared distance
satisfying Laplacian comparison and the eikonal inequality. No smoothness
of the distance function at a cut point is inferred from this lemma. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

def radialBarrier (R s : ℝ) := 24*R^2/(R^2-s)^2
private def rb' (R s : ℝ) := 48*R^2/(R^2-s)^3
private def rb'' (R s : ℝ) := 144*R^2/(R^2-s)^4

private theorem radialBarrier_deriv (R s : ℝ) (hn : R^2-s≠0) :
    HasDerivAt (radialBarrier R) (rb' R s) s := by
  have d := (hasDerivAt_const s (24*R^2)).div (((hasDerivAt_const s (R^2)).sub (hasDerivAt_id s)).pow 2)
    (pow_ne_zero 2 hn)
  convert d using 1
  · rfl
  · unfold rb'; simp only [Pi.pow_apply,Pi.sub_apply,id_eq]; field_simp [hn]; ring

private theorem rb'_deriv (R s : ℝ) (hn : R^2-s≠0) :
    HasDerivAt (rb' R) (rb'' R s) s := by
  have d := (hasDerivAt_const s (48*R^2)).div (((hasDerivAt_const s (R^2)).sub (hasDerivAt_id s)).pow 3)
    (pow_ne_zero 3 hn)
  convert d using 1
  · rfl
  · unfold rb''; simp only [Pi.pow_apply,Pi.sub_apply,id_eq]; field_simp [hn]; ring

/-- The bound is dimension three: the input is Δr² ≤ 6, not the weaker
curvature bound for the two-dimensional unweighted base. -/
theorem radialBarrier_super {F : Fields} {s : OrbitPlane→ℝ} {p : OrbitPlane} {R μ : ℝ}
    (hr : s p<R^2) (hs : ContDiffAt ℝ 2 s p)
    (hΔ : drift μ (orbitRadius F) s p/areaScale F p≤6)
    (hD : conformalDot μ s s p/areaScale F p≤4*s p) :
    drift μ (orbitRadius F) (fun q=>radialBarrier R (s q)) p /areaScale F p ≤
      radialBarrier R (s p)^2 := by
  have den:=sub_pos.mpr hr
  have A : 0<areaScale F p:=Real.exp_pos _
  have ev : ∀ᶠ z in 𝓝 (s p), HasDerivAt (radialBarrier R) (rb' R z) z := by
    filter_upwards [gt_mem_nhds hr] with z hz
    exact radialBarrier_deriv R z (sub_pos.mpr hz).ne'
  rw [drift_chain μ (orbitRadius F) hs ev (rb'_deriv R (s p) den.ne')]
  have h1 : 0≤rb' R (s p):=by unfold rb'; positivity
  have h2 : 0≤rb'' R (s p):=by unfold rb''; positivity
  rw [add_div,mul_div_assoc,mul_div_assoc]
  calc _ ≤ rb'' R (s p)*(4*s p)+rb' R (s p)*6 :=
          add_le_add (mul_le_mul_of_nonneg_left hD h2) (mul_le_mul_of_nonneg_left hΔ h1)
       _ ≤ _ := by
          unfold rb' rb'' radialBarrier
          field_simp [den]
          nlinarith [sq_nonneg R,mul_nonneg (sq_nonneg R) den.le]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
