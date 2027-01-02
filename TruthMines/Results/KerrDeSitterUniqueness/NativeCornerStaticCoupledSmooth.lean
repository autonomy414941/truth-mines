/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticCoupledHolderGain
import Mathlib.Tactic

/-! # Smoothness of the actual static lifted system

Iterate the verified finite-order gain on smaller local balls of
the same actual fields. The exact meridian restrictions give all
orders at both new axes. On the rest of the signed strip the
original smooth fields and genuine evenness give smoothness.
No uniform higher derivative bound is needed. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

set_option maxHeartbeats 2200000 in
/-- The actual three fields admit all finite orders locally. -/
theorem staticCorner_coupled_holder_all_orders
    {Λ Dstar a b:ℝ}(_ha:0<a)(hb:0<b)(hba:b≤a)
    (v H W:E₂→ℝ)(upper:Bool)(t:ℝ)
    (hHEven:∀z∈ball (microscopicEuclidean (t,0)) a,
      H (microscopicEuclidean (z 0,-z 1))=H z)
    (hWEven:∀z∈ball (microscopicEuclidean (t,0)) a,
      W (microscopicEuclidean (z 0,-z 1))=W z)
    (hGpos:∀z∈ball (microscopicEuclidean (t,0)) a,0<staticEdgeGlobalCoefficient v upper z)
    (hG4Eq:∀z∈ball (0:E₄) a,
      Δ (staticCornerGlobalDensityRadial4 v upper t) z=
        -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput4 t z)*
          staticCornerGlobalDensityRadial4 v upper t z)
    (hH3Eq:∀z∈ball (0:E₃) a,
      Δ (staticCornerRegularEvenRadial3 H t) z=
        -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput3 t z)/2-
          ∑i:Fin 3,partialDeriv i (staticCornerGlobalDensityRadial3 v upper t) z*
            partialDeriv i (staticCornerRegularEvenRadial3 H t) z/staticCornerGlobalDensityRadial3 v upper t z)
    (hWEq:∀z∈ball (microscopicEuclidean (t,0)) a,
      Δ W z= -(∑i:Fin 2,(partialDeriv i H z)^2)-staticCornerCoupledPotential Λ Dstar H W z/2)
    (hGRep:StaticLocalHolderRep 4 2 (1/4:ℝ≥0) (staticCornerGlobalDensityRadial4 v upper t) 0 b)
    (hHRep:StaticLocalHolderRep 3 2 (1/4:ℝ≥0) (staticCornerRegularEvenRadial3 H t) 0 b)
    (hWRep:StaticLocalHolderRep 2 2 (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) b):
    ∀k:ℕ,∃R>0,R≤b∧
      StaticLocalHolderRep 4 (k+2) (1/4:ℝ≥0) (staticCornerGlobalDensityRadial4 v upper t) 0 R∧
      StaticLocalHolderRep 3 (k+2) (1/4:ℝ≥0) (staticCornerRegularEvenRadial3 H t) 0 R∧
      StaticLocalHolderRep 2 (k+2) (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) R:=by
  intro k
  induction k with
  | zero => exact ⟨b,hb,le_rfl,hGRep,hHRep,hWRep⟩
  | succ k ih =>
    obtain ⟨r,hr,hrb,hG,hH,hW⟩:=ih
    obtain ⟨R,hR,hRr,HG,HH,HW⟩:=staticCorner_coupled_holder_gain
      (m:=k+1) (by omega) _ha hr (hrb.trans hba) v H W upper t
      hHEven hWEven hGpos hG4Eq hH3Eq hWEq hG hH hW
    exact ⟨R,hR,hRr.trans hrb,HG,HH,HW⟩

/-- Every genuine finite local representative of the same actual
function supplies its analytic differentiability order at the
center, and the conjunction over all orders is C∞. -/
theorem staticLocalHolderRep_contDiffAt_infty {n:ℕ}{α:ℝ≥0}
    (u:Euclidean n→ℝ)(c:Euclidean n)
    (h:∀k:ℕ,∃r>0,StaticLocalHolderRep n (k+2) α u c r):
    ContDiffAt ℝ ∞ u c:=by
  rw [contDiffAt_infty]
  intro k
  obtain ⟨r,hr,U,hU⟩:=h k
  exact ((U.contDiff.of_le (by exact_mod_cast (show k≤k+2 by omega))).contDiffAt).congr_of_eventuallyEq
    (hU.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)))

private theorem staticCenteredBall_subset_strip {a:ℝ}(t:ℝ):
    ball (microscopicEuclidean (t,0)) a⊆nativeCornerStrip (-a) a:=by
  intro z hz
  have J:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 1
  change |z 1-0|≤‖z-microscopicEuclidean (t,0)‖ at J
  rw [sub_zero,←dist_eq_norm] at J
  exact abs_lt.mp (J.trans_lt hz)

/-- Smoothness of a true even field away from and at its fixed
axis, under actual positive-side smoothness and smooth germs at
all new axis points. -/
theorem staticCorner_evenField_smooth_of_axis {b:ℝ}(_hb:0<b)(f:E₂→ℝ)
    (hPos:ContDiffOn ℝ ∞ f (nativeCornerStrip 0 b))
    (hEven:∀z∈nativeCornerStrip (-b) b,f (microscopicEuclidean (z 0,-z 1))=f z)
    (hAxis:∀t:ℝ,ContDiffAt ℝ ∞ f (microscopicEuclidean (t,0))):
    ContDiffOn ℝ ∞ f (nativeCornerStrip (-b) b):=by
  intro z hz
  by_cases h0:z 1=0
  · have E:z=microscopicEuclidean (z 0,0):=by ext i;fin_cases i <;> simp [microscopicEuclidean,h0]
    rw [E]
    exact (hAxis (z 0)).contDiffWithinAt
  · by_cases hp:0<z 1
    · exact (hPos z ⟨hp,hz.2⟩)
        |>.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds ⟨hp,hz.2⟩) |>.contDiffWithinAt
    · have hn:z 1<0:=lt_of_le_of_ne (le_of_not_gt hp) h0
      have hR:evenNormalReflect z∈nativeCornerStrip 0 b:=by
        change 0< (evenNormalReflect z) 1∧(evenNormalReflect z) 1<b
        rw [(evenNormalReflect_coords z).2]
        exact ⟨by linarith,by linarith [hz.1]⟩
      have hS:ContDiffAt ℝ ∞ (f∘evenNormalReflect) z:=
        (hPos.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hR)).comp z evenNormalReflect.contDiff.contDiffAt
      have hEq:f∘evenNormalReflect=ᶠ[𝓝 z]f:=by
        filter_upwards [(nativeCornerStrip_open _ _).mem_nhds hz] with x hx
        have E:evenNormalReflect x=microscopicEuclidean (x 0,-x 1):=by
          ext i;fin_cases i
          · exact (evenNormalReflect_coords x).1
          · exact (evenNormalReflect_coords x).2
        change f (evenNormalReflect x)=f x
        rw [E]
        exact hEven x hx
      exact (hS.congr_of_eventuallyEq hEq.symm).contDiffWithinAt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
