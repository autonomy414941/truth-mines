module

public import TruthMines.Results.AngularMoments.Directional

/-!
# Average signal and a simultaneous scale-uniform pair of bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

open TruthMines.Zolotarev.Plates (quota quota_pos)

lemma line_integral {μ ν : Measure (Space d)} (hμ : First μ) (hν : First ν) :
    Integrable (discrepancy μ ν) (orthHaar d) := by
  simpa only [Real.rpow_one] using disc_power hμ hν zero_lt_one

namespace Frame

variable (f : Frame d)

lemma cap_average (t : ℝ) (hh : 0 < h) (hn : 0 < n) (hv : Module.finrank ℝ (fiber d) = n) :
    (∫ g, cap n h (f.angle g t) ∂orthHaar d) ≤ h^n * angularCost (fiber d) n := by
  let _ : (orthHaar d).IsMulRightInvariant := by
    constructor
    intro g
    apply Eq.symm
    apply (Measure.haarMeasure_eq_iff (orthUniv d) _).mpr
    change ((orthHaar d).map (· * g)) Set.univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  have he := integral_mul_right_eq_self (μ := orthHaar d)
    (fun g => cap n h (SlicingSharpness.tilt (fiber d) g)) (f.rotation t)
  exact he.le.trans (angular (fiber d) hn hv hh)

lemma average_estimate [NeZero M] (hh : 0 < h) (hu : h ≤ 1)
    (hz : ∀ i : Fin M, (i.val:ℝ)*h ≤ 1)
    (hn : 0 < n) (hv : Module.finrank ℝ (fiber d) = n) :
    (∫ g, discrepancy (f.pair M (2*n) hh hu).l.μ (f.pair M (2*n) hh hu).r.μ g ∂orthHaar d) ≤
      bandCost (fiber d) n * h^(n+1) := by
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hi (b : Bool) : Inside (f.array M (2*n) hh hu b).μ 1 :=
    (f.array M (2*n) hh hu b).full.mono (f.array_inside hh hu hz (2*n) b)
  let a (i : Fin M) (g : Orth d) := cap n h (f.angle g (i.val*h))
  have ha (i : Fin M) : Integrable (a i) (orthHaar d) :=
    compact_int ((cap_cont n h).comp ((tilt_cont _).comp (by fun_prop)))
  have hb : (∑ i, ∫ g, a i g ∂orthHaar d) ≤ M * (h^n * angularCost (fiber d) n) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin M))) =>
        f.cap_average (i.val*h) hh hn hv)
  have hc : Integrable (fun g => (∑ i, a i g) / M * (directionalCost d n * h)) (orthHaar d) :=
    ((integrable_finsetSum _ (fun i _ => ha i)).div_const _).mul_const _
  refine (integral_mono (line_integral (hi true).first (hi false).first) hc
    (fun g => f.estimate hh hu hz g n)).trans ?_
  rw [integral_mul_const,integral_div,integral_finsetSum _ (fun i _ => ha i)]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hM).mpr hb)
    (mul_nonneg (directionalCost_pos ..).le hh.le)).trans ?_
  rw [bandCost,pow_succ]
  linarith [show 0 ≤ h^n*h by positivity]

end Frame

def spacingFactor (d : ℕ) := shrink (2*(d-1))

def cost (d : ℕ) [NeZero d] :=
  128 * quota 1 * directionalCost d (d-1) + bandCost (fiber d) (d-1)

lemma cost_pos (d : ℕ) [NeZero d] : 0 < cost d := by
  have := quota_pos 1
  exact add_pos (mul_pos (by positivity) (directionalCost_pos ..)) (bandCost_pos ..)

def signal (U : Pair d) := MixedSlicing.discrepancy U.l.μ U.r.μ

structure Model (U : Pair d) (h : ℝ) : Prop where
  placed : Placed U (spacingFactor d * h)
  linfty : ∀ g, signal U g ≤ cost d * h^2
  mean : (∫ g, signal U g ∂orthHaar d) ≤ cost d * h^d

lemma Model.integrable {U : Pair d} (H : Model U h) :
    Integrable (signal U) (orthHaar d) :=
  line_integral (Inside.first (B := 1) (U.l.full.mono H.placed.left))
    (Inside.first (B := 1) (U.r.full.mono H.placed.right))

lemma Model.nn {U : Pair d} (H : Model U h) (g : Orth d) : 0 ≤ signal U g :=
  disc_nn (Inside.first (B := 1) (U.l.full.mono H.placed.left))
    (Inside.first (B := 1) (U.r.full.mono H.placed.right)) g

/-- All the mass must cross a gap of order h, with projected first
distances simultaneously bounded in angular L∞ and L¹. -/
theorem exists_model (hd : 1 < d) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ U : Pair d, Model U h := by
  let M := ⌈1/h⌉₊
  let _ : NeZero M := ⟨(Nat.ceil_pos.mpr (by positivity : 0 < 1/h)).ne'⟩
  have hz (i : Fin M) : (i.val:ℝ)*h ≤ 1 :=
    ((lt_div_iff₀ hh).mp (Nat.lt_ceil.mp i.isLt)).le
  have hm : 1 ≤ M*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  let f := frame hd
  have hn : 0 < d-1 := by omega
  refine ⟨f.pair M (2*(d-1)) hh hu,f.positioned hh hu hz _,fun g => ?_,?_⟩
  · exact (f.peak_estimate hh hu hz g hn hm).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (bandCost_pos ..).le) (sq_nonneg _))
  have he := f.average_estimate hh hu hz hn (fiber_rank d)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
  have := quota_pos 1
  exact he.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (directionalCost_pos ..).le))
    (by positivity))

end Fan

end TruthMines.AngularMoments
