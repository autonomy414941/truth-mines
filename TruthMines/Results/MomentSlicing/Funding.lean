module

public import TruthMines.Results.MomentSlicing.Sizes

/-!
# Control an entire family of dual costs at once
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

open Finset

def Funded (s B : ℝ) (cost : ℝ → ℝ) : Prop :=
  ∀ N : ℕ, (∑ i ∈ range (N+1), cost (scale (i+1)) / scale (i+1) ^ s) ≤ B

def coefficient (p : ℕ) (D : ℝ) := 6 * D * (inflation * rateConstant^p)

def due (P : Gauge) (s D : ℝ) (i : ℕ) := 6 * D * cap P (i+1) / scale (i+1)^s

lemma funded_sum {P : Gauge} {s D B : ℝ} (hD : 0 ≤ D) (h : Funded s B P.cost) (N : ℕ) :
    (∑ i ∈ range (N+1), due P s D i) ≤ coefficient P.p D * B := by
  have hc : 0 ≤ coefficient P.p D := by
    have := inflation_ge
    have := rate_ge
    unfold coefficient
    positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h N) hc)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by unfold due cap coefficient; ring

variable {d k : ℕ} {A : Convolver d} {μ ν : Measure (Disk d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {D t B : ℝ} {P : Gauge}

/-- One bound on compact, averaged Lipschitz tests at every geometric scale. -/
structure AtScales (A : Convolver d) (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (t D : ℝ) : Prop where
  nn : 0 ≤ D
  test : ∀ (i : ℕ) {H : ℝ} {f : Test d}, 0 < H → (∀ x, |f x| ≤ H) →
    (∀ x y, |f x - f y| ≤ H / scale i * dist x y) →
    |delta μ ν (A.smooth (scale i) f)| ≤ 6 * D * H / scale i ^ t

/-- Allow an arbitrary sequence of bounds, one per positive scale index. -/
def ScaleBounds (A : Convolver d) (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (w : ℕ → ℝ) : Prop :=
  ∀ (i : ℕ) {H : ℝ} {f : Test d}, 0 < H → (∀ x, |f x| ≤ H) →
    (∀ x y, |f x - f y| ≤ H / scale (i+1) * dist x y) →
    |delta μ ν (A.smooth (scale (i+1)) f)| ≤ w i * H

variable {w : ℕ → ℝ} (hprice : ScaleBounds A μ ν w) (E : Envelope d k P)

include hprice

lemma price_commutator (N : ℕ) {i j : ℕ} (a : i ≤ j) (b : j ≤ i+1) {s : ℝ} (hs : 0 < s)
    (hw : s ≤ width j) :
    |delta μ ν (A.smooth (scale (i+1)) (A.commutator E N j s))| ≤
      (w i * cap P (i+1)) :=
  hprice _ (cap_pos ..)
    (commutator_size A E N a b hs hw) (commutator_lip A E N a b hs hw)

lemma price_centered (N i : ℕ) :
    delta μ ν (A.smooth (scale (i+1)) (A.centered E N i)) ≤
      2 * (w i * cap P (i+1)) := by
  have ha := price_commutator hprice E N (i := i) le_rfl (by omega)
    (scale_pos i) (by unfold width; linarith [scale_pos i])
  have hb := price_commutator hprice E N (by omega : i ≤ i+1) le_rfl
    (scale_pos (i+2)) (by rw [width_succ]; exact scale_anti (by omega))
  rw [Convolver.centered,map_sub,map_sub]
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

lemma price_base :
    delta μ ν (A.smooth (scale 1) (A.smooth (scale 0) E.mid)) ≤
      w 0 * cap P 1 :=
  (le_abs_self _).trans <| hprice _ (cap_pos ..)
    (average_size A.toAverages (scale_pos 0) (fun x => (mid_abs E x).trans (coarse_cap P))) (base_lip A E)

variable (h : ∀ N : ℕ, (∑ i ∈ range (N+1), w i * cap P (i+1)) ≤ B)
include h

lemma price_interpolant (N : ℕ) :
    delta μ ν (A.toAverages.interpolant E N) ≤
      3 * B := by
  have he := Finset.sum_le_sum (s := range (N+1)) fun i _ =>
    price_centered hprice E N i
  rw [← Finset.mul_sum] at he
  rw [A.decompose, map_add,map_sum]
  have ha := h 0
  simp only [zero_add,range_one,sum_singleton] at ha
  linarith [h N, price_base hprice E]

theorem ScaleBounds.envelope :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤
      3 * B := by
  have he (N : ℕ) := integrated_bound μ ν E.u E.v
    (F := fun x => A.toAverages.interpolant E N x.val) (by fun_prop)
    (price_interpolant hprice E h N)
    (fun x => (A.toAverages.sandwich E N x).1) (fun x => (A.toAverages.sandwich E N x).2)
  have hh := le_of_tendsto_of_tendsto
    tendsto_const_nhds (tendsto_const_nhds.add ((Averages.error_limit P).const_mul 2))
      (Eventually.of_forall he)
  simpa only [mul_zero,add_zero] using hh

omit hprice h in
theorem price_envelope (hp : AtScales A μ ν t D) (E : Envelope d k P) (hb : Funded t B P.cost) :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤
      3 * (coefficient P.p D * B) := by
  apply ScaleBounds.envelope (w := fun i => 6 * D / scale (i+1)^t) (A := A) _ E
  · intro N
    simpa only [due,div_mul_eq_mul_div] using funded_sum (P := P) hp.nn hb N
  intro i H f hH hf hl
  rw [div_mul_eq_mul_div]
  exact hp.test _ hH hf hl

end TruthMines.MomentSlicing
