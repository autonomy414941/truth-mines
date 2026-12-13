module

public import TruthMines.MomentSlicing.Sizes

/-!
# Control an entire family of dual costs at once
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual TruthMines.WeakSlicing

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

variable {d n m k : ℕ} [NeZero d] {A : Slab d n} {V : Submodule ℝ (Space d)}
  {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L q M B : ℝ} {P : Gauge}

variable (hinv : LocalInverse A m V) (hq : 1 < q) (hμ : Tails μ q M)
  (hν : Tails ν q M) (hL : 0 < L) (hB : Balanced m q M (average μ ν V) L)
  (E : Envelope d k P)

include hinv hq hμ hν hL hB

lemma price_commutator (N : ℕ) {i j : ℕ} (a : i ≤ j) (b : j ≤ i+1) {s : ℝ} (hs : 0 < s)
    (hw : s ≤ width j) :
    |delta (trunc μ L) (trunc ν L) (A.smooth (scale (i+1)) (A.commutator E N j s))| ≤
      due P (critical m q) (M/L^q) i :=
  price hinv hq hμ hν hL hB _ (cap_pos ..)
    (commutator_size A E N a b hs hw) (commutator_lip A E N a b hs hw)

lemma price_centered (N i : ℕ) :
    delta (trunc μ L) (trunc ν L) (A.smooth (scale (i+1)) (A.centered E N i)) ≤
      2 * due P (critical m q) (M/L^q) i := by
  have ha := price_commutator hinv hq hμ hν hL hB E N (i := i) le_rfl (by omega)
    (scale_pos i) (by unfold width; linarith [scale_pos i])
  have hb := price_commutator hinv hq hμ hν hL hB E N (by omega : i ≤ i+1) le_rfl
    (scale_pos (i+2)) (by rw [width_succ]; exact scale_anti (by omega))
  rw [Slab.centered,map_sub,map_sub]
  linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]

lemma price_base :
    delta (trunc μ L) (trunc ν L) (A.smooth (scale 1) (A.smooth (scale 0) E.mid)) ≤
      due P (critical m q) (M/L^q) 0 :=
  (le_abs_self _).trans <| price hinv hq hμ hν hL hB _ (cap_pos ..)
    (average_size A (scale_pos 0) (fun x => (mid_abs E x).trans (coarse_cap P))) (base_lip A E)

lemma price_interpolant (h : Funded (critical m q) B P.cost) (N : ℕ) :
    delta (trunc μ L) (trunc ν L) (A.averages.interpolant E N) ≤
      3 * (coefficient P.p (M/L^q) * B) := by
  have hd := div_nonneg (Weak.nonneg hμ) (Real.rpow_nonneg hL.le q)
  have he := Finset.sum_le_sum (s := range (N+1)) fun i _ =>
    price_centered hinv hq hμ hν hL hB E N i
  rw [← Finset.mul_sum] at he
  rw [A.decompose, map_add,map_sum]
  have ha := funded_sum (P := P) hd h 0
  simp only [zero_add,range_one,sum_singleton] at ha
  linarith [funded_sum (P := P) hd h N, price_base hinv hq hμ hν hL hB E]

theorem price_envelope (h : Funded (critical m q) B P.cost) :
    (∫ x, E.u x ∂trunc μ L) - (∫ x, E.v x ∂trunc ν L) ≤
      3 * (coefficient P.p (M/L^q) * B) := by
  have he (N : ℕ) := integrated_bound (trunc μ L) (trunc ν L) E.u E.v
    (F := fun x => A.averages.interpolant E N x.val) (by fun_prop)
    (price_interpolant hinv hq hμ hν hL hB E h N)
    (fun x => (A.averages.sandwich E N x).1) (fun x => (A.averages.sandwich E N x).2)
  have hh := le_of_tendsto_of_tendsto
    tendsto_const_nhds (tendsto_const_nhds.add ((Averages.error_limit P).const_mul 2))
      (Eventually.of_forall he)
  simpa only [mul_zero,add_zero] using hh

end TruthMines.MomentSlicing
