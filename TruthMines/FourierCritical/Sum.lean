module

public import TruthMines.FourierCritical.Prices
public import TruthMines.FourierCritical.Balance

/-!
# Total cost of the cutoffs and Fourier errors
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport

open Finset

/-- At the largest value of B only a tail bound is needed. -/
structure Available {d : ℕ} (μ : Measure (Space d)) (q D B : ℝ) : Prop where
  tail : Tails μ q 1
  bound : B = depth D ∨ (Integrable (fun x => ‖x‖^q) μ ∧ ∫ x, ‖x‖^q ∂μ ≤ B)

variable {d : ℕ} {p q m B D K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma outer_sum (A : Scaling p m q) (h : Regime D B) (hμ : Available μ q D B) (N : ℕ) :
    let L := splitAt p q D B
    (∑ i ∈ range N, outside μ L (Scaling.radius p m q) i * scale (i+1)^Scaling.point p m q)
      ≤ (exp (excess p q)+2) * (B/L^q) := by
  intro L
  have hL : 0 < L := h.split_pos p q
  have hb := h.bp
  have hs := A.one.trans_lt A.point_gt
  rcases hμ.bound with he|⟨hi,hm⟩
  · have hc (i : ℕ) : outside μ L (Scaling.radius p m q) i * scale (i+1)^Scaling.point p m q ≤
        min (scale (i+1)^Scaling.point p m q) (1/L^q) := by
      have hr := scale_pos (i+1)
      refine le_min (mul_le_of_le_one_left (by positivity) measureReal_le_one) ?_
      exact (le_div_iff₀ (by positivity)).mp (tail_rate (Scaling.radius p m q) hμ.tail hL hr)
    refine ((sum_le_sum (s := range N) fun i _ => hc i).trans
      (scale_min_sum hs h.large (by positivity) (h.logs A).2 N)).trans ?_
    rw [← he,mul_assoc,mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (moment_sum hL (A.pos.trans A.lt) hs hi hm N).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (exp_pos _).le) (by positivity)

def sumFactor (p q K : ℝ) :=
  (K + 2) * exp (excess p q) + 4 * (exp (excess p q) + 2)

lemma sumFactor_pos (p q : ℝ) (hk : 0 < K) : 0 < sumFactor p q K := by
  unfold sumFactor
  positivity

lemma sum_prices (A : Scaling p m q) (h : Regime D B)
    (hμ : Available μ q D B) (hν : Available ν q D B) (hK : 0 < K) (N : ℕ) :
    let L := splitAt p q D B
    let s := Scaling.point p m q
    (∑ i ∈ range N, prices μ ν L (Scaling.radius p m q) s K (D/L^p) i * scale (i+1)^s)
      ≤ sumFactor p q K * (B/L^q) := by
  intro L s
  let a := Scaling.radius p m q
  have hL : 0 < L := h.split_pos p q
  have hd := h.pos
  have hs := A.one.trans_lt A.point_gt
  have hc := scale_min_sum hs h.large (by positivity : 0 < D/L^p) (h.logs A).1 N
  rw [mul_assoc,h.balance A] at hc
  have he (i : ℕ) :
      prices μ ν L a s K (D/L^p) i * scale (i+1)^s =
      (K+2) * min (scale (i+1)^s) (D/L^p) +
      (2 * (outside μ L a i * scale (i+1)^s) + 2 * (outside ν L a i * scale (i+1)^s)) := by
    have := scale_pos (i+1)
    rw [prices,add_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  change (∑ i ∈ range N, prices μ ν L a s K (D/L^p) i * scale (i+1)^s) ≤ _
  simp_rw [he,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity))
    (add_le_add (mul_le_mul_of_nonneg_left (outer_sum A h hμ N) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (outer_sum A h hν N) (by norm_num : (0:ℝ) ≤ 2)))).trans_eq ?_
  unfold sumFactor L
  ring

end TruthMines.FourierCritical
