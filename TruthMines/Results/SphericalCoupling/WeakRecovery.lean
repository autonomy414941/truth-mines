module

public import TruthMines.Results.SphericalCoupling.WeakPieces
public import TruthMines.Results.WeakSlicing.Profiles

/-!
# Summing the localized estimates with a single scale budget
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open TruthMines.EvenSlicing.Slice TruthMines.WeakSlicing

namespace OddCase

variable {d n m : ℕ} [NeZero d] {P : Gauge} (A : Slab d n) (E : Envelope d m P)

def Tested (Δ : Test d →ₗ[ℝ] ℝ) (Q : ℝ) : Prop :=
  ∀ (i : ℕ) {f : Test d}, vanishes f 4 → ∀ {L : ℝ}, 0 < L →
    (∀ x y, |f x - f y| ≤ L * dist x y) →
    scale i^(2*n+1) * |Δ (A.smooth (scale i) f)| ≤ L * Q

variable (B : Profile (2*n+1)) (hb : 0 < B.budget)
  {Δ : Test d →ₗ[ℝ] ℝ} {Q : ℝ}

def charge (Q : ℝ) (i : ℕ) :=
  (2 * rateConstant^(2*n+1+2) * Q) * (B.cost (scale i) / scale i^(2*n+1+1))

include hb in
lemma estimate (hQ : 0 ≤ Q) (hΔ : Tested A Δ Q) (i : ℕ) {f : Test d} (hf : vanishes f 4)
    {L : ℝ} (hL : 0 < L) (h : ∀ x y, |f x - f y| ≤ 2 * L * dist x y)
    (ht : L * scale i ≤ rateConstant^(B.gauge hb).p * (B.gauge hb).cost (scale i)) :
    |Δ (A.smooth (scale i) f)| ≤ charge B Q i := by
  have hp := scale_pos i
  rw [charge, ← mul_div_assoc,le_div_iff₀ (by positivity),pow_succ (scale i)]
  calc
    _ = scale i^(2*n+1) * |Δ (A.smooth (scale i) f)| * scale i := by ring
    _ ≤ 2 * L * Q * scale i :=
      mul_le_mul_of_nonneg_right (hΔ i hf (by positivity) h) hp.le
    _ = (L * scale i) * (2 * Q) := by ring
    _ ≤ rateConstant^(2*n+1+2) * B.cost (scale i) * (2 * Q) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

variable (F : Envelope d (2*n+1) (B.gauge hb))

lemma bound_pair (hQ : 0 ≤ Q) (hΔ : Tested A Δ Q) (N i : ℕ) :
    Δ (A.smooth (scale (i+1)) (pair A F N i)) ≤ 2 * charge B Q (i+1) := by
  have e (k l : ℕ) (ha : i ≤ k) (hc : k ≤ i+1) (hw : scale l ≤ width k) :
      |Δ (A.smooth (scale (i+1)) (A.exchange F (low A F N k) (scale l)))| ≤
        charge B Q (i+1) :=
    estimate A B hb hQ hΔ _ (A.exchange_vanishes _ _ (scale_pos _) (scale_unit _))
      (rate_pos ..) (commutator_lip A F N k (scale_pos l) hw) (rate_bound _ ha hc)
  have a := e i i le_rfl (by omega) (by unfold width; linarith [scale_pos i])
  have b := e (i+1) (i+2) (by omega) le_rfl (by rw [width_succ]; exact scale_anti (by omega))
  rw [pair,map_sub,map_sub]
  linarith [(abs_le.mp a).2,(abs_le.mp b).1]

lemma total (hQ : 0 ≤ Q) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), charge B Q (i+1)) ≤
      2 * rateConstant^(2*n+1+2) * Q * B.budget := by
  have h := zero_le_one.trans rate_ge
  simp only [charge, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (B.tail_sum ⟨n,rfl⟩ N) (by positivity)

theorem bound (hQ : 0 ≤ Q) (hΔ : Tested A Δ Q) (N : ℕ) :
    Δ (recovery A.averages F N) ≤
      6 * rateConstant^(2*n+1+2) * Q * B.budget := by
  rw [decompose,map_add,map_sum]
  have e := Finset.sum_le_sum (s := Finset.range (N+1)) fun i _ =>
    bound_pair A B hb F hQ hΔ N i
  rw [← Finset.mul_sum] at e
  have h0 := total B hQ 0
  simp only [zero_add,Finset.range_one,Finset.sum_singleton] at h0
  have hs : vanishes (first A F N) 4 := by
    intro x hx
    rw [first,ContinuousMap.mul_apply,F.mid_vanishes x (by linarith),zero_mul]
  have ht := estimate A B hb hQ hΔ 1 hs ((B.gauge hb).slope_pos (by norm_num))
    (first_lip A F N) (coarse_bound (B.gauge hb))
  linarith only [e,h0,total B hQ N,(abs_le.mp ht).2]

end OddCase

end TruthMines.SphericalCoupling
