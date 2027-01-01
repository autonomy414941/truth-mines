module

public import TruthMines.Results.MomentSlicing.Even

/-!
# A local inverse estimate uniform in the size of the input ball
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MomentSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing

open Finset
open scoped InnerProductSpace

variable {d n m : ℕ} [NeZero d] (A : Slab d n)
  (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private lemma factor_bound {j : ℕ} (hj : 0 < j) (r : ℝ) :
    r^(2*j) * (2^j * 5^(2*j)) ≤
      64^(2*j+1) * ((j.factorial:ℝ) * step j r ^ j) := by
  have ht := step_nn j r
  have hw : (4:ℝ)^j * (2^j * 5^(2*j)) ≤ 64^(2*j+1) := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) (Nat.le_succ (2*j)))
    rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
    gcongr; norm_num
  have e := mul_le_mul_of_nonneg_right (Slice.scale_bound hj r)
    (by positivity : 0 ≤ (2:ℝ)^j * 5^(2*j))
  exact e.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hw (by positivity))

lemma even_scale (B : Slab d n 2) (i : ℕ) {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    {f : Test d} (hf : vanishes f (5*R)) {L : ℝ} (hL : 0 < L)
    (h : ∀ x y, |f x - f y| ≤ L * dist x y) :
    scale i^(2*n+2) * |delta μ ν (dilate K (A.smooth (scale i) f))| ≤
      64^(2*n+2+1) * R^(2*n+2) * L * (K * sliced μ ν B.V) := by
  let M := (5*R)^(2*n+2) * unitVolume B.V * (L*K) * sliced μ ν B.V
  have he : |radialFactor B.V (n+1) (scale i) *
      delta μ ν (dilate K (A.smooth (scale i) f))| ≤ 2^(n+1) * M := by
    rw [recover A B μ ν i K hR hf,← signBin_mass (n+1),Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (B.response_bound μ ν hK hR hL h _) (abs_nonneg _)
  have hp := radialFactor_pos B.V (by omega : 0 < n+1) (scale_pos i)
  rw [abs_mul,abs_of_pos hp] at he
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ (scale i ^ _)]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (scale_pos _).le _)).trans ?_
  have hS := sliced_nn μ ν B.V
  have hv := unitVolume_pos B.V
  have hb := mul_le_mul_of_nonneg_right (factor_bound (by omega : 0 < n+1) (scale i))
    (by positivity : 0 ≤ unitVolume B.V * R^(2*n+2) * L * (K * sliced μ ν B.V))
  rw [show 2*(n+1) = 2*n+2 by omega] at hb
  unfold M radialFactor
  rw [mul_pow]
  convert hb using 1 <;> ring

def LocalInverse (m : ℕ) (V : Submodule ℝ (Space d)) : Prop :=
  ∀ (μ ν : Measure (Disk d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (i : ℕ),
    ∀ {K R : ℝ}, 0 < K → 0 < R → ∀ {f : Test d}, vanishes f (5*R) →
    ∀ {L : ℝ}, 0 < L → (∀ x y, |f x - f y| ≤ L * dist x y) →
    scale i^m * |delta μ ν (dilate K (A.smooth (scale i) f))| ≤
      64^(m+1) * R^m * L * (K * sliced μ ν V)

theorem local_inverse (hm : 0 < m) (hd : m < d) (V : Submodule ℝ (Space d))
    (hv : Module.finrank ℝ V = m) : ∃ n, ∃ A : Slab d n, LocalInverse A m V := by
  obtain ⟨e,he,hu⟩ := retained_unit V (hv.trans_lt hd)
  rcases Nat.even_or_odd m with ⟨k,hk⟩|⟨k,rfl⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h : m = 2*n+2 := by omega
    subst h
    obtain ⟨D⟩ := auxiliary (d := d) (n := n) (by omega)
    exact ⟨n,D,fun μ ν _ _ i => even_scale D μ ν ⟨V,hv,e,he,hu⟩ i⟩
  let D : Slab d k := ⟨V,hv,e,he,hu⟩
  exact ⟨k,D,fun μ ν _ _ i => D.one_scale_radius μ ν i⟩

end TruthMines.MomentSlicing
