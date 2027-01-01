module

public import TruthMines.Results.Zolotarev.Angular

/-!
# Choosing a common rotation for finite-difference smoothing
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierTransport (bell)
open Finset
open scoped ContDiff

variable {d p : ℕ} {D : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def scaled (μ : Measure (Space d)) (r : ℝ) := μ.map (r⁻¹ • ·)

instance scaled_prob (μ : Measure (Space d)) [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (scaled μ r) :=
  ⟨by rw [scaled,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def Good (μ ν : Measure (Space d)) (p : ℕ) (D r : ℝ) (g : Orth d) : Prop :=
  Integrable (fun ξ => channel (scaled μ r) (scaled ν r) p g ξ ^ 2) ∧
  (∫ ξ, channel (scaled μ r) (scaled ν r) p g ξ ^ 2) ≤
    (∫ x, ‖kernel (bell d) x‖^2) * (D / r^p)^2

lemma choose_radii (h : Angular μ ν p D) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ g : Orth d, ∀ i ≤ 2*p, Good μ ν p (2^p * D) (r i) g := by
  let V := ∫ x, ‖kernel (bell d) x‖^2
  have hv : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  let F (i : ℕ) (g : Orth d) (ξ : Space d) :=
    channel (scaled μ (r i)) (scaled ν (r i)) p g ξ ^ 2
  let A (i : ℕ) (g : Orth d) := (r i ^ p)^2 * ∫ ξ, F i g ξ
  have he (i : ℕ) : Integrable (fun z : Space d × Orth d => F i z.2 z.1)
      (volume.prod (orthHaar d)) ∧
      (∫ g, ∫ ξ, F i g ξ ∂volume ∂orthHaar d) ≤ V * (D / r i ^p)^2 := by
    simpa only [F,scaled,V,Real.rpow_natCast,inv_pow,div_eq_mul_inv] using
      channel_integrable (h.dilate (inv_pos.mpr (hr i)))
  have hi (i : ℕ) : Integrable (A i) (orthHaar d) :=
    (he i).1.integral_prod_right.const_mul _
  have hb (i : ℕ) : (∫ g, A i g ∂orthHaar d) ≤ V * D^2 := by
    unfold A
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (he i).2 (sq_nonneg _)).trans_eq ?_
    have hp := hr i
    field_simp
  have ha : ∀ᵐ g ∂orthHaar d, ∀ i, Integrable (F i g) :=
    ae_all_iff.mpr (fun i => (he i).1.prod_left_ae)
  let S := range (2*p+1)
  have ht := integrable_finsetSum S (fun i _ => hi i)
  obtain ⟨g,hg,hg'⟩ := exists_notMem_null_le_average (IsProbabilityMeasure.ne_zero _) ht (ae_iff.mp ha)
  have hg : ∀ i, Integrable (F i g) := by simpa using hg
  rw [average_eq_integral,integral_finsetSum _ (fun i _ => hi i)] at hg'
  have hn : (↑S.card : ℝ) ≤ ((2:ℝ)^p)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    simp only [S,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have hk := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 3) p
    norm_num at hk ⊢
    linarith
  refine ⟨g,fun i hi' => ⟨hg i,?_⟩⟩
  have hx := (single_le_sum (f := fun i => A i g)
    (fun i _ => mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))
    (show i ∈ S from mem_range.mpr (by omega))).trans (hg'.trans (sum_le_sum (fun j _ => hb j)))
  rw [sum_const,nsmul_eq_mul] at hx
  have hp := hr i
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (pow_pos hp p))
  refine (hx.trans (mul_le_mul_of_nonneg_right hn (mul_nonneg hv (sq_nonneg D)))).trans_eq ?_
  unfold V
  field_simp

end TruthMines.Zolotarev
