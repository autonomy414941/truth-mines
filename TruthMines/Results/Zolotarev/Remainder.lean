module

public import TruthMines.Results.Zolotarev.Differences
public import TruthMines.Results.Zolotarev.Comparison

/-!
# A localized bound for the extrapolation remainder
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}

lemma diff_int (h : ∀ i, Integrable (f i) μ) (n k : ℕ) :
    Integrable (fun x => diff (fun i => f i x) n k) μ := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih => exact (ih (k+1)).sub (ih k)

lemma diff_integral (h : ∀ i, Integrable (f i) μ) (n k : ℕ) :
    diff (fun i => ∫ x, f i x ∂μ) n k = ∫ x, diff (fun i => f i x) n k ∂μ := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [diff,ih,ih,← integral_sub (diff_int h n (k+1)) (diff_int h n k)]
    rfl

lemma diff_sub (u v : ℕ → ℝ) (n k : ℕ) :
    diff (fun i => u i - v i) n k = diff u n k - diff v n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih,diff,diff]; ring

end

variable {d p : ℕ} {r a R L : ℝ} {f : Space d → ℝ}

/-- The shift by at most R stays in the zero set when the observation is
below the inner threshold. The threshold may also be zero. -/
def Hole (f : Space d → ℝ) (a R : ℝ) :=
  ∀ x, ‖x‖ < a → ∀ y, dist y x ≤ R → f y = 0

def residualAt (g : Orth d) (r : ℝ) (f : Space d → ℝ) (p k : ℕ) (x : Space d) :=
  diff (fun j => average g (j*r) f x) p k

lemma residual_bound (hf : Smooth f p L) (g : Orth d) (hr : 0 < r) (k : ℕ) (x : Space d) :
    |residualAt g r f p k x| ≤ L * r^p := by
  let u (i : ℕ) (z : Disk d) := f (x - (i*r) • turn g z.val)
  have hc := hf.regular.continuous
  have hi (i : ℕ) : Integrable (u i) (noise d) :=
    compact_int (by unfold u; fun_prop)
  unfold residualAt average
  rw [diff_integral hi]
  refine (abs_integral_le_integral_abs ..).trans ((integral_mono (diff_int hi p k).abs
    (integrable_const (L*r^p)) (fun z => ?_)).trans_eq (by simp))
  let v := -(r • turn g z.val)
  have hv : ‖v‖ ≤ r := by
    rw [show v = -(r • turn g z.val) from rfl,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,
      LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp z.property)
  have he : (fun i => u i z) = fun j : ℕ => f (x + (j:ℝ) • v) := by
    funext j
    simp [u,v,sub_eq_add_neg,smul_smul]
  rw [he]
  exact (hf.difference x v k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv _) hf.nonneg)

lemma residual_zero (hz : Hole f a R) (g : Orth d) (hr : 0 < r)
    (hb : 2*p*r ≤ R) {k : ℕ} (hk : k ≤ p) (x : Space d) (hx : ‖x‖ < a) :
    residualAt g r f p k x = 0 := by
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  unfold residualAt
  refine (diff_le k (B := 0) ?_).trans_eq (mul_zero _)
  intro j hj
  have hj' : (j:ℝ) ≤ 2*p := by
    exact_mod_cast ((Finset.mem_Icc.mp hj).2.trans (by omega : k+p ≤ 2*p))
  have he (z : Disk d) : f (x - (j*r) • turn g z.val) = 0 := by
    apply hz _ hx
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg (by positivity),LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp z.property)).trans
      ((mul_le_mul_of_nonneg_right hj' hr.le).trans hb)
  simp [average,he]

lemma diff_payment (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hf : Smooth f p L) (hs : vanishes f (8*R)) (hz : Hole f a R)
    (g : Orth d) (hr : 0 < r) (hb : 2*p*r ≤ R) {k : ℕ} (hk : k ≤ p) :
    |diff (fun j => ∫ x, average g (j*r) f x ∂μ) p k| ≤ L*r^p * massBeyond μ a := by
  have hi (j : ℕ) := average_int μ g (j*r) hf.regular.continuous hs
  rw [diff_integral hi]
  exact integral_massBeyond μ (diff_int hi _ _) (residual_bound hf g hr _)
    (residual_zero hz g hr hb hk)

lemma diff_gap (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hf : Smooth f p L) (hs : vanishes f (8*R)) (hz : Hole f a R)
    (g : Orth d) (hr : 0 < r) (hb : 2*p*r ≤ R) {k : ℕ} (hk : k ≤ p) :
    |diff (fun j => gap μ ν (average g (j*r) f)) p k| ≤
      L*r^p * (massBeyond μ a + massBeyond ν a) := by
  unfold gap
  rw [diff_sub,mul_add]
  exact (abs_sub _ _).trans (add_le_add (diff_payment μ hf hs hz g hr hb hk)
    (diff_payment ν hf hs hz g hr hb hk))

end TruthMines.Zolotarev
