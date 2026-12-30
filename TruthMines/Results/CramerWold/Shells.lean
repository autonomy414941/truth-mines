module

public import TruthMines.Results.CramerWold.Windows

/-!
# Dyadic summation with different smoothing lengths on each annulus
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {B u D A V : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (p : Probe d) {w : ℕ → ℝ}

def radius (B : ℝ) (i : ℕ) := B*2^i

lemma radius_pos (hB : 0 < B) (i : ℕ) : 0 < radius B i := by unfold radius; positivity

lemma radius_succ (B : ℝ) (i : ℕ) : radius B (i+1) = 2*radius B i := by
  unfold radius
  ring

omit [IsProbabilityMeasure μ] in
lemma cut_limit (hB : 0 < B) (hμ : First μ) :
    Tendsto (fun i => ∫ x, cut p (radius B i) x ∂μ) atTop (𝓝 (∫ x, p.f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖)
    (Eventually.of_forall fun i => (cut_patch p (radius_pos hB i)).cont.aestronglyMeasurable)
    (Eventually.of_forall fun i => ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs] using cut_bound p (radius B i) x) hμ
  have ht : Tendsto (radius B) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop hB
  refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with i hi
  rw [cut,window_one (radius_pos hB i) (by linarith [radius_pos hB i]),one_mul]

def shellMass (μ : Measure (Space d)) (B : ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  (w i)^2 * 2^i * massBeyond μ (radius B i)

lemma shell_sum (hB : 0 < B) (hs : Spectral μ ν D) (hu : 0 < u) (hw : ∀ i, 0 < w i) (N : ℕ) :
    |gap μ ν (cut p (radius B N))| ≤
      32*u^2*B * (2 + (∑ i ∈ Finset.range N, shellMass μ B w i) +
        (∑ i ∈ Finset.range N, shellMass ν B w i)) +
      8*(12/u)^d * D * (1 + ∑ i ∈ Finset.range N, (1/w i)^d) := by
  induction N with
  | zero =>
    have he (σ : Measure (Space d)) [IsProbabilityMeasure σ] : massBeyond σ 0 = 1 := by
      simp [massBeyond]
    simpa [he,radius,one_add_one_eq_two] using (cut_patch p hB).price hs hB hu
  | succ N ih =>
    rw [radius_succ,split_cut p μ ν (radius_pos hB N)]
    have hi := radius_pos hB N
    refine (abs_add_le ..).trans ((add_le_add ih ((shell_patch p hi).price hs hi
      (mul_pos hu (hw N)))).trans_eq ?_)
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      show 12/(u*w N) = (12/u)*(1/w N) by ring,mul_pow (12/u)]
    unfold shellMass radius
    ring

theorem dyadic_bound (hB : 0 < B) (hμ : First μ) (hν : First ν) (hs : Spectral μ ν D)
    (hw : ∀ i, 0 < w i) (ha : ∀ N, (∑ i ∈ Finset.range N, shellMass μ B w i) ≤ A)
    (hb : ∀ N, (∑ i ∈ Finset.range N, shellMass ν B w i) ≤ A)
    (hv : ∀ N, (∑ i ∈ Finset.range N, (1/w i)^d) ≤ V) (hu : 0 < u) :
    |gap μ ν p.f| ≤ 64*((1+A)*B)*u^2 + 8*((1+V)*D)*(12/u)^d := by
  have hd := hs.nn
  refine le_of_tendsto ((cut_limit p hB hμ).sub (cut_limit p hB hν)).abs
    (Eventually.of_forall fun i => (shell_sum p hB hs hu hw i).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (ha i))
    (hb i)) (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hv i))
      (by positivity))).trans_eq ?_
  ring

end TruthMines.CramerWold
