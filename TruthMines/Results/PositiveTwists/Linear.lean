module

public import TruthMines.Results.PositiveTwists.Layer

/-! # Commutation of the boundary integral with linear operations -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {f g : ι → ℝ → ℂ} {ε R S : ℝ} {k k' : ι → ℂ → ℂ}


theorem KernelBound.scale (h : D.KernelBound R k) (a : ℂ) :
    D.KernelBound (‖a‖ * R) (fun j w => a * k j w) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,
    fun i => continuous_const.mul (h.cont i), fun i => continuous_const.mul (h.neg i), ?_⟩
  intro i w hw
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.size i w hw) (norm_nonneg _)

theorem KernelBound.add (h : D.KernelBound R k) (h' : D.KernelBound S k') :
    D.KernelBound (R+S) (fun i w => k i w + k' i w) := by
  refine ⟨add_nonneg h.pos h'.pos, fun i => (h.cont i).add (h'.cont i),
    fun i => (h.neg i).add (h'.neg i), ?_⟩
  intro i w hw
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.size i w hw) (h'.size i w hw))

theorem density_dual (hf : D.Boundary f)
    (hc : ∀ j w, |w.re| = 1/8 → k' (D.dual j) (conj w) = conj (k j w))
    (i : ι) (t : ℝ) :
    D.density f k' (D.dual i,-t) = conj (D.density f k (i,t)) := by
  have h1 := hc i (line (1/8) t) (by norm_num)
  have h2 := hc i (-line (1/8) t) (by norm_num)
  rw [line_conj] at h1
  rw [map_neg, line_conj] at h2
  simp only [density, hf.sym, h1, h2, map_sub, map_mul]

variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem layer_conj (hf : D.Boundary f) (h : D.KernelBound R k) (h' : D.KernelBound S k')
    (hc : ∀ j w, |w.re| = 1/8 → k' (D.dual j) (conj w) = conj (k j w)) :
    D.layer f k' = conj (D.layer f k) := by
  rw [layer, layer, line_sum (h.int hf), line_sum (h'.int hf),
    map_mul, map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_tsum]
  congr 1
  rw [← (D.symm.toPerm D.dual).tsum_eq (fun i => ∫ t : ℝ, D.density f k' (i,t))]
  apply tsum_congr
  intro i
  change (∫ t, D.density f k' (D.dual i,t)) = _
  rw [← integral_neg_eq_self (fun t => D.density f k' (D.dual i,t)) volume]
  simp only [density_dual hf hc, integral_conj]

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem layer_scale (D : Rows ι) (f : ι → ℝ → ℂ) (k : ι → ℂ → ℂ) (a : ℂ) :
    D.layer f (fun i w => a * k i w) = a * D.layer f k := by
  have he : D.density f (fun i w => a * k i w) = fun it => a * D.density f k it := by
    funext it
    unfold density
    ring
  rw [layer, layer, he, integral_const_mul, mul_left_comm]

theorem layer_add (hf : D.Boundary f) (h : D.KernelBound R k) (h' : D.KernelBound S k') :
    D.layer f (fun i w => k i w + k' i w) = D.layer f k + D.layer f k' := by
  have he : D.density f (fun i w => k i w + k' i w) =
      fun it => D.density f k it + D.density f k' it := by
    funext it
    unfold density
    ring
  rw [layer, layer, layer, he, integral_add (h.int hf) (h'.int hf), mul_add]

theorem layer_two (hf : D.Boundary f) (h : D.KernelBound R k) (h' : D.KernelBound S k')
    (a b : ℂ) : D.layer f (fun i w => a * k i w + b * k' i w) =
      a * D.layer f k + b * D.layer f k' := by
  rw [layer_add hf (h.scale a) (h'.scale b), layer_scale, layer_scale]

theorem layer_sum {P : Type} [Countable P] (hf : D.Boundary f)
    {v : P → ι → ℂ → ℂ} {r : P → ℝ} (hr : Summable r)
    (hv : ∀ p, D.KernelBound (r p) (v p))
    (hs : ∀ i w, |w.re| = 1/8 → HasSum (fun p => v p i w) (k i w)) :
    HasSum (fun p => D.layer f (v p)) (D.layer f k) := by
  have h₁ (it : ι × ℝ) :
      HasSum (fun p => D.density f (v p) it) (D.density f k it) := by
    obtain ⟨i,t⟩ := it
    have h1 := hs i (line (1/8) t) (by norm_num)
    have h2 := hs i (-line (1/8) t) (by norm_num)
    exact (h1.mul_left (f i t)).sub (h2.mul_left (f (D.dual i) t))
  let bound (p : P) (it : ι × ℝ) := 2 * r p * 40 * D.weight it
  have hbs (it : ι × ℝ) : Summable (fun p => bound p it) :=
    (((hr.mul_left 2).mul_right 40).mul_right (D.weight it))
  have hbi : Integrable (fun it => ∑' p, bound p it) (board ι) := by
    simp only [bound, tsum_mul_right, tsum_mul_left]
    exact D.weight_integrable.const_mul _
  have hfin : HasSum (fun p => ∫ it, D.density f (v p) it ∂board ι)
      (∫ it, D.density f k it ∂board ι) :=
    hasSum_integral_of_dominated_convergence (F := fun p => D.density f (v p))
      bound (fun p => ((hv p).meas hf.cont).aestronglyMeasurable)
      (fun p => ae_of_all _ ((hv p).major hf.bound)) (ae_of_all _ hbs) hbi (ae_of_all _ h₁)
  exact hfin.mul_left _

theorem layer_diff (hf : D.Boundary f) {U : Set ℂ} {z : ℂ} (hu : U ∈ 𝓝 z)
    {K : ℂ → ι → ℂ → ℂ} (hk : ∀ w ∈ U, D.KernelBound R (K w))
    (hd : ∀ j w, |w.re| = 1/8 → ∀ u ∈ U, DifferentiableAt ℂ (fun y => K y j w) u) :
    DifferentiableAt ℂ (fun y => D.layer f (K y)) z := by
  unfold layer
  apply DifferentiableAt.const_mul
  apply TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral.differentiableAt_integral
    hu (f := fun y => D.density f (K y))
    (fun y hy => ((hk y hy).meas hf.cont).aestronglyMeasurable)
    (D.weight_integrable.const_mul (2 * R * 40))
  refine ae_of_all _ fun it u hu => ⟨?_, (hk u hu).major hf.bound it⟩
  obtain ⟨j,t⟩ := it
  exact ((hd j (line (1/8) t) (by norm_num) _ hu).const_mul (f j t)).sub
    ((hd j (-line (1/8) t) (by norm_num) _ hu).const_mul (f (D.dual j) t))

end Rows

end TruthMines.Results.PositiveTwists
