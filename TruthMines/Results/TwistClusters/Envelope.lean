module

public import TruthMines.Results.TwistClusters.Disk
public import TruthMines.Results.TwistClusters.Jensen
public import TruthMines.Results.HybridDensity.Polynomials

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Two mean estimates that suffice for a microscopic counting test -/

open Metric

variable {ι : Type*} {S U : Finset ι} {t L M κ D r σ : ℝ}

def size (S : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖vec S fun i => g i z - 1‖

structure Envelope (g : ι → ℂ → ℂ) (S : Finset ι) (t L M κ D : ℝ) : Prop where
  scale : 0 < L
  level : 0 < M
  rate : 0 < κ
  loss : κ ≤ D
  diff : ∀ i ∈ S, Differentiable ℂ (g i)
  right : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 2 → |z.im-t| ≤ 1 →
    size S g z ≤ M * Real.exp (-κ * (z.re-1/2) * L)
  left : ∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 1 / 2 → |z.im-t| ≤ 1 →
    size S g z ≤ M * Real.exp (-D * (z.re-1/2) * L)

namespace Envelope

variable {g : ι → ℂ → ℂ}

theorem restrict (e : Envelope g S t L M κ D) (h : U ⊆ S) : Envelope g U t L M κ D := by
  have sub (z : ℂ) : size U g z ≤ size S g z := by
    unfold size
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [vec_sq,vec_sq]
    exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)
  exact ⟨e.scale,e.level,e.rate,e.loss,fun i hi => e.diff _ (h hi),
    fun z h₁ h₂ h₃ => (sub z).trans (e.right z h₁ h₂ h₃),
    fun z h₁ h₂ h₃ => (sub z).trans (e.left z h₁ h₂ h₃)⟩

theorem near (e : Envelope g S t L M κ D) (hs : 1 / 2 ≤ σ)
    {z : ℂ} (h₁ : 1 / 8 ≤ z.re) (h₂ : z.re ≤ 2) (h₃ : |z.im-t| ≤ 1)
    (hr : 0 ≤ r) (hz : σ-r ≤ z.re) :
    size S g z ≤ M * Real.exp (-κ * (σ-1/2) * L + D*r*L) := by
  have hm := e.level
  have hk := e.rate
  have hl := e.scale
  rw [← add_mul]
  rcases le_total (1/2:ℝ) z.re with h|h
  · refine (e.right z h h₂ h₃).trans ?_
    apply mul_le_mul_of_nonneg_left _ hm.le
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hl.le
    nlinarith [mul_le_mul_of_nonneg_right e.loss hr]
  refine (e.left z h₁ h h₃).trans ?_
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ hl.le
  nlinarith [mul_le_mul_of_nonneg_right e.loss (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_left hz (hk.le.trans e.loss)]

theorem disk_count {B A : ℝ} {c : ℂ}
    (hd : ∀ i ∈ S, Differentiable ℂ (g i)) (hr : 0 < r) (hA : 0 < A)
    (hh : ∀ z ∈ sphere c (2*r), size S g z ≤ B)
    (hw : ∀ i ∈ S, ∃ w : ℂ, dist w c ≤ r ∧ A ≤ ‖g i w - 1‖) :
    (S.card : ℝ) ≤ (2*B / A)^2 := by
  choose! w hdist hbig using hw
  have hv := vec_disk (S := S) (f := fun i z => g i z - 1)
    (fun i hi => (hd i hi).sub_const _) hr hdist hh
  rw [div_pow,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  rw [vec_sq]
  simpa using sum_le_sum (s := S) fun i hi => pow_le_pow_left₀ hA.le (hbig i hi) 2

theorem center_count {z : ℂ} {B : ℝ}
    (hh : size S g z ≤ B) (hw : ∀ i ∈ S, 1 / 2 ≤ ‖g i z - 1‖) :
    (S.card : ℝ) ≤ (2*B)^2 := by
  unfold size at hh
  have hv := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [vec_sq] at hv
  have h : (S.card : ℝ) * (1 / 2)^2 ≤ B^2 := by
    simpa using (sum_le_sum (s := S) fun i hi => pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 1 / 2) (hw i hi) 2).trans hv
  nlinarith

end Envelope

end TruthMines.Results.TwistClusters
