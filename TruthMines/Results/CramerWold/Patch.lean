module

public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.CramerWold.Kernel

/-!
# Local approximation for a test supported on a ball or annulus
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {a R u D : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Space d → ℝ}

structure Patch (a R : ℝ) (f : Space d → ℝ) : Prop where
  lip : ∀ x y, |f x - f y| ≤ 8 * dist x y
  size : ∀ x, |f x| ≤ 16*R
  outer : vanishes f (8*R)
  inner : ∀ x, ‖x‖ < a → ∀ y, dist y x ≤ R → f y = 0

lemma Patch.cont (h : Patch a R f) : Continuous f :=
  (show LipschitzWith 8 f from LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using h.lip x y).continuous

lemma Patch.int (h : Patch a R f) (μ : Measure (Space d)) [IsFiniteMeasure μ] :
    Integrable f μ := h.cont.integrable_of_hasCompactSupport (supp h.outer)

lemma Patch.turn (h : Patch a R f) (g : Orth d) :
    Patch a R (fun x => f (TruthMines.Core.Analysis.SlicedTransport.turn g x)) where
  lip x y := by simpa using h.lip (TruthMines.Core.Analysis.SlicedTransport.turn g x) (TruthMines.Core.Analysis.SlicedTransport.turn g y)
  size x := h.size _
  outer x hx := h.outer _ (by simpa using hx)
  inner x hx y hy := h.inner (TruthMines.Core.Analysis.SlicedTransport.turn g x) (by simpa using hx) _ (by simpa using hy)

theorem Patch.approx (h : Patch a R f) (hs : Spectral μ ν D) (hR : 0 < R) (hu : 0 < u) :
    ∃ G : Space d → ℝ, Continuous G ∧ HasCompactSupport G ∧
      (∀ x, |f x - G x| ≤ 32 * u^2 * R) ∧ (∀ x, ‖x‖ < a → f x = G x) ∧
      |(∫ x, G x ∂μ) - (∫ x, G x ∂ν)| ≤ 8 * (12/u)^d * D := by
  by_cases ht : u^2 * R ≤ R/2
  swap
  · have hn := hs.nn
    refine ⟨fun _ => 0,continuous_const,HasCompactSupport.zero,?_,?_,?_⟩
    · intro x
      rw [sub_zero]
      linarith [h.size x]
    · exact fun x hx => h.inner x hx x (by simpa using hR.le)
    simp only [integral_zero,sub_zero,abs_zero]
    positivity
  let b : ContDiffBump (0:Space d) := ⟨u^2*R/2,u^2*R,by positivity,by linarith [show 0 < u^2*R by positivity]⟩
  have hb : b.rOut ≤ 2*b.rIn := (show u^2 * R ≤ 2 * (u^2 * R/2) by linarith)
  have he : b.rOut = u^2 * R := rfl
  obtain ⟨g,hg⟩ := hs.choose (kernel b)
  let F (x : Space d) := f (TruthMines.Core.Analysis.SlicedTransport.turn g x)
  have hF : Patch a R F := h.turn g
  have hc := (smooth_diff b hF.cont).continuous
  have hl := smooth_lip b hF.cont hF.lip
  have hv : vanishes (smooth b F) (9*R) :=
    fun x hx => smooth_support b hF.outer _ (by rw [he]; linarith)
  let G (x : Space d) := smooth b (smooth b F) (back g x)
  have hv' : vanishes G (9*R+b.rOut) :=
    fun x hx => smooth_support b hv _ (by simpa using hx)
  have hG : Continuous G := (smooth_diff b hc).continuous.comp (back g).continuous
  refine ⟨G,hG,supp hv',?_,?_,kernel_test hs hR hu hb he hg (smooth_diff b hF.cont) hl hv⟩
  · intro x
    have h₁ := smooth_close b hF.cont (by norm_num) hF.lip (back g x)
    have h₂ := smooth_close b hc (by norm_num) hl (back g x)
    rw [show F (back g x) = f x by simp [F,turn_back],he,abs_le] at h₁
    rw [he,abs_le] at h₂
    unfold G
    rw [abs_le]
    constructor <;> linarith
  intro x hx
  rw [h.inner x hx x (by simpa using hR.le)]
  symm
  refine smooth_zero b fun y hy => smooth_zero b fun z hz => ?_
  apply hF.inner (back g x) (by simpa using hx)
  rw [he] at hy hz
  linarith [dist_triangle z y (back g x)]

def massBeyond (μ : Measure (Space d)) (a : ℝ) := μ.real {x | a ≤ ‖x‖}

lemma integral_massBeyond (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {M : ℝ} (hi : Integrable f μ)
    (he : ∀ x, |f x| ≤ M) (hz : ∀ x, ‖x‖ < a → f x = 0) :
    |∫ x, f x ∂μ| ≤ M * massBeyond μ a := by
  let s := {x : Space d | a ≤ ‖x‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const (by fun_prop)
  have h (x : Space d) : |f x| ≤ s.indicator (fun _ => M) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact he x
    rw [indicator_of_notMem hx,hz _ (lt_of_not_ge hx),abs_zero]
  refine (abs_integral_le_integral_abs ..).trans
    ((integral_mono hi.abs ((integrable_const _).indicator hs) h).trans_eq ?_)
  rw [integral_indicator_const _ hs,smul_eq_mul,mul_comm]
  rfl

private lemma error (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {G : Space d → ℝ} {M : ℝ} (hi : Integrable f μ) (hj : Integrable G μ)
    (he : ∀ x, |f x - G x| ≤ M) (hz : ∀ x, ‖x‖ < a → f x = G x) :
    |(∫ x, f x ∂μ) - ∫ x, G x ∂μ| ≤ M * massBeyond μ a := by
  rw [← integral_sub hi hj]
  exact integral_massBeyond μ (hi.sub hj) he fun x hx => sub_eq_zero.mpr (hz x hx)

theorem Patch.price (h : Patch a R f) (hs : Spectral μ ν D) (hR : 0 < R) (hu : 0 < u) :
    |gap μ ν f| ≤ 32 * u^2 * R * (massBeyond μ a + massBeyond ν a) + 8 * (12/u)^d * D := by
  obtain ⟨G,hc,hG,he,hz,hb⟩ := h.approx hs hR hu
  have ha := error μ (h.int μ) (hc.integrable_of_hasCompactSupport hG) he hz
  have hj := error ν (h.int ν) (hc.integrable_of_hasCompactSupport hG) he hz
  unfold gap
  rw [abs_le] at ha hj hb ⊢
  constructor <;> linarith

end TruthMines.CramerWold
