module

public import TruthMines.Results.StationaryDivergence.Statement.Symbol
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! A planar divergence argument for propagation of sharpness in the two scalar variables of a stationary graph. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace TruthMines.Results.StationaryDivergence

namespace Plane

abbrev Pt := ℝ × ℝ
abbrev Scalar := Pt → ℝ

/-- Divergence in the two invariant scalar variables. -/
def div (F G : Scalar) (z : Pt) : ℝ :=
  fderiv ℝ F z (1, 0) + fderiv ℝ G z (0, 1)

/-- We use ordinary derivatives, also on the closed edges of the rectangle. -/
def Regular (a b : Pt) (F : Scalar) : Prop :=
  ∀ z ∈ Icc a b, ContDiffAt ℝ 1 F z

variable {a b z : Pt} {F G : Scalar}

lemma Regular.continuousOn (h : Regular a b F) : ContinuousOn F (Icc a b) :=
  fun z hz => (h z hz).continuousAt.continuousWithinAt

lemma Regular.div_continuousOn (hf : Regular a b F) (hg : Regular a b G) :
    ContinuousOn (div F G) (Icc a b) := by
  intro z hz
  have f := (hf z hz).continuousAt_fderiv one_ne_zero
  have g := (hg z hz).continuousAt_fderiv one_ne_zero
  exact ((f.clm_apply continuousAt_const).add
    (g.clm_apply continuousAt_const)).continuousWithinAt

lemma inBox (hz : z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : z ∈ Icc a b :=
  ⟨⟨hz.1.1.le, hz.2.1.le⟩, ⟨hz.1.2.le, hz.2.2.le⟩⟩

private lemma edge_integral {u v : ℝ} {f : ℝ → ℝ}
    (hu : u ≤ v) (h : ∀ x ∈ Icc u v, f x = 0) :
    (∫ x in u..v, f x) = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans
    intervalIntegral.integral_zero
  rw [uIcc_of_le hu]
  exact fun x hx => h x hx

/-- Nonnegative continuous divergence and vanishing normal traces force vanishing
throughout the interior. No hypothesis on tangential traces is used. -/
theorem zero_div (hab : a ≤ b) (hf : Regular a b F) (hg : Regular a b G)
    (hn : ∀ z ∈ Icc a b, 0 ≤ div F G z)
    (hl : ∀ y ∈ Icc a.2 b.2, F (a.1, y) = 0)
    (hr : ∀ y ∈ Icc a.2 b.2, F (b.1, y) = 0)
    (hd : ∀ x ∈ Icc a.1 b.1, G (x, a.2) = 0)
    (hu : ∀ x ∈ Icc a.1 b.1, G (x, b.2) = 0)
    (hz : z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : div F G z = 0 := by
  have hc := hf.div_continuousOn hg
  have hi : IntegrableOn (div F G) (Icc a b) := hc.integrableOn_compact isCompact_Icc
  have he : (∫ w in Icc a b, div F G w) = 0 := by
    have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le F G
      (fderiv ℝ F) (fderiv ℝ G) a b hab hf.continuousOn hg.continuousOn
      (fun w hw => ((hf w (inBox hw)).differentiableAt one_ne_zero).hasFDerivAt)
      (fun w hw => ((hg w (inBox hw)).differentiableAt one_ne_zero).hasFDerivAt) hi
    rw [edge_integral hab.1 hu, edge_integral hab.1 hd, edge_integral hab.2 hr,
      edge_integral hab.2 hl, sub_zero, add_zero, sub_zero] at h
    exact h
  by_contra hne
  have hnb : Icc a b ∈ 𝓝 z := by
    rw [Icc_prod_eq]
    exact prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) (Icc_mem_nhds hz.2.1 hz.2.2)
  have hs : Function.support (div F G) ∈ 𝓝 z :=
    (hc z (inBox hz)).continuousAt hnb (isOpen_ne.mem_nhds hne)
  have hpos : 0 < ∫ w in Icc a b, div F G w :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hn) hi).2
      (Measure.measure_pos_of_mem_nhds _ (inter_mem hs hnb))
  exact hpos.ne' he

end Plane

end TruthMines.Results.StationaryDivergence
