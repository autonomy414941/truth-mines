module

public import TruthMines.Results.RadialProjections.Product

/-!
# Common control of the full class of projected tests
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}
variable {t : ℝ} {g : ℝ → ℝ} [NeZero m]

def sample (n m p : ℕ) (h s t : ℝ) (b : Bool) :=
  radiate (pair n m (steps (n+2) p) p h b) s t

lemma sample_prob (n p : ℕ) (h t : ℝ) (hs : 1 < s) (b : Bool) :
    IsProbabilityMeasure (sample n m p h s t b) :=
  radiate_prob _ hs _

lemma Spacing.mon (hs : Spacing (steps (n+2) p) m h) (hp : 0 < p) (hps : (p:ℝ) < s)
    (ht : 0 < t) (hθ : ‖θ‖ = 1) {l : ℕ} (hl : l < p) (T : Tensor l ℝ) :
    (∀ b, Integrable (fun z => diagonal T ⟪z,θ⟫) (sample n m p h s t b)) ∧
    gap (sample n m p h s t true) (sample n m p h s t false) (fun z => diagonal T ⟪z,θ⟫) = 0 := by
  have hh := one_lt_shape hp hps
  have hg : Growth (diagonal T) l ‖T‖ := ⟨(diagonal_smooth T).continuous,norm_nonneg _,
    fun x => by simpa only [Real.norm_eq_abs] using diagonal_bound T x⟩
  have hc := hg.cont
  have hi (b : Bool) := hg.projected_int (hs.pair_bound n p b) hh ht (size_pos ..)
    (lt_trans (Nat.cast_lt.mpr hl) hps) hθ
  refine ⟨hi,?_⟩
  rw [gap,sample,sample,radiate_integral hh (by fun_prop) (hi _),
    radiate_integral hh (by fun_prop) (hi _),sub_eq_zero]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have he (z : ℝ) : diagonal T z = T (fun _ => 1) * z^l := by
    simpa [Zolotarev.diagonal,mul_comm] using T.map_smul_univ (fun _ => z) (fun _ => (1:ℝ))
  simp only [real_inner_smul_left,he,mul_pow,← mul_assoc]
  have hk : l ≤ steps (n+2) p := by unfold steps; omega
  exact sub_eq_zero.mp (hs.zero p θ hk (T (fun _ => 1) * t^l * r^l))

def bill (d m p : ℕ) (h t : ℝ) := t^p * charge d p * h^p / (m:ℝ)^d

lemma Spacing.projected (hs : Spacing (steps (n+2) p) m h) (hp : 0 < p)
    (hps : (p:ℝ) < s) (ht : 0 < t) :
    Projected (sample n m p h s t true) (sample n m p h s t false) p (bill (n+2) m p h t) := by
  have hh := one_lt_shape hp hps
  have hc := charge_pos (n+2) p
  have hh' := hs.pos
  refine ⟨by unfold bill; positivity,fun θ hθ g L hg => ?_⟩
  let P := fun g : ℝ → ℝ =>
    (∀ b, Integrable (fun z => g ⟪z,θ⟫) (sample n m p h s t b)) ∧
    |gap (sample n m p h s t true) (sample n m p h s t false) (fun z => g ⟪z,θ⟫)| ≤
      L * bill (n+2) m p h t
  suffices P g from this.2
  refine hg.induct_jets (P := P) ?_ ?_ le_rfl (fun _ ha hb => (hb.not_ge ha).elim)
  · intro f hf
    have hu := growth hf
    refine ⟨fun b => hu.projected_int (hs.pair_bound n p b) hh ht (size_pos ..) hps hθ,?_⟩
    rw [gap,sample,sample,hu.line (hs.pair_bound n p true) hh ht (size_pos ..) hps hθ,
      hu.line (hs.pair_bound n p false) hh ht (size_pos ..) hps hθ]
    refine (hs.transform_price hp hps hθ (hu.dilate ht)).trans_eq ?_
    unfold bill
    ring
  rintro l hl T f _ ⟨hi,hb⟩
  obtain ⟨hj,he⟩ := hs.mon hp hps ht hθ hl T
  refine ⟨fun b => (hi b).add (hj b),?_⟩
  simp only [Pi.add_apply,gap,integral_add (hi _) (hj _)] at hb he ⊢
  rw [add_sub_add_comm,he,add_zero]
  exact hb

end TruthMines.RadialProjections
