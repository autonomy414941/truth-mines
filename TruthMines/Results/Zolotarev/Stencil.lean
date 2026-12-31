module

public import TruthMines.Results.Zolotarev.Coordinates
public import TruthMines.Core.Analysis.TransportDual.Fourier.Blocks
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# An exact finite difference as a difference of probability laws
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
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.Core.Probability.ProbabilityMixtures

variable {d n p : ℕ} {R : ℝ} {M N : Law d} {f : Space d → ℝ}

lemma join_inside (hM : Inside M.μ R) (hN : Inside N.μ R) (v : Space d) :
    Inside (join M N v).μ (R+‖v‖) := by
  apply ae_half
  · filter_upwards [hM] with x hx using hx.trans (le_add_of_nonneg_right (norm_nonneg _))
  apply (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).mpr
  filter_upwards [hN] with x hx using (norm_add_le ..).trans (add_le_add_left hx _)

lemma join_mean (hM : Inside M.μ R) (hN : Inside N.μ R) (v : Space d) (hf : Continuous f) :
    (∫ x, f x ∂(join M N v).μ) = ((∫ x, f x ∂M.μ) + (∫ x, f (x+v) ∂N.μ))/2 := by
  have hn := hN.int (hf.comp (continuous_id.add (continuous_const (y := v))))
  have hi : Integrable f (N.μ.map (· + v)) :=
    (integrable_map_measure hf.aestronglyMeasurable (by fun_prop)).mpr hn
  change (∫ x, f x ∂half M.μ (N.μ.map (· + v))) = _
  rw [half_integral_of_integrable (hM.int hf) hi,integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma shifted (u : ℕ → ℝ) (n k : ℕ) :
    diff (fun j => u (j+1)) n k = diff u n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih]; rfl

theorem stencil (hp : 0 < p) (v : Space d) :
    ∃ U : Pair d, Inside U.l.μ (p*‖v‖) ∧ Inside U.r.μ (p*‖v‖) ∧
      ∀ f : Space d → ℝ, Continuous f →
        gap U.l.μ U.r.μ f = 2/2^p * diff (fun j => f ((j:ℝ) • v)) p 0 := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨⟨atom v,atom 0⟩,?_,?_,fun f _ => ?_⟩
    · simp [Inside,atom]
    · simp [Inside,atom]
    simp [atom,gap,diff]
  | succ n _ ih =>
    obtain ⟨U,hl,hr,he⟩ := ih
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨attach U.flip U v,join_inside hr hl v,join_inside hl hr v,fun f hf => ?_⟩
    have hu := he (fun x => f (x+v)) (hf.comp (continuous_id.add continuous_const))
    have ht (j : ℕ) : f ((j:ℝ) • v + v) = f (((j+1:ℕ):ℝ) • v) := by simp [add_smul]
    simp_rw [ht] at hu
    rw [shifted (fun j => f ((j:ℝ) • v))] at hu
    change gap (join U.r U.l v).μ (join U.l U.r v).μ f = _
    rw [gap,join_mean hr hl _ hf,join_mean hl hr _ hf,diff,pow_succ]
    have ha := he f hf
    rw [gap] at ha hu
    simp only [div_eq_mul_inv,mul_inv] at ha hu ⊢
    linarith

end Examples

end TruthMines.Zolotarev
