module

public import TruthMines.Results.SobolevTransport.Dilation

/-!
# Balancing square-integrable complex errors by signs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

open Finset

namespace Examples

variable {d : ℕ} {f g : Space d → ℂ}

lemma choose_sign (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun ξ => ‖f ξ‖^2)) (hj : Integrable (fun ξ => ‖g ξ‖^2)) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ Integrable (fun ξ => ‖f ξ + c • g ξ‖^2) ∧
      (∫ ξ, ‖f ξ + c • g ξ‖^2) ≤ (∫ ξ, ‖f ξ‖^2) + ∫ ξ, ‖g ξ‖^2 := by
  have he (ξ : Space d) := parallelogram_law_with_norm ℝ (f ξ) (g ξ)
  have hc := (hi.add hj).const_mul 2
  have ha : Integrable (fun ξ => ‖f ξ + g ξ‖^2) := by
    refine hc.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply,← he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hb : Integrable (fun ξ => ‖f ξ - g ξ‖^2) := by
    refine hc.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply,← he]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hu : (∫ ξ, ‖f ξ + g ξ‖^2) + (∫ ξ, ‖f ξ - g ξ‖^2) =
      2 * ((∫ ξ, ‖f ξ‖^2) + ∫ ξ, ‖g ξ‖^2) := by
    rw [← integral_add ha hb,← integral_add hi hj,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ he)
  by_cases h : (∫ ξ, ‖f ξ + g ξ‖^2) ≤ (∫ ξ, ‖f ξ‖^2) + ∫ ξ, ‖g ξ‖^2
  · exact ⟨1,Or.inl rfl,by simpa only [one_smul] using And.intro ha h⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  simp only [neg_smul,one_smul,← sub_eq_add_neg]
  exact ⟨hb,by linarith⟩

def signed (f : ℕ → Space d → ℂ) (e : ℕ → ℝ) (N : ℕ) (ξ : Space d) :=
  ∑ i ∈ range N, e i • f i ξ

theorem signs (f : ℕ → Space d → ℂ) (N : ℕ) (hf : ∀ i, Measurable (f i))
    (hi : ∀ i < N, Integrable (fun ξ => ‖f i ξ‖^2)) :
    ∃ e : ℕ → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧
      Integrable (fun ξ => ‖signed f e N ξ‖^2) ∧
      (∫ ξ, ‖signed f e N ξ‖^2) ≤ ∑ i ∈ range N, ∫ ξ, ‖f i ξ‖^2 := by
  induction N with
  | zero =>
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    simp [signed]
  | succ N ih =>
    obtain ⟨e,he,hj,hb⟩ := ih (fun i hi' => hi i (by omega))
    have hm : Measurable (signed f e N) :=
      Finset.measurable_sum _ (fun i _ => (measurable_const (a := e i)).smul (hf i))
    obtain ⟨c,hc,hv,hl⟩ := choose_sign hm (hf N) hj (hi N (by omega))
    let u := fun i => if i = N then c else e i
    have hu : signed f u (N+1) = fun ξ => signed f e N ξ + c • f N ξ := by
      funext ξ
      unfold signed
      rw [sum_range_succ,show u N = c by simp [u]]
      congr 1
      refine sum_congr rfl fun i h => ?_
      simp [u,(mem_range.mp h).ne]
    refine ⟨u,fun i => ?_,?_⟩
    · by_cases h : i = N
      · simpa only [u,ite_eq_left h] using hc
      simpa only [u,ite_eq_right h] using he i
    rw [hu,sum_range_succ]
    exact ⟨hv,hl.trans (add_le_add hb le_rfl)⟩

end Examples

end TruthMines.SobolevTransport
