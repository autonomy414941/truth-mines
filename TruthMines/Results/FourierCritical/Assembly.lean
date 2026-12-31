module

public import TruthMines.Core.Analysis.TransportDual.DiracMixture
public import TruthMines.Core.Analysis.TransportDual.DyadicLayers
public import TruthMines.Results.FourierCritical.Move

/-!
# The assembled laws and their moments
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierCritical

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.SlicingSharpness
open TruthMines.FourierTransport

namespace Examples

open TruthMines.Core.Analysis.FourierTransport.Sharp Finset

variable {d N : ℕ} [NeZero d] {q t : ℝ} {M : ℕ → Law d}

def blend (M : ℕ → Law d) (q t : ℝ) (N : ℕ) :=
  diracMixture (layers (fun i => (move i (M i)).μ) q N) t

lemma blend_prob (M : ℕ → Law d) (N : ℕ) (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (blend M q t N) := by
  have := layers_prob (fun i => (move i (M i)).μ) hq N
  exact diracMixture_prob ht

def Bounded (M : ℕ → Law d) (N : ℕ) : Prop :=
  ∀ i < N, ∀ x ∈ (M i).region, ‖x‖ ≤ 1

variable (h : Bounded M N)

include h

lemma support : Inside (layers (fun i => (move i (M i)).μ) q N) (6 * radius N) :=
  layers_inside _ (by norm_num) (fun i hi => moved_inside i (h i hi))

lemma blend_inside : Inside (blend M q t N) (6 * radius N) :=
  diracMixture_ae_norm_le (support h) (mul_nonneg (by norm_num) (radius_pos' _).le)

lemma blend_tails (hq : 0 < q) (ht : 0 ≤ t) :
    Tails (blend M q t N) q (t * 6^q) :=
  diracMixture_tails_scaled (layers_tails (fun i => (move i (M i)).μ) hq
    (by norm_num : (0:ℝ) < 6) (fun i hi => moved_inside i (h i hi))) ht

lemma blend_integral (hq : 0 < q) (ht : 0 ≤ t) {f : Space d → ℝ} (hc : Continuous f) (hf : f 0 = 0) :
    (∫ x, f x ∂blend M q t N) =
      t * ∑ i ∈ range N, mass q i * ∫ x, f x ∂(move i (M i)).μ := by
  have := layers_prob (fun i => (move i (M i)).μ) hq N
  have he := layers_integral (fun i => (move i (M i)).μ) (N := N) hq
    (fun i hi => (moved_inside i (h i hi)).int hc)
  rw [blend,diracMixture_integral ((support h).int hc) ht,he]
  simp only [smul_eq_mul,hf,mul_zero,add_zero]

lemma blend_moment (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1) :
    Integrable (fun x => ‖x‖^q) (blend M q t N) ∧
    ∫ x, ‖x‖^q ∂blend M q t N ≤ t * (N * (6:ℝ)^q) := by
  have := blend_prob M N hq ht
  have hc : Continuous (fun x : Space d => ‖x‖^q) := by fun_prop
  refine ⟨(blend_inside h).int hc,?_⟩
  rw [blend_integral h hq ht.1 hc (by simp [Real.zero_rpow hq.ne'])]
  refine mul_le_mul_of_nonneg_left ?_ ht.1
  calc
    _ ≤ ∑ _i ∈ range N, (6:ℝ)^q := by
      refine sum_le_sum fun i hi => ?_
      have hx := moved_inside i (h i (mem_range.mp hi))
      have he := integral_mono_ae (hx.int hc) (integrable_const ((6 * radius i)^q))
        (hx.mono fun x hx' => Real.rpow_le_rpow (norm_nonneg x) hx' hq.le)
      rw [integral_const,probReal_univ,one_smul] at he
      refine (mul_le_mul_of_nonneg_left he (mass_pos_of_pos hq _).le).trans ?_
      have hr := radius_pos' i
      rw [mass,residue,Real.rpow_neg hr.le,Real.mul_rpow (by norm_num) hr.le]
      refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (a := share q)
        (by positivity : 0 ≤ (6:ℝ)^q) (by unfold share; exact sub_le_self _ (by positivity)))
      field_simp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

end Examples

end TruthMines.FourierCritical
