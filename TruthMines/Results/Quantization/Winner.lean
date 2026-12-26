module

public import TruthMines.Results.Quantization.Flux

/-!
# Differentiation of Gaussian winning probabilities against a test function
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def test (w : ℝ → ℝ) (y : ι → ℝ) (i : ι) :=
  ∫ u, w u * wall (others i) y (u+y i) ∂normal

def seam (w : ℝ → ℝ) (y : ι → ℝ) (i j : ι) :=
  ∫ u, w u * partialWall (others i) y (u+y i) j ∂normal

theorem test_deriv {w : ℝ → ℝ} (hw : Integrable w normal) (i : ι) {y v : ℝ → ι → ℝ}
    (hv : ∀ k, Continuous (fun t => v t k))
    (hy : ∀ t k, HasDerivAt (fun s => y s k) (v t k) t) (z : ℝ) :
    HasDerivAt (fun t => test w (y t) i)
      (∑ k ∈ others i, (v z i - v z k) * seam w (y z) i k) z := by
  let A (t u : ℝ) (k : ι) := partialWall (others i) (y t) (u+y t i) k
  let F (t u : ℝ) := w u * wall (others i) (y t) (u+y t i)
  let G (t u : ℝ) := w u * ∑ k ∈ others i, (v t i - v t k) * A t u k
  have hi (t : ℝ) : Integrable (F t) normal :=
    hw.mul_bdd (win_integrand ..).cont.aestronglyMeasurable
      (ae_of_all _ (win_integrand ..).norm_le)
  have ha (t : ℝ) (k : ι) : UnitWeight (fun u => A t u k) :=
    partialWeight _ continuous_const (by fun_prop) _
  let m (t : ℝ) := ∑ k ∈ others i, ‖v t i - v t k‖
  have hm : Continuous m := by unfold m; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := z-1) (b := z+1)).bddAbove_image hm.continuousOn
  have hb (t u : ℝ) (ht : t ∈ Icc (z-1) (z+1)) : ‖G t u‖ ≤ ‖w u‖ * M := by
    unfold G
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((show _ ≤ m t from ?_).trans (hM ⟨t, ht, rfl⟩))) (norm_nonneg _)
    apply sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((ha t k).norm_le u)
  have hd (t u : ℝ) : HasDerivAt (fun s => F s u) (G t u) t := by
    have H := wall_deriv (others i) (hy t) ((hy t i).const_add u)
    simpa only [zero_add, F, G, A] using! H.const_mul (w u)
  have hg (t : ℝ) : AEStronglyMeasurable (G t) normal := by
    apply hw.aestronglyMeasurable.mul
    apply Continuous.aestronglyMeasurable
    unfold A
    fun_prop
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Icc_mem_nhds (sub_one_lt z) (lt_add_one z))
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi z) (hg z)
    (ae_of_all _ fun u t ht => hb t u ht) (hw.norm.mul_const M)
    (ae_of_all _ fun u t _ => hd t u)).2
  refine he.congr_deriv ?_
  have hi' (k : ι) (_ : k ∈ others i) :
      Integrable (fun u => w u * ((v z i - v z k) * A z u k)) normal := by
    simp_rw [mul_left_comm (w _) (v z i - v z k)]
    exact (hw.mul_bdd (ha z k).cont.aestronglyMeasurable
      (ae_of_all _ (ha z k).norm_le)).const_mul _
  simp only [G, mul_sum]
  rw [integral_finsetSum _ hi']
  apply sum_congr rfl
  intro k _
  simp only [mul_left_comm (w _) (v z i - v z k), integral_const_mul, A, seam]

theorem win_deriv (i : ι) {y v : ℝ → ι → ℝ} (hv : ∀ k, Continuous (fun t => v t k))
    (hy : ∀ t k, HasDerivAt (fun s => y s k) (v t k) t) (z : ℝ) :
    HasDerivAt (fun t => win (y t) i)
      (∑ k ∈ others i, (v z i - v z k) * tie (y z) i k) z := by
  simpa only [test, win, seam, one_mul, tie_formula] using!
    test_deriv (integrable_const (μ := normal) (1:ℝ)) i hv hy z

theorem seam_symm (y : ι → ℝ) (i j : ι) :
    y i * tie y i j + seam id y i j = y j * tie y j i + seam id y j i := by
  have h (a b : ι) : y a * tie y a b + seam id y a b =
      ∫ t, t * (bell (t-y a) * bell (t-y b) * wall (rest a b) y t) := by
    let A := fun u => partialWall (others a) y (u+y a) b
    have ha : UnitWeight A := partialWeight _ continuous_const (by fun_prop) _
    have hb : Integrable (fun u => id u * A u) normal :=
      IsGaussian.integrable_fun_id.mul_bdd ha.cont.aestronglyMeasurable (ae_of_all _ ha.norm_le)
    rw [tie_formula, seam, ← integral_const_mul, ← integral_add (ha.integ.const_mul (y a)) hb,
      normal_integral, ← integral_add_right_eq_self (fun t =>
        t * (bell (t-y a) * bell (t-y b) * wall (rest a b) y t)) (y a)]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    simp only [A, id_eq, partialWall, add_sub_cancel_right, rest]
    ring
  rw [h, h, rest_comm]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by dsimp only; rw [mul_comm (bell _) (bell _)]

end TruthMines.Results.Quantization
