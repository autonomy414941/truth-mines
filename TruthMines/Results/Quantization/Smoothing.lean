module

public import TruthMines.Results.Quantization.Statement
public import TruthMines.Results.Quantization.Winner

/-!
# A differentiable approximation to a finite maximum

The offset of the winning label has expectation equal to its sum of
tie densities. In the derivative those offset terms cancel in pairs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem win_formula (y : ι → ℝ) (i : ι) :
    win y i = ∫ t, partialWall Finset.univ y t i := by
  rw [win, normal_integral, ← integral_add_right_eq_self (fun t =>
    partialWall Finset.univ y t i) (y i)]
  simp [partialWall, others]

theorem win_sum [Nonempty ι] (y : ι → ℝ) : ∑ i, win y i = 1 := by
  have hp (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun t => partialWall Finset.univ y t i) :=
    (bell_int.comp_sub_right (y i)).mul_bdd (wall_weight (others i) (continuous_const (y := y))
      continuous_id).cont.aestronglyMeasurable
      (ae_of_all _ (wall_weight _ continuous_const continuous_id).norm_le)
  have hlo (i : ι) : Tendsto (fun t => Phi (t - y i)) atBot (𝓝 0) := by
    have H := (tail_zero bell).comp (tendsto_atTop_add_const_left _ (y i)
      (tendsto_neg_atBot_atTop (G := ℝ)))
    simpa only [Phi, Function.comp_def, neg_sub, ← sub_eq_add_neg] using! H
  have hhi (i : ι) : Tendsto (fun t => Phi (t - y i)) atTop (𝓝 1) := by
    have H : Tendsto (tail bell) atBot (𝓝 1) := by
      rw [← bell_mass]
      exact (aecover_Ioi tendsto_id).integral_tendsto_of_countably_generated bell_int
    have K := H.comp (tendsto_atBot_add_const_left _ (y i) (tendsto_neg_atTop_atBot (G := ℝ)))
    simpa only [Phi, Function.comp_def, neg_sub, ← sub_eq_add_neg] using K
  have h1 : Tendsto (wall Finset.univ y) atTop (𝓝 1) := by
    simpa [wall] using! tendsto_finsetProd (f := fun i t => Phi (t-y i))
      (a := fun _ => 1) Finset.univ fun i _ => hhi i
  have h0 : Tendsto (wall Finset.univ y) atBot (𝓝 0) := by
    simpa [wall, Fintype.card_ne_zero] using! tendsto_finsetProd (f := fun i t => Phi (t-y i))
      (a := fun _ => 0) Finset.univ fun i _ => hlo i
  simp_rw [win_formula]
  rw [← integral_finsetSum _ hp]
  exact (integral_of_hasDerivAt_of_tendsto (rim_deriv Finset.univ y)
    (integrable_finsetSum _ hp) h0 h1).trans (sub_zero _)

def smooth (y : ι → ℝ) := ∑ i, (y i * win y i + test id y i)

theorem test_score (y : ι → ℝ) (i : ι) :
    test id y i = ∑ k ∈ others i, tie y i k := win_moment y i

@[fun_prop] theorem continuous_smooth : Continuous (smooth (ι := ι)) := by
  unfold smooth
  simp_rw [test_score]
  fun_prop

theorem smooth_deriv {y v : ℝ → ι → ℝ} (hv : ∀ k, Continuous (fun t => v t k))
    (hy : ∀ t k, HasDerivAt (fun s => y s k) (v t k) t) (z : ℝ) :
    HasDerivAt (fun t => smooth (y t)) (∑ i, v z i * win (y z) i) z := by
  let L (i j : ι) := (v z i - v z j) * (y z i * tie (y z) i j + seam id (y z) i j)
  have he (i j : ι) : L i j = -L j i := by
    unfold L
    rw [seam_symm (y z) i j]
    ring
  have hz : (∑ i, ∑ j ∈ others i, L i j) = 0 := by
    have hs : (∑ i, ∑ j ∈ others i, L i j) = ∑ j, ∑ i ∈ others j, L i j :=
      sum_comm' (fun i j => by simp [ne_comm])
    have hn : (∑ i, ∑ j ∈ others i, L i j) = -∑ j, ∑ i ∈ others j, L i j := by
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    linarith
  have hd (i : ι) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => y t i * win (y t) i + test id (y t) i)
        (v z i * win (y z) i + ∑ j ∈ others i, L i j) z := by
    refine (((hy z i).fun_mul (win_deriv i hv hy z)).fun_add
      (test_deriv (w := id) IsGaussian.integrable_id i hv hy z)).congr_deriv ?_
    rw [add_assoc, mul_sum, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    unfold L
    ring
  refine (HasDerivAt.fun_sum hd).congr_deriv ?_
  rw [sum_add_distrib, hz, add_zero]

private theorem smooth_component (y : ι → ℝ) (i j : ι) :
    y j * win y i - 1 ≤ y i * win y i + test id y i := by
  by_cases h : i = j
  · subst j
    rw [test_score]
    exact (sub_le_self _ one_pos.le).trans (le_add_of_nonneg_right
      (sum_nonneg fun k _ => ((tie_weight i k).pos y).le))
  let B := fun u => wall (others i) y (u+y i)
  let A := fun u => factor y i j 0 0 u
  have hb : Integrable B normal := (win_integrand ..).integ
  have hu : Integrable (fun u => u*B u) normal :=
    IsGaussian.integrable_fun_id.mul_bdd (win_integrand ..).cont.aestronglyMeasurable
      (ae_of_all _ (win_integrand ..).norm_le)
  have h0 : 0 ≤ ∫ u, A u + u*B u + (y i-y j)*B u ∂normal := by
    apply integral_nonneg
    intro u
    have hg := tail_pos (s := 0) (gap_moment_int (u+y i-y j)).integrableOn
      (fun s hs => mul_pos hs (bell_pos _))
    rw [tail, gap_moment] at hg
    change 0 ≤ A u + u*B u + (y i-y j)*B u
    simp only [A, B, factor, add_zero, wall_split h]
    linarith [mul_pos hg (wall_pos (rest i j) y (u+y i))]
  have ha : Integrable A normal := (factor_weight ..).integ
  rw [integral_add (ha.fun_add hu) (hb.const_mul _), integral_add ha hu,
    integral_const_mul] at h0
  change 0 ≤ tie y i j + test id y i + (y i-y j)*win y i at h0
  linarith [(tie_weight i j).le y]

variable [Nonempty ι]

omit [DecidableEq ι] in
theorem peak_ge (y : ι → ℝ) (i : ι) : y i ≤ peak y :=
  Finset.le_sup' y (mem_univ i)

omit [DecidableEq ι] in
theorem peak_attains (y : ι → ℝ) : ∃ i, peak y = y i := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty y
  exact ⟨i, h⟩

theorem smooth_lower (y : ι → ℝ) : peak y - Fintype.card ι ≤ smooth y := by
  obtain ⟨j, hj⟩ := peak_attains y
  have h := sum_le_sum (s := Finset.univ) fun i _ => smooth_component y i j
  simpa only [smooth, hj, sum_sub_distrib, ← mul_sum, win_sum, mul_one, sum_const,
    card_univ, nsmul_eq_mul] using h

theorem smooth_upper (y : ι → ℝ) : smooth y ≤ peak y + (Fintype.card ι : ℝ)^2 := by
  have h (i : ι) (_ : i ∈ Finset.univ) :
      y i * win y i + test id y i ≤ peak y * win y i + Fintype.card ι := by
    apply add_le_add (mul_le_mul_of_nonneg_right (peak_ge y i) ((win_weight i).pos y).le)
    rw [test_score]
    have hu := sum_le_card_nsmul (others i) (fun k => tie y i k) 1
      (fun k _ => (tie_weight i k).le _)
    rw [nsmul_eq_mul, mul_one] at hu
    exact hu.trans (by exact_mod_cast (others i).card_le_univ)
  simpa only [smooth, sum_add_distrib, ← mul_sum, win_sum, mul_one, sum_const,
    card_univ, nsmul_eq_mul, sq] using sum_le_sum h

omit [DecidableEq ι] in
@[fun_prop] theorem continuous_peak : Continuous (peak (ι := ι)) :=
  Continuous.finset_sup'_apply (f := fun (i : ι) (y : ι → ℝ) => y i) Finset.univ_nonempty
    (fun _ _ => continuous_apply _)

omit [Nonempty ι] in
theorem smooth_mvt (y z : ι → ℝ) :
    ∃ t ∈ Ioo (0:ℝ) 1, smooth z - smooth y =
      ∑ i, (z i - y i) * win (fun j => y j + t * (z j-y j)) i := by
  let Y := fun (t : ℝ) j => y j + t * (z j - y j)
  let V := fun (_ : ℝ) j => z j-y j
  have hd (t : ℝ) := smooth_deriv (y := Y) (v := V) (fun _ => continuous_const)
    (fun u i => by simpa [Y, V] using! (((hasDerivAt_id' u).mul_const (z i-y i)).const_add (y i))) t
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (fun t => smooth (Y t))
    (fun t => ∑ i, V t i * win (Y t) i) zero_lt_one
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  exact ⟨t, ht, by simpa [V, Y] using he.symm⟩

omit [Nonempty ι] in
theorem smooth_mono {y z : ι → ℝ} (h : ∀ i, y i ≤ z i) : smooth y ≤ smooth z := by
  obtain ⟨_, _, he⟩ := smooth_mvt y z
  rw [← sub_nonneg, he]
  exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (h i)) ((win_weight i).pos _).le

/-- A uniform improvement on a bounded set when replacing a remote center. -/
theorem smooth_gain {y z : ι → ℝ} {M : ℝ} (i : ι)
    (h : ∀ j, y j ≤ z j) (hy : y i ≤ -1) (hz : z i = 0) (hm : ∀ j, z j ≤ M) :
    win (Function.update (fun _ => M) i (-1)) i ≤ smooth z - smooth y := by
  let w := Function.update z i (-1)
  have he : smooth y ≤ smooth w := smooth_mono fun j => by
    by_cases hj : j = i
    · simpa [w, hj] using hy
    · simpa [w, hj] using h j
  refine le_trans ?_ (sub_le_sub_left he (smooth z))
  obtain ⟨t, ht, hw⟩ := smooth_mvt w z
  rw [hw, sum_eq_single i]
  · have hh : z i - w i = 1 := by simp [w, hz]
    rw [hh, one_mul]
    apply integral_mono (win_integrand ..).integ (win_integrand ..).integ
    intro u
    apply prod_le_prod₀ (fun _ _ => (Phi_pos _).le)
    intro k hk
    apply Phi_mono
    have hk' := mem_others.mp hk
    simp [w, hk', hz]
    linarith [ht.1, hm k]
  · intro j _ hj
    simp [w, hj]
  · simp

end TruthMines.Results.Quantization
