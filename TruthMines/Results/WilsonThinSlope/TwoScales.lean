module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Profiles


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

variable {R : ℕ → X → ℝ}

def innerPart (R : ℕ → X → ℝ) (n : ℕ) (z : X) :=
  kernel z * normalized R n (shrink n z)

def outerPart (R : ℕ → X → ℝ) (n : ℕ) (k : X) :=
  kernel k * normalized R n k

lemma TwoScales.parts_int (h : TwoScales R) {n : ℕ} (hn : 2 ≤ n) :
    Integrable (outerPart R n) ∧ Integrable (innerPart R n) := by
  obtain ⟨C,hC⟩ := h.norm_bound
  have hm : Measurable (shrink n) := by unfold shrink; fun_prop
  exact ⟨kernel_int.mul_bdd (h.norm_meas hn).aestronglyMeasurable
       (Eventually.of_forall (hC n hn)),
    kernel_int.mul_bdd ((h.norm_meas hn).comp hm).aestronglyMeasurable
       (Eventually.of_forall fun k => hC n hn (shrink n k))⟩

lemma split_eq {n : ℕ} (hn : 2 ≤ n) :
    R n =ᵐ[volume] fun k =>
      outerPart R n k + width n ^ 4 * innerPart R n (width n • k) := by
  filter_upwards [ne_zero_ae] with k hk
  have hs := width_pos hn
  have hr := norm_pos_iff.mpr hk
  have hw := weight_pos n hk
  rw [outerPart, innerPart, shrink, inv_smul_smul₀ hs.ne', kernel, kernel, norm_smul,
    Real.norm_of_nonneg hs.le, normalized]
  field_simp
  unfold weight
  ring_nf

lemma TwoScales.integrable (h : TwoScales R) {n : ℕ} (hn : 2 ≤ n) :
    Integrable (R n) := by
  obtain ⟨ho,hi⟩ := h.parts_int hn
  exact (ho.add ((hi.comp_smul (width_pos hn).ne').const_mul
    (width n ^ 4))).congr (split_eq hn).symm

lemma TwoScales.split (h : TwoScales R) {n : ℕ} (hn : 2 ≤ n) :
    (∫ k, R n k) = (∫ k, outerPart R n k + innerPart R n k) := by
  obtain ⟨ho,hi⟩ := h.parts_int hn
  have hs := width_pos hn
  rw [integral_congr_ae (split_eq hn),
    integral_add ho ((hi.comp_smul hs.ne').const_mul (width n^4)), integral_add ho hi,
    integral_const_mul, Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hs.le),
    smul_eq_mul, dimX, mul_inv_cancel_left₀ (by positivity)]

lemma TwoScales.converges (h : TwoScales R) :
    Converges fun n => ∫ k, R n k := by
  have ht : ∀ k : X, ∃ a, Tendsto
      (fun n => outerPart R n k + innerPart R n k) atTop (𝓝 a) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨0, by simp [outerPart, innerPart, hk, kernel]⟩
    obtain ⟨u,hu⟩ := h.norm_outer hk
    obtain ⟨v,hv⟩ := h.norm_inner hk
    exact ⟨_, (hu.const_mul (kernel k)).add (hv.const_mul (kernel k))⟩
  choose f hf using ht
  obtain ⟨C,hC⟩ := h.norm_bound
  refine ⟨∫ k, f k, Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun n k => outerPart R n k + innerPart R n k)
    (fun k => ‖kernel k‖ * (C+C)) ?_ ?_ (kernel_int.norm.mul_const _) (Eventually.of_forall hf))⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn using (h.split hn).symm
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨ho,hi⟩ := h.parts_int hn
    exact ho.aestronglyMeasurable.add hi.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2] with n hn
    refine Eventually.of_forall fun k => ?_
    rw [outerPart, innerPart, ← mul_add, norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (hC n hn k) (hC n hn (shrink n k)))) (norm_nonneg _)

end

end TruthMines.Results.WilsonThinSlope
