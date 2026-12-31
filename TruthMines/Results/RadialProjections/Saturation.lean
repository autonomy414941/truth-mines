module

public import TruthMines.Results.RadialProjections.Recovery

/-!
# The power weight at and above the moment threshold
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss exponent
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d n p : ℕ} {q D s A H t : ℝ} {μ ν : Measure (Space d)} {W : Profile}
    {f χ : Space d → ℝ} {M r L : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

variable {z E : ℝ}

lemma saturated_modulus (d : ℕ) [NeZero d] (hp : 0 < p) (hq : (p:ℝ) ≤ q)
    (hz : 0 < z) (hE : 0 < E) (hL : 1 ≤ L)
    (hc : 1 ≤ 2*z ∨ E ≤ z * surplus p q) :
    (powerProfile p hq).modulus (loss d / p) (L*E) ≤ 8*L*z^exponent d p := by
  have ha := exponent_pos d p
  have hl := zero_lt_one.trans_le hL
  have hb (x : ℝ) (hx : 1 ≤ x) : (x*z)^exponent d p ≤ x*z^exponent d p := by
    rw [Real.mul_rpow (zero_le_one.trans hx) hz.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hx (exponent_le d p)).trans_eq (Real.rpow_one _))
      (by positivity)
  rcases hc with hw|hw
  · have hm : (powerProfile p hq).modulus (loss d / p) (L*E) ≤ 1 :=
      ciSup_le ((powerProfile p hq).score_le _ _)
    exact hm.trans (((Real.one_le_rpow hw ha.le).trans (hb 2 (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have hq' := (Nat.cast_pos.mpr hp).trans_le hq
  have hu : (p:ℝ) < q := by
    rcases hq.eq_or_lt with rfl|hs
    · simp [surplus] at hw
      exact False.elim (hE.not_ge hw)
    exact hs
  have hv := sub_pos.mpr hu
  have hh : L * E * (q / (q-p)) ≤ L*z := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hl.le)
      (by positivity : 0 ≤ q/(q-p))) (le_of_eq ?_)
    unfold surplus
    field_simp
  refine (power_modulus hp hu d (mul_pos hl hE)).trans ?_
  rw [mul_assoc (8:ℝ) L]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by positivity) hh ha.le).trans (hb L hL)) (by norm_num)

lemma at_most (d : ℕ) [NeZero d] (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D q M z : ℝ}, 0 < D → (p:ℝ) ≤ q → 1 ≤ M → 0 < z →
      (1 ≤ 2*z ∨ D/(2*M) ≤ z * surplus p q) →
      ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        AtMost μ q M → AtMost ν q M → Angular μ ν p D →
        Recovers μ ν p (C * M * z^exponent d p) := by
  obtain ⟨C,hC,h⟩ := scaled d hp
  refine ⟨C*16*p.factorial,by positivity,?_⟩
  intro D q M z hD hq hM hz hc μ ν _ _ hμ hν he
  have hm := zero_lt_one.trans_le hM
  obtain ⟨t,ht,htp⟩ := dilator hp zero_lt_one (show 0 < 1/(2*M) by positivity)
  rw [one_pow,div_one] at htp
  have hu : t ≤ 1 := by
    refine le_of_not_gt fun hu => (one_lt_pow₀ hu hp.ne').not_ge ?_
    rw [htp]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hc' : 1 ≤ 2*z ∨ D*t^p ≤ z * surplus p q := by
    rwa [htp,← mul_div_assoc,mul_one]
  have hL : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
  have h1 := saturated_modulus d hp hq hz (show 0 < D*t^p by positivity) le_rfl hc'
  have h2 := saturated_modulus d hp hq hz (show 0 < D*t^p by positivity) hL hc'
  rw [one_mul] at h1
  have h3 := h hD ht (by positivity)
    (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL
      (by norm_num : (0:ℝ) ≤ 8)) (by positivity))) h2
    (hμ.shrink hq ht hu hM htp) (hν.shrink hq ht hu hM htp) he
  refine h3.mono (le_of_eq ?_)
  rw [htp]
  field_simp
  ring

end TruthMines.RadialProjections
