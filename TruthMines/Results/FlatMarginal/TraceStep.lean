module

public import TruthMines.Results.FlatMarginal.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rank increase forces a contribution on one column
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.FlatMarginal

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {I S J E R : Type} [Fintype I] [Fintype S] [Fintype J] [Fintype E] [Fintype R]
variable {η c : ℝ}

theorem col_witness {z : Vec (S × J)} (hz : ‖z‖ = 1) :
    ∃ u : Vec S, 0 < ‖u‖^2 ∧
      ‖u‖^2 ≤ (Fintype.card J : ℝ) * ∑ k : J, ‖⟪z, place k u⟫_ℂ‖^2 := by
  obtain ⟨j,hj⟩ := col_mass z hz
  let u := takeCol j z
  change 1 ≤ (Fintype.card J : ℝ) * ‖u‖^2 at hj
  have hu : 0 < ‖u‖^2 := pos_of_mul_pos_right (zero_lt_one.trans_le hj) (Nat.cast_nonneg _)
  refine ⟨u,hu,?_⟩
  have he : ‖⟪z, place j u⟫_ℂ‖ = ‖u‖^2 := by
    rw [place_inner]
    change ‖⟪u,u⟫_ℂ‖ = _
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ (Fintype.card J : ℝ) * (‖u‖^2)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hj hu.le]
    _ = _ * ‖⟪z, place j u⟫_ℂ‖^2 := by rw [he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun k => ‖⟪z, place k u⟫_ℂ‖^2) (fun _ _ => sq_nonneg _) (mem_univ j))
      (Nat.cast_nonneg _)

theorem scalar_bound {q d m f : ℝ}
    (hq : 0 ≤ q) (he : 0 ≤ η) (he' : η ≤ 1)
    (hd : 0 < d) (hm : 0 ≤ m) (hm' : m ≤ c*d) (hf : d ≤ q * f)
    (h : (1 - η * (q*c)) * (m + f) ≤ (1 - η) * m) :
    1 ≤ η * (q*c)^2 := by
  by_contra! h₀
  have ha : 0 < 1 - η * (q*c) := by
    have hsq : (η * (q*c))^2 < 1 := by
      rw [mul_pow]
      apply lt_of_le_of_lt _ h₀
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg (η * (q*c)-1)]
  have hh := mul_le_mul_of_nonneg_left h hq
  have hf' := mul_le_mul_of_nonneg_left hf ha.le
  rcases le_total (q*c) 1 with hk|hk
  · have h₁ : 0 ≤ q * (η * (1-q*c)) * m :=
      mul_nonneg (mul_nonneg hq (mul_nonneg he (sub_nonneg.mpr hk))) hm
    linarith only [h₁, hh, hf', mul_pos ha hd]
  · have h₁ := mul_le_mul_of_nonneg_left hm'
      (mul_nonneg hq (mul_nonneg he (sub_nonneg.mpr hk)))
    linarith only [h₁, hh, hf', mul_lt_mul_of_pos_right h₀ hd]

theorem first_bound {v : E → I → ℂ} {T : I → I → Op (S × J)}
    (hv : Ensemble v η) (hb : CompletelyPositive T) (hp : Private T c)
    (hc : 0 ≤ c) (he : 0 ≤ η) (he' : η ≤ 1)
    (hf : Flat fun a => output T (v a))
    (hne : ∃ a b, output T (v a) ≠ output T (v b)) :
    1 ≤ η * ((Fintype.card J : ℝ) * c)^2 := by
  by_contra! h₀
  have ha : 0 ≤ 1 - η * (Fintype.card J * c) := by
    have hsq : (η * (Fintype.card J * c))^2 < 1 := by
      rw [mul_pow]
      apply lt_of_le_of_lt _ h₀
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith [sq_nonneg (η * (Fintype.card J * c)-1)]
  obtain ⟨a,z,hz,hn,hk⟩ := hf.extra hne
  obtain ⟨u,hu,hw⟩ := col_witness hn
  obtain ⟨hmu,hc'⟩ := hp.marginal hv a u
  have hq := ensemble_gap hv hb hp hc he hf
  have h := sum_le_sum (s := univ) fun j =>
    fun _ => hf.augment hq ha (sub_nonneg.mpr he') a hz hn hk (place j u)
  rw [← mul_sum, ← mul_sum, sum_add_distrib, hv.first, ← hmu] at h
  have hpos : 0 ≤ ∑ j : J, RCLike.re ⟪place j u, output T (v a) (place j u)⟫_ℂ :=
    sum_nonneg fun j _ => by rw [hf.energy]; exact sq_nonneg _
  exact (not_le.mpr h₀) (scalar_bound (Nat.cast_nonneg _) he he' hu hpos hc' hw h)


end TruthMines.Results.FlatMarginal
