module

public import TruthMines.Results.SparseGap.NormDescent
public import TruthMines.Results.SparseMahler.FirstMode

/-!
# The degree estimate for one orbit

A coarse form of the Dobrowolski argument. Use relative norm descent to
ensure injectivity and then pay the logarithm of the degree on the diagonal
of the prime quadratic form.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Polynomial Finset Real Core.NumberTheory.MahlerMeasure.LogKernel SparseLehmer SparseMahler
open scoped Classical

variable {s : Finset O} {φ : O →+* ℂ}

private lemma powered_diagonal (hs : Orbit s) (hφ : Function.Injective φ)
    {t : ℝ} (ht : 0 < t) {a : ℕ} (ha : 0 < a) (hi : Set.InjOn (fun x : O ↦ x^a) s) :
    energy s (layer φ t a) (layer φ t a) ≤
      #s * (2 * (a * logMass s φ) + #s * (a * t) + log (1/(a*t)+1)) := by
  have he := energy_discriminant (power_orbit hs a) hφ
    (by positivity : 0 < 1 / (a * t))
  rw [one_div_one_div,card_image_of_injOn hi] at he
  have hmass : logMass (s.image (fun x ↦ x^a)) φ = a * logMass s φ := by
    simp only [logMass,sum_image hi,map_pow,cost_pow,mul_sum]
  rw [hmass] at he
  simp only [energy,sum_image hi,map_pow] at he
  simp only [energy,layer,point_pow]
  exact he

private lemma log_cost {d m t a : ℝ} (hd : 1 ≤ d) (hm : 1000 ≤ m) (ha : 1 ≤ a)
    (ht : 0 < t) (he : d*t = 1/(100*m^3)) (hlog : log d ≤ m*log m/1000) :
    d*t + log (1/(a*t)+1) ≤ m*log m/40 := by
  have hmo : 1 ≤ log m := one_le_log_large (by linarith)
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := by linarith
  have he' : 1/t = 100*m^3*d := by
    field_simp at he ⊢
    linarith
  have h1 : d*t ≤ 1 := by
    rw [he]
    apply div_le_one_of_le₀ _ (by positivity)
    linarith [one_le_pow₀ hm1 (n := 3)]
  have hu : 1/(a*t)+1 ≤ m^4*d := by
    have hu' := one_div_le_one_div_of_le ht (le_mul_of_one_le_left ht.le ha)
    rw [he'] at hu'
    have h2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1 (n := 3)) hd
    linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ m^3*d)]
  have ha0 : 0 < a := by linarith
  have h := log_le_log (by positivity) hu
  rw [log_mul (by positivity) hd0.ne',log_pow,Nat.cast_ofNat] at h
  linarith [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ log m)]

theorem degree_orbit (hs : Orbit s) (hφ : Function.Injective φ) (hH : 0 < logMass s φ)
    {m : ℕ} (hm : (1000:ℝ) ≤ m) (hd : log (#s : ℝ) ≤ m * log m / 1000) :
    1 / (100 * (m : ℝ)^3) ≤ logMass s φ := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases h : ∀ a : ℕ, 0 < a → Set.InjOn (fun x : O ↦ x^a) s
    · obtain ⟨P,_,_,hp⟩ := orbit_polynomial hs
      apply orbit_bound_of_diagonal hs hp φ hφ hH (by linarith : (100:ℝ) ≤ m)
      intro t ht he a ha _ _
      have hd' : (1:ℝ) ≤ #s := by exact_mod_cast card_pos.mpr hs.inhabited
      have hh := log_cost hd' hm (show (1:ℝ) ≤ a by exact_mod_cast ha) ht he hd
      apply (powered_diagonal hs hφ ht ha (h a ha)).trans
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) #s),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) #s) hH.le]
    · push Not at h
      obtain ⟨a,ha,hbad⟩ := h
      obtain ⟨u,hu,hu',hU,hle⟩ := norm_descent hs φ hH ha hbad
      have hd' := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hu.inhabited))
        (Nat.cast_le.mpr hu'.le : (#u : ℝ) ≤ #s)
      exact (ih _ (hu'.trans_eq hn) hu hU (hd'.trans hd) rfl).trans hle

end TruthMines.Results.SparseGap
