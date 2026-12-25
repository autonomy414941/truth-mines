module

public import TruthMines.Results.AngularLehmer.Angles

/-!
# A quantitative Mahler gap under an angular square-sum bound
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open Core.NumberTheory.MahlerMeasure.LogKernel (phase)

variable {P Q : Polynomial ℤ} {k d : ℕ} {z : Fin d → ℂ}

private theorem lower (hp : P.Monic) (h0 : P.coeff 0 ≠ 0)
    (hz : univ.val.map z = (overC P).roots) : 1 ≤ ∏ i, ‖z i‖ := by
  have he := (IsAlgClosed.splits (overC P)).coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [← hz,overC_lead,hp.leadingCoeff,Int.cast_one,mul_one] at he
  have hh := congrArg norm he
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,overC,Polynomial.coeff_map,
    Int.coe_castRingHom,Complex.norm_intCast] at hh
  rw [← norm_prod]
  exact (show (1:ℝ) ≤ |(P.coeff 0:ℝ)| by exact_mod_cast Int.one_le_abs h0).trans hh.le

private theorem angular_trace (hq : Q.Monic) (hm : (overC Q).mahlerMeasure = 1) :
    Traces Q (angles (overC Q)) := by
  obtain ⟨r,hr⟩ := root_data_with_roots hq.ne_zero rfl le_rfl
  have he : phase ∘ r.z = r.z := by
    funext i
    by_cases h : r.z i = 0
    · simp [phase,h]
    obtain ⟨n,hn,he⟩ := Polynomial.pow_eq_one_of_mahlerMeasure_eq_one hm h (enum_mem hr i)
    simp [phase,Complex.norm_eq_one_of_pow_eq_one he hn.ne']
  rw [angles_enum hr,he]
  exact ⟨hq,r.trace_eq⟩

private theorem normalized (hp : P.Monic) (h0 : P.coeff 0 ≠ 0) (hq : Q.Monic)
    (hm : 1 < (overC P).mahlerMeasure) (hu : (overC Q).mahlerMeasure = 1)
    (hk : 2000 ≤ k)
    (ha : ∀ N, 32 * mass (Icc 1 N) (sample (angles (overC P) - angles (overC Q))) ≤ (k:ℝ)^2) :
    1 < 80000 * ((overC P).mahlerMeasure-1) * (k:ℝ)^2 * (8*(1+Real.log k))^6 := by
  obtain ⟨r,hr⟩ := root_data_with_roots hp.ne_zero rfl le_rfl
  have hd : (overC P).coeff 0 ≠ 0 := by
    simpa [overC,Polynomial.coeff_map] using h0
  have h : Realized (powers r.z - angles (overC Q)) :=
    ⟨P,Q,_,_,⟨hp,r.trace_eq⟩,angular_trace hq hu,(hu.trans_lt hm).ne',rfl⟩
  have he := transfer r.z (enum_ne hr hd) (lower hp h0 hr) r.budget hm.le (angles (overC Q))
  rw [← angles_enum hr] at he
  have hh := quantitative hk h.crosses he (by linarith) ha
  linarith only [hh]

theorem angular_gap_proof (hm : 1 < (overC P).mahlerMeasure) (hu : (overC Q).mahlerMeasure = 1)
    (hk : 2000 ≤ k)
    (ha : ∀ N, 32 * mass (Icc 1 N) (sample (angles (overC P) - angles (overC Q))) ≤ (k:ℝ)^2) :
    1 < 80000 * ((overC P).mahlerMeasure-1) * (k:ℝ)^2 * (8*(1+Real.log k))^6 := by
  by_cases h : (overC P).mahlerMeasure < 2
  · have hp : P ≠ 0 := by rintro rfl; norm_num [overC] at hm
    have hq : Q ≠ 0 := by rintro rfl; simp [overC] at hu
    obtain ⟨p,hp',h₀,h₁,h₂⟩ := standardize hp h
    obtain ⟨q,hq',_,h₃,h₄⟩ := standardize hq (by linarith)
    rw [← h₂] at hm ⊢
    rw [← h₁,← h₃] at ha
    exact normalized hp' h₀ hq' hm (h₄.trans hu) hk ha
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hl := Real.log_nonneg hk'
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (by linarith) (one_le_pow₀ hk'))
      (one_le_pow₀ (by linarith))

end TruthMines.Results.AngularLehmer
