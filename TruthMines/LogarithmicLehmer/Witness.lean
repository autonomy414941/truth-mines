module

public import TruthMines.LogarithmicLehmer.Envelope

/-!
# From logarithmic height to normalized power series of bounded square norm
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

open PowerSeries (constantCoeff)
open Real

variable {P Q D : ℤ[X]} {L : ℝ} {F : PowerSeries ℤ}

def capacity (L : ℝ) := 2 * exp (log 2 + 2*L) ^ 2

def mapSeries := PowerSeries.map (Int.castRingHom ℂ)

theorem series_exists (P : ℤ[X]) (h : D.coeff 0 = 1) :
    ∃ F : PowerSeries ℤ, ↑D * F = ↑P := by
  refine ⟨PowerSeries.invOfUnit (D:PowerSeries ℤ) 1 * (P:PowerSeries ℤ),?_⟩
  rw [← mul_assoc,PowerSeries.mul_invOfUnit _ 1 (by rwa [constantCoeff_coe,Units.val_one]),one_mul]

private theorem map_polynomial (P : ℤ[X]) : mapSeries ↑P = (liftC P : Series) := by
  ext n
  rw [mapSeries,PowerSeries.coeff_map,coeff_coe,coeff_coe,liftC,coeff_map]

private theorem normalize_series {R J : ℂ[X]} (hd : D.coeff 0 = 1) (hj : J.coeff 0 = 1)
    (hr : R.coeff 0 ≠ 0) :
    constantCoeff (PowerSeries.C (R.coeff 0) * divide R (liftC D * J)) = 1 := by
  have he := congrArg PowerSeries.constantCoeff (divide_mul hr (liftC D * J))
  rw [map_mul,constantCoeff_coe,Polynomial.coe_mul,map_mul,constantCoeff_coe,
    constantCoeff_coe,liftC,coeff_map,hd,map_one,hj,one_mul] at he
  rw [map_mul,PowerSeries.constantCoeff_C]
  exact he

theorem witness (hu : (liftC Q).mahlerMeasure = 1) (hl : height P Q ≤ L)
    (hd : D.coeff 0 = 1)
    (he : ∀ z : ℂ, ‖z‖ = 1 → ‖(liftC D).eval z‖ = ‖(liftC Q).eval z‖)
    (hf : ↑D * F = ↑P) :
    ∃ G H : Series, constantCoeff H = 1 ∧ mapSeries F * H = G ∧
      ∀ N, ∑ i ∈ range N, (‖PowerSeries.coeff i G‖^2 + ‖PowerSeries.coeff i H‖^2) ≤
        capacity L := by
  obtain ⟨J,R,hj,ht,hr,hc,h₁,h₂⟩ := envelope P hd he
  have hn := norm_ne_zero_iff.mp
    (hc.trans_ne (mahlerMeasure_pos_of_ne_zero ht).ne')
  let scaled (A : ℤ[X]) := PowerSeries.C (R.coeff 0) * divide R (liftC A * J)
  refine ⟨scaled P,scaled D,normalize_series hd hj hn,?_,?_⟩
  · have hh := congrArg mapSeries hf
    rw [map_mul,map_polynomial,map_polynomial] at hh
    simp only [scaled,divide,Polynomial.coe_mul]
    linear_combination PowerSeries.C (R.coeff 0) * (↑R:Series)⁻¹ * (↑J:Series) * hh
  · intro N
    rw [sum_add_distrib,capacity,two_mul]
    have hb := pow_le_pow_left₀ (norm_nonneg _) (hc.le.trans (measure_bound hu hl ht)) 2
    exact add_le_add ((scaled_bound hr hn h₁ N).trans hb) ((scaled_bound hr hn h₂ N).trans hb)

end TruthMines.LogarithmicLehmer
