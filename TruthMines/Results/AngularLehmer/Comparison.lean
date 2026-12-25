module

public import TruthMines.Results.AngularLehmer.Filter

/-!
# Recovering a first discrepancy between two sequences of moments
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

/-- The constant term of a moment sequence is zero. The two filtered
sequences coincide up to the logarithmic derivatives of the filters. -/
def Controlled (U A : Series) (m : ℝ) :=
  constantCoeff (U-A) = 0 ∧ ∃ B D, Flat B m ∧ Flat D m ∧
    (B*D)*(U-A) = B*euler D - D*euler B

variable {U A : Series} {m : ℝ} {n N : ℕ}

theorem filtered {B D : Series} (hb : Flat B m) (hd : Flat D m)
    (e : (B*D)*U = B*euler D - D*euler B) (n : ℕ) :
    ‖coeff n ((B*D)*U)‖^2 ≤ 4*m*(n : ℝ)^2 := by
  refine (coeff_sq_le_energy le_rfl _).trans ?_
  rw [e]
  refine (energy_sub ..).trans ?_
  linarith only [(hb.contraction n (euler D)).trans (hd.derivative n),
    (hd.contraction n (euler B)).trans (hb.derivative n)]

theorem Controlled.next (h : Controlled U A m) (hm : m ≤ 1/4) (hn : 0 < n) :
    sample (U-A) n ^ 2 ≤ 16*m + 8*m * mass (Icc 1 (n-1)) (sample (U-A)) := by
  obtain ⟨hz,B,D,hb,hd,e⟩ := h
  have ht := hb.mul hd
  let W := U - A
  let E := mass (Icc 1 (n-1)) (sample W)
  let Y := (B*D - C (constantCoeff (B*D))) * before W n
  have hy : ‖coeff n Y‖ ^ 2 ≤ 2*m*(E*(n:ℝ)^2) := by
    refine (coeff_mul_bound le_rfl _ _).trans ?_
    exact mul_le_mul (ht.tail n) (before_bound hz n) (energy_nonneg _ _)
      ((energy_nonneg _ _).trans (ht.tail n))
  have hl : coeff n W * constantCoeff (B*D) = coeff n ((B*D)*W) - coeff n Y :=
    eq_sub_of_add_eq (leading_term _ _ _).symm
  have hx := norm_sub_le (coeff n ((B*D)*W)) (coeff n Y)
  rw [← hl,norm_mul] at hx
  have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx 2
  rw [mul_pow] at hs
  have hc : ‖coeff n W‖ ^ 2 * (1/2) ≤ ‖coeff n W‖ ^ 2 * ‖constantCoeff (B*D)‖^2 :=
    mul_le_mul_of_nonneg_left (by linarith only [hm,ht.constant]) (sq_nonneg _)
  have f : ‖coeff n ((B*D)*W)‖ ^ 2 ≤ 4*m*(n:ℝ)^2 := filtered hb hd e n
  change sample W n ^ 2 ≤ 16*m + 8*m*E
  rw [sample,norm_div,Complex.norm_natCast,div_pow,div_le_iff₀ (by positivity)]
  linarith only [hc,hs,f,hy,sq_nonneg (‖coeff n ((B*D)*W)‖ - ‖coeff n Y‖)]

theorem sample_sub (U A : Series) (i : ℕ) :
    sample (U-A) i ≤ sample U i + sample A i := by
  unfold sample; rw [map_sub,sub_div]; exact norm_sub_le ..

theorem sample_triangle (U A : Series) (i : ℕ) :
    sample U i ≤ sample A i + sample (U-A) i := by
  unfold sample; rw [map_sub,sub_div,add_comm]
  exact norm_le_norm_sub_add _ _

theorem Controlled.close (h : Controlled U A m) {T : ℝ} {R : ℕ}
    (scale : Scale R T) (hm : 0 ≤ m) (tiny : 20000 * m * level R ^ 4 * T ≤ 1)
    (hU : mass (Icc 1 (N-1)) (sample U) ≤ 4 * level R ^ 2 * T)
    (hA : mass (Icc 1 N) (sample A) ≤ T) (hn : n ∈ Icc 1 N) :
    sample U n ≤ sample A n + 1 / (10 * level R) := by
  have hl := level_one scale.pos
  have ht := scale.base
  have pos := zero_lt_one.trans_le hl
  have hb : 1 ≤ level R ^ 2 * T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) ht
  have small : m ≤ 1/4 := by
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl (n := 4)) ht
    linarith only [tiny,mul_le_mul_of_nonneg_left hu hm,hm]
  have u := (mass_mono (Icc_subset_Icc_right
    (Nat.sub_le_sub_right (mem_Icc.mp hn).2 1)) (sample U)).trans hU
  have a := (mass_mono (Icc_subset_Icc_right
    ((Nat.sub_le n 1).trans (mem_Icc.mp hn).2)) (sample A)).trans hA
  have bound : mass (Icc 1 (n-1)) (sample (U-A)) ≤ 10 * level R ^ 2 * T := by
    have hu := combine (s := Icc 1 (n-1)) (fun i _ => sample_nonneg (U-A) i)
      (fun i _ => sample_sub U A i)
    linarith only [hu,u,a,mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n := 2)) (zero_le_one.trans ht)]
  have he : sample (U-A) n ^ 2 ≤ 100 * m * level R ^ 2 * T := by
    linarith only [h.next small (mem_Icc.mp hn).1,mul_le_mul_of_nonneg_left bound hm,
      mul_le_mul_of_nonneg_left hb hm,hm]
  refine (sample_triangle U A n).trans (add_le_add_right ?_ _)
  apply (sq_le_sq₀ (sample_nonneg _ _) (by positivity)).mp
  refine he.trans ?_
  field_simp
  linarith only [tiny]

end TruthMines.Results.AngularLehmer
