import TruthMines.FanSubfieldObstruction.NrcConjugateSecants
import TruthMines.FanSubfieldObstruction.NrcSecantReciprocal

/-! # The reciprocal height classes on conjugate secants -/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset

variable {K : Type*} [Field K]

private def qmoment (l c : F9) (b : Bool) (j : Fin 3) : F9 :=
  ∑ i : Fin 9, node i ^ j.val * quadraticDirection l c b i.castSucc

private def leading (l c : F9) : F9 :=
  qmoment l c true 0 * qmoment l c true 2 - (qmoment l c true 1)^2

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem moment_factors : ∀ l c : F9, (∀ x : F9, x^2 + l*x + c ≠ 0) →
    qmoment l c false 0 * qmoment l c false 2 - (qmoment l c false 1)^2 = c * leading l c ∧
    qmoment l c false 0 * qmoment l c true 2 + qmoment l c true 0 * qmoment l c false 2 -
      2*qmoment l c false 1*qmoment l c true 1 = -l * leading l c ∧ leading l c ≠ 0 := by
  decide +kernel

private theorem evaluated (φ : F9 →+* K) (l c : F9) (t : K) (j : Fin 3) :
    moment φ j.val (quadraticHeight φ l c t) =
      φ (qmoment l c false j) + t*φ (qmoment l c true j) := by
  simp only [moment,quadraticHeight,qmoment,mul_add,sum_add_distrib,map_sum,map_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The first Hankel minor of the height cuts out its two reciprocal classes,
even after allowing coordinate shifts and arbitrary nonzero rescaling. -/
theorem quadratic_reciprocal_iff (φ : F9 →+* K) (l c : F9)
    (hq : ∀ x : F9, x^2 + l*x + c ≠ 0) (t : K) (ht : ∀ x, t ≠ φ x) :
    ReciprocalClass φ (quadraticHeight φ l c t) ↔ t^2 - φ l*t + φ c = 0 := by
  constructor
  · intro hr
    obtain ⟨e0,e1,hn⟩ := moment_factors l c hq
    have a0 := congrArg φ e0
    have a1 := congrArg φ e1
    have a2 := congrArg φ (show qmoment l c true 0 * qmoment l c true 2 -
      (qmoment l c true 1)^2 = leading l c from rfl)
    simp only [map_sub,map_pow,map_mul,map_neg,map_ofNat,map_add] at a0 a1 a2
    have hm := reciprocal_moment_det φ hr
    have h0 := evaluated φ l c t 0
    have h1 := evaluated φ l c t 1
    have h2 := evaluated φ l c t 2
    change moment φ 0 _ = _ at h0
    change moment φ 1 _ = _ at h1
    change moment φ 2 _ = _ at h2
    rw [h0,h1,h2] at hm
    have e : φ (leading l c) * (t^2 - φ l*t + φ c) = 0 := by
      linear_combination hm - a0 - t*a1 - t^2*a2
    exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero φ).mpr hn)
  · intro hp
    let s := t - φ l
    have hs (x : F9) : s ≠ φ x := by
      intro e
      apply ht (x+l)
      rw [map_add]
      dsimp only [s] at e
      linear_combination e
    refine ⟨s,hs,1,one_ne_zero,0,fun i => ?_⟩
    change quadraticHeight φ l c t i = (∑ j, (0 : K) * φ (base i j)) + _
    by_cases hi : i.val < 9
    · let x := node ⟨i.val,hi⟩
      have hden := (map_ne_zero φ).mpr (hq x)
      simp only [map_add,map_mul,map_pow] at hden
      simp only [quadraticHeight,quadraticDirection,hi,↓reduceDIte,Bool.false_eq_true,↓reduceIte,
        map_div₀,map_add,map_pow,map_mul,map_one,zero_mul,sum_const_zero,zero_add,one_mul]
      change φ x/(φ x^2 + φ l*φ x + φ c) + t*(1/(φ x^2 + φ l*φ x + φ c)) = (φ x-s)⁻¹
      calc
        _ = (φ x+t)/(φ x^2 + φ l*φ x + φ c) := by ring
        _ = (φ x-s)⁻¹ := by
          rw [← one_div,div_eq_div_iff hden (sub_ne_zero.mpr (hs x).symm)]
          dsimp only [s]
          linear_combination -hp
    · simp [quadraticHeight,quadraticDirection,hi]

end TruthMines.FanSubfieldObstruction.NrcSecant
