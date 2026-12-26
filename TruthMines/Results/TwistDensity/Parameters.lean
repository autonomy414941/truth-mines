module

public import TruthMines.Results.TwistDensity.Cost
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Cutoffs and slack in the two balances -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open HybridDensity

def target (d : ℕ) (σ p ε : ℝ) :=
  max (d : ℝ) (4 * p / (3 - 2 * σ)) * (1 - σ) + ε

structure Plan (d : ℕ) (σ p ε : ℝ) where
  D : ℝ
  δ : ℝ
  z : ℝ
  steps : ℕ
  lower : 1 / 2 < σ
  upper : σ ≤ 3 / 4
  large : 1 ≤ D
  loss : 0 < δ
  small : 0 < z
  fits : z ≤ D
  cover : D / 2 ≤ z * (2 : ℝ) ^ steps
  sieve : p ≤ D / 2 * (2 * σ - 1) + D * (2 - 2 * σ)
  budget : δ + D * (2 - 2 * σ + 5 * δ) ≤ target d σ p ε
  translate : D * (2 - 2 * σ + 5 * δ) ≤ 2 * (d : ℝ)
  saving : D * (1 - 2 * σ) + reflectPower d σ ≤ -(5 * z)

variable {d : ℕ} {σ p ε T V : ℝ}

theorem plan_exists (hd : 2 ≤ d) (hs : 1/2 < σ) (hs' : σ ≤ 3/4) (hp : p ≤ 2)
    (he : 0 < ε) : Nonempty (Plan d σ p ε) := by
  let m := max (d : ℝ) (4 * p / (3 - 2 * σ))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : (d : ℝ) ≤ m := le_max_left _ _
  have hr : 0 < 3 - 2 * σ := by linarith
  have hm' : m ≤ 8 / 3 * d := by
    refine max_le (by linarith) ((div_le_iff₀ hr).mpr ?_)
    nlinarith
  let η := min (1 / 4) (ε / 2)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ ε / 2 := min_le_right _ _
  let D := m / 2 + η
  have hD : 1 ≤ D := by unfold D; linarith
  have hD' : D ≤ 3 / 2 * d := by unfold D; linarith
  let δ := min (1 / 20) (ε / 2 / (1 + 5 * D))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ1 : δ ≤ 1 / 20 := min_le_left _ _
  have hδ2 : δ * (1 + 5 * D) ≤ ε / 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let z := η * (2 * σ - 1) / 5
  have hz : 0 < z := div_pos (mul_pos hη (by linarith)) (by norm_num)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (D / 2 / z) (by norm_num : (1:ℝ) < 2)
  refine ⟨D,δ,z,k,hs,hs',hD,hδ,hz,?_,?_,?_,?_,?_,?_⟩
  · unfold z
    nlinarith
  · rw [mul_comm z]
    exact ((div_lt_iff₀ hz).mp hk).le
  · have h := (div_le_iff₀ hr).mp (show 4 * p / (3 - 2 * σ) ≤ m from le_max_right _ _)
    unfold D
    nlinarith
  · have ha : η * (2 - 2 * σ) ≤ ε / 2 := by nlinarith
    change _ ≤ m * (1 - σ) + ε
    unfold D at *
    linarith
  · nlinarith
  · have hd0 : (d : ℝ) / 2 + η ≤ D := by unfold D; linarith
    unfold z reflectPower
    nlinarith

namespace Plan

variable (P : Plan d σ p ε)

theorem lengths (ht : 1 ≤ T) :
    1 ≤ T ^ P.z ∧ T ^ P.z ≤ T ^ P.D ∧
    T ^ (P.D / 2) ≤ (T ^ P.z) ^ (2 ^ P.steps : ℕ) := by
  refine ⟨Real.one_le_rpow ht P.small.le,Real.rpow_le_rpow_of_exponent_le ht P.fits,?_⟩
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ T)]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le ht P.cover

theorem balance {B : Box} (ht : 1 ≤ T) (hv : 1 ≤ V) (hp : B.L * B.H ≤ T ^ p) :
    Balance B σ (T ^ (P.D / 2)) ((T * V) ^ P.D) ∧
    (T ^ (P.D / 2)) ^ 2 ≤ (T * V) ^ P.D := by
  have ht0 : 0 < T := by linarith
  have hd := P.large
  have ht' : T ≤ T * V := le_mul_of_one_le_right ht0.le hv
  have hY := Real.rpow_le_rpow ht0.le ht' (by linarith : 0 ≤ P.D)
  have hs := P.upper
  refine ⟨⟨P.lower,by linarith,Real.one_le_rpow ht (by linarith),
    (Real.rpow_le_rpow_of_exponent_le ht (by linarith : P.D / 2 ≤ P.D)).trans hY,?_⟩,?_⟩
  · refine hp.trans ((Real.rpow_le_rpow_of_exponent_le ht P.sieve).trans ?_)
    rw [Real.rpow_add ht0, Real.rpow_mul ht0.le, Real.rpow_mul ht0.le P.D]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hY (by linarith))
      (by positivity)
  · rw [sq, ← Real.rpow_add ht0, add_halves]
    exact hY

theorem price (ht : 1 ≤ T) (hv : 1 ≤ V) :
    T ^ P.δ * ((T * V) ^ P.D) ^ (2 - 2 * σ + 5 * P.δ) ≤
      T ^ target d σ p ε * V ^ (2 * d) := by
  have ht0 : 0 < T := by linarith
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow ht0.le (by positivity),
    ← mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_natCast V (2 * d)]
  push_cast
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht P.budget)
    (Real.rpow_le_rpow_of_exponent_le hv P.translate) (by positivity) (by positivity)

theorem contract (ht : 1 ≤ T) (hv : 1 ≤ V) :
    ((T * V) ^ P.D) ^ (1 - 2 * σ) * (T * V) ^ reflectPower d σ ≤ T ^ (-(5 * P.z)) := by
  have htv : T ≤ T * V := le_mul_of_one_le_right (by linarith) hv
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  refine (Real.rpow_le_rpow_of_exponent_le (ht.trans htv) P.saving).trans ?_
  exact Real.rpow_le_rpow_of_nonpos (by linarith) htv (by linarith [P.small])

end Plan
end TruthMines.Results.TwistDensity
