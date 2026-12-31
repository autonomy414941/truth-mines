module
public import TruthMines.Results.JointParityBarrier.SourceBits
public import TruthMines.Results.JointParityBarrier.PairCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Split the computational basis into pairs, indexed by the endpoint with its X tag clear. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

variable {n : ℕ}

public theorem paired_size (t : Label n) (v : Wire n → ℂ) :
    sizeSq v = ∑ r, ∑ d : Bool, (‖v (r,d,false)‖^2 + ‖v (toggle t r,d,true)‖^2) := by
  have h := toggle_sum t (fun u => ∑ d : Bool, ‖v (u,d,true)‖^2)
  simp only [sizeSq, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] at h ⊢
  linarith only [h]

@[expose] public def twoSites (s t r : Label n) (x y : ℂ) (i : Wire n) : ℂ :=
  if i = endpoint₀ s r then x else if i = endpoint₁ s t r then y else 0

private theorem sparse (s t r : Label n) (x y : ℂ)
    (f : Label n → Bool → ℂ → ℂ → ℝ) (hz : ∀ u d, f u d 0 0 = 0) :
    ∑ u, ∑ d : Bool, f u d (twoSites s t r x y (u,d,false))
        (twoSites s t r x y (toggle t u,d,true)) = f r (tag s r) x y := by
  rw [sum_eq_single r]
  · rw [sum_eq_single (tag s r)]
    · simp [twoSites, endpoint₀, endpoint₁]
    · intro d _ hd
      simp [twoSites, endpoint₀, endpoint₁, hd, hz]
    · simp
  · intro u _ hu
    have htu : toggle t u ≠ toggle t r := (toggle_inj t).ne hu
    simp [twoSites, endpoint₀, endpoint₁, hu, htu, hz]
  · simp

public theorem two_size (s t r : Label n) (x y : ℂ) :
    sizeSq (twoSites s t r x y) = ‖x‖^2 + ‖y‖^2 := by
  rw [paired_size t]
  exact sparse s t r x y (fun _ _ a b => ‖a‖^2 + ‖b‖^2) (by simp)

public theorem two_cost (s t r : Label n) (x y : ℂ) :
    sourceCost s t (twoSites s t r x y) = pairCost 1 (bit s t) x y := by
  have he := sparse s t r x y
    (fun u d => pairCost (signZ s u d) (signZ s (toggle t u) d))
    (by simp [pairCost])
  rw [sign_toggle s t r, sign_tag, mul_one] at he
  exact he

public theorem ideal_two (s t r : Label n) : idealVector s t r =
    twoSites s t r (↑(Real.sqrt 2 / 2)) (↑(Real.sqrt 2 / 2)) := by
  funext i
  by_cases h : i = endpoint₀ s r <;> simp [idealVector, twoSites, h]

end
end TruthMines.Results.JointParityBarrier
