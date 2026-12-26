module

public import TruthMines.Results.HybridDensity.Growth

/-! # Simultaneous margins for the short inverse, long polynomial and left line -/

@[expose] public section

namespace TruthMines.Results.HybridDensity.LogFree

structure Parameters (d k : ℕ) (a D ξ : ℝ) : Prop where
  apos : 0 < a
  asmall : a ≤ 1
  ale : a ≤ D
  xpos : 0 < ξ
  xsmall : ξ ≤ 1/4
  smooth : 2*d+2 ≤ k
  large : 6 ≤ k
  saving : D * (3*ξ/2 - 1) + (power d ξ + 4*a) ≤ -a

variable {d k : ℕ} {a D ξ ε T : ℝ}

theorem choose_parameters (hd : 1 ≤ d) (hε : 0 < ε) :
    ∃ (k : ℕ) (a D ξ : ℝ), Parameters d k a D ξ ∧ 2*(D+a)+a ≤ (d:ℝ)+ε := by
  let η : ℝ := min (1/64) (ε/20)
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1/64 := min_le_left _ _
  have h2 : η ≤ ε/20 := min_le_right _ _
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  let ξ := η / (100 * ((d:ℝ)+1))
  let D := (d:ℝ)/2 + 8*η
  have hξ : 0 < ξ := by unfold ξ; positivity
  have he : ξ * (100 * ((d:ℝ)+1)) = η := div_mul_cancel₀ _ (by positivity)
  have hξ' : ξ ≤ 1/4 := by nlinarith
  have hD : D ≤ d := by unfold D; linarith
  have hsave : D * (3*ξ/2-1) + (power d ξ + 4*(η/8)) ≤ -(η/8) := by
    have h := mul_le_mul_of_nonneg_right hD hξ.le
    unfold D power at *
    nlinarith
  refine ⟨3*d+5,η/8,D,ξ,⟨by positivity,by linarith,by unfold D; linarith,hξ,hξ',
    by omega,by omega,hsave⟩,?_⟩
  unfold D
  linarith

theorem Parameters.error_power (p : Parameters d k a D ξ) (hT : 2 ≤ T)
    {Y u : ℝ} (hY : T^D ≤ Y) (hu : 1-ξ/2 ≤ u) :
    Y^(ξ-u) * T^(power d ξ + 4*a) ≤ T^(-a) := by
  have ht : 0 < T := by linarith
  have h1 : 1 ≤ T := by linarith
  have hd := p.apos.trans_le p.ale
  have hy : 1 ≤ T^D := Real.one_le_rpow h1 hd.le
  have hx := p.xsmall
  have hr : Y^(ξ-u) ≤ (T^D)^(3*ξ/2-1) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hY (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith))
  refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  rw [← Real.rpow_mul ht.le,← Real.rpow_add ht]
  exact Real.rpow_le_rpow_of_exponent_le h1 p.saving

end TruthMines.Results.HybridDensity.LogFree
