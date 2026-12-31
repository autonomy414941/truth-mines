/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogShiftWeight
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicExponentialMoments

/-!
# The actual phase sequence and uniform slope floor

With the regulator chosen as β/n the exponential phase is
exactly the polynomially regularized energy used in Fatou's
argument. A fixed sufficiently large logarithmic radius gives
the required slope floor for all large n, uniformly on the
entire unbounded tail.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma subsonicLogPhase_upper {α β ε:ℝ} (hβ:0≤β) (hε:0<ε) (t:ℝ):
    subsonicLogPhase α β ε t≤(α+β)*Real.exp t:=by
  have h:=Real.log_le_sub_one_of_pos (subsonicLog_den_pos (t:=t) hε.le)
  have hp:=mul_le_mul_of_nonneg_left h (div_nonneg hβ hε.le)
  unfold subsonicLogPhase
  have he:β/ε*(1+ε*Real.exp t-1)=β*Real.exp t:=by field_simp [hε.ne'];ring
  rw [he] at hp
  linarith only [hp]

lemma subsonicLogPhase_sequence {α β:ℝ} (hβ:0<β) {n:ℕ} (hn:0<n) (t:ℝ):
    Real.exp (subsonicLogPhase α β (β/(n:ℝ)) t)^2=
      Real.exp (2*α*Real.exp t)*logShiftPolynomial β n (Real.exp t):=by
  have hn':0<(n:ℝ):=Nat.cast_pos.mpr hn
  have hε:0<β/(n:ℝ):=div_pos hβ hn'
  have he:β/(β/(n:ℝ))=(n:ℝ):=by field_simp [hβ.ne',hn'.ne']
  unfold subsonicLogPhase logShiftPolynomial
  have harg:1+β/(n:ℝ)*Real.exp t=1+β*Real.exp t/(n:ℝ):=by ring
  have hp:0<1+β*Real.exp t/(n:ℝ):=by positivity
  rw [he,harg,Real.exp_add,mul_pow]
  have hfirst:Real.exp (α*Real.exp t)^2=Real.exp (2*α*Real.exp t):=by
    rw [←Real.exp_nat_mul];push_cast;congr 1;ring
  have hsecond:Real.exp ((n:ℝ)*Real.log (1+β*Real.exp t/(n:ℝ)))=
      (1+β*Real.exp t/(n:ℝ))^n:=by rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [hfirst,hsecond,←pow_mul,show n*2=2*n by omega]

theorem subsonicLogSlope_sequence_floor {β L:ℝ} (hβ:0<β) (hL:1≤L):
    ∃ T≥0,∀ α≥0,∀ᶠ n:ℕ in atTop,
      0<n ∧ ∀ t≥T,L≤subsonicLogSlope α β (β/(n:ℝ)) t:=by
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  let T:=max 0 (Real.log (2*L/β))
  have he:2*L≤β*Real.exp T:=by
    have h:=Real.exp_le_exp.mpr (le_max_right (0:ℝ) (Real.log (2*L/β)))
    rw [Real.exp_log (by positivity:0<2*L/β)] at h
    exact (div_le_iff₀ hβ).mp h |>.trans_eq (mul_comm _ _)
  obtain ⟨N,hN⟩:=exists_nat_gt (2*L)
  refine ⟨T,le_max_left _ _,fun α hα=>?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn':2*L<(n:ℝ):=hN.trans_le (by exact_mod_cast hn)
  have hn0:0<n:=by exact_mod_cast (show 0<(n:ℝ) by linarith)
  refine ⟨hn0,fun t ht=>?_⟩
  have hnpos:0<(n:ℝ):=Nat.cast_pos.mpr hn0
  have hbt:2*L≤β*Real.exp t:=he.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hβ.le)
  have hε:0≤β/(n:ℝ):=by positivity
  have hden:0<1+(β/(n:ℝ))*Real.exp t:=subsonicLog_den_pos hε
  have hR:L≤β*Real.exp t/(1+(β/(n:ℝ))*Real.exp t):=by
    apply (le_div_iff₀ hden).mpr
    have hhalf:L/(n:ℝ)≤1/2:=(div_le_iff₀ hnpos).2 (by linarith)
    have hh:=mul_le_mul_of_nonneg_right hhalf (show 0≤β*Real.exp t by positivity)
    calc
      _=L+(L/(n:ℝ))*(β*Real.exp t):=by ring
      _≤L+(1/2)*(β*Real.exp t):=add_le_add_right hh _
      _≤_:=by linarith
  unfold subsonicLogSlope
  exact hR.trans (le_add_of_nonneg_left (mul_nonneg hα (Real.exp_pos _).le))

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
