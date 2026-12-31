/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLogShiftWeight
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Removing the logarithmic regularization

The sequence `ε = β/n` turns the regularized exponential into
an actual polynomial times an exponential. The initial polynomial
moments and the strictly positive exponential margin at every
subsequent stage justify removing a cutoff. Fatou's lemma gives
the next exponential weight, uniformly in its exponent, and the
limit of arbitrarily large exponents implies vanishing outside
the fixed cutoff radius.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

def logShiftPolynomial (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1+β*x/(n:ℝ))^(2*n)

lemma logShiftPolynomial_tendsto (β x : ℝ) :
    Tendsto (fun n:ℕ=>logShiftPolynomial β n x) atTop (𝓝 (Real.exp (2*β*x))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (β*x)).pow 2
  convert h using 1
  · funext n
    unfold logShiftPolynomial
    rw [show 2*n=n*2 by omega,pow_mul]
  · rw [← Real.exp_nat_mul]
    push_cast
    ring_nf

lemma logShiftPolynomial_le_power {β x : ℝ} (hβ : 0≤β) (hx : 0≤x) (n:ℕ) :
    logShiftPolynomial β n x ≤ (1+β)^(2*n)*(1+x)^(2*n) := by
  have hbase : 0≤1+β*x/(n:ℝ) := by positivity
  have h : 1+β*x/(n:ℝ)≤(1+β)*(1+x) := by
    cases n with
    | zero => simp; nlinarith [mul_nonneg hβ hx]
    | succ n =>
      have hd : 1≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hq := div_le_self (mul_nonneg hβ hx) hd
      nlinarith [mul_nonneg hβ hx]
  unfold logShiftPolynomial
  exact (pow_le_pow_left₀ hbase h _).trans_eq (mul_pow _ _ _)

/-- A polynomial factor on a nonnegative radius is controlled by
any strictly positive exponential margin, with a finite explicit
constant independent of the radius. -/
lemma shifted_power_le_exp (N : ℕ) {c : ℝ} (hc : 0<c) :
    ∃ C>0, ∀ x≥0, (1+x)^N≤C*Real.exp (c*x) := by
  let C := ((N.factorial:ℝ)/c^N)*Real.exp c
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x hx
  have h := Real.pow_div_factorial_le_exp (c*(1+x)) (show 0≤c*(1+x) by positivity) N
  have hh : (c*(1+x))^N ≤ (N.factorial:ℝ)*Real.exp (c*(1+x)) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0<(N.factorial:ℝ))).mp h
  rw [mul_pow] at hh
  apply (mul_le_mul_iff_right₀ (pow_pos hc N)).mp
  calc
    c^N*(1+x)^N ≤ (N.factorial:ℝ)*Real.exp (c*(1+x)) := hh
    _=c^N*(C*Real.exp (c*x)) := by
      unfold C
      rw [show c*(1+x)=c+c*x by ring,Real.exp_add]
      field_simp [hc.ne']

section Measure

variable {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (x : M→ℝ) (G : M→ℝ≥0∞)

def logShiftEnergy (α β : ℝ) (n : ℕ) (p : M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2*α*x p)*logShiftPolynomial β n (x p))*G p

def exponentialEnergy (α : ℝ) (p : M) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2*α*x p))*G p

lemma logShiftEnergy_measurable (hx : Measurable x) (hG : Measurable G) (α β : ℝ) (n:ℕ) :
    Measurable (logShiftEnergy x G α β n) :=
  (ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hx)).mul
      (((measurable_const.add ((measurable_const.mul hx).div_const _))).pow_const _))).mul hG

lemma logShiftEnergy_poly_finite {β:ℝ} (hx : ∀ p, 0≤x p) (hβ : 0≤β) (hmx : Measurable x)
    (hG : Measurable G)
    (hpoly : ∀ n : ℕ, ∫⁻ p, ENNReal.ofReal ((1+x p)^n)*G p ∂μ <∞)
    (n:ℕ) :
    ∫⁻ p, logShiftEnergy x G 0 β n p ∂μ <∞ := by
  let K:=ENNReal.ofReal ((1+β)^(2*n))
  have h : (fun p=>logShiftEnergy x G 0 β n p)≤
      fun p=>K*(ENNReal.ofReal ((1+x p)^(2*n))*G p) := by
    intro p
    unfold logShiftEnergy K
    simp only [mul_zero,zero_mul,Real.exp_zero,one_mul]
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (logShiftPolynomial_le_power hβ (hx p) n)) (by positivity)
  have hm : Measurable (fun p=>ENNReal.ofReal ((1+x p)^(2*n))*G p) :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add hmx).pow_const _)).mul hG
  refine lt_of_le_of_lt (lintegral_mono h) ?_
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hpoly _)

lemma logShiftEnergy_exp_finite {β:ℝ} (hx : ∀ p, 0≤x p) (hβ : 0≤β) (hmx : Measurable x)
    (hG : Measurable G) {α ell : ℝ} (hαell : α<ell)
    (hfin : ∫⁻ p, exponentialEnergy x G ell p ∂μ <∞) (n:ℕ) :
    ∫⁻ p, logShiftEnergy x G α β n p ∂μ <∞ := by
  obtain ⟨C,hC,hC'⟩:=shifted_power_le_exp (2*n) (show 0<2*(ell-α) by linarith)
  let K := (1+β)^(2*n)*C
  have hK : 0≤K := by unfold K; positivity
  have h (p : M) : Real.exp (2*α*x p)*logShiftPolynomial β n (x p)≤
      K*Real.exp (2*ell*x p) := by
    calc
      _≤Real.exp (2*α*x p)*((1+β)^(2*n)*(1+x p)^(2*n)) :=
        mul_le_mul_of_nonneg_left (logShiftPolynomial_le_power hβ (hx p) n) (Real.exp_pos _).le
      _≤Real.exp (2*α*x p)*((1+β)^(2*n)*(C*Real.exp (2*(ell-α)*x p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC' _ (hx p)) (by positivity))
          (Real.exp_pos _).le
      _=K*Real.exp (2*ell*x p) := by
        unfold K
        rw [show 2*ell*x p=2*α*x p+2*(ell-α)*x p by ring,Real.exp_add]
        ring
  have hm : Measurable (exponentialEnergy x G ell) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul hmx))).mul hG
  have hmono : logShiftEnergy x G α β n≤fun p=>ENNReal.ofReal K*exponentialEnergy x G ell p := by
    intro p
    change ENNReal.ofReal (Real.exp (2*α*x p)*logShiftPolynomial β n (x p))*G p ≤
      ENNReal.ofReal K*(ENNReal.ofReal (Real.exp (2*ell*x p))*G p)
    rw [←mul_assoc,←ENNReal.ofReal_mul hK]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (h p)) (by positivity)
  refine lt_of_le_of_lt (lintegral_mono hmono) ?_
  rw [lintegral_const_mul _ hm]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- Fatou gives the full exponential moment from the regularized
moments, with no exchange of the limits in cutoff and regularizer. -/
lemma logShiftEnergy_Fatou (hmx : Measurable x) (hG : Measurable G)
    (α β : ℝ) {B : ℝ≥0∞}
    (hB : ∀ᶠ n:ℕ in atTop, ∫⁻ p, logShiftEnergy x G α β n p ∂μ≤B) :
    ∫⁻ p, exponentialEnergy x G (α+β) p ∂μ ≤B := by
  have hmeas := logShiftEnergy_measurable x G hmx hG α β
  have hlim (p:M) : Tendsto (fun n:ℕ=>logShiftEnergy x G α β n p) atTop
      (𝓝 (exponentialEnergy x G (α+β) p)) := by
    have ht := (tendsto_const_nhds (x:=Real.exp (2*α*x p))).mul
      (logShiftPolynomial_tendsto β (x p))
    have ht' := (ENNReal.continuous_ofReal.tendsto _).comp ht
    have hpos : ENNReal.ofReal (Real.exp (2*α*x p)*Real.exp (2*β*x p))≠0 := by positivity
    have hmul := ENNReal.Tendsto.mul_const (b:=G p) ht' (Or.inl hpos)
    have he : Real.exp (2*α*x p)*Real.exp (2*β*x p)=Real.exp (2*(α+β)*x p) := by
      rw [←Real.exp_add]; congr 1; ring
    rw [he] at hmul
    exact hmul
  calc
    _ = ∫⁻ p, liminf (fun n:ℕ=>logShiftEnergy x G α β n p) atTop ∂μ :=
      lintegral_congr fun p=>(hlim p).liminf_eq.symm
    _ ≤ liminf (fun n:ℕ=>∫⁻ p,logShiftEnergy x G α β n p ∂μ) atTop :=
      lintegral_liminf_le hmeas
    _ ≤ B := liminf_le_of_frequently_le' hB.frequently

/-- Exponential bootstrap with the half-step from the logarithmic
weight proof. The actual cutoff estimate will supply `hest`;
its hypothesis is finiteness of the regularized energy, never the
conclusion that the field vanishes. -/
theorem subsonic_exponential_moments (hx : ∀ p,0≤x p) (hmx : Measurable x)
    (hG : Measurable G) {β R C : ℝ} (hβ : 0<β)
    (hpoly : ∀ n : ℕ, ∫⁻ p, ENNReal.ofReal ((1+x p)^n)*G p ∂μ<∞)
    (hest : ∀ α≥0, ∀ᶠ n:ℕ in atTop,
      (∫⁻ p, logShiftEnergy x G α β n p ∂μ)<∞ →
      (∫⁻ p, logShiftEnergy x G α β n p ∂μ)≤
        ENNReal.ofReal (C*Real.exp (2*(α+β)*R))) :
    ∀ j:ℕ, let ell := β+(j:ℝ)*β/2
      (∫⁻ p, exponentialEnergy x G ell p ∂μ)≤
        ENNReal.ofReal (C*Real.exp (2*ell*R)) := by
  intro j
  induction j with
  | zero =>
    have h := logShiftEnergy_Fatou μ x G hmx hG 0 β (by
      filter_upwards [hest 0 le_rfl] with n hn
      exact hn (logShiftEnergy_poly_finite μ x G hx hβ.le hmx hG hpoly n))
    simpa using h
  | succ j ih =>
    let ell := β+(j:ℝ)*β/2
    let α := ell-β/2
    have hα : 0≤α := by
      unfold α ell
      nlinarith [mul_nonneg (Nat.cast_nonneg j) hβ.le]
    have hαell : α<ell := by unfold α; linarith
    have hfin : (∫⁻ p, exponentialEnergy x G ell p ∂μ)<∞ :=
      lt_of_le_of_lt ih ENNReal.ofReal_lt_top
    have h := logShiftEnergy_Fatou μ x G hmx hG α β (by
      filter_upwards [hest α hα] with n hn
      exact hn (logShiftEnergy_exp_finite μ x G hx hβ.le hmx hG hαell hfin n))
    have heq : α+β=β+((j+1:ℕ):ℝ)*β/2 := by unfold α ell; push_cast; ring
    rw [heq] at h
    exact h

/-- Arbitrarily high exponential weights with one fixed boundary
radius force the nonnegative density to vanish almost everywhere
outside that radius. -/
theorem subsonic_exponential_vanishes (hmx : Measurable x) (hG : Measurable G)
    {β R C : ℝ} (hβ : 0<β) (hC : 0≤C)
    (h : ∀ j:ℕ, let ell:=β+(j:ℝ)*β/2
      (∫⁻ p, exponentialEnergy x G ell p ∂μ)≤ENNReal.ofReal (C*Real.exp (2*ell*R))) :
    ∀ᵐ p∂μ, R<x p→G p=0 := by
  let ell := fun j:ℕ=>β+(j:ℝ)*β/2
  have hellpos (j:ℕ) : 0<ell j := by unfold ell; positivity
  have hell : Tendsto ell atTop atTop := by
    unfold ell
    exact tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop.atTop_mul_const hβ).atTop_div_const
      (by norm_num : (0:ℝ)<2))
  have hb (δ : ℝ) (hδ : 0<δ) : ∀ᵐ p∂μ, R+δ≤x p→G p=0 := by
    let U := {p:M|R+δ≤x p}
    have hU : MeasurableSet U := measurableSet_le measurable_const hmx
    have ht (j:ℕ) : (∫⁻ p in U,G p ∂μ)≤ENNReal.ofReal (C*Real.exp (-2*ell j*δ)) := by
      let K := ENNReal.ofReal (Real.exp (-2*ell j*(R+δ)))
      have hp (p:M) (hp:p∈U) : G p ≤ K*exponentialEnergy x G (ell j) p := by
        have hp' : R+δ≤x p := hp
        unfold K exponentialEnergy
        rw [←mul_assoc,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
        have hh0:0≤ell j*(x p-(R+δ)) := mul_nonneg (hellpos j).le (sub_nonneg.mpr hp')
        have ht : (1:ℝ)≤Real.exp (-2*ell j*(R+δ)+2*ell j*x p) :=
          Real.one_le_exp (by nlinarith only [hh0])
        have hh := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ht) (show 0≤G p by positivity)
        simpa using hh
      have hmono : (∫⁻ p in U,G p ∂μ)≤∫⁻ p in U,K*exponentialEnergy x G (ell j) p ∂μ :=
        lintegral_mono_ae (ae_restrict_mem (μ:=μ) hU |>.mono fun p hp' => hp p hp')
      have hm : Measurable (exponentialEnergy x G (ell j)) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul hmx))).mul hG
      calc
        _ ≤ ∫⁻ p in U,K*exponentialEnergy x G (ell j) p ∂μ := hmono
        _ = K*(∫⁻ p in U,exponentialEnergy x G (ell j) p ∂μ) := lintegral_const_mul _ hm
        _ ≤ K*(∫⁻ p,exponentialEnergy x G (ell j) p ∂μ) :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) (by positivity)
        _ ≤ K*ENNReal.ofReal (C*Real.exp (2*ell j*R)) := mul_le_mul_of_nonneg_left (h j) (by positivity)
        _ = _ := by
          unfold K
          rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          rw [show Real.exp (-2*ell j*(R+δ))*(C*Real.exp (2*ell j*R))=
            C*(Real.exp (-2*ell j*(R+δ))*Real.exp (2*ell j*R)) by ring,←Real.exp_add]
          congr 2
          ring
    have hlim : Tendsto (fun j:ℕ=>ENNReal.ofReal (C*Real.exp (-2*ell j*δ))) atTop (𝓝 0) := by
      have hdec : Tendsto (fun j=>2*δ*ell j) atTop atTop :=
        hell.const_mul_atTop (by positivity)
      have hexp:=Real.tendsto_exp_neg_atTop_nhds_zero.comp hdec
      have hh: Tendsto (fun j=>C*Real.exp (-2*ell j*δ)) atTop (𝓝 (C*0)) := by
        apply (hexp.const_mul C).congr
        intro j
        change C*Real.exp (-(2*δ*ell j))=C*Real.exp (-2*ell j*δ)
        rw [show -(2*δ*ell j)=-2*ell j*δ by ring]
      simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto _).comp hh
    have hz : (∫⁻ p in U,G p ∂μ)=0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim ht) bot_le
    have hzero := (lintegral_eq_zero_iff hG).mp hz
    exact (ae_restrict_iff' hU).mp hzero
  have hb' : ∀ᵐ p∂μ, ∀ n:ℕ, R+1/((n:ℝ)+1)≤x p→G p=0 :=
    ae_all_iff.2 fun n=>hb _ (by positivity)
  filter_upwards [hb'] with p hp hxp
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt (sub_pos.mpr hxp)
  exact hp n (by linarith)


end Measure
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

