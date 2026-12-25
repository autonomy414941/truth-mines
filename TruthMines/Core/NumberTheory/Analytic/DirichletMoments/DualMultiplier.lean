module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.UniformTruncation

/-!
# The dual multiplier in the central logarithmic strip

Conjugation first places both archimedean factors at the same ordinate.
The uniform gamma-ratio theorem then incurs no exponential cost in the
height, and the conductor power is bounded in the logarithmic strip.
-/

@[expose] public section

open Complex ComplexConjugate

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

open DirichletAFE DirichletCharacter

/-- The multiplier in the true primitive functional equation is bounded
uniformly on each central logarithmic strip over a bounded height range. -/
theorem exists_dualMultiplier_bound (B : ℝ) (hB : 0<B) :
    ∃ D : ℝ, 0<D ∧ ∀ {q U : ℕ} [NeZero q], 0<U → ∀ (χ:DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (σ t:ℝ),1/4≤σ → σ≤3/4 →
      |σ-1/2|≤B/(1+Real.log ((2*q*U:ℕ):ℝ)) → |t|≤U →
      ‖dualMultiplier χ ((σ:ℂ)+(t:ℂ)*I)‖≤D := by
  obtain ⟨A,C,hA,hC,hratio⟩ := gammaFactor_ratio (a:=1/4) (b:=3/4) (by norm_num) (by norm_num)
  refine ⟨A*Real.exp B,by positivity,?_⟩
  intro q U _ hU χ hχ σ t hσ hσ' hstrip ht
  let s : ℂ := (σ:ℂ)+(t:ℂ)*I
  let z : ℂ := ((1-σ:ℝ):ℂ)+(t:ℂ)*I
  let X : ℝ := (q:ℝ)*(1+|t|)
  let N : ℕ := 2*q*U
  have hs0 : 0<s.re := by simp [s]; linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hN : 0<N := Nat.mul_pos (Nat.mul_pos (by norm_num) (NeZero.pos q)) hU
  have hz : 1-s=conj z := by
    apply Complex.ext <;> simp [s,z]
  have hg : ‖gammaFactor χ⁻¹ (1-s)/gammaFactor χ s‖=
      ‖gammaFactor χ z/gammaFactor χ s‖ := by
    rw [gammaFactor_inv,hz,gammaFactor_conj,norm_div,norm_conj,← norm_div]
  have hr := hratio χ s z (by simpa [s] using hσ) (by simpa [s] using hσ')
    (by simp [z]; linarith) (by simp [z]; linarith)
  have hreal : (z.re-s.re)/2=1/2-σ := by simp [s,z]; ring
  rw [hreal,show z.im-s.im=0 by simp [s,z],abs_zero,mul_zero,Real.exp_zero,mul_one,
    show s.im=t by simp [s]] at hr
  have hX1 : 1≤X := by
    unfold X
    have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
    nlinarith [abs_nonneg t,mul_nonneg hq0.le (abs_nonneg t)]
  have hXN : X≤N := by
    unfold X N
    push_cast
    have hU1 : (1:ℝ)≤U := by exact_mod_cast hU
    nlinarith [mul_nonneg hq0.le (show 0≤(U:ℝ)-|t| by linarith),
      mul_nonneg hq0.le (show 0≤(U:ℝ)-1 by linarith)]
  have hL : 0<1+Real.log N := by
    have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.log_nonneg hN1]
  have hp : 1/2-σ≤B/(1+Real.log N) := by
    have h := (abs_le.mp hstrip).1
    change -(B/(1+Real.log N))≤σ-1/2 at h
    linarith
  have hXpow : X^(1/2-σ)≤Real.exp B := by
    rw [Real.rpow_def_of_pos (by linarith : 0<X),Real.exp_le_exp]
    calc Real.log X*(1/2-σ) ≤ Real.log X*(B/(1+Real.log N)) :=
          mul_le_mul_of_nonneg_left hp (Real.log_nonneg hX1)
      _ ≤ (1+Real.log N)*(B/(1+Real.log N)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.log_le_log (by linarith : 0<X) hXN]) (by positivity)
      _ = _ := by field_simp
  change ‖dualMultiplier χ s‖≤_
  rw [dualMultiplier_explicit χ hs0]
  rw [show (rootNumber χ*(q:ℂ)^(1/2-s)*gammaFactor χ⁻¹ (1-s)/gammaFactor χ s) =
      rootNumber χ*(q:ℂ)^(1/2-s)*(gammaFactor χ⁻¹ (1-s)/gammaFactor χ s) by ring]
  rw [norm_mul,norm_mul,norm_rootNumber χ hχ,one_mul,hg,← ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos hq0,show (1/2-s:ℂ).re=1/2-σ by norm_num [s,sub_re]]
  calc _ ≤ (q:ℝ)^(1/2-σ)*(A*(1+|t|)^(1/2-σ)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = A*X^(1/2-σ) := by unfold X; rw [Real.mul_rpow hq0.le (by positivity)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hXpow hA.le

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
