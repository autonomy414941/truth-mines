module

public import TruthMines.Results.TorusShaping.Finite

/-!
# Cube-root torus degree and the majority conjecture

The proof strategy and its scope are in the accompanying README.
-/

@[expose] public section

namespace TruthMines.Results.TorusShaping

open TruthMines.Results.TorusPolynomialBounds Filter

/-- All real tables on Hamming weight have uniform error at most 1/(20n)
modulo one using degree O(n^(1/3)), with one absolute constant. -/
theorem cubeRoot_profiles_proof :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ f : ℕ → ℝ, ∃ d : ℕ,
      d ^ 3 ≤ C * n ∧
      Approximable (fun x : Cube n => f (hammingWeight x)) d (1 / (20 * (n : ℝ))) := by
  let L := 16 * 120010^2
  refine ⟨L^3 * 8,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp primes_large
  filter_upwards [eventually_ge_atTop ((M+2)^3)] with n hn
  intro f
  have hex : ∃ q : ℕ, n ≤ q^3 := ⟨n,Nat.le_self_pow (by decide) _⟩
  let q := Nat.find hex
  have hq : n ≤ q^3 := Nat.find_spec hex
  have hmin : M+2 ≤ q := (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (hn.trans hq)
  have hlo : (q-1)^3 < n := lt_of_not_ge (Nat.find_min hex (show q-1 < q by omega))
  have hu : q^3 ≤ 8*n := by
    calc
      _ ≤ (2*(q-1))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*(q-1)^3 := by rw [mul_pow]; rfl
      _ ≤ 8*n := Nat.mul_le_mul_left _ hlo.le
  obtain ⟨h₁,h₂,h₃⟩ := hM q (by omega)
  obtain ⟨P,hP,happ⟩ := profiles_at_scale h₁ h₂ h₃ hq f
  refine ⟨16*q*120010^2,?_,P,hP,?_⟩
  · rw [show 16*q*120010^2 = L*q by unfold L; ring, mul_pow, mul_assoc]
    exact Nat.mul_le_mul_left _ hu
  · intro x
    obtain ⟨r,hr⟩ := happ x
    have hn' : 0 < n := by omega
    exact ⟨r,hr.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hq) (by norm_num)))⟩

private lemma growth {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∀ᶠ t : ℕ in atTop, K * t < c * Real.sqrt (((t^3 : ℕ):ℝ) / Real.log (t^3 : ℕ)) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < c^2/(6*K^2)))
  filter_upwards [ht,eventually_ge_atTop 2] with t h ht'
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg _),
    Nat.abs_cast] at h
  have h₁ : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t by omega)
  have h₂ := Real.log_pos h₁
  have h₃ : 0 < (t:ℝ) := by linarith
  have h₄ : 3*K^2 * Real.log t < c^2 * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    linarith only [h,show 0 < c^2 * (t:ℝ) by positivity]
  push_cast
  rw [Real.log_pow]
  push_cast
  by_contra! he
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at hs
  linarith only [hs,mul_lt_mul_of_pos_right h₄ (by positivity : 0 < (t:ℝ)^2)]

/-- Refutation of the proposed Ω(√(n/log n)) lower bound at error 1/(20n).
This does not settle the separation of majority from ACC⁰. -/
theorem not_bhlrConjecture5_proof : ¬ BHLRConjecture5 := by
  rintro ⟨c,hc,hc'⟩
  obtain ⟨C,hC⟩ := cubeRoot_profiles_proof
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hC.and hc')
  obtain ⟨t,ht,hgrow⟩ := ((eventually_ge_atTop M).and
    (growth hc (by positivity : 0 < ((C+1:ℕ):ℝ)))).exists
  obtain ⟨hprof,hconj⟩ := hM (t^3) (ht.trans (Nat.le_self_pow (by decide) _))
  obtain ⟨d,hd,happ⟩ := hprof (fun w => if t^3 ≤ 2*w then 1/2 else 0)
  have hbound : d ≤ (C+1)*t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    exact hd.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)))
  exact hgrow.not_ge ((hconj d happ).trans (by exact_mod_cast hbound))

end TruthMines.Results.TorusShaping
