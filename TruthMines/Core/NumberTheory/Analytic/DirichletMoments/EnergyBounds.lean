module

public import TruthMines.Core.NumberTheory.Analytic.DirichletMoments.MellinBlocks

/-!
# Uniform coefficient energy at the conductor length

The near-critical strip costs only a constant depending on its prescribed
width. The negative contour uses the harmonic divisor energy up to the
conductor length; the positive contour at abscissa four gives a geometric
bound on longer dyadic blocks. The logarithmic loss remains exactly four
powers.
-/

@[expose] public section

open Finset

namespace TruthMines.Core.NumberTheory.Analytic.DirichletMoments

private theorem conductor_power_le {N n : ℕ} (hn : 0<n) (hnN : n≤N)
    {B σ : ℝ} (hB : 0<B)
    (hσ : |σ-1/2|≤B/(1+Real.log N)) :
    (n:ℝ)^(1-2*σ)≤Real.exp (2*B) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hn.trans_le hnN
  have hL : 0<1+Real.log N := by linarith [Real.log_nonneg hN1]
  have hlog : Real.log n ≤ Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast hnN)
  have hp : 1-2*σ≤2*B/(1+Real.log N) := by
    have h := (abs_le.mp hσ).1
    have he : 2*B/(1+Real.log N)=2*(B/(1+Real.log N)) := by ring
    rw [he]
    linarith
  rw [Real.rpow_def_of_pos (by positivity),Real.exp_le_exp]
  calc Real.log n*(1-2*σ) ≤ Real.log n*(2*B/(1+Real.log N)) :=
        mul_le_mul_of_nonneg_left hp (Real.log_nonneg hn1)
    _ ≤ (1+Real.log N)*(2*B/(1+Real.log N)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

private theorem energy_term {n : ℕ} (hn : 0<n) (σ : ℝ) :
    ((n.divisors.card:ℝ)*(n:ℝ)^(-σ))^2 =
      (n.divisors.card:ℝ)^2/n*(n:ℝ)^(1-2*σ) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have he : ((n:ℝ)^(-σ))^2=(n:ℝ)^(-2*σ) := by
    rw [← Real.rpow_mul_natCast hn0.le]
    congr 1
    push_cast
    ring
  rw [mul_pow,he,show -2*σ=(-1)+(1-2*σ) by ring,Real.rpow_add hn0,Real.rpow_neg_one]
  ring

/-- All short-block coefficients at a nonpositive contour shift have their
harmonic energy bounded by the natural conductor scale to the appropriate
power. -/
theorem squareBlockEnergy_short_le {N : ℕ} (hN : 0<N) {B σ c : ℝ} (hB : 0<B)
    (hc : c≤0) (hσ : |σ-1/2|≤B/(1+Real.log N)) :
    squareBlockEnergy (σ+c) (Icc 1 N) ≤
      2*Real.exp (2*B)*(N:ℝ)^(-2*c)*(1+Real.log N)^4 := by
  have hpoint (n : ℕ) (hn : n∈Icc 1 N) :
      ((n.divisors.card:ℝ)*(n:ℝ)^(-(σ+c)))^2 ≤
        (n.divisors.card:ℝ)^2/n*(Real.exp (2*B)*(N:ℝ)^(-2*c)) := by
    have h := mem_Icc.mp hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast h.1
    rw [energy_term h.1,show 1-2*(σ+c)=(1-2*σ)+(-2*c) by ring,Real.rpow_add hn0]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (conductor_power_le h.1 h.2 hB hσ)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h.2) (by linarith))
      (by positivity) (by positivity)
  unfold squareBlockEnergy
  calc _ ≤ ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)^2/n*
        (Real.exp (2*B)*(N:ℝ)^(-2*c)) := sum_le_sum hpoint
    _ = (Real.exp (2*B)*(N:ℝ)^(-2*c))*
        (∑ n ∈ Icc 1 N,(n.divisors.card:ℝ)^2/n) := by rw [mul_sum]; exact sum_congr rfl fun _ _=>mul_comm _ _
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (harmonic_divisor_square_le hN)
        (show 0≤Real.exp (2*B)*(N:ℝ)^(-2*c) by positivity)
      exact h.trans_eq (by ring)

/-- Long dyadic blocks on the positive abscissa four have rapidly decreasing
energy even after allowing the worst logarithmic growth of their endpoints.
The estimate is uniform in the width parameter, conductor and block number. -/
theorem squareBlockEnergy_long_le {N : ℕ} (hN : 0<N) {B σ : ℝ} (hB : 0<B)
    (hσ0 : 1/4≤σ) (hσ : |σ-1/2|≤B/(1+Real.log N)) (j : ℕ) :
    squareBlockEnergy (σ+4) (Ioc (N*2^j) (N*2^(j+1))) ≤
      64*Real.exp (2*B)*(1+Real.log N)^4/((N:ℝ)^8*((2:ℝ)^j)^3) := by
  let R : ℝ := (2:ℝ)^j
  let M : ℕ := N*2^(j+1)
  let L : ℝ := 1+Real.log N
  let K : ℝ := Real.exp (2*B)*(2*R)*(((N:ℝ)*R)^8)⁻¹
  have hR : 0<R := by unfold R; positivity
  have hR1 : 1≤R := by unfold R; exact one_le_pow₀ (by norm_num)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hL : 1≤L := by unfold L; linarith [Real.log_nonneg hN1]
  have hMcast : (M:ℝ)=(N:ℝ)*(2*R) := by unfold M R; push_cast; rw [pow_succ]; ring
  have hM0 : 0<M := by unfold M; positivity
  have hK : 0≤K := by unfold K; positivity
  have hpow (n : ℕ) (hn : 0<n) (hnM : n≤M) :
      (n:ℝ)^(1-2*σ) ≤ Real.exp (2*B)*(2*R) := by
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    by_cases hp : 0≤1-2*σ
    · have hp1 : 1-2*σ≤1 := by linarith
      calc _ ≤ (M:ℝ)^(1-2*σ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnM) hp
        _ = (N:ℝ)^(1-2*σ)*(2*R)^(1-2*σ) := by rw [hMcast,Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ Real.exp (2*B)*(2*R)^ (1:ℝ) :=
          mul_le_mul (conductor_power_le hN le_rfl hB hσ)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) hp1) (by positivity) (by positivity)
        _ = _ := by rw [Real.rpow_one]
    · calc _ ≤ (n:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (le_of_not_ge hp)
        _ = 1 := Real.rpow_zero _
        _ ≤ _ := by
          have he : 1≤Real.exp (2*B) := Real.one_le_exp (by positivity)
          nlinarith
  have hpoint (n : ℕ) (hn : n∈Ioc (N*2^j) M) :
      ((n.divisors.card:ℝ)*(n:ℝ)^(-(σ+4)))^2 ≤
        K*((n.divisors.card:ℝ)^2/n) := by
    have hh := mem_Ioc.mp hn
    have hn0 : 0<n := (Nat.zero_le _).trans_lt hh.1
    have hnR : (0:ℝ)<n := by exact_mod_cast hn0
    have hlow : (N:ℝ)*R≤n := by unfold R; exact_mod_cast hh.1.le
    have hnegpow : (n:ℝ)^(-8:ℝ)≤(((N:ℝ)*R)^8)⁻¹ := by
      rw [Real.rpow_neg hnR.le]
      norm_num only [Real.rpow_ofNat]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlow 8)
    rw [energy_term hn0,show 1-2*(σ+4)=(1-2*σ)+(-8) by ring,Real.rpow_add hnR]
    unfold K
    rw [mul_comm _ ((n.divisors.card:ℝ)^2/n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (hpow n hn0 hh.2) hnegpow (by positivity) (by positivity)
  have hlogM : 1+Real.log M≤L*(2*R) := by
    have hlog2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have he : 1+Real.log M=L+((j:ℝ)+1)*Real.log 2 := by
      unfold M L
      rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
      push_cast
      ring
    have hj : j+2≤2^(j+1) := Nat.succ_le_of_lt (j+1).lt_two_pow_self
    have hj' : (j:ℝ)+2≤2*R := by
      unfold R
      have h : (j:ℝ)+2≤(2:ℝ)^(j+1) := by exact_mod_cast hj
      rw [pow_succ,mul_comm] at h
      exact h
    rw [he]
    calc _ ≤ L+((j:ℝ)+1)*1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog2 (by positivity))
      _ ≤ L*((j:ℝ)+2) := by nlinarith [mul_nonneg (by linarith : 0≤L-1) (by positivity : 0≤(j:ℝ)+1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hj' (by linarith)
  have hsub : Ioc (N*2^j) M ⊆ Icc 1 M := by intro n hn; simp only [mem_Ioc,mem_Icc] at *; omega
  change squareBlockEnergy (σ+4) (Ioc (N*2^j) M) ≤ _
  unfold squareBlockEnergy
  calc _ ≤ ∑ n∈Ioc (N*2^j) M,K*((n.divisors.card:ℝ)^2/n) := sum_le_sum hpoint
    _ = K*(∑ n∈Ioc (N*2^j) M,(n.divisors.card:ℝ)^2/n) := by rw [mul_sum]
    _ ≤ K*(∑ n∈Icc 1 M,(n.divisors.card:ℝ)^2/n) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)) hK
    _ ≤ K*(2*(1+Real.log M)^4) := mul_le_mul_of_nonneg_left (harmonic_divisor_square_le hM0) hK
    _ ≤ K*(2*(L*(2*R))^4) := by
      have hM1 : (1:ℝ)≤M := by exact_mod_cast hM0
      have h := pow_le_pow_left₀ (by linarith [Real.log_nonneg hM1] : 0≤1+Real.log M) hlogM 4
      gcongr
    _ = _ := by
      change K*(2*(L*(2*R))^4) = 64*Real.exp (2*B)*L^4/((N:ℝ)^8*R^3)
      unfold K
      field_simp
      ring

end TruthMines.Core.NumberTheory.Analytic.DirichletMoments
