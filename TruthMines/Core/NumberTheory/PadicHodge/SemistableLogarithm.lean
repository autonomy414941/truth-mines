module

public import TruthMines.Core.NumberTheory.PadicHodge.BoundedPeriodSeries

/-!
# The semistable logarithm is not a crystalline fraction

The logarithm of the Teichmüller lift of a compatible system of roots of `p`,
normalized by `log(p) = 0`, is the actual element
`log([p♭]/p) = log(1 + ξ/p)` of `B_dR⁺`.
We prove the fractional nonmembership by the bounded-series argument of Fontaine
(Exposé II, §4.3.2–4.3.3; Fontaine–Ouyang, Lemma 6.12). The first power of `β = ξ/p`
where the denominator of the logarithm has a new factor of `p` detects every
nonzero bounded period series, not just monomials.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing Finset
open TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "W♭" => WittVector p (PreTilt (integers C) p)
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "ι" => wittToBDeRhamPlus (integers C) p
local notation "𝔪" => maximalIdeal B⁺
local notation "θ" => thetaDeRham (integers C) p C
local notation "β" => crystallineBeta p C
local notation "S" => boundedPeriodRing p C

/-- The logarithm `log([p♭]/p)` in the actual de Rham period ring, normalized by `log(p) = 0`. -/
noncomputable def semistableLog : B⁺ := adicLog 𝔪 (1 + β)

local notation "L" => semistableLog p C

theorem semistableLog_sub_logPartial_mem (n : ℕ) :
    L - logPartial n β ∈ 𝔪 ^ (n+1) := by
  have h : (1 + β : B⁺) - 1 ∈ 𝔪 := by simpa using crystallineBeta_mem_maximalIdeal p C
  simpa [semistableLog] using adicLog_sub_logPartial_mem 𝔪 h n

omit [CompleteSpace C] [IsAlgClosed C] in
private theorem exists_natCast_mul_eq_pow {n j : ℕ} (hn : n ≠ 0)
    (hnj : n < p ^ (j+1)) : ∃ c : W♭, (n : W♭) * c = (p : W♭) ^ j := by
  have hp : p.Prime := Fact.out
  obtain ⟨v,u,hu,hnv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hv : v ≤ j := by
    by_contra! h
    have hdiv : p^(j+1) ∣ n := by
      rw [hnv]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    exact (not_le_of_gt hnj) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv)
  have hu' : IsUnit (u : W♭) := by
    obtain ⟨a,b,hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)
    have h1 := congrArg (Int.cast : ℤ → W♭) hab
    push_cast at h1
    refine isUnit_of_mul_isUnit_right (x := (b : W♭)) ?_
    have h2 := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (span {(p : W♭)})
      (mem_span_singleton_self _)) (-a)
    rwa [show (p : W♭) * -a + 1 = b * u by linear_combination -h1] at h2
  obtain ⟨w, hw⟩ := hu'
  refine ⟨(p : W♭) ^ (j-v) * ↑w⁻¹, ?_⟩
  rw [hnv, Nat.cast_mul, Nat.cast_pow, ← hw, mul_mul_mul_comm, ← pow_add,
    Nat.add_sub_cancel' hv, Units.mul_inv, mul_one]

omit [IsAlgClosed C] in
private theorem mul_logCoeff (k : ℕ) :
    ((k+1 : ℕ) : B⁺) * algebraMap ℚ B⁺ ((-1 : ℚ)^k / (k+1)) = (-1 : B⁺)^k := by
  have h : (((k+1 : ℕ) : ℚ)) * ((-1 : ℚ)^k / (k+1)) = (-1 : ℚ)^k := by
    push_cast
    field_simp
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one] using congrArg (algebraMap ℚ B⁺) h

/-- Every finite logarithmic truncation below degree `p^(j+1)` has integral
bounded-series coefficients after multiplication by `p^j`. -/
theorem p_pow_mul_logPartial_mem {j n : ℕ} (hn : n < p ^ (j+1)) :
    (p : B⁺)^j * logPartial n β ∈ S := by
  rw [logPartial_eq_sum, mul_sum]
  refine sum_mem fun k hk ↦ ?_
  have hk' : k+1 < p^(j+1) := (Nat.succ_le_of_lt (mem_range.mp hk)).trans_lt hn
  obtain ⟨c,hc⟩ := exists_natCast_mul_eq_pow p C (by omega : k+1 ≠ 0) hk'
  have hc' := congrArg ι hc
  rw [map_mul, map_natCast, map_pow, map_natCast] at hc'
  have he : (p : B⁺)^j * (((-1 : ℚ)^k / (k+1)) • β^(k+1)) =
      (-1 : B⁺)^k * ι c * β^(k+1) := by
    apply (isUnit_natCast_of_algebraRat (by omega : k+1 ≠ 0)).mul_left_cancel
    rw [Algebra.smul_def]
    calc
      _ = (p : B⁺)^j * (((k+1 : ℕ) : B⁺) * algebraMap ℚ B⁺ ((-1 : ℚ)^k / (k+1))) *
          β^(k+1) := by ring
      _ = _ := by rw [mul_logCoeff p C k, ← hc']; ring
  rw [he]
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (witt_mem_boundedPeriodRing p C c))
    (pow_mem (crystallineBeta_mem_boundedPeriodRing p C) _)

private noncomputable def inverseP : B⁺ := algebraMap ℚ B⁺ ((p : ℚ)⁻¹)
local notation "pInv" => inverseP p C

omit [IsAlgClosed C] in
private theorem p_mul_inverseP : (p : B⁺) * pInv = 1 := by
  rw [inverseP, ← map_natCast (algebraMap ℚ B⁺), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), map_one]

private theorem leading_logPartial_term {j : ℕ} (hj : 0 < j) :
    (p : B⁺)^(j-1) * (logPartial (p^j) β - logPartial (p^j-1) β) =
      pInv * (-1 : B⁺)^(p^j-1) * β^(p^j) := by
  have hp0 : 0 < p^j := pow_pos (Nat.Prime.pos Fact.out) _
  have hn : p^j - 1 + 1 = p^j := by omega
  have hlog := logPartial_succ (p^j-1) β
  rw [hn] at hlog
  rw [hlog, add_sub_cancel_left]
  apply (isUnit_natCast_of_algebraRat (Nat.ne_of_gt hp0)).mul_left_cancel
  have hv : (((p^j : ℕ) : B⁺)) * pInv = (p : B⁺)^(j-1) := by
    have hpow : (p : B⁺)^j = (p : B⁺)^(j-1) * p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    rw [Nat.cast_pow, hpow, mul_assoc, p_mul_inverseP, mul_one]
  rw [Algebra.smul_def]
  have hc := mul_logCoeff p C (p^j-1)
  rw [hn] at hc
  calc
    _ = (p : B⁺)^(j-1) *
        ((((p^j : ℕ) : B⁺)) * algebraMap ℚ B⁺ ((-1 : ℚ)^(p^j-1) / (((p^j-1 : ℕ) : ℚ)+1))) *
        β^(p^j) := by ring
    _ = (p : B⁺)^(j-1) * (-1 : B⁺)^(p^j-1) * β^(p^j) := by rw [hc]
    _ = _ := by rw [← hv]; ring

set_option maxHeartbeats 800000 in
/-- Multiplying the semistable logarithm by any bounded series indivisible by `p`
cannot produce another bounded series, even after arbitrarily many powers of `p`. -/
theorem p_pow_mul_semistableLog_not_mem {x : B⁺} (hx : x ∈ S)
    (hxp : ¬ ∃ y ∈ S, x = (p : B⁺) * y) (r : ℕ) :
    (p : B⁺)^r * x * L ∉ S := by
  intro hr
  obtain ⟨i,A,B,hA,hB,hxAB,hB0⟩ := boundedPeriodRing_first_nondivisible p C hx hxp
  let j := r+i+1
  have hj : 0 < j := by dsimp [j]; omega
  have hrj : r ≤ j-1 := by dsimp [j]; omega
  let N := p^j
  have hN : 0 < N := pow_pos (Nat.Prime.pos Fact.out) _
  have hiN : i < N := by
    exact (show i ≤ j by dsimp [j]; omega).trans_lt (Nat.lt_pow_self (Nat.Prime.one_lt Fact.out))
  have hNlarge : N+i < p^(j+1) := by
    rw [pow_succ, ← show N = p^j from rfl]
    have hp : 2 ≤ p := Nat.Prime.two_le Fact.out
    calc
      N+i < N+N := Nat.add_lt_add_left hiN _
      _ ≤ N*p := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left N hp
  have hNsmall : N-1 < p^((j-1)+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    change N-1 < N
    omega
  have hpj : (p : B⁺)^j = (p : B⁺)^(j-1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
  let q : B⁺ := (p : B⁺)^(j-1)
  set z := q * x * (L - logPartial (N-1) β) -
    (p : B⁺)^j * A * (logPartial (N+i) β - logPartial (N-1) β) with hz
  have hqL : q*x*L ∈ S := by
    have hq : q = (p : B⁺)^(j-1-r) * (p : B⁺)^r := by
      rw [← pow_add, Nat.sub_add_cancel hrj]
    rw [hq, show (p : B⁺)^(j-1-r) * (p : B⁺)^r * x * L = (p : B⁺)^(j-1-r) * ((p : B⁺)^r * x * L) by ring]
    exact mul_mem (pow_mem (natCast_mem _ _) _) hr
  have hzS : z ∈ S := by
    rw [hz, mul_sub]
    refine sub_mem (sub_mem hqL ?_) ?_
    · have h := p_pow_mul_logPartial_mem p C hNsmall
      rw [show q*x*logPartial (N-1) β = x * (q*logPartial (N-1) β) by ring]
      exact mul_mem hx h
    · rw [show (p : B⁺)^j * A * (logPartial (N+i) β - logPartial (N-1) β) =
          A * ((p : B⁺)^j * logPartial (N+i) β - (p : B⁺)^j * logPartial (N-1) β) by ring]
      exact mul_mem hA (sub_mem (p_pow_mul_logPartial_mem p C hNlarge)
        (p_pow_mul_logPartial_mem p C (by omega : N-1 < p^(j+1))))
  have hlead : q * (logPartial N β - logPartial (N-1) β) =
      pInv * (-1 : B⁺)^(N-1) * β^N :=
    leading_logPartial_term p C hj
  have hleading : q * β^i * B * (logPartial N β - logPartial (N-1) β) =
      pInv * (-1 : B⁺)^(N-1) * β^(N+i) * B := by
    calc
      _ = β^i * B * (q * (logPartial N β - logPartial (N-1) β)) := by ring
      _ = _ := by rw [hlead, pow_add]; ring
  have hkey : z - pInv * (-1 : B⁺)^(N-1) * β^(N+i) * B =
      (p : B⁺)^j * A * (L-logPartial (N+i) β) +
        q * β^i * B * (L-logPartial N β) := by
    rw [← hleading, hz, hxAB, hpj]
    change _ = q * p * A * (L-logPartial (N+i) β) + _
    ring
  have hm : z - pInv * (-1 : B⁺)^(N-1) * β^(N+i) * B ∈ 𝔪^(N+i+1) := by
    rw [hkey]
    refine add_mem (Ideal.mul_mem_left _ _ (semistableLog_sub_logPartial_mem p C (N+i))) ?_
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (crystallineBeta_mem_maximalIdeal p C) i)
      (semistableLog_sub_logPartial_mem p C N)
    rw [← pow_add, show i+(N+1) = N+i+1 by omega] at h
    convert Ideal.mul_mem_left _ (q*B) h using 1
    ring
  have hleadmem : pInv * (-1 : B⁺)^(N-1) * β^(N+i) * B ∈ 𝔪^(N+i) :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (Ideal.pow_mem_pow (crystallineBeta_mem_maximalIdeal p C) (N+i)))
  have hzmem : z ∈ 𝔪^(N+i) := by
    have h := add_mem (Ideal.pow_le_pow_right (Nat.le_succ (N+i)) hm) hleadmem
    rwa [sub_add_cancel] at h
  obtain ⟨w, hw, hzw⟩ := boundedPeriodRing_div_pow p C hzS hzmem
  have hm' := Ideal.mul_mem_left _ (p : B⁺) hm
  rw [hzw, show (p : B⁺) * (β^(N+i)*w - pInv * (-1 : B⁺)^(N-1) * β^(N+i) * B) =
    β^(N+i) * ((p : B⁺)*w - (-1 : B⁺)^(N-1)*B) by
      calc
        _ = β^(N+i) * ((p : B⁺)*w - ((p : B⁺)*pInv) * (-1 : B⁺)^(N-1)*B) := by ring
        _ = _ := by rw [p_mul_inverseP, one_mul]] at hm'
  rw [maximalIdeal_eq_span_crystallineBeta, span_singleton_pow, mem_span_singleton, pow_succ] at hm'
  have hθ : (p : B⁺)*w - (-1 : B⁺)^(N-1)*B ∈ 𝔪 := by
    rw [maximalIdeal_eq_span_crystallineBeta, mem_span_singleton]
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (crystallineBeta_ne_zero p C))).mp hm'
  rw [mem_maximalIdeal_bDeRhamPlus_iff] at hθ
  simp only [map_sub, sub_eq_zero, map_mul, map_natCast, map_pow, map_neg, map_one] at hθ
  apply hB0
  refine ⟨(-1 : integers C)^(N-1) * ⟨θ w, theta_mem_integers_of_mem_boundedPeriodRing p C hw⟩, ?_⟩
  change θ B = (p : C) * ((-1 : C)^(N-1) * θ w)
  calc
    θ B = (-1 : C)^(N-1) * ((-1 : C)^(N-1) * θ B) := by
      rw [← mul_assoc, ← mul_pow]
      simp
    _ = (-1 : C)^(N-1) * ((p : C) * θ w) := by rw [← hθ]
    _ = _ := by ring

/-- Fontaine's fractional obstruction: the product of any nonzero bounded period series
and the actual semistable logarithm is not a bounded period series. -/
theorem semistableLog_mul_not_mem {x : B⁺} (hx : x ∈ S) (hx0 : x ≠ 0) :
    x * L ∉ S := by
  intro hxL
  classical
  have hn : ∃ n : ℕ, ¬ ∃ y ∈ S, x = (p : B⁺)^n * y := by
    by_contra! h
    exact hx0 (boundedPeriodRing_p_separated p C h)
  let n := Nat.find hn
  have hnsp : ¬ ∃ y ∈ S, x = (p : B⁺)^n * y := Nat.find_spec hn
  have hn0 : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    exact hnsp ⟨x, hx, by rw [he, pow_zero, one_mul]⟩
  have hy : ∃ y ∈ S, x = (p : B⁺)^(n-1)*y := by
    by_contra h
    exact (not_lt_of_ge (Nat.find_min' hn h)) (by omega : n-1 < n)
  obtain ⟨y,hy,hxy⟩ := hy
  have hyp : ¬ ∃ z ∈ S, y = (p : B⁺)*z := by
    rintro ⟨z,hz,he⟩
    apply hnsp
    exact ⟨z,hz, by rw [hxy, he, ← mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩
  exact p_pow_mul_semistableLog_not_mem p C hy hyp (n-1) (hxy ▸ hxL)

end TruthMines.Core.NumberTheory.PadicHodge
