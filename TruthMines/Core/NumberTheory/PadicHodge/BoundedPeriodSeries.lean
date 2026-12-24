module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallinePeriod

/-!
# The bounded period series ring

The subring of the de Rham period ring consisting of the convergent sums
`∑ a_n (ξ/p)^n` with coefficients in the integral Witt ring is the auxiliary ring
in Fontaine's proof that the semistable logarithm is not a crystalline fraction.
All limits below are for the discrete valuation ideal of the existing `B_dR⁺`.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing Finset Filter
open TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "W♭" => WittVector p (PreTilt (integers C) p)
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "ι" => wittToBDeRhamPlus (integers C) p
local notation "𝔪" => maximalIdeal B⁺
local notation "θ" => thetaDeRham (integers C) p C

/-- The uniformizer `β = ξ/p` of the de Rham period ring. -/
noncomputable def crystallineBeta : B⁺ :=
  algebraMap ℚ_[p] B⁺ ((p : ℚ_[p])⁻¹) * ι (xi p C)

local notation "β" => crystallineBeta p C

@[simp]
theorem p_mul_crystallineBeta : (p : B⁺) * β = ι (xi p C) := by
  rw [crystallineBeta, ← mul_assoc, ← map_natCast (algebraMap ℚ_[p] B⁺), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)), map_one, one_mul]

theorem maximalIdeal_eq_span_crystallineBeta : 𝔪 = span {β} := by
  rw [maximalIdeal_bDeRhamPlus_eq_span_xi, crystallineBeta,
    span_singleton_mul_left_unit (IsUnit.map _ (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne p)))) )]

theorem crystallineBeta_mem_maximalIdeal : β ∈ 𝔪 := by
  rw [maximalIdeal_eq_span_crystallineBeta]
  exact mem_span_singleton_self _

theorem crystallineBeta_ne_zero : β ≠ 0 := by
  intro h
  have h' := p_mul_crystallineBeta p C
  rw [h, mul_zero] at h'
  exact (irreducible_xi p C).ne_zero h'.symm

private theorem boundedTerm_mem (a : ℕ → W♭) (n : ℕ) :
    ι (a n) * β ^ n ∈ 𝔪 ^ n :=
  Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (crystallineBeta_mem_maximalIdeal p C) n)

theorem boundedTerm_isAdicNull (a : ℕ → W♭) :
    IsAdicNull 𝔪 (fun n ↦ ι (a n) * β ^ n) :=
  IsAdicNull.of_forall_mem_pow (boundedTerm_mem p C a)

/-- The `ξ`-adically convergent sum of integral coefficients times powers of `ξ/p`. -/
noncomputable def boundedPeriodSum (a : ℕ → W♭) : B⁺ :=
  (boundedTerm_isAdicNull p C a).exists_hasAdicSum.choose

local notation "Ssum" => boundedPeriodSum p C

theorem hasAdicSum_boundedPeriodSum (a : ℕ → W♭) :
    HasAdicSum 𝔪 (fun n ↦ ι (a n) * β ^ n) (Ssum a) :=
  (boundedTerm_isAdicNull p C a).exists_hasAdicSum.choose_spec

theorem boundedPeriodSum_sub_sum_mem (a : ℕ → W♭) (n : ℕ) :
    Ssum a - ∑ k ∈ range n, ι (a k) * β ^ k ∈ 𝔪 ^ n :=
  (hasAdicSum_boundedPeriodSum p C a).sub_sum_range_mem
    fun k hk ↦ Ideal.pow_le_pow_right hk (boundedTerm_mem p C a k)

theorem boundedPeriodSum_const (a : W♭) : Ssum (Pi.single 0 a) = ι a := by
  refine (hasAdicSum_boundedPeriodSum p C _).unique ?_
  simpa using (hasAdicSum_of_forall_eq_zero (I := 𝔪)
    (b := fun n ↦ ι ((Pi.single 0 a : ℕ → W♭) n) * β ^ n)
    (n := 1) (fun k hk ↦ by simp [Pi.single_eq_of_ne (Nat.ne_of_gt (by omega : 0 < k))]))

theorem boundedPeriodSum_add (a b : ℕ → W♭) :
    Ssum (fun n ↦ a n + b n) = Ssum a + Ssum b := by
  apply (hasAdicSum_boundedPeriodSum p C _).unique
  simpa only [map_add, add_mul] using
    (hasAdicSum_boundedPeriodSum p C a).add (hasAdicSum_boundedPeriodSum p C b)

theorem boundedPeriodSum_scale (a : ℕ → W♭) (b : W♭) :
    Ssum (fun n ↦ b * a n) = ι b * Ssum a := by
  apply (hasAdicSum_boundedPeriodSum p C _).unique
  simpa only [map_mul, mul_assoc] using (hasAdicSum_boundedPeriodSum p C a).mul_left (ι b)

private theorem boundedPeriodSum_mul (a b : ℕ → W♭) :
    Ssum (fun n ↦ ∑ ij ∈ antidiagonal n, a ij.1 * b ij.2) = Ssum a * Ssum b := by
  apply (hasAdicSum_boundedPeriodSum p C _).unique
  convert (hasAdicSum_boundedPeriodSum p C a).mul (boundedTerm_isAdicNull p C a)
    (boundedTerm_isAdicNull p C b) (hasAdicSum_boundedPeriodSum p C b) using 1
  funext n
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro ij hij
  rw [map_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  ring

/-- The ring of bounded period series inside `B_dR⁺`. -/
noncomputable def boundedPeriodRing : Subring B⁺ where
  carrier := Set.range (Ssum)
  one_mem' := ⟨Pi.single 0 1, by rw [boundedPeriodSum_const, map_one]⟩
  zero_mem' := ⟨Pi.single 0 0, by rw [boundedPeriodSum_const, map_zero]⟩
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, boundedPeriodSum_add p C a b⟩
  neg_mem' := by
    rintro x ⟨a, rfl⟩
    exact ⟨fun n ↦ -1 * a n, by rw [boundedPeriodSum_scale, map_neg, map_one, neg_one_mul]⟩
  mul_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, boundedPeriodSum_mul p C a b⟩

local notation "S" => boundedPeriodRing p C

theorem boundedPeriodSum_mem (a : ℕ → W♭) : Ssum a ∈ S := ⟨a, rfl⟩

theorem witt_mem_boundedPeriodRing (a : W♭) : ι a ∈ S :=
  ⟨Pi.single 0 a, boundedPeriodSum_const p C a⟩

private theorem boundedPeriodSum_single (n : ℕ) (a : W♭) :
    Ssum (Pi.single n a) = ι a * β ^ n := by
  apply (hasAdicSum_boundedPeriodSum p C _).unique
  have hz (k : ℕ) (hk : n+1 ≤ k) : ι ((Pi.single n a : ℕ → W♭) k) * β ^ k = 0 := by
    rw [Pi.single_eq_of_ne (by omega : k ≠ n), map_zero, zero_mul]
  have hs := hasAdicSum_of_forall_eq_zero (I := 𝔪) hz
  rwa [sum_eq_single n (by intro k _ hk; rw [Pi.single_eq_of_ne hk, map_zero, zero_mul])
    (by simp), Pi.single_eq_same] at hs

theorem crystallineBeta_mem_boundedPeriodRing : β ∈ S :=
  ⟨Pi.single 1 1, by rw [boundedPeriodSum_single, map_one, pow_one, one_mul]⟩

/-- Truncating a series leaves the appropriate power times its shifted tail. -/
theorem boundedPeriodSum_split (a : ℕ → W♭) (i : ℕ) :
    Ssum a = (∑ k ∈ range i, ι (a k) * β ^ k) + β ^ i * Ssum (fun n ↦ a (i+n)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_mem_pow 𝔪
  intro N
  have h1 := boundedPeriodSum_sub_sum_mem p C a (i + N + 1)
  have h2 := boundedPeriodSum_sub_sum_mem p C (fun n ↦ a (i+n)) (N+1)
  have hsum : (∑ k ∈ range (i + (N+1)), ι (a k) * β ^ k) =
      (∑ k ∈ range i, ι (a k) * β ^ k) +
        β ^ i * ∑ k ∈ range (N+1), ι (a (i+k)) * β ^ k := by
    rw [sum_range_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  rw [show i + N + 1 = i + (N+1) by omega, hsum] at h1
  have h1' : _ ∈ 𝔪 ^ (N+1) := Ideal.pow_le_pow_right (by omega : N+1 ≤ i+(N+1)) h1
  convert sub_mem h1' (Ideal.mul_mem_left _ (β^i) h2) using 1
  ring

/-- Reducing a bounded period series modulo the uniformizer leaves its constant coefficient. -/
theorem theta_boundedPeriodSum (a : ℕ → W♭) :
    θ (Ssum a) = fontaineTheta (integers C) p (a 0) := by
  have h := boundedPeriodSum_sub_sum_mem p C a 1
  rw [sum_range_one, pow_zero, mul_one, pow_one, mem_maximalIdeal_bDeRhamPlus_iff,
    map_sub, sub_eq_zero, thetaDeRham_wittToBDeRhamPlus] at h
  exact h

theorem theta_mem_integers_of_mem_boundedPeriodRing {x : B⁺} (hx : x ∈ S) :
    θ x ∈ integers C := by
  obtain ⟨a, rfl⟩ := hx
  rw [theta_boundedPeriodSum]
  exact (fontaineTheta (integers C) p (a 0)).2


private theorem boundedPeriodRing_div_beta {x : B⁺} (hx : x ∈ S) (hθ : x ∈ 𝔪) :
    ∃ y ∈ S, x = β * y := by
  obtain ⟨a, rfl⟩ := hx
  have h0 : fontaineTheta (integers C) p (a 0) = 0 := by
    rw [mem_maximalIdeal_bDeRhamPlus_iff, theta_boundedPeriodSum] at hθ
    exact Subtype.ext hθ
  rw [← RingHom.mem_ker, ker_fontaineTheta_integers, mem_span_singleton] at h0
  obtain ⟨c, hc⟩ := h0
  refine ⟨(p : B⁺) * ι c + Ssum (fun n ↦ a (1+n)), ?_, ?_⟩
  · exact add_mem (mul_mem (natCast_mem _ _) (witt_mem_boundedPeriodRing p C c))
      (boundedPeriodSum_mem p C _)
  · rw [boundedPeriodSum_split p C a 1, sum_range_one, pow_zero, mul_one, pow_one,
      hc, map_mul, ← p_mul_crystallineBeta p C]
    ring

/-- Division by a power of `β` preserves bounded period series whenever their de Rham
valuation is at least that power. -/
theorem boundedPeriodRing_div_pow {x : B⁺} (hx : x ∈ S) {n : ℕ} (hn : x ∈ 𝔪 ^ n) :
    ∃ y ∈ S, x = β ^ n * y := by
  induction n generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ n ih =>
    have h1 : x ∈ 𝔪 := by
      simpa using Ideal.pow_le_pow_right (by omega : 1 ≤ n+1) hn
    obtain ⟨y, hy, rfl⟩ := boundedPeriodRing_div_beta p C hx h1
    have hy' : y ∈ 𝔪 ^ n := by
      rw [maximalIdeal_eq_span_crystallineBeta, span_singleton_pow, mem_span_singleton,
        pow_succ'] at hn
      rw [maximalIdeal_eq_span_crystallineBeta, span_singleton_pow, mem_span_singleton]
      exact (mul_dvd_mul_iff_left (crystallineBeta_ne_zero p C)).mp hn
    obtain ⟨z, hz, rfl⟩ := ih hy hy'
    exact ⟨z, hz, by rw [pow_succ', mul_assoc]⟩

/-- The bounded series ring is separated for powers of `p`. -/
theorem boundedPeriodRing_p_separated {x : B⁺}
    (h : ∀ m : ℕ, ∃ y ∈ S, x = (p : B⁺) ^ m * y) : x = 0 := by
  have hx : x ∈ S := by obtain ⟨y, hy, he⟩ := h 0; simpa [he] using hy
  have key (k : ℕ) : x ∈ 𝔪 ^ k := by
    induction k with
    | zero => simp
    | succ k hk =>
      obtain ⟨z, hz, hzx⟩ := boundedPeriodRing_div_pow p C hx hk
      have hnorm (m : ℕ) : ‖θ z‖ ≤ ‖(p : C)‖ ^ m := by
        obtain ⟨y, hy, hxy⟩ := h m
        have hy' : y ∈ 𝔪 ^ k := by
          rw [hxy] at hk
          exact (Ideal.unit_mul_mem_iff_mem _ (isUnit_natCast_bDeRhamPlus.pow m)).mp hk
        obtain ⟨w, hw, hyw⟩ := boundedPeriodRing_div_pow p C hy hy'
        have hzw : z = (p : B⁺) ^ m * w := by
          apply mul_left_cancel₀ (pow_ne_zero k (crystallineBeta_ne_zero p C))
          rw [← hzx, hxy, hyw]
          ring
        rw [hzw, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (by positivity)
          (theta_mem_integers_of_mem_boundedPeriodRing p C hw)
      have hz0 : θ z = 0 := by
        rw [← norm_le_zero_iff]
        exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : C))
          (norm_p_integers_lt_one p C)) hnorm
      rw [hzx, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (crystallineBeta_mem_maximalIdeal p C) k)
        (mem_maximalIdeal_bDeRhamPlus_iff.mpr hz0)
  exact eq_zero_of_forall_mem_pow 𝔪 (fun k ↦ key (k+1))

/-- The whole actual crystalline integral ring is contained in the bounded period series ring. -/
theorem aCris_le_boundedPeriodRing : ACris p C ≤ S := by
  intro x hx
  obtain ⟨a, -, ha⟩ := hx
  choose c hc using (fun n ↦ exists_factorial_mul_eq_pow (p := p) (A := W♭) n)
  have he (n : ℕ) : ι (a n) * divPow (ι (xi p C)) n = ι (a n * c n) * β ^ n := by
    refine (isUnit_natCast_of_algebraRat n.factorial_ne_zero).mul_left_cancel ?_
    have hc' := congrArg ι (hc n)
    rw [map_mul, map_natCast, map_pow, map_natCast] at hc'
    calc
      (n.factorial : B⁺) * (ι (a n) * divPow (ι (xi p C)) n)
          = ι (a n) * ι (xi p C) ^ n := by
              rw [mul_left_comm, factorial_mul_divPow]
      _ = (n.factorial : B⁺) * (ι (a n * c n) * β ^ n) := by
        rw [map_mul, ← p_mul_crystallineBeta p C, mul_pow, ← hc']
        ring
  change HasAdicSum (span {ι (xi p C)})
    (fun n ↦ ι (a n) * divPow (ι (xi p C)) n) x at ha
  rw [← maximalIdeal_bDeRhamPlus_eq_span_xi] at ha
  have ha' : HasAdicSum 𝔪 (fun n ↦ ι (a n * c n) * β ^ n) x := by
    simpa only [← he] using ha
  exact ⟨_, (hasAdicSum_boundedPeriodSum p C _).unique ha'⟩


private theorem exists_eq_p_mul_add_xi_mul {a : W♭}
    (ha : ∃ c : integers C, fontaineTheta (integers C) p a = p * c) :
    ∃ b c : W♭, a = p * b + xi p C * c := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨b, hb⟩ := fontaineTheta_integers_surjective p C c
  have hker : a - p * b ∈ RingHom.ker (fontaineTheta (integers C) p) := by
    rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hb, hc, sub_self]
  rw [ker_fontaineTheta_integers, mem_span_singleton] at hker
  obtain ⟨d, hd⟩ := hker
  exact ⟨b, d, by linear_combination hd⟩

/-- If an element of the bounded series ring is not divisible by `p` in that ring, it
admits a decomposition `p A + β^i B` with integral bounded-series terms and with the
residue of `B` not divisible by `p` in the integer ring of `C`. -/
theorem boundedPeriodRing_first_nondivisible {x : B⁺} (hx : x ∈ S)
    (hxp : ¬ ∃ y ∈ S, x = (p : B⁺) * y) :
    ∃ (i : ℕ) (A B : B⁺), A ∈ S ∧ B ∈ S ∧ x = (p : B⁺) * A + β ^ i * B ∧
      ¬ ∃ c : integers C, θ B = (p : C) * c := by
  obtain ⟨a, rfl⟩ := hx
  let divisible (n : ℕ) : Prop :=
    ∃ c : integers C, fontaineTheta (integers C) p (a n) = p * c
  have he : ∃ i, ¬ divisible i := by
    by_contra! h
    choose b c hbc using (fun n ↦ exists_eq_p_mul_add_xi_mul p C (h n))
    have hsum : Ssum a =
        (p : B⁺) * Ssum b + ι (xi p C) * Ssum c := by
      rw [show a = (fun n ↦ p * b n + xi p C * c n) by funext n; exact hbc n,
        boundedPeriodSum_add, boundedPeriodSum_scale, boundedPeriodSum_scale, map_natCast]
    exact hxp ⟨Ssum b + β * Ssum c,
      add_mem (boundedPeriodSum_mem p C _) (mul_mem (crystallineBeta_mem_boundedPeriodRing p C)
        (boundedPeriodSum_mem p C _)), by rw [hsum, ← p_mul_crystallineBeta p C]; ring⟩
  classical
  let i := Nat.find he
  have hi : ¬ divisible i := Nat.find_spec he
  have hlt (k : ℕ) (hk : k < i) : divisible k := by
    by_contra hn
    exact (not_lt_of_ge (Nat.find_min' he hn)) hk
  have hpref (k : ℕ) : ∃ b c : W♭,
      k < i → a k = p * b + xi p C * c := by
    by_cases hk : k < i
    · obtain ⟨b, c, hbc⟩ := exists_eq_p_mul_add_xi_mul p C (hlt k hk)
      exact ⟨b, c, fun _ ↦ hbc⟩
    · exact ⟨0, 0, fun h ↦ (hk h).elim⟩
  choose b c hbc using hpref
  let A := ∑ k ∈ range i, (ι (b k) * β ^ k + ι (c k) * β ^ (k+1))
  let B := Ssum (fun n ↦ a (i+n))
  refine ⟨i, A, B, ?_, boundedPeriodSum_mem p C _, ?_, ?_⟩
  · exact sum_mem fun k hk ↦ add_mem
      (mul_mem (witt_mem_boundedPeriodRing p C _) (pow_mem (crystallineBeta_mem_boundedPeriodRing p C) _))
      (mul_mem (witt_mem_boundedPeriodRing p C _) (pow_mem (crystallineBeta_mem_boundedPeriodRing p C) _))
  · change Ssum a = (p : B⁺) * (∑ k ∈ range i, (ι (b k) * β ^ k + ι (c k) * β ^ (k+1))) + β ^ i * Ssum (fun n ↦ a (i+n))
    rw [boundedPeriodSum_split p C a i, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hbc k (mem_range.mp hk), map_add, map_mul, map_mul, map_natCast,
      ← p_mul_crystallineBeta p C, pow_succ]
    ring
  · rintro ⟨c, hc⟩
    apply hi
    refine ⟨c, Subtype.ext ?_⟩
    change θ (Ssum (fun n ↦ a (i+n))) = (p : C) * c at hc
    rw [theta_boundedPeriodSum, add_zero] at hc
    exact hc

end TruthMines.Core.NumberTheory.PadicHodge
