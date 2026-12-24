module

public import TruthMines.Core.NumberTheory.PadicHodge.CrystallineRing

/-!
# The period `t` in `A_cris`

Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p` with ring of integers
`𝒪`, and let `ε ∈ 𝒪♭` satisfy `ε^♯ = 1`, that is, `ε` is an element of the Tate module of the
group of roots of unity. The element `log [ε]` of `B_dR⁺` is the sum of the series
`∑ (-1)^n ([ε] - 1)^(n+1) / (n+1)` for the topology of the discrete valuation ring `B_dR⁺`.

* `periodLog_mem_aCris`: `log [ε]` is an element of `A_cris`. The terms of the series are
  `(-1)^n n! x^[n+1]`, where `x = [ε] - 1` is in the kernel of `θ` and `x^[n+1]` is its divided
  power. They tend to `0` for the `p`-adic topology of `A_cris`, and the sum is the same
  (`exists_hasAdicSum_log`).
* `frobeniusACris_periodLog`: **`φ(log [ε]) = p log [ε]`** for the Frobenius endomorphism `φ` of
  `A_cris`. Indeed `φ` commutes with the logarithm (`frobeniusACris_log`) and `φ([ε]) = [ε ^ p]`.
* `IsTateGenerator.exists_periodLog_eq`: if `ε` generates the Tate module, then every `log [ε']`
  is a multiple of `t = log [ε]` by an element of `ℤ_p`.

## Reference

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), 59–101, 2.3.4.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing Filter Finset
open TruthMines.Core.NumberTheory.Arith.Local (integers)

/-- The partial sums of the series of `log (1 + x)`, in terms of the divided powers `x ^ n / n!`. -/
theorem logPartial_eq_sum_divPow {B : Type*} [CommRing B] [Algebra ℚ B] (N : ℕ) (x : B) :
    logPartial N x = ∑ n ∈ range N, (-1) ^ n * (n.factorial : B) * divPow x (n + 1) := by
  rw [logPartial_eq_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have h : ((-1 : ℚ) ^ n / (n + 1)) = (-1) ^ n * n.factorial * ((n + 1).factorial : ℚ)⁻¹ := by
    have := n.factorial_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [h, divPow, mul_smul, Algebra.smul_def]
  simp

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "W♭" => WittVector p (PreTilt (integers C) p)
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "ι" => wittToBDeRhamPlus (integers C) p

/-- In `A_cris` the sequence `(-1)^n n! b_n` tends to `0` for the `p`-adic topology. -/
theorem isAdicNull_factorial_mul (b : ℕ → ACris p C) :
    IsAdicNull (span {(p : ACris p C)}) fun n ↦ (-1) ^ n * (n.factorial : ACris p C) * b n := by
  intro m
  filter_upwards [eventually_ge_atTop (p ^ m)] with n hn
  rw [mem_span_singleton_pow, mul_right_comm]
  refine Dvd.dvd.mul_left ?_ _
  exact_mod_cast Nat.cast_dvd_cast (α := ACris p C)
    (Nat.dvd_factorial (pow_pos (Fact.out : p.Prime).pos m) hn)

/-- For `x` in the kernel of `θ : A_cris → 𝒪`, the element `log (1 + x)` of `B_dR⁺` is in `A_cris`,
where it is the sum of the series for the `p`-adic topology. -/
theorem exists_hasAdicSum_log {x : ACris p C} (hx : x ∈ RingHom.ker (thetaACris p C)) :
    ∃ y : ACris p C, (y : B⁺) = adicLog (maximalIdeal B⁺) (1 + x) ∧
      HasAdicSum (span {(p : ACris p C)}) (fun n ↦ (-1) ^ n * (n.factorial : ACris p C) *
        (dividedPowersACris p C).dpow (n + 1) x) y := by
  obtain ⟨y, hy⟩ := (isAdicNull_factorial_mul fun n ↦
    (dividedPowersACris p C).dpow (n + 1) x).exists_hasAdicSum
  refine ⟨y, hy.eq_of_divPowCompletion (p := p) (B := B⁺) (ξ := xi p C) fun k ↦ ?_, hy⟩
  have hx' : (1 + x : B⁺) - 1 ∈ maximalIdeal B⁺ := by
    rw [add_sub_cancel_left, mem_maximalIdeal_bDeRhamPlus_iff, ← coe_thetaACris,
      RingHom.mem_ker.1 hx]
    rfl
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := adicLog_sub_logPartial_mem _ hx' n
  rw [logPartial_eq_sum_divPow, add_sub_cancel_left] at h
  have h1 : maximalIdeal B⁺ = span {algebraMap W♭ B⁺ (xi p C)} :=
    maximalIdeal_bDeRhamPlus_eq_span_xi
  rw [← h1]
  refine Ideal.pow_le_pow_right (hn.trans n.le_succ) ?_
  convert h using 3 with j
  push_cast
  rw [coe_dividedPowersACris_dpow p C hx]

/-- `φ (log (1 + x)) = log (1 + φ(x))` in `A_cris`, if `x` and `φ(x)` are in the kernel of `θ`. -/
theorem frobeniusACris_log {x y z : ACris p C} (hx : x ∈ RingHom.ker (thetaACris p C))
    (hφx : frobeniusACris p C x ∈ RingHom.ker (thetaACris p C))
    (hy : (y : B⁺) = adicLog (maximalIdeal B⁺) (1 + x))
    (hz : (z : B⁺) = adicLog (maximalIdeal B⁺) (1 + frobeniusACris p C x)) :
    frobeniusACris p C y = z := by
  obtain ⟨y', hy', hy1⟩ := exists_hasAdicSum_log hx
  obtain ⟨z', hz', hz1⟩ := exists_hasAdicSum_log hφx
  obtain rfl : y = y' := Subtype.ext (hy.trans hy'.symm)
  obtain rfl : z = z' := Subtype.ext (hz.trans hz'.symm)
  have hφ : span {(p : ACris p C)} ≤ (span {(p : ACris p C)}).comap (frobeniusACris p C) :=
    (span_singleton_le_iff_mem _).2 (by simp)
  refine (hy1.map (frobeniusACris p C) hφ).unique ?_
  convert hz1 using 2 with n
  have h : frobeniusACris p C ((dividedPowersACris p C).dpow (n + 1) x) =
      (dividedPowersACris p C).dpow (n + 1) (frobeniusACris p C x) := by
    refine mul_left_cancel₀ (Nat.cast_ne_zero (R := ACris p C).2 (n + 1).factorial_ne_zero) ?_
    rw [DividedPowers.factorial_mul_dpow_eq_pow _ hφx, ← map_natCast (frobeniusACris p C),
      ← map_mul, DividedPowers.factorial_mul_dpow_eq_pow _ hx, map_pow]
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, h]

/-- If `ε` is in the Tate module, then `θ([ε] - 1) = 0`. -/
theorem wittToACris_teichmuller_sub_one_mem {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) :
    wittToACris p C (teichmuller p ε - 1) ∈ RingHom.ker (thetaACris p C) := by
  refine wittToACris_mem_ker p C ?_
  rw [map_sub, fontaineTheta_teichmuller, hε, map_one, sub_self]

theorem periodLog_eq_adicLog_one_add (ε : PreTilt (integers C) p) : periodLog ε =
    adicLog (maximalIdeal B⁺) (1 + (wittToACris p C (teichmuller p ε - 1) : B⁺)) := by
  rw [coe_wittToACris, map_sub, map_one, add_sub_cancel, periodLog]

/-- **The period `log [ε]` is in `A_cris`.** -/
theorem periodLog_mem_aCris {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) :
    periodLog ε ∈ ACris p C := by
  obtain ⟨y, hy, -⟩ := exists_hasAdicSum_log (wittToACris_teichmuller_sub_one_mem hε)
  rw [periodLog_eq_adicLog_one_add, ← hy]
  exact y.2

/-- **`φ(t) = p t`.** -/
theorem frobeniusACris_periodLog {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) :
    frobeniusACris p C ⟨periodLog ε, periodLog_mem_aCris hε⟩ =
      p * ⟨periodLog ε, periodLog_mem_aCris hε⟩ := by
  have hεp : (ε ^ p).untilt = 1 := by rw [map_pow, hε, one_pow]
  have h : frobeniusACris p C (wittToACris p C (teichmuller p ε - 1)) =
      wittToACris p C (teichmuller p (ε ^ p) - 1) := by
    rw [frobeniusACris_wittToACris, map_sub, map_one]
    rw [frobenius_eq_map_frobenius, WittVector.map_teichmuller, frobenius_def]
  have hmem := wittToACris_teichmuller_sub_one_mem hεp
  refine frobeniusACris_log (wittToACris_teichmuller_sub_one_mem hε) (h ▸ hmem)
    (periodLog_eq_adicLog_one_add ε) ?_
  rw [h, ← periodLog_eq_adicLog_one_add, periodLog_pow hε]
  push_cast
  rfl

/-! ### The Tate module -/

omit [IsAlgClosed C] in
/-- If `ε` generates the Tate module, then every element `ε'` of the Tate module is `ε ^ a` for some
`a ∈ ℤ_p`. -/
theorem IsTateGenerator.exists_untiltRoot_eq_pow {ε ε' : PreTilt (integers C) p}
    (hε : IsTateGenerator ε) (hε' : ε'.untilt = 1) :
    ∃ a : ℤ_[p], ∀ n, untiltRoot n ε' = untiltRoot n ε ^ (PadicInt.toZModPow n a).val := by
  have h (n : ℕ) : ∃ k < p ^ n, untiltRoot n ε ^ k = untiltRoot n ε' :=
    (hε n).eq_pow_of_pow_eq_one (by rw [untiltRoot_pow, hε'])
  choose k hk hkε using h
  have hsucc (n : ℕ) : ((p ^ n : ℕ) : ℤ) ∣ k (n + 1) - k n := by
    have h1 : untiltRoot n ε ^ k (n + 1) = untiltRoot n ε ^ k n := by
      rw [hkε n, ← untiltRoot_succ_pow, ← untiltRoot_succ_pow n ε', ← hkε (n + 1), pow_right_comm]
    have h2 : k (n + 1) % p ^ n = k n := by
      refine (hε n).pow_inj (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos n)) (hk n) ?_
      rw [← h1]
      nth_rw 1 [(hε n).eq_orderOf]
      exact pow_mod_orderOf _ _
    exact Nat.modEq_iff_dvd.1 (h2 ▸ Nat.mod_modEq _ _)
  have hdvd (n : ℕ) : (p : ℤ) ^ n ∣ (k (n + 1) : ℤ) - k n := by exact_mod_cast hsucc n
  refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n ↦ k n) p hdvd),
    fun n ↦ ?_⟩
  rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n ↦ k n) p hdvd, Int.cast_natCast,
    ZMod.val_natCast_of_lt (hk n), hkε]

/-- If `ε` generates the Tate module and `ε'` is in the Tate module, then `log [ε'] = a log [ε]` for
some `a ∈ ℤ_p`. -/
theorem IsTateGenerator.exists_periodLog_eq {ε ε' : PreTilt (integers C) p}
    (hε : IsTateGenerator ε) (hε' : ε'.untilt = 1) :
    ∃ a : ℤ_[p], periodLog ε' = algebraMap ℚ_[p] B⁺ a * periodLog ε := by
  obtain ⟨a, ha⟩ := hε.exists_untiltRoot_eq_pow hε'
  exact ⟨a, periodLog_eq_algebraMap_mul hε.untilt_eq_one a ha⟩

end TruthMines.Core.NumberTheory.PadicHodge
