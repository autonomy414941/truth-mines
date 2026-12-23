module

public import TruthMines.Core.NumberTheory.Arith.Local.Action
public import TruthMines.Core.NumberTheory.PadicHodge.CyclotomicPeriod

/-!
# Galois acts on the period `t` through the cyclotomic character

Let `C` be a complete, algebraically closed, ultrametric extension of `ℚ_p`. The map
`ε ↦ log [ε]` from compatible systems of `p`-power roots of unity to `B_dR⁺` is `ℤ_p`-linear
(`periodLog_eq_algebraMap_mul`). Hence a ring endomorphism of the ring of integers which raises
`p`-power roots of unity to the power `a ∈ ℤ_p` maps `t` to `a t`. For `C = ℂ_p` and `g` in the
absolute Galois group of `ℚ_p` this is Fontaine's formula `g t = χ(g) t`, where `χ` is the
cyclotomic character (`smul_periodLog`).

The proof does not use a topology on `B_dR⁺` finer than the `𝔪`-adic one. Multiplication by `p ^ m`
is invertible on `B_dR⁺`, so `p`-adic approximation only makes sense relative to the lattice
`W(𝒪♭)`: an element which is in `p ^ m W(𝒪♭) + 𝔪 ^ k` for every `m` is in `𝔪 ^ k`
(`mem_maximalIdeal_pow_of_forall_exists`).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local (integers norm_p_integers norm_p_integers_lt_one)

section General

variable {p : ℕ} [Fact p.Prime] {C : Type*} [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsAlgClosed C]

local notation "W♭" => WittVector p (PreTilt (integers C) p)
local notation "B⁺" => BDeRhamPlus (integers C) p
local notation "ι" => wittToBDeRhamPlus (integers C) p

theorem maximalIdeal_bDeRhamPlus_eq_span_xi : maximalIdeal B⁺ = span {ι (xi p C)} :=
  (irreducible_xi p C).maximalIdeal_eq

/-- An element of `W(𝒪♭)` whose image in `B_dR⁺` is in `𝔪 ^ k` is a multiple of `ξ ^ k`. -/
theorem exists_eq_xi_pow_mul {k : ℕ} {w : W♭} (hw : ι w ∈ maximalIdeal B⁺ ^ k) :
    ∃ v : W♭, w = xi p C ^ k * v := by
  induction k with
  | zero => exact ⟨w, by simp⟩
  | succ k ih =>
    obtain ⟨v, rfl⟩ := ih (Ideal.pow_le_pow_right k.le_succ hw)
    rw [maximalIdeal_bDeRhamPlus_eq_span_xi, span_singleton_pow, mem_span_singleton, map_mul,
      map_pow, pow_succ] at hw
    have h1 : ι (xi p C) ∣ ι v :=
      (mul_dvd_mul_iff_left (pow_ne_zero k (irreducible_xi p C).ne_zero)).1 hw
    have h2 : fontaineTheta (integers C) p v = 0 := by
      rw [← wittToBDeRhamPlus_mem_maximalIdeal_iff, maximalIdeal_bDeRhamPlus_eq_span_xi,
        mem_span_singleton]
      exact h1
    rw [← RingHom.mem_ker, ker_fontaineTheta_integers, mem_span_singleton] at h2
    obtain ⟨v', rfl⟩ := h2
    exact ⟨v', by rw [pow_succ, mul_assoc]⟩

/-- An element of `B_dR⁺` which is in `p ^ m W(𝒪♭) + 𝔪 ^ k` for every `m` is in `𝔪 ^ k`. -/
theorem mem_maximalIdeal_pow_of_forall_exists {k : ℕ} {y : B⁺}
    (h : ∀ m : ℕ, ∃ w : W♭, y - (p : B⁺) ^ m * ι w ∈ maximalIdeal B⁺ ^ k) :
    y ∈ maximalIdeal B⁺ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy : y ∈ maximalIdeal B⁺ ^ k :=
      ih fun m => (h m).imp fun w hw => Ideal.pow_le_pow_right k.le_succ hw
    have hξ := maximalIdeal_bDeRhamPlus_eq_span_xi (p := p) (C := C)
    have hξ0 : ι (xi p C) ^ k ≠ 0 := pow_ne_zero k (irreducible_xi p C).ne_zero
    obtain ⟨z, rfl⟩ : ι (xi p C) ^ k ∣ y := by
      rwa [hξ, span_singleton_pow, mem_span_singleton] at hy
    -- `θ z` is divisible by every power of `p` in `𝒪`
    have key (m : ℕ) : ∃ c : integers C, thetaDeRham (integers C) p C z = (p : C) ^ m * c := by
      obtain ⟨w, hw⟩ := h m
      have hpw : (p : B⁺) ^ m * ι w ∈ maximalIdeal B⁺ ^ k := by
        have := sub_mem hy (Ideal.pow_le_pow_right k.le_succ hw)
        rwa [sub_sub_cancel] at this
      have hw' : ι w ∈ maximalIdeal B⁺ ^ k :=
        (Ideal.unit_mul_mem_iff_mem _ (isUnit_natCast_bDeRhamPlus.pow m)).1 hpw
      obtain ⟨v, rfl⟩ := exists_eq_xi_pow_mul hw'
      have h1 : ι (xi p C) ^ k * ι (xi p C) ∣ ι (xi p C) ^ k * (z - (p : B⁺) ^ m * ι v) := by
        rw [hξ, span_singleton_pow, mem_span_singleton, pow_succ] at hw
        refine hw.trans (dvd_of_eq ?_)
        rw [map_mul, map_pow]
        ring
      have h2 : z - (p : B⁺) ^ m * ι v ∈ maximalIdeal B⁺ := by
        rw [hξ, mem_span_singleton]
        exact (mul_dvd_mul_iff_left hξ0).1 h1
      rw [mem_maximalIdeal_bDeRhamPlus_iff, map_sub, map_mul, map_pow, map_natCast,
        thetaDeRham_wittToBDeRhamPlus, sub_eq_zero] at h2
      exact ⟨fontaineTheta (integers C) p v, h2⟩
    have hz : thetaDeRham (integers C) p C z = 0 := by
      rw [← norm_le_zero_iff]
      have hp1 : ‖(p : C)‖ < 1 := norm_p_integers_lt_one p C
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : C)) hp1
      refine ge_of_tendsto' hlim fun m => ?_
      obtain ⟨c, hc⟩ := key m
      rw [hc, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) c.2
    rw [pow_succ]
    refine Ideal.mul_mem_mul ?_ (mem_maximalIdeal_bDeRhamPlus_iff.2 hz)
    rw [hξ, span_singleton_pow]
    exact mem_span_singleton_self _

/-- For `ε♯ = 1`, the multiple `k! log [ε]` is in `W(𝒪♭) + 𝔪 ^ (k + 1)`. -/
theorem exists_factorial_mul_periodLog_sub_mem {ε : PreTilt (integers C) p} (hε : ε.untilt = 1)
    (k : ℕ) : ∃ w : W♭, (k.factorial : B⁺) * periodLog ε - ι w ∈ maximalIdeal B⁺ ^ (k + 1) := by
  obtain ⟨w, hw⟩ := exists_factorial_mul_logPartial_eq ι k (teichmuller p ε - 1)
  refine ⟨w, ?_⟩
  rw [← hw, ← mul_sub, map_sub, map_one]
  exact Ideal.mul_mem_left _ _
    (adicLog_sub_logPartial_mem _ (wittToBDeRhamPlus_teichmuller_sub_one_mem hε) k)

omit [IsAlgClosed C] in
/-- If every member of the system `ε'` is the `a`-th power of the corresponding member of `ε`, then
`ε'` is the product of a natural power of `ε` and a `p ^ m`-th power, for every `m`. -/
theorem exists_eq_pow_mul_pow_of_untiltRoot_eq {ε ε' : PreTilt (integers C) p} (hε : ε.untilt = 1)
    (a : ℤ_[p])
    (h : ∀ n, untiltRoot n ε' = untiltRoot n ε ^ (PadicInt.toZModPow n a).val) (m : ℕ) :
    ∃ η : PreTilt (integers C) p, η.untilt = 1 ∧
      ε' = ε ^ (PadicInt.toZModPow m a).val * η ^ p ^ m := by
  set n := (PadicInt.toZModPow m a).val with hn
  obtain ⟨δ, hδ⟩ : ε ∣ 1 := dvd_iff_untilt_dvd.2 (by rw [hε, map_one])
  refine ⟨(frobeniusEquiv (PreTilt (integers C) p) p).symm^[m] (ε' * δ ^ n), ?_, ?_⟩
  · change untiltRoot m (ε' * δ ^ n) = 1
    rw [map_mul, map_pow, h m, ← mul_pow, ← map_mul, ← hδ, map_one, one_pow]
  · rw [iterate_frobeniusEquiv_symm_pow_p_pow, mul_left_comm, ← mul_pow, ← hδ, one_pow, mul_one]

/-- **`ℤ_p`-linearity of `ε ↦ log [ε]`.** If every member of the system `ε'` is the `a`-th power of
the corresponding member of `ε`, with `a ∈ ℤ_p`, then `log [ε'] = a log [ε]`. -/
theorem periodLog_eq_algebraMap_mul {ε ε' : PreTilt (integers C) p} (hε : ε.untilt = 1) (a : ℤ_[p])
    (h : ∀ n, untiltRoot n ε' = untiltRoot n ε ^ (PadicInt.toZModPow n a).val) :
    periodLog ε' = algebraMap ℚ_[p] B⁺ a * periodLog ε := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_pow (maximalIdeal B⁺) fun k => ?_
  have hfac : IsUnit (k.factorial : B⁺) := by
    have h1 : (k.factorial : B⁺) = algebraMap ℚ B⁺ (k.factorial : ℚ) := by simp
    rw [h1]
    exact (IsUnit.mk0 _ (by exact_mod_cast k.factorial_ne_zero)).map _
  rw [← Ideal.unit_mul_mem_iff_mem _ hfac]
  refine mem_maximalIdeal_pow_of_forall_exists fun m => ?_
  obtain ⟨η, hη, rfl⟩ := exists_eq_pow_mul_pow_of_untiltRoot_eq hε a h m
  obtain ⟨b, hb⟩ := exists_eq_natCast_add a m
  obtain ⟨w₁, hw₁⟩ := exists_factorial_mul_periodLog_sub_mem hη k
  obtain ⟨w₂, hw₂⟩ := exists_factorial_mul_periodLog_sub_mem hε k
  set n := (PadicInt.toZModPow m a).val with hn
  have hεn : (ε ^ n).untilt = 1 := by rw [map_pow, hε, one_pow]
  have hηp : (η ^ p ^ m).untilt = 1 := by rw [map_pow, hη, one_pow]
  have ha : algebraMap ℚ_[p] B⁺ (a : ℚ_[p]) = n + (p : B⁺) ^ m * ι (padicIntToWitt p _ b) := by
    rw [algebraMap_padicInt_bDeRhamPlus, hb]
    simp only [map_add, map_mul, map_pow, map_natCast]
  refine ⟨w₁ - padicIntToWitt p _ b * w₂, ?_⟩
  have key : (k.factorial : B⁺) * (periodLog (ε ^ n * η ^ p ^ m) -
        algebraMap ℚ_[p] B⁺ (a : ℚ_[p]) * periodLog ε) -
        (p : B⁺) ^ m * ι (w₁ - padicIntToWitt p _ b * w₂) =
      (p : B⁺) ^ m * ((k.factorial : B⁺) * periodLog η - ι w₁) -
        (p : B⁺) ^ m * ι (padicIntToWitt p _ b) * ((k.factorial : B⁺) * periodLog ε - ι w₂) := by
    rw [periodLog_mul hεn hηp, periodLog_pow hε, periodLog_pow hη, ha, map_sub, map_mul]
    push_cast
    ring
  rw [key]
  exact sub_mem (Ideal.mul_mem_left _ _ hw₁) (Ideal.mul_mem_left _ _ hw₂)

/-- The logarithm `log [ε]` is functorial. -/
theorem bDeRhamPlusMap_periodLog (f : integers C →+* integers C) {ε : PreTilt (integers C) p}
    (hε : ε.untilt = 1) : bDeRhamPlusMap p f (periodLog ε) = periodLog (tiltMap p f ε) := by
  have hf : maximalIdeal B⁺ ≤ (maximalIdeal B⁺).comap (bDeRhamPlusMap p f) := by
    rw [maximalIdeal_bDeRhamPlus_eq_span_xi, span_singleton_le_iff_mem, mem_comap,
      ← maximalIdeal_bDeRhamPlus_eq_span_xi, bDeRhamPlusMap_wittToBDeRhamPlus,
      wittToBDeRhamPlus_mem_maximalIdeal_iff, fontaineTheta_wittMap]
    have h : fontaineTheta (integers C) p (xi p C) = 0 := by
      rw [← RingHom.mem_ker, ker_fontaineTheta_integers]
      exact mem_span_singleton_self _
    rw [h, map_zero]
  rw [periodLog, map_adicLog _ (bDeRhamPlusMap p f) hf
    (wittToBDeRhamPlus_teichmuller_sub_one_mem hε), bDeRhamPlusMap_wittToBDeRhamPlus,
    wittMap_teichmuller]
  rfl

/-- If `f` raises the members of the system `ε` to the power `a ∈ ℤ_p`, then the induced map of
`B_dR⁺` multiplies `log [ε]` by `a`. -/
theorem bDeRhamPlusMap_periodLog_eq_mul (f : integers C →+* integers C)
    {ε : PreTilt (integers C) p} (hε : ε.untilt = 1) (a : ℤ_[p])
    (h : ∀ n, f (untiltRoot n ε) = untiltRoot n ε ^ (PadicInt.toZModPow n a).val) :
    bDeRhamPlusMap p f (periodLog ε) = algebraMap ℚ_[p] B⁺ a * periodLog ε := by
  rw [bDeRhamPlusMap_periodLog f hε]
  exact periodLog_eq_algebraMap_mul hε a fun n => by rw [untiltRoot_tiltMap, h]

end General

section Galois

open TruthMines.Core.NumberTheory.Arith.Local
open scoped TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

/-- The map `θ : B_dR⁺ → ℂ_p` commutes with the absolute Galois group of `ℚ_p`. -/
theorem thetaDeRham_smul_cp (g : GQp p) (x : BDeRhamPlus (integers ℂ_[p]) p) :
    thetaDeRham (integers ℂ_[p]) p ℂ_[p] (g • x) = g • thetaDeRham (integers ℂ_[p]) p ℂ_[p] x :=
  thetaDeRham_smul (fun _ _ => rfl) g x

/-- **Fontaine's formula `g t = χ(g) t`**: the absolute Galois group of `ℚ_p` acts on the period
`t = log [ε]` through the cyclotomic character. -/
theorem smul_periodLog (g : GQp p) {ε : PreTilt (integers ℂ_[p]) p} (hε : ε.untilt = 1) :
    g • periodLog ε =
      algebraMap ℚ_[p] (BDeRhamPlus (integers ℂ_[p]) p) (cyc p g : ℤ_[p]) * periodLog ε := by
  refine bDeRhamPlusMap_periodLog_eq_mul _ hε _ fun n => Subtype.ext ?_
  refine cyc_spec_cp g (n := n) ?_
  have h := untiltRoot_pow n ε
  rw [hε] at h
  exact congrArg Subtype.val h

variable (p) in
/-- `B_dR⁺` has a uniformizer on which the absolute Galois group of `ℚ_p` acts through the
cyclotomic character. -/
theorem exists_irreducible_smul_eq_cyc_mul :
    ∃ t : BDeRhamPlus (integers ℂ_[p]) p, Irreducible t ∧ ∀ g : GQp p,
      g • t = algebraMap ℚ_[p] (BDeRhamPlus (integers ℂ_[p]) p) (cyc p g : ℤ_[p]) * t := by
  obtain ⟨ε, hε⟩ := exists_isTateGenerator p ℂ_[p]
  exact ⟨periodLog ε, irreducible_periodLog hε, fun g => smul_periodLog g hε.untilt_eq_one⟩

end Galois

end TruthMines.Core.NumberTheory.PadicHodge
