module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TruthMines.Core.NumberTheory.Arith.Local.CycloBasis
public import TruthMines.Core.NumberTheory.PadicHodge.PadicComplex

/-!
# Compatible systems of `p`-power roots of unity in the tilt

An element `ε` of the tilt with `ε♯ = 1` is a compatible system of `p`-power roots of unity. It is a
generator of the Tate module `ℤ_p(1)` if its `n`-th member is a primitive `p ^ n`-th root of unity
(`IsTateGenerator`).

For a generator `ε` put `ω = 1 + [ε^{1/p}] + ⋯ + [ε^{1/p}] ^ (p - 1)`, so that
`ω ([ε^{1/p}] - 1) = [ε] - 1`. If `ε` is in the tilt of the ring of integers of a complete
ultrametric extension of `ℚ_p`, then `ω` generates the kernel of Fontaine's map `θ`
(`ker_fontaineTheta_eq_span_cyclotomicOmega`). If the extension is also algebraically closed, then a
generator `ε` exists (`exists_isTateGenerator`).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector

section General

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

theorem untiltRoot_add_pow (m n : ℕ) (x : PreTilt R p) :
    untiltRoot (m + n) x ^ p ^ n = untiltRoot m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, ← add_assoc, untiltRoot_succ_pow, ih]

/-- `ε` is a compatible system of primitive `p ^ n`-th roots of unity, that is, a generator of the
Tate module `ℤ_p(1)`. -/
def IsTateGenerator (ε : PreTilt R p) : Prop := ∀ n, IsPrimitiveRoot (untiltRoot n ε) (p ^ n)

theorem isTateGenerator_iff {ε : PreTilt R p} :
    IsTateGenerator ε ↔ ε.untilt = 1 ∧ untiltRoot 1 ε ≠ 1 := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun h => ⟨?_, fun h1 => ?_⟩, fun ⟨h0, h1⟩ n => ?_⟩
  · simpa using h 0
  · have h2 := h 1
    rw [h1, pow_one] at h2
    exact hp.ne_one (h2.unique IsPrimitiveRoot.one)
  · rcases n with _ | n
    · simpa using h0
    · have h2 : ¬untiltRoot (n + 1) ε ^ p ^ n = 1 := by rwa [add_comm n 1, untiltRoot_add_pow]
      have h3 : untiltRoot (n + 1) ε ^ p ^ (n + 1) = 1 := (untiltRoot_pow _ _).trans h0
      rw [← orderOf_eq_prime_pow h2 h3]
      exact IsPrimitiveRoot.orderOf _

theorem IsTateGenerator.untilt_eq_one {ε : PreTilt R p} (h : IsTateGenerator ε) : ε.untilt = 1 :=
  (isTateGenerator_iff.1 h).1

theorem IsTateGenerator.ne_one {ε : PreTilt R p} (h : IsTateGenerator ε) : ε ≠ 1 := by
  rintro rfl
  exact (isTateGenerator_iff.1 h).2 (map_one _)

theorem isTateGenerator_pow {y : PreTilt R p} (hy : IsPrimitiveRoot y.untilt p) :
    IsTateGenerator (y ^ p) := by
  rw [isTateGenerator_iff, map_pow, map_pow, untiltRoot_succ_pow, untiltRoot_zero]
  exact ⟨hy.pow_eq_one, hy.ne_one (Fact.out : p.Prime).one_lt⟩

/-- The element `ω = 1 + [ε^{1/p}] + ⋯ + [ε^{1/p}] ^ (p - 1)` of `W(R♭)`. -/
noncomputable def cyclotomicOmega (ε : PreTilt R p) : WittVector p (PreTilt R p) :=
  ∑ i ∈ Finset.range p, teichmuller p ((frobeniusEquiv (PreTilt R p) p).symm ε) ^ i

omit [IsAdicComplete (span {(p : R)}) R] in
theorem cyclotomicOmega_mul (ε : PreTilt R p) :
    cyclotomicOmega ε * (teichmuller p ((frobeniusEquiv (PreTilt R p) p).symm ε) - 1) =
      teichmuller p ε - 1 := by
  rw [cyclotomicOmega, geom_sum_mul, ← map_pow, frobeniusEquiv_symm_pow_p]

theorem untilt_frobeniusEquiv_symm (ε : PreTilt R p) :
    ((frobeniusEquiv (PreTilt R p) p).symm ε).untilt = untiltRoot 1 ε := rfl

theorem untiltRoot_frobeniusEquiv_symm (n : ℕ) (ε : PreTilt R p) :
    untiltRoot n ((frobeniusEquiv (PreTilt R p) p).symm ε) = untiltRoot (n + 1) ε := by
  rw [untiltRoot_apply, untiltRoot_apply, Function.iterate_succ_apply]

variable [IsDomain R]

theorem fontaineTheta_cyclotomicOmega {ε : PreTilt R p} (hε : IsTateGenerator ε) :
    fontaineTheta R p (cyclotomicOmega ε) = 0 := by
  have h := hε 1
  rw [pow_one] at h
  simp only [cyclotomicOmega, map_sum, map_pow, fontaineTheta_teichmuller,
    untilt_frobeniusEquiv_symm]
  exact h.geom_sum_eq_zero (Fact.out : p.Prime).one_lt

theorem coeff_zero_cyclotomicOmega {ε : PreTilt R p} (hε : ε ≠ 1) :
    (cyclotomicOmega ε).coeff 0 = ((frobeniusEquiv (PreTilt R p) p).symm ε - 1) ^ (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have := isDomain_preTilt R p
  set y := (frobeniusEquiv (PreTilt R p) p).symm ε with hy
  have hy1 : y - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hε (by rw [← frobeniusEquiv_symm_pow_p (PreTilt R p) p ε, ← hy, h, one_pow])
  have h1 : (cyclotomicOmega ε).coeff 0 = ∑ i ∈ Finset.range p, y ^ i := by
    change constantCoeff (cyclotomicOmega ε) = _
    rw [cyclotomicOmega, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ i) (teichmuller_coeff_zero p y)
  refine mul_right_cancel₀ hy1 ?_
  rw [h1, geom_sum_mul, ← pow_succ, Nat.sub_add_cancel hp.one_le, sub_pow_char, one_pow]

end General

section Field

open TruthMines.Core.NumberTheory.Arith.Local (integers p_int_ne_zero dvd_iff_norm_le
  norm_p_integers_lt_one)

variable (p : ℕ) [Fact p.Prime] (C : Type*) [NormedField C] [IsUltrametricDist C]
  [NormedAlgebra ℚ_[p] C] [CompleteSpace C]

variable {p C} in
/-- For a generator `ε` of the Tate module, `(ε^{1/p} - 1) ^ (p - 1)` has the valuation of `p`. -/
theorem norm_untilt_frobeniusEquiv_symm_sub_one_pow {ε : PreTilt (integers C) p}
    (hε : IsTateGenerator ε) :
    ‖((frobeniusEquiv (PreTilt (integers C) p) p).symm ε - 1).untilt‖ ^ (p - 1) =
      ‖(p : integers C)‖ := by
  have hp := (Fact.out : p.Prime)
  set y := (frobeniusEquiv (PreTilt (integers C) p) p).symm ε with hy
  set ζ : integers C := untiltRoot 2 ε with hζ
  have hζ' : IsPrimitiveRoot (ζ : C) (p ^ (1 + 1)) :=
    (hε 2).map_of_injective (f := (integers C).subtype) Subtype.coe_injective
  have h1 : ‖ζ - 1‖ ^ (p * (p - 1)) = ‖(p : integers C)‖ := by
    have h := hζ'.ultra_norm_sub_one_pow
    rwa [Nat.totient_prime_pow_succ hp, pow_one] at h
  have hp1 := norm_p_integers_lt_one p C
  have hp0 : 0 < ‖(p : integers C)‖ := norm_pos_iff.2 (p_int_ne_zero p C)
  -- `ζ - 1` has larger norm than `p`
  have h2 : ‖(p : integers C)‖ < ‖ζ - 1‖ := by
    by_contra! hle
    have h3 : ‖ζ - 1‖ ^ (p * (p - 1)) ≤ ‖(p : integers C)‖ ^ (p * (p - 1)) :=
      pow_le_pow_left₀ (norm_nonneg _) hle _
    have h4 : 1 < p * (p - 1) := by
      have := hp.two_le
      calc 1 < p * 1 := by omega
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : ‖(p : integers C)‖ ^ (p * (p - 1)) < ‖(p : integers C)‖ :=
      pow_lt_self_of_lt_one₀ hp0 hp1 h4
    exact (h1.symm.le.trans h3).not_gt h5
  have h3 : untiltRoot 1 (y - 1) - (ζ - 1) ∈ span {(p : integers C)} := by
    rw [← Ideal.Quotient.eq, mk_untiltRoot, map_sub, map_sub, map_one, map_one, ← mk_untiltRoot,
      untiltRoot_frobeniusEquiv_symm]
  have h4 : ‖untiltRoot 1 (y - 1) - (ζ - 1)‖ ≤ ‖(p : integers C)‖ :=
    dvd_iff_norm_le.1 (mem_span_singleton.1 h3)
  have h5 : ‖untiltRoot 1 (y - 1)‖ = ‖ζ - 1‖ := by
    have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h4.trans_lt h2).ne
    rw [sub_add_cancel, max_eq_right (h4.trans_lt h2).le] at h
    exact h
  rw [← untiltRoot_pow 1 (y - 1), pow_one, norm_pow, h5, ← pow_mul, h1]

variable [IsAlgClosed C]

/-- If `C` is complete and algebraically closed, then the Tate module has a generator. -/
theorem exists_isTateGenerator : ∃ ε : PreTilt (integers C) p, IsTateGenerator ε := by
  have hp := (Fact.out : p.Prime)
  have := TruthMines.Core.NumberTheory.Arith.Local.charZero p C
  have : NeZero (p : C) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C p
  let ζ' : integers C := ⟨ζ, (hζ.norm_is_one hp.ne_zero).le⟩
  have hζ' : IsPrimitiveRoot ζ' p :=
    IsPrimitiveRoot.of_map_of_injective (f := (integers C).subtype) hζ Subtype.coe_injective
  obtain ⟨y, hy⟩ := untilt_surjective p C ζ'
  exact ⟨y ^ p, isTateGenerator_pow (hy ▸ hζ')⟩

variable {p C} in
omit [IsAlgClosed C] in
/-- **The cyclotomic generator of `ker θ`**: for a generator `ε` of the Tate module, the element
`ω = 1 + [ε^{1/p}] + ⋯ + [ε^{1/p}] ^ (p - 1)` generates the kernel of Fontaine's map. -/
theorem ker_fontaineTheta_eq_span_cyclotomicOmega {ε : PreTilt (integers C) p}
    (hε : IsTateGenerator ε) :
    RingHom.ker (fontaineTheta (integers C) p) = span {cyclotomicOmega ε} := by
  refine ker_fontaineTheta_eq_span_of_associated (p_int_ne_zero p C)
    (fontaineTheta_cyclotomicOmega hε) ?_
  have h : ‖((cyclotomicOmega ε).coeff 0).untilt‖ = ‖(p : integers C)‖ := by
    rw [coeff_zero_cyclotomicOmega hε.ne_one, map_pow, norm_pow,
      norm_untilt_frobeniusEquiv_symm_sub_one_pow hε]
  exact associated_of_dvd_dvd (dvd_iff_norm_le.2 h.ge) (dvd_iff_norm_le.2 h.le)

end Field

end TruthMines.Core.NumberTheory.PadicHodge
