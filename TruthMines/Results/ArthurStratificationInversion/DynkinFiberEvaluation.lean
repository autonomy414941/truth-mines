-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.BinomialMoment
import Mathlib.Tactic

/-! Evaluation of all complementary root-power fibers in the prime-power grid. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- A positive separator exponent and its quotient by the block width. -/
theorem dynkin_separator_exponent (a b₀ : ℕ) (ha : 0 < a) (s : Fin (b₀ - 1)) :
    let p := a * b₀ - (s.1 + 1) * a
    0 < p ∧ p < a * b₀ ∧ a ∣ p ∧ p / a = b₀ - 1 - s.1 := by
  have hs : s.1 + 1 < b₀ := by have := s.isLt; omega
  have hp : a * b₀ - (s.1 + 1) * a = (b₀ - (s.1 + 1)) * a := by
    rw [Nat.mul_comm a b₀, Nat.sub_mul]
  change 0 < a * b₀ - (s.1 + 1) * a ∧ _ ∧ _ ∧ _
  rw [hp]
  refine ⟨Nat.mul_pos (by omega) ha, ?_, Nat.dvd_mul_left _ _, ?_⟩
  · rw [Nat.mul_comm (b₀ - (s.1 + 1))]
    exact Nat.mul_lt_mul_of_pos_left (by omega) ha
  · rw [Nat.mul_div_cancel _ ha]
    omega

/-- Every positive separator exponent is represented by a unique index. -/
theorem exists_dynkin_separator_index (a b₀ p : ℕ) (_ha : 0 < a)
    (hp₀ : 0 < p) (hpN : p < a * b₀) (hd : a ∣ p) :
    ∃ s : Fin (b₀ - 1), p = a * b₀ - (s.1 + 1) * a := by
  obtain ⟨k, hk⟩ := hd
  have hk₀ : 0 < k := by
    by_contra! h
    have hkz : k = 0 := by omega
    simp [hkz] at hk
    omega
  have hkb : k < b₀ := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  let s : Fin (b₀ - 1) := ⟨b₀ - k - 1, by omega⟩
  refine ⟨s, ?_⟩
  have hs : s.1 + 1 = b₀ - k := by simp [s]; omega
  rw [hs, hk, Nat.mul_comm a b₀, ← Nat.sub_mul, Nat.sub_sub_self hkb.le, Nat.mul_comm]

/-- The frequency character on a nonseparator column is zero. -/
theorem dynkinFrequency_power_zero (a b₀ q k : ℕ) (ζ : Fin (b₀ - 1) → ℤ)
    (p : ℕ) (hp₀ : 0 < p) (hpN : p < a * b₀) (hd : ¬ a ∣ p) :
    frequencyPairing (M := q * k)
      (dynkinTwoEmbed a b₀ (fun s => (k : ℤ) * ζ s))
      (powerColumn (a * b₀) (q * k) p hp₀ hpN) = 0 := by
  rw [frequencyPairing_powerColumn, dynkinTwoEmbed_power_zero a b₀ _ p hp₀ hpN hd]
  simp

/-- The separator value is the inflation of the signed residue-field coordinate. -/
theorem dynkinFrequency_power_separator (a b₀ q k : ℕ) (ha : 0 < a)
    (ζ : Fin (b₀ - 1) → ℤ) (s : Fin (b₀ - 1))
    (hp₀ : 0 < a * b₀ - (s.1+1)*a)
    (hpN : a * b₀ - (s.1+1)*a < a * b₀) :
    frequencyPairing (M := q * k)
      (dynkinTwoEmbed a b₀ (fun s => (k : ℤ) * ζ s))
      (powerColumn (a * b₀) (q * k) (a * b₀ - (s.1+1)*a) hp₀ hpN) =
      inflateResidue q k (signedSeparator (q := q) (a := a) ζ s) := by
  have hl : (s.1+1)*a ≤ a*b₀ := by
    rw [Nat.mul_comm (s.1+1)]
    exact Nat.mul_le_mul_left a (by have := s.isLt; omega)
  have hp : a*b₀-1-(a*b₀-(s.1+1)*a)+1 = (s.1+1)*a := by omega
  rw [frequencyPairing_powerColumn, dynkinTwoEmbed_power_separator a b₀ ha _ s hp₀ hpN, hp]
  have hs : signedSeparator (q := q) (a := a) ζ s =
      (((-1 : ℤ) ^ ((s.1+1)*a) * ζ s : ℤ) : ZMod q) := by simp [signedSeparator]
  rw [hs, inflateResidue_intCast]
  push_cast
  ring

/-- The signed binomial moment equals the separator coordinate precisely under the
geometric-ratio condition. -/
theorem binomialMoment_at_separator (a b₀ q : ℕ) [Fact (1 < q)]
    (ha : 0 < a) (hb : 2 ≤ b₀)
    (ζ : Fin (b₀ - 1) → ℤ) (t : (ZMod q)ˣ) (s : Fin (b₀ - 1)) :
    let z := signedSeparator (q := q) (a := a) ζ
    let last : Fin (b₀ - 1) := ⟨b₀ - 2, by omega⟩
    binomialMoment a ha.ne' t (z last * (↑t⁻¹ : ZMod q))
      (AdjoinRoot.root (binomialRelation a t) ^ (a*b₀-(s.1+1)*a)) =
      (t : ZMod q) ^ (b₀ - 2 - s.1) * z last := by
  let z := signedSeparator (q := q) (a := a) ζ
  let last : Fin (b₀ - 1) := ⟨b₀ - 2, by omega⟩
  obtain ⟨hp₀, hpN, hpdiv, hpq⟩ := dynkin_separator_exponent a b₀ ha s
  change binomialMoment a ha.ne' t (z last * (↑t⁻¹ : ZMod q))
      (AdjoinRoot.root (binomialRelation a t) ^ (a*b₀-(s.1+1)*a)) = _
  rw [binomialMoment_pow a ha, ite_eq_left hpdiv, hpq]
  rw [show b₀ - 1 - s.1 = b₀ - 2 - s.1 + 1 by have := s.isLt; omega, pow_succ]
  calc
    _ = ((t : ZMod q) ^ (b₀ - 2 - s.1)) * z last * ((t : ZMod q) * ↑t⁻¹) := by ring
    _ = _ := by simp [z, last]

/-- Each surviving binomial fiber is determined by the signed geometric-ratio condition.
This evaluates the whole affine fiber, not just a representative polynomial. -/
theorem dynkinFiber_eval (a b₀ q M : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b₀)
    (hq : q.Prime) [Fact q.Prime] [NeZero M] (hM : M = q * q ^ (a - 1))
    (ζ : Fin (b₀ - 1) → ℤ) (c : ℤ) (t : (ZMod q)ˣ) :
    let J := modMonicIdeal q (binomialRelation a t)
    let z := signedSeparator (q := q) (a := a) ζ
    let first : Fin (b₀ - 1) := ⟨0, by omega⟩
    let last : Fin (b₀ - 1) := ⟨b₀ - 2, by omega⟩
    (∑ β : Fin (a*b₀-1) → ZMod M,
      if steinbergCharPoly (a*b₀) (zmodLiftVec (a*b₀) M β) c ∈ J
      then ZMod.stdAddChar
        (-frequencyPairing (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a - 1)) * ζ s)) β)
      else 0) =
      if dynkinRatioProfile z t then
        (M : ℂ) ^ (a*b₀-2) *
          ZMod.stdAddChar (z first * (t : ZMod q) +
            (-1 : ZMod q) ^ (a*b₀) * (c : ZMod q) * z last * (↑t⁻¹ : ZMod q))
      else 0 := by
  classical
  subst M
  let k := q ^ (a - 1)
  let M := q * k
  let N := a*b₀
  let P := binomialRelation a t
  let J := modMonicIdeal q P
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let r := AdjoinRoot.root P
  let E := modMonicEquiv q P
  let z := signedSeparator (q := q) (a := a) ζ
  let first : Fin (b₀ - 1) := ⟨0, by omega⟩
  let last : Fin (b₀ - 1) := ⟨b₀ - 2, by omega⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have : NeZero k := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hP : P.Monic := binomialRelation_monic a (by omega) t
  have hdeg : P.natDegree = a := binomialRelation_natDegree a t
  have hN : a < N := by have := Nat.mul_le_mul_left a hb; omega
  have hq0 : (q : A) = 0 := modMonic_char_annihilation q P
  have hMa : (M : A) = 0 := by rw [show M=q*k from rfl, Nat.cast_mul, hq0, zero_mul]
  let f := quotientCoeffMap N M J hMa
  let ξ := dynkinTwoEmbed a b₀ (fun s => (k : ℤ) * ζ s)
  let g := frequencyPairing (M := M) ξ
  have hfs : Function.Surjective f :=
    modMonic_quotientCoeffMap_surjective N M q P hP
      (binomialRoot_isUnit (by omega) t) (by rw [hdeg]; exact hN) hMa
  let L := binomialMoment a (by omega : a ≠ 0) t (z last * (↑t⁻¹ : ZMod q))
  let ell := (inflateResidue q k).comp (L.toAddMonoidHom.comp E.toAddEquiv.toAddMonoidHom)
  have hE : E x = r := modMonicEquiv_root q P
  have hEll (p : ℕ) (hp₀ : 0 < p) (hpN : p < N) :
      ell (f (powerColumn N M p hp₀ hpN)) = inflateResidue q k (L (r ^ p)) := by
    change inflateResidue q k (L (E (f (powerColumn N M p hp₀ hpN)))) = _
    rw [show f (powerColumn N M p hp₀ hpN) = x ^ p from
      quotientCoeffMap_powerColumn N M J hMa p hp₀ hpN, map_pow, hE]
  have hZeroPower (p : ℕ) (hp₀ : 0 < p) (hpN : p < N) (hd : ¬ a ∣ p) :
      ell (f (powerColumn N M p hp₀ hpN)) = g (powerColumn N M p hp₀ hpN) := by
    rw [hEll, show L (r ^ p) = 0 by
      dsimp [L, r, P]; rw [binomialMoment_pow _ (by omega), ite_eq_right hd], map_zero]
    exact (dynkinFrequency_power_zero a b₀ q k ζ p hp₀ hpN hd).symm
  have hSep (s : Fin (b₀ - 1)) :
      let p := N-(s.1+1)*a
      ∀ (hp₀ : 0 < p) (hpN : p < N),
        ell (f (powerColumn N M p hp₀ hpN)) =
          inflateResidue q k ((t : ZMod q) ^ (b₀-2-s.1) * z last) ∧
        g (powerColumn N M p hp₀ hpN) = inflateResidue q k (z s) := by
    intro p hp₀ hpN
    constructor
    · rw [hEll]
      congr 1
      exact binomialMoment_at_separator a b₀ q (by omega) hb ζ t s
    · exact dynkinFrequency_power_separator a b₀ q k (by omega) ζ s hp₀ hpN
  have hcard : Nat.card A = M := by
    rw [show A = (ℤ[X] ⧸ modMonicIdeal q P) from rfl, card_modMonicIdeal q P hP, hdeg]
    dsimp [M, k]
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hcKer : Nat.card f.ker = M ^ (N - 2) := by
    have hc := AddSubgroup.card_ker_mul_card_of_surjective hfs
    rw [hcard, Nat.card_fun] at hc
    simp only [Nat.card_fin, Nat.card_zmod] at hc
    have hMp : 0 < M := Nat.mul_pos hq.pos (pow_pos hq.pos _)
    apply Nat.eq_of_mul_eq_mul_right hMp
    rw [hc, ← pow_succ]
    congr 1
    omega
  let y := -(x ^ N + (-1 : A) ^ N * (c : A))
  change (∑ β : Fin (N-1) → ZMod M,
      if steinbergCharPoly N (zmodLiftVec N M β) c ∈ J then
        ZMod.stdAddChar (-g β) else 0) =
      if dynkinRatioProfile z t then _ else 0
  by_cases hp : dynkinRatioProfile z t
  · rw [ite_eq_left hp]
    have hfg : ell.comp f = g := by
      apply signedColumns_hom_ext
      intro i
      let p := N - 1 - i.1
      have hp₀ : 0 < p := by have := i.isLt; dsimp [p]; omega
      have hpN : p < N := by dsimp [p]; omega
      have hi : exponentIndex N p hp₀ hpN = i := by
        apply Fin.ext
        simp only [exponentIndex, p]
        have := i.isLt
        omega
      rw [← show powerColumn N M p hp₀ hpN = signedColumn N M i by rw [powerColumn, hi]]
      change ell (f (powerColumn N M p hp₀ hpN)) = g (powerColumn N M p hp₀ hpN)
      by_cases hd : a ∣ p
      · obtain ⟨s, hs⟩ := exists_dynkin_separator_index a b₀ p (by omega) hp₀ hpN hd
        have hse := hSep s (by omega) (by omega)
        have hZ := hp s
        change z s = (t : ZMod q) ^ (b₀-1-1-s.1) * z last at hZ
        have hZ' : z s = (t : ZMod q) ^ (b₀-2-s.1) * z last := by
          exact hZ
        have hh : ell (f (powerColumn N M (N-(s.1+1)*a) (by omega) (by omega))) =
            g (powerColumn N M (N-(s.1+1)*a) (by omega) (by omega)) := by
          rw [hse.1, hse.2, hZ']
        have hecol : powerColumn N M p hp₀ hpN =
            powerColumn N M (N-(s.1+1)*a) (by omega) (by omega) := by
          unfold powerColumn
          congr 1
          apply Fin.ext
          change N-1-p = N-1-(N-(s.1+1)*a)
          rw [hs]
        rw [hecol]
        exact hh
      · exact hZeroPower p hp₀ hpN hd
    simp_rw [steinberg_mem_iff_coeffFiber N M J hMa c]
    rw [← hfg]
    change (∑ β : Fin (N-1) → ZMod M,
        if f β = y then ZMod.stdAddChar ((-ell) (f β)) else 0) = _
    rw [finiteFiberSum_eq f (-ell) hfs y, hcKer, Nat.cast_pow]
    congr 1
    change ZMod.stdAddChar (-ell y) = _
    have hphase : -ell y = inflateResidue q k
        (z first * (t : ZMod q) + (-1 : ZMod q)^N * (c : ZMod q) * z last * ↑t⁻¹) := by
      have hEval : L (E (-y)) =
          z first * (t : ZMod q) + (-1 : ZMod q)^N * (c : ZMod q) * z last * ↑t⁻¹ := by
        rw [show -y = x ^ N + (-1 : A)^N * (c : A) by simp [y]]
        simp only [map_add, map_pow, map_mul, map_intCast]
        rw [hE]
        have hLpow : L (r ^ N) = (t : ZMod q) ^ (b₀ - 1) * z last := by
          dsimp [L, r, P]
          rw [binomialMoment_pow _ (by omega), ite_eq_left (Nat.dvd_mul_right _ _)]
          rw [Nat.mul_div_cancel_left _ (by omega : 0 < a)]
          conv_lhs => rw [show b₀ = b₀ - 1 + 1 by omega, pow_succ]
          calc
            _ = (t : ZMod q) ^ (b₀-1) * z last * ((t : ZMod q) * ↑t⁻¹) := by ring
            _ = _ := by rw [Units.mul_inv, mul_one]
        have hL1 : L 1 = z last * (↑t⁻¹ : ZMod q) := by
          have h0 := binomialMoment_pow a (by omega) t (z last * (↑t⁻¹ : ZMod q)) 0
          rw [pow_zero, ite_eq_left (dvd_zero a), Nat.zero_div, pow_zero, one_mul] at h0
          exact h0
        have hLscalar (v : ZMod q) : L (AdjoinRoot.of P v) = v * L 1 := by
          rw [← mul_one (AdjoinRoot.of P v)]
          exact rootLinearMoment_mul_scalar q P _ _ v 1
        have hC : (-1 : AdjoinRoot P)^N * (c : AdjoinRoot P) =
            AdjoinRoot.of P ((-1 : ZMod q)^N * (c : ZMod q)) := by simp
        rw [map_neg, map_one, hLpow, hC, hLscalar, hL1]
        have hzfirst := hp first
        change z first = (t : ZMod q) ^ (b₀-1-1-0) * z last at hzfirst
        have hpw : (t : ZMod q) ^ (b₀-1) =
            (t : ZMod q) ^ (b₀-1-1-0) * (t : ZMod q) := by
          rw [← pow_succ]
          congr 1
          omega
        rw [hzfirst, hpw]
        ring
      calc
        _ = inflateResidue q k (L (E (-y))) := by
          change -(inflateResidue q k (L (E y))) = _
          simp
        _ = _ := congrArg (inflateResidue q k) hEval
    rw [hphase, inflateResidue_stdChar]
  · rw [ite_eq_right hp]
    by_contra hnon
    have hk := ker_le_of_nonzero_idealFiber N M c ξ J hMa hnon
    let ell' := totalFiberFunctional f g hfs hk
    have hall (p : ℕ) (hp₀ : 0 < p) (hpa : p ≤ a) :
        ell (x ^ p) = ell' (x ^ p) := by
      have hpN : p < N := by omega
      rw [← quotientCoeffMap_powerColumn N M J hMa p hp₀ hpN]
      rw [show ell' (f (powerColumn N M p hp₀ hpN)) = g (powerColumn N M p hp₀ hpN) from
        totalFiberFunctional_apply f g hfs hk _]
      by_cases hh : p = a
      · have hs : N-(last.1+1)*a=a := by
          change a*b₀-(b₀-2+1)*a=a
          rw [Nat.mul_comm a b₀, ← Nat.sub_mul, show b₀-(b₀-2+1)=1 by omega, one_mul]
        have hse := hSep last (by omega) (by omega)
        have hs' : b₀-2-last.1=0 := by simp [last]
        rw [hs'] at hse
        have hEq : ell (f (powerColumn N M (N-(last.1+1)*a) (by omega) (by omega))) =
            g (powerColumn N M (N-(last.1+1)*a) (by omega) (by omega)) := by
          rw [hse.1,hse.2]; simp
        have hecol : powerColumn N M p hp₀ hpN =
            powerColumn N M (N-(last.1+1)*a) (by omega) (by omega) := by
          unfold powerColumn
          congr 1
          apply Fin.ext
          change N-1-p = N-1-(N-(last.1+1)*a)
          rw [hh, hs]
        rw [hecol]
        exact hEq
      · have hd : ¬ a ∣ p := fun h => hh (le_antisymm hpa (Nat.le_of_dvd hp₀ h))
        exact hZeroPower p hp₀ hpN hd
    have hs := modMonic_digitCombination_surjective q P hP (binomialRoot_isUnit (by omega) t)
    have hs' : Function.Surjective (digitCombination (fun i : Fin a => x ^ (i.1+1)) q) := by
      have hs0 : P.natDegree = a := hdeg
      exact hs0 ▸ hs
    have heq : ell = ell' := by
      apply AddMonoidHom.ext
      intro y
      obtain ⟨w, rfl⟩ := hs' y
      simp only [digitCombination, integerCombination_apply, map_sum, map_zsmul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hall (i.1+1) (by omega) (by have := i.isLt; omega)]
    apply hp
    intro s
    have hp₀ : 0 < N-(s.1+1)*a := (dynkin_separator_exponent a b₀ (by omega) s).1
    have hpN : N-(s.1+1)*a < N := (dynkin_separator_exponent a b₀ (by omega) s).2.1
    have hse := hSep s hp₀ hpN
    have hEq : ell (f (powerColumn N M (N-(s.1+1)*a) hp₀ hpN)) =
        g (powerColumn N M (N-(s.1+1)*a) hp₀ hpN) := by
      rw [heq]
      exact totalFiberFunctional_apply f g hfs hk _
    rw [hse.1, hse.2] at hEq
    have hZ := (inflateResidue_injective q k) hEq
    change z s = (t : ZMod q) ^ (b₀-1-1-s.1) * z last
    exact hZ.symm

/-- Every proper raw index divisor is excluded by the degree-a moment array. -/
theorem dynkinRaw_proper_zero (a b₀ q d : ℕ) [NeZero (q ^ a)]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (hq : q.Prime) (hd : d ∣ q ^ a)
    (hd₀ : d ≠ 0) (hne : d ≠ q ^ a)
    (ζ : Fin (b₀ - 1) → ℤ) (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s) (c : ℤ) :
    rawIdealFourierCoeff (a*b₀) (q^a) d c
      (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a-1)) * ζ s)) = 0 := by
  classical
  have hN : 1 ≤ a * b₀ := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have := finite_fourierIdealSupport (a*b₀) (q^a) hN c d hd₀
  let _ := Fintype.ofFinite (FourierIdealSupport (a*b₀) (q^a) c d)
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  apply Finset.sum_eq_zero
  intro J _
  by_contra h
  exact hne (dynkinFiber_full_degree a b₀ q d ha hb hq hd ζ hz c J.1 J.2.1 h).1

/-- The binomial relation parameter is an actual injective polynomial-ideal parameter. -/
theorem binomialIdeal_injective (a q : ℕ) [Fact (1 < q)] (ha : a ≠ 0) :
    Function.Injective (fun t : (ZMod q)ˣ => modMonicIdeal q (binomialRelation a t)) := by
  intro t u h
  have hP := modMonicIdeal_injective_monic q (binomialRelation_monic a ha t)
    (binomialRelation_monic a ha u) (by rw [binomialRelation_natDegree, binomialRelation_natDegree]) h
  have hcoef := congrArg (fun P : (ZMod q)[X] => P.coeff 0) hP
  apply Units.ext
  simpa [binomialRelation, coeff_sub, coeff_X_pow, ha] using hcoef

/-- All binomial parameters occur in the finite full-index support. -/
def dynkinIdealSupport (a b₀ q : ℕ) [Fact (1 < q)] [NeZero (q ^ a)]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (c : ℤ) (t : (ZMod q)ˣ) :
    FourierIdealSupport (a*b₀) (q^a) c (q^a) := by
  let P := binomialRelation a t
  let J := modMonicIdeal q P
  have hJ : Nat.card (ℤ[X] ⧸ J) = q ^ a := by
    rw [card_modMonicIdeal q P (binomialRelation_monic a (by omega) t), binomialRelation_natDegree]
  have hq0 := modMonic_char_annihilation q P
  have hM : ((q ^ a : ℕ) : ℤ[X] ⧸ J) = 0 := by
    rw [Nat.cast_pow, hq0, zero_pow (by omega : a ≠ 0)]
  have hfs := modMonic_quotientCoeffMap_surjective (a*b₀) (q^a) q P
    (binomialRelation_monic a (by omega) t) (binomialRoot_isUnit (by omega) t)
    (by rw [binomialRelation_natDegree]; have := Nat.mul_le_mul_left a hb; omega) hM
  let y := -((Ideal.Quotient.mk J X) ^ (a*b₀) + (-1 : ℤ[X] ⧸ J) ^ (a*b₀) * (c : ℤ[X] ⧸ J))
  exact ⟨J, hJ, (hfs y).choose,
    (steinberg_mem_iff_coeffFiber (a*b₀) (q^a) J hM c _).mpr (hfs y).choose_spec⟩

/-- The raw full-index transform is a finite signed-geometric-profile sum. -/
theorem dynkinRaw_full_eval (a b₀ q : ℕ) [Fact q.Prime] [NeZero (q ^ a)]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (hq : q.Prime)
    (ζ : Fin (b₀ - 1) → ℤ) (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s)
    (c : ℤ) :
    let z := signedSeparator (q := q) (a := a) ζ
    let first : Fin (b₀ - 1) := ⟨0, by omega⟩
    let last : Fin (b₀ - 1) := ⟨b₀-2, by omega⟩
    rawIdealFourierCoeff (a*b₀) (q^a) (q^a) c
      (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a-1)) * ζ s)) =
      ∑ t : (ZMod q)ˣ,
        if dynkinRatioProfile z t then
          ((q ^ a : ℕ) : ℂ) ^ (a*b₀-2) *
            ZMod.stdAddChar (z first * (t : ZMod q) +
              (-1 : ZMod q) ^ (a*b₀) * (c : ZMod q) * z last * (↑t⁻¹ : ZMod q))
        else 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have hN : 1 ≤ a * b₀ := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (by omega))
  have := finite_fourierIdealSupport (a*b₀) (q^a) hN c (q^a) (NeZero.ne _)
  let _ := Fintype.ofFinite (FourierIdealSupport (a*b₀) (q^a) c (q^a))
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  let e := dynkinIdealSupport a b₀ q ha hb c
  have hei : Function.Injective e := by
    intro s t h
    apply binomialIdeal_injective a q (by omega)
    change modMonicIdeal q (binomialRelation a s) = modMonicIdeal q (binomialRelation a t)
    exact congrArg Subtype.val h
  rw [sum_of_classified_support e hei]
  · apply Finset.sum_congr rfl
    intro t _
    have hM : q ^ a = q * q ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
    exact dynkinFiber_eval a b₀ q (q^a) ha hb hq hM ζ c t
  · intro J hJ
    obtain ⟨_, t, ht⟩ := dynkinFiber_binomial a b₀ q (q^a) ha hb hq (dvd_refl _)
      ζ hz c J.1 J.2.1 hJ
    refine ⟨t, Subtype.ext ?_⟩
    change modMonicIdeal q (binomialRelation a t) = J.1
    exact ht.symm

/-- Full reduced transform, before evaluating the signed geometric-profile sum. -/
theorem dynkinReduced_eval (a b₀ q : ℕ) [Fact q.Prime] [NeZero (q ^ a)]
    (ha : 2 ≤ a) (hb : 2 ≤ b₀) (hq : q.Prime)
    (ζ : Fin (b₀ - 1) → ℤ) (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s)
    (c : ℤ) :
    let z := signedSeparator (q := q) (a := a) ζ
    let first : Fin (b₀ - 1) := ⟨0, by omega⟩
    let last : Fin (b₀ - 1) := ⟨b₀-2, by omega⟩
    monogenicFourierCoeff (a*b₀) (q^a) c
      (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ) ^ (a-1)) * ζ s)) =
      ∑ t : (ZMod q)ˣ,
        if dynkinRatioProfile z t then
          ((q ^ a : ℕ) : ℂ) ^ (a*b₀-2) *
            ZMod.stdAddChar (z first * (t : ZMod q) +
              (-1 : ZMod q) ^ (a*b₀) * (c : ZMod q) * z last * (↑t⁻¹ : ZMod q))
        else 0 := by
  rw [monogenicFourierCoeff_eq_raw, Finset.sum_eq_single (q ^ a)]
  · rw [Nat.div_self (pow_pos hq.pos _), ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul]
    exact dynkinRaw_full_eval a b₀ q ha hb hq ζ hz c
  · intro d hd hne
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd₀ : d ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hd'
      exact pow_ne_zero _ hq.ne_zero hd'
    rw [dynkinRaw_proper_zero a b₀ q d ha hb hq hd' hd₀ hne ζ hz c, mul_zero]
  · intro h
    exact (h (Nat.mem_divisors_self _ (pow_ne_zero _ hq.ne_zero))).elim

/-- Rank-two Kloosterman notation agrees with the native additive-character sum. -/
theorem kloostermanSum_eq_stdChar (q : ℕ) [NeZero q] (m n : ℤ) :
    kloostermanSum q m n = ∑ t : (ZMod q)ˣ,
      ZMod.stdAddChar ((t : ZMod q) * (m : ZMod q) + (↑t⁻¹ : ZMod q) * (n : ZMod q)) := by
  unfold kloostermanSum
  apply Finset.sum_congr rfl
  intro t _
  rw [addCharMod_eq_std]
  congr 1
  simp

/-- The single complementary separator produces exactly the classical Kloosterman sum. -/
theorem dynkin_single_separator (a q : ℕ) (ha : 2 ≤ a) (hq : q.Prime)
    [NeZero q] [NeZero (q ^ a)] (c ζ₁ : ℤ) (hζ : ¬ (q : ℤ) ∣ ζ₁) :
    monogenicFourierCoeff (a*2) (q^a) c
      (dynkinTwoEmbed a 2 ![((q : ℤ) ^ (a-1)) * ζ₁]) =
      ((q : ℂ) ^ (2*a*(a-1))) * kloostermanSum q ζ₁ (c*ζ₁) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  rw [show (![((q : ℤ) ^ (a-1)) * ζ₁] : Fin (2-1) → ℤ) =
      (fun s => ((q : ℤ) ^ (a-1)) * (![ζ₁] : Fin (2-1) → ℤ) s) by
    funext i; fin_cases i; rfl]
  rw [dynkinReduced_eval a 2 q ha (by norm_num) hq ![ζ₁] ⟨0, hζ⟩ c,
    kloostermanSum_eq_stdChar]
  let z := signedSeparator (q := q) (a := a) (b₀ := 2) (![ζ₁] : Fin (2-1) → ℤ)
  have hprofile (t : (ZMod q)ˣ) : dynkinRatioProfile z t := by
    intro i
    fin_cases i
    simp
  simp only [show signedSeparator (q := q) (a := a) (b₀ := 2) ![ζ₁] = z from rfl,
    hprofile, ite_true, ← Finset.mul_sum, Nat.cast_pow]
  have hexp : a * (a*2-2) = 2*a*(a-1) := by
    rw [show a*2-2 = 2*(a-1) by omega]
    ring
  rw [← pow_mul, hexp]
  congr 1
  have hz : z (0 : Fin 1) = (-1 : ZMod q) ^ a * (ζ₁ : ZMod q) := by
    simp [z, signedSeparator]
  have hzall (i : Fin (2-1)) : z i = (-1 : ZMod q)^a * (ζ₁ : ZMod q) := by
    have hi : i=0 := by apply Fin.ext; have := i.isLt; omega
    rw [hi,hz]
  have hsign : (-1 : ZMod q) ^ (a*2) = 1 := by
    rw [Nat.mul_comm a 2, pow_mul, neg_one_sq, one_pow]
  rcases neg_one_pow_eq_or (ZMod q) a with hpos | hneg
  · apply Finset.sum_congr rfl
    intro t _
    congr 1
    simp only [hzall, hpos, hsign, one_mul, Int.cast_mul]
    ring
  · calc
      _ = ∑ t : (ZMod q)ˣ,
          ZMod.stdAddChar (((-t : (ZMod q)ˣ) : ZMod q) * (ζ₁ : ZMod q) +
            (↑(-t)⁻¹ : ZMod q) * ((c * ζ₁ : ℤ) : ZMod q)) := by
        apply Finset.sum_congr rfl
        intro t _
        congr 1
        have hinv : (↑(-t)⁻¹ : ZMod q) = -(↑t⁻¹ : ZMod q) := rfl
        simp only [hzall, hneg, hsign, one_mul, Int.cast_mul, Units.val_neg, hinv]
        ring
      _ = _ := Equiv.sum_comp (Equiv.neg ((ZMod q)ˣ))
        (fun t => ZMod.stdAddChar ((t : ZMod q) * (ζ₁ : ZMod q) +
          (↑t⁻¹ : ZMod q) * ((c * ζ₁ : ℤ) : ZMod q)))

/-- Nonzero integer separator coordinates are equivalent to nonzero signed residues. -/
theorem signedSeparator_ne_zero_iff (a q b₀ : ℕ) [Fact q.Prime] (ζ : Fin (b₀-1) → ℤ)
    (i : Fin (b₀-1)) :
    signedSeparator (q := q) (a := a) ζ i ≠ 0 ↔ ¬ (q : ℤ) ∣ ζ i := by
  unfold signedSeparator
  rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)),
    ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The alternating signs do not change the adjacent cross-product condition. -/
theorem signedSeparator_cross_iff (a q b₀ : ℕ) [Fact q.Prime] (ζ : Fin (b₀-1) → ℤ)
    (i : ℕ) (hi : i+2<b₀-1) :
    signedSeparator (q := q) (a := a) ζ ⟨i, by omega⟩ *
      signedSeparator (q := q) (a := a) ζ ⟨i+2, hi⟩ =
        signedSeparator (q := q) (a := a) ζ ⟨i+1, by omega⟩ ^ 2 ↔
      (q : ℤ) ∣ ζ ⟨i, by omega⟩ * ζ ⟨i+2, hi⟩ - ζ ⟨i+1, by omega⟩ ^ 2 := by
  let x : ZMod q := (ζ ⟨i, by omega⟩ : ZMod q)
  let y : ZMod q := (ζ ⟨i+1, by omega⟩ : ZMod q)
  let z : ZMod q := (ζ ⟨i+2, hi⟩ : ZMod q)
  have hs : (-1 : ZMod q)^((i+1)*a) * (-1)^((i+3)*a) = 1 := by
    rw [← pow_add, show (i+1)*a+(i+3)*a=2*((i+2)*a) by ring, pow_mul]
    simp
  have hs' : ((-1 : ZMod q)^((i+2)*a))^2 = 1 := by
    rw [←pow_mul, Nat.mul_comm _ 2, pow_mul]
    simp
  change ((-1 : ZMod q)^((i+1)*a)*x) * ((-1)^((i+3)*a)*z) =
      ((-1)^((i+2)*a)*y)^2 ↔ _
  rw [show ((-1 : ZMod q)^((i+1)*a)*x) * ((-1)^((i+3)*a)*z) = x*z by
    calc
      _ = ((-1 : ZMod q)^((i+1)*a)*(-1)^((i+3)*a))*(x*z) := by ring
      _ = _ := by rw [hs, one_mul]]
  rw [mul_pow, hs', one_mul, ← sub_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [x,y,z, Int.cast_sub, Int.cast_mul, Int.cast_pow]

/-- Precisely the nonzero geometric separator tuples satisfy the adjacent conditions. -/
theorem dynkinProfile_condition (a q b₀ : ℕ) [Fact q.Prime] (hb : 3 ≤ b₀)
    (ζ : Fin (b₀-1) → ℤ) (hz : ∃ i, ¬ (q : ℤ) ∣ ζ i) :
    (∃ t : (ZMod q)ˣ, dynkinRatioProfile (signedSeparator (q := q) (a := a) ζ) t) ↔
      (∀ s : Fin (b₀-1), ¬ (q : ℤ) ∣ ζ s) ∧
      (∀ i : ℕ, (hi : i+2<b₀-1) →
        (q : ℤ) ∣ ζ ⟨i, by omega⟩ * ζ ⟨i+2, hi⟩ - ζ ⟨i+1, by omega⟩^2) := by
  let z := signedSeparator (q := q) (a := a) ζ
  have hnon : ∃ i, z i ≠ 0 := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, (signedSeparator_ne_zero_iff a q b₀ ζ i).mpr hi⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i => (signedSeparator_ne_zero_iff a q b₀ ζ i).mp
      (dynkinRatioProfile_nonzero z t ht hnon i), ?_⟩
    intro i hi
    apply (signedSeparator_cross_iff a q b₀ ζ i hi).mp
    change z ⟨i, by omega⟩ * z ⟨i+2, hi⟩ = z ⟨i+1, by omega⟩ ^ 2
    rw [dynkinRatioProfile_adjacent z t ht i (by omega)]
    calc
      _ = z ⟨i+1, by omega⟩ * ((t : ZMod q) * z ⟨i+2, hi⟩) := by ring
      _ = _ := by rw [← dynkinRatioProfile_adjacent z t ht (i+1) (by omega), pow_two]
  · rintro ⟨hn, hc⟩
    obtain ⟨t, ht, _⟩ := dynkinRatioProfile_exists (by omega : 2 ≤ b₀-1) z
      (fun i => (signedSeparator_ne_zero_iff a q b₀ ζ i).mpr (hn i))
      (fun i hi => (signedSeparator_cross_iff a q b₀ ζ i hi).mpr (hc i hi))
    exact ⟨t, ht⟩

/-- The exponent count written in the original statement. -/
theorem dynkin_exponent_identity (a b₀ : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b₀) :
    a * (a*b₀-2) = (a*b₀-1)*(a-1)+(b₀-1)*(a-1)+(b₀-2) := by
  let N := a*b₀
  have hN : N = b₀*a := Nat.mul_comm _ _
  have hN₂ : 2 ≤ N := by have := Nat.mul_le_mul_left a hb; omega
  have hL : a*(N-2)+2*a=a*N := by
    rw [Nat.mul_comm 2 a, ←Nat.mul_add, Nat.sub_add_cancel hN₂]
  have hR1 : (N-1)*(a-1)+(a-1)=N*(a-1) := by
    rw [←Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hR2 : (b₀-1)*(a-1)+(a-1)=b₀*(a-1) := by
    rw [←Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ b₀)]
  have hR3 : N*(a-1)+N=N*a := by rw [←Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hR4 : b₀*(a-1)+b₀=N := by rw [←Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ a), ←hN]
  change a*(N-2)=(N-1)*(a-1)+(b₀-1)*(a-1)+(b₀-2)
  rw [Nat.mul_comm a N] at hL
  omega

/-- Simplify the phase of the unique signed geometric profile to the original
unsigned endpoint expression. -/
theorem dynkinProfile_phase (a q b₀ : ℕ) [Fact q.Prime] (hb : 3 ≤ b₀)
    (ζ : Fin (b₀-1) → ℤ) (t : (ZMod q)ˣ)
    (hp : dynkinRatioProfile (signedSeparator (q := q) (a := a) ζ) t)
    (hn : ∀ i, ¬ (q : ℤ) ∣ ζ i) (c : ℤ) :
    let z := signedSeparator (q := q) (a := a) ζ
    let first : Fin (b₀-1) := ⟨0, by omega⟩
    let last : Fin (b₀-1) := ⟨b₀-2, by omega⟩
    z first * (t : ZMod q) + (-1 : ZMod q)^(a*b₀) * (c : ZMod q) * z last * ↑t⁻¹ =
      ((ζ ⟨0, by omega⟩ ^ 2 * modInvRep q (ζ ⟨1, by omega⟩) +
        c * ζ ⟨b₀-2, by omega⟩ ^ 2 * modInvRep q (ζ ⟨b₀-3, by omega⟩) : ℤ) : ZMod q) := by
  let z := signedSeparator (q := q) (a := a) ζ
  let first : Fin (b₀-1) := ⟨0, by omega⟩
  let second : Fin (b₀-1) := ⟨1, by omega⟩
  let last : Fin (b₀-1) := ⟨b₀-2, by omega⟩
  let prev : Fin (b₀-1) := ⟨b₀-3, by omega⟩
  have hz (i : Fin (b₀-1)) : z i ≠ 0 := (signedSeparator_ne_zero_iff a q b₀ ζ i).mpr (hn i)
  have hbare (i : Fin (b₀-1)) : (ζ i : ZMod q) ≠ 0 :=
    fun h => hn i ((ZMod.intCast_zmod_eq_zero_iff_dvd (ζ i) q).mp h)
  have hf : z first = (t : ZMod q) * z second :=
    dynkinRatioProfile_adjacent z t hp 0 (by omega)
  have hl : z prev = (t : ZMod q) * z last := by
    have h := dynkinRatioProfile_adjacent z t hp (b₀-3) (by omega)
    convert h using 2
    congr 1
    apply Fin.ext
    change b₀-2=b₀-3+1
    omega
  have ht₁ : (t : ZMod q) = z first / z second := by
    apply (eq_div_iff (hz second)).mpr
    exact hf.symm
  have ht₂ : (↑t⁻¹ : ZMod q) = z last / z prev := by
    apply (eq_div_iff (hz prev)).mpr
    rw [hl, ← mul_assoc, Units.inv_mul, one_mul]
  have hsecond : z second = (ζ second : ZMod q) := by
    change (-1 : ZMod q)^((second.1+1)*a)*_ = _
    rw [show (second.1+1)*a = 2*a from rfl, pow_mul]
    simp
  have hzsq (i : Fin (b₀-1)) : z i ^ 2 = (ζ i : ZMod q)^2 := by
    change ((-1 : ZMod q)^((i.1+1)*a)*_)^2 = _
    rw [mul_pow, ←pow_mul, Nat.mul_comm _ 2, pow_mul]
    simp
  have hfirst : z first * (t : ZMod q) =
      (ζ first : ZMod q)^2 * (ζ second : ZMod q)⁻¹ := by
    rw [ht₁, div_eq_mul_inv, ← mul_assoc, ← pow_two, hzsq, hsecond]
  have hsign : (-1 : ZMod q)^(a*b₀) = (-1)^((prev.1+1)*a) := by
    have he : a*b₀ = (prev.1+1)*a + 2*a := by
      rw [← Nat.add_mul, Nat.mul_comm a b₀]
      congr 1
      dsimp [prev]
      omega
    rw [he, pow_add, pow_mul (-1 : ZMod q) 2]
    simp
  have hlast : (-1 : ZMod q)^(a*b₀) * (c : ZMod q) * z last * ↑t⁻¹ =
      (c : ZMod q) * (ζ last : ZMod q)^2 * (ζ prev : ZMod q)⁻¹ := by
    rw [ht₂, div_eq_mul_inv]
    calc
      _ = ((-1 : ZMod q)^(a*b₀) * (c : ZMod q)) * (z last)^2 * (z prev)⁻¹ := by ring
      _ = _ := by
        rw [hzsq, hsign]
        change ((-1 : ZMod q)^((prev.1+1)*a) * (c : ZMod q)) *
            (ζ last : ZMod q)^2 * ((-1 : ZMod q)^((prev.1+1)*a) * (ζ prev : ZMod q))⁻¹ = _
        field_simp [hbare prev, pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0))]
  change z first * (t : ZMod q) + (-1 : ZMod q)^(a*b₀) * (c : ZMod q) * z last * ↑t⁻¹ = _
  rw [hfirst, hlast]
  simp [first, second, last, prev, modInvRep]
  rfl

/-- All multiple complementary separators have the exact geometric-progression formula. -/
theorem dynkin_multiple_separators (a b₀ q : ℕ) (ha : 2 ≤ a) (hb : 3 ≤ b₀)
    (hq : q.Prime) [NeZero q] [NeZero (q ^ a)] (c : ℤ) (ζ : Fin (b₀-1) → ℤ)
    (hz : ∃ s, ¬ (q : ℤ) ∣ ζ s) :
    monogenicFourierCoeff (a*b₀) (q^a) c
      (dynkinTwoEmbed a b₀ (fun s => ((q : ℤ)^(a-1))*ζ s)) =
      if (∀ s : Fin (b₀ - 1), ¬ ((q : ℤ) ∣ ζ s)) ∧
            (∀ r : ℕ, (hr : r + 2 < b₀ - 1) →
              (q : ℤ) ∣ (ζ ⟨r, by omega⟩ * ζ ⟨r + 2, hr⟩ - (ζ ⟨r + 1, by omega⟩) ^ 2))
        then ((q : ℂ) ^ ((a * b₀ - 1) * (a - 1) + (b₀ - 1) * (a - 1) + (b₀ - 2))) *
            addCharMod q
              ((ζ ⟨0, by omega⟩) ^ 2 * modInvRep q (ζ ⟨1, by omega⟩) +
                c * (ζ ⟨b₀ - 2, by omega⟩) ^ 2 * modInvRep q (ζ ⟨b₀ - 3, by omega⟩))
        else 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  let z := signedSeparator (q := q) (a := a) ζ
  have hiff := dynkinProfile_condition a q b₀ hb ζ hz
  rw [dynkinReduced_eval a b₀ q ha (by omega) hq ζ hz c]
  by_cases hcond : (∀ s : Fin (b₀ - 1), ¬ ((q : ℤ) ∣ ζ s)) ∧
      (∀ r : ℕ, (hr : r + 2 < b₀ - 1) →
        (q : ℤ) ∣ (ζ ⟨r, by omega⟩ * ζ ⟨r + 2, hr⟩ - (ζ ⟨r + 1, by omega⟩) ^ 2))
  · rw [ite_eq_left hcond]
    obtain ⟨t, ht⟩ := hiff.mpr hcond
    have hnon : ∃ i, z i ≠ 0 := by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, (signedSeparator_ne_zero_iff a q b₀ ζ i).mpr hi⟩
    rw [Finset.sum_eq_single t]
    · rw [ite_eq_left ht, dynkinProfile_phase a q b₀ hb ζ t ht hcond.1 c,
        addCharMod_eq_std, Nat.cast_pow, ← pow_mul, dynkin_exponent_identity a b₀ ha (by omega)]
    · intro u _ hne
      apply ite_eq_right
      intro hu
      exact hne (dynkinRatioProfile_unique (by omega : 2 ≤ b₀-1) z u t hu ht hnon)
    · intro hn
      exact (hn (Finset.mem_univ t)).elim
  · rw [ite_eq_right hcond]
    apply Finset.sum_eq_zero
    intro t _
    apply ite_eq_right
    intro ht
    exact hcond (hiff.mp ⟨t, ht⟩)

end TruthMines.Results.ArthurStratificationInversion
