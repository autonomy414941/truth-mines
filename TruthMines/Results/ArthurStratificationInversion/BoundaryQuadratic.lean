-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.FiberEvaluation
import Mathlib.Tactic

/-! The rank-four boundary of the universal Fourier support theorem. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- The genuine monic quadratic relation forced at the half-exponent boundary. -/
def boundaryRelation (o : ℕ) (s : ZMod o) : (ZMod o)[X] :=
  X ^ 2 - (C s * X + 1)

private theorem boundary_lower_degree (o : ℕ) [NeZero o] (s : ZMod o) :
    (C s * X + 1 : (ZMod o)[X]).degree < 2 := by
  exact (degree_add_le_of_degree_le (degree_C_mul_X_le s)
    (degree_one_le.trans (by norm_num))).trans_lt (by norm_num)

theorem boundaryRelation_monic (o : ℕ) [NeZero o] (s : ZMod o) :
    (boundaryRelation o s).Monic := monic_X_pow_sub (boundary_lower_degree o s)

theorem boundaryRelation_natDegree (o : ℕ) [Fact (1 < o)] (s : ZMod o) :
    (boundaryRelation o s).natDegree = 2 := by
  have hdeg : (boundaryRelation o s).degree = 2 := by
    unfold boundaryRelation
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact boundary_lower_degree o s),
      degree_X_pow]
    norm_num
  exact natDegree_eq_of_degree_eq_some hdeg

/-- The half-boundary diagonal moments force the actual quadratic quotient, not a formal
two-generator relaxation. -/
theorem boundaryFiber_classification (o : ℕ) [Fact (1 < o)] [NeZero (o * o)]
    (u c : ℤ) (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) = o)
    (J : Ideal ℤ[X]) (hJ : Nat.card (ℤ[X] ⧸ J) = o * o)
    (h : (∑ β : Fin 3 → ZMod (o * o),
      if steinbergCharPoly 4 (zmodLiftVec 4 (o * o) β) c ∈ J
      then ZMod.stdAddChar
        (-frequencyPairing (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) β) else 0) ≠ 0) :
    ∃ s : ZMod o, J = modMonicIdeal o (boundaryRelation o s) := by
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let m : ZMod (o * o) := -(((o : ℤ) * u : ℤ) : ZMod (o * o))
  let ξ := arthurDualEmbed 2 2 ![((o : ℤ) * u)]
  have hM : (o * o : ℕ) • (1 : A) = 0 := by
    rw [← hJ]
    exact card_nsmul_eq_zero'
  have hM' : ((o * o : ℕ) : A) = 0 := by simpa using hM
  let f := quotientCoeffMap 4 (o * o) J hM'
  let g := frequencyPairing (M := o * o) ξ
  have hk : f.ker ≤ g.ker := ker_le_of_nonzero_idealFiber 4 _ c ξ J hM' h
  have hm : addOrderOf m = o := by simpa [m] using hord
  have hdiag (i j : Fin 2) :
      frequencyPairing (M := o * o) ξ
        (powerColumn 4 (o * o) (i.1 + j.1 + 1) (by omega)
          (by have := i.isLt; have := j.isLt; omega)) =
        if i = j then m else 0 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [frequencyPairing_powerColumn, ξ, m, arthurDualEmbed, exponentIndex]
  have hrel (z : Fin 2 → ℤ)
      (hz : integerCombination (fun i : Fin 2 => x ^ (i.1 + 1)) z = 0) :
      ∀ i, (o : ℤ) ∣ z i :=
    powerDigitRelation_of_moments J hM' ξ hk (by norm_num : 2 < 4)
      (fun i => i.1) (by intro i j; have := i.isLt; have := j.isLt; omega)
      (fun _ => m) hdiag (fun _ => hm) z hz
  have hcard : Nat.card A = o ^ 2 := by simpa [pow_two] using hJ
  have : Finite A := (Nat.card_pos_iff.mp (by rw [hcard]; exact pow_pos (by have := Fact.out (p := 1 < o); omega) _)).2
  have hsurj := digitCombination_surjective (fun i : Fin 2 => x ^ (i.1 + 1)) hrel hcard
  have hO : (o : A) = 0 := by
    have ho := digitCombination_annihilation (fun i : Fin 2 => x ^ (i.1 + 1)) hrel hsurj (1 : A)
    simpa using ho
  have hx : IsUnit x := isUnit_of_positive_power_digits x hsurj
  have hsurj₀ := digitCombination_pow_surj x hx hsurj
  let v : Fin 2 → Fin 3 → ZMod (o * o) :=
    fun i => powerColumn 4 (o * o) (i.1 + 1) (by omega) (by have := i.isLt; omega)
  have hv (i : Fin 2) : f (v i) = x ^ (i.1 + 1) :=
    quotientCoeffMap_powerColumn 4 _ J hM' _ _ _
  have hfs : Function.Surjective f :=
    surjective_of_digitCombination_image f v (by simpa only [hv] using hsurj)
  let ell := totalFiberFunctional f g hfs hk
  have hL (t : ℕ) (ht₀ : 0 < t) (htN : t < 4) :
      ell (x ^ t) =
        (-1 : ZMod (o * o)) ^ (4 - 1 - t + 1) *
          (ξ (exponentIndex 4 t ht₀ htN) : ZMod (o * o)) := by
    rw [← quotientCoeffMap_powerColumn 4 _ J hM' t ht₀ htN]
    change totalFiberFunctional f g hfs hk
      (f (powerColumn 4 (o * o) t ht₀ htN)) = _
    rw [totalFiberFunctional_apply, show g = frequencyPairing (M := o * o) ξ from rfl,
      frequencyPairing_powerColumn]
  have hL₁ : ell x = m := by
    have h1 := hL 1 (by decide) (by decide)
    norm_num [ξ, m, arthurDualEmbed, exponentIndex] at h1 ⊢
    exact h1
  have hL₂ : ell (x ^ 2) = 0 := by
    simpa [ξ, arthurDualEmbed, exponentIndex] using hL 2 (by decide) (by decide)
  have hL₃ : ell (x ^ 3) = m := by
    simpa [ξ, m, arthurDualEmbed, exponentIndex] using hL 3 (by decide) (by decide)
  obtain ⟨z, hz⟩ := hsurj₀ (x ^ 2)
  have hz' : ((z 0).1 : ℤ) • (1 : A) + ((z 1).1 : ℤ) • x = x ^ 2 := by
    simpa [digitCombination, integerCombination_apply, Fin.sum_univ_two] using hz
  have hx3 : x ^ 3 = ((z 0).1 : ℤ) • x + ((z 1).1 : ℤ) • x ^ 2 := by
    calc
      x ^ 3 = x * x ^ 2 := by ring
      _ = x * (((z 0).1 : ℤ) • 1 + ((z 1).1 : ℤ) • x) := by rw [hz']
      _ = _ := by simp [zsmul_eq_mul, mul_add]; ring
  have hchar := congrArg ell hx3
  simp only [map_add, map_zsmul, hL₁, hL₂, hL₃, smul_zero, add_zero] at hchar
  have hz0 : (((z 0).1 : ℤ) - 1) • m = 0 := by rw [sub_zsmul, one_zsmul, ← hchar]; simp
  have hdvd : (o : ℤ) ∣ ((z 0).1 : ℤ) - 1 := by
    have hd : (addOrderOf m : ℤ) ∣ ((z 0).1 : ℤ) - 1 :=
      addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz0
    simpa only [hm] using hd
  have hlt : (((z 0).1 : ℤ) - 1).natAbs < (o : ℤ).natAbs := by
    have := (z 0).isLt
    have := Fact.out (p := 1 < o)
    simp only [Int.natAbs_natCast]
    omega
  have heq0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt
  have hz0' : (z 0).1 = 1 := by omega
  let s : ZMod o := ((z 1).1 : ℕ)
  refine ⟨s, eq_modMonicIdeal_of_relation o J hO (boundaryRelation o s)
    (boundaryRelation_monic o s) ?_ ?_⟩
  · simp [boundaryRelation, s]
    rw [hz0'] at hz'
    simp [zsmul_eq_mul, x] at hz'
    linear_combination -hz'
  · rw [boundaryRelation_natDegree]
    exact hcard

/-- The companion relation in the genuine root algebra. -/
theorem boundaryRoot_relation (o : ℕ) (s : ZMod o) :
    let P := boundaryRelation o s
    AdjoinRoot.root P ^ 2 = AdjoinRoot.of P s * AdjoinRoot.root P + 1 := by
  let P := boundaryRelation o s
  have h := AdjoinRoot.eval₂_root P
  change (X ^ 2 - (C s * X + 1)).eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) = 0 at h
  apply sub_eq_zero.mp
  simpa [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow] using h

theorem boundaryRoot_isUnit (o : ℕ) (s : ZMod o) :
    IsUnit (AdjoinRoot.root (boundaryRelation o s)) := by
  let P := boundaryRelation o s
  let x := AdjoinRoot.root P
  have hh : x * (x - AdjoinRoot.of P s) = 1 := by
    have h := boundaryRoot_relation o s
    change x ^ 2 = AdjoinRoot.of P s * x + 1 at h
    linear_combination h
  exact ⟨⟨x, x - AdjoinRoot.of P s, hh, (mul_comm _ _).trans hh⟩, rfl⟩

/-- The individual quadratic fiber has exactly o^4 points and the prescribed phase. -/
theorem boundaryFiber_eval (o : ℕ) [Fact (1 < o)] [NeZero (o * o)] (u c : ℤ)
    (s : ZMod o) :
    let J := modMonicIdeal o (boundaryRelation o s)
    (∑ β : Fin 3 → ZMod (o * o),
      if steinbergCharPoly 4 (zmodLiftVec 4 (o * o) β) c ∈ J
      then ZMod.stdAddChar
        (-frequencyPairing (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) β) else 0) =
      ((o : ℂ) ^ 4) * ZMod.stdAddChar (((c - 1 : ℤ) : ZMod o) * s * (u : ZMod o)) := by
  classical
  let P := boundaryRelation o s
  let J := modMonicIdeal o P
  let E := modMonicEquiv o P
  let x := AdjoinRoot.root P
  have hP : P.Monic := boundaryRelation_monic o s
  have hdeg : P.natDegree = 2 := boundaryRelation_natDegree o s
  have hO := modMonic_char_annihilation o P
  have hM : ((o * o : ℕ) : ℤ[X] ⧸ J) = 0 := by rw [Nat.cast_mul, hO, zero_mul]
  let f := quotientCoeffMap 4 (o * o) J hM
  let ξ := arthurDualEmbed 2 2 ![((o : ℤ) * u)]
  let g := frequencyPairing (M := o * o) ξ
  have hfs : Function.Surjective f :=
    modMonic_quotientCoeffMap_surjective 4 _ o P hP (boundaryRoot_isUnit o s)
      (by rw [hdeg]; norm_num) hM
  let mom : Fin P.natDegree → ZMod o :=
    fun i => if i.1 = 0 then s * (u : ZMod o) else -(u : ZMod o)
  let L := rootLinearMoment o P hP mom
  have hL₀ : L 1 = s * (u : ZMod o) := by
    have h0 := rootLinearMoment_pow o P hP mom ⟨0, by omega⟩
    simpa [mom, L, pow_zero] using h0
  have hL₁ : L x = -(u : ZMod o) := by
    have h1 := rootLinearMoment_pow o P hP mom ⟨1, by omega⟩
    simpa [mom, L, x] using h1
  have hrel : x ^ 2 = AdjoinRoot.of P s * x + 1 := boundaryRoot_relation o s
  have hLs (z : AdjoinRoot P) :
      L (AdjoinRoot.of P s * z) = s * L z :=
    rootLinearMoment_mul_scalar o P hP mom s z
  have hL₂ : L (x ^ 2) = 0 := by rw [hrel, map_add, hLs, hL₁, hL₀]; ring
  have hx₃ : x ^ 3 = AdjoinRoot.of P s * x ^ 2 + x := by
    linear_combination x * hrel
  have hL₃ : L (x ^ 3) = -(u : ZMod o) := by rw [hx₃, map_add, hLs, hL₂, hL₁, mul_zero, zero_add]
  have hx₄ : x ^ 4 = AdjoinRoot.of P s * x ^ 3 + x ^ 2 := by
    linear_combination x ^ 2 * hrel
  have hL₄ : L (x ^ 4) = -(s * (u : ZMod o)) := by rw [hx₄, map_add, hLs, hL₃, hL₂]; ring
  have hLc : L (c : AdjoinRoot P) = (c : ZMod o) * (s * (u : ZMod o)) := by
    rw [show (c : AdjoinRoot P) = AdjoinRoot.of P (c : ZMod o) * 1 by simp,
      rootLinearMoment_mul_scalar o P hP mom, hL₀]
  let ell := (inflateResidue o o).comp (L.toAddMonoidHom.comp E.toAddEquiv.toAddMonoidHom)
  have hfg : ell.comp f = g := by
    apply signedColumns_hom_ext
    intro i
    change inflateResidue o o (L (E (f (signedColumn 4 (o * o) i)))) =
      frequencyPairing ξ (signedColumn 4 (o * o) i)
    rw [show f (signedColumn 4 (o * o) i) =
        (Ideal.Quotient.mk J X) ^ (4 - 1 - (i : ℕ)) from
        quotientCoeffMap_signedColumn 4 (o * o) J hM i, map_pow,
      show E (Ideal.Quotient.mk J X) = x from modMonicEquiv_root o P,
      frequencyPairing_signedColumn]
    fin_cases i <;> norm_num [hL₁, hL₂, hL₃, ξ, arthurDualEmbed, inflateResidue_intCast]
  have hJ : Nat.card (ℤ[X] ⧸ J) = o ^ 2 := by
    rw [card_modMonicIdeal o P hP, hdeg]
  have hcKer : Nat.card f.ker = o ^ 4 := by
    have hc := AddSubgroup.card_ker_mul_card_of_surjective hfs
    rw [hJ, Nat.card_fun] at hc
    simp only [Nat.card_fin, Nat.card_zmod] at hc
    have hop : 0 < o ^ 2 := pow_pos (by have := Fact.out (p := 1 < o); omega) _
    apply Nat.eq_of_mul_eq_mul_right hop
    rw [hc]
    ring
  let y := -((Ideal.Quotient.mk J X) ^ (4 : ℕ) + (-1 : ℤ[X] ⧸ J) ^ (4 : ℕ) * (c : ℤ[X] ⧸ J))
  change (∑ β : Fin 3 → ZMod (o * o),
      if steinbergCharPoly 4 (zmodLiftVec 4 (o * o) β) c ∈ J
      then ZMod.stdAddChar (-g β) else 0) = _
  simp_rw [steinberg_mem_iff_coeffFiber 4 (o * o) J hM c]
  rw [← hfg]
  change (∑ β : Fin 3 → ZMod (o * o),
      if f β = y then ZMod.stdAddChar ((-ell) (f β)) else 0) = _
  rw [finiteFiberSum_eq f (-ell) hfs y, hcKer, Nat.cast_pow]
  congr 1
  change ZMod.stdAddChar (-ell y) = _
  have hphase : -ell y = inflateResidue o o (((c - 1 : ℤ) : ZMod o) * s * (u : ZMod o)) := by
    have hEval : L (E (-y)) = (((c - 1 : ℤ) : ZMod o) * s * (u : ZMod o)) := by
      rw [show -y = (Ideal.Quotient.mk J X) ^ 4 + (-1 : ℤ[X] ⧸ J) ^ 4 * (c : ℤ[X] ⧸ J) by simp [y]]
      norm_num
      rw [show E (Ideal.Quotient.mk J X) = x from modMonicEquiv_root o P]
      rw [hL₄, hLc]
      ring
    calc
      _ = inflateResidue o o (L (E (-y))) := by
        change -(inflateResidue o o (L (E y))) = _
        simp
      _ = _ := congrArg (inflateResidue o o) hEval
  rw [hphase, inflateResidue_stdChar]

/-- At the half boundary, all proper index divisors of the grid have zero raw transform. -/
theorem boundary_raw_proper_zero (o d : ℕ) [NeZero (o * o)] (u c : ℤ)
    (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) = o)
    (hd : d ∣ o * o) (hd₀ : d ≠ 0) (hne : d ≠ o * o) :
    rawIdealFourierCoeff 4 (o * o) d c (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) = 0 := by
  classical
  have := finite_fourierIdealSupport 4 (o * o) (by norm_num) c d hd₀
  let _ := Fintype.ofFinite (FourierIdealSupport 4 (o * o) c d)
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  apply Finset.sum_eq_zero
  intro J _
  by_contra h
  have hh := arthurFiber_order_sq_dvd (M := o * o) (a := 2) (b₀ := 2)
    (by norm_num) (by norm_num) hd ![((o : ℤ) * u)] c J.1 J.2.1 h 0
  change addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) ^ 2 ∣ d at hh
  rw [hord, pow_two] at hh
  exact hne (Nat.dvd_antisymm hd hh)

/-- All quadratic relation parameters are distinct. -/
theorem boundaryIdeal_injective (o : ℕ) [Fact (1 < o)] :
    Function.Injective (fun s : ZMod o => modMonicIdeal o (boundaryRelation o s)) := by
  intro s t h
  have hP := modMonicIdeal_injective_monic o (boundaryRelation_monic o s)
    (boundaryRelation_monic o t) (by rw [boundaryRelation_natDegree, boundaryRelation_natDegree]) h
  have hcoeff := congrArg (fun P : (ZMod o)[X] => P.coeff 1) hP
  simpa [boundaryRelation, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow] using hcoeff

/-- Each quadratic parameter occurs in the raw index support. -/
def boundaryIdealSupport (o : ℕ) [Fact (1 < o)] [NeZero (o * o)] (c : ℤ) (s : ZMod o) :
    FourierIdealSupport 4 (o * o) c (o * o) := by
  let P := boundaryRelation o s
  let J := modMonicIdeal o P
  have hJ : Nat.card (ℤ[X] ⧸ J) = o * o := by
    rw [card_modMonicIdeal o P (boundaryRelation_monic o s), boundaryRelation_natDegree, pow_two]
  have hO := modMonic_char_annihilation o P
  have hM : ((o * o : ℕ) : ℤ[X] ⧸ J) = 0 := by rw [Nat.cast_mul, hO, zero_mul]
  have hfs := modMonic_quotientCoeffMap_surjective 4 (o * o) o P
    (boundaryRelation_monic o s) (boundaryRoot_isUnit o s)
    (by rw [boundaryRelation_natDegree]; norm_num) hM
  let y := -((Ideal.Quotient.mk J X) ^ (4 : ℕ) + (-1 : ℤ[X] ⧸ J) ^ (4 : ℕ) * (c : ℤ[X] ⧸ J))
  exact ⟨J, hJ, (hfs y).choose,
    (steinberg_mem_iff_coeffFiber 4 (o * o) J hM c _).mpr (hfs y).choose_spec⟩

/-- Sum the exact quadratic fibers. -/
theorem boundary_raw_eval (o : ℕ) [Fact (1 < o)] [NeZero (o * o)] (u c : ℤ)
    (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) = o) :
    rawIdealFourierCoeff 4 (o * o) (o * o) c (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) =
      ∑ s : ZMod o, ((o : ℂ) ^ 4) * ZMod.stdAddChar (((c - 1 : ℤ) : ZMod o) * s * (u : ZMod o)) := by
  classical
  have := finite_fourierIdealSupport 4 (o * o) (by norm_num) c (o * o) (NeZero.ne _)
  let _ := Fintype.ofFinite (FourierIdealSupport 4 (o * o) c (o * o))
  rw [rawIdealFourierCoeff_eq_sum_ideals]
  let e := boundaryIdealSupport o c
  have hei : Function.Injective e := by
    intro s t h
    apply boundaryIdeal_injective o
    change modMonicIdeal o (boundaryRelation o s) = modMonicIdeal o (boundaryRelation o t)
    exact congrArg Subtype.val h
  have : NeZero (o ^ 2) := by simpa [pow_two] using (inferInstance : NeZero (o * o))
  rw [sum_of_classified_support e hei]
  · apply Finset.sum_congr rfl
    intro s _
    exact boundaryFiber_eval o u c s
  · intro J hJ
    have h' := boundaryFiber_classification o u c hord J.1 J.2.1 hJ
    obtain ⟨s, hs⟩ := h'
    refine ⟨s, Subtype.ext ?_⟩
    change modMonicIdeal o (boundaryRelation o s) = J.1
    exact hs.symm

/-- The zero-coordinate condition of the final additive sum is exactly the
divisibility required by the half-boundary formula. -/
theorem boundaryChar_zero_iff (o : ℕ) [NeZero o] [NeZero (o * o)] (u c : ℤ)
    (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) = o) :
    (((c - 1 : ℤ) : ZMod o) * (u : ZMod o)) = 0 ↔ (o : ℤ) ∣ c - 1 := by
  constructor
  · intro h
    have hi := congrArg (inflateResidue o o) h
    rw [map_zero] at hi
    have hz : (c - 1 : ℤ) • (((o : ℤ) * u : ℤ) : ZMod (o * o)) = 0 := by
      rw [← Int.cast_mul, inflateResidue_intCast] at hi
      simpa [zsmul_eq_mul, Int.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hi
    have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
    simpa only [hord] using hd
  · intro h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd (c - 1) o).mpr h, zero_mul]

/-- Exact half-boundary transform in the full residue grid o^2. -/
theorem monogenicFourierCoeff_boundary (o : ℕ) [Fact (1 < o)] [NeZero (o * o)] (u c : ℤ)
    (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (o * o)) = o) :
    monogenicFourierCoeff 4 (o * o) c (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) =
      if (o : ℤ) ∣ c - 1 then (o : ℂ) ^ 5 else 0 := by
  rw [monogenicFourierCoeff_eq_raw]
  rw [Finset.sum_eq_single (o * o)]
  · rw [Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne (o * o))), ArithmeticFunction.moebius_apply_one,
      Int.cast_one, one_mul, boundary_raw_eval o u c hord, ← Finset.mul_sum]
    let w : ZMod o := ((c - 1 : ℤ) : ZMod o) * (u : ZMod o)
    have he (s : ZMod o) : (((c - 1 : ℤ) : ZMod o) * s * (u : ZMod o)) = w * s := by
      dsimp [w]
      ring
    simp_rw [he]
    by_cases hd : (o : ℤ) ∣ c - 1
    · have hw : w = 0 := (boundaryChar_zero_iff o u c hord).2 hd
      rw [ite_eq_left hd]
      simp [hw, ← pow_succ]
    · have hw : w ≠ 0 := fun h => hd ((boundaryChar_zero_iff o u c hord).1 h)
      have hsum : (∑ s : ZMod o, ZMod.stdAddChar (w * s)) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar o hw)
      rw [hsum, mul_zero, ite_eq_right hd]
  · intro d hd hne
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd₀ : d ≠ 0 := by
      intro hz
      rw [hz, zero_dvd_iff] at hd'
      exact NeZero.ne _ hd'
    rw [boundary_raw_proper_zero o d u c hord hd' hd₀ hne, mul_zero]
  · intro h
    exact (h (Nat.mem_divisors_self _ (NeZero.ne _))).elim

/-- Transport the boundary formula to an equal natural modulus without changing the grid. -/
theorem monogenicFourierCoeff_boundary_modulus (M o : ℕ) [NeZero M] [Fact (1 < o)]
    (hM : M = o * o) (u c : ℤ)
    (hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod M) = o) :
    monogenicFourierCoeff 4 M c (arthurDualEmbed 2 2 ![((o : ℤ) * u)]) =
      if (o : ℤ) ∣ c - 1 then (o : ℂ) ^ 5 else 0 := by
  subst M
  exact monogenicFourierCoeff_boundary o u c hord

/-- All three exact clauses of the first frozen claim. -/
theorem all_composite_arthur_stratum_sqrt_divisibility_holds :
    Claim.all_composite_arthur_stratum_sqrt_divisibility := by
  refine ⟨?_, ?_, ?_⟩
  · intro N M _ _ b₁ b₂ c hb
    exact intReducedIdealCoeff_congr c hb
  · intro a b₀ M ha hb
    let _ : NeZero (M : ℕ) := ⟨M.ne_zero⟩
    intro c η q r hq _ hd hbad
    exact monogenicFourierCoeff_arthur_zero a b₀ M ha hb c η q r hq hd hbad
  · intro q k hq hk
    let _ : NeZero (q ^ (2*k)) := ⟨pow_ne_zero _ hq.ne_zero⟩
    intro u c hu
    let o := q ^ k
    have ho : 1 < o := one_lt_pow₀ hq.one_lt (by omega)
    let _ : Fact (1 < o) := ⟨ho⟩
    have : NeZero (o * o) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    have hh : q ^ (2 * k) = o * o := by rw [two_mul, pow_add]
    have hord : addOrderOf ((((o : ℤ) * u) : ℤ) : ZMod (q ^ (2 * k))) = o := by
      simpa [o, show 2*k - k = k by omega] using
        addOrderOf_primePow_scaled q (2*k) k hq (by omega) u hu
    have h := monogenicFourierCoeff_boundary_modulus (q^(2*k)) o hh u c hord
    simpa [o, pow_mul, Nat.mul_comm 5 k] using h

end TruthMines.Results.ArthurStratificationInversion
