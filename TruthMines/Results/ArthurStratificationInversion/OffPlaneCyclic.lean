-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.OffPlaneQuadratic
public import TruthMines.Results.ArthurStratificationInversion.BinomialMoment
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Exact cyclic contributions and the cancellation between the prime and squared-prime raw sums. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

/-- A linear monic quotient is the actual residue ring, with the root mapped to the specified unit. -/
def linearQuotientEval {d : ℕ} (t : (ZMod d)ˣ) :
    (ℤ[X] ⧸ modMonicIdeal d (binomialRelation 1 t)) →+* ZMod d :=
  (AdjoinRoot.lift (RingHom.id _) (t : ZMod d)
    (by simp [binomialRelation,eval₂_sub])).comp (modMonicEquiv d (binomialRelation 1 t)).toRingHom

theorem linearQuotientEval_root {d : ℕ} (t : (ZMod d)ˣ) :
    linearQuotientEval t (Ideal.Quotient.mk _ X) = (t : ZMod d) := by
  unfold linearQuotientEval
  rw [RingHom.comp_apply]
  have hh : (modMonicEquiv d (binomialRelation 1 t)).toRingHom
      (Ideal.Quotient.mk (modMonicIdeal d (binomialRelation 1 t)) X) =
        AdjoinRoot.root (binomialRelation 1 t) := modMonicEquiv_root d _
  rw [hh,AdjoinRoot.lift_root]

/-- The function of the reduced unit specifying the cyclic contribution, independent of the
lift of the root to modulus q². -/
def cyclicPhase (q : ℕ) [NeZero q] (η₁ η₂ η₃ c : ℤ) (t : (ZMod q)ˣ) : ℂ :=
  let m : ZMod q := -(η₃ : ZMod q)*(↑t⁻¹ : ZMod q)
  if m*(t : ZMod q)^2 = (η₂ : ZMod q) ∧ m*(t : ZMod q)^3 = -(η₁ : ZMod q) then
    ZMod.stdAddChar (m*((t : ZMod q)^4+(c : ZMod q)))
  else 0

/-- The cyclic contribution is its reduced phase multiplied by the exact affine-fiber cardinality. -/
theorem offPlaneCyclic_eval (q d k : ℕ) [Fact q.Prime] [Fact (1 < d)] [NeZero (q*q)]
    (hqd : q ∣ d) (hdM : d ∣ q*q) (hk : q^k*d=(q*q)^3)
    (η₁ η₂ η₃ c : ℤ) (t : (ZMod d)ˣ) :
    offPlaneFiber q η₁ η₂ η₃ c (modMonicIdeal d (binomialRelation 1 t)) =
      (q : ℂ)^k * cyclicPhase q η₁ η₂ η₃ c (ZMod.unitsMap hqd t) := by
  classical
  let P := binomialRelation 1 t
  let J := modMonicIdeal d P
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let v : (ZMod q)ˣ := ZMod.unitsMap hqd t
  let F : A →+* ZMod q := (ZMod.castHom hqd (ZMod q)).comp (linearQuotientEval t)
  have hF : F x = (v : ZMod q) := by
    change ZMod.castHom hqd (ZMod q) (linearQuotientEval t x) = _
    rw [linearQuotientEval_root]
    rfl
  have hP : P.Monic := binomialRelation_monic 1 one_ne_zero t
  have hdeg : P.natDegree=1 := binomialRelation_natDegree _ _
  have hD := modMonic_char_annihilation d P
  have hM : ((q*q : ℕ) : A)=0 := by
    obtain ⟨j,hj⟩ := hdM
    rw [hj,Nat.cast_mul,hD,zero_mul]
  let f := quotientCoeffMap 4 (q*q) J hM
  let ξ := offPlaneFrequency q η₁ η₂ η₃
  let g := frequencyPairing (N := 4) (M := q*q) ξ
  have hfs : Function.Surjective f :=
    modMonic_quotientCoeffMap_surjective 4 _ d P hP (binomialRoot_isUnit Nat.one_pos t)
      (by rw [hdeg]; norm_num) hM
  let m : ZMod q := -(η₃ : ZMod q)*(↑v⁻¹ : ZMod q)
  let L : A →+ ZMod q :=
    { toFun := fun a => m * F a
      map_zero' := by rw [map_zero,mul_zero]
      map_add' := by intro a b; rw [map_add,mul_add] }
  let ell := (inflateResidue q q).comp L
  have hL₁ : m*(v : ZMod q) = -(η₃ : ZMod q) := by
    dsimp [m]
    rw [mul_assoc,Units.inv_mul,mul_one]
  have hcolumn (i : Fin 3) :
      ell (f (signedColumn 4 (q*q) i)) =
        inflateResidue q q (m*(v : ZMod q)^(4-1-i.1)) := by
    change inflateResidue q q (m*F (f (signedColumn 4 (q*q) i))) = _
    rw [show f (signedColumn 4 (q*q) i) =
        (Ideal.Quotient.mk J X)^(4-1-i.1) from quotientCoeffMap_signedColumn 4 _ J hM i,
      map_pow,hF]
  have hcolg (i : Fin 3) :
      g (signedColumn 4 (q*q) i) =
        inflateResidue q q (((-1 : ZMod q)^(i.1+1)) * (![η₁,η₂,η₃] i : ZMod q)) := by
    rw [show g = frequencyPairing (N := 4) ξ from rfl,frequencyPairing_signedColumn]
    fin_cases i <;> norm_num [ξ,offPlaneFrequency,inflateResidue_intCast]
  change offPlaneFiber q η₁ η₂ η₃ c J =
    (q:ℂ)^k*(if m*(v : ZMod q)^2=(η₂ : ZMod q) ∧ m*(v : ZMod q)^3=-(η₁ : ZMod q)
      then ZMod.stdAddChar (m*((v : ZMod q)^4+(c : ZMod q))) else 0)
  by_cases hs : m*(v : ZMod q)^2=(η₂ : ZMod q) ∧ m*(v : ZMod q)^3=-(η₁ : ZMod q)
  · rw [ite_eq_left hs]
    have hfg : ell.comp f = g := by
      apply signedColumns_hom_ext
      intro i
      change ell (f (signedColumn 4 (q*q) i))=g (signedColumn 4 (q*q) i)
      rw [hcolumn,hcolg]
      fin_cases i <;> norm_num [hL₁,hs.1,hs.2]
    have hJ : Nat.card A=d := by rw [card_modMonicIdeal d P hP,hdeg,pow_one]
    have hcKer : Nat.card f.ker=q^k := by
      have hh := AddSubgroup.card_ker_mul_card_of_surjective hfs
      rw [hJ,Nat.card_fun] at hh
      simp only [Nat.card_fin,Nat.card_zmod] at hh
      apply Nat.eq_of_mul_eq_mul_right (NeZero.pos d)
      rw [hh,hk]
    let y := -(x^4+(-1 : A)^4*(c:A))
    change (∑ β : Fin 3 → ZMod (q*q), if steinbergCharPoly 4
      (zmodLiftVec 4 (q*q) β) c ∈ J then ZMod.stdAddChar (-g β) else 0) = _
    simp_rw [steinberg_mem_iff_coeffFiber 4 (q*q) J hM c]
    rw [← hfg]
    change (∑ β : Fin 3 → ZMod (q*q), if f β=y then
      ZMod.stdAddChar ((-ell) (f β)) else 0) = _
    rw [finiteFiberSum_eq f (-ell) hfs y,hcKer,Nat.cast_pow]
    congr 1
    change ZMod.stdAddChar (-ell y) = _
    have hphase : -ell y = inflateResidue q q (m*((v:ZMod q)^4+(c:ZMod q))) := by
      change -(inflateResidue q q (m*F y)) = _
      have hy : F y = -((v : ZMod q)^4+(c : ZMod q)) := by
        simp only [y,map_neg,map_add,map_pow,map_mul,map_one,hF]
        norm_num
        exact map_intCast F c
      rw [hy,mul_neg,map_neg,neg_neg]
    rw [hphase,inflateResidue_stdChar]
  · rw [ite_eq_right hs,mul_zero]
    by_contra hnon
    have hk' := ker_le_of_nonzero_idealFiber 4 (q*q) c ξ J hM hnon
    let ell' := totalFiberFunctional f g hfs hk'
    have hmatch : ell x = ell' x := by
      have hf : f (signedColumn 4 (q*q) 2)=x := by
        rw [show f (signedColumn 4 (q*q) 2) =
          (Ideal.Quotient.mk J X)^(4-1-(2 : Fin 3).1) from
            quotientCoeffMap_signedColumn 4 _ J hM 2]
        norm_num [x]
      rw [← hf,show ell' (f (signedColumn 4 (q*q) 2)) =
        g (signedColumn 4 (q*q) 2) from totalFiberFunctional_apply f g hfs hk' _,
        hcolumn,hcolg]
      norm_num [hL₁]
    have heq : ell=ell' := by
      ext z
      obtain ⟨α,hα⟩ := modMonic_digitCombination_surjective d P hP
        (binomialRoot_isUnit Nat.one_pos t) z
      rw [← hα]
      simp only [digitCombination,integerCombination_apply,map_sum,map_zsmul]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.1=0 := by have := i.isLt; omega
      congr 1
      change ell (x^(i.1+1))=ell' (x^(i.1+1))
      rw [hi,zero_add,pow_one,hmatch]
    apply hs
    have hg (i : Fin 3) :=
      totalFiberFunctional_apply f g hfs hk' (signedColumn 4 (q*q) i)
    have h0 := hg 0
    have h1 := hg 1
    change ell' (f (signedColumn 4 (q*q) 0))=g (signedColumn 4 (q*q) 0) at h0
    change ell' (f (signedColumn 4 (q*q) 1))=g (signedColumn 4 (q*q) 1) at h1
    rw [← heq,hcolumn,hcolg] at h0 h1
    have h0' := (inflateResidue_injective q q) h0
    have h1' := (inflateResidue_injective q q) h1
    exact ⟨by simpa using h1',by simpa using h0'⟩

/-- The reduction map of unit groups from q² to q has exactly q elements in each fiber. -/
theorem offPlane_unitsMap_card_ker (q : ℕ) [Fact q.Prime] [NeZero (q*q)] :
    Nat.card (ZMod.unitsMap (Nat.dvd_mul_right q q)).ker=q := by
  let f := ZMod.unitsMap (Nat.dvd_mul_right q q)
  have hf : Function.Surjective f := ZMod.unitsMap_surjective _
  have hc := Subgroup.card_ker_mul_card_of_surjective hf
  rw [Nat.card_eq_fintype_card (α := (ZMod q)ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (q*q))ˣ),
    ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at hc
  have hq := Fact.out (p := q.Prime)
  have hT : (q*q).totient = q*(q-1) := by
    rw [← pow_two,Nat.totient_prime_pow_succ hq 1,pow_one]
  rw [hT,Nat.totient_prime hq] at hc
  apply Nat.eq_of_mul_eq_mul_right (by have := hq.one_lt; omega : 0 < q-1)
  exact hc

end TruthMines.Results.ArthurStratificationInversion
