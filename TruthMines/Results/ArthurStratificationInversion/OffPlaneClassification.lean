-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.OffPlaneQuadratic
public import TruthMines.Results.ArthurStratificationInversion.BinomialMoment
import Mathlib.Tactic

/-! Complete classification of the unit-root polynomial quotients of orders q and q². -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial
open scoped BigOperators Classical Polynomial

theorem intCast_unit_prime_square (q : ℕ) (hq : q.Prime) (c : ℤ)
    (hc : ¬ (q : ℤ) ∣ c) : IsUnit (c : ZMod (q*q)) := by
  have hnd : ¬ q ∣ c.natAbs := fun h =>
    hc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hU : IsUnit (c.natAbs : ZMod (q*q)) := by
    rw [← pow_two]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hq (by decide : 0 < 2)).mpr hnd
  rcases Int.natAbs_eq c with h | h
  · rw [h]
    simpa using hU
  · rw [h,Int.cast_neg]
    simpa using hU.neg

/-- The support condition makes the root of every such quotient a unit. -/
theorem offPlane_quotient_root_isUnit (q d : ℕ) [NeZero (q*q)] (hq : q.Prime)
    (hd : d ∣ q*q) (c : ℤ) (hc : ¬ (q : ℤ) ∣ c)
    (J : FourierIdealSupport 4 (q*q) c d) :
    IsUnit (Ideal.Quotient.mk J.1 X) := by
  let A := ℤ[X] ⧸ J.1
  let x := Ideal.Quotient.mk J.1 X
  have hM : ((q*q : ℕ) : A) = 0 := by
    obtain ⟨k,hk⟩ := hd
    have hd0 : (d : A) = 0 := by
      have hh : d • (1 : A)=0 :=
        (congrArg (fun n : ℕ => n • (1 : A)) J.2.1.symm).trans card_nsmul_eq_zero'
      simpa using hh
    calc
      _ = ((d*k : ℕ) : A) := congrArg (fun n : ℕ => (n:A)) hk
      _ = 0 := by rw [Nat.cast_mul,hd0,zero_mul]
  have hcA : IsUnit (c : A) := by
    have hh := (intCast_unit_prime_square q hq c hc).map (quotientResidueHom _ J.1 hM)
    simpa only [map_intCast] using hh
  obtain ⟨β,hβ⟩ := J.2.2
  have h := (steinberg_mem_iff_coeffFiber 4 (q*q) J.1 hM c β).mp hβ
  have h' : -(quotientResidueHom _ J.1 hM (β 0))*x^3 +
      quotientResidueHom _ J.1 hM (β 1)*x^2 -
      quotientResidueHom _ J.1 hM (β 2)*x =
        -(x^4+(c:A)) := by
    simp [quotientCoeffMap,Fin.sum_univ_three,x] at h ⊢
    linear_combination h
  have hx : x * (-x^3 + quotientResidueHom _ J.1 hM (β 0)*x^2 -
       quotientResidueHom _ J.1 hM (β 1)*x +
       quotientResidueHom _ J.1 hM (β 2)) = (c:A) := by linear_combination -h'
  have hU : IsUnit (x * (-x^3 + quotientResidueHom _ J.1 hM (β 0)*x^2 -
       quotientResidueHom _ J.1 hM (β 1)*x +
       quotientResidueHom _ J.1 hM (β 2))) := by rw [hx]; exact hcA
  exact isUnit_of_mul_isUnit_left hU

/-- Scalar characteristic equal to the order yields precisely a linear polynomial quotient. -/
theorem cyclicIdeal_classification (d : ℕ) [Fact (1 < d)] [NeZero d]
    (J : Ideal ℤ[X]) (hcard : Nat.card (ℤ[X] ⧸ J)=d)
    (hchar : ringChar (ℤ[X] ⧸ J)=d) (hx : IsUnit (Ideal.Quotient.mk J X)) :
    ∃ t : (ZMod d)ˣ, J = modMonicIdeal d (binomialRelation 1 t) := by
  let A := ℤ[X] ⧸ J
  have : CharP A d := ringChar.eq_iff.mp hchar
  have : Finite A := (Nat.card_pos_iff.mp (by rw [hcard]; exact NeZero.pos d)).2
  let _ := Fintype.ofFinite A
  let E := ZMod.ringEquiv A (by simpa only [← Nat.card_eq_fintype_card] using hcard)
  let t := (hx.map E.symm.toRingHom).unit
  have ht : E (t : ZMod d) = Ideal.Quotient.mk J X := by
    change E ((hx.map E.symm.toRingHom).unit : ZMod d) = _
    rw [IsUnit.unit_spec]
    exact E.apply_symm_apply _
  have hd0 : (d : A)=0 := CharP.cast_eq_zero A d
  refine ⟨t,eq_modMonicIdeal_of_relation d J hd0 (binomialRelation 1 t)
    (binomialRelation_monic 1 one_ne_zero t) ?_ ?_⟩
  · have hE : quotientResidueHom d J hd0 = E.toRingHom := by
      apply RingHom.ext
      intro a
      obtain ⟨n,rfl⟩ := ZMod.intCast_surjective a
      simp only [map_intCast]
    rw [hE]
    simp [binomialRelation,ht]
  · rw [binomialRelation_natDegree,pow_one]
    exact hcard

/-- A characteristic-q quotient of cardinality q² is an actual quadratic
root algebra. The root cannot lie in the scalar field. -/
theorem quadraticIdeal_classification (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    (J : Ideal ℤ[X]) (hcard : Nat.card (ℤ[X] ⧸ J)=q*q)
    (hq0 : (q : ℤ[X] ⧸ J)=0) (hx : IsUnit (Ideal.Quotient.mk J X)) :
    ∃ s : ZMod q, ∃ t : (ZMod q)ˣ, J = modMonicIdeal q (offPlaneRelation s t) := by
  let A := ℤ[X] ⧸ J
  let x := Ideal.Quotient.mk J X
  let F := quotientResidueHom q J hq0
  have hqp := (Fact.out (p := q.Prime)).pos
  have : Finite A := (Nat.card_pos_iff.mp (by rw [hcard]; positivity)).2
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [hcard]; have := Fact.out (p := 1 < q); nlinarith)
  have hf : Function.Injective F := F.injective
  have hns (s : ZMod q) : x ≠ F s := by
    intro hs
    let e := F.comp (Polynomial.eval₂RingHom (Int.castRingHom (ZMod q)) s)
    have he : e=Ideal.Quotient.mk J := by
      apply Polynomial.ringHom_ext
      · intro z
        change F ((C z).eval₂ (Int.castRingHom (ZMod q)) s)=Ideal.Quotient.mk J (C z)
        rw [eval₂_C]
        change F (z : ZMod q) = Ideal.Quotient.mk J (C z)
        rw [map_intCast]
        exact (map_intCast ((Ideal.Quotient.mk J).comp C) z).symm
      · simpa [e,x] using hs.symm
    have hfs : Function.Surjective F := by
      intro y
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨p.eval₂ (Int.castRingHom (ZMod q)) s,?_⟩
      exact DFunLike.congr_fun he p
    have hle := Nat.card_le_card_of_surjective F hfs
    rw [hcard,Nat.card_zmod] at hle
    have := Fact.out (p := 1 < q)
    nlinarith
  let f : ZMod q × ZMod q → A := fun z => F z.1+F z.2*x
  have hfi : Function.Injective f := by
    intro v w he
    change F v.1+F v.2*x=F w.1+F w.2*x at he
    by_cases h₂ : v.2=w.2
    · have h₁ : v.1=w.1 := hf (add_right_cancel (by simpa only [h₂] using he))
      exact Prod.ext h₁ h₂
    · have hne : v.2-w.2 ≠ 0 := sub_ne_zero.mpr h₂
      have hr : F (v.2-w.2)*x=F (w.1-v.1) := by
        simp only [map_sub]
        linear_combination he
      have hx' : x=F ((v.2-w.2)⁻¹*(w.1-v.1)) := by
        rw [map_mul,← hr,← mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,one_mul]
      exact (hns _ hx').elim
  have hfs := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hfi,by rw [Nat.card_prod,Nat.card_zmod,hcard]⟩).2
  obtain ⟨⟨u,s⟩,hs⟩ := hfs (x^2)
  change F u+F s*x=x^2 at hs
  have hu : u ≠ 0 := by
    intro hu
    have h := hs
    rw [hu,map_zero,zero_add] at h
    have h' : F s = x := by
      apply IsUnit.mul_left_cancel (show IsUnit x from hx)
      linear_combination h
    exact hns s h'.symm
  let t : (ZMod q)ˣ := Units.mk0 (-u) (neg_ne_zero.mpr hu)
  refine ⟨s,t,eq_modMonicIdeal_of_relation q J hq0 (offPlaneRelation s t)
    (offPlaneRelation_monic s t) ?_ ?_⟩
  · change (offPlaneRelation s t).eval₂ F x=0
    simp only [offPlaneRelation,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    change x^2-(F s*x-F (-u))=0
    rw [map_neg]
    linear_combination -hs
  · rw [offPlaneRelation_natDegree,pow_two]; exact hcard

theorem offPlane_support_prime (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [NeZero (q*q)] (c : ℤ) (hc : ¬ (q : ℤ) ∣ c)
    (J : FourierIdealSupport 4 (q*q) c q) :
    ∃ t : (ZMod q)ˣ, J.1 = modMonicIdeal q (binomialRelation 1 t) := by
  let A := ℤ[X] ⧸ J.1
  have : Finite A := (Nat.card_pos_iff.mp
    (by exact J.2.1.symm ▸ (Fact.out (p := q.Prime)).pos)).2
  let _ := Fintype.ofFinite A
  have : CharP A q := charP_of_card_eq_prime (by
    simpa only [← Nat.card_eq_fintype_card] using J.2.1)
  exact cyclicIdeal_classification q J.1 J.2.1 (ringChar.eq A q)
    (offPlane_quotient_root_isUnit q q Fact.out (Nat.dvd_mul_right _ _) c hc J)

theorem offPlane_support_square (q : ℕ) [Fact q.Prime] [Fact (1 < q)]
    [NeZero (q*q)] (c : ℤ) (hc : ¬ (q : ℤ) ∣ c)
    (J : FourierIdealSupport 4 (q*q) c (q*q)) :
    (∃ t : (ZMod (q*q))ˣ, J.1 = modMonicIdeal (q*q) (binomialRelation 1 t)) ∨
      ∃ s : ZMod q, ∃ t : (ZMod q)ˣ, J.1 = modMonicIdeal q (offPlaneRelation s t) := by
  let A := ℤ[X] ⧸ J.1
  have hq := Fact.out (p := q.Prime)
  have : Finite A := (Nat.card_pos_iff.mp
    (by exact J.2.1.symm ▸ Nat.mul_pos hq.pos hq.pos)).2
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
    (by have hh : 1 < q*q := by have := hq.one_lt; nlinarith
        exact J.2.1.symm ▸ hh)
  have hM : ((q*q : ℕ) : A)=0 := by
    have h : (q*q) • (1:A)=0 :=
      (congrArg (fun n : ℕ => n • (1:A)) J.2.1.symm).trans card_nsmul_eq_zero'
    simpa using h
  have hx := offPlane_quotient_root_isUnit q (q*q) hq (dvd_refl _) c hc J
  obtain ⟨k,hk,hchar⟩ := (Nat.dvd_prime_pow hq).mp
    (show ringChar A ∣ q^2 by rw [pow_two]; exact ringChar.dvd hM)
  interval_cases k
  · exact (CharP.ringChar_ne_one (by simpa using hchar)).elim
  · right
    rw [pow_one] at hchar
    have : CharP A q := ringChar.eq_iff.mp hchar
    exact quadraticIdeal_classification q J.1 J.2.1 (CharP.cast_eq_zero A q) hx
  · left
    have : Fact (1 < q*q) := ⟨by have := hq.one_lt; nlinarith⟩
    exact cyclicIdeal_classification (q*q) J.1 J.2.1 (by simpa [pow_two] using hchar) hx

end TruthMines.Results.ArthurStratificationInversion
