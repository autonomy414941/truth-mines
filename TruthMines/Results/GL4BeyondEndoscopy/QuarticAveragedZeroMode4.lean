-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RationalReducedCount4
public import TruthMines.Results.GL4BeyondEndoscopy.CoefficientPeriodicity4
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.GlobalConvergence
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rational
public import TruthMines.Core.Combinatorics.GaussianBinomial

/-! # True arithmetic zero-mode average for the frozen quartic tests

The all-rank averaged monogenic ideal theorem supplies the entire
Dirichlet series here, not a restricted count of squarefree orders.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

open TruthMines.Core.Combinatorics.GaussianBinomial

local notation "A" => 𝓞 ℚ

def rationalResidueRingEquiv4 (m : ℕ) :
    (A ⧸ rationalIndexIdeal4 m) ≃+* ZMod m :=
  (Ideal.quotientEquiv (rationalIndexIdeal4 m) (Ideal.span {(m:ℤ)}) Rat.ringOfIntegersEquiv (by
    rw [rationalIndexIdeal4,Ideal.map_span,Set.image_singleton,map_natCast])).trans
    (Int.quotientSpanNatEquivZMod m)

theorem rationalResidueRingEquiv4_natCast (m n : ℕ) :
    rationalResidueRingEquiv4 m (Ideal.Quotient.mk (rationalIndexIdeal4 m) (n:A)) = (n:ZMod m) := by
  rw [map_natCast,map_natCast]

def rationalFinResidueEquiv4 (m : ℕ) (hm : 0<m) :
    Fin m ≃ (A ⧸ rationalIndexIdeal4 m) :=
  letI : NeZero m := ⟨hm.ne'⟩
  (ZMod.finEquiv m).toEquiv.trans (rationalResidueRingEquiv4 m).symm.toEquiv

theorem rationalFinResidueEquiv4_apply (m : ℕ) (hm : 0<m) (i : Fin m) :
    rationalFinResidueEquiv4 m hm i = Ideal.Quotient.mk (rationalIndexIdeal4 m) ((i:ℕ):A) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply (rationalResidueRingEquiv4 m).injective
  rw [rationalResidueRingEquiv4_natCast]
  change (rationalResidueRingEquiv4 m) ((rationalResidueRingEquiv4 m).symm ((ZMod.finEquiv m) i))=_
  rw [RingEquiv.apply_symm_apply]
  rcases m with _|m
  · omega
  apply ZMod.val_injective (m+1)
  rw [ZMod.val_natCast_of_lt i.isLt]
  rfl

theorem rationalResidueEq_dvd4 (m : ℕ) (x y : A)
    (h : Ideal.Quotient.mk (rationalIndexIdeal4 m) x=Ideal.Quotient.mk (rationalIndexIdeal4 m) y) :
    (m:ℤ) ∣ Rat.ringOfIntegersEquiv x-Rat.ringOfIntegersEquiv y := by
  have hd : (m:A) ∣ x-y := by
    apply Ideal.mem_span_singleton.mp
    change x-y∈rationalIndexIdeal4 m
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,h,sub_self])
  obtain ⟨a,h⟩ := hd
  refine ⟨Rat.ringOfIntegersEquiv a,?_⟩
  simpa only [map_sub,map_mul,map_natCast] using congrArg Rat.ringOfIntegersEquiv h

/-- The finite residue-class sum used by the frozen Poisson transform. -/
def quarticCoefficientMean4 (c : ℤ) (m : ℕ) : ℂ :=
  ((m:ℂ)^3)⁻¹ * ∑ a : Fin 3→Fin m, (quarticReducedCoeffZ (fun i => (a i:ℤ)) c m:ℂ)

theorem quarticCoefficientMean4_eq (c : ℤ)
    (rep : ∀ I : Ideal A, (A ⧸ I)→A)
    (hrep : ∀ I x, Ideal.Quotient.mk I (rep I x)=x) (m : ℕ) (hm : 0<m) :
    quarticCoefficientMean4 c m=globalAverage ℚ 4 (c:A) rep (rationalIndexIdeal4 m) := by
  let e : (Fin 3→Fin m) ≃ (Fin 3→(A ⧸ rationalIndexIdeal4 m)) :=
    Equiv.piCongrRight fun _ => rationalFinResidueEquiv4 m hm
  unfold quarticCoefficientMean4 globalAverage
  rw [rationalIndexIdeal4_absNorm]
  congr 1
  rw [←e.tsum_eq,tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  let b := fun i : Fin 3 => Rat.ringOfIntegersEquiv (rep (rationalIndexIdeal4 m) (e a i))
  have hb : ∀ i : Fin 3, (b i:A)=rep (rationalIndexIdeal4 m) (e a i) := by
    intro i
    apply Rat.ringOfIntegersEquiv.injective
    rw [map_intCast]
    rfl
  have hp : ∀ i : Fin 3, (m:ℤ) ∣ b i-(a i:ℤ) := by
    intro i
    have h := rationalResidueEq_dvd4 m (rep (rationalIndexIdeal4 m) (e a i)) ((a i:ℕ):A)
      (by rw [hrep]; exact rationalFinResidueEquiv4_apply m hm (a i))
    simpa only [b,map_natCast,Int.cast_natCast] using h
  rw [←quarticReducedCoeffZ_congr b (fun i => (a i:ℤ)) c m hp,quarticReducedCoeffZ_eq_globalReduced4 b c m hm]
  congr 1
  congr 1
  exact funext hb

/-- Positive natural indices and all nonzero ideals of the rational ring
are interchangeable, with their exact norm. -/
def rationalNonzeroIdealEquiv4 : ℕ ≃ {I : Ideal A // I≠⊥} where
  toFun m := ⟨rationalIndexIdeal4 (m+1),rationalIndexIdeal4_ne_bot (Nat.succ_pos m)⟩
  invFun I := I.val.absNorm-1
  left_inv m := by
    change (rationalIndexIdeal4 (m+1)).absNorm-1=m
    rw [rationalIndexIdeal4_absNorm]
    omega
  right_inv I := Subtype.ext (by
    change rationalIndexIdeal4 (I.val.absNorm-1+1)=I.val
    have hp : 0<I.val.absNorm := Nat.pos_of_ne_zero (fun h=>I.property (Ideal.absNorm_eq_zero_iff.mp h))
    rw [Nat.sub_add_cancel hp,rationalIdeal4_eq_span_absNorm])

theorem rationalDeterminantIdeal4 (p : ℕ) (hp : p.Prime) (k : ℕ) (ε : ℤ)
    (hε : ε=1∨ε= -1) :
    Ideal.span ({((ε*(p:ℤ)^k:ℤ):A)} : Set A)=(ratPlaceOfPrime p hp).asIdeal^k := by
  push_cast
  have h : Ideal.span ({(p:A)^k}:Set A)=(ratPlaceOfPrime p hp).asIdeal^k := by
    rw [←Ideal.span_singleton_pow]
    congr 1
    change rationalIndexIdeal4 p=_
    exact (congrArg rationalIndexIdeal4 (ratPlaceOfPrime_absNorm4 p hp).symm).trans (rationalIdeal4_eq_span_absNorm _)
  rcases hε with rfl|rfl
  · simpa using h
  · simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,Ideal.span_singleton_neg] using h

theorem rationalDeterminantMultiplicity4 (p : ℕ) (hp : p.Prime) (k : ℕ) (ε : ℤ)
    (hε : ε=1∨ε= -1) (v : FinPlace ℚ) :
    multiplicity v.asIdeal (Ideal.span {((ε*(p:ℤ)^k:ℤ):A)}) =
      if v=ratPlaceOfPrime p hp then k else 0 := by
  rw [rationalDeterminantIdeal4 p hp k ε hε,
    ←idealExponents_apply (pow_ne_zero _ (ratPlaceOfPrime p hp).ne_bot),
    idealExponents_prime_pow,Finsupp.single_apply]
  by_cases h : v=ratPlaceOfPrime p hp <;> simp [h,eq_comm]

/-- Actual all-rank mean, specialized to the two determinant signs and
the exact prime-power shell. The right half-plane of convergence is
the full Re(w)>1/2. -/
theorem quarticCoefficientMean4_hasSum (p : ℕ) (hp : p.Prime) (k : ℕ)
    (ε : ℤ) (hε : ε=1∨ε= -1) (w : ℂ) (hw : (1:ℝ)/2<w.re) :
    HasSum (fun m : ℕ => quarticCoefficientMean4 (ε*(p:ℤ)^k) (m+1)*((m+1:ℕ):ℂ)^(-w))
      (zeroFreqZetaSeries4 p k w) := by
  let c : ℤ := ε*(p:ℤ)^k
  have hc : (c:A)≠0 := by
    exact_mod_cast (show c≠0 from mul_ne_zero (by rcases hε with h|h <;> rw [h] <;>norm_num)
      (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
  let rep : ∀ I : Ideal A, (A ⧸ I)→A := fun I x => Classical.choose (Ideal.Quotient.mk_surjective x)
  have hrep : ∀ I x, Ideal.Quotient.mk I (rep I x)=x := fun I x => Classical.choose_spec (Ideal.Quotient.mk_surjective x)
  have h := globalSeries_hasSum (K := ℚ) (n := 4) (by decide) hc rep hrep hw
  have hh := rationalNonzeroIdealEquiv4.hasSum_iff.mpr h
  have hq : (∏' v : FinPlace ℚ, qBinom (multiplicity v.asIdeal (Ideal.span {(c:A)})) 3
        ((v.asIdeal.absNorm:ℂ)^(-w))) = qBinom k 3 ((p:ℂ)^(-w)) := by
    have he (v : FinPlace ℚ) := rationalDeterminantMultiplicity4 p hp k ε hε v
    change ∏' v : FinPlace ℚ,qBinom _ 3 _=_
    simp_rw [show ∀ v : FinPlace ℚ, multiplicity v.asIdeal (Ideal.span {(c:A)}) =
      if v=ratPlaceOfPrime p hp then k else 0 from he]
    have hs := hasProd_single (ratPlaceOfPrime p hp) (f := fun v : FinPlace ℚ =>
      qBinom (if v=ratPlaceOfPrime p hp then k else 0) 3 ((v.asIdeal.absNorm:ℂ)^(-w)))
      (fun v hv => by rw [ite_eq_right hv,qBinom_zero_left])
    rw [hs.tprod_eq,ite_eq_left rfl,ratPlaceOfPrime_absNorm4]
  have hζ (j : ℕ) (hj : j∈Finset.Icc 2 4) :
      dedekindZeta ℚ ((j:ℂ)*w)/dedekindZeta ℚ (((j-1:ℕ):ℂ)*w+1) =
      riemannZeta ((j:ℂ)*w)/riemannZeta (((j-1:ℕ):ℂ)*w+1) := by
    have hj2 := (Finset.mem_Icc.mp hj).1
    have h1 : (1:ℝ)≤((j-1:ℕ):ℝ) := by exact_mod_cast (show 1≤j-1 by omega)
    have h2 : (2:ℝ)≤(j:ℝ) := by exact_mod_cast hj2
    have hnum : 1<((j:ℂ)*w).re := by
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      nlinarith
    have hden : 1<(((j-1:ℕ):ℂ)*w+1).re := by
      simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.one_re,zero_mul,sub_zero]
      nlinarith
    rw [ExtendedRiemannHypothesis.dedekindZeta_rat hnum,ExtendedRiemannHypothesis.dedekindZeta_rat hden]
  have hz : (∏ j∈Finset.Icc (2:ℕ) 4, dedekindZeta ℚ ((j:ℂ)*w) /
      dedekindZeta ℚ (((j-1:ℕ):ℂ)*w+1))*qBinom k 3 ((p:ℂ)^(-w))=zeroFreqZetaSeries4 p k w := by
    rw [Finset.prod_congr rfl hζ]
    rw [show Finset.Icc 2 4=({2,3,4}:Finset ℕ) by decide]
    rw [Finset.prod_insert (by decide : (2:ℕ)∉({3,4}:Finset ℕ)),
      Finset.prod_insert (by decide : (3:ℕ)∉({4}:Finset ℕ)),Finset.prod_singleton]
    norm_num
    unfold zeroFreqZetaSeries4
    rw [div_mul_div_comm,div_mul_div_comm]
    ring
  rw [hq,hz] at hh
  apply hh.congr_fun
  intro m
  change _=globalAverage ℚ 4 (c:A) rep (rationalIndexIdeal4 (m+1))*
    (↑(rationalIndexIdeal4 (m+1)).absNorm:ℂ)^(-w)
  rw [rationalIndexIdeal4_absNorm,←quarticCoefficientMean4_eq c rep hrep (m+1) (Nat.succ_pos _)]

end TruthMines.Results.GL4BeyondEndoscopy
