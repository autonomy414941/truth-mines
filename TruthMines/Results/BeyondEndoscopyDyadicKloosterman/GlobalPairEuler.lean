-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.AbsoluteEulerTail
public import TruthMines.Results.BeyondEndoscopyDyadicKloosterman.KloostermanContinuation
import Mathlib.Tactic.FieldSimp
import TruthMines.Core.Analysis.FinsuppEuler
public import TruthMines.Core.Combinatorics.GaussianBinomial

/-! Unconditional double ideal series via the positive absolute local
tails. Each finitely supported digit encodes the two independent ideal
exponents; the equality with the literal Kloosterman series is exact
and precedes the infinite Euler expansion. -/
@[expose] public noncomputable section

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.Analysis
open TruthMines.Results.HigherRankBeyondEndoscopy TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical
namespace TruthMines.Results.BeyondEndoscopyDyadicKloosterman

open TruthMines.Core.Combinatorics.GaussianBinomial

variable {K : Type} [Field K] [NumberField K]

private theorem pair_zero : Nat.pair 0 0 = 0 := by decide

def pairFinsuppEquiv (ι : Type*) : (ι→₀ℕ) × (ι→₀ℕ) ≃ (ι→₀ℕ) where
  toFun p := Finsupp.zipWith Nat.pair (by decide) p.1 p.2
  invFun e := (e.mapRange (fun n=> (Nat.unpair n).1) (by simp),
    e.mapRange (fun n=> (Nat.unpair n).2) (by simp))
  left_inv p := by ext <;> simp [Finsupp.zipWith_apply]
  right_inv e := by ext; simp [Finsupp.zipWith_apply]

abbrev NonzeroIdeal (K : Type) [Field K] [NumberField K] := {a:Ideal (𝓞 K)//a≠⊥}

def exponentIdealEquiv (K : Type) [Field K] [NumberField K] : (FinPlace K→₀ℕ) ≃ NonzeroIdeal K where
  toFun e:=⟨idealFromExponents e,idealFromExponents_ne_bot _⟩
  invFun a:=idealExponents a.1
  left_inv:=idealExponents_from
  right_inv a:=Subtype.ext (idealFromExponents_exponents a.2)

def pairedIdealEquiv (K : Type) [Field K] [NumberField K] :
    NonzeroIdeal K × NonzeroIdeal K ≃ (FinPlace K→₀ℕ) :=
  (Equiv.prodCongr (exponentIdealEquiv K).symm (exponentIdealEquiv K).symm).trans
    (Equiv.prodComm _ _ |>.trans (pairFinsuppEquiv _))

theorem pairedIdealEquiv_apply (a d : NonzeroIdeal K) (v : FinPlace K) :
    pairedIdealEquiv K (a,d) v =
      Nat.pair (multiplicity v.asIdeal d.1) (multiplicity v.asIdeal a.1) := by
  simp [pairedIdealEquiv,pairFinsuppEquiv,Finsupp.zipWith_apply,exponentIdealEquiv,
    idealExponents_apply a.2,idealExponents_apply d.2]

theorem support_modulus_contains (a d : NonzeroIdeal K) :
    (idealExponents a.1).support ⊆ (idealExponents (beKloostermanModulus a.1 d.1)).support ∧
    (idealExponents d.1).support ⊆ (idealExponents (beKloostermanModulus a.1 d.1)).support ∧
    (idealExponents (Ideal.span {(4:𝓞 K)})).support ⊆
      (idealExponents (beKloostermanModulus a.1 d.1)).support := by
  refine ⟨?_,?_,?_⟩ <;> intro v hv <;>
    rw [Finsupp.mem_support_iff,kloostermanModulus_exponents a.2 d.2] <;>
    rw [Finsupp.mem_support_iff,idealExponents_apply (by first | exact a.2 | exact d.2 | exact fourIdeal_ne_bot K)] at hv <;>
    unfold fourExponent <;> omega

theorem norm_ideal_prod_of_subset (a : NonzeroIdeal K) {s : Finset (FinPlace K)}
    (hs : (idealExponents a.1).support⊆s) :
    a.1.absNorm = ∏ v∈s,v.asIdeal.absNorm^multiplicity v.asIdeal a.1 := by
  have H := idealFromExponents_norm (idealExponents a.1)
  rw [idealFromExponents_exponents a.2] at H
  rw [H]
  calc
    _=∏ v∈s,v.asIdeal.absNorm^(idealExponents a.1 v) := by
      exact Finset.prod_subset hs (fun v hv h =>by
        rw [Finsupp.notMem_support_iff.mp h,pow_zero])
    _=_:=by
      apply Finset.prod_congr rfl
      intro v _
      rw [idealExponents_apply a.2]

theorem norm_ideal_cpow_prod_of_subset (a : NonzeroIdeal K) {s : Finset (FinPlace K)}
    (hs : (idealExponents a.1).support⊆s) (z : ℂ) :
    (a.1.absNorm:ℂ)^z = ∏ v∈s,(v.asIdeal.absNorm:ℂ)^((multiplicity v.asIdeal a.1:ℂ)*z) := by
  have E := ideal_weight_eq_prod (idealExponents a.1) (-z)
  rw [idealFromExponents_exponents a.2,neg_neg] at E
  simp_rw [neg_mul_neg] at E
  rw [E]
  calc
    _=∏ v∈s,(v.asIdeal.absNorm:ℂ)^((idealExponents a.1 v:ℂ)*z) := by
      exact Finset.prod_subset hs (fun v hv h=>by rw [Finsupp.notMem_support_iff.mp h];simp)
    _=_:=by simp_rw [idealExponents_apply a.2]

theorem localPairWeight_denominator (v : FinPlace K) (p : LocalIntegers v)
    (c : 𝓞 K) (z : ℂ) (r ν : ℕ) :
    (localKloostermanSum v p (algebraMap (𝓞 K) (LocalIntegers v) c) r ν:ℂ) /
      ((v.asIdeal.absNorm:ℂ)^((ν:ℂ)*(z+1)) * (v.asIdeal.absNorm:ℂ)^((r:ℂ)*(2*z+1))) =
      (v.asIdeal.absNorm:ℂ)^fourExponent v * localPairWeight v p c z r ν := by
  let q := (v.asIdeal.absNorm:ℂ)
  let X := q^z
  have hq : q≠0 := by dsimp [q];exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hX : X≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq)
  have A : q^((ν:ℂ)*(z+1))=X^ν*q^ν := by
    rw [Complex.cpow_nat_mul,Complex.cpow_add z 1 hq,Complex.cpow_one,mul_pow]
  have B : q^((r:ℂ)*(2*z+1))=X^(2*r)*q^r := by
    rw [Complex.cpow_nat_mul,Complex.cpow_add (2*z) 1 hq,Complex.cpow_one,
      show (2:ℂ)*z=(2:ℕ)*z by norm_num,Complex.cpow_nat_mul,mul_pow,←pow_mul]
  change _ / (q^((ν:ℂ)*(z+1))*q^((r:ℂ)*(2*z+1))) = q^fourExponent v*_
  rw [A,B]
  unfold localPairWeight
  change _=q^fourExponent v*(_*q^r*(q^(-z))^(ν+2*r)/q^(fourExponent v+ν+2*r))
  rw [Complex.cpow_neg,inv_pow,pow_add X,pow_add q,pow_add q,pow_mul q,
    show (q^2)^r=(q^r)^2 by rw [←pow_mul,←pow_mul];congr 1;omega,pow_two (q^r)]
  field_simp [pow_ne_zero _ hq,pow_ne_zero _ hX]

theorem pairedIdeal_support_subset (a d : NonzeroIdeal K) :
    (pairedIdealEquiv K (a,d)).support⊆(idealExponents (beKloostermanModulus a.1 d.1)).support := by
  intro v hv
  by_contra h
  have H:=Finsupp.notMem_support_iff.mp h
  rw [kloostermanModulus_exponents a.2 d.2] at H
  have e₁ : multiplicity v.asIdeal a.1=0 := by omega
  have e₂ : multiplicity v.asIdeal d.1=0 := by omega
  apply Finsupp.mem_support_iff.mp hv
  rw [pairedIdealEquiv_apply,e₁,e₂,pair_zero]

theorem actual_double_term (p : ∀ v:FinPlace K,LocalIntegers v) (hp : IsUniformizerFamily p)
    (rep : ∀ I:Ideal (𝓞 K),(𝓞 K⧸I)→𝓞 K) (hrep : IsCosetSection rep)
    (c : 𝓞 K) (z : ℂ) (a d : NonzeroIdeal K) :
    (beKloostermanSum p rep c a.1 d.1:ℂ) /
      ((a.1.absNorm:ℂ)^(z+1)*(d.1.absNorm:ℂ)^(2*z+1)) =
      (4:ℂ)^Module.finrank ℚ K *
        (pairedIdealEquiv K (a,d)).prod (fun v n=>localPairIndexWeight v (p v) c z n) := by
  let s := (idealExponents (beKloostermanModulus a.1 d.1)).support
  obtain ⟨ha,hd,h4⟩:=support_modulus_contains a d
  rw [beSum_eq_local_product p hp rep hrep c a.2 d.2,Int.cast_prod,
    norm_ideal_cpow_prod_of_subset a ha,norm_ideal_cpow_prod_of_subset d hd,
    ←Finset.prod_mul_distrib,←Finset.prod_div_distrib]
  simp_rw [localPairWeight_denominator]
  rw [Finset.prod_mul_distrib]
  have H4 : (∏ v∈s,(v.asIdeal.absNorm:ℂ)^fourExponent v)=(4:ℂ)^Module.finrank ℚ K := by
    have H := norm_ideal_prod_of_subset (K:=K) ⟨Ideal.span {(4:𝓞 K)},fourIdeal_ne_bot K⟩ h4
    change (Ideal.span {(4:𝓞 K)}).absNorm = ∏ v∈s,v.asIdeal.absNorm^fourExponent v at H
    rw [show (4:𝓞 K)=((4:ℕ):𝓞 K) by norm_num,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at H
    exact_mod_cast H.symm
  rw [H4,Finsupp.prod_of_support_subset _ (pairedIdeal_support_subset a d) _
    (fun v _=>localPairIndexWeight_zero v (p v) c z)]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [pairedIdealEquiv_apply,localPairIndexWeight,Nat.unpair_pair]

theorem factorProduct_eq_closed {c : 𝓞 K} (hc : c≠0) {z : ℂ} (hz : 1/2<z.re) :
    (4:ℂ)^Module.finrank ℚ K *
      ((∏ j ∈ Finset.Icc (2:ℕ) 2, dedekindZeta K ((j:ℂ)*z) /
        dedekindZeta K ((((j-1:ℕ):ℂ)*z)+1)) *
      ∏' v:FinPlace K,qBinom (multiplicity v.asIdeal (Ideal.span {c})) (2-1)
        ((v.asIdeal.absNorm:ℂ)^(-z))) =
      beKloostermanClosedForm K c z := by
  have E : Finset.Icc (2:ℕ) 2 = {2} := by simp
  rw [E,Finset.prod_singleton]
  norm_num
  have H : (∏' v:FinPlace K,qBinom (multiplicity v.asIdeal (Ideal.span {c})) 1
      ((v.asIdeal.absNorm:ℂ)^(-z)))=determinantGeomProduct c z := by
    let s := (idealExponents (Ideal.span {c})).support
    rw [tprod_eq_prod (s:=s)]
    · simp only [s,determinantGeomProduct,determinantGeom,qBinom_one_right]
    · intro v hv
      have H := Finsupp.notMem_support_iff.mp hv
      rw [idealExponents_apply (Ideal.span_singleton_eq_bot.not.mpr hc)] at H
      simp [H,qBinom_zero_left]
  rw [H,determinantGeomProduct_eq_ratio hc (by linarith)]
  unfold beKloostermanClosedForm
  ring

theorem actual_double_hasSum (p : ∀ v:FinPlace K,LocalIntegers v) (hp : IsUniformizerFamily p)
    (rep : ∀ I:Ideal (𝓞 K),(𝓞 K⧸I)→𝓞 K) (hrep : IsCosetSection rep)
    {c : 𝓞 K} (hc : c≠0) {z : ℂ} (hz : 1/2<z.re) :
    HasSum (fun i : NonzeroIdeal K × NonzeroIdeal K =>
      (beKloostermanSum p rep c i.1.1 i.2.1:ℂ) /
        ((i.1.1.absNorm:ℂ)^(z+1)*(i.2.1.absNorm:ℂ)^(2*z+1))) (beKloostermanClosedForm K c z) := by
  let f (v:FinPlace K) (n:ℕ) := localPairIndexWeight v (p v) c z n
  have Hv (v:FinPlace K) := localPairIndexWeight_hasSum v (p v) (uniformizer_irreducible (hp v)) hc hz
  have E(v:FinPlace K) : (∑' n:ℕ,f v n)=primeFactorValue 2 c z v := (Hv v).tsum_eq
  have H := hasSum_finsupp_euler f (fun v=>localPairIndexWeight_zero v _ _ _)
    (fun v=>localPairIndexWeight_abs_summable v (p v) c hz) (localPairTail_summable p hp hc hz)
    (by simpa only [E] using primeFactor_hasProd (by decide : 2≤2) hc hz)
  have H' := (H.mul_left ((4:ℂ)^Module.finrank ℚ K))
  rw [factorProduct_eq_closed hc hz] at H'
  have HH := (pairedIdealEquiv K).hasSum_iff.mpr H'
  refine HH.congr_fun fun i=>?_
  exact actual_double_term p hp rep hrep c z i.1 i.2

end TruthMines.Results.BeyondEndoscopyDyadicKloosterman
