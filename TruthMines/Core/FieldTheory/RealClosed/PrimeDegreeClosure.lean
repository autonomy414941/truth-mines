/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The prime-degree obstruction for finite separable closures

If a separable closure has prime degree p, then p = 2 and the
characteristic differs from two. At the characteristic prime,
trace-surjectivity descends Artin–Schreier solvability, contradicting
the nontrivial prime-order cyclic Galois action. At an odd prime
different from the characteristic, the base contains the primitive
root, and the norm of a Kummer generator gives the contradiction.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
    [FiniteDimensional K L]

variable (p : ℕ) [Fact p.Prime]

/-- A finite separable closure in characteristic p forces the additive
Artin–Schreier operation of the base to be surjective, by trace. -/
theorem artinSchreier_surjective_of_finite_sepClosure [CharP K p] [CharP L p] :
    Function.Surjective (fun a : K => a^p-a) := by
  classical
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  letI : ExpChar L p := .prime (Fact.out : p.Prime)
  letI := Fintype.ofFinite (L ≃ₐ[K] L)
  intro a
  obtain ⟨x,hx⟩ := Algebra.trace_surjective K L a
  obtain ⟨y,hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : L) (-1) (-x) (dvd_refl p) (Fact.out : p.Prime).two_le (neg_ne_zero.mpr one_ne_zero)
  have hxy : y^p-y = x := by linear_combination hy
  refine ⟨Algebra.trace K L y,(algebraMap K L).injective ?_⟩
  rw [map_sub,map_pow,← hx,trace_eq_sum_automorphisms,trace_eq_sum_automorphisms,
    sum_pow_char,← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_congr rfl
  intro g _
  rw [← hxy,map_sub,map_pow]

/-- No finite separable closure can have degree equal to its prime
characteristic. -/
theorem primeDegree_sepClosure_ne_characteristic (hdeg : Module.finrank K L = p) :
    (p : L) ≠ 0 := by
  classical
  intro hp
  letI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  letI : CharP K p := (algebraMap K L).charP (algebraMap K L).injective p
  letI : ExpChar L p := .prime (Fact.out : p.Prime)
  letI : Algebra (ZMod p) L := ZMod.algebra L p
  let G := L ≃ₐ[K] L
  letI : Fintype G := AlgEquiv.fintype K L
  have hcard : Nat.card G = p := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  let e : G ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hcard (by simp [Nat.card_eq_fintype_card])
  let χ (g : G) : L := algebraMap (ZMod p) L (e g).toAdd
  have hχ (g h : G) : χ (g*h) = χ g+χ h := by
    change algebraMap (ZMod p) L ((e (g*h)).toAdd) = _
    rw [map_mul]
    exact map_add (algebraMap (ZMod p) L) _ _
  have hχfix (g h : G) : g (χ h) = χ h := by
    exact congrArg (fun f : ZMod p →+* L => f (e h).toAdd)
      (Subsingleton.elim (g.toRingHom.comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L))
  have hχpow (g : G) : χ g^p = χ g := by
    dsimp [χ]
    rw [← map_pow,ZMod.pow_card]
  obtain ⟨u,hu⟩ := Algebra.trace_surjective K L 1
  have hu' : (∑ g : G, g u) = 1 := by
    have hh := trace_eq_sum_automorphisms (K := K) u
    rw [hu,map_one] at hh
    exact hh.symm
  let b := ∑ g : G, χ g * g u
  have hb (σ : G) : σ b = b-χ σ := by
    calc
      σ b = ∑ g : G, χ g * (σ*g) u := by
        dsimp [b]
        rw [map_sum]
        simp only [map_mul,hχfix]
        rfl
      _ = ∑ g : G, (χ g-χ σ)*g u := by
        apply Fintype.sum_equiv (Equiv.mulLeft σ)
        intro g
        change χ g * (σ*g) u = (χ (σ*g)-χ σ)*(σ*g) u
        rw [hχ,add_sub_cancel_left]
      _ = b-χ σ := by
        simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hu',mul_one,b]
  have hfix (g : G) : g (b^p-b) = b^p-b := by
    rw [map_sub,map_pow,hb,sub_pow_char,hχpow]
    ring
  obtain ⟨c,hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (b^p-b)).2 hfix
  obtain ⟨a,ha⟩ := artinSchreier_surjective_of_finite_sepClosure K L p c
  let z := b-algebraMap K L a
  have hz : z^p = z := by
    dsimp [z]
    rw [sub_pow_char,← map_pow]
    have hh := congrArg (algebraMap K L) ha
    rw [map_sub,hc] at hh
    linear_combination -hh
  have hroot : z ∈ (((X^p-X : (ZMod p)[X]).map (algebraMap (ZMod p) L))).roots := by
    have hn : (X^p-X : (ZMod p)[X]) ≠ 0 :=
      FiniteField.X_pow_card_sub_X_ne_zero (ZMod p) (Fact.out : p.Prime).one_lt
    apply (Polynomial.mem_roots (Polynomial.map_ne_zero hn)).2
    simp [Polynomial.IsRoot,hz]
  rw [(GaloisField.splits_zmod_X_pow_sub_X p).roots_map_of_injective
    (algebraMap (ZMod p) L).injective] at hroot
  obtain ⟨v,_,hv⟩ := Multiset.mem_map.mp hroot
  have hzfix (g : G) : g z = z := by
    rw [← hv]
    exact congrArg (fun f : ZMod p →+* L => f v)
      (Subsingleton.elim (g.toRingHom.comp (algebraMap (ZMod p) L)) (algebraMap (ZMod p) L))
  let σ := e.symm (Multiplicative.ofAdd 1)
  have hσ : χ σ = 1 := by simp [χ,σ]
  have hbad := hzfix σ
  change σ (b-algebraMap K L a) = b-algebraMap K L a at hbad
  rw [map_sub,σ.commutes,hb,hσ] at hbad
  exact one_ne_zero (by linear_combination -hbad)

/-- In a prime-degree separable closure at a noncharacteristic prime,
the ground field already contains a primitive root of this order. -/
theorem primitiveRoot_of_primeDegree_sepClosure (hdeg : Module.finrank K L = p)
    (hp : (p : L) ≠ 0) : ∃ a : K, IsPrimitiveRoot a p := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  letI : NeZero (p : L) := ⟨hp⟩
  haveI : HasEnoughRootsOfUnity L p := by
    simpa using (IsSepClosed.hasEnoughRootsOfUnity_pow L p 1)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
  have hroot : aeval ζ (cyclotomic p K) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact hζ.isRoot_cyclotomic (Fact.out : p.Prime).pos
  have hd : (minpoly K ζ).natDegree ≤ p-1 := by
    have h := natDegree_le_of_dvd (minpoly.dvd K ζ hroot) (cyclotomic_ne_zero p K)
    rwa [natDegree_cyclotomic,Nat.totient_prime (Fact.out : p.Prime)] at h
  have hdvd := minpoly.degree_dvd (IsIntegral.of_finite K ζ)
  rw [hdeg] at hdvd
  have h1 : (minpoly K ζ).natDegree = 1 := by
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).1 hdvd with h | h
    · exact h
    · have hlt := (Fact.out : p.Prime).pos
      omega
  have hmem : ζ ∈ (⊥ : IntermediateField K L) := by
    apply finrank_adjoin_simple_eq_one_iff.mp
    rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite K ζ)]
    exact h1
  obtain ⟨a,ha⟩ := mem_bot.mp hmem
  exact ⟨a,(IsPrimitiveRoot.map_iff_of_injective (algebraMap K L).injective).mp (ha ▸ hζ)⟩

/-- A separable closure of prime degree is necessarily quadratic;
the norm of an odd-degree Kummer generator is its p-th power. -/
theorem primeDegree_sepClosure_eq_two (hdeg : Module.finrank K L = p) : p = 2 := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  have hp := primeDegree_sepClosure_ne_characteristic K L p hdeg
  letI : NeZero (p : L) := ⟨hp⟩
  by_contra htwo
  have hodd := (Fact.out : p.Prime).odd_of_ne_two htwo
  have hcard := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  letI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨ζ,hζ⟩ := primitiveRoot_of_primeDegree_sepClosure K L p hdeg hp
  have hK : (primitiveRoots (Module.finrank K L) K).Nonempty := by
    rw [hdeg]
    exact ⟨ζ,(mem_primitiveRoots (Fact.out : p.Prime).pos).2 hζ⟩
  obtain ⟨a,⟨c,hc⟩,ha⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hK
  have hmin : Irreducible (X ^ p - C c) := by
    have h := irreducible_X_pow_sub_C_of_root_adjoin_eq_top hc.symm ha
    simpa [hdeg] using h
  have hnorm : Algebra.norm K a = c := by
    have hi : minpoly K a = X ^ p - C c := by
      symm
      apply minpoly.eq_of_irreducible_of_monic hmin ?_ (monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero)
      simp [aeval_def,hdeg] at hc ⊢
      exact sub_eq_zero.mpr hc.symm
    let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite K a) ha
    have hgen : pb.gen = a := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
    rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    change (-1)^pb.dim*(minpoly K pb.gen).coeff 0 = c
    have hd : pb.dim = p := (pb.finrank).symm.trans hdeg
    rw [hd,hgen,hi,hodd.neg_pow,one_pow,coeff_sub,coeff_X_pow]
    simp [(Fact.out : p.Prime).ne_zero.symm]
  obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq a p
  have hn : (Algebra.norm K b)^p = c := by rw [← map_pow,hb,hnorm]
  exact pow_ne_of_irreducible_X_pow_sub_C hmin (dvd_refl p)
    (Fact.out : p.Prime).ne_one (Algebra.norm K b) hn

end TruthMines.Core.FieldTheory.RealClosed
