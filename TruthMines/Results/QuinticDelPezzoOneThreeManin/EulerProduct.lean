module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import TruthMines.Core.NumberTheory.Arith.Place.QBot
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal
public import TruthMines.Results.NormFormCampanaManin.SphericalGrossenchar
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.PadicDensity

/-!
# Cubic Number Field `K_c` and Ordered `p`-Adic Tamagawa Euler Product Convergence

For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`), this module
associates the degree-`3` number field `K_c = ℚ[X] / (X³ + a₁ X² + a₂ X + a₃)` (valid uniformly
for both cyclic `Gal(f_c) = C₃` and non-abelian `Gal(f_c) = S₃` splitting fields) and establishes:

1. **Direct ring-homomorphism Kummer–Dedekind correspondence
   (`exists_bad_index_nuCubic_eq_card_ones`)**:
   Outside a finite set of primes dividing a nonzero integer index `N_bad`, the cubic congruence
   root count `nuCubic c p` equals `#(PIT.ones K_c ⟨p, hp⟩)`.
2. **Rectangular Newman contour Tauberian theorem and ordered prime-cutoff Euler product
   convergence (`tendsto_eulerProductAdic`, `eulerProductAdic_pos`)**:
   Combining de la Vallée Poussin boundary nonvanishing (`PIT.Analytic.nonvanishing`) with the
   entire pole-removed Dedekind zeta ratio `poleRemovedL1 K_c / poleRemovedL1 ℚ` and a rectangular
   Newman contour integral proves convergence of `∑_{p ≤ N} (nuCubic c p - 1) / p`, and hence
   `Tendsto` of `∏_{p ≤ N} tauAdic c p` to `eulerProductAdic c > 0`.
3. **Input to the shifted-contour torsor sieve weight asymptotics (`SieveWeight.lean`)**:
   The prime-sum convergence `tendsto_sum_nuCubic_sub_one_div_prime` and ordered Euler product
   limit `tendsto_eulerProductAdic` feed directly into `abs_sum_sieveWeight_sub_le`,
   `abs_sum_sieveWeight_div_Icc_one_le`, and `abs_sum_sieveWeight_div_interval_approx` in
   `SieveWeight.lean`.
-/

open Finset Filter MeasureTheory Set Polynomial
open TruthMines.Core.NumberTheory
open TruthMines.Results.NormFormCampanaManin
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Prime
open TruthMines.Results.NormFormCampanaManin
open scoped Topology Classical BigOperators NumberField Interval

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-! ### Section 1: Associated Cubic Number Field `K_c` and Kummer–Dedekind Bijection -/

/-- Monic integer cubic polynomial `X³ + a₁ X² + a₂ X + a₃ ∈ ℤ[X]`. -/
def cubicPolyInt (c : CubicCoeffs) : ℤ[X] :=
  X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3

/-- Monic rational cubic polynomial `X³ + a₁ X² + a₂ X + a₃ ∈ ℚ[X]`. -/
def cubicPolyRat (c : CubicCoeffs) : ℚ[X] :=
  (cubicPolyInt c).map (Int.castRingHom ℚ)

lemma cubicPolyRat_eq (c : CubicCoeffs) :
    cubicPolyRat c =
      X ^ 3 + C (c.a1 : ℚ) * X ^ 2 + C (c.a2 : ℚ) * X + C (c.a3 : ℚ) := by
  simp [cubicPolyRat, cubicPolyInt]

lemma monic_cubicPolyInt (c : CubicCoeffs) : (cubicPolyInt c).Monic := by
  unfold cubicPolyInt
  have hd : (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 : ℤ[X]).degree < (3 : ℕ) := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 c.a1).trans_lt (by decide)
      · simpa using (degree_C_mul_X_pow_le 1 c.a2).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hrew :
      X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 =
        X ^ 3 + (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3) := by ring
  rw [hrew]
  exact monic_X_pow_add hd

lemma natDegree_cubicPolyInt (c : CubicCoeffs) : (cubicPolyInt c).natDegree = 3 := by
  unfold cubicPolyInt
  have hd : (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (degree_C_mul_X_pow_le 2 c.a1).trans_lt (by decide)
      · simpa using (degree_C_mul_X_pow_le 1 c.a2).trans_lt (by decide)
    · exact degree_C_le.trans_lt (by decide)
  have hrew :
      X ^ 3 + C c.a1 * X ^ 2 + C c.a2 * X + C c.a3 =
        X ^ 3 + (C c.a1 * X ^ 2 + C c.a2 * X + C c.a3) := by ring
  rw [hrew, natDegree_add_eq_left_of_degree_lt hd, natDegree_X_pow]

lemma monic_cubicPolyRat (c : CubicCoeffs) : (cubicPolyRat c).Monic :=
  (monic_cubicPolyInt c).map (Int.castRingHom ℚ)

lemma natDegree_cubicPolyRat (c : CubicCoeffs) : (cubicPolyRat c).natDegree = 3 := by
  rw [cubicPolyRat, (monic_cubicPolyInt c).natDegree_map, natDegree_cubicPolyInt]

lemma eval_cubicPolyRat_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c) (r : ℚ) :
    (cubicPolyRat c).eval r ≠ 0 := by
  intro hev
  rw [cubicPolyRat_eq] at hev
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
  have hden_pos : 0 < r.den := r.pos
  have hden_ne : ((r.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hr_eq : r = (r.num : ℚ) / ((r.den : ℤ) : ℚ) := by
    simpa using (Rat.num_div_den r).symm
  rw [hr_eq] at hev
  have hmul :
      (((r.num : ℚ) / ((r.den : ℤ) : ℚ)) ^ 3 +
        (c.a1 : ℚ) * ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) ^ 2 +
        (c.a2 : ℚ) * ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) + (c.a3 : ℚ)) *
        ((r.den : ℤ) : ℚ) ^ 3 =
      ((evalCubic c r.num (r.den : ℤ) : ℤ) : ℚ) := by
    unfold evalCubic
    push_cast
    field_simp [hden_ne]
  rw [hev, zero_mul] at hmul
  have hint : evalCubic c r.num (r.den : ℤ) = 0 := by exact_mod_cast hmul.symm
  exact hc r.num (r.den : ℤ) (Or.inr (by omega)) hint

/-- Under `NoRatRoot c`, `cubicPolyRat c` is irreducible in `ℚ[X]`. -/
theorem irreducible_cubicPolyRat {c : CubicCoeffs} (hc : NoRatRoot c) :
    Irreducible (cubicPolyRat c) := by
  have hne : cubicPolyRat c ≠ 0 := (monic_cubicPolyRat c).ne_zero
  have hnu : ¬ IsUnit (cubicPolyRat c) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hne,
      natDegree_cubicPolyRat]
    decide
  refine Irreducible.mk hnu fun a b hab => ?_
  by_contra! hnot
  rcases hnot with ⟨hau, hbu⟩
  have ha0 : a ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
  have had_pos : 1 ≤ a.natDegree := by
    by_contra hlt
    have hd0 : a.natDegree = 0 := by omega
    exact hau (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree ha0, hd0]; rfl))
  have hbd_pos : 1 ≤ b.natDegree := by
    by_contra hlt
    have hd0 : b.natDegree = 0 := by omega
    exact hbu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hb0, hd0]; rfl))
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, natDegree_cubicPolyRat]
  have deg1_has_root : ∀ {q : ℚ[X]}, q ≠ 0 → q.natDegree = 1 → ∃ r : ℚ, q.eval r = 0 := by
    intro q hq0 hqd
    have hlc : q.coeff 1 ≠ 0 := by
      rw [← hqd]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
    set r0 : ℚ := -q.coeff 0 / q.coeff 1
    refine ⟨r0, ?_⟩
    have hq_ev := congrArg (fun p : ℚ[X] => p.eval r0)
      (Polynomial.eq_X_add_C_of_natDegree_le_one hqd.le)
    rw [hq_ev]
    simp only [eval_add, eval_mul, eval_C, eval_X, r0]
    field_simp [hlc]
    ring
  rcases (by omega : a.natDegree = 1 ∨ b.natDegree = 1) with ha1 | hb1
  · obtain ⟨r, hr⟩ := deg1_has_root ha0 ha1
    refine eval_cubicPolyRat_ne_zero hc r ?_
    rw [hab, eval_mul, hr, zero_mul]
  · obtain ⟨r, hr⟩ := deg1_has_root hb0 hb1
    refine eval_cubicPolyRat_ne_zero hc r ?_
    rw [hab, eval_mul, hr, mul_zero]

/-- Associated degree-`3` number field `K_c = ℚ[X] / (cubicPolyRat c)`. -/
abbrev CubicField (c : CubicCoeffs) : Type :=
  AdjoinRoot (cubicPolyRat c)

/-- `NumberField` proof on `CubicField c` whenever `cubicPolyRat c` is irreducible. -/
theorem cubicNumberField (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    NumberField (CubicField c) := by
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  have : Module.Finite ℚ (CubicField c) := pb.finite
  exact NumberField.mk

lemma finrank_cubicField (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    Module.finrank ℚ (CubicField c) = 3 := by
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_cubicPolyRat]

private lemma aeval_int_eq_aeval_map_rat {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : A) (P : ℤ[X]) :
    Polynomial.aeval x P = Polynomial.aeval x (P.map (Int.castRingHom ℚ)) := by
  have halg : (Int.castRingHom A) = (algebraMap ℚ A).comp (Int.castRingHom ℚ) := by
    ext n; simp
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1

lemma aeval_root_cubicPolyInt (c : CubicCoeffs) :
    Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c)) (cubicPolyInt c) = 0 := by
  refine (aeval_int_eq_aeval_map_rat (AdjoinRoot.root (cubicPolyRat c)) (cubicPolyInt c)).trans ?_
  rw [← cubicPolyRat]
  exact AdjoinRoot.aeval_eq (cubicPolyRat c) ▸ AdjoinRoot.mk_self

lemma isIntegral_cubicRoot (c : CubicCoeffs) :
    IsIntegral ℤ (AdjoinRoot.root (cubicPolyRat c)) :=
  ⟨cubicPolyInt c, monic_cubicPolyInt c, aeval_root_cubicPolyInt c⟩

/-- Canonical integral root `θ_c ∈ 𝓞 (CubicField c)` of `cubicPolyInt c`. -/
def cubicThetaInt (c : CubicCoeffs) [Fact (Irreducible (cubicPolyRat c))] :
    haveI : NumberField (CubicField c) := cubicNumberField c
    𝓞 (CubicField c) :=
  haveI : NumberField (CubicField c) := cubicNumberField c
  ⟨AdjoinRoot.root (cubicPolyRat c), isIntegral_cubicRoot c⟩

private lemma cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero (c : CubicCoeffs)
    [Fact (Irreducible (cubicPolyRat c))] (P : ℤ[X])
    (hP :
      have : NumberField (CubicField c) := cubicNumberField c
      Polynomial.aeval (cubicThetaInt c) P = 0) :
    cubicPolyInt c ∣ P := by
  have : NumberField (CubicField c) := cubicNumberField c
  have hK : Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c)) P = 0 := by
    have h1 := congrArg (algebraMap (𝓞 (CubicField c)) (CubicField c)) hP
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply] at h1
    exact h1
  have hQ : Polynomial.aeval (AdjoinRoot.root (cubicPolyRat c))
      (P.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← aeval_int_eq_aeval_map_rat]
  have hmk : AdjoinRoot.mk (cubicPolyRat c) (P.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← AdjoinRoot.aeval_eq]
  have hdvdQ : cubicPolyRat c ∣ P.map (Int.castRingHom ℚ) :=
    AdjoinRoot.mk_eq_zero.mp hmk
  have hmodQ : (P.map (Int.castRingHom ℚ)) %ₘ cubicPolyRat c = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cubicPolyRat c)).mpr hdvdQ
  have hmap_mod : ((P %ₘ cubicPolyInt c).map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.map_modByMonic _ (monic_cubicPolyInt c)]
    exact hmodQ
  have hmodZ : P %ₘ cubicPolyInt c = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      (by simpa using hmap_mod)
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (monic_cubicPolyInt c)).mp hmodZ

private lemma eval_cubicPolyInt_zmod (c : CubicCoeffs) (m : ℕ) (t : ZMod m) :
    Polynomial.eval₂ (Int.castRingHom (ZMod m)) t (cubicPolyInt c) =
      evalCubicRing (ZMod m) c t := by
  unfold cubicPolyInt evalCubicRing
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]

private lemma ringHom_to_zmod_eq_of_ker_eq {R : Type*} [Ring R] {p : ℕ} [NeZero p]
    (φ₁ φ₂ : R →+* ZMod p) (hker : RingHom.ker φ₁ = RingHom.ker φ₂) :
    φ₁ = φ₂ := by
  ext x
  set m : ℕ := (φ₁ x).val
  have hm1 : ((m : ℕ) : ZMod p) = φ₁ x := ZMod.natCast_zmod_val (φ₁ x)
  have hmem1 : x - (m : R) ∈ RingHom.ker φ₁ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hm1, sub_self]
  rw [hker, RingHom.mem_ker, map_sub, map_natCast] at hmem1
  exact hm1.symm.trans (sub_eq_zero.mp hmem1).symm

/-- Direct ring-homomorphism Kummer–Dedekind correspondence for `CubicField c`:
there exists a positive integer `N_bad` such that for every prime `p ∤ N_bad`,
`nuCubic c p = #(PIT.ones (CubicField c) ⟨p, hp⟩)`. -/
theorem exists_bad_index_nuCubic_eq_card_ones {c : CubicCoeffs} (hc : NoRatRoot c) :
    have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
    have : NumberField (CubicField c) := cubicNumberField c
    ∃ N_bad : ℕ, 0 < N_bad ∧
      ∀ {p : ℕ} (hp : p.Prime), ¬ (p ∣ N_bad) →
        nuCubic c p = (PIT.ones (CubicField c) ⟨p, hp⟩).card := by
  have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  have : NumberField (CubicField c) := cubicNumberField c
  let K := CubicField c
  let θO : 𝓞 K := cubicThetaInt c
  let pb := AdjoinRoot.powerBasis (monic_cubicPolyRat c).ne_zero
  let bO := Module.Free.chooseBasis ℤ (𝓞 K)
  let qCoeff (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (j : Fin pb.dim) : ℚ :=
    pb.basis.repr (bO i : K) j
  let N_bad : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), ∏ j : Fin pb.dim, (qCoeff i j).den
  have hN_pos : 0 < N_bad :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (qCoeff i j).pos
  let mCoeff (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) (j : Fin pb.dim) : ℤ :=
    (qCoeff i j).num * ((N_bad / (qCoeff i j).den : ℕ) : ℤ)
  have hmCoeff_eq : ∀ i j, (mCoeff i j : ℚ) = (N_bad : ℚ) * qCoeff i j := by
    intro i j
    have hdvd_i : (∏ j' : Fin pb.dim, (qCoeff i j').den) ∣ N_bad :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hdvd : (qCoeff i j).den ∣ N_bad :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans hdvd_i
    have hden_ne : ((qCoeff i j).den : ℚ) ≠ 0 := by exact_mod_cast (qCoeff i j).pos.ne'
    set k : ℕ := N_bad / (qCoeff i j).den
    dsimp only [mCoeff]
    change ((((qCoeff i j).num * (k : ℤ) : ℤ)) : ℚ) = (N_bad : ℚ) * qCoeff i j
    apply mul_left_cancel₀ hden_ne
    have hmul_nat : (qCoeff i j).den * k = N_bad := Nat.mul_div_cancel' hdvd
    have hmul_q : ((qCoeff i j).den : ℚ) * (k : ℚ) = (N_bad : ℚ) := by exact_mod_cast hmul_nat
    calc ((qCoeff i j).den : ℚ) * (((qCoeff i j).num * (k : ℤ) : ℤ) : ℚ)
        = ((qCoeff i j).num : ℚ) * (((qCoeff i j).den : ℚ) * (k : ℚ)) := by push_cast; ring
      _ = ((qCoeff i j).num : ℚ) * (N_bad : ℚ) := by rw [hmul_q]
      _ = ((qCoeff i j).den : ℚ) * ((N_bad : ℚ) * ((qCoeff i j).num / (qCoeff i j).den)) := by
          field_simp [hden_ne]
      _ = ((qCoeff i j).den : ℚ) * ((N_bad : ℚ) * qCoeff i j) := by rw [Rat.num_div_den]
  have hbO_eq : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      (N_bad : 𝓞 K) * bO i = ∑ j : Fin pb.dim, (mCoeff i j : 𝓞 K) * θO ^ (j : ℕ) := by
    intro i
    apply IsFractionRing.injective (𝓞 K) K
    simp only [map_mul, map_sum, map_pow, map_natCast, map_intCast]
    have hrepr := (pb.basis.sum_repr (algebraMap (𝓞 K) K (bO i))).symm
    have hmul := congrArg (fun z : K => (N_bad : K) * z) hrepr
    rw [hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgen : (pb.basis j : K) = (AdjoinRoot.root (cubicPolyRat c)) ^ (j : ℕ) := by
      rw [PowerBasis.coe_basis]; rfl
    have hθ : algebraMap (𝓞 K) K θO = AdjoinRoot.root (cubicPolyRat c) := rfl
    rw [hgen, hθ, Algebra.smul_def]
    have hq_eq : (mCoeff i j : K) = (N_bad : K) * algebraMap ℚ K (qCoeff i j) := by
      have h1 := congrArg (algebraMap ℚ K) (hmCoeff_eq i j)
      simpa using h1
    rw [hq_eq]
    change (N_bad : K) * (algebraMap ℚ K (qCoeff i j) *
      (AdjoinRoot.root (cubicPolyRat c)) ^ (j : ℕ)) = _
    ring
  let polyBasis (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) : ℤ[X] :=
    ∑ j : Fin pb.dim, C (mCoeff i j) * X ^ (j : ℕ)
  let polyOf (x : 𝓞 K) : ℤ[X] :=
    ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), C (bO.repr x i) * polyBasis i
  have haeval_polyOf : ∀ x : 𝓞 K, Polynomial.aeval θO (polyOf x) = (N_bad : 𝓞 K) * x := by
    intro x
    have hx := (bO.sum_repr x).symm
    conv_rhs => rw [hx, Finset.mul_sum]
    dsimp only [polyOf, polyBasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_sum, zsmul_eq_mul,
      show (algebraMap ℤ (𝓞 K)) (bO.repr x i) = ((bO.repr x i : ℤ) : 𝓞 K) from rfl]
    have hsum_j :
        (∑ j : Fin pb.dim, (Polynomial.aeval θO) (C (mCoeff i j) * X ^ (j : ℕ))) =
          ∑ j : Fin pb.dim, (mCoeff i j : 𝓞 K) * θO ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [hsum_j, ← hbO_eq i]
    ring
  refine ⟨N_bad, hN_pos, fun {p} hp hndvd => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [nuCubic_eq_card]
  have hNp_ne : (N_bad : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  -- Construct ψ_t : 𝓞 K →+* ZMod p for every root t : ZMod p
  let mkHom (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0) : 𝓞 K →+* ZMod p :=
    let ev : ℤ[X] →+* ZMod p := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) t
    have hev_zero : ∀ {P₁ P₂ : ℤ[X]},
        Polynomial.aeval θO P₁ = Polynomial.aeval θO P₂ → ev P₁ = ev P₂ := by
      intro P₁ P₂ hEq
      have hdvd : cubicPolyInt c ∣ (P₁ - P₂) :=
        cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero c (P₁ - P₂) (by rw [map_sub, hEq, sub_self])
      rcases hdvd with ⟨Q, hQ⟩
      have hsub : ev (P₁ - P₂) = 0 := by
        rw [hQ, map_mul]
        have hc0 : ev (cubicPolyInt c) = 0 := by
          dsimp only [ev]
          rw [Polynomial.coe_eval₂RingHom, eval_cubicPolyInt_zmod, ht]
        rw [hc0, zero_mul]
      rwa [map_sub, sub_eq_zero] at hsub
    { toFun := fun x => (N_bad : ZMod p)⁻¹ * ev (polyOf x)
      map_zero' := by
        have h0 : ev (polyOf 0) = ev 0 :=
          hev_zero (by rw [haeval_polyOf, mul_zero, map_zero])
        rw [h0, map_zero, mul_zero]
      map_one' := by
        have h1 : ev (polyOf 1) = ev (C (N_bad : ℤ)) :=
          hev_zero (by rw [haeval_polyOf, mul_one, Polynomial.aeval_C]; simp)
        rw [h1]
        have hcN : ev (C (N_bad : ℤ)) = (N_bad : ZMod p) := by
          dsimp only [ev]; simp
        rw [hcN, inv_mul_cancel₀ hNp_ne]
      map_add' := fun x y => by
        have ha : ev (polyOf (x + y)) = ev (polyOf x + polyOf y) :=
          hev_zero (by rw [map_add, haeval_polyOf, haeval_polyOf, haeval_polyOf, mul_add])
        rw [ha, map_add, mul_add]
      map_mul' := fun x y => by
        have hm : ev (C (N_bad : ℤ) * polyOf (x * y)) = ev (polyOf x * polyOf y) :=
          hev_zero (by
            rw [map_mul, map_mul, Polynomial.aeval_C, haeval_polyOf, haeval_polyOf, haeval_polyOf]
            simp; ring)
        rw [map_mul, map_mul] at hm
        have hcN : ev (C (N_bad : ℤ)) = (N_bad : ZMod p) := by dsimp only [ev]; simp
        rw [hcN] at hm
        field_simp [hNp_ne]
        linear_combination hm }
  have mkHom_theta : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      mkHom t ht θO = t := by
    intro t ht
    let ev : ℤ[X] →+* ZMod p := Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) t
    have hdvd : cubicPolyInt c ∣ (polyOf θO - C (N_bad : ℤ) * X) :=
      cubicPolyInt_dvd_of_aeval_thetaInt_eq_zero c _ (by
        rw [map_sub, haeval_polyOf, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change (N_bad : 𝓞 K) * θO - ((algebraMap ℤ (𝓞 K)) (N_bad : ℤ)) * θO = 0
        simp)
    rcases hdvd with ⟨Q, hQ⟩
    have hev_diff : ev (polyOf θO - C (N_bad : ℤ) * X) = 0 := by
      rw [hQ, map_mul]
      have hc0 : ev (cubicPolyInt c) = 0 := by
        dsimp only [ev]; rw [Polynomial.coe_eval₂RingHom, eval_cubicPolyInt_zmod, ht]
      rw [hc0, zero_mul]
    have hev_eq : ev (polyOf θO) = (N_bad : ZMod p) * t := by
      rw [map_sub, sub_eq_zero] at hev_diff
      rw [hev_diff]
      dsimp only [ev]; simp
    change (N_bad : ZMod p)⁻¹ * ev (polyOf θO) = t
    rw [hev_eq, ← mul_assoc, inv_mul_cancel₀ hNp_ne, one_mul]
  have mkHom_surj : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      Function.Surjective (mkHom t ht) := by
    intro t ht z
    refine ⟨(z.val : 𝓞 K), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  -- Map each root t to a degree-1 FinPlace above p
  let toPlace (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0) : FinPlace K :=
    { asIdeal := RingHom.ker (mkHom t ht)
      isPrime := RingHom.ker_isPrime (mkHom t ht)
      ne_bot := by
        intro hbot
        have hp_mem : (p : 𝓞 K) ∈ RingHom.ker (mkHom t ht) := by
          rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
        rw [hbot, Ideal.mem_bot] at hp_mem
        have hp_zero : (p : ℕ) = 0 := Nat.cast_eq_zero.mp hp_mem
        exact hp.ne_zero hp_zero }
  have toPlace_mem_ones : ∀ (t : ZMod p) (ht : evalCubicRing (ZMod p) c t = 0),
      toPlace t ht ∈ PIT.ones K ⟨p, hp⟩ := by
    intro t ht
    let v := toPlace t ht
    have hv_res : v.resPrime.val = p := by
      rw [← v.prime_mem_iff p hp]
      change (p : 𝓞 K) ∈ RingHom.ker (mkHom t ht)
      rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
    have hv_norm : v.asIdeal.absNorm = p := by
      have heq := RingHom.quotientKerEquivOfSurjective (mkHom_surj t ht)
      calc v.asIdeal.absNorm
          = Nat.card (𝓞 K ⧸ RingHom.ker (mkHom t ht)) := rfl
        _ = Nat.card (ZMod p) := Nat.card_congr heq.toEquiv
        _ = p := Nat.card_zmod p
    have hvf : v.f = 1 := by
      have hpow : p ^ v.f = p ^ 1 :=
        calc p ^ v.f = v.resPrime.val ^ v.f := by rw [hv_res]
          _ = v.asIdeal.absNorm := v.absNorm_eq.symm
          _ = p ^ 1 := by rw [hv_norm, pow_one]
      exact Nat.pow_right_injective hp.two_le hpow
    change v ∈ (pPlaces K p).filter (fun w => w.f = 1)
    rw [Finset.mem_filter, mem_pPlaces]
    exact ⟨hv_res, hvf⟩
  refine Finset.card_bij (fun t ht => toPlace t (Finset.mem_filter.mp ht).2)
    (fun t ht => toPlace_mem_ones t (Finset.mem_filter.mp ht).2)
    (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    (fun v hv => ?_)
  · have hker : RingHom.ker (mkHom t₁ (Finset.mem_filter.mp ht₁).2) =
        RingHom.ker (mkHom t₂ (Finset.mem_filter.mp ht₂).2) :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal heq
    have hhom := ringHom_to_zmod_eq_of_ker_eq _ _ hker
    have hθ_eq := congrArg (fun φ : 𝓞 K →+* ZMod p => φ θO) hhom
    rwa [mkHom_theta t₁ (Finset.mem_filter.mp ht₁).2,
      mkHom_theta t₂ (Finset.mem_filter.mp ht₂).2] at hθ_eq
  · change v ∈ (pPlaces K p).filter (fun w => w.f = 1) at hv
    rw [Finset.mem_filter, mem_pPlaces] at hv
    rcases hv with ⟨hv_res, hvf⟩
    have hp_mem : (p : 𝓞 K) ∈ v.asIdeal := (v.prime_mem_iff p hp).mpr hv_res
    have hp_quot : ((p : ℕ) : 𝓞 K ⧸ v.asIdeal) = 0 := by
      change Ideal.Quotient.mk v.asIdeal (p : 𝓞 K) = 0
      rwa [Ideal.Quotient.eq_zero_iff_mem]
    have hv_card : Nat.card (𝓞 K ⧸ v.asIdeal) = p := by
      change v.asIdeal.absNorm = p
      rw [v.absNorm_eq, hv_res, hvf, pow_one]
    have : Finite (𝓞 K ⧸ v.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hv_card]; exact hp.ne_zero)
    have : Nontrivial (𝓞 K ⧸ v.asIdeal) :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hv_card]; exact hp.one_lt)
    let ι : ZMod p →+* (𝓞 K ⧸ v.asIdeal) :=
      { toFun := fun z => ((z.val : ℕ) : 𝓞 K ⧸ v.asIdeal)
        map_zero' := by simp
        map_one' := by rw [ZMod.val_one p, Nat.cast_one]
        map_add' := fun a b => by
          rw [ZMod.val_add]
          have hdiv := (Nat.mod_add_div (a.val + b.val) p).symm
          have hcast := congrArg (fun n : ℕ => (n : 𝓞 K ⧸ v.asIdeal)) hdiv
          push_cast at hcast
          rw [hp_quot, zero_mul, add_zero] at hcast
          exact hcast.symm
        map_mul' := fun a b => by
          rw [ZMod.val_mul]
          have hdiv := (Nat.mod_add_div (a.val * b.val) p).symm
          have hcast := congrArg (fun n : ℕ => (n : 𝓞 K ⧸ v.asIdeal)) hdiv
          push_cast at hcast
          rw [hp_quot, zero_mul, add_zero] at hcast
          exact hcast.symm }
    have hι_bij : Function.Bijective ι := by
      let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
      exact (Fintype.bijective_iff_injective_and_card ι).mpr
        ⟨ι.injective, by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hv_card]⟩
    let e : ZMod p ≃+* (𝓞 K ⧸ v.asIdeal) := RingEquiv.ofBijective ι hι_bij
    let φ_v : 𝓞 K →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk v.asIdeal)
    let t : ZMod p := φ_v θO
    have ht_root : evalCubicRing (ZMod p) c t = 0 := by
      have hθ0 : evalCubicRing (𝓞 K) c θO = 0 := by
        apply IsFractionRing.injective (𝓞 K) K
        unfold evalCubicRing
        simp only [map_add, map_mul, map_pow, map_intCast, map_zero]
        have hr := aeval_root_cubicPolyInt c
        unfold cubicPolyInt at hr
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hr
        have hθ : algebraMap (𝓞 K) K θO = AdjoinRoot.root (cubicPolyRat c) := rfl
        rw [hθ]
        simpa using hr
      have hmap := map_evalCubicRing φ_v c θO
      rw [hθ0, map_zero] at hmap
      exact hmap.symm
    have hker_φ : RingHom.ker φ_v = v.asIdeal := by
      ext x
      simp only [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem, φ_v]
    have hφ_eq_mk : φ_v = mkHom t ht_root := by
      ext x
      have hx_eq := congrArg φ_v (haeval_polyOf x)
      rw [map_mul, map_natCast] at hx_eq
      -- Evaluate φ_v (aeval θO (polyOf x)) = eval₂ _ t (polyOf x)
      have haev : φ_v (Polynomial.aeval θO (polyOf x)) =
          Polynomial.eval₂ (Int.castRingHom (ZMod p)) t (polyOf x) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
        ext n; simp
      rw [haev] at hx_eq
      change φ_v x = (N_bad : ZMod p)⁻¹ * Polynomial.eval₂ (Int.castRingHom (ZMod p)) t (polyOf x)
      rw [hx_eq, ← mul_assoc, inv_mul_cancel₀ hNp_ne, one_mul]
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht_root⟩, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    change RingHom.ker (mkHom t ht_root) = v.asIdeal
    rw [← hφ_eq_mk, hker_φ]

/-! ### Section 2: Rectangular Newman Contour Tauberian Theorem and `eulerProductAdic` -/

private def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))

private def rectBorder (a b T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc a b ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = a ∨ z.re = b) ∧ z.im ∈ uIcc (-T) T)}

private lemma rectBorder_subset_uIcc {a b T : ℝ} :
    rectBorder a b T ⊆ Set.uIcc a b ×ℂ Set.uIcc (-T) T := by
  intro z hz
  rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
  · exact ⟨hre, him ▸ Set.left_mem_uIcc⟩
  · exact ⟨hre, him ▸ Set.right_mem_uIcc⟩
  · exact ⟨hre ▸ Set.left_mem_uIcc, him⟩
  · exact ⟨hre ▸ Set.right_mem_uIcc, him⟩

private lemma zero_not_mem_rectBorder {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    (0 : ℂ) ∉ rectBorder a b T := by
  intro hmem
  rcases hmem with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith

private lemma continuousOn_horiz_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (uIcc a b) ∧
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I)) (uIcc a b) := by
  have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine ⟨hf.comp h1.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩),
    hf.comp h2.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)⟩

private lemma continuousOn_vert_of_rectBorder {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) :
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) ∧
      ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) := by
  have h1 : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h2 : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨hf.comp h1.continuousOn (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩),
    hf.comp h2.continuousOn (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)⟩

private lemma rectBoundary_congr {f g : ℂ → ℂ} {a b T : ℝ}
    (heq : ∀ z ∈ rectBorder a b T, f z = g z) :
    rectBoundary f a b T = rectBoundary g a b T := by
  unfold rectBoundary
  rw [intervalIntegral.integral_congr
      (fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)),
    intervalIntegral.integral_congr
      (fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)),
    intervalIntegral.integral_congr
      (fun y hy => heq _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)),
    intervalIntegral.integral_congr
      (fun y hy => heq _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩))]

private lemma rectBoundary_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorder a b T)) (hg : ContinuousOn g (rectBorder a b T)) :
    rectBoundary (fun z => f z + g z) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  obtain ⟨hfh1, hfh2⟩ := continuousOn_horiz_of_rectBorder hf
  obtain ⟨hgh1, hgh2⟩ := continuousOn_horiz_of_rectBorder hg
  obtain ⟨hfv1, hfv2⟩ := continuousOn_vert_of_rectBorder hf
  obtain ⟨hgv1, hgv2⟩ := continuousOn_vert_of_rectBorder hg
  unfold rectBoundary
  rw [intervalIntegral.integral_add hfh1.intervalIntegrable hgh1.intervalIntegrable,
    intervalIntegral.integral_add hfh2.intervalIntegrable hgh2.intervalIntegrable,
    intervalIntegral.integral_add hfv2.intervalIntegrable hgv2.intervalIntegrable,
    intervalIntegral.integral_add hfv1.intervalIntegrable hgv1.intervalIntegrable]
  simp only [smul_eq_mul]
  ring

private lemma rectBoundary_const_mul (d : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun z => d * f z) a b T = d * rectBoundary f a b T := by
  unfold rectBoundary
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma rectBoundary_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    {a b T : ℝ}
    (hsub : uIcc a b ×ℂ uIcc (-T) T ⊆ U) (hf : DifferentiableOn ℂ f U) :
    rectBoundary f a b T = 0 := by
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    rw [hz_re, hw_re, hz_im, hw_im]
    exact hf.mono hsub
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  simpa only [rectBoundary, hz_re, hz_im, hw_re, hw_im] using h0

private lemma vertical_inv_integral {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
  have hinv_eq : ∀ y : ℝ,
      ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hden_ne_c : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden_pos y).ne'
    have hmul :
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
          (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
            Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((δ : ℂ) + (y : ℂ) * Complex.I) *
            ((δ : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) -
              Complex.I * ((y : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ))))
          = ((δ : ℂ) ^ 2 - (y : ℂ) ^ 2 * (Complex.I * Complex.I)) /
              ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by ring
        _ = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) := by rw [hI2]; ring
        _ = 1 := div_self (by simpa using hden_ne_c)
    have hne_z : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    apply mul_left_cancel₀ hne_z
    rw [mul_inv_cancel₀ hne_z, hmul]
  simp_rw [hinv_eq]
  have hc1 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne')
  have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne'))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hint_re :
      (∫ y : ℝ in (-T)..T, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
    have hreal : (∫ y : ℝ in (-T)..T, δ / (δ ^ 2 + y ^ 2)) = 2 * Real.arctan (T / δ) := by
      have hInt : IntervalIntegrable (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.arctan (y / δ))
        (f' := fun y : ℝ => δ / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hd := ((hasDerivAt_id' y).div_const δ).arctan
          refine hd.congr_deriv ?_
          field_simp [hδ, (hden_pos y).ne'])
        hInt
      rw [hftc, neg_div, Real.arctan_neg]; ring
    rw [intervalIntegral.integral_ofReal, hreal]
  have hint_im : (∫ y : ℝ in (-T)..T, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ y : ℝ in (-T)..T, y / (δ ^ 2 + y ^ 2)) = 0 := by
      have hInt : IntervalIntegrable (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_id.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2))
        (f' := fun y : ℝ => y / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hpoly : HasDerivAt (fun u : ℝ => δ ^ 2 + u ^ 2) (2 * y) y := by
            simpa using ((hasDerivAt_pow 2 y).const_add (δ ^ 2))
          have hd := (hpoly.log (hden_pos y).ne').const_mul (1 / 2 : ℝ)
          refine hd.congr_deriv ?_
          field_simp [(hden_pos y).ne'])
        hInt
      rw [hftc, neg_sq, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hint_re, hint_im, mul_zero, sub_zero]

private lemma horiz_inv_diff_integral (a b : ℝ) {T : ℝ} (hT : T ≠ 0) :
    (∫ x : ℝ in a..b, ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) =
      Complex.I * ((2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) : ℂ) := by
  have hden_pos : ∀ x : ℝ, 0 < x ^ 2 + T ^ 2 := fun x =>
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hT)
  have hdiff_pt : ∀ x : ℝ,
      ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹ =
        Complex.I * ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    intro x
    have hden_ne_c : ((x ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hden_pos x).ne'
    have hz1 : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; exact hT him
    have hz2 : (x : ℂ) + (T : ℂ) * Complex.I ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; exact hT him
    apply mul_left_cancel₀ (mul_ne_zero hz1 hz2)
    have hprod : ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I) =
        ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc ((x : ℂ) + -(T : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)
          = (x : ℂ) ^ 2 - (T : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = (x : ℂ) ^ 2 + (T : ℂ) ^ 2 := by rw [hI2]; ring
    calc (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)) *
          (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹ - ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹)
        = (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) *
            ((x : ℂ) + (T : ℂ) * Complex.I) -
          ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) *
            (((x : ℂ) + (T : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) := by ring
      _ = ((x : ℂ) + (T : ℂ) * Complex.I) - ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
          rw [mul_inv_cancel₀ hz1, mul_inv_cancel₀ hz2, one_mul, mul_one]
      _ = Complex.I * ((2 * T : ℝ) : ℂ) := by push_cast; ring
      _ = (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * ((x : ℂ) + (T : ℂ) * Complex.I)) *
            (Complex.I * ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
          rw [hprod]
          push_cast at hden_ne_c ⊢
          field_simp [hden_ne_c]
  have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)⁻¹) := by
    refine (Complex.continuous_ofReal.add continuous_const).inv₀ fun x h0 => hT ?_
    have him := congrArg Complex.im h0; simp at him; exact him
  have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℂ) * Complex.I)⁻¹) := by
    refine (Complex.continuous_ofReal.add continuous_const).inv₀ fun x h0 => hT ?_
    have him := congrArg Complex.im h0; simp at him; exact him
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)]
  simp_rw [hdiff_pt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  congr 2
  have hInt : IntervalIntegrable (fun x : ℝ => 2 * T / (x ^ 2 + T ^ 2)) volume a b :=
    (continuous_const.div ((continuous_pow 2).add continuous_const)
      fun x => (hden_pos x).ne').intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => 2 * Real.arctan (x / T))
    (f' := fun x : ℝ => 2 * T / (x ^ 2 + T ^ 2))
    (fun x _ => by
      have hd := (((hasDerivAt_id' x).div_const T).arctan).const_mul 2
      refine hd.congr_deriv ?_
      field_simp [hT, (hden_pos x).ne']
      ring)
    hInt
  linarith [hftc]

private lemma rectBoundary_inv_zero {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectBoundary (fun z : ℂ => z⁻¹) (-δ) R R = (2 * Real.pi : ℂ) * Complex.I := by
  unfold rectBoundary
  rw [horiz_inv_diff_integral (-δ) R hR.ne',
    vertical_inv_integral hR.ne' R,
    vertical_inv_integral (neg_ne_zero.mpr hδ.ne') R]
  simp only [smul_eq_mul, div_self hR.ne', neg_div, div_neg, Real.arctan_neg, Real.arctan_one]
  have hinv_arc : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have h1 := Real.arctan_inv_of_pos (div_pos hδ hR)
    rwa [inv_div] at h1
  rw [hinv_arc]
  push_cast
  ring

private lemma rectBoundary_newman_residue {U : Set ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hU : IsOpen U) (hsub : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ U)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) :
    rectBoundary (fun z : ℂ => F z * (z⁻¹ + z / (R : ℂ) ^ 2)) (-δ) R R =
      (2 * Real.pi : ℂ) * Complex.I * F 0 := by
  have h0_mem : (0 : ℂ) ∈ U := by
    apply hsub
    have hre : (0 : ℝ) ∈ Set.uIcc (-δ) R := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩
    have him : (0 : ℝ) ∈ Set.uIcc (-R) R := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hR.le⟩
    exact ⟨by simpa using hre, by simpa using him⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hF
  let R_hol (z : ℂ) : ℂ := dslope F 0 z + F z * (z / (R : ℂ) ^ 2)
  have hR_diff : DifferentiableOn ℂ R_hol U :=
    hdslope.add (hF.mul (differentiableOn_id.div_const ((R : ℂ) ^ 2)))
  have hnot := zero_not_mem_rectBorder (by linarith : -δ < 0) hR hR
  have hcongr : rectBoundary (fun z : ℂ => F z * (z⁻¹ + z / (R : ℂ) ^ 2)) (-δ) R R =
      rectBoundary (fun z : ℂ => F 0 * z⁻¹ + R_hol z) (-δ) R R := by
    refine rectBoundary_congr fun z hz => ?_
    have hz0 : z ≠ 0 := fun h0 => hnot (h0 ▸ hz)
    have hds := sub_smul_dslope F 0 z
    simp only [sub_zero, smul_eq_mul] at hds
    have hFz : F z = F 0 + z * dslope F 0 z := by linear_combination -hds
    dsimp only [R_hol]
    calc F z * (z⁻¹ + z / (R : ℂ) ^ 2)
        = F z * z⁻¹ + F z * (z / (R : ℂ) ^ 2) := mul_add _ _ _
      _ = (F 0 + z * dslope F 0 z) * z⁻¹ + F z * (z / (R : ℂ) ^ 2) := by rw [← hFz]
      _ = F 0 * z⁻¹ + (dslope F 0 z + F z * (z / (R : ℂ) ^ 2)) := by
          rw [add_mul, mul_comm z (dslope F 0 z), mul_assoc, mul_inv_cancel₀ hz0, mul_one,
            add_assoc]
  have hcont1 : ContinuousOn (fun z : ℂ => F 0 * z⁻¹) (rectBorder (-δ) R R) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun z hz h0 => hnot (h0 ▸ hz))
  have hcont2 : ContinuousOn R_hol (rectBorder (-δ) R R) :=
    hR_diff.continuousOn.mono (rectBorder_subset_uIcc.trans hsub)
  rw [hcongr, rectBoundary_add hcont1 hcont2,
    rectBoundary_eq_zero_of_differentiableOn hsub hR_diff, add_zero,
    rectBoundary_const_mul, rectBoundary_inv_zero hδ hR]
  ring

private lemma norm_newmanKernel_horiz {R x sgn : ℝ} (hR : 1 ≤ R) (hx : |x| ≤ R)
    (hsgn : |sgn| = 1) :
    let z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R ^ 2 := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hsgn_sq : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn, one_pow]
  have him_z : |z.im| = R := by
    dsimp [z]; simp [abs_mul, hsgn, abs_of_pos hR_pos]
  have hR_le_z : R ≤ ‖z‖ := him_z ▸ Complex.abs_im_le_norm z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR_pos.trans_le hR_le_z)
  have hRc_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR_pos.ne'
  have hid : z⁻¹ + z / (R : ℂ) ^ 2 =
      ((x : ℂ) * ((x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I)) / ((R : ℂ) ^ 2 * z) := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hsgn_c : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_sq
    have hnum_eq : (R : ℂ) ^ 2 + z ^ 2 =
        (x : ℂ) * ((x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; push_cast
      calc (R : ℂ) ^ 2 + ((x : ℂ) + (sgn : ℂ) * (R : ℂ) * Complex.I) ^ 2
          = (x : ℂ) ^ 2 + 2 * (x : ℂ) * (sgn : ℂ) * (R : ℂ) * Complex.I +
              (R : ℂ) ^ 2 * (1 + (sgn : ℂ) ^ 2 * (Complex.I * Complex.I)) := by ring
        _ = (x : ℂ) * ((x : ℂ) + 2 * (sgn : ℂ) * (R : ℂ) * Complex.I) := by
            rw [hI2, hsgn_c]; ring
    rw [← hnum_eq]
    field_simp [hz_ne, hRc_ne]
  rw [hid, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg hR_pos.le]
  have hnum_le : ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(x : ℂ)‖ + ‖((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |x| + 2 * R := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          have : |2 * sgn * R| = 2 * R := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsgn, mul_one,
              abs_of_pos hR_pos]
          rw [this]
      _ ≤ 3 * R := by linarith
  calc |x| * ‖(x : ℂ) + ((2 * sgn * R : ℝ) : ℂ) * Complex.I‖ / (R ^ 2 * ‖z‖)
      ≤ |x| * (3 * R) / (R ^ 2 * R) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum_le (abs_nonneg x)) (by positivity)
          (mul_le_mul_of_nonneg_left hR_le_z (sq_nonneg R))
    _ = 3 * |x| / R ^ 2 := by field_simp [hR_pos.ne']

private lemma norm_newmanKernel_vert_R {R y sgn : ℝ} (hR : 1 ≤ R) (hy : |y| ≤ R)
    (hsgn : |sgn| = 1) :
    let z : ℂ := ((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 3 / R := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hre_z : |z.re| = R := by
    dsimp [z]; simp [abs_mul, hsgn, abs_of_pos hR_pos]
  have hR_le_z : R ≤ ‖z‖ := hre_z ▸ Complex.abs_re_le_norm z
  have hz_le_2R : ‖z‖ ≤ 2 * R := by
    dsimp [z]
    calc ‖((sgn * R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((sgn * R : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = R + |y| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn, one_mul, abs_of_pos hR_pos,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R := by linarith
  calc ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z⁻¹‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    _ ≤ R⁻¹ + (2 * R) / R ^ 2 :=
        add_le_add (inv_anti₀ hR_pos hR_le_z)
          (div_le_div_of_nonneg_right hz_le_2R (sq_nonneg R))
    _ = 3 / R := by field_simp [hR_pos.ne']; ring

private lemma norm_newmanKernel_vert_delta {δ R y : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hR : 1 ≤ R) (hy : |y| ≤ R) :
    let z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
    ‖z⁻¹ + z / (R : ℂ) ^ 2‖ ≤ 1 / δ + 2 / R := by
  intro z
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hδ_le_z : δ ≤ ‖z‖ := by
    have : |z.re| = δ := by dsimp [z]; simp [abs_of_pos hδ]
    exact this ▸ Complex.abs_re_le_norm z
  have hz_le : ‖z‖ ≤ 2 * R := by
    dsimp [z]
    calc ‖((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
        ≤ ‖((-δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ + |y| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hδ,
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 * R := by linarith
  calc ‖z⁻¹ + z / (R : ℂ) ^ 2‖
      ≤ ‖z‖⁻¹ + ‖z‖ / R ^ 2 := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    _ ≤ 1 / δ + (2 * R) / R ^ 2 := by
        rw [one_div]
        exact add_le_add (inv_anti₀ hδ hδ_le_z)
          (div_le_div_of_nonneg_right hz_le (sq_nonneg R))
    _ = 1 / δ + 2 / R := by congr 1; field_simp [hR_pos.ne']

private lemma sum_tail_newman_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ∧
      (∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ≤ 1 / σ := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hterm_le : ∀ k : ℕ,
      ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ) ≤
        ((N : ℝ) ^ σ / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + k + 1 : ℕ) : ℝ) ^ (-σ)) := by
    intro k
    set a : ℝ := ((N + k : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hab : a < a + 1 := lt_add_one a
    have hcont : ContinuousOn (fun u : ℝ => -(u ^ (-σ) / σ)) (Icc a (a + 1)) := by
      refine ContinuousOn.neg (ContinuousOn.div_const ?_ σ)
      exact (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le ha_pos hu.1)))
    have hderiv : ∀ u ∈ Ioo a (a + 1),
        HasDerivAt (fun t : ℝ => -(t ^ (-σ) / σ)) (u ^ (-(1 + σ))) u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans ha_pos hu.1
      have hd := ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hu_pos.ne')).div_const σ).neg
      refine hd.congr_deriv ?_
      have : -σ - 1 = -(1 + σ) := by ring
      rw [this]
      field_simp [hσ.ne']
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => -(t ^ (-σ) / σ))
      (fun u => u ^ (-(1 + σ))) hab hcont hderiv
    have hξ_pos : 0 < ξ := lt_trans ha_pos hξ_mem.1
    have hslope : (-( (a + 1) ^ (-σ) / σ ) - -(a ^ (-σ) / σ)) / ((a + 1) - a) =
        (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by ring
    rw [hslope] at hξ_eq
    have hmono : (a + 1) ^ (-(1 + σ)) ≤ ξ ^ (-(1 + σ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hξ_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
        (Real.rpow_le_rpow hξ_pos.le hξ_mem.2.le (by linarith))
    have h1 : ((N + 1 + k : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    have h2 : ((N + k + 1 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
    rw [h1, h2]
    have hrew : ((N : ℝ) / (a + 1)) ^ σ / (a + 1) = (N : ℝ) ^ σ * (a + 1) ^ (-(1 + σ)) := by
      have ha1_pos : 0 < a + 1 := by linarith
      rw [Real.div_rpow hN_pos.le ha1_pos.le, div_div, ← Real.rpow_add_one ha1_pos.ne',
        div_eq_mul_inv, ← Real.rpow_neg ha1_pos.le]
      congr 2; ring
    rw [hξ_eq] at hmono
    rw [hrew]
    calc (N : ℝ) ^ σ * (a + 1) ^ (-(1 + σ))
        ≤ (N : ℝ) ^ σ * ((a ^ (-σ) - (a + 1) ^ (-σ)) / σ) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hN_pos.le σ)
      _ = ((N : ℝ) ^ σ / σ) * (a ^ (-σ) - (a + 1) ^ (-σ)) := by ring
  have hpart : ∀ M : ℕ,
      (∑ k ∈ Finset.range M,
        ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) ≤ 1 / σ := by
    intro M
    calc (∑ k ∈ Finset.range M,
          ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.range M,
            ((N : ℝ) ^ σ / σ) * (((N + k : ℕ) : ℝ) ^ (-σ) - ((N + (k + 1) : ℕ) : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum fun k _ => by simpa [Nat.add_assoc] using hterm_le k
      _ = ((N : ℝ) ^ σ / σ) * (((N : ℝ) ^ (-σ)) - ((N + M : ℕ) : ℝ) ^ (-σ)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-σ))]
          simp
      _ ≤ ((N : ℝ) ^ σ / σ) * (N : ℝ) ^ (-σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((N + M : ℕ) : ℝ)) (-σ)]
      _ = 1 / σ := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  have hnn : ∀ k : ℕ, 0 ≤ ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ) :=
    fun k => by positivity
  have hsum : Summable (fun k : ℕ =>
      ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ σ / ((N + 1 + k : ℕ) : ℝ)) :=
    summable_of_sum_range_le hnn hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma sum_head_newman_le {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) :
    (N : ℝ) ^ (-σ) * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) ≤
      (N : ℝ) ^ (-σ) + 1 / σ + 1 / (N : ℝ) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hmvt_step : ∀ m : ℕ, 1 ≤ m →
      ∃ ξ ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        ξ ^ (σ - 1) = (((m + 1 : ℕ) : ℝ) ^ σ - (m : ℝ) ^ σ) / σ := by
    intro m hm
    have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
    have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ σ / σ) (Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
      (continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt (lt_of_lt_of_le hm_pos hu.1))).div_const σ
    have hderiv : ∀ u ∈ Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ σ / σ) (u ^ (σ - 1)) u := by
      intro u hu
      have hu_pos : 0 < u := lt_trans hm_pos hu.1
      refine ((Real.hasDerivAt_rpow_const (p := σ) (Or.inl hu_pos.ne')).div_const σ).congr_deriv ?_
      field_simp [hσ.ne']
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ σ / σ)
      (fun u => u ^ (σ - 1)) hlt hcont hderiv
    refine ⟨ξ, hξ_mem, ?_⟩
    rw [hξ_eq]
    have hdiff1 : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hdiff1, div_one, sub_div]
  rcases le_or_gt σ 1 with hσ1 | hσ1
  · -- Case 0 < σ ≤ 1: separate n = 1
    have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hrest : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) ≤ (N : ℝ) ^ σ / σ := by
      have hbij : (∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) =
          ∑ k ∈ Finset.range (N - 1), ((k + 2 : ℕ) : ℝ) ^ (σ - 1) := by
        refine Finset.sum_bij (fun n _ => n - 2)
          (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
          (fun n₁ hn₁ n₂ hn₂ h => by
            rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk => ⟨k + 2, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
          (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
      rw [hbij]
      calc (∑ k ∈ Finset.range (N - 1), ((k + 2 : ℕ) : ℝ) ^ (σ - 1))
          ≤ ∑ k ∈ Finset.range (N - 1),
              ((((k + 1 + 1 : ℕ) : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ) / σ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt_step (k + 1) (by omega)
            rw [← hξ_eq]
            have hξ_pos : 0 < ξ := lt_trans (by positivity) hξ_mem.1
            have hexp_neg : σ - 1 ≤ 0 := by linarith
            have hk2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 + 1 : ℕ) : ℝ) := rfl
            rw [hk2]
            exact Real.rpow_le_rpow_of_nonpos hξ_pos hξ_mem.2.le hexp_neg
        _ = (((N : ℝ) ^ σ - (1 : ℝ) ^ σ) / σ) := by
            rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ σ)]
            have hN1 : N - 1 + 1 = N := by omega
            simp [hN1]
        _ ≤ (N : ℝ) ^ σ / σ := by
            rw [Real.one_rpow, sub_div]
            linarith [div_pos zero_lt_one hσ]
    have hmul : (N : ℝ) ^ (-σ) * (1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1)) ≤
        (N : ℝ) ^ (-σ) + 1 / σ := by
      calc (N : ℝ) ^ (-σ) * (1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (σ - 1))
          ≤ (N : ℝ) ^ (-σ) * (1 + (N : ℝ) ^ σ / σ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (-σ) + ((N : ℝ) ^ (-σ) * (N : ℝ) ^ σ) / σ := by ring
        _ = (N : ℝ) ^ (-σ) + 1 / σ := by
            rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
    linarith [one_div_nonneg.mpr hN_pos.le]
  · -- Case 1 < σ: separate n = N
    have hsplit : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega)]
    have hrest : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) ≤ (N : ℝ) ^ σ / σ := by
      have hbij : (∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) =
          ∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) ^ (σ - 1) := by
        refine Finset.sum_bij (fun n _ => n - 1)
          (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
          (fun n₁ hn₁ n₂ hn₂ h => by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
          (fun k hk => ⟨k + 1, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
          (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
      rw [hbij]
      calc (∑ k ∈ Finset.range (N - 1), ((k + 1 : ℕ) : ℝ) ^ (σ - 1))
          ≤ ∑ k ∈ Finset.range (N - 1),
              ((((k + 1 + 1 : ℕ) : ℝ) ^ σ - ((k + 1 : ℕ) : ℝ) ^ σ) / σ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hmvt_step (k + 1) (by omega)
            rw [← hξ_eq]
            exact Real.rpow_le_rpow (by positivity) hξ_mem.1.le (by linarith)
        _ = (((N : ℝ) ^ σ - (1 : ℝ) ^ σ) / σ) := by
            rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ σ)]
            have hN1 : N - 1 + 1 = N := by omega
            simp [hN1]
        _ ≤ (N : ℝ) ^ σ / σ := by
            rw [Real.one_rpow, sub_div]; linarith [div_pos zero_lt_one hσ]
    have hN_term : (N : ℝ) ^ (-σ) * (N : ℝ) ^ (σ - 1) = 1 / (N : ℝ) := by
      rw [← Real.rpow_add hN_pos, show -σ + (σ - 1) = (-1 : ℝ) by ring,
        Real.rpow_neg_one, one_div]
    have hmul : (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1)) ≤
        1 / (N : ℝ) + 1 / σ := by
      calc (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (σ - 1))
          ≤ (N : ℝ) ^ (-σ) * ((N : ℝ) ^ (σ - 1) + (N : ℝ) ^ σ / σ) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (-σ) * (N : ℝ) ^ (σ - 1) + ((N : ℝ) ^ (-σ) * (N : ℝ) ^ σ) / σ := by ring
        _ = 1 / (N : ℝ) + 1 / σ := by
            rw [hN_term, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
    linarith [Real.rpow_nonneg hN_pos.le (-σ)]

set_option maxHeartbeats 1200000 in
/-- **Rectangular Newman Contour Tauberian Theorem at `z = 0`**:
Let `b : ℕ → ℝ` satisfy `b 0 = 0` and `|b n| ≤ C_b / n` for all `n ≥ 1`, with Dirichlet series
`g(z) = ∑'_{n ≥ 1} b_n n^{-z}` on `{z : ℂ | 0 < z.re}`. Suppose there exists `L₀ : ℝ` such that for
every `R ≥ 2`, `g` admits a holomorphic extension `G` to an open rectangle
`(-2δ, R + 1) ×ℂ (-R - 1, R + 1)` (`0 < δ ≤ 1/2`) satisfying `G 0 = L₀`. Then
`∑_{n = 1}^N b_n → L₀` as `N → ∞`. -/
theorem newman_dirichlet_zero_tendsto {b : ℕ → ℝ} {C_b : ℝ} (hC : 0 < C_b)
    (hb : ∀ n : ℕ, 1 ≤ n → |b n| ≤ C_b / (n : ℝ))
    {g : ℂ → ℂ}
    (hg_sum : ∀ {z : ℂ}, 0 < z.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (b n : ℂ) * (n : ℂ) ^ (-z)) (g z))
    {L₀ : ℝ}
    (hExt : ∀ R : ℝ, 2 ≤ R →
      ∃ (δ : ℝ) (G : ℂ → ℂ),
        0 < δ ∧ δ ≤ 1 / 2 ∧
        DifferentiableOn ℂ G (Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-R - 1) (R + 1)) ∧
        (∀ z ∈ Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-R - 1) (R + 1), 0 < z.re → G z = g z) ∧
        G 0 = (L₀ : ℂ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, b n) atTop (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max 2 ((60 * C_b + 20) / ε)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  obtain ⟨δ₀, G, hδ₀_pos, hδ₀_half, hG_diff, hG_eq, hG0⟩ := hExt R hR2
  let V : Set ℂ := Ioo (-2 * δ₀) (R + 1) ×ℂ Ioo (-R - 1) (R + 1)
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  -- Bound ‖G‖ on the compact strip [-δ₀, 0] ×ℂ [-R, R] ⊆ V
  let K_strip : Set ℂ := Icc (-δ₀) 0 ×ℂ Icc (-R) R
  have hK_comp : IsCompact K_strip := isCompact_Icc.reProdIm isCompact_Icc
  have hK_nonempty : K_strip.Nonempty :=
    ⟨0, ⟨⟨by simp [hδ₀_pos.le], by simp⟩, ⟨by simp [hR_pos.le], by simp [hR_pos.le]⟩⟩⟩
  have hK_sub_V : K_strip ⊆ V := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hG_cont_K : ContinuousOn (fun z : ℂ => ‖G z‖) K_strip :=
    continuous_norm.comp_continuousOn (hG_diff.continuousOn.mono hK_sub_V)
  obtain ⟨z_max, hz_max_mem, hz_max_ge⟩ := hK_comp.exists_isMaxOn hK_nonempty hG_cont_K
  let M_G : ℝ := max 1 ‖G z_max‖
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_le_MG : ∀ z ∈ K_strip, ‖G z‖ ≤ M_G := fun z hz =>
    (hz_max_ge hz).trans (le_max_right _ _)
  -- Shrink δ so that δ * M_G ≤ 1
  let δ : ℝ := min δ₀ (1 / (M_G + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := hδ_le_δ₀.trans hδ₀_half
  have hδ_MG : δ * M_G ≤ 1 := by
    calc δ * M_G ≤ (1 / (M_G + 1)) * M_G :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hMG_pos.le
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  let S (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, b n
  -- Logarithmic growth bound |S N| ≤ C_b * (N : ℝ) ^ (δ / 2) eventually? Even simpler:
  -- |S N| ≤ C_b * (1 + Real.log N), and N ^ (-δ) * (1 + Real.log N) → 0!
  have hS_bound : ∀ N : ℕ, 1 ≤ N → |S N| ≤ C_b * (1 + Real.log (N : ℝ)) := by
    intro N hN
    dsimp only [S]
    have h1 := sum_head_newman_le hN (show (0 : ℝ) < δ / 2 by positivity)
    -- Simpler direct harmonic bound: ∑_{n=1}^N 1/n ≤ 1 + log N
    have hharm : (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
      have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, div_one]
      have hrest : (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ)) ≤ Real.log (N : ℝ) := by
        have hbij : (∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ)) =
            ∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
          refine Finset.sum_bij (fun n _ => n - 2)
            (fun n hn => by rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
            (fun n₁ hn₁ n₂ hn₂ h => by rw [Finset.mem_Icc] at hn₁ hn₂; omega)
            (fun k hk => ⟨k + 2, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
            (fun n hn => by rw [Finset.mem_Icc] at hn; congr 2; omega)
        rw [hbij]
        calc (∑ k ∈ Finset.range (N - 1), (1 : ℝ) / ((k + 2 : ℕ) : ℝ))
            ≤ ∑ k ∈ Finset.range (N - 1),
                (Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
              have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
              have hlt : ((k + 1 : ℕ) : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
              obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun u => u⁻¹) hlt
                (Real.continuousOn_log.mono fun u hu => ne_of_gt (lt_of_lt_of_le hk1_pos hu.1))
                (fun u hu => Real.hasDerivAt_log (ne_of_gt (lt_trans hk1_pos hu.1)))
              have hdiff1 : ((k + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
              rw [hdiff1, div_one] at hξ_eq
              rw [← hξ_eq, one_div]
              exact inv_anti₀ (lt_trans hk1_pos hξ_mem.1) hξ_mem.2.le
          _ = Real.log (N : ℝ) - Real.log 1 := by
              rw [Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ))]
              have hN1 : N - 1 + 1 = N := by omega
              simp [hN1]
          _ = Real.log (N : ℝ) := by rw [Real.log_one, sub_zero]
      linarith
    calc |∑ n ∈ Finset.Icc 1 N, b n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |b n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, C_b * ((1 : ℝ) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mul_one_div]; exact hb n (Finset.mem_Icc.mp hn).1
      _ = C_b * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C_b * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hharm hC.le
  -- N^(-δ) * (1 + log N) → 0 and 1 / N → 0 as N → ∞
  have htend_N_inv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend_N_rpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_rpow_neg_atTop hδ_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have htend_S_decay : Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))
      atTop (𝓝 0) := by
    have hlog_le : ∀ᶠ N : ℕ in atTop,
        0 ≤ (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) ∧
          (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) ≤ (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
      refine ⟨by positivity, ?_⟩
      have hlog_bd : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
        have h1 : (δ / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
          calc (δ / 2) * Real.log (N : ℝ)
              ≤ Real.exp ((δ / 2) * Real.log (N : ℝ)) :=
                (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
            _ = (N : ℝ) ^ (δ / 2) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
        have hmul2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / δ by positivity)
        have hcancel : (2 / δ) * ((δ / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
          field_simp [hδ_pos.ne']
        linarith
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (δ / 2) :=
        Real.one_le_rpow hN1 (half_pos hδ_pos).le
      calc (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)
          ≤ ((1 + 2 / δ) * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
        _ = (1 + 2 / δ) * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ)) := by ring
        _ = (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hupper : Tendsto (fun N : ℕ => (1 + 2 / δ) * (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (tendsto_rpow_neg_atTop (half_pos hδ_pos)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [mul_zero] using hcomp.const_mul (1 + 2 / δ)
    exact squeeze_zero' (hlog_le.mono fun _ h => h.1) (hlog_le.mono fun _ h => h.2) hupper
  -- Main contour estimate for all N ≥ 2
  have hmain_bd : ∀ N : ℕ, 2 ≤ N →
      2 * Real.pi * |S N - L₀| ≤
        (42 * C_b + 6) / R +
          12 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
          12 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) +
          2 * R * (1 / δ + 2 / R) *
            (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
    intro N hN2
    have hN1 : 1 ≤ N := by omega
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
    have hNc_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    let K_R (z : ℂ) : ℂ := z⁻¹ + z / (R : ℂ) ^ 2
    let F_N (z : ℂ) : ℂ := (G z - (S N : ℂ)) * (N : ℂ) ^ z
    have hFN_diff : DifferentiableOn ℂ F_N V := by
      have hNz_diff : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ z) := by
        have hfn : (fun z : ℂ => (N : ℂ) ^ z) =
            fun z : ℂ => Complex.exp (z * (Real.log (N : ℝ) : ℂ)) := by
          ext z
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN_pos.ne'),
            ← Complex.ofReal_log hN_pos.le, mul_comm]
        rw [hfn]
        exact ((differentiable_id.mul_const _).cexp)
      exact (hG_diff.sub (differentiableOn_const _)).mul hNz_diff.differentiableOn
    have hsub_rect : Set.uIcc (-δ) R ×ℂ Set.uIcc (-R) R ⊆ V := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      intro z hz
      exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
    have hres := rectBoundary_newman_residue hδ_pos hR_pos hV_open hsub_rect hFN_diff
    have hFN0 : F_N 0 = ((L₀ - S N : ℝ) : ℂ) := by
      dsimp only [F_N]; rw [hG0, Complex.cpow_zero, mul_one]; push_cast; ring
    rw [hFN0] at hres
    -- Construct entire H_N for the finite head sum
    let φ_N (z : ℂ) : ℂ :=
      -(∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) * (N : ℂ) ^ z
    have hφ_diff : Differentiable ℂ φ_N := by
      have hNz : Differentiable ℂ (fun z : ℂ => (N : ℂ) ^ z) := by
        have hfn : (fun z : ℂ => (N : ℂ) ^ z) =
            fun z : ℂ => Complex.exp (z * (Real.log (N : ℝ) : ℂ)) := by
          ext z
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hN_pos.ne'),
            ← Complex.ofReal_log hN_pos.le, mul_comm]
        rw [hfn]; exact (differentiable_id.mul_const _).cexp
      have hsum_diff : Differentiable ℂ
          (fun z : ℂ => ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) := by
        refine Differentiable.fun_sum fun n hn => ?_
        have hn_pos : 0 < (n : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1)
        have hfn : (fun z : ℂ => (b n : ℂ) * (1 - (n : ℂ) ^ (-z))) =
            fun z : ℂ => (b n : ℂ) * (1 - Complex.exp ((-z) * (Real.log (n : ℝ) : ℂ))) := by
          ext z
          congr 2
          rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn_pos.ne'),
            ← Complex.ofReal_log hn_pos.le, mul_comm]
        rw [hfn]
        exact (((differentiable_id.neg.mul_const _).cexp).const_sub 1).const_mul _
      exact hsum_diff.neg.mul hNz
    have hφ0 : φ_N 0 = 0 := by dsimp [φ_N]; simp
    let H_N (z : ℂ) : ℂ := dslope φ_N 0 z + φ_N z * (z / (R : ℂ) ^ 2)
    have hH_diff : Differentiable ℂ H_N := by
      have hds : DifferentiableOn ℂ (dslope φ_N 0) univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hφ_diff.differentiableOn
      exact (differentiableOn_univ.mp hds).add
        (hφ_diff.mul (differentiable_id.div_const ((R : ℂ) ^ 2)))
    have hH_zero_rect : rectBoundary H_N (-R) R R = 0 :=
      rectBoundary_eq_zero_of_differentiableOn (Set.subset_univ _) hH_diff.differentiableOn
    have hH_eq_ne : ∀ {z : ℂ}, z ≠ 0 → H_N z = φ_N z * K_R z := by
      intro z hz
      have hds := sub_smul_dslope φ_N 0 z
      rw [hφ0] at hds; simp only [sub_zero, smul_eq_mul] at hds
      have hd_eq : dslope φ_N 0 z = φ_N z * z⁻¹ := by
        apply mul_left_cancel₀ hz
        rw [← mul_assoc, mul_comm z (φ_N z), mul_assoc, mul_inv_cancel₀ hz, mul_one]
        linear_combination hds
      dsimp only [H_N, K_R]
      rw [hd_eq, mul_add]
    have hφ_alt : ∀ z : ℂ,
        φ_N z = ((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z := by
      intro z
      dsimp only [φ_N, S]
      push_cast
      have : ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (1 - (n : ℂ) ^ (-z)) =
          (∑ n ∈ Finset.Icc 1 N, (b n : ℂ)) -
            ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      rw [this]; ring
    -- Norm bounds for N^z and n^(-z) * N^z
    have hnorm_cpow : ∀ {y : ℝ}, 0 < y → ∀ z : ℂ, ‖(y : ℂ) ^ z‖ = y ^ z.re := by
      intro y hy z
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le, Complex.norm_exp]
      have : ((Real.log y : ℂ) * z).re = z.re * Real.log y := by simp [mul_comm]
      rw [this, Real.rpow_def_of_pos hy, mul_comm]
    have hnorm_nat_cpow : ∀ {m : ℕ}, 1 ≤ m → ∀ z : ℂ, ‖(m : ℂ) ^ z‖ = (m : ℝ) ^ z.re := by
      intro m hm z
      rw [← Complex.ofReal_natCast]
      exact hnorm_cpow (by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)) z
    -- Pointwise tail bound on Re(z) > 0 in V
    have hdiff_pos_le : ∀ {z : ℂ}, z ∈ V → 0 < z.re →
        ‖F_N z * K_R z - H_N z‖ ≤ (C_b / z.re) * ‖K_R z‖ := by
      intro z hzV hz_re
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
      rw [hH_eq_ne hz0, hφ_alt z]
      have hsub_F : F_N z * K_R z -
          (((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z) * K_R z =
          ((g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z) * K_R z := by
        dsimp only [F_N]; rw [hG_eq z hzV hz_re]; ring
      rw [hsub_F, norm_mul, norm_mul, hnorm_nat_cpow hN1 z]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      -- Tail of HasSum hg_sum hz_re
      let f_term (n : ℕ) : ℂ := if n = 0 then 0 else (b n : ℂ) * (n : ℂ) ^ (-z)
      have hsum_f := hg_sum hz_re
      have hhead : ∑ n ∈ Finset.range (N + 1), f_term n =
          ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z) := by
        have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hr, Finset.sum_insert (by simp)]
        have hf0 : f_term 0 = 0 := rfl
        rw [hf0, zero_add]
        exact Finset.sum_congr rfl fun n hn => ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)
      have hshift_sum : HasSum (fun k : ℕ => f_term (k + (N + 1)))
          (g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) := by
        rw [← hhead]
        have hsum_f' : HasSum f_term
            ((g z - ∑ n ∈ Finset.range (N + 1), f_term n) +
              ∑ n ∈ Finset.range (N + 1), f_term n) := by
          simpa only [sub_add_cancel] using hsum_f
        exact (hasSum_nat_add_iff (f := f_term) (N + 1)).mpr hsum_f'
      obtain ⟨htail_summable, htail_le⟩ := sum_tail_newman_le hN1 hz_re
      have hnorm_tail :
          ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re ≤
            C_b * ∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ) := by
        have h1 : ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ ≤
            ∑' k : ℕ, (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re) := by
          rw [← hshift_sum.tsum_eq]
          have hmaj : Summable (fun k : ℕ =>
              (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) := by
            have heq_fn : (fun k : ℕ =>
                (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) =
                fun k : ℕ => (C_b * (N : ℝ) ^ (-z.re)) *
                  (((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ)) := by
              ext k
              have hm_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
              rw [Real.div_rpow hN_pos.le hm_pos.le, Real.rpow_neg hm_pos.le,
                Real.rpow_neg hN_pos.le]
              field_simp [hN_pos.ne', hm_pos.ne', (Real.rpow_pos_of_pos hN_pos z.re).ne',
                (Real.rpow_pos_of_pos hm_pos z.re).ne']
            rw [heq_fn]
            exact htail_summable.mul_left _
          refine norm_tsum_le_tsum_norm ?_ |>.trans (Summable.tsum_le_tsum (fun k => ?_) ?_ hmaj)
          · refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
            have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
          · have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
          · refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
            have hk_ne : k + (N + 1) ≠ 0 := by omega
            dsimp only [f_term]
            rw [ite_eq_right hk_ne, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show ((k + (N + 1) : ℕ) : ℂ) = (((N + 1 + k : ℕ) : ℝ) : ℂ) by push_cast; ring,
              hnorm_cpow (by positivity : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ)), Complex.neg_re,
              show k + (N + 1) = N + 1 + k by omega]
            exact mul_le_mul_of_nonneg_right (hb (N + 1 + k) (by omega))
              (Real.rpow_nonneg (by positivity) _)
        calc ‖g z - ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re
            ≤ (∑' k : ℕ, (C_b / ((N + 1 + k : ℕ) : ℝ)) * ((N + 1 + k : ℕ) : ℝ) ^ (-z.re)) *
                (N : ℝ) ^ z.re :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
          _ = ∑' k : ℕ, C_b * (((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ)) := by
              rw [← tsum_mul_right]
              refine tsum_congr fun k => ?_
              have hm_pos : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
              rw [Real.div_rpow hN_pos.le hm_pos.le, Real.rpow_neg hm_pos.le]
              field_simp [hm_pos.ne', (Real.rpow_pos_of_pos hm_pos z.re).ne']
          _ = C_b * ∑' k : ℕ, ((N : ℝ) / ((N + 1 + k : ℕ) : ℝ)) ^ z.re / ((N + 1 + k : ℕ) : ℝ) :=
              tsum_mul_left
      exact hnorm_tail.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htail_le hC.le)
    -- Pointwise head sum bound on Re(z) = -σ < 0
    have hhead_neg_le : ∀ {z : ℂ}, z.re < 0 →
        ‖(∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z‖ ≤
          C_b * ((N : ℝ) ^ z.re + 1 / (-z.re) + 1 / (N : ℝ)) := by
      intro z hz_neg
      set σ : ℝ := -z.re
      have hσ_pos : 0 < σ := by dsimp [σ]; linarith
      rw [norm_mul, hnorm_nat_cpow hN1 z]
      have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ ≤
          C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1) := by
        calc ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖(b n : ℂ) * (n : ℂ) ^ (-z)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Icc 1 N, C_b * (n : ℝ) ^ (σ - 1) := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hn1 (-z),
                Complex.neg_re]
              calc |b n| * (n : ℝ) ^ σ
                  ≤ (C_b / (n : ℝ)) * (n : ℝ) ^ σ :=
                    mul_le_mul_of_nonneg_right (hb n hn1) (Real.rpow_nonneg hn_pos.le _)
                _ = C_b * (n : ℝ) ^ (σ - 1) := by
                    rw [div_mul_eq_mul_div, mul_div_assoc, Real.rpow_sub hn_pos, Real.rpow_one]
          _ = C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1) := (Finset.mul_sum _ _ _).symm
      have hz_re_eq : z.re = -σ := by dsimp [σ]; ring
      calc ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)‖ * (N : ℝ) ^ z.re
          ≤ (C_b * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) * (N : ℝ) ^ (-σ) := by
            rw [hz_re_eq]
            exact mul_le_mul_of_nonneg_right hsum_le (Real.rpow_nonneg hN_pos.le _)
        _ = C_b * ((N : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (σ - 1)) := by ring
        _ ≤ C_b * ((N : ℝ) ^ (-σ) + 1 / σ + 1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_head_newman_le hN1 hσ_pos) hC.le
        _ = C_b * ((N : ℝ) ^ z.re + 1 / (-z.re) + 1 / (N : ℝ)) := by dsimp [σ]; rw [neg_neg]
    -- Decompose 2πi(L₀ - S N) = rectBoundary (F_N * K_R) (-δ) R R - rectBoundary H_N (-R) R R
    have h2pi_eq : (2 * Real.pi : ℂ) * Complex.I * ((L₀ - S N : ℝ) : ℂ) =
        rectBoundary (fun z => F_N z * K_R z) (-δ) R R - rectBoundary H_N (-R) R R := by
      rw [hres, hH_zero_rect, sub_zero]
    -- Split horizontal integrals of F_N * K_R on [-δ, R] and H_N on [-R, R]
    have hcont_FK : ∀ sgn : ℝ, |sgn| = 1 →
        ContinuousOn (fun x : ℝ =>
          F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
            K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) (Icc (-δ) R) := by
      intro sgn hsgn
      have hL : Continuous (fun x : ℝ => (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) :=
        Complex.continuous_ofReal.add continuous_const
      refine (hFN_diff.continuousOn.comp hL.continuousOn fun x hx => ?_).mul ?_
      · exact ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
          ⟨by simp; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
           by simp; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
      · refine ((hL.continuousOn.inv₀ fun x _ h0 => ?_).add
          (hL.continuousOn.div_const ((R : ℂ) ^ 2)))
        have him := congrArg Complex.im h0
        simp at him
        rcases him with h0s | h0R
        · rw [h0s, abs_zero] at hsgn; norm_num at hsgn
        · exact hR_pos.ne' h0R
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖(∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R,
            H_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I))‖ ≤
          (15 * C_b + 3) / R +
            3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
      intro sgn hsgn
      let g1 (x : ℝ) : ℂ :=
        F_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I) *
          K_R ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
      let g2 (x : ℝ) : ℂ := H_N ((x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I)
      have hc_g1 : ContinuousOn g1 (Icc (-δ) R) := hcont_FK sgn hsgn
      have hc_g2 : Continuous g2 :=
        hH_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)
      have hi_g1_neg : IntervalIntegrable g1 volume (-δ) 0 :=
        (hc_g1.mono (by
          rw [Set.uIcc_of_le (by linarith)]
          exact Icc_subset_Icc_right hR_pos.le)).intervalIntegrable
      have hi_g1_pos : IntervalIntegrable g1 volume 0 R :=
        (hc_g1.mono (by
          rw [Set.uIcc_of_le hR_pos.le]
          exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
      have hsp1 : (∫ x : ℝ in (-δ)..R, g1 x) =
          (∫ x : ℝ in (-δ)..0, g1 x) + (∫ x : ℝ in (0 : ℝ)..R, g1 x) :=
        (intervalIntegral.integral_add_adjacent_intervals hi_g1_neg hi_g1_pos).symm
      have hsp2 : (∫ x : ℝ in (-R)..R, g2 x) =
          ((∫ x : ℝ in (-R)..(-δ), g2 x) + (∫ x : ℝ in (-δ)..0, g2 x)) +
            (∫ x : ℝ in (0 : ℝ)..R, g2 x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hc_g2.intervalIntegrable (-R) (-δ))
          (hc_g2.intervalIntegrable (-δ) 0),
          intervalIntegral.integral_add_adjacent_intervals (hc_g2.intervalIntegrable (-R) 0)
            (hc_g2.intervalIntegrable 0 R)]
      have hdiff_sp : (∫ x : ℝ in (-δ)..R, g1 x) - (∫ x : ℝ in (-R)..R, g2 x) =
          (∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)) +
            (∫ x : ℝ in (-δ)..0, (g1 x - g2 x)) -
            (∫ x : ℝ in (-R)..(-δ), g2 x) := by
        rw [hsp1, hsp2,
          intervalIntegral.integral_sub hi_g1_pos (hc_g2.intervalIntegrable 0 R),
          intervalIntegral.integral_sub hi_g1_neg (hc_g2.intervalIntegrable (-δ) 0)]
        ring
      rw [hdiff_sp]
      -- Bound piece A: [0, R]
      have hA : ‖∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)‖ ≤ 3 * C_b / R := by
        have hpt : ∀ x ∈ Ι (0 : ℝ) R, ‖g1 x - g2 x‖ ≤ 3 * C_b / R ^ 2 := by
          intro x hx_ioc
          rw [Set.uIoc_of_le hR_pos.le] at hx_ioc
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hzV : z ∈ V := ⟨⟨by simp [z]; linarith [hx_ioc.1], by simp [z]; linarith [hx_ioc.2]⟩,
            ⟨by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
             by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
          have hz_re : z.re = x := by simp [z]
          have h1 := hdiff_pos_le hzV (by rw [hz_re]; exact hx_ioc.1)
          have h2 := norm_newmanKernel_horiz hR1 (by rw [abs_of_pos hx_ioc.1]; exact hx_ioc.2) hsgn
          calc ‖g1 x - g2 x‖
              ≤ (C_b / x) * (3 * |x| / R ^ 2) := by
                rw [hz_re] at h1
                exact h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg hC.le hx_ioc.1.le))
            _ = 3 * C_b / R ^ 2 := by
                rw [abs_of_pos hx_ioc.1]; field_simp [hx_ioc.1.ne', hR_pos.ne']
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        rw [sub_zero, abs_of_pos hR_pos]
        exact le_of_eq (by field_simp [hR_pos.ne'])
      -- Bound piece B: [-δ, 0]
      have hB : ‖∫ x : ℝ in (-δ)..0, (g1 x - g2 x)‖ ≤ (3 + 9 * C_b) / R := by
        have hpt : ∀ x ∈ Ι (-δ) (0 : ℝ), ‖g1 x - g2 x‖ ≤ (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) := by
          intro x hx_ioc
          rw [Set.uIoc_of_le (by linarith)] at hx_ioc
          -- Note x ∈ (-δ, 0]; wait: Ι (-δ) 0 = Ioc (-δ) 0, handle x = 0 separately!
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hz0 : z ≠ 0 := by
            intro h0
            have him := congrArg Complex.im h0; simp [z] at him
            rcases him with hs0 | hR0
            · rw [hs0, abs_zero] at hsgn; norm_num at hsgn
            · exact hR_pos.ne' hR0
          have hg12 : g1 x - g2 x =
              (G z * (N : ℂ) ^ z - (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z) *
                K_R z := by
            dsimp only [g1, g2, F_N]
            rw [hH_eq_ne hz0, hφ_alt z]
            ring
          rw [hg12, norm_mul]
          have hzK : z ∈ K_strip := ⟨⟨by simp [z]; linarith [hx_ioc.1], by simp [z]; exact hx_ioc.2⟩,
            ⟨by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith,
             by simp [z]; rcases eq_or_eq_neg_of_abs_eq hsgn with rfl | rfl <;> linarith⟩⟩
          have hGz : ‖G z * (N : ℂ) ^ z‖ ≤ M_G := by
            rw [norm_mul, hnorm_nat_cpow hN1 z]
            have hre_le : z.re ≤ 0 := by simpa [z] using hx_ioc.2
            have hNr : (N : ℝ) ^ z.re ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) hre_le
            exact (mul_le_of_le_one_right (norm_nonneg _) hNr).trans (hG_le_MG z hzK)
          have hx_abs : |x| ≤ δ := by rw [abs_of_nonpos hx_ioc.2]; linarith [hx_ioc.1]
          have hKR := norm_newmanKernel_horiz hR1 (hx_abs.trans (by linarith)) hsgn
          rcases eq_or_lt_of_le hx_ioc.2 with rfl | hx_neg
          · -- At x = 0, K_R(0 + sgn*R*I) = 0!
            have hKR0 : ‖K_R z‖ ≤ 0 := by
              dsimp only [K_R]
              exact hKR.trans_eq (by simp)
            have hKR_eq0 : ‖K_R z‖ = 0 := le_antisymm hKR0 (norm_nonneg _)
            rw [hKR_eq0, mul_zero]
            positivity
          · have hz_neg : z.re < 0 := by simpa [z] using hx_neg
            have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
            have hhd := hhead_neg_le hz_neg
            have hz_re : z.re = x := by simp [z]
            rw [hz_re] at hhd
            have habs_x : |x| = -x := abs_of_neg hx_neg
            calc ‖G z * (N : ℂ) ^ z - (∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) * (N : ℂ) ^ z‖ *
                  ‖K_R z‖
                ≤ (M_G + C_b * ((N : ℝ) ^ x + 1 / (-x) + 1 / (N : ℝ))) * (3 * (-x) / R ^ 2) := by
                  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add hGz hhd))
                    (by rwa [habs_x] at hKR) (norm_nonneg _) (by positivity)
              _ = 3 * M_G * (-x) / R ^ 2 +
                    3 * C_b * ((-x) * (N : ℝ) ^ x + 1 + (-x) / (N : ℝ)) / R ^ 2 := by
                  have hx_ne : x ≠ 0 := hx_neg.ne
                  field_simp [hx_ne, hnx_pos.ne', hR_pos.ne']; ring
              _ ≤ 3 * M_G * δ / R ^ 2 + 3 * C_b * (1 + 1 + 1) / R ^ 2 := by
                  have hNx1 : (N : ℝ) ^ x ≤ 1 :=
                    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) hx_neg.le
                  have h1 : (-x) * (N : ℝ) ^ x ≤ 1 := by nlinarith
                  have h2 : (-x) / (N : ℝ) ≤ 1 := by
                    rw [div_le_one hN_pos]; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
                  have h3 : 3 * M_G * (-x) / R ^ 2 ≤ 3 * M_G * δ / R ^ 2 := by
                    gcongr; linarith [hx_ioc.1]
                  have h4 : 3 * C_b * ((-x) * (N : ℝ) ^ x + 1 + (-x) / (N : ℝ)) / R ^ 2 ≤
                      3 * C_b * (1 + 1 + 1) / R ^ 2 := by
                    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                      (sq_nonneg R)
                  linarith
              _ = (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) := by field_simp [hδ_pos.ne']; ring
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        have hlen : |(0 : ℝ) - (-δ)| = δ := by rw [zero_sub, neg_neg, abs_of_pos hδ_pos]
        rw [hlen]
        have hcalc : (3 * M_G + 9 * C_b / δ) * (δ / R ^ 2) * δ =
            (3 * (δ * M_G) * δ + 9 * C_b * δ) / R ^ 2 := by field_simp [hδ_pos.ne']
        rw [hcalc]
        have hnum_le : 3 * (δ * M_G) * δ + 9 * C_b * δ ≤ 3 + 9 * C_b := by nlinarith
        calc (3 * (δ * M_G) * δ + 9 * C_b * δ) / R ^ 2
            ≤ (3 + 9 * C_b) / R ^ 2 := div_le_div_of_nonneg_right hnum_le (sq_nonneg R)
          _ ≤ (3 + 9 * C_b) / R := by
              refine div_le_div_of_nonneg_left (by positivity) hR_pos ?_
              nlinarith
      -- Bound piece C: [-R, -δ]
      have hC_seg : ‖∫ x : ℝ in (-R)..(-δ), g2 x‖ ≤
          3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
        have hpt : ∀ x ∈ Ι (-R) (-δ),
            ‖g2 x‖ ≤
              (3 * C_b / R ^ 2) +
                (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          intro x hx_ioc
          rw [Set.uIoc_of_le (by linarith)] at hx_ioc
          set z : ℂ := (x : ℂ) + ((sgn * R : ℝ) : ℂ) * Complex.I
          have hz0 : z ≠ 0 := by
            intro h0; have hre := congrArg Complex.re h0; simp [z] at hre; linarith [hx_ioc.2]
          dsimp only [g2]
          rw [hH_eq_ne hz0, hφ_alt z]
          have hz_re : z.re = x := by simp [z]
          have hz_neg : z.re < 0 := by rw [hz_re]; linarith [hx_ioc.2]
          have hhd := hhead_neg_le hz_neg
          rw [hz_re] at hhd
          have hSN_le : ‖(S N : ℂ) * (N : ℂ) ^ z‖ ≤ C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hN1 z, hz_re]
            have hNr : (N : ℝ) ^ x ≤ (N : ℝ) ^ (-δ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hx_ioc.2
            exact mul_le_mul (hS_bound N hN1) hNr (Real.rpow_nonneg hN_pos.le _) (by positivity)
          have hx_abs_le : |x| ≤ R := by rw [abs_of_neg (by linarith [hx_ioc.2])]; linarith [hx_ioc.1]
          have hKR := norm_newmanKernel_horiz hR1 hx_abs_le hsgn
          rw [abs_of_neg (by linarith [hx_ioc.2])] at hKR
          have hNr : (N : ℝ) ^ x ≤ (N : ℝ) ^ (-δ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hx_ioc.2
          have hnx_le_R : -x ≤ R := by linarith [hx_ioc.1]
          have hnx_pos : 0 < -x := by linarith [hx_ioc.2]
          rw [norm_mul]
          have hsum_φ : ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ ≤
              C_b * ((N : ℝ) ^ (-δ) + 1 / (-x) + 1 / (N : ℝ)) +
                C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ) := by
            rw [sub_mul]
            refine (norm_sub_le _ _).trans (add_le_add ?_ hSN_le)
            exact hhd.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
          calc ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ * ‖K_R z‖
              ≤ (C_b * ((N : ℝ) ^ (-δ) + 1 / (-x) + 1 / (N : ℝ)) +
                  C_b * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) * (3 * (-x) / R ^ 2) :=
                mul_le_mul hsum_φ hKR (norm_nonneg _) (by positivity)
            _ = (3 * C_b / R ^ 2) +
                  (3 * C_b * (-x) / R ^ 2) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                  (3 * C_b * (-x) / R ^ 2) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
                have hx_ne : x ≠ 0 := by linarith
                field_simp [hx_ne, hnx_pos.ne', hR_pos.ne']; ring
            _ ≤ (3 * C_b / R ^ 2) +
                  (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                  (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
                have hdiv_le : 3 * C_b * (-x) / R ^ 2 ≤ 3 * C_b / R := by
                  calc 3 * C_b * (-x) / R ^ 2
                      ≤ 3 * C_b * R / R ^ 2 :=
                        div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hnx_le_R (by positivity)) (sq_nonneg R)
                    _ = 3 * C_b / R := by field_simp [hR_pos.ne']
                refine add_le_add (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_right hdiv_le (by positivity)))
                  (mul_le_mul_of_nonneg_right hdiv_le (by positivity))
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
        have hlen_le : |-δ - (-R)| ≤ R := by
          rw [abs_of_pos (by linarith)]; linarith
        calc ((3 * C_b / R ^ 2) +
              (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
              (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * |-δ - (-R)|
            ≤ ((3 * C_b / R ^ 2) +
                (3 * C_b / R) * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                (3 * C_b / R) * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * R :=
              mul_le_mul_of_nonneg_left hlen_le (by positivity)
          _ = 3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
              field_simp [hR_pos.ne']
      calc ‖(∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)) +
              (∫ x : ℝ in (-δ)..0, (g1 x - g2 x)) -
              (∫ x : ℝ in (-R)..(-δ), g2 x)‖
          ≤ ‖∫ x : ℝ in (0 : ℝ)..R, (g1 x - g2 x)‖ +
              ‖∫ x : ℝ in (-δ)..0, (g1 x - g2 x)‖ +
              ‖∫ x : ℝ in (-R)..(-δ), g2 x‖ := by
            refine (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ 3 * C_b / R + (3 + 9 * C_b) / R +
              (3 * C_b / R + 3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
                3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) :=
            add_le_add (add_le_add hA hB) hC_seg
        _ = (15 * C_b + 3) / R +
              3 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
              3 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
    -- Right vertical side x = R: F_N * K_R - H_N
    have hvert_R :
        ‖∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))‖ ≤ 6 * C_b / R := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 3 * C_b / R ^ 2 := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := (R : ℂ) + (y : ℂ) * Complex.I
        have hzV : z ∈ V := ⟨⟨by simp [z]; linarith, by simp [z]⟩,
          ⟨by simp [z]; linarith [hy_ioc.1], by simp [z]; linarith [hy_ioc.2]⟩⟩
        have h1 := hdiff_pos_le hzV (by simp [z]; exact hR_pos)
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have h2 := norm_newmanKernel_vert_R hR1 hy_abs (sgn := 1) (by norm_num)
        simp only [one_mul] at h2
        have hz_re : z.re = R := by simp [z]
        rw [hz_re] at h1
        calc ‖F_N z * K_R z - H_N z‖
            ≤ (C_b / R) * (3 / R) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = 3 * C_b / R ^ 2 := by field_simp [hR_pos.ne']
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]
      exact le_of_eq (by field_simp [hR_pos.ne']; ring)
    -- Left vertical side x = -R of H_N
    have hvert_negR :
        ‖∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          6 * C_b / R + 6 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
            6 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (3 / R) * (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
              C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hz0 : z ≠ 0 := by
          intro h0; have hre := congrArg Complex.re h0; simp [z] at hre; linarith
        rw [hH_eq_ne hz0, hφ_alt z, norm_mul]
        have hz_re : z.re = -R := by simp [z]
        have hhd := hhead_neg_le (z := z) (by rw [hz_re]; linarith)
        rw [hz_re, neg_neg] at hhd
        have hNr : (N : ℝ) ^ (-R) ≤ (N : ℝ) ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
        have hSN_le : ‖(S N : ℂ) * (N : ℂ) ^ z‖ ≤
            C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_nat_cpow hN1 z, hz_re]
          calc |S N| * (N : ℝ) ^ (-R)
              ≤ (C_b * (1 + Real.log (N : ℝ))) * (N : ℝ) ^ (-δ) :=
                mul_le_mul (hS_bound N hN1) hNr (Real.rpow_nonneg hN_pos.le _) (by positivity)
            _ = C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have hKR := norm_newmanKernel_vert_R hR1 hy_abs (sgn := -1) (by norm_num)
        simp only [neg_one_mul] at hKR
        have hsum_φ : ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ ≤
            C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
              C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          rw [sub_mul]
          refine (norm_sub_le _ _).trans (add_le_add ?_ hSN_le)
          exact hhd.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
        calc ‖((∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * (n : ℂ) ^ (-z)) - (S N : ℂ)) * (N : ℂ) ^ z‖ * ‖K_R z‖
            ≤ (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
                C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) * (3 / R) :=
              mul_le_mul hsum_φ hKR (norm_nonneg _) (by positivity)
          _ = (3 / R) * (C_b * ((N : ℝ) ^ (-δ) + 1 / R + 1 / (N : ℝ)) +
                C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]
      exact le_of_eq (by field_simp [hR_pos.ne']; ring)
    -- Left vertical side x = -δ of F_N * K_R
    have hvert_delta :
        ‖∫ y : ℝ in (-R)..R,
          F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          2 * R * (1 / δ + 2 / R) *
            (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
      have hpt : ∀ y ∈ Ι (-R) R,
          ‖F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ≤
            (1 / δ + 2 / R) *
              (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by
        intro y hy_ioc
        rw [Set.uIoc_of_le (by linarith)] at hy_ioc
        set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hy_abs : |y| ≤ R := abs_le.mpr ⟨hy_ioc.1.le, hy_ioc.2⟩
        have hzK : z ∈ K_strip := ⟨⟨by simp [z]; exact hδ_le_δ₀, by simp [z]; linarith⟩,
          ⟨by simp [z]; exact hy_ioc.1.le, by simp [z]; exact hy_ioc.2⟩⟩
        have hKR := norm_newmanKernel_vert_delta hδ_pos (by linarith) hR1 hy_abs
        dsimp only [F_N]
        rw [norm_mul, norm_mul, hnorm_nat_cpow hN1 z, show z.re = -δ by simp [z] ]
        have hF_le : ‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ) ≤
            M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by
          calc ‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ)
              ≤ (‖G z‖ + |S N|) * (N : ℝ) ^ (-δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
                simpa [Complex.norm_real] using norm_sub_le (G z) (S N : ℂ)
            _ ≤ (M_G + C_b * (1 + Real.log (N : ℝ))) * (N : ℝ) ^ (-δ) :=
                mul_le_mul_of_nonneg_right (add_le_add (hG_le_MG z hzK) (hS_bound N hN1))
                  (Real.rpow_nonneg hN_pos.le _)
            _ = M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) := by ring
        calc (‖G z - (S N : ℂ)‖ * (N : ℝ) ^ (-δ)) * ‖K_R z‖
            ≤ (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) *
                (1 / δ + 2 / R) :=
              mul_le_mul hF_le hKR (norm_nonneg _) (by positivity)
          _ = (1 / δ + 2 / R) *
                (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ))) := by ring
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
      have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [this]; ring_nf; exact le_rfl
    -- Assemble all 5 pieces of rectBoundary (F_N * K_R) (-δ) R R - rectBoundary H_N (-R) R R
    have hnorm_lhs : ‖(2 * Real.pi : ℂ) * Complex.I * ((L₀ - S N : ℝ) : ℂ)‖ =
        2 * Real.pi * |S N - L₀| := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hnorm_2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
      rw [hnorm_2pi]
    have hrect_diff :
        rectBoundary (fun z => F_N z * K_R z) (-δ) R R - rectBoundary H_N (-R) R R =
          ((∫ x : ℝ in (-δ)..R,
              F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
                K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
          ((∫ x : ℝ in (-δ)..R,
              F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
                K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
          Complex.I * (∫ y : ℝ in (-R)..R,
            (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
              H_N ((R : ℂ) + (y : ℂ) * Complex.I))) +
          Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-R)..R,
            F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
              K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      unfold rectBoundary
      have hcR1 : ContinuousOn
          (fun y : ℝ => F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I))
          (uIcc (-R) R) := by
        have hL : Continuous (fun y : ℝ => (R : ℂ) + (y : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        refine (hFN_diff.continuousOn.comp hL.continuousOn fun y hy => ?_).mul ?_
        · rw [Set.uIcc_of_le (by linarith)] at hy
          exact ⟨⟨by simp; linarith, by simp⟩,
            ⟨by simp; linarith [hy.1], by simp; linarith [hy.2]⟩⟩
        · refine (hL.continuousOn.inv₀ fun y _ h0 => ?_).add
            (hL.continuousOn.div_const ((R : ℂ) ^ 2))
          have hre := congrArg Complex.re h0; simp at hre; linarith
      have hcR2 : Continuous (fun y : ℝ => H_N ((R : ℂ) + (y : ℂ) * Complex.I)) :=
        hH_diff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      rw [intervalIntegral.integral_sub hcR1.intervalIntegrable (hcR2.intervalIntegrable (-R) R)]
      simp only [smul_eq_mul]
      ring
    have hb_bot := hhoriz_bd (-1) (by norm_num)
    simp only [neg_one_mul] at hb_bot
    have hb_top := hhoriz_bd 1 (by norm_num)
    simp only [one_mul] at hb_top
    have hn_eq := congrArg norm h2pi_eq
    rw [hnorm_lhs, hrect_diff] at hn_eq
    rw [hn_eq]
    have htri1 := norm_sub_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (Complex.I * (∫ y : ℝ in (-R)..R,
        F_N (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          K_R (((-δ : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    have htri2 := norm_add_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))) +
        Complex.I * (∫ y : ℝ in (-R)..R,
          (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
            H_N ((R : ℂ) + (y : ℂ) * Complex.I))))
      (Complex.I * (∫ y : ℝ in (-R)..R, H_N (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    have htri3 := norm_add_le
      (((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
              K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) -
        ((∫ x : ℝ in (-δ)..R,
            F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
              K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I))))
      (Complex.I * (∫ y : ℝ in (-R)..R,
        (F_N ((R : ℂ) + (y : ℂ) * Complex.I) * K_R ((R : ℂ) + (y : ℂ) * Complex.I) -
          H_N ((R : ℂ) + (y : ℂ) * Complex.I))))
    have htri4 := norm_sub_le
      ((∫ x : ℝ in (-δ)..R,
          F_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) *
            K_R ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)))
      ((∫ x : ℝ in (-δ)..R,
          F_N ((x : ℂ) + (R : ℂ) * Complex.I) *
            K_R ((x : ℂ) + (R : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-R)..R, H_N ((x : ℂ) + (R : ℂ) * Complex.I)))
    simp only [norm_mul, Complex.norm_I, one_mul] at htri1 htri2 htri3
    have hR_sum : (15 * C_b + 3) / R + (15 * C_b + 3) / R + 6 * C_b / R + 6 * C_b / R =
        (42 * C_b + 6) / R := by ring
    linarith [htri1, htri2, htri3, htri4, hb_bot, hb_top, hvert_R, hvert_negR, hvert_delta, hR_sum]
  -- Conclude |S N - L₀| < ε eventually as N → ∞
  have hR_small : (42 * C_b + 6) / R < Real.pi * ε := by
    have hR_ge : (60 * C_b + 20) / ε ≤ R := le_max_right _ _
    have hdiv : (42 * C_b + 6) / R ≤ (42 * C_b + 6) / ((60 * C_b + 20) / ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge
    have hsimp : (42 * C_b + 6) / ((60 * C_b + 20) / ε) =
        ((42 * C_b + 6) / (60 * C_b + 20)) * ε := by
      field_simp [hε.ne', (show (0 : ℝ) < 60 * C_b + 20 by positivity).ne']
    have hlt1 : (42 * C_b + 6) / (60 * C_b + 20) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  let rem (N : ℕ) : ℝ :=
    12 * C_b * ((N : ℝ) ^ (-δ) + 1 / (N : ℝ)) +
      12 * C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)) +
      2 * R * (1 / δ + 2 / R) *
        (M_G * (N : ℝ) ^ (-δ) + C_b * ((1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-δ)))
  have htend_rem : Tendsto rem atTop (𝓝 0) := by
    have h1 := (htend_N_rpow.add htend_N_inv).const_mul (12 * C_b)
    have h2 := htend_S_decay.const_mul (12 * C_b)
    have h3 := ((htend_N_rpow.const_mul M_G).add (htend_S_decay.const_mul C_b)).const_mul
      (2 * R * (1 / δ + 2 / R))
    simpa [rem] using (h1.add h2).add h3
  filter_upwards [eventually_ge_atTop 2,
    (Metric.tendsto_nhds.mp htend_rem (Real.pi * ε) (by positivity))] with N hN2 hrem_lt
  rw [Real.dist_eq, sub_zero] at hrem_lt
  have hrem_nn : 0 ≤ rem N := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    dsimp only [rem]; positivity
  rw [abs_of_nonneg hrem_nn] at hrem_lt
  rw [Real.dist_eq]
  have h2pi_bd : 2 * Real.pi * |S N - L₀| < 2 * Real.pi * ε := by
    linarith [hmain_bd N hN2]
  exact lt_of_mul_lt_mul_left h2pi_bd (by positivity)

/-! ### Section 2B: Dedekind Zeta Boundary Extension and Ordered Euler Product Convergence -/



private lemma exists_rect_holomorphic_log
    {a b T : ℝ} (ha : a < 0) (hb : 1 < b) (hT : 1 < T)
    {Φ : ℂ → ℂ}
    (hΦ_diff : DifferentiableOn ℂ Φ (Ioo a b ×ℂ Ioo (-T) T))
    (hΦ_ne : ∀ z ∈ Ioo a b ×ℂ Ioo (-T) T, Φ z ≠ 0)
    {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re})
    (hΦ_exp : ∀ z ∈ Ioo a b ×ℂ Ioo (-T) T, 0 < z.re → Φ z = Complex.exp (g z)) :
    let D : ℂ → ℂ := fun z => deriv Φ z / Φ z
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Ioo a b ×ℂ Ioo (-T) T) ∧
      (∀ z ∈ Ioo a b ×ℂ Ioo (-T) T, 0 < z.re → G z = g z) ∧
      G 0 = g 1 - ∫ u : ℝ in (0 : ℝ)..1, D (u : ℂ) := by
  intro D
  let V : Set ℂ := Ioo a b ×ℂ Ioo (-T) T
  have hV_open : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hD_diff : DifferentiableOn ℂ D V :=
    (hΦ_diff.deriv hV_open).div hΦ_diff hΦ_ne
  have hD_cont : ContinuousOn D V := hD_diff.continuousOn
  have h1_re : (1 : ℝ) ∈ Ioo a b := ⟨by linarith, hb⟩
  have h0_re : (0 : ℝ) ∈ Ioo a b := ⟨ha, by linarith⟩
  have h0_im : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℂ) ∈ V := ⟨by simpa using h1_re, by simpa using h0_im⟩
  let G (z : ℂ) : ℂ :=
    g 1 +
      Complex.I * (∫ t : ℝ in (0 : ℝ)..z.im, D ((1 : ℂ) + (t : ℂ) * Complex.I)) +
      (∫ u : ℝ in (1 : ℝ)..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I))
  have h_uIcc_Ioo : ∀ {l r x y : ℝ}, x ∈ Ioo l r → y ∈ Ioo l r → uIcc x y ⊆ Ioo l r := by
    intro l r x y hx hy s hs
    rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hG_hasDeriv : ∀ z₀ ∈ V, HasDerivAt G (D z₀) z₀ := by
    intro z₀ hz₀
    have hz₀_re : z₀.re ∈ Ioo a b := hz₀.1
    have hz₀_im : z₀.im ∈ Ioo (-T) T := hz₀.2
    -- Difference formula for z ∈ V via Cauchy's rectangle theorem on [1, z₀.re] × [z₀.im, z.im]
    have hdiff_formula : ∀ z ∈ V,
        G z - G z₀ - D z₀ * (z - z₀) =
          (∫ u : ℝ in z₀.re..z.re, (D ((u : ℂ) + (z.im : ℂ) * Complex.I) - D z₀)) +
            Complex.I *
              (∫ t : ℝ in z₀.im..z.im, (D ((z₀.re : ℂ) + (t : ℂ) * Complex.I) - D z₀)) := by
      intro z hz
      have hz_re : z.re ∈ Ioo a b := hz.1
      have hz_im : z.im ∈ Ioo (-T) T := hz.2
      let z₁ : ℂ := (1 : ℂ) + (z₀.im : ℂ) * Complex.I
      let w₁ : ℂ := (z₀.re : ℂ) + (z.im : ℂ) * Complex.I
      have hrect_sub : [[z₁.re, w₁.re]] ×ℂ [[z₁.im, w₁.im]] ⊆ V := by
        intro q hq
        refine ⟨h_uIcc_Ioo h1_re hz₀_re (by simpa [z₁, w₁] using hq.1),
          h_uIcc_Ioo hz₀_im hz_im (by simpa [z₁, w₁] using hq.2)⟩
      have hcauchy :=
        Complex.integral_boundary_rect_eq_zero_of_differentiableOn D z₁ w₁
          (hD_diff.mono hrect_sub)
      have hz1_re : z₁.re = 1 := by simp [z₁]
      have hz1_im : z₁.im = z₀.im := by simp [z₁]
      have hw1_re : w₁.re = z₀.re := by simp [w₁]
      have hw1_im : w₁.im = z.im := by simp [w₁]
      rw [hz1_re, hz1_im, hw1_re, hw1_im] at hcauchy
      simp only [Complex.ofReal_one, smul_eq_mul] at hcauchy
      have hint_vert1 : ∀ p q : ℝ, p ∈ Ioo (-T) T → q ∈ Ioo (-T) T →
          IntervalIntegrable (fun t : ℝ => D ((1 : ℂ) + (t : ℂ) * Complex.I)) volume p q := by
        intro p q hp hq
        refine ContinuousOn.intervalIntegrable ?_
        exact hD_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht => ⟨by simpa using h1_re, by simpa using h_uIcc_Ioo hp hq ht⟩
      have hint_horiz : ∀ (y p q : ℝ), y ∈ Ioo (-T) T → p ∈ Ioo a b → q ∈ Ioo a b →
          IntervalIntegrable (fun u : ℝ => D ((u : ℂ) + (y : ℂ) * Complex.I)) volume p q := by
        intro y p q hy hp hq
        refine ContinuousOn.intervalIntegrable ?_
        exact hD_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun u hu => ⟨by simpa using h_uIcc_Ioo hp hq hu, by simpa using hy⟩
      have hint_vert0 : ∀ p q : ℝ, p ∈ Ioo (-T) T → q ∈ Ioo (-T) T →
          IntervalIntegrable (fun t : ℝ => D ((z₀.re : ℂ) + (t : ℂ) * Complex.I)) volume p q := by
        intro p q hp hq
        refine ContinuousOn.intervalIntegrable ?_
        exact hD_cont.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht => ⟨by simpa using hz₀_re, by simpa using h_uIcc_Ioo hp hq ht⟩
      have hsp_v : (∫ t : ℝ in (0 : ℝ)..z.im, D ((1 : ℂ) + (t : ℂ) * Complex.I)) =
          (∫ t : ℝ in (0 : ℝ)..z₀.im, D ((1 : ℂ) + (t : ℂ) * Complex.I)) +
            (∫ t : ℝ in z₀.im..z.im, D ((1 : ℂ) + (t : ℂ) * Complex.I)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_vert1 0 z₀.im h0_im hz₀_im) (hint_vert1 z₀.im z.im hz₀_im hz_im)).symm
      have hsp_h : (∫ u : ℝ in (1 : ℝ)..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) =
          (∫ u : ℝ in (1 : ℝ)..z₀.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) +
            (∫ u : ℝ in z₀.re..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint_horiz z.im 1 z₀.re hz_im h1_re hz₀_re)
          (hint_horiz z.im z₀.re z.re hz_im hz₀_re hz_re)).symm
      have hsub_G : G z - G z₀ =
          (∫ u : ℝ in z₀.re..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) +
            Complex.I * (∫ t : ℝ in z₀.im..z.im, D ((z₀.re : ℂ) + (t : ℂ) * Complex.I)) := by
        dsimp only [G]
        rw [hsp_v, hsp_h]
        linear_combination -hcauchy
      have hlin_D : D z₀ * (z - z₀) =
          (∫ _u : ℝ in z₀.re..z.re, D z₀) +
            Complex.I * (∫ _t : ℝ in z₀.im..z.im, D z₀) := by
        rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
          Complex.real_smul, Complex.real_smul]
        have hzz : z - z₀ = ((z.re - z₀.re : ℝ) : ℂ) + Complex.I * ((z.im - z₀.im : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hzz]; push_cast; ring
      rw [hsub_G, hlin_D]
      have hrearr :
          ((∫ u : ℝ in z₀.re..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) +
              Complex.I * (∫ t : ℝ in z₀.im..z.im, D ((z₀.re : ℂ) + (t : ℂ) * Complex.I))) -
            ((∫ _u : ℝ in z₀.re..z.re, D z₀) +
              Complex.I * (∫ _t : ℝ in z₀.im..z.im, D z₀)) =
          ((∫ u : ℝ in z₀.re..z.re, D ((u : ℂ) + (z.im : ℂ) * Complex.I)) -
              (∫ _u : ℝ in z₀.re..z.re, D z₀)) +
            Complex.I *
              ((∫ t : ℝ in z₀.im..z.im, D ((z₀.re : ℂ) + (t : ℂ) * Complex.I)) -
                (∫ _t : ℝ in z₀.im..z.im, D z₀)) := by ring
      rw [hrearr,
        ← intervalIntegral.integral_sub (hint_horiz z.im z₀.re z.re hz_im hz₀_re hz_re)
          intervalIntegrable_const,
        ← intervalIntegral.integral_sub (hint_vert0 z₀.im z.im hz₀_im hz_im)
          intervalIntegrable_const]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hD_contAt : ContinuousAt D z₀ := (hD_cont z₀ hz₀).continuousAt (hV_open.mem_nhds hz₀)
    obtain ⟨r₁, hr₁_pos, hball_V⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀
    obtain ⟨r₂, hr₂_pos, hball_D⟩ := Metric.continuousAt_iff.mp hD_contAt (c / 2) (half_pos hc)
    let r : ℝ := min (r₁ / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz_ball
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball
    have hzV : z ∈ V := hball_V (by
      rw [Metric.mem_ball, dist_eq_norm]
      have : r ≤ r₁ / 2 := min_le_left _ _
      linarith)
    simp only [smul_eq_mul, mul_comm (z - z₀) (D z₀)]
    rw [hdiff_formula z hzV]
    have hbd_h : ‖∫ u : ℝ in z₀.re..z.re, (D ((u : ℂ) + (z.im : ℂ) * Complex.I) - D z₀)‖ ≤
        (c / 2) * |z.re - z₀.re| := by
      have hpt : ∀ u ∈ Ι z₀.re z.re,
          ‖D ((u : ℂ) + (z.im : ℂ) * Complex.I) - D z₀‖ ≤ c / 2 := by
        intro u hu
        have hu_le : |u - z₀.re| ≤ |z.re - z₀.re| := by
          rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hu) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [abs_le]; constructor <;> linarith [le_abs_self (z.re - z₀.re), neg_abs_le (z.re - z₀.re)])
        have hdist : dist ((u : ℂ) + (z.im : ℂ) * Complex.I) z₀ < r₂ := by
          rw [dist_eq_norm]
          have h1 : ‖((u : ℂ) + (z.im : ℂ) * Complex.I) - z₀‖ ≤
              |u - z₀.re| + |z.im - z₀.im| := by
            refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
            simp
          have h2 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
            simpa using Complex.abs_re_le_norm (z - z₀)
          have h3 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
            simpa using Complex.abs_im_le_norm (z - z₀)
          have hr2 : r ≤ r₂ / 2 := min_le_right _ _
          linarith
        have hbd_u := (hball_D hdist).le
        rwa [dist_eq_norm] at hbd_u
      exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hbd_v : ‖∫ t : ℝ in z₀.im..z.im, (D ((z₀.re : ℂ) + (t : ℂ) * Complex.I) - D z₀)‖ ≤
        (c / 2) * |z.im - z₀.im| := by
      have hpt : ∀ t ∈ Ι z₀.im z.im,
          ‖D ((z₀.re : ℂ) + (t : ℂ) * Complex.I) - D z₀‖ ≤ c / 2 := by
        intro t ht
        have ht_le : |t - z₀.im| ≤ |z.im - z₀.im| := by
          rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            (rw [abs_le]; constructor <;> linarith [le_abs_self (z.im - z₀.im), neg_abs_le (z.im - z₀.im)])
        have hdist : dist ((z₀.re : ℂ) + (t : ℂ) * Complex.I) z₀ < r₂ := by
          rw [dist_eq_norm]
          have h1 : ‖((z₀.re : ℂ) + (t : ℂ) * Complex.I) - z₀‖ ≤ |t - z₀.im| := by
            refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
            simp
          have h3 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
            simpa using Complex.abs_im_le_norm (z - z₀)
          have hr2 : r ≤ r₂ / 2 := min_le_right _ _
          linarith
        have hbd_t := (hball_D hdist).le
        rwa [dist_eq_norm] at hbd_t
      exact intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hre_le : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa using Complex.abs_re_le_norm (z - z₀)
    have him_le : |z.im - z₀.im| ≤ ‖z - z₀‖ := by simpa using Complex.abs_im_le_norm (z - z₀)
    calc ‖(∫ u : ℝ in z₀.re..z.re, (D ((u : ℂ) + (z.im : ℂ) * Complex.I) - D z₀)) +
            Complex.I * (∫ t : ℝ in z₀.im..z.im, (D ((z₀.re : ℂ) + (t : ℂ) * Complex.I) - D z₀))‖
        ≤ ‖∫ u : ℝ in z₀.re..z.re, (D ((u : ℂ) + (z.im : ℂ) * Complex.I) - D z₀)‖ +
            ‖∫ t : ℝ in z₀.im..z.im, (D ((z₀.re : ℂ) + (t : ℂ) * Complex.I) - D z₀)‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ (c / 2) * |z.re - z₀.re| + (c / 2) * |z.im - z₀.im| := add_le_add hbd_h hbd_v
      _ ≤ c * ‖z - z₀‖ := by nlinarith
  have hG_diff : DifferentiableOn ℂ G V := fun z hz =>
    (hG_hasDeriv z hz).differentiableAt.differentiableWithinAt
  have hG1 : G 1 = g 1 := by
    dsimp only [G]
    simp [intervalIntegral.integral_same]
  have hG0 : G 0 = g 1 - ∫ u : ℝ in (0 : ℝ)..1, D (u : ℂ) := by
    dsimp only [G]
    simp only [Complex.zero_im, Complex.zero_re, intervalIntegral.integral_same, mul_zero,
      add_zero, Complex.ofReal_zero, zero_mul]
    rw [intervalIntegral.integral_symm 0 1]
    ring
  -- Segment helper: Φ z = Complex.exp (G z) for all z ∈ V
  have hG_exp : ∀ z ∈ V, Φ z = Complex.exp (G z) := by
    intro z hz
    let γ (t : ℝ) : ℂ := (1 : ℂ) + (t : ℂ) * (z - 1)
    have hγ_mem : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → γ t ∈ V := by
      intro t ht
      have hre : (γ t).re = (1 - t) * 1 + t * z.re := by simp [γ]; ring
      have him : (γ t).im = t * z.im := by simp [γ]
      refine ⟨?_, ?_⟩
      · change (γ t).re ∈ Ioo a b
        rw [hre]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp; exact h1_re
        · rcases eq_or_lt_of_le ht.2 with rfl | ht1
          · simp; exact hz.1
          · exact ⟨by nlinarith [h1_re.1, hz.1.1], by nlinarith [h1_re.2, hz.1.2]⟩
      · change (γ t).im ∈ Ioo (-T) T
        rw [him]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp; linarith
        · exact ⟨by nlinarith [hz.2.1, ht.2], by nlinarith [hz.2.2, ht.2]⟩
    let ψ (t : ℝ) : ℂ := Φ (γ t) * Complex.exp (-G (γ t))
    have hψ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ 0 t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hγV : γ t ∈ V := hγ_mem ht
      have hγ_d : HasDerivAt γ (z - 1) t := by
        simpa only [Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id' t).ofReal_comp).mul_const (z - 1)).const_add (1 : ℂ)
      have hΦ_d : HasDerivAt Φ (deriv Φ (γ t)) (γ t) :=
        (hΦ_diff.differentiableAt (hV_open.mem_nhds hγV)).hasDerivAt
      have hG_d : HasDerivAt G (D (γ t)) (γ t) := hG_hasDeriv (γ t) hγV
      have hcomp := (hΦ_d.comp t hγ_d).mul (((hG_d.comp t hγ_d).neg).cexp)
      have hcomp' : HasDerivAt ψ
          (deriv Φ (γ t) * (z - 1) * Complex.exp (-G (γ t)) +
            Φ (γ t) * (Complex.exp (-G (γ t)) * -(D (γ t) * (z - 1)))) t := hcomp
      refine hcomp'.congr_deriv ?_
      dsimp only [D]
      have hne := hΦ_ne (γ t) hγV
      field_simp [hne]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1)
    rw [intervalIntegral.integral_zero] at hftc
    have hψ0 : ψ 0 = 1 := by
      dsimp only [ψ, γ]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, hG1,
        hΦ_exp 1 h1_mem (by simp)]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hψ1 : ψ 1 = 1 := by linear_combination -hftc + hψ0
    have hγ1 : γ 1 = z := by dsimp [γ]; ring
    dsimp only [ψ] at hψ1
    rw [hγ1] at hψ1
    calc Φ z = (Φ z * Complex.exp (-G z)) * Complex.exp (G z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (G z) := by rw [hψ1, one_mul]
  -- Equality G z = g z on V ∩ {z | 0 < z.re}
  have hG_eq_g : ∀ z ∈ V, 0 < z.re → G z = g z := by
    intro z hz hz_pos
    let W : Set ℂ := V ∩ {w : ℂ | 0 < w.re}
    have hW_open : IsOpen W := hV_open.inter (isOpen_lt continuous_const Complex.continuous_re)
    let γ (t : ℝ) : ℂ := (1 : ℂ) + (t : ℂ) * (z - 1)
    have hγ_cont : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hγ_W : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → γ t ∈ W := by
      intro t ht
      have hre : (γ t).re = (1 - t) * 1 + t * z.re := by simp [γ]; ring
      have him : (γ t).im = t * z.im := by simp [γ]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change (γ t).re ∈ Ioo a b
        rw [hre]
        rcases eq_or_lt_of_le ht.1 with rfl | _
        · simp; exact h1_re
        · rcases eq_or_lt_of_le ht.2 with rfl | _
          · simp; exact hz.1
          · exact ⟨by nlinarith [h1_re.1, hz.1.1], by nlinarith [h1_re.2, hz.1.2]⟩
      · change (γ t).im ∈ Ioo (-T) T
        rw [him]
        rcases eq_or_lt_of_le ht.1 with rfl | _
        · simp; linarith
        · exact ⟨by nlinarith [hz.2.1, ht.2], by nlinarith [hz.2.2, ht.2]⟩
      · change 0 < (γ t).re
        rw [hre]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp
        · nlinarith [ht.2, hz_pos]
    let η (t : ℝ) : ℂ := G (γ t) - g (γ t)
    have hη_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt η 0 t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hγW : γ t ∈ W := hγ_W ht
      have hγ_d : HasDerivAt γ (z - 1) t := by
        simpa only [Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id' t).ofReal_comp).mul_const (z - 1)).const_add (1 : ℂ)
      have hG_d : HasDerivAt G (D (γ t)) (γ t) := hG_hasDeriv (γ t) hγW.1
      have hg_d : HasDerivAt g (deriv g (γ t)) (γ t) :=
        (hg_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hγW.2)).hasDerivAt
      have hη_d : HasDerivAt η ((D (γ t) - deriv g (γ t)) * (z - 1)) t := by
        have hsub_d : HasDerivAt (fun s : ℝ => G (γ s) - g (γ s))
            (D (γ t) * (z - 1) - deriv g (γ t) * (z - 1)) t :=
          (hG_d.comp t hγ_d).sub (hg_d.comp t hγ_d)
        exact hsub_d.congr_deriv (by ring)
      have hexp_d1 := hη_d.cexp
      have hexp_ev : (fun s : ℝ => Complex.exp (η s)) =ᶠ[𝓝 t] fun _ => (1 : ℂ) := by
        have hmem : γ ⁻¹' W ∈ 𝓝 t := (hW_open.preimage hγ_cont).mem_nhds hγW
        filter_upwards [hmem] with s hs
        dsimp only [η]
        rw [Complex.exp_sub, ← hG_exp (γ s) hs.1, ← hΦ_exp (γ s) hs.1 hs.2,
          div_self (hΦ_ne (γ s) hs.1)]
      have hexp_d0 : HasDerivAt (fun s : ℝ => Complex.exp (η s)) 0 t :=
        (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq hexp_ev
      have heq0 := hexp_d1.unique hexp_d0
      have hd0 : (D (γ t) - deriv g (γ t)) * (z - 1) = 0 :=
        (mul_eq_zero.mp heq0).resolve_left (Complex.exp_ne_zero _)
      rwa [hd0] at hη_d
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hη_deriv
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 1)
    rw [intervalIntegral.integral_zero] at hftc
    have hη0 : η 0 = 0 := by
      dsimp only [η, γ]
      simp [hG1]
    have hη1 : η 1 = 0 := by linear_combination -hftc + hη0
    have hγ1 : γ 1 = z := by dsimp [γ]; ring
    dsimp only [η] at hη1
    rw [hγ1] at hη1
    exact sub_eq_zero.mp hη1
  exact ⟨G, hG_diff, hG_eq_g, hG0⟩

private lemma norm_natCast_cpow_re {q : ℕ} (hq : 1 ≤ q) (w : ℂ) :
    ‖(q : ℂ) ^ w‖ = (q : ℝ) ^ w.re := by
  set x : ℝ := (q : ℝ)
  have hx_pos : 0 < x := by dsimp [x]; exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hxc_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hcast : (q : ℂ) = (x : ℂ) := by simp [x]
  rw [hcast, Complex.cpow_def_of_ne_zero hxc_ne, ← Complex.ofReal_log hx_pos.le, Complex.norm_exp]
  have hre : (((Real.log x : ℂ) * w).re) = w.re * Real.log x := by
    simp [mul_comm]
  rw [hre, Real.rpow_def_of_pos hx_pos, mul_comm]

private lemma local_three_four_one_ge_one {q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let s₀ : ℂ := ((1 + r : ℝ) : ℂ)
    let s₁ : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let s₂ : ℂ := ((1 + r : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
    (1 : ℝ) ≤ ‖(1 - (q : ℂ) ^ (-s₀))⁻¹‖ ^ 3 *
      ‖(1 - (q : ℂ) ^ (-s₁))⁻¹‖ ^ 4 *
      ‖(1 - (q : ℂ) ^ (-s₂))⁻¹‖ := by
  intro s₀ s₁ s₂
  have hq1 : 1 ≤ q := by omega
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq)
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
  set z₀ : ℂ := (q : ℂ) ^ (-s₀)
  set z₁ : ℂ := (q : ℂ) ^ (-s₁)
  set z₂ : ℂ := (q : ℂ) ^ (-s₂)
  have hnorm_lt1 : ∀ {s : ℂ}, s.re = 1 + r → ‖(q : ℂ) ^ (-s)‖ < 1 := by
    intro s hs
    rw [norm_natCast_cpow_re hq1 (-s), Complex.neg_re, hs]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (by linarith)
  have hz₀_lt : ‖z₀‖ < 1 := hnorm_lt1 (by simp [s₀])
  have hz₁_lt : ‖z₁‖ < 1 := hnorm_lt1 (by simp [s₁])
  have hz₂_lt : ‖z₂‖ < 1 := hnorm_lt1 (by simp [s₂])
  have hne_sub : ∀ {z : ℂ}, ‖z‖ < 1 → (1 : ℂ) - z ≠ 0 := by
    intro z hz h0
    have heq : z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hz
    exact lt_irrefl 1 hz
  have hexp_inv_norm : ∀ {z : ℂ}, ‖z‖ < 1 → ‖(1 - z)⁻¹‖ = Real.exp ((-Complex.log (1 - z)).re) := by
    intro z hz
    have h1 : (1 - z)⁻¹ = Complex.exp (-Complex.log (1 - z)) := by
      rw [Complex.exp_neg, Complex.exp_log (hne_sub hz)]
    rw [h1, Complex.norm_exp]
  rw [hexp_inv_norm hz₀_lt, hexp_inv_norm hz₁_lt, hexp_inv_norm hz₂_lt,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  refine Real.one_le_exp ?_
  have hs0 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz₀_lt)).mul_left 3
  have hs1 := (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz₁_lt)).mul_left 4
  have hs2 := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz₂_lt)
  have hsum_all := (hs0.add hs1).add hs2
  have htarget_eq :
      (3 : ℕ) * (-Complex.log (1 - z₀)).re + (4 : ℕ) * (-Complex.log (1 - z₁)).re +
          (-Complex.log (1 - z₂)).re =
        3 * (-Complex.log (1 - z₀)).re + 4 * (-Complex.log (1 - z₁)).re +
          (-Complex.log (1 - z₂)).re := by push_cast; ring
  rw [htarget_eq]
  refine HasSum.nonneg (fun n => ?_) hsum_all
  rcases n with _ | m
  · simp
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
    set Lq : ℝ := Real.log (q : ℝ)
    have hpow_exp : ∀ s : ℂ, ((q : ℂ) ^ (-s)) ^ n =
        Complex.exp (-(n : ℂ) * s * (Lq : ℂ)) := by
      intro s
      have hqc_ne : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
      rw [← Complex.ofReal_natCast q, Complex.cpow_def_of_ne_zero hqc_ne,
        ← Complex.ofReal_log hq_pos.le, ← Complex.exp_nat_mul]
      congr 1; dsimp [Lq]; ring
    have hre_exp : ∀ a b : ℝ,
        ((Complex.exp ((-(n : ℝ) * (1 + r) * Lq : ℝ) + ((b : ℝ) : ℂ) * Complex.I)) / (n : ℂ)).re =
          (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * Real.cos b := by
      intro a b
      have hdiv : ∀ w : ℂ, (w / (n : ℂ)).re = w.re / (n : ℝ) := by
        intro w
        rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          mul_comm, Complex.re_ofReal_mul, inv_mul_eq_div]
      rw [hdiv, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
        Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
        Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        mul_div_right_comm]
    have hz0n : (z₀ ^ n / (n : ℂ)).re = Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ) := by
      dsimp only [z₀]
      rw [hpow_exp s₀]
      have he : -(n : ℂ) * s₀ * (Lq : ℂ) =
          ((-(n : ℝ) * (1 + r) * Lq : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
        dsimp [s₀]; push_cast; ring
      rw [he, hre_exp 0 0, Real.cos_zero, mul_one]
    set θ : ℝ := -(n : ℝ) * t * Lq
    have hz1n : (z₁ ^ n / (n : ℂ)).re =
        (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * Real.cos θ := by
      dsimp only [z₁]
      rw [hpow_exp s₁]
      have he : -(n : ℂ) * s₁ * (Lq : ℂ) =
          ((-(n : ℝ) * (1 + r) * Lq : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
        dsimp [s₁, θ]; push_cast; ring
      rw [he, hre_exp 0 θ]
    have hz2n : (z₂ ^ n / (n : ℂ)).re =
        (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * Real.cos (2 * θ) := by
      dsimp only [z₂]
      rw [hpow_exp s₂]
      have he : -(n : ℂ) * s₂ * (Lq : ℂ) =
          ((-(n : ℝ) * (1 + r) * Lq : ℝ) : ℂ) + ((2 * θ : ℝ) : ℂ) * Complex.I := by
        dsimp [s₂, θ]; push_cast; ring
      rw [he, hre_exp 0 (2 * θ)]
    change 0 ≤ 3 * (z₀ ^ n / (n : ℂ)).re + 4 * (z₁ ^ n / (n : ℂ)).re + (z₂ ^ n / (n : ℂ)).re
    rw [hz0n, hz1n, hz2n, Real.cos_two_mul]
    have htrig : 3 + 4 * Real.cos θ + (2 * Real.cos θ ^ 2 - 1) =
        2 * (1 + Real.cos θ) ^ 2 := by ring
    calc (0 : ℝ)
        ≤ (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * (2 * (1 + Real.cos θ) ^ 2) := by
          positivity
      _ = 3 * (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) +
            4 * ((Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * Real.cos θ) +
            (Real.exp (-(n : ℝ) * (1 + r) * Lq) / (n : ℝ)) * (2 * Real.cos θ ^ 2 - 1) := by
          rw [← htrig]; ring

private lemma global_three_four_one_ge_one (F : Type*) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    let s₀ : ℂ := ((1 + r : ℝ) : ℂ)
    let s₁ : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let s₂ : ℂ := ((1 + r : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
    (1 : ℝ) ≤ ‖(1 : SphericalGrossenchar F).L s₀‖ ^ 3 *
      ‖(1 : SphericalGrossenchar F).L s₁‖ ^ 4 *
      ‖(1 : SphericalGrossenchar F).L s₂‖ := by
  intro s₀ s₁ s₂
  have hp0 := (continuous_norm.tendsto _).comp
    ((1 : SphericalGrossenchar F).L_hasProd (by simp [s₀]; exact hr : 1 < s₀.re))
  have hp1 := (continuous_norm.tendsto _).comp
    ((1 : SphericalGrossenchar F).L_hasProd (by simp [s₁]; exact hr : 1 < s₁.re))
  have hp2 := (continuous_norm.tendsto _).comp
    ((1 : SphericalGrossenchar F).L_hasProd (by simp [s₂]; exact hr : 1 < s₂.re))
  have hlim := ((hp0.pow 3).mul (hp1.pow 4)).mul hp2
  refine ge_of_tendsto hlim (Eventually.of_forall fun S => ?_)
  dsimp only [Function.comp_apply]
  rw [norm_prod, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h1le_prod : ∀ (T : Finset (Arith.FinPlace F)) (g : Arith.FinPlace F → ℝ),
      (∀ w ∈ T, 1 ≤ g w) → 1 ≤ ∏ w ∈ T, g w := by
    intro T g hg
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (hg a (Finset.mem_insert_self a s))
        (ih fun w hw => hg w (Finset.mem_insert_of_mem hw))
  refine h1le_prod S _ fun w _ => ?_
  have hfac := local_three_four_one_ge_one (NumberField.HeightOneSpectrum.one_lt_absNorm w) hr t
  simpa only [SphericalGrossenchar.eulerDen, SphericalGrossenchar.euler_one, one_mul] using hfac

private lemma L_one_ne_zero_of_one_lt_re (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 < s.re) :
    (1 : SphericalGrossenchar F).L s ≠ 0 := by
  intro h0
  set r : ℝ := s.re - 1
  have hr : 0 < r := sub_pos.mpr hs
  have hs_eq : s = ((1 + r : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r]
  have hge1 := global_three_four_one_ge_one F hr s.im
  dsimp only at hge1
  rw [← hs_eq, h0, norm_zero, zero_pow (by norm_num), mul_zero, zero_mul] at hge1
  linarith

private lemma poleRemovedL1_ne_zero_of_one_le_re (F : Type*) [Field F] [NumberField F]
    {s : ℂ} (hs : 1 ≤ s.re) :
    SphericalGrossenchar.poleRemovedL1 F s ≠ 0 := by
  rcases lt_or_eq_of_le hs with hgt | heq
  · have h1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hgt; exact lt_irrefl 1 hgt
    rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (L_one_ne_zero_of_one_lt_re F hgt)
  · by_cases h1 : s = 1
    · rw [h1]; exact SphericalGrossenchar.poleRemovedL1_one_ne_zero
    · intro hP0
      set t : ℝ := s.im
      have ht_ne : t ≠ 0 := fun ht0 => h1 (Complex.ext heq.symm ht0)
      have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
      have hs_eq : s = 1 + (t : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← heq, t]
      let P : ℂ → ℂ := SphericalGrossenchar.poleRemovedL1 F
      have hP_diff : Differentiable ℂ P := SphericalGrossenchar.differentiable_poleRemovedL1
      have hdP_cont : Continuous (dslope P s) :=
        (differentiableOn_univ.mp
          ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hP_diff.differentiableOn)).continuous
      -- Bound for any r > 0: 1 ≤ r * (‖P(1+r)‖^3 * ‖dslope P s (1+r+it)‖^4 * ‖P(1+r+2it)‖ / |t|^5)
      have h_ineq : ∀ {r : ℝ}, 0 < r →
          (1 : ℝ) ≤ r * (‖P ((1 + r : ℝ) : ℂ)‖ ^ 3 *
            ‖dslope P s (((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
            ‖P (((1 + r : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ / |t| ^ 5) := by
        intro r hr
        set s₀ : ℂ := ((1 + r : ℝ) : ℂ)
        set s₁ : ℂ := ((1 + r : ℝ) : ℂ) + (t : ℂ) * Complex.I
        set s₂ : ℂ := ((1 + r : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
        have hs0_ne : s₀ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₀] at this; linarith
        have hs1_ne : s₁ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₁] at this; linarith
        have hs2_ne : s₂ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₂] at this; linarith
        have hP0_eq : P s₀ = (r : ℂ) * (1 : SphericalGrossenchar F).L s₀ := by
          dsimp [P]; rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs0_ne]; dsimp [s₀]; push_cast; ring
        have hP1_eq : P s₁ = (s₁ - 1) * (1 : SphericalGrossenchar F).L s₁ := by
          dsimp [P]; exact SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs1_ne
        have hP2_eq : P s₂ = (s₂ - 1) * (1 : SphericalGrossenchar F).L s₂ := by
          dsimp [P]; exact SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs2_ne
        have hL0 : ‖(1 : SphericalGrossenchar F).L s₀‖ = ‖P s₀‖ / r := by
          have hn := congrArg norm hP0_eq
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hn
          exact (eq_div_iff hr.ne').mpr (by linarith)
        have hP1_ds : P s₁ = (r : ℂ) * dslope P s s₁ := by
          have hds := sub_smul_dslope P s s₁
          have hPs : P s = 0 := hP0
          rw [hPs, sub_zero, smul_eq_mul] at hds
          have hsub : s₁ - s = (r : ℂ) := by rw [hs_eq]; dsimp [s₁]; push_cast; ring
          rw [hsub] at hds
          exact hds.symm
        have ht_le_s1 : |t| ≤ ‖s₁ - 1‖ := by
          have : (s₁ - 1).im = t := by simp [s₁]
          simpa [this] using Complex.abs_im_le_norm (s₁ - 1)
        have ht_le_s2 : |t| ≤ ‖s₂ - 1‖ := by
          have : |(s₂ - 1).im| = 2 * |t| := by simp [s₂, abs_mul]
          have h2 := Complex.abs_im_le_norm (s₂ - 1)
          linarith
        have hL1 : ‖(1 : SphericalGrossenchar F).L s₁‖ ≤ r * ‖dslope P s s₁‖ / |t| := by
          have hn1 := congrArg norm hP1_eq
          rw [hP1_ds, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hn1
          rw [le_div_iff₀ ht_pos]
          calc ‖(1 : SphericalGrossenchar F).L s₁‖ * |t|
              ≤ ‖(1 : SphericalGrossenchar F).L s₁‖ * ‖s₁ - 1‖ :=
                mul_le_mul_of_nonneg_left ht_le_s1 (norm_nonneg _)
            _ = r * ‖dslope P s s₁‖ := by linarith
        have hL2 : ‖(1 : SphericalGrossenchar F).L s₂‖ ≤ ‖P s₂‖ / |t| := by
          have hn2 := congrArg norm hP2_eq
          rw [norm_mul] at hn2
          rw [le_div_iff₀ ht_pos]
          calc ‖(1 : SphericalGrossenchar F).L s₂‖ * |t|
              ≤ ‖(1 : SphericalGrossenchar F).L s₂‖ * ‖s₂ - 1‖ :=
                mul_le_mul_of_nonneg_left ht_le_s2 (norm_nonneg _)
            _ = ‖P s₂‖ := by linarith
        have h341 := global_three_four_one_ge_one F hr t
        dsimp only at h341
        calc (1 : ℝ)
            ≤ ‖(1 : SphericalGrossenchar F).L s₀‖ ^ 3 *
                ‖(1 : SphericalGrossenchar F).L s₁‖ ^ 4 *
                ‖(1 : SphericalGrossenchar F).L s₂‖ := h341
          _ ≤ (‖P s₀‖ / r) ^ 3 * (r * ‖dslope P s s₁‖ / |t|) ^ 4 * (‖P s₂‖ / |t|) := by
              rw [hL0]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL1 4) (by positivity))
                hL2 (norm_nonneg _) (by positivity)
          _ = r * (‖P s₀‖ ^ 3 * ‖dslope P s s₁‖ ^ 4 * ‖P s₂‖ / |t| ^ 5) := by
              field_simp [hr.ne', ht_pos.ne']
      -- Let r_n = 1 / (n + 1) → 0
      let rn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
      have hrn_tend : Tendsto rn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hrn_1 : Tendsto (fun n : ℕ => 1 + rn n) atTop (𝓝 (1 : ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hrn_tend
      have hrn_c : Tendsto (fun n : ℕ => ((1 + rn n : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hrn_1
      have ht_P0 : Tendsto (fun n : ℕ => ‖P ((1 + rn n : ℝ) : ℂ)‖ ^ 3) atTop (𝓝 (‖P 1‖ ^ 3)) :=
        (((continuous_norm.comp hP_diff.continuous).pow 3).tendsto 1).comp hrn_c
      have ht_ds : Tendsto
          (fun n : ℕ => ‖dslope P s (((1 + rn n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4)
          atTop (𝓝 (‖dslope P s (1 + (t : ℂ) * Complex.I)‖ ^ 4)) :=
        (((continuous_norm.comp hdP_cont).pow 4).tendsto _).comp
          (hrn_c.add tendsto_const_nhds)
      have ht_P2 : Tendsto
          (fun n : ℕ => ‖P (((1 + rn n : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖)
          atTop (𝓝 (‖P (1 + ((2 * t : ℝ) : ℂ) * Complex.I)‖)) :=
        ((continuous_norm.comp hP_diff.continuous).tendsto _).comp
          (hrn_c.add tendsto_const_nhds)
      have hrhs_tend : Tendsto
          (fun n : ℕ => rn n * (‖P ((1 + rn n : ℝ) : ℂ)‖ ^ 3 *
            ‖dslope P s (((1 + rn n : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 4 *
            ‖P (((1 + rn n : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖ / |t| ^ 5))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using
          hrn_tend.mul (((ht_P0.mul ht_ds).mul ht_P2).div_const (|t| ^ 5))
      have hge0 : (1 : ℝ) ≤ 0 :=
        ge_of_tendsto hrhs_tend (Eventually.of_forall fun n => h_ineq (by dsimp [rn]; positivity))
      linarith

private def primePlaceFiberEquiv (F : Type*) [Field F] [NumberField F] :
    ((p : Nat.Primes) × ↥(Arith.pPlaces F p.val)) ≃ Arith.FinPlace F :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    Arith.mem_pPlaces.trans Subtype.ext_iff.symm).trans
    (Equiv.sigmaFiberEquiv Arith.FinPlace.resPrime)

private def finPlaceRatEquiv : Arith.FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective Arith.FinPlace.resPrime
    ⟨Arith.FinPlace.resPrime_injective (Module.finrank_self ℚ),
      Arith.FinPlace.resPrime_surjective⟩

private lemma hasProd_L_rat {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - (p.val : ℂ) ^ (-s))⁻¹)
      ((1 : SphericalGrossenchar ℚ).L s) := by
  have hp := (1 : SphericalGrossenchar ℚ).L_hasProd hs
  have hcomp := finPlaceRatEquiv.symm.hasProd_iff.mpr hp
  refine hcomp.congr fun t => Finset.prod_congr rfl fun p _ => ?_
  dsimp only [Function.comp_apply]
  set v : Arith.FinPlace ℚ := finPlaceRatEquiv.symm p
  have hv_abs : v.asIdeal.absNorm = p.val := by
    rw [v.absNorm_of_rank_one (Module.finrank_self ℚ)]
    exact congrArg Subtype.val (finPlaceRatEquiv.apply_symm_apply p)
  change ((1 : SphericalGrossenchar ℚ).eulerDen v s)⁻¹ = _
  rw [SphericalGrossenchar.eulerDen,
    SphericalGrossenchar.euler_one, one_mul, hv_abs]

private lemma hasProd_L_primes (F : Type*) [Field F] [NumberField F] {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        ∏ v ∈ Arith.pPlaces F p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      ((1 : SphericalGrossenchar F).L s) := by
  have h2_gen : ∀ S_p : Finset (Arith.FinPlace F),
      (∏ c : ↥S_p, ((1 : SphericalGrossenchar F).eulerDen c.1 s)⁻¹) =
        ∏ v ∈ S_p, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
    intro S_p
    rw [Finset.univ_eq_attach,
      S_p.prod_attach (fun v => ((1 : SphericalGrossenchar F).eulerDen v s)⁻¹)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [SphericalGrossenchar.eulerDen, SphericalGrossenchar.euler_one, one_mul]
  have hp := (1 : SphericalGrossenchar F).L_hasProd hs
  refine ((primePlaceFiberEquiv F).hasProd_iff.mpr hp).sigma fun p => ?_
  have h1 :
      HasProd
        (fun c : ↥(Arith.pPlaces F p.val) =>
          (((fun w => ((1 : SphericalGrossenchar F).eulerDen w s)⁻¹) ∘ primePlaceFiberEquiv F)
            ⟨p, c⟩))
        (∏ c : ↥(Arith.pPlaces F p.val), ((1 : SphericalGrossenchar F).eulerDen c.1 s)⁻¹) :=
    hasProd_fintype _
  exact (h2_gen (Arith.pPlaces F p.val)) ▸ h1

private lemma norm_finset_prod_sub_one_le {ι : Type*} (S : Finset ι) (f : ι → ℂ) {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hf : ∀ i ∈ S, ‖f i - 1‖ ≤ ε) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ ((2 : ℝ) ^ S.card - 1) * ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : ‖f a - 1‖ ≤ ε := hf a (Finset.mem_insert_self a S)
    have hS : ‖(∏ i ∈ S, f i) - 1‖ ≤ ((2 : ℝ) ^ S.card - 1) * ε :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa_norm : ‖f a‖ ≤ 2 := by
      have h1 := norm_add_le (f a - 1) 1
      rw [sub_add_cancel, norm_one] at h1
      linarith
    have hid : f a * (∏ i ∈ S, f i) - 1 =
        f a * ((∏ i ∈ S, f i) - 1) + (f a - 1) := by ring
    rw [hid]
    calc ‖f a * ((∏ i ∈ S, f i) - 1) + (f a - 1)‖
        ≤ ‖f a‖ * ‖(∏ i ∈ S, f i) - 1‖ + ‖f a - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (((2 : ℝ) ^ S.card - 1) * ε) + ε :=
          add_le_add (mul_le_mul hfa_norm hS (norm_nonneg _) zero_le_two) hfa
      _ = ((2 : ℝ) ^ (S.card + 1) - 1) * ε := by rw [pow_succ]; ring

private def localEulerRatio (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) (z : ℂ) : ℂ :=
  (1 - (p.val : ℂ) ^ (-(1 + z))) *
    (∏ v ∈ Arith.pPlaces K p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) *
    Complex.exp (-((((#(Arith.Prime.PIT.ones K p) : ℝ) - 1 : ℝ) : ℂ) *
      (p.val : ℂ) ^ (-(1 + z))))

private lemma localEulerRatio_ne_zero (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) {z : ℂ} (hz : (-1 / 4 : ℝ) < z.re) :
    localEulerRatio K p z ≠ 0 := by
  unfold localEulerRatio
  have hs_pos : 0 < (1 + z).re := by simp; linarith
  have h1_sub_ne : ∀ {q : ℕ}, 2 ≤ q → (1 : ℂ) - (q : ℂ) ^ (-(1 + z)) ≠ 0 := by
    intro q hq2 h0
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq2)
    have heq : (q : ℂ) ^ (-(1 + z)) = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖(q : ℂ) ^ (-(1 + z))‖ = (q : ℝ) ^ (-(1 + z).re) := by
      simpa using norm_natCast_cpow_re (by omega : 1 ≤ q) (-(1 + z))
    rw [heq, norm_one] at hn
    have hlt : (q : ℝ) ^ (-(1 + z).re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (neg_neg_of_pos hs_pos)
    linarith
  refine mul_ne_zero (mul_ne_zero (h1_sub_ne p.property.two_le) ?_) (Complex.exp_ne_zero _)
  refine Finset.prod_ne_zero_iff.mpr fun v _ => inv_ne_zero ?_
  exact h1_sub_ne (NumberField.HeightOneSpectrum.one_lt_absNorm v)

private lemma differentiableOn_localEulerRatio (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) :
    DifferentiableOn ℂ (localEulerRatio K p) {z : ℂ | (-1 / 4 : ℝ) < z.re} := by
  have hcpow_diff : ∀ {q : ℕ}, 2 ≤ q →
      Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ (-(1 + z))) := by
    intro q hq2
    have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hq2)
    have hfn : (fun z : ℂ => (q : ℂ) ^ (-(1 + z))) =
        fun z : ℂ => Complex.exp ((-(1 + z)) * (Real.log (q : ℝ) : ℂ)) := by
      ext z
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq_pos.ne'),
        ← Complex.ofReal_log hq_pos.le, mul_comm]
    rw [hfn]
    exact (((differentiable_id.const_add 1).neg).mul_const _).cexp
  have h1_sub_ne : ∀ {q : ℕ}, 2 ≤ q → ∀ z ∈ {z : ℂ | (-1 / 4 : ℝ) < z.re},
      (1 : ℂ) - (q : ℂ) ^ (-(1 + z)) ≠ 0 := by
    intro q hq2 z hz h0
    have hs_pos : 0 < (1 + z).re := by
      change (-1 / 4 : ℝ) < z.re at hz; simp; linarith
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hq2)
    have heq : (q : ℂ) ^ (-(1 + z)) = 1 := (sub_eq_zero.mp h0).symm
    have hn : ‖(q : ℂ) ^ (-(1 + z))‖ = (q : ℝ) ^ (-(1 + z).re) := by
      simpa using norm_natCast_cpow_re (by omega : 1 ≤ q) (-(1 + z))
    rw [heq, norm_one] at hn
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq_gt1 (neg_neg_of_pos hs_pos)]
  unfold localEulerRatio
  have hprod_d : DifferentiableOn ℂ
      (fun z : ℂ => ∏ v ∈ Arith.pPlaces K p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹)
      {z : ℂ | (-1 / 4 : ℝ) < z.re} := by
    have h1 := DifferentiableOn.finsetProd (u := Arith.pPlaces K p.val)
      (f := fun (v : Arith.FinPlace K) (z : ℂ) =>
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹)
      (s := {z : ℂ | (-1 / 4 : ℝ) < z.re})
      fun v _ =>
        (((hcpow_diff (NumberField.HeightOneSpectrum.one_lt_absNorm v)).const_sub 1).differentiableOn).inv
          (h1_sub_ne (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    exact h1.congr fun z _ => by simp only [Finset.prod_apply]
  exact (((hcpow_diff p.property.two_le).const_sub 1).differentiableOn.mul hprod_d).mul
    ((((hcpow_diff p.property.two_le).const_mul _).neg).cexp).differentiableOn

private lemma norm_localEulerRatio_sub_one_le (K : Type*) [Field K] [NumberField K]
    (hK3 : Module.finrank ℚ K = 3)
    {p : Nat.Primes} (hp100 : 100 ≤ p.val) {z : ℂ} (hz : (-1 / 4 : ℝ) < z.re) :
    ‖localEulerRatio K p z - 1‖ ≤ 80 * (p.val : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
  have hp_ge100 : (100 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp100
  have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by linarith
  have hs_re : (3 / 4 : ℝ) < (1 + z).re := by simp; linarith
  have hnorm_nat : ∀ {q : ℕ}, 1 ≤ q → ‖(q : ℂ) ^ (-(1 + z))‖ = (q : ℝ) ^ (-(1 + z).re) :=
    fun hq1 => by simpa using norm_natCast_cpow_re hq1 (-(1 + z))
  set u : ℂ := (p.val : ℂ) ^ (-(1 + z))
  set r34 : ℝ := (p.val : ℝ) ^ (-(3 / 4 : ℝ))
  set r32 : ℝ := (p.val : ℝ) ^ (-(3 / 2 : ℝ))
  have hr34_sq : r34 ^ 2 = r32 := by
    dsimp only [r34, r32]
    rw [← Real.rpow_natCast r34 2, ← Real.rpow_mul hp_pos.le]
    norm_num
  have hr32_le : r32 ≤ 1 / 1000 := by
    have h100_32 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 1000 := by
      have h10 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h10, ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    dsimp only [r32]
    rw [← h100_32, Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_le_rpow (by norm_num) hp_ge100 (by norm_num))
  have hu_le_r34 : ‖u‖ ≤ r34 := by
    dsimp only [u, r34]
    rw [hnorm_nat (by omega)]
    exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  have hu_sq_le : ‖u‖ ^ 2 ≤ r32 := by
    rw [← hr34_sq]
    exact pow_le_pow_left₀ (norm_nonneg u) hu_le_r34 2
  have hu_le_tenth : ‖u‖ ≤ 1 / 10 := by
    by_contra hgt; push Not at hgt
    have : (1 / 100 : ℝ) < ‖u‖ ^ 2 := by nlinarith
    linarith
  have h1mu_ne : (1 : ℂ) - u ≠ 0 := by
    intro h0
    have heq : u = 1 := (sub_eq_zero.mp h0).symm
    have : ‖u‖ = 1 := by rw [heq, norm_one]
    linarith
  -- Bound α = (1 - u) * exp u
  let α : ℂ := (1 - u) * Complex.exp u
  have hα_ne : α ≠ 0 := mul_ne_zero h1mu_ne (Complex.exp_ne_zero u)
  have hα_sub : ‖α - 1‖ ≤ 4 * r32 := by
    have hexp2 := Complex.norm_exp_sub_sum_le_norm_mul_exp u 2
    have hsum2 : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℂ)) = 1 + u := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum2] at hexp2
    have hid : α - 1 = (1 - u) * (Complex.exp u - (1 + u)) - u ^ 2 := by
      dsimp only [α]; ring
    have hexp_u : Real.exp ‖u‖ ≤ 2 := by
      have h1 := Real.add_one_le_exp (-‖u‖)
      rw [Real.exp_neg] at h1
      have h2 : (1 / 2 : ℝ) ≤ (Real.exp ‖u‖)⁻¹ := by linarith
      have hexp_pos : 0 < Real.exp ‖u‖ := Real.exp_pos _
      have := mul_le_mul_of_nonneg_right h2 hexp_pos.le
      rw [inv_mul_cancel₀ hexp_pos.ne'] at this
      linarith
    have h1mu_le : ‖(1 : ℂ) - u‖ ≤ 11 / 10 := by
      calc ‖(1 : ℂ) - u‖ ≤ ‖(1 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 10 := by rw [norm_one]; linarith
        _ = 11 / 10 := by norm_num
    rw [hid]
    calc ‖(1 - u) * (Complex.exp u - (1 + u)) - u ^ 2‖
        ≤ ‖1 - u‖ * ‖Complex.exp u - (1 + u)‖ + ‖u‖ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ (11 / 10) * (‖u‖ ^ 2 * 2) + ‖u‖ ^ 2 := by
          refine add_le_add (mul_le_mul h1mu_le ?_ (norm_nonneg _) (by norm_num)) le_rfl
          exact hexp2.trans (mul_le_mul_of_nonneg_left hexp_u (sq_nonneg _))
      _ = (16 / 5) * ‖u‖ ^ 2 := by ring
      _ ≤ 4 * r32 := by nlinarith [sq_nonneg ‖u‖]
  have hα_ge_half : (1 / 2 : ℝ) ≤ ‖α‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (1 - α)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at h1
    linarith
  have hα_inv_sub : ‖α⁻¹ - 1‖ ≤ 8 * r32 := by
    have hid : α⁻¹ - 1 = -(α - 1) / α := by field_simp [hα_ne]; ring
    rw [hid, norm_div, norm_neg]
    calc ‖α - 1‖ / ‖α‖ ≤ (4 * r32) / (1 / 2) :=
          div_le_div₀ (by linarith [norm_nonneg (α - 1)]) hα_sub (by norm_num) hα_ge_half
      _ = 8 * r32 := by ring
  -- Split pPlaces K p.val into ones (v.f = 1) and higher degree (v.f ≥ 2)
  set S_1 : Finset (Arith.FinPlace K) := Arith.Prime.PIT.ones K p
  set S_hi : Finset (Arith.FinPlace K) := (Arith.pPlaces K p.val).filter (fun v => ¬ v.f = 1)
  have hcard_all : (Arith.pPlaces K p.val).card ≤ 3 := by
    have : Fact p.val.Prime := ⟨p.property⟩
    exact (Arith.card_pPlaces_le K p.val).trans hK3.le
  have hw_le3 : S_1.card ≤ 3 := (Finset.card_filter_le _ _).trans hcard_all
  have hhi_le3 : S_hi.card ≤ 3 := (Finset.card_filter_le _ _).trans hcard_all
  have hprod_split :
      (∏ v ∈ Arith.pPlaces K p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) =
        ((1 - u)⁻¹) ^ S_1.card *
          (∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) := by
    have h1 := (Finset.prod_filter_mul_prod_filter_not (Arith.pPlaces K p.val)
      (fun v : Arith.FinPlace K => v.f = 1)
      (fun v => (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹)).symm
    rw [h1]
    congr 1
    have hS1_eq : (Arith.pPlaces K p.val).filter (fun v => v.f = 1) = S_1 := rfl
    rw [hS1_eq, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨hmem, hf1⟩ := Finset.mem_filter.mp hv
    have habs : v.asIdeal.absNorm = p.val := by
      rw [v.absNorm_eq, Arith.mem_pPlaces.mp hmem, hf1, pow_one]
    rw [habs]
  have hratio_eq :
      localEulerRatio K p z =
        (α * (α⁻¹) ^ S_1.card) *
          (∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) := by
    unfold localEulerRatio
    rw [hprod_split]
    have hexp_eq :
        Complex.exp (-((((S_1.card : ℝ) - 1 : ℝ) : ℂ) * u)) =
          Complex.exp u * (Complex.exp (-u)) ^ S_1.card := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hα_inv : α⁻¹ = (1 - u)⁻¹ * Complex.exp (-u) := by
      dsimp only [α]; rw [mul_inv, ← Complex.exp_neg]
    change (1 - u) * (((1 - u)⁻¹) ^ S_1.card *
      (∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹)) *
      Complex.exp (-((((S_1.card : ℝ) - 1 : ℝ) : ℂ) * u)) = _
    rw [hexp_eq, hα_inv, mul_pow]
    dsimp only [α]; ring
  have hα_pow_sub : ‖α * (α⁻¹) ^ S_1.card - 1‖ ≤ 24 * r32 := by
    have hr32_nn : 0 ≤ r32 := by dsimp [r32]; positivity
    rcases (by omega : S_1.card = 0 ∨ S_1.card = 1 ∨ S_1.card = 2 ∨ S_1.card = 3) with
      hw | hw | hw | hw
    · rw [hw, pow_zero, mul_one]; linarith
    · rw [hw, pow_one, mul_inv_cancel₀ hα_ne, sub_self, norm_zero]; positivity
    · rw [hw]
      have : α * (α⁻¹) ^ 2 = α⁻¹ := by field_simp [hα_ne]
      rw [this]; linarith
    · rw [hw]
      have : α * (α⁻¹) ^ 3 = (α⁻¹) ^ 2 := by field_simp [hα_ne]
      rw [this]
      have h2 := norm_finset_prod_sub_one_le (Finset.range 2) (fun _ => α⁻¹)
        (ε := 8 * r32) (by positivity) (by linarith) (fun _ _ => hα_inv_sub)
      simp only [Finset.prod_const, Finset.card_range] at h2
      linarith
  have hhi_sub :
      ‖(∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) - 1‖ ≤ 14 * r32 := by
    have hr32_nn : 0 ≤ r32 := by dsimp [r32]; positivity
    have hv_bd : ∀ v ∈ S_hi,
        ‖(1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹ - 1‖ ≤ 2 * r32 := by
      intro v hv
      obtain ⟨hmem, hf_ne1⟩ := Finset.mem_filter.mp hv
      have hf_ge2 : 2 ≤ v.f := by have := v.f_pos; omega
      set β : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-(1 + z))
      have hβ_norm : ‖β‖ ≤ r32 := by
        dsimp only [β]
        rw [hnorm_nat (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v))]
        rw [v.absNorm_eq, Arith.mem_pPlaces.mp hmem, Nat.cast_pow,
          ← Real.rpow_natCast (p.val : ℝ) v.f, ← Real.rpow_mul hp_pos.le]
        dsimp only [r32]
        refine Real.rpow_le_rpow_of_exponent_le hp_ge1 ?_
        have hf_r : (2 : ℝ) ≤ (v.f : ℝ) := by exact_mod_cast hf_ge2
        nlinarith
      have h1mβ_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - β‖ := by
        have h1 := norm_sub_le (1 : ℂ) β
        have h2 := norm_sub_norm_le (1 : ℂ) β
        rw [norm_one] at h2
        linarith
      have h1mβ_ne : (1 : ℂ) - β ≠ 0 := norm_pos_iff.mp (by linarith)
      have hid : (1 - β)⁻¹ - 1 = β / (1 - β) := by field_simp [h1mβ_ne]; ring
      rw [hid, norm_div]
      calc ‖β‖ / ‖(1 : ℂ) - β‖ ≤ r32 / (1 / 2) :=
            div_le_div₀ hr32_nn hβ_norm (by norm_num) h1mβ_ge
        _ = 2 * r32 := by ring
    have hprod := norm_finset_prod_sub_one_le S_hi
      (fun v => (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹)
      (ε := 2 * r32) (by positivity) (by linarith) hv_bd
    have hpow_le : (2 : ℝ) ^ S_hi.card - 1 ≤ 7 := by
      have : (2 : ℝ) ^ S_hi.card ≤ (2 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) hhi_le3
      norm_num at this ⊢; linarith
    calc ‖(∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹) - 1‖
        ≤ ((2 : ℝ) ^ S_hi.card - 1) * (2 * r32) := hprod
      _ ≤ 7 * (2 * r32) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = 14 * r32 := by ring
  rw [hratio_eq]
  set A : ℂ := α * (α⁻¹) ^ S_1.card
  set B : ℂ := ∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-(1 + z)))⁻¹
  have hA_norm : ‖A‖ ≤ 2 := by
    have h1 := norm_add_le (A - 1) 1
    rw [sub_add_cancel, norm_one] at h1
    linarith
  have hid_AB : A * B - 1 = A * (B - 1) + (A - 1) := by ring
  rw [hid_AB]
  have hr32_nn : 0 ≤ r32 := by dsimp [r32]; positivity
  calc ‖A * (B - 1) + (A - 1)‖
      ≤ ‖A‖ * ‖B - 1‖ + ‖A - 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 2 * (14 * r32) + 24 * r32 :=
        add_le_add (mul_le_mul hA_norm hhi_sub (norm_nonneg _) zero_le_two) hα_pow_sub
    _ ≤ 80 * r32 := by linarith


set_option maxHeartbeats 800000 in
private lemma tendsto_sum_ones_sub_one_div_prime (K : Type*) [Field K] [NumberField K]
    (hK3 : Module.finrank ℚ K = 3) :
    ∃ L_ones : ℝ,
      Tendsto
        (fun N : ℕ =>
          ∑ n ∈ Finset.Icc 1 N,
            if hp : n.Prime then
              ((#(Arith.Prime.PIT.ones K ⟨n, hp⟩) : ℝ) - 1) / (n : ℝ)
            else 0)
        atTop (𝓝 L_ones) := by
  let b (n : ℕ) : ℝ :=
    if hp : n.Prime then
      ((#(Arith.Prime.PIT.ones K ⟨n, hp⟩) : ℝ) - 1) / (n : ℝ)
    else 0
  have hb_bound : ∀ n : ℕ, 1 ≤ n → |b n| ≤ 3 / (n : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn1)
    dsimp only [b]
    split_ifs with hp
    · rw [abs_div, abs_of_pos hn_pos]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have hcard : (#(Arith.Prime.PIT.ones K ⟨n, hp⟩) : ℝ) ≤ 3 := by
        have : Fact n.Prime := ⟨hp⟩
        have h1 : (#(Arith.Prime.PIT.ones K ⟨n, hp⟩) : ℕ) ≤ (Arith.pPlaces K n).card :=
          Finset.card_filter_le _ _
        have h2 : (Arith.pPlaces K n).card ≤ 3 :=
          (Arith.card_pPlaces_le K n).trans hK3.le
        exact_mod_cast (h1.trans h2)
      have hnn : (0 : ℝ) ≤ (#(Arith.Prime.PIT.ones K ⟨n, hp⟩) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · rw [abs_zero]; positivity
  let term_p (p : Nat.Primes) (z : ℂ) : ℂ :=
    (((#(Arith.Prime.PIT.ones K p) : ℝ) - 1 : ℝ) : ℂ) * (p.val : ℂ) ^ (-(1 + z))
  let g (z : ℂ) : ℂ := ∑' p : Nat.Primes, term_p p z
  have hterm_diff : ∀ p : Nat.Primes, Differentiable ℂ (term_p p) := by
    intro p
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hfn : term_p p = fun z : ℂ =>
        (((#(Arith.Prime.PIT.ones K p) : ℝ) - 1 : ℝ) : ℂ) *
          Complex.exp ((-(1 + z)) * (Real.log (p.val : ℝ) : ℂ)) := by
      ext z
      dsimp only [term_p]
      congr 1
      rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp_pos.ne'),
        ← Complex.ofReal_log hp_pos.le, mul_comm]
    rw [hfn]
    exact ((((differentiable_id.const_add 1).neg).mul_const _).cexp).const_mul _
  have hterm_norm_le : ∀ (p : Nat.Primes) {r : ℝ}, 0 < r → ∀ {z : ℂ}, r ≤ z.re →
      ‖term_p p z‖ ≤ 3 * (p.val : ℝ) ^ (-(1 + r)) := by
    intro p r hr z hzr
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
    dsimp only [term_p]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_cpow : ‖(p.val : ℂ) ^ (-(1 + z))‖ = (p.val : ℝ) ^ (-(1 + z).re) := by
      simpa using norm_natCast_cpow_re p.property.one_lt.le (-(1 + z))
    rw [hnorm_cpow]
    have hw_le3 : |((#(Arith.Prime.PIT.ones K p) : ℝ) - 1)| ≤ 3 := by
      have : Fact p.val.Prime := ⟨p.property⟩
      have h1 : (#(Arith.Prime.PIT.ones K p) : ℕ) ≤ 3 :=
        (Finset.card_filter_le _ _).trans ((Arith.card_pPlaces_le K p.val).trans hK3.le)
      have hr1 : (#(Arith.Prime.PIT.ones K p) : ℝ) ≤ 3 := by exact_mod_cast h1
      have hr0 : (0 : ℝ) ≤ (#(Arith.Prime.PIT.ones K p) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have hrpow_le : (p.val : ℝ) ^ (-(1 + z).re) ≤ (p.val : ℝ) ^ (-(1 + r)) :=
      Real.rpow_le_rpow_of_exponent_le hp_ge1 (by simp; linarith)
    exact mul_le_mul hw_le3 hrpow_le (Real.rpow_nonneg hp_pos.le _) (by norm_num)
  have hsummable_term : ∀ {z : ℂ}, 0 < z.re → Summable (fun p : Nat.Primes => term_p p z) := by
    intro z hz
    have hmaj : Summable (fun p : Nat.Primes => 3 * (p.val : ℝ) ^ (-(1 + z.re / 2))) :=
      (((Real.summable_nat_rpow.mpr (by linarith : -(1 + z.re / 2) < -1)).subtype _).mul_left 3)
    exact Summable.of_norm_bounded hmaj fun p =>
      hterm_norm_le p (half_pos hz) (half_le_self hz.le)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    intro z₀ hz₀
    change 0 < z₀.re at hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := half_pos hz₀
    let U_r : Set ℂ := {z : ℂ | r < z.re}
    have hUr_open : IsOpen U_r := isOpen_lt continuous_const Complex.continuous_re
    have hmaj : Summable (fun p : Nat.Primes => 3 * (p.val : ℝ) ^ (-(1 + r))) :=
      (((Real.summable_nat_rpow.mpr (by linarith : -(1 + r) < -1)).subtype _).mul_left 3)
    have hdiff_Ur : DifferentiableOn ℂ g U_r :=
      Complex.differentiableOn_tsum_of_summable_norm hmaj
        (fun p => (hterm_diff p).differentiableOn) hUr_open
        (fun p w hw => hterm_norm_le p hr (le_of_lt hw))
    exact (hdiff_Ur.differentiableAt (hUr_open.mem_nhds (half_lt_self hz₀))).differentiableWithinAt
  have hg_sum : ∀ {z : ℂ}, 0 < z.re →
      HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (b n : ℂ) * (n : ℂ) ^ (-z)) (g z) := by
    intro z hz
    have hp_sum : HasSum (fun p : Nat.Primes => term_p p z) (g z) :=
      (hsummable_term hz).hasSum
    let f_nat (n : ℕ) : ℂ := if n = 0 then (0 : ℂ) else (b n : ℂ) * (n : ℂ) ^ (-z)
    have hcomp : f_nat ∘ (Subtype.val : Nat.Primes → ℕ) = fun p : Nat.Primes => term_p p z := by
      ext p
      dsimp only [Function.comp_apply, f_nat, b, term_p]
      rw [ite_eq_right p.property.ne_zero]
      split_ifs with hp
      · have hp_eq : (⟨p.val, hp⟩ : Nat.Primes) = p := Subtype.ext rfl
        rw [hp_eq]
        have hpc_ne : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
        push_cast
        have hpow : (p.val : ℂ) ^ (-(1 + z)) = ((p.val : ℂ))⁻¹ * (p.val : ℂ) ^ (-z) := by
          have h1 : -(1 + z) = (-1 : ℂ) + (-z) := by ring
          rw [h1, Complex.cpow_add _ _ hpc_ne, Complex.cpow_neg_one]
        rw [hpow]
        ring
      · exact (hp p.property).elim
    rw [← hcomp] at hp_sum
    refine (Subtype.val_injective.hasSum_iff ?_).mp hp_sum
    intro n hn_not
    dsimp only [f_nat, b]
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [ite_eq_right hn0]
      have hnot_pr : ¬ n.Prime := fun hp => hn_not ⟨⟨n, hp⟩, rfl⟩
      split_ifs
      simp
  -- Construct global H_prod = H_head * exp(R_tail) holomorphic and nonvanishing on Re(z) > -1/4
  -- Use an opaque cutoff N_cut ≥ 100 so whnf never unfolds Finset.range 100!
  obtain ⟨N_cut, hN_cut⟩ : ∃ N_cut : ℕ, 100 ≤ N_cut := ⟨100, le_rfl⟩
  let U_q : Set ℂ := {z : ℂ | (-1 / 4 : ℝ) < z.re}
  have hUq_open : IsOpen U_q := isOpen_lt continuous_const Complex.continuous_re
  let S_head : Finset Nat.Primes :=
    ((Finset.range N_cut).filter Nat.Prime).attach.map
      ⟨fun q => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩,
        fun q₁ q₂ h => Subtype.ext (Subtype.mk.inj h)⟩
  have hmem_S_head : ∀ p : Nat.Primes, p ∈ S_head ↔ p.val < N_cut := by
    intro p
    simp only [S_head, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨m, hm⟩, hEq⟩
      have hm_lt : m < N_cut := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have : m = p.val := congrArg Subtype.val hEq
      omega
    · intro hlt
      exact ⟨⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, p.property⟩⟩,
        Subtype.ext rfl⟩
  let TailPrimes : Type := ↥((S_head : Set Nat.Primes)ᶜ)
  have htail_ge100 : ∀ q : TailPrimes, 100 ≤ q.1.val := by
    intro q
    have hnot : q.1 ∉ S_head := q.2
    have hnot' := mt (hmem_S_head q.1).mpr hnot
    omega
  let R_tail (z : ℂ) : ℂ :=
    ∑' q : TailPrimes, Complex.log (localEulerRatio K q.1 z)
  have hR_tail_diff : DifferentiableOn ℂ R_tail U_q := by
    have hmaj : Summable (fun q : TailPrimes => 120 * (q.1.val : ℝ) ^ (-(3 / 2 : ℝ))) := by
      have h1 : Summable (fun p : Nat.Primes => 120 * (p.val : ℝ) ^ (-(3 / 2 : ℝ))) :=
        (((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).subtype _).mul_left 120)
      exact h1.subtype _
    refine Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun q => ?_) hUq_open (fun q z hz => ?_)
    · intro z hz
      have hbd := norm_localEulerRatio_sub_one_le K hK3 (htail_ge100 q) hz
      have hr32_le : (q.1.val : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 1000 := by
        have h100 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 1000 := by
          have h10 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h10, ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
        rw [← h100, Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast htail_ge100 q) (by norm_num))
      have hnorm_lt : ‖localEulerRatio K q.1 z - 1‖ ≤ 1 / 2 := by linarith
      have hre_pos : 0 < (localEulerRatio K q.1 z).re := by
        have habs : |(localEulerRatio K q.1 z).re - 1| ≤ ‖localEulerRatio K q.1 z - 1‖ := by
          simpa using Complex.abs_re_le_norm (localEulerRatio K q.1 z - 1)
        linarith [(abs_le.mp habs).1]
      have hslit : localEulerRatio K q.1 z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
      have hloc_d : DifferentiableAt ℂ (localEulerRatio K q.1) z :=
        (differentiableOn_localEulerRatio K q.1).differentiableAt (hUq_open.mem_nhds hz)
      exact ((Complex.differentiableAt_log hslit).comp z hloc_d).differentiableWithinAt
    · have hbd := norm_localEulerRatio_sub_one_le K hK3 (htail_ge100 q) hz
      have hr32_le : (q.1.val : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 1000 := by
        have h100 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 1000 := by
          have h10 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h10, ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
        rw [← h100, Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast htail_ge100 q) (by norm_num))
      have hhalf : ‖localEulerRatio K q.1 z - 1‖ ≤ 1 / 2 := by linarith
      have h1add : localEulerRatio K q.1 z = 1 + (localEulerRatio K q.1 z - 1) := by ring
      calc ‖Complex.log (localEulerRatio K q.1 z)‖
          = ‖Complex.log (1 + (localEulerRatio K q.1 z - 1))‖ := by rw [← h1add]
        _ ≤ (3 / 2) * ‖localEulerRatio K q.1 z - 1‖ :=
            Complex.norm_log_one_add_half_le_self hhalf
        _ ≤ (3 / 2) * (80 * (q.1.val : ℝ) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hbd (by norm_num)
        _ = 120 * (q.1.val : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  let H_prod (z : ℂ) : ℂ :=
    (∏ p ∈ S_head, localEulerRatio K p z) * Complex.exp (R_tail z)
  have hH_head_diff : DifferentiableOn ℂ
      (fun z : ℂ => ∏ p ∈ S_head, localEulerRatio K p z) U_q := by
    have h1 := DifferentiableOn.finsetProd (u := S_head) (f := localEulerRatio K) (s := U_q)
      fun p _ => differentiableOn_localEulerRatio K p
    exact h1.congr fun z _ => by simp only [Finset.prod_apply]
  have hH_diff : DifferentiableOn ℂ H_prod U_q :=
    hH_head_diff.mul hR_tail_diff.cexp
  have hH_ne : ∀ z ∈ U_q, H_prod z ≠ 0 := fun z hz =>
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => localEulerRatio_ne_zero K p hz)
      (Complex.exp_ne_zero _)
  -- On Re(z) > 0, H_prod z = (poleRemovedL1 K (1 + z) / poleRemovedL1 ℚ (1 + z)) * exp(-g z)
  let P_K (z : ℂ) : ℂ := SphericalGrossenchar.poleRemovedL1 K (1 + z)
  let P_Q (z : ℂ) : ℂ := SphericalGrossenchar.poleRemovedL1 ℚ (1 + z)
  have hPK_entire : Differentiable ℂ P_K :=
    SphericalGrossenchar.differentiable_poleRemovedL1.comp
      (differentiable_id.const_add 1)
  have hPQ_entire : Differentiable ℂ P_Q :=
    SphericalGrossenchar.differentiable_poleRemovedL1.comp
      (differentiable_id.const_add 1)
  let Φ (z : ℂ) : ℂ := P_K z / (P_Q z * H_prod z)
  have hΦ_exp : ∀ z : ℂ, 0 < z.re → Φ z = Complex.exp (g z) := by
    intro z hz
    have hs_gt1 : 1 < (1 + z).re := by simp; linarith
    have hs_ne1 : (1 + z : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hzu : z ∈ U_q := by change (-1 / 4 : ℝ) < z.re; linarith
    have hprod_Q_inv :
        HasProd (fun p : Nat.Primes => 1 - (p.val : ℂ) ^ (-(1 + z)))
          (((1 : SphericalGrossenchar ℚ).L (1 + z))⁻¹) := by
      have hne_L : (1 : SphericalGrossenchar ℚ).L (1 + z) ≠ 0 :=
        L_one_ne_zero_of_one_lt_re ℚ hs_gt1
      refine (Tendsto.inv₀ (hasProd_L_rat hs_gt1) hne_L).congr fun t => ?_
      simp [Finset.prod_inv_distrib]
    have hprod_K := hasProd_L_primes K hs_gt1
    have hprod_exp :
        HasProd (fun p : Nat.Primes =>
          Complex.exp (-((((#(Arith.Prime.PIT.ones K p) : ℝ) - 1 : ℝ) : ℂ) *
            (p.val : ℂ) ^ (-(1 + z)))))
          (Complex.exp (-g z)) := by
      have hsum_neg : HasSum (fun p : Nat.Primes => -term_p p z) (-g z) :=
        (hsummable_term hz).hasSum.neg
      exact hsum_neg.cexp
    have hprod_loc :
        HasProd (fun p : Nat.Primes => localEulerRatio K p z)
          ((((1 : SphericalGrossenchar ℚ).L (1 + z))⁻¹ *
              (1 : SphericalGrossenchar K).L (1 + z)) *
            Complex.exp (-g z)) :=
      (hprod_Q_inv.mul hprod_K).mul hprod_exp
    -- Show H_prod z equals the value of hprod_loc via HasProd.mul_compl
    have hlog_tail_sum :
        Summable (fun q : TailPrimes => Complex.log (localEulerRatio K q.1 z)) := by
      have hmaj : Summable (fun q : TailPrimes => 120 * (q.1.val : ℝ) ^ (-(3 / 2 : ℝ))) :=
        ((((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).subtype _).mul_left 120)).subtype _
      refine Summable.of_norm_bounded hmaj fun q => ?_
      have hbd := norm_localEulerRatio_sub_one_le K hK3 (htail_ge100 q) hzu
      have hr32_le : (q.1.val : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 1000 := by
        have h100 : (100 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 1000 := by
          have h10 : (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h10, ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
          norm_num
        rw [← h100, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast htail_ge100 q) (by norm_num))
      have hhalf : ‖localEulerRatio K q.1 z - 1‖ ≤ 1 / 2 := by linarith
      have h1add : localEulerRatio K q.1 z = 1 + (localEulerRatio K q.1 z - 1) := by ring
      calc ‖Complex.log (localEulerRatio K q.1 z)‖
          = ‖Complex.log (1 + (localEulerRatio K q.1 z - 1))‖ := by rw [← h1add]
        _ ≤ (3 / 2) * ‖localEulerRatio K q.1 z - 1‖ :=
            Complex.norm_log_one_add_half_le_self hhalf
        _ ≤ 120 * (q.1.val : ℝ) ^ (-(3 / 2 : ℝ)) := by linarith
    let s_set : Set Nat.Primes := (S_head : Set Nat.Primes)
    have hprod_head :
        HasProd ((fun p : Nat.Primes => localEulerRatio K p z) ∘ Subtype.val : ↥s_set → ℂ)
          (∏ p ∈ S_head, localEulerRatio K p z) := by
      have h1 : HasProd
          (fun q : ↥s_set => localEulerRatio K q.1 z)
          (∏ q : ↥s_set, localEulerRatio K q.1 z) :=
        hasProd_fintype _
      have h1_eq :
          (∏ q : ↥s_set, localEulerRatio K q.1 z) =
            ∏ p ∈ S_head, localEulerRatio K p z := by
        rw [← S_head.prod_coe_sort (fun p => localEulerRatio K p z)]
        exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ => Finset.mem_coe) _ _
          fun _ => rfl
      exact h1_eq ▸ h1
    have hprod_tail :
        HasProd ((fun p : Nat.Primes => localEulerRatio K p z) ∘ Subtype.val : ↥(s_setᶜ) → ℂ)
          (Complex.exp (R_tail z)) :=
      Complex.hasProd_of_hasSum_log
        (fun q : TailPrimes => localEulerRatio_ne_zero K q.1 hzu)
        hlog_tail_sum.hasSum
    have hH_eq_tprod :
        H_prod z =
          (((1 : SphericalGrossenchar ℚ).L (1 + z))⁻¹ *
              (1 : SphericalGrossenchar K).L (1 + z)) *
            Complex.exp (-g z) :=
      (hprod_head.mul_compl hprod_tail).unique hprod_loc
    have hPK_eq : P_K z = z * (1 : SphericalGrossenchar K).L (1 + z) := by
      dsimp only [P_K]
      rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs_ne1]
      ring
    have hPQ_eq : P_Q z = z * (1 : SphericalGrossenchar ℚ).L (1 + z) := by
      dsimp only [P_Q]
      rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs_ne1]
      ring
    have hPQ_ne : P_Q z ≠ 0 := poleRemovedL1_ne_zero_of_one_le_re ℚ hs_gt1.le
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; exact lt_irrefl 0 hz
    have hLQ_ne : (1 : SphericalGrossenchar ℚ).L (1 + z) ≠ 0 :=
      fun h0 => hPQ_ne (by rw [hPQ_eq, h0, mul_zero])
    dsimp only [Φ]
    rw [hH_eq_tprod, hPK_eq, hPQ_eq]
    have hexp_ne : Complex.exp (-g z) ≠ 0 := Complex.exp_ne_zero _
    have hexp_inv : (Complex.exp (-g z))⁻¹ = Complex.exp (g z) := by
      rw [Complex.exp_neg, inv_inv]
    calc (z * (1 : SphericalGrossenchar K).L (1 + z)) /
          ((z * (1 : SphericalGrossenchar ℚ).L (1 + z)) *
            ((((1 : SphericalGrossenchar ℚ).L (1 + z))⁻¹ *
                (1 : SphericalGrossenchar K).L (1 + z)) *
              Complex.exp (-g z)))
        = (Complex.exp (-g z))⁻¹ := by
          have hLK_ne : (1 : SphericalGrossenchar K).L (1 + z) ≠ 0 :=
            L_one_ne_zero_of_one_lt_re K hs_gt1
          field_simp [hz_ne, hLQ_ne, hLK_ne, hexp_ne]
      _ = Complex.exp (g z) := hexp_inv
  -- Define L₀ = (g 1 - ∫_0^1 (deriv Φ u / Φ u) du).re and verify G 0 = (L₀ : ℂ) for every R ≥ 2
  let D_glob (z : ℂ) : ℂ := deriv Φ z / Φ z
  let Z₀ : ℂ := g 1 - ∫ u : ℝ in (0 : ℝ)..1, D_glob (u : ℂ)
  let L₀ : ℝ := Z₀.re
  -- Show for every R ≥ 2 there exist 0 < δ ≤ 1/2 and holomorphic G on (-2δ, R+1) ×ℂ (-(R+1), R+1)
  have hExt_all : ∀ R : ℝ, 2 ≤ R →
      ∃ (δ : ℝ) (G : ℂ → ℂ),
        0 < δ ∧ δ ≤ 1 / 2 ∧
        DifferentiableOn ℂ G (Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-(R + 1)) (R + 1)) ∧
        (∀ z ∈ Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-(R + 1)) (R + 1), 0 < z.re → G z = g z) ∧
        G 0 = Z₀ := by
    intro R hR2
    -- Find δ ∈ (0, 1/16] so P_K z ≠ 0 and P_Q z ≠ 0 on (-2δ, R+1) ×ℂ (-(R+1), R+1)
    let f_entire (z : ℂ) : ℂ := P_K z * P_Q z
    have hf_cont : Continuous f_entire := hPK_entire.continuous.mul hPQ_entire.continuous
    have hf_ne_ge0 : ∀ {z : ℂ}, 0 ≤ z.re → f_entire z ≠ 0 := by
      intro z hz
      have hs1 : 1 ≤ (1 + z).re := by simp; linarith
      exact mul_ne_zero (poleRemovedL1_ne_zero_of_one_le_re K hs1)
        (poleRemovedL1_ne_zero_of_one_le_re ℚ hs1)
    let K_box : Set ℂ := Icc (-1 / 8 : ℝ) 0 ×ℂ Icc (-(R + 1)) (R + 1)
    have hK_comp : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
    let Z_bad : Set ℂ := K_box ∩ {z : ℂ | f_entire z = 0}
    have hZ_comp : IsCompact Z_bad :=
      hK_comp.inter_right (isClosed_eq hf_cont continuous_const)
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
        ∀ z ∈ Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-(R + 1)) (R + 1), f_entire z ≠ 0 := by
      by_cases hne : Z_bad.Nonempty
      · obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
          hZ_comp.exists_isMaxOn hne Complex.continuous_re.continuousOn
        have hz₀_neg : z₀.re < 0 := by
          rcases lt_or_ge z₀.re 0 with hlt | hge
          · exact hlt
          · exact (hf_ne_ge0 hge hz₀_mem.2).elim
        let δ : ℝ := min (1 / 16) ((-z₀.re) / 4)
        have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
        refine ⟨δ, hδ_pos, min_le_left _ _, fun z hz h0 => ?_⟩
        rcases le_or_gt 0 z.re with hge | hlt
        · exact hf_ne_ge0 hge h0
        · have hδ_le1 : δ ≤ 1 / 16 := min_le_left _ _
          have hδ_le2 : δ ≤ (-z₀.re) / 4 := min_le_right _ _
          have hz_in_K : z ∈ K_box :=
            ⟨⟨by linarith [hz.1.1], hlt.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
          have hz_in_Z : z ∈ Z_bad := ⟨hz_in_K, h0⟩
          have hle_z₀ : z.re ≤ z₀.re := hz₀_max hz_in_Z
          linarith [hz.1.1]
      · refine ⟨1 / 16, by norm_num, le_rfl, fun z hz h0 => ?_⟩
        rcases le_or_gt 0 z.re with hge | hlt
        · exact hf_ne_ge0 hge h0
        · have hz_in_Z : z ∈ Z_bad :=
            ⟨⟨⟨by linarith [hz.1.1], hlt.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩, h0⟩
          exact hne ⟨z, hz_in_Z⟩
    obtain ⟨δ, hδ_pos, hδ16, hf_ne_rect⟩ := hex_δ
    let V : Set ℂ := Ioo (-2 * δ) (R + 1) ×ℂ Ioo (-(R + 1)) (R + 1)
    have hV_sub_Uq : V ⊆ U_q := fun z hz => by
      change (-1 / 4 : ℝ) < z.re; linarith [hz.1.1]
    have hΦ_diff_V : DifferentiableOn ℂ Φ V := by
      refine hPK_entire.differentiableOn.div
        (hPQ_entire.differentiableOn.mul (hH_diff.mono hV_sub_Uq)) fun z hz => ?_
      have hf_z := hf_ne_rect z hz
      have hPQ_ne : P_Q z ≠ 0 := fun h0 => hf_z (by dsimp [f_entire]; rw [h0, mul_zero])
      exact mul_ne_zero hPQ_ne (hH_ne z (hV_sub_Uq hz))
    have hΦ_ne_V : ∀ z ∈ V, Φ z ≠ 0 := by
      intro z hz
      have hf_z := hf_ne_rect z hz
      have hPK_ne : P_K z ≠ 0 := fun h0 => hf_z (by dsimp [f_entire]; rw [h0, zero_mul])
      have hPQ_ne : P_Q z ≠ 0 := fun h0 => hf_z (by dsimp [f_entire]; rw [h0, mul_zero])
      exact div_ne_zero hPK_ne (mul_ne_zero hPQ_ne (hH_ne z (hV_sub_Uq hz)))
    obtain ⟨G, hG_diff, hG_eq, hG0⟩ :=
      exists_rect_holomorphic_log (a := -2 * δ) (b := R + 1) (T := R + 1)
        (by linarith) (by linarith) (by linarith)
        hΦ_diff_V hΦ_ne_V hg_diff (fun z _ hz_pos => hΦ_exp z hz_pos)
    refine ⟨δ, G, hδ_pos, by linarith, hG_diff, hG_eq, hG0⟩
  -- Deduce Z₀ = (L₀ : ℂ) (i.e. Z₀.im = 0) by taking u → 0⁺ along positive reals in R = 2 rectangle
  have hZ₀_real : Z₀ = (L₀ : ℂ) := by
    obtain ⟨δ₂, G₂, hδ₂_pos, _, hG₂_diff, hG₂_eq, hG₂0⟩ := hExt_all 2 le_rfl
    let V₂ : Set ℂ := Ioo (-2 * δ₂) (2 + 1) ×ℂ Ioo (-(2 + 1)) (2 + 1)
    have hV₂_open : IsOpen V₂ := isOpen_Ioo.reProdIm isOpen_Ioo
    have h0_mem : (0 : ℂ) ∈ V₂ :=
      ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp; norm_num, by simp; norm_num⟩⟩
    have hG₂_cont0 : ContinuousAt G₂ 0 :=
      (hG₂_diff.continuousOn 0 h0_mem).continuousAt (hV₂_open.mem_nhds h0_mem)
    let xn (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hxn_tend : Tendsto (fun k : ℕ => (xn k : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have h1 : Tendsto xn atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
    have hlim_im : Tendsto (fun k : ℕ => (G₂ (xn k : ℂ)).im) atTop (𝓝 (G₂ 0).im) :=
      (Complex.continuous_im.tendsto _).comp (hG₂_cont0.tendsto.comp hxn_tend)
    have him_zero : ∀ k : ℕ, (G₂ (xn k : ℂ)).im = 0 := by
      intro k
      have hxk_pos : 0 < xn k := by dsimp [xn]; positivity
      have hxk_le1 : xn k ≤ 1 := by
        dsimp [xn]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hxk_V₂ : (xn k : ℂ) ∈ V₂ :=
        ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; norm_num, by simp; norm_num⟩⟩
      rw [hG₂_eq (xn k : ℂ) hxk_V₂ (by simpa using hxk_pos)]
      -- Every term of g (xn k : ℂ) is real
      have hsum_re := (Complex.continuous_im.tendsto _).comp
        (hsummable_term (z := (xn k : ℂ)) (by simpa using hxk_pos)).hasSum
      have hterm_im0 : ∀ t : Finset Nat.Primes, (∑ p ∈ t, term_p p (xn k : ℂ)).im = 0 := by
        intro t
        have : ∀ p : Nat.Primes, (term_p p (xn k : ℂ)).im = 0 := by
          intro p
          dsimp only [term_p]
          have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
          have hcp : (p.val : ℂ) ^ (-(1 + (xn k : ℂ))) =
              (((p.val : ℝ) ^ (-(1 + xn k)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast,
              show -(1 + (xn k : ℂ)) = ((-(1 + xn k) : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_cpow hp_pos.le]
          rw [hcp, ← Complex.ofReal_mul, Complex.ofReal_im]
        rw [Complex.im_sum]
        exact Finset.sum_eq_zero fun p _ => this p
      change Tendsto (fun t : Finset Nat.Primes => (∑ p ∈ t, term_p p (xn k : ℂ)).im)
        atTop (𝓝 (g (xn k : ℂ)).im) at hsum_re
      simp_rw [hterm_im0] at hsum_re
      exact tendsto_nhds_unique hsum_re tendsto_const_nhds
    simp_rw [him_zero] at hlim_im
    have hZ0_im : Z₀.im = 0 := by
      rw [← hG₂0]
      exact tendsto_nhds_unique hlim_im tendsto_const_nhds
    exact Complex.ext rfl hZ0_im
  refine ⟨L₀, newman_dirichlet_zero_tendsto (by norm_num : (0 : ℝ) < 3) hb_bound hg_sum ?_⟩
  intro R hR2
  obtain ⟨δ, G, hδ0, hδ2, hGd, hGe, hG0⟩ := hExt_all R hR2
  have hnegR : -(R + 1) = -R - 1 := by ring
  rw [hnegR] at hGd hGe
  exact ⟨δ, G, hδ0, hδ2, hGd, hGe, hG0.trans hZ₀_real⟩

/-- **Convergence of `∑_{p ≤ N} (nuCubic c p - 1) / p`** for every non-split binary cubic form `c`
(`NoRatRoot c`), valid uniformly for both `Gal(f_c) = C₃` and `Gal(f_c) = S₃`. -/
theorem tendsto_sum_nuCubic_sub_one_div_prime {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ L_nu : ℝ,
      Tendsto
        (fun N : ℕ =>
          ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            ((nuCubic c p : ℝ) - 1) / (p : ℝ))
        atTop (𝓝 L_nu) := by
  have hIrr : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  have hNF : NumberField (CubicField c) := cubicNumberField c
  obtain ⟨L_ones, hlim_ones⟩ :=
    tendsto_sum_ones_sub_one_div_prime (CubicField c) (finrank_cubicField c)
  obtain ⟨N_bad, hN_bad_pos, hgood⟩ := exists_bad_index_nuCubic_eq_card_ones hc
  let d_bad (n : ℕ) : ℝ :=
    if hp : n.Prime then
      ((nuCubic c n : ℝ) - (#(Arith.Prime.PIT.ones (CubicField c) ⟨n, hp⟩) : ℝ)) / (n : ℝ)
    else 0
  have hd_zero_gt : ∀ {n : ℕ}, N_bad < n → d_bad n = 0 := by
    intro n hn_gt
    dsimp only [d_bad]
    split_ifs with hp
    · have hndvd : ¬ (n ∣ N_bad) := fun hdvd => by
        have := Nat.le_of_dvd hN_bad_pos hdvd; omega
      rw [hgood hp hndvd, sub_self, zero_div]
    · rfl
  let C_diff : ℝ := ∑ n ∈ Finset.Icc 1 N_bad, d_bad n
  refine ⟨L_ones + C_diff, ?_⟩
  refine (hlim_ones.add_const C_diff).congr' ?_
  filter_upwards [eventually_ge_atTop N_bad] with N hN
  have hsplit_diff : ∑ n ∈ Finset.Icc 1 N, d_bad n = C_diff := by
    have hsub : Finset.Icc 1 N_bad ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right hN
    exact (Finset.sum_subset hsub fun n hn_N hn_not => by
      have : N_bad < n := by
        rw [Finset.mem_Icc] at hn_N hn_not; omega
      exact hd_zero_gt this).symm
  rw [← hsplit_diff, ← Finset.sum_add_distrib]
  have hrange_eq :
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ((nuCubic c p : ℝ) - 1) / (p : ℝ) =
      ∑ n ∈ Finset.Icc 1 N,
        if n.Prime then ((nuCubic c n : ℝ) - 1) / (n : ℝ) else 0 := by
    rw [Finset.sum_filter]
    have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr, Finset.sum_insert (by simp), ite_eq_right Nat.not_prime_zero, zero_add]
  rw [hrange_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [d_bad]
  split_ifs with hp
  · ring
  · simp

/-- **Explicit `Tendsto` and strict positivity of the ordered `p`-adic Tamagawa Euler product**:
For every binary cubic coefficient triple `c` with `NoRatRoot c`, the ordered prime-cutoff
product `∏_{p ≤ N, p prime} tauAdic c p` converges as `N → ∞` to a strictly positive limit
(equal to `eulerProductAdic c`). -/
theorem tendsto_eulerProductAdic_exists {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ E : ℝ, 0 < E ∧
      Tendsto
        (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic c p)
        atTop (𝓝 E) := by
  have hdisc_ne : discCubic c ≠ 0 := discCubic_ne_zero hc
  have hdisc_pos : 0 < (discCubic c).natAbs := Int.natAbs_pos.mpr hdisc_ne
  obtain ⟨L_nu, hlim_nu⟩ := tendsto_sum_nuCubic_sub_one_div_prime hc
  let g (p : ℕ) : ℝ :=
    if p.Prime then
      tauAdic c p * Real.exp (-(((nuCubic c p : ℝ) - 1) / (p : ℝ)))
    else 1
  have hg_pos : ∀ n : ℕ, 0 < g n := by
    intro n; dsimp only [g]
    split_ifs with hp
    · exact mul_pos (tauAdic_pos hc hp) (Real.exp_pos _)
    · exact zero_lt_one
  have hg_cop_bound : ∀ {p : ℕ}, p.Prime → 100 ≤ p →
      Nat.Coprime p (discCubic c).natAbs → |g p - 1| ≤ 80 / (p : ℝ) ^ 2 := by
    intro p hp hp100 hcop
    dsimp only [g]; rw [ite_eq_left hp, tauAdic_of_coprime hc hp hcop]
    have hp_ge100 : (100 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp100
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set u : ℝ := (p : ℝ)⁻¹
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hu_le : u ≤ 1 / 100 := by
      dsimp [u]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp_ge100
    set ν : ℝ := (nuCubic c p : ℝ)
    have hν_nn : 0 ≤ ν := Nat.cast_nonneg _
    have hν_le3 : ν ≤ 3 := Nat.cast_le.mpr (nuCubic_prime_le_three c hp)
    -- First bound |tau_val - (1 + (ν - 1) u)| ≤ 25 u^2
    set tau_val : ℝ := (1 - u) ^ 3 * (1 + (2 + ν) / (p : ℝ) + u ^ 2)
    have htau_sub : |tau_val - (1 + (ν - 1) * u)| ≤ 25 * u ^ 2 := by
      have hpoly : tau_val - (1 + (ν - 1) * u) =
          u ^ 2 * ((-2 - 3 * ν) + (3 * ν + 2) * u + (1 - ν) * u ^ 2 - u ^ 3) := by
        dsimp only [tau_val, u]; simp only [div_eq_mul_inv]; ring
      rw [hpoly, abs_mul, abs_of_nonneg (sq_nonneg u), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 100 := ⟨sq_nonneg u, by nlinarith⟩
      have hu3 : 0 ≤ u ^ 3 ∧ u ^ 3 ≤ 1 / 100 := ⟨by positivity, by nlinarith⟩
      rw [abs_le]; constructor <;> nlinarith
    have htau_le2 : |tau_val| ≤ 2 := by
      have h1 : |(1 + (ν - 1) * u)| ≤ 3 / 2 := by
        rw [abs_le]; constructor <;> nlinarith
      have h2 := abs_add_le (tau_val - (1 + (ν - 1) * u)) (1 + (ν - 1) * u)
      rw [sub_add_cancel] at h2
      have : 25 * u ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    -- Next bound |exp(-(ν - 1) u) - (1 - (ν - 1) u)| ≤ 8 u^2 via Complex.norm_exp_sub_sum_le_norm_mul_exp
    set y : ℝ := -((ν - 1) / (p : ℝ))
    have hy_eq : y = -(ν - 1) * u := by dsimp [y, u]; ring
    have hy_abs : |y| ≤ 2 * u := by
      rw [hy_eq, abs_mul, abs_of_nonneg hu_nn]
      have : |-(ν - 1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      exact mul_le_mul_of_nonneg_right this hu_nn
    have hexp_sub : |Real.exp y - (1 + y)| ≤ 8 * u ^ 2 := by
      have hc := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 2
      have hsum2 : (∑ m ∈ Finset.range 2, (y : ℂ) ^ m / (m.factorial : ℂ)) =
          ((1 + y : ℝ) : ℂ) := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [hsum2, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hc
      have hexp_y : Real.exp |y| ≤ 2 := by
        have h1 := Real.add_one_le_exp (-|y|)
        rw [Real.exp_neg] at h1
        have h2 : (1 / 2 : ℝ) ≤ (Real.exp |y|)⁻¹ := by linarith
        have hp_e : 0 < Real.exp |y| := Real.exp_pos _
        have := mul_le_mul_of_nonneg_right h2 hp_e.le
        rw [inv_mul_cancel₀ hp_e.ne'] at this
        linarith
      calc |Real.exp y - (1 + y)| ≤ |y| ^ 2 * Real.exp |y| := hc
        _ ≤ (2 * u) ^ 2 * 2 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs 2) hexp_y
              (Real.exp_pos _).le (by positivity)
        _ = 8 * u ^ 2 := by ring
    have h1y_abs : |1 + y| ≤ 2 := by
      have : |y| ≤ 2 / 100 := le_trans hy_abs (by linarith)
      rw [abs_le] at this ⊢; constructor <;> linarith
    -- Combine tau_val * exp(y) - 1
    have hid : tau_val * Real.exp y - 1 =
        tau_val * (Real.exp y - (1 + y)) +
          (tau_val - (1 + (ν - 1) * u)) * (1 + y) - ((ν - 1) * u) ^ 2 := by
      rw [hy_eq]; ring
    change |tau_val * Real.exp y - 1| ≤ 80 / (p : ℝ) ^ 2
    rw [hid]
    have h1 : |tau_val * (Real.exp y - (1 + y))| ≤ 16 * u ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg tau_val, abs_nonneg (Real.exp y - (1 + y))]
    have h2 : |(tau_val - (1 + (ν - 1) * u)) * (1 + y)| ≤ 50 * u ^ 2 := by
      rw [abs_mul]; nlinarith [abs_nonneg (tau_val - (1 + (ν - 1) * u)), abs_nonneg (1 + y)]
    have h3 : |((ν - 1) * u) ^ 2| ≤ 4 * u ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have : (ν - 1) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg u]
    have htri : |tau_val * (Real.exp y - (1 + y)) +
        (tau_val - (1 + (ν - 1) * u)) * (1 + y) - ((ν - 1) * u) ^ 2| ≤
        |tau_val * (Real.exp y - (1 + y))| +
          |(tau_val - (1 + (ν - 1) * u)) * (1 + y)| + |((ν - 1) * u) ^ 2| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    calc |tau_val * (Real.exp y - (1 + y)) +
          (tau_val - (1 + (ν - 1) * u)) * (1 + y) - ((ν - 1) * u) ^ 2|
        ≤ 16 * u ^ 2 + 50 * u ^ 2 + 4 * u ^ 2 := by linarith
      _ ≤ 80 * u ^ 2 := by nlinarith [sq_nonneg u]
      _ = 80 / (p : ℝ) ^ 2 := by dsimp [u]; rw [inv_pow]; ring
  have hlog_g_sum : Summable (fun n : ℕ => Real.log (g n)) := by
    have hdom : Summable (fun n : ℕ => 160 / (n : ℝ) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 160
    set N₀ : ℕ := max 100 ((discCubic c).natAbs + 1)
    rw [← summable_nat_add_iff N₀]
    rw [← summable_nat_add_iff N₀] at hdom
    refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    set n : ℕ := k + N₀
    rw [Real.norm_eq_abs]
    by_cases hp : n.Prime
    · have hn100 : 100 ≤ n := le_trans (le_max_left _ _) (Nat.le_add_left N₀ k)
      have hn_gt_disc : (discCubic c).natAbs < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_max_right _ _) (Nat.le_add_left N₀ k))
      have hcop : Nat.Coprime n (discCubic c).natAbs := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have := Nat.le_of_dvd hdisc_pos hdvd
        omega
      have hg_diff := hg_cop_bound hp hn100 hcop
      set v : ℝ := 1 - g n
      have hv_abs : |v| ≤ 80 / (n : ℝ) ^ 2 := by dsimp [v]; rwa [abs_sub_comm]
      have hn_sq : (10000 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        nlinarith
      have hv_half : |v| ≤ 1 / 2 :=
        le_trans hv_abs (by
          calc (80 : ℝ) / (n : ℝ) ^ 2 ≤ 80 / 10000 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn_sq
            _ ≤ 1 / 2 := by norm_num)
      have hlog_rem := Real.abs_log_sub_add_sum_range_le (by linarith : |v| < 1) 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one] at hlog_rem
      have h1mv : 1 - v = g n := by dsimp [v]; ring
      rw [h1mv] at hlog_rem
      calc |Real.log (g n)| ≤ |v| / (1 - |v|) := hlog_rem
        _ ≤ |v| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg v) (by norm_num) (by linarith)
        _ = 2 * |v| := by ring
        _ ≤ 2 * (80 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hv_abs (by norm_num)
        _ = 160 / (n : ℝ) ^ 2 := by ring
    · have hg1 : g n = 1 := by dsimp [g]; rw [ite_eq_right hp]
      rw [hg1, Real.log_one, abs_zero]; positivity
  have hg_prod_lim : Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, g p)
      atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g n)))) := by
    have hpart := hlog_g_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hexp := (Real.continuous_exp.tendsto _).comp hpart
    refine hexp.congr fun N => ?_
    dsimp only [Function.comp_apply]
    have hfilter : ∑ n ∈ Finset.range (N + 1), Real.log (g n) =
        ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (g p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp]; dsimp [g]; rw [ite_eq_right hp, Real.log_one]
    rw [hfilter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => Real.exp_log (hg_pos p)
  have hexp_nu_lim : Tendsto
      (fun N : ℕ =>
        Real.exp (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
          ((nuCubic c p : ℝ) - 1) / (p : ℝ)))
      atTop (𝓝 (Real.exp L_nu)) :=
    (Real.continuous_exp.tendsto L_nu).comp hlim_nu
  refine ⟨Real.exp (∑' n : ℕ, Real.log (g n)) * Real.exp L_nu,
    mul_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  refine (hg_prod_lim.mul hexp_nu_lim).congr fun N => ?_
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
  dsimp only [g]
  rw [ite_eq_left hp_pr, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Explicit `Tendsto` convergence of the ordered prime-cutoff Tamagawa product to
`eulerProductAdic c`. -/
theorem tendsto_eulerProductAdic {c : CubicCoeffs} (hc : NoRatRoot c) :
    Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic c p)
      atTop (𝓝 (eulerProductAdic c)) := by
  obtain ⟨E, _, hlim⟩ := tendsto_eulerProductAdic_exists hc
  unfold eulerProductAdic
  rwa [hlim.limUnder_eq]

/-- Strict positivity `0 < eulerProductAdic c` of the ordered `p`-adic Tamagawa Euler product for
every non-split `(1, 3)` smooth quintic del Pezzo surface (`NoRatRoot c`). -/
theorem eulerProductAdic_pos {c : CubicCoeffs} (hc : NoRatRoot c) :
    0 < eulerProductAdic c := by
  obtain ⟨E, hE_pos, hlim⟩ := tendsto_eulerProductAdic_exists hc
  unfold eulerProductAdic
  rwa [hlim.limUnder_eq]

end QuinticDelPezzoOneThreeManin
