/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.NonNormalPrimeAutomorphicInduction.GlobalMetacyclicDescent
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import TruthMines.Core.NumberTheory.Arith.Artin.Character
import TruthMines.Core.NumberTheory.Arith.Artin.CoindCharacter
import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
import TruthMines.Core.NumberTheory.Arith.Artin.Semisimple
import TruthMines.Core.NumberTheory.Arith.Prime.Summable
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Mackey Endomorphism Denominator `L`-Function and Full-Tower Descent Assembly

Constructs the concrete Mackey endomorphism denominator `L`-function
`MetacyclicTower.mackeyDenominatorL` over arbitrary number fields directly from
`TruthMines.Core.NumberTheory.Arith` (`CFT.Hecke.L`, `Artin`, and `ExtendedRiemannHypothesis`),
proves its exact Mackey Artin character factorization on `GK M`, its meromorphic normal form,
unique simple pole at `s = 1`, nonvanishing on `Re(s) > 1/2`, local Euler-factor matching with
`(T.targetSatake χ v).tensor (T.targetSatake χ v).conj`, and automatic exponential Dirichlet
log-quotient identity for `N(s) / D(s)`. Also assembles the two-step full-tower descents for
`F_{20} = C_5 ⋊ C_4` (`K → K_0 → F`) and `AGL_1(𝔽_7) = C_7 ⋊ C_6` (`K → K_1 → F`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Filter Topology NumberField Polynomial MeasureTheory Set
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Transcendence
open scoped Classical BigOperators

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-! ## Part I: `Gal(L/E)`-Conjugation Action & Free Orbit Transversal on `Gal(L/K) \ {1}` -/

theorem galKL (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eKL; IsGalois K L := by
  have := T.galML
  exact tower_isGalois_top T.eMK T.eKL

theorem galEL (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eEL; IsGalois E L := by
  have := T.galML
  exact tower_isGalois_top T.eME T.eEL

/-- For `h : Gal(L/E)` and `σ : Gal(L/K)`, the conjugate of `σ` by `h` inside `Gal(L/M)` lies in
the normal subgroup `T.NSub = range (galSubgroupHom T.eMK T.eKL)`. -/
theorem conj_mem_NSub (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    letI := incAlg T.eML
    letI := incAlg T.eEL
    letI := incAlg T.eKL
    galSubgroupHom T.eME T.eEL h * galSubgroupHom T.eMK T.eKL σ *
      (galSubgroupHom T.eME T.eEL h)⁻¹ ∈ T.NSub := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  have hnorm : T.NSub.Normal := T.normal_NSub
  exact hnorm.conj_mem _ ⟨σ, rfl⟩ (galSubgroupHom T.eME T.eEL h)

/-- Canonical conjugation automorphism of `h : Gal(L/E)` on the normal prime-order subgroup
`Gal(L/K)`. -/
def conjGal (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    letI := incAlg T.eKL; Gal(L/K) :=
  (T.conj_mem_NSub h σ).choose

theorem galSubgroupHom_conjGal (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    letI := incAlg T.eML
    letI := incAlg T.eEL
    letI := incAlg T.eKL
    galSubgroupHom T.eMK T.eKL (T.conjGal h σ) =
      galSubgroupHom T.eME T.eEL h * galSubgroupHom T.eMK T.eKL σ *
        (galSubgroupHom T.eME T.eEL h)⁻¹ :=
  (T.conj_mem_NSub h σ).choose_spec

@[simp] theorem conjGal_one_right (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E)) :
    T.conjGal h 1 = 1 := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  apply galSubgroupHom_injective T.eMK T.eKL
  rw [T.galSubgroupHom_conjGal, map_one, mul_one, mul_inv_cancel]

@[simp] theorem conjGal_one_left (T : MetacyclicTower p d M K E L)
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    T.conjGal 1 σ = σ := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  apply galSubgroupHom_injective T.eMK T.eKL
  rw [T.galSubgroupHom_conjGal, map_one, one_mul, inv_one, mul_one]

theorem conjGal_mul_right (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ₁ σ₂ : letI := incAlg T.eKL; Gal(L/K)) :
    T.conjGal h (σ₁ * σ₂) = T.conjGal h σ₁ * T.conjGal h σ₂ := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  apply galSubgroupHom_injective T.eMK T.eKL
  rw [T.galSubgroupHom_conjGal, map_mul, map_mul, T.galSubgroupHom_conjGal,
    T.galSubgroupHom_conjGal]
  group

theorem conjGal_mul_left (T : MetacyclicTower p d M K E L)
    (h₁ h₂ : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    T.conjGal (h₁ * h₂) σ = T.conjGal h₁ (T.conjGal h₂ σ) := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  apply galSubgroupHom_injective T.eMK T.eKL
  rw [T.galSubgroupHom_conjGal, T.galSubgroupHom_conjGal, T.galSubgroupHom_conjGal, map_mul]
  group

theorem conjGal_pow_right (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) (n : ℕ) :
    T.conjGal h (σ ^ n) = (T.conjGal h σ) ^ n := by
  let := incAlg T.eEL
  let := incAlg T.eKL
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, T.conjGal_mul_right, ih, pow_succ]

theorem conjGal_ne_one_iff (T : MetacyclicTower p d M K E L)
    (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    T.conjGal h σ ≠ 1 ↔ σ ≠ 1 := by
  let := incAlg T.eEL
  let := incAlg T.eKL
  constructor
  · intro hne hσ
    subst hσ
    exact hne (T.conjGal_one_right h)
  · intro hσ hzero
    have hback : σ = T.conjGal h⁻¹ (T.conjGal h σ) := by
      rw [← T.conjGal_mul_left, inv_mul_cancel, T.conjGal_one_left]
    rw [hzero, T.conjGal_one_right] at hback
    exact hσ hback

private lemma exists_nat_pow_eq_of_prime_card {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : Nat.Prime q) (hcard : Nat.card G = q) {σ τ : G} (hσ : σ ≠ 1) :
    ∃ m : ℕ, σ ^ m = τ := by
  have hord : orderOf σ = q := by
    have hdvd : orderOf σ ∣ q := hcard ▸ orderOf_dvd_natCard σ
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hqp
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ
    · exact hqp
  have hgen : Subgroup.zpowers σ = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord, hcard]
  have hτ_mem : τ ∈ Subgroup.zpowers σ := hgen.symm ▸ Subgroup.mem_top τ
  rcases Subgroup.mem_zpowers_iff.mp hτ_mem with ⟨k, rfl⟩
  refine ⟨(k % (q : ℤ)).toNat, ?_⟩
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq.pos
  have hnn : 0 ≤ k % (q : ℤ) := Int.emod_nonneg k hq_pos.ne'
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hord, zpow_mod_orderOf]

/-- Freeness of the `Gal(L/E)`-conjugation action on `Gal(L/K) \ {1}`: if `T.conjGal h σ = σ` for
some `σ ≠ 1`, then `h = 1`. -/
theorem conjGal_fixed_eq_one (T : MetacyclicTower p d M K E L)
    {h : letI := incAlg T.eEL; Gal(L/E)}
    {σ : letI := incAlg T.eKL; Gal(L/K)} (hσ : σ ≠ 1)
    (hfix : T.conjGal h σ = σ) :
    h = 1 := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  have : IsGalois K L := T.galKL
  have hcard_KL : Nat.card Gal(L/K) = p := by
    rw [IsGalois.card_aut_eq_finrank K L, T.finrank_KL]
  apply galSubgroupHom_injective T.eME T.eEL
  rw [map_one]
  refine T.faithful_conj_HSub_on_NSub (galSubgroupHom T.eME T.eEL h) ⟨h, rfl⟩ ?_
  rintro _ ⟨τ, rfl⟩
  obtain ⟨m, rfl⟩ := exists_nat_pow_eq_of_prime_card T.hp_prime hcard_KL hσ (τ := τ)
  have hfix_m : T.conjGal h (σ ^ m) = σ ^ m := by
    rw [T.conjGal_pow_right, hfix]
  exact (T.galSubgroupHom_conjGal h (σ ^ m)).symm.trans (congrArg _ hfix_m)

/-- Non-identity elements of `Gal(L/K)` equipped with the left `Gal(L/E)`-conjugation action. -/
def NonidGalKL (T : MetacyclicTower p d M K E L) : Type :=
  letI := incAlg T.eKL
  {σ : Gal(L/K) // σ ≠ 1}

instance instFintypeNonidGalKL (T : MetacyclicTower p d M K E L) :
    Fintype T.NonidGalKL := by
  let := incAlg T.eKL
  have : IsGalois K L := T.galKL
  unfold NonidGalKL
  infer_instance

instance instMulActionNonidGalKL (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eEL
    MulAction Gal(L/E) T.NonidGalKL := by
  letI := incAlg T.eEL
  letI := incAlg T.eKL
  exact
    { smul := fun h x => ⟨T.conjGal h x.1, (T.conjGal_ne_one_iff h x.1).mpr x.2⟩
      one_smul := fun x => Subtype.ext (T.conjGal_one_left x.1)
      mul_smul := fun h₁ h₂ x => Subtype.ext (T.conjGal_mul_left h₁ h₂ x.1) }

/-- Orbit space `(Gal(L/K) \ {1}) / Gal(L/E)` of cardinality `(p - 1) / d`. -/
def NonidOrbit (T : MetacyclicTower p d M K E L) : Type :=
  letI := incAlg T.eEL
  letI := T.instMulActionNonidGalKL
  MulAction.orbitRel.Quotient Gal(L/E) T.NonidGalKL

instance instFintypeNonidOrbit (T : MetacyclicTower p d M K E L) :
    Fintype T.NonidOrbit := by
  let := incAlg T.eEL
  let := T.instMulActionNonidGalKL
  have : IsGalois E L := T.galEL
  letI : Fintype T.NonidGalKL := T.instFintypeNonidGalKL
  unfold NonidOrbit
  infer_instance

/-- Canonical representative in `Gal(L/K)` of an `HSub`-conjugacy orbit `o : T.NonidOrbit`. -/
def orbitRep (T : MetacyclicTower p d M K E L) (o : T.NonidOrbit) :
    letI := incAlg T.eKL; Gal(L/K) :=
  letI := incAlg T.eEL
  letI := T.instMulActionNonidGalKL
  (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o).1

theorem orbitRep_ne_one (T : MetacyclicTower p d M K E L) (o : T.NonidOrbit) :
    T.orbitRep o ≠ 1 := by
  let := incAlg T.eEL
  let := T.instMulActionNonidGalKL
  exact (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o).2

/-- Exact free-orbit partition equivalence `T.NonidOrbit × Gal(L/E) ≃ T.NonidGalKL` sending
`(o, h)` to `T.conjGal h (T.orbitRep o)`. -/
def orbitProdEquiv (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eEL
    T.NonidOrbit × Gal(L/E) ≃ T.NonidGalKL := by
  letI := incAlg T.eEL
  letI := incAlg T.eKL
  letI := T.instMulActionNonidGalKL
  let f : T.NonidOrbit × Gal(L/E) → T.NonidGalKL := fun oh =>
    oh.2 • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) oh.1
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨o₁, h₁⟩ ⟨o₂, h₂⟩ hEq
    change h₁ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁ =
      h₂ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₂ at hEq
    have hq : (Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL)
        (h₁ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁)) =
      Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL)
        (h₂ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₂) :=
      congrArg (Quotient.mk _) hEq
    have ho₁ : (Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL)
        (h₁ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁)) = o₁ := by
      have hm : MulAction.orbitRel Gal(L/E) T.NonidGalKL
          (h₁ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁)
          (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁) := ⟨h₁, rfl⟩
      exact (Quotient.sound hm).trans (Quotient.out_eq o₁)
    have ho₂ : (Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL)
        (h₂ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₂)) = o₂ := by
      have hm : MulAction.orbitRel Gal(L/E) T.NonidGalKL
          (h₂ • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₂)
          (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₂) := ⟨h₂, rfl⟩
      exact (Quotient.sound hm).trans (Quotient.out_eq o₂)
    have ho : o₁ = o₂ := ho₁.symm.trans (hq.trans ho₂)
    subst ho
    have hfix_smul :
        (h₂⁻¹ * h₁) • Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁ =
          Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o₁ := by
      rw [mul_smul, hEq, inv_smul_smul]
    have hfix : T.conjGal (h₂⁻¹ * h₁) (T.orbitRep o₁) = T.orbitRep o₁ :=
      congrArg Subtype.val hfix_smul
    have hmul1 : h₂⁻¹ * h₁ = 1 := T.conjGal_fixed_eq_one (T.orbitRep_ne_one o₁) hfix
    exact Prod.ext rfl (inv_mul_eq_one.mp hmul1).symm
  · intro x
    let o : T.NonidOrbit := Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL) x
    have hrel : MulAction.orbitRel Gal(L/E) T.NonidGalKL x
        (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o) :=
      Quotient.exact (Quotient.out_eq o).symm
    rcases hrel with ⟨h, hh⟩
    exact ⟨(o, h), hh⟩

/-! ## Part II: Mackey Coboundary Hecke Characters on `L` -/

/-- Mackey coboundary character `(χ ∘ N_{L/E})^{σ - 1} : CFT.Hecke L` for `σ : Gal(L/K)`. -/
def coboundaryHecke (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (σ : letI := incAlg T.eKL; Gal(L/K)) : CFT.Hecke L :=
  letI := incAlg T.eKL
  let ψL := χ.baseChange (inc T.eEL)
  (ψL.baseChange σ.toRingHom) * ψL⁻¹

/-- If `(χ ∘ N_{L/E})^{σ₀} ≠ χ ∘ N_{L/E}` for some `σ₀ : Gal(L/K)`, then for **every** non-identity
`σ : Gal(L/K)` (`σ ≠ 1`), `T.coboundaryHecke χ σ ≠ 1`. -/
theorem coboundaryHecke_ne_one (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    {σ : letI := incAlg T.eKL; Gal(L/K)} (hσ : σ ≠ 1) :
    T.coboundaryHecke χ σ ≠ 1 := by
  let := incAlg T.eKL
  have : IsGalois K L := T.galKL
  intro hEq
  have hfix₁ : (χ.baseChange (inc T.eEL)).baseChange σ.toRingHom = χ.baseChange (inc T.eEL) :=
    mul_inv_eq_one.mp hEq
  have hpow : ∀ n : ℕ,
      (χ.baseChange (inc T.eEL)).baseChange ((σ ^ n).toRingHom) = χ.baseChange (inc T.eEL) := by
    intro n
    induction n with
    | zero =>
      have hid : ((1 : Gal(L/K)).toRingHom) = RingHom.id L := RingHom.ext fun _ => rfl
      rw [pow_zero, hid, CFT.Hecke.baseChange_id]
    | succ n ih =>
      have hmul_hom : ((σ ^ (n + 1)).toRingHom) = ((σ ^ n).toRingHom).comp (σ.toRingHom) := by
        rw [pow_succ]
        rfl
      rw [hmul_hom, CFT.Hecke.baseChange_comp (ψ := χ.baseChange (inc T.eEL)), hfix₁, ih]
  have hcard_KL : Nat.card Gal(L/K) = p := by
    rw [IsGalois.card_aut_eq_finrank K L, T.finrank_KL]
  obtain ⟨m, rfl⟩ := exists_nat_pow_eq_of_prime_card T.hp_prime hcard_KL hσ (τ := σ₀)
  exact hχ_nontriv (hpow m)

end MetacyclicTower

/-! ## Part III: Saturated Bad-Place Sets & Exact Mackey Artin Character Factorization on `GK M` -/

/-- Saturated finite-place set above a finite set of rational primes `S_bad : Finset Nat.Primes`. -/
def saturatedPlaces
    (X : Type*) [Field X] [NumberField X] (S_bad : Finset Nat.Primes) :
    Finset (FinPlace X) :=
  S_bad.biUnion fun q => pPlaces X (q : ℕ)

@[simp] theorem mem_saturatedPlaces
    {X : Type*} [Field X] [NumberField X] {S_bad : Finset Nat.Primes} {v : FinPlace X} :
    v ∈ saturatedPlaces X S_bad ↔ v.resPrime ∈ S_bad := by
  unfold saturatedPlaces
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hv⟩
    have heq : v.resPrime = q := Subtype.ext (mem_pPlaces.mp hv)
    rwa [heq]
  · intro hv
    exact ⟨v.resPrime, hv, mem_pPlaces.mpr rfl⟩

theorem overPlaces_saturatedPlaces
    {X Y : IntermediateField ℚ ℂ} [NumberField X] [NumberField Y]
    (eXY : X ≤ Y) (S_bad : Finset Nat.Primes) :
    overPlaces (inc eXY) (saturatedPlaces X S_bad) = saturatedPlaces Y S_bad := by
  ext w
  rw [mem_overPlaces, mem_saturatedPlaces, mem_saturatedPlaces]
  rw [FinPlace.resPrime_comap (inc eXY) w]

/-- Finite-sum version of `Artin.character_prod_ind`. -/
private lemma character_finsetSum_ind {X Y : IntermediateField ℚ ℂ}
    [NumberField X] [NumberField Y] (eXY : X ≤ Y)
    {ι : Type} (s : Finset ι) (f : ι → Artin qbar (GK Y)) :
    ∃ B : Artin qbar (GK X),
      B.character = ∑ i ∈ s, ((f i).ind eXY).character ∧
        (∀ [Thesis.LTheory.{0}] (S : Finset (FinPlace X)) (g : ι → ℂ → ℂ),
          (∀ i ∈ s, (f i).IsComplexL (overPlaces (inc eXY) S) (g i)) →
          ∀ z : ℂ, 1 < z.re →
            HasProd (Artin.Euler.factors B S z) (∏ i ∈ s, g i z)) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Artin.null qbar (GK X), ?_, ?_⟩
    · simp
    · intro _ S g _ z _
      rw [Finset.prod_empty]
      exact (Artin.IsComplexL.null S).hasProd (by assumption)
  | @insert a s ha ih =>
    rcases ih with ⟨B₀, hchar₀, hprod₀⟩
    refine ⟨((f a).ind eXY).prod B₀, ?_, ?_⟩
    · rw [Artin.character_prod, Finset.sum_insert ha, hchar₀]
    · intro _ S g hg z hz
      rw [Finset.prod_insert ha]
      have ha_ind : ((f a).ind eXY).IsComplexL S (g a) :=
        Artin.IsComplexL.ind (f a) eXY (hg a (Finset.mem_insert_self a s))
      exact Artin.Euler.hasProd_prod (ha_ind.hasProd hz)
        (hprod₀ S g (fun i hi => hg i (Finset.mem_insert_of_mem hi)) z hz)

/-- Invariance of an induced Artin character `((θ.galois.toArtin).ind eML).character` on `GK M`
under `Gal(L/M)`-conjugation of `θ : CFT.Hecke L`. -/
theorem character_ind_hecke_baseChange_gal [Thesis.LTheory.{0}] [CFT.Full]
    {M L : IntermediateField ℚ ℂ} [NumberField M] [NumberField L]
    (eML : M ≤ L) [hgal : letI := incAlg eML; IsGalois M L]
    (θ : CFT.Hecke L) (τ : letI := incAlg eML; Gal(L/M)) :
    (((θ.baseChange (letI := incAlg eML; τ.toRingHom)).galois.toArtin).ind eML).character =
      ((θ.galois.toArtin).ind eML).character := by
  let := incAlg eML
  have : (GKrel M L).Normal := (normal_GKrel_iff eML).mpr hgal
  obtain ⟨gτ, hgτ⟩ := restrictRel_surjective eML τ
  have hlift : GalLift (gτ : GQ) τ.toRingHom := by
    have hr := GalLift.restrictRel eML gτ
    rwa [hgτ] at hr
  have hmatch : CFT.Match ((θ.galois).comp hlift.pull.toMonoidHom hlift.pull.continuous)
      (θ.baseChange τ.toRingHom) :=
    (CFT.Hecke.match_galois θ).pull hlift
  have hgal_eq : (θ.baseChange τ.toRingHom).galois =
      (θ.galois).comp hlift.pull.toMonoidHom hlift.pull.continuous :=
    (CFT.Hecke.match_galois (θ.baseChange τ.toRingHom)).unique_left hmatch
  rw [hgal_eq, Artin.character_eq_iff]
  intro irr
  rw [Artin.mult, Artin.mult, Artin.pair_ind_right, Artin.pair_ind_right]
  have hlift_inv : GalLift ((gτ⁻¹ : GK M) : GQ) τ.symm.toRingHom := by
    have hr := GalLift.restrictRel eML gτ⁻¹
    rw [map_inv, hgτ] at hr
    exact hr
  have hsurj : Function.Surjective hlift.pull.toMonoidHom := by
    intro z
    refine ⟨hlift_inv.pull z, ?_⟩
    apply Subtype.ext
    change ((hlift.pull (hlift_inv.pull z) : GK L) : GQ) = (z : GQ)
    rw [GalLift.coe_pull, GalLift.coe_pull]
    change (gτ : GQ)⁻¹ * ((gτ : GQ) * (z : GQ) * (gτ : GQ)⁻¹) * (gτ : GQ) = (z : GQ)
    group
  have hchar_eq :
      (((irr.rep.res eML).comp hlift_inv.pull.toMonoidHom hlift_inv.pull.continuous).comp
        hlift.pull.toMonoidHom hlift.pull.continuous).character = (irr.rep.res eML).character := by
    funext z
    simp only [Artin.character_comp, Artin.character_res]
    apply congrArg irr.rep.character
    apply Subtype.ext
    change ((hlift_inv.pull (hlift.pull z) : GK L) : GQ) = (z : GQ)
    rw [GalLift.coe_pull, GalLift.coe_pull]
    change (gτ : GQ) * ((gτ : GQ)⁻¹ * (z : GQ) * (gτ : GQ)) * (gτ : GQ)⁻¹ = (z : GQ)
    group
  rw [← Artin.pair_congr_left _ hchar_eq, CFT.Char.toArtin_comp,
    Artin.pair_comp _ _ hlift.pull.toMonoidHom hlift.pull.continuous hsurj]
  apply Artin.pair_congr_left
  funext z
  change irr.rep.character (inclusion_GK eML (hlift_inv.pull z)) =
    irr.rep.character (inclusion_GK eML z)
  have hz_eq : inclusion_GK eML (hlift_inv.pull z) = gτ * inclusion_GK eML z * gτ⁻¹ := by
    apply Subtype.ext
    change ((hlift_inv.pull z : GK L) : GQ) = ((gτ * inclusion_GK eML z * gτ⁻¹ : GK M) : GQ)
    rw [GalLift.coe_pull]
    rfl
  rw [hz_eq, irr.rep.character_conj]

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

theorem baseChange_galEL (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (h : letI := incAlg T.eEL; Gal(L/E)) :
    (χ.baseChange (inc T.eEL)).baseChange (letI := incAlg T.eEL; h.toRingHom) =
      χ.baseChange (inc T.eEL) := by
  let := incAlg T.eEL
  rw [← CFT.Hecke.baseChange_comp]
  have hcomp : h.toRingHom.comp (inc T.eEL) = inc T.eEL :=
    RingHom.ext fun x => h.commutes x
  rw [hcomp]

theorem coboundaryHecke_conjGal (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (h : letI := incAlg T.eEL; Gal(L/E))
    (σ : letI := incAlg T.eKL; Gal(L/K)) :
    T.coboundaryHecke χ (T.conjGal h σ) =
      (T.coboundaryHecke χ σ).baseChange (letI := incAlg T.eEL; h.toRingHom) := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  let ψL := χ.baseChange (inc T.eEL)
  have hhom : (T.conjGal h σ).toRingHom =
      h.toRingHom.comp (σ.toRingHom.comp h.symm.toRingHom) := by
    have hgal := T.galSubgroupHom_conjGal h σ
    apply RingHom.ext
    intro x
    have hx := AlgEquiv.congr_fun hgal x
    exact hx
  change (ψL.baseChange (T.conjGal h σ).toRingHom) * ψL⁻¹ =
    CFT.Hecke.baseChangeHom h.toRingHom ((ψL.baseChange σ.toRingHom) * ψL⁻¹)
  rw [map_mul, map_inv]
  change (ψL.baseChange (T.conjGal h σ).toRingHom) * ψL⁻¹ =
    ((ψL.baseChange σ.toRingHom).baseChange h.toRingHom) * (ψL.baseChange h.toRingHom)⁻¹
  rw [hhom, CFT.Hecke.baseChange_comp, CFT.Hecke.baseChange_comp,
    show h.symm.toRingHom = (h⁻¹ : Gal(L/E)).toRingHom from rfl,
    T.baseChange_galEL χ h⁻¹, T.baseChange_galEL χ h]

theorem coboundaryHecke_inv_baseChange (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (σ : letI := incAlg T.eKL; Gal(L/K)) :
    ((T.coboundaryHecke χ σ)⁻¹).baseChange (letI := incAlg T.eKL; (σ⁻¹).toRingHom) =
      T.coboundaryHecke χ (σ⁻¹) := by
  let := incAlg T.eKL
  let ψL := χ.baseChange (inc T.eEL)
  change CFT.Hecke.baseChangeHom (σ⁻¹).toRingHom (((ψL.baseChange σ.toRingHom) * ψL⁻¹)⁻¹) =
    (ψL.baseChange (σ⁻¹).toRingHom) * ψL⁻¹
  have hinv_mul : ((ψL.baseChange σ.toRingHom) * ψL⁻¹)⁻¹ =
      ψL * (ψL.baseChange σ.toRingHom)⁻¹ := by group
  rw [hinv_mul, map_mul, map_inv]
  change (ψL.baseChange (σ⁻¹).toRingHom) *
      ((ψL.baseChange σ.toRingHom).baseChange (σ⁻¹).toRingHom)⁻¹ =
    (ψL.baseChange (σ⁻¹).toRingHom) * ψL⁻¹
  rw [← CFT.Hecke.baseChange_comp (ψ := ψL)]
  have hid : ((σ⁻¹).toRingHom).comp σ.toRingHom = RingHom.id L := by
    apply RingHom.ext
    intro x
    exact σ.symm_apply_apply x
  rw [hid, CFT.Hecke.baseChange_id]

/-- Inversion involution on `T.NonidOrbit` induced by `σ ↦ σ⁻¹` on `Gal(L/K) \ {1}`. -/
def invOrbitEquiv (T : MetacyclicTower p d M K E L) :
    T.NonidOrbit ≃ T.NonidOrbit := by
  letI := incAlg T.eEL
  letI := incAlg T.eKL
  letI := T.instMulActionNonidGalKL
  let invX : T.NonidGalKL → T.NonidGalKL := fun x =>
    ⟨x.1⁻¹, inv_ne_one.mpr x.2⟩
  have hsmul : ∀ (h : Gal(L/E)) (x : T.NonidGalKL), invX (h • x) = h • invX x := by
    intro h x
    apply Subtype.ext
    change (T.conjGal h x.1)⁻¹ = T.conjGal h (x.1⁻¹)
    apply mul_left_cancel (a := T.conjGal h x.1)
    rw [mul_inv_cancel, ← T.conjGal_mul_right, mul_inv_cancel, T.conjGal_one_right]
  let f : T.NonidOrbit → T.NonidOrbit :=
    Quotient.map' invX fun a b ⟨h, hh⟩ => ⟨h, by
      change h • b = a at hh
      change h • invX b = invX a
      rw [← hsmul, hh]⟩
  refine
    { toFun := f
      invFun := f
      left_inv := fun o => Quotient.inductionOn' o fun x =>
        congrArg (Quotient.mk' (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL))
          (Subtype.ext (inv_inv x.1))
      right_inv := fun o => Quotient.inductionOn' o fun x =>
        congrArg (Quotient.mk' (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL))
          (Subtype.ext (inv_inv x.1)) }

theorem character_ind_invOrbit (T : MetacyclicTower p d M K E L)
    [Thesis.LTheory.{0}] [CFT.Full]
    (χ : CFT.Hecke E) (o : T.NonidOrbit) :
    ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eML).character =
      (((T.coboundaryHecke χ (T.orbitRep (T.invOrbitEquiv o))).galois.toArtin).ind
        T.eML).character := by
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  have := T.galML
  let := T.instMulActionNonidGalKL
  let x : T.NonidGalKL :=
    Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) o
  let invX : T.NonidGalKL := ⟨x.1⁻¹, inv_ne_one.mpr x.2⟩
  have hmk : Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL) invX = T.invOrbitEquiv o := by
    have hout : o = Quotient.mk (MulAction.orbitRel Gal(L/E) T.NonidGalKL) x :=
      (Quotient.out_eq o).symm
    conv_rhs => rw [hout]
    rfl
  have hrel : MulAction.orbitRel Gal(L/E) T.NonidGalKL
      (Quotient.out (s := MulAction.orbitRel Gal(L/E) T.NonidGalKL) (T.invOrbitEquiv o)) invX :=
    Quotient.exact ((Quotient.out_eq (T.invOrbitEquiv o)).trans hmk.symm)
  rcases hrel with ⟨h, hh⟩
  have hrep : T.conjGal h (T.orbitRep o)⁻¹ = T.orbitRep (T.invOrbitEquiv o) :=
    congrArg Subtype.val hh
  have hstep1 :
      ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eML).character =
        (((T.coboundaryHecke χ (T.orbitRep o)⁻¹).galois.toArtin).ind T.eML).character := by
    rw [← T.coboundaryHecke_inv_baseChange χ (T.orbitRep o)]
    have hhom : ((T.orbitRep o)⁻¹ : Gal(L/K)).toRingHom =
        (galSubgroupHom T.eMK T.eKL (T.orbitRep o)⁻¹).toRingHom := rfl
    rw [hhom]
    exact (character_ind_hecke_baseChange_gal T.eML ((T.coboundaryHecke χ (T.orbitRep o))⁻¹)
      (galSubgroupHom T.eMK T.eKL (T.orbitRep o)⁻¹)).symm
  have hstep2 :
      (((T.coboundaryHecke χ (T.orbitRep (T.invOrbitEquiv o))).galois.toArtin).ind
          T.eML).character =
        (((T.coboundaryHecke χ (T.orbitRep o)⁻¹).galois.toArtin).ind T.eML).character := by
    rw [← hrep, T.coboundaryHecke_conjGal]
    have hhom : (h : Gal(L/E)).toRingHom =
        (galSubgroupHom T.eME T.eEL h).toRingHom := rfl
    rw [hhom]
    exact character_ind_hecke_baseChange_gal T.eML (T.coboundaryHecke χ (T.orbitRep o)⁻¹)
      (galSubgroupHom T.eME T.eEL h)
  exact hstep1.trans hstep2.symm

/-- **Exact Mackey Artin Character Decomposition on `GK M`**:
For `T : MetacyclicTower p d M K E L` and `χ : CFT.Hecke E`, the endomorphism Artin
representation `A_art ⊗ A_art^∨` of `A_art = (χ.galois.toArtin).ind T.eME` on `GK M` has character
equal to `Ind_{GK E}^{GK M}(1) + ∑_{o : T.NonidOrbit} Ind_{GK L}^{GK M}((T.coboundaryHecke χ (T.orbitRep o)).galois)`. -/
theorem mackey_artin_character_eq (T : MetacyclicTower p d M K E L)
    [Thesis.LTheory.{0}] [CFT.Full]
    (χ : CFT.Hecke E) :
    let A_art : Artin qbar (GK M) := (χ.galois.toArtin).ind T.eME
    letI := T.instFintypeNonidOrbit
    (A_art.tensor A_art.dual).character =
      (((1 : CFT.GalChar E).toArtin).ind T.eME).character +
        ∑ o : T.NonidOrbit,
          (((T.coboundaryHecke χ (T.orbitRep o)).galois.toArtin).ind T.eML).character := by
  intro A_art
  let := incAlg T.eML
  let := incAlg T.eEL
  let := incAlg T.eKL
  have hgalML : IsGalois M L := T.galML
  have hgalEL : IsGalois E L := T.galEL
  have hgalKL : IsGalois K L := T.galKL
  have : (GKrel M L).Normal := (normal_GKrel_iff T.eML).mpr hgalML
  have : (GKrel E L).Normal := (normal_GKrel_iff T.eEL).mpr hgalEL
  let : Fintype T.NonidGalKL := T.instFintypeNonidGalKL
  let : Fintype T.NonidOrbit := T.instFintypeNonidOrbit
  let α : CFT.GalChar E := χ.galois
  let ψL : CFT.Hecke L := χ.baseChange (inc T.eEL)
  have hrange_eME : ∀ g : GK M,
      g ∈ (inclusion_GK T.eME).range ↔ restrictRel T.eML g ∈ T.HSub := by
    intro g
    unfold HSub
    rw [range_inclusion_GK, mem_GKrel, mem_GK_iff_alg, mem_range_galSubgroupHom_iff]
    refine forall_congr' fun x => ?_
    have hinc : inclAlg E x = inclAlg L (inc T.eEL x) := rfl
    rw [hinc, ← inclAlg_restrictRel T.eML g (inc T.eEL x), (inclAlg L).injective.eq_iff]
  have hres_eME : ∀ y : GK E,
      restrictRel T.eML (inclusion_GK T.eME y) =
        galSubgroupHom T.eME T.eEL (restrictRel T.eEL y) := by
    intro y
    apply AlgEquiv.ext
    intro x
    apply (inclAlg L).injective
    rw [inclAlg_restrictRel T.eML]
    change (y : GQ) (inclAlg L x) = inclAlg L (restrictRel T.eEL y x)
    exact (inclAlg_restrictRel T.eEL y x).symm
  let liftN : Gal(L/K) → GK M := fun σ =>
    if σ = 1 then 1 else (restrictRel_surjective T.eML (galSubgroupHom T.eMK T.eKL σ)).choose
  have hliftN_one : liftN 1 = 1 := ite_eq_left rfl
  have hliftN_spec : ∀ σ : Gal(L/K),
      restrictRel T.eML (liftN σ) = galSubgroupHom T.eMK T.eKL σ := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ; rw [hliftN_one, map_one, map_one]
    · dsimp [liftN]; rw [ite_eq_right hσ]
      exact (restrictRel_surjective T.eML (galSubgroupHom T.eMK T.eKL σ)).choose_spec
  have hbij_liftN :
      Function.Bijective (fun σ : Gal(L/K) => (liftN σ : GK M ⧸ (inclusion_GK T.eME).range)) := by
    refine ⟨?_, ?_⟩
    · intro σ₁ σ₂ hEq
      have hmem : (liftN σ₁)⁻¹ * liftN σ₂ ∈ (inclusion_GK T.eME).range :=
        QuotientGroup.eq.mp hEq
      have hH : restrictRel T.eML ((liftN σ₁)⁻¹ * liftN σ₂) ∈ T.HSub :=
        (hrange_eME _).mp hmem
      have hN : restrictRel T.eML ((liftN σ₁)⁻¹ * liftN σ₂) =
          galSubgroupHom T.eMK T.eKL (σ₁⁻¹ * σ₂) := by
        rw [map_mul, map_inv, hliftN_spec, hliftN_spec, ← map_inv, ← map_mul]
      rw [hN] at hH
      have hbot : galSubgroupHom T.eMK T.eKL (σ₁⁻¹ * σ₂) ∈ T.NSub ⊓ T.HSub :=
        ⟨⟨σ₁⁻¹ * σ₂, rfl⟩, hH⟩
      rw [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hbot
      have h1 : σ₁⁻¹ * σ₂ = 1 :=
        galSubgroupHom_injective T.eMK T.eKL (hbot.trans (map_one _).symm)
      exact (inv_mul_eq_one.mp h1)
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨⟨n_sub, h_sub⟩, hnh⟩ := T.mul_NSub_HSub_bijective.2 (restrictRel T.eML g)
      rcases n_sub.2 with ⟨σ, hσ_eq⟩
      refine ⟨σ, QuotientGroup.eq.mpr ((hrange_eME _).mpr ?_)⟩
      rw [map_mul, map_inv, hliftN_spec, hσ_eq, ← hnh]
      change n_sub.1⁻¹ * (n_sub.1 * h_sub.1) ∈ T.HSub
      rw [inv_mul_cancel_left]
      exact h_sub.2
  let liftH : Gal(L/E) → GK E := fun h => (restrictRel_surjective T.eEL h).choose
  have hliftH_spec : ∀ h : Gal(L/E), restrictRel T.eEL (liftH h) = h := fun h =>
    (restrictRel_surjective T.eEL h).choose_spec
  have hbij_liftH :
      Function.Bijective (fun h : Gal(L/E) => (liftH h : GK E ⧸ (inclusion_GK T.eEL).range)) := by
    refine ⟨?_, ?_⟩
    · intro h₁ h₂ hEq
      have hmem : (liftH h₁)⁻¹ * liftH h₂ ∈ (inclusion_GK T.eEL).range :=
        QuotientGroup.eq.mp hEq
      rw [range_inclusion_GK, ← ker_restrictRel T.eEL, MonoidHom.mem_ker, map_mul, map_inv,
        hliftH_spec, hliftH_spec] at hmem
      exact inv_mul_eq_one.mp hmem
    · intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      let h := restrictRel T.eEL y
      refine ⟨h, QuotientGroup.eq.mpr ?_⟩
      rw [range_inclusion_GK, ← ker_restrictRel T.eEL, MonoidHom.mem_ker, map_mul, map_inv,
        hliftH_spec]
      exact inv_mul_cancel h
  have hψL_gal : α.baseChange T.eEL = ψL.galois :=
    ((CFT.Hecke.match_galois ψL).unique_left ((CFT.Hecke.match_galois χ).baseChange T.eEL)).symm
  have hinner :
      ((α.toArtin).tensor (A_art.dual.res T.eME)).character =
        (1 : CFT.GalChar E).toArtin.character +
          ∑ o : T.NonidOrbit,
            ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eEL).character := by
    funext y
    rw [Artin.character_tensor, Pi.mul_apply, CFT.Char.toArtin_character, Artin.character_res,
      Artin.character_dual]
    have hcoind :=
      Artin.character_coind_of_reps α.toArtin (inclusion_GK T.eME)
        (isOpenMap_inclusion_GK T.eME) (injective_inclusion_GK T.eME) liftN hbij_liftN
        ((inclusion_GK T.eME y)⁻¹)
    change α y * ((α.toArtin).coind (inclusion_GK T.eME) (isOpenMap_inclusion_GK T.eME)).character
      ((inclusion_GK T.eME y)⁻¹) = _
    rw [hcoind, CFT.Char.toArtin_character, Finset.mul_sum]
    have hsplit_gal :
        (∑ σ : Gal(L/K),
            α y * Function.extend (inclusion_GK T.eME) (⇑α) 0
              ((liftN σ)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN σ)) =
          α y * Function.extend (inclusion_GK T.eME) (⇑α) 0
              ((liftN 1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN 1) +
            ∑ x : T.NonidGalKL,
              α y * Function.extend (inclusion_GK T.eME) (⇑α) 0
                ((liftN x.1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN x.1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/K)))]
      congr 1
      symm
      refine Finset.sum_bij (fun (x : T.NonidGalKL) _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro σ hσ
        exact ⟨⟨σ, (Finset.mem_erase.mp hσ).1⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hsplit_gal]
    have hterm_one :
        α y * Function.extend (inclusion_GK T.eME) (⇑α) 0
            ((liftN 1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN 1) =
          (1 : CFT.GalChar E).toArtin.character y := by
      rw [hliftN_one, inv_one, one_mul, mul_one, ← map_inv,
        (injective_inclusion_GK T.eME).extend_apply, ← map_mul, mul_inv_cancel, map_one,
        CFT.Char.toArtin_character]
      rfl
    have hterm_nonid : ∀ x : T.NonidGalKL,
        α y * Function.extend (inclusion_GK T.eME) (⇑α) 0
            ((liftN x.1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN x.1) =
          Function.extend (inclusion_GK T.eEL) (⇑(((T.coboundaryHecke χ x.1)⁻¹).galois)) 0 y := by
      intro x
      by_cases hy : y ∈ (inclusion_GK T.eEL).range
      · rcases hy with ⟨z, rfl⟩
        have hlift_x : GalLift ((liftN x.1 : GK M) : GQ) x.1.toRingHom := by
          have hr := GalLift.restrictRel T.eML (liftN x.1)
          rw [hliftN_spec x.1] at hr
          exact hr
        have hconj_eq :
            (liftN x.1)⁻¹ * (inclusion_GK T.eME (inclusion_GK T.eEL z))⁻¹ * liftN x.1 =
              inclusion_GK T.eME (inclusion_GK T.eEL (hlift_x.pull (z⁻¹))) := by
          apply Subtype.ext
          change ((liftN x.1 : GK M) : GQ)⁻¹ * (z : GQ)⁻¹ * ((liftN x.1 : GK M) : GQ) =
            ((hlift_x.pull (z⁻¹) : GK L) : GQ)
          rw [GalLift.coe_pull]
          rfl
        rw [hconj_eq, (injective_inclusion_GK T.eME).extend_apply,
          (injective_inclusion_GK T.eEL).extend_apply]
        have hα1 : α (inclusion_GK T.eEL z) = ψL.galois z := by
          rw [← hψL_gal]; rfl
        have hα2 : α (inclusion_GK T.eEL (hlift_x.pull (z⁻¹))) =
            (ψL.baseChange x.1.toRingHom).galois (z⁻¹) := by
          have hm : CFT.Match
              ((ψL.galois).comp hlift_x.pull.toMonoidHom hlift_x.pull.continuous)
              (ψL.baseChange x.1.toRingHom) :=
            (CFT.Hecke.match_galois ψL).pull hlift_x
          have hgeq : (ψL.baseChange x.1.toRingHom).galois =
              (ψL.galois).comp hlift_x.pull.toMonoidHom hlift_x.pull.continuous :=
            (CFT.Hecke.match_galois _).unique_left hm
          rw [hgeq]
          change α (inclusion_GK T.eEL (hlift_x.pull (z⁻¹))) = ψL.galois (hlift_x.pull (z⁻¹))
          rw [← hψL_gal]; rfl
        have hcob_match :
            ((T.coboundaryHecke χ x.1)⁻¹).galois =
              ψL.galois * ((ψL.baseChange x.1.toRingHom).galois)⁻¹ := by
          have hinv_eq : (T.coboundaryHecke χ x.1)⁻¹ =
              ψL * (ψL.baseChange x.1.toRingHom)⁻¹ := by
            change ((ψL.baseChange x.1.toRingHom) * ψL⁻¹)⁻¹ =
              ψL * (ψL.baseChange x.1.toRingHom)⁻¹
            group
          rw [hinv_eq]
          have hm : CFT.Match
              (ψL.galois * ((ψL.baseChange x.1.toRingHom).galois)⁻¹)
              (ψL * (ψL.baseChange x.1.toRingHom)⁻¹) :=
            (CFT.Hecke.match_galois ψL).mul (CFT.Hecke.match_galois _).inv
          exact (CFT.Hecke.match_galois _).unique_left hm
        rw [hα1, hα2, hcob_match, map_inv]
        rfl
      · have hnot_eME :
            (liftN x.1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN x.1 ∉
              (inclusion_GK T.eME).range := by
          intro hmem
          apply hy
          have hH_conj :
              restrictRel T.eML ((liftN x.1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN x.1) ∈ T.HSub :=
            (hrange_eME _).mp hmem
          let s : Gal(L/M) := galSubgroupHom T.eMK T.eKL x.1
          let gy : Gal(L/M) := restrictRel T.eML (inclusion_GK T.eME y)
          have hgy_H : gy ∈ T.HSub := by
            dsimp [gy]; rw [hres_eME y]; exact ⟨restrictRel T.eEL y, rfl⟩
          have hs_not_H : s ∉ T.HSub := by
            intro hsH
            have hbot : s ∈ T.NSub ⊓ T.HSub := ⟨⟨x.1, rfl⟩, hsH⟩
            rw [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hbot
            exact x.2 (galSubgroupHom_injective T.eMK T.eKL (hbot.trans (map_one _).symm))
          have hconj_val :
              restrictRel T.eML ((liftN x.1)⁻¹ * (inclusion_GK T.eME y)⁻¹ * liftN x.1) =
                s⁻¹ * gy⁻¹ * s := by
            rw [map_mul, map_mul, map_inv, map_inv, hliftN_spec]
          rw [hconj_val] at hH_conj
          have hgy_inv_mem : gy⁻¹ ∈ T.HSub ⊓ (T.HSub.map (MulAut.conj s).toMonoidHom) := by
            refine ⟨T.HSub.inv_mem hgy_H, ?_⟩
            exact ⟨s⁻¹ * gy⁻¹ * s, hH_conj, by
              change s * (s⁻¹ * gy⁻¹ * s) * s⁻¹ = gy⁻¹
              group⟩
          rw [T.HSub_inter_conj_eq_bot s hs_not_H, Subgroup.mem_bot] at hgy_inv_mem
          have hgy_one : gy = 1 := inv_eq_one.mp hgy_inv_mem
          dsimp [gy] at hgy_one
          rw [hres_eME y] at hgy_one
          have hrel_one : restrictRel T.eEL y = 1 :=
            galSubgroupHom_injective T.eME T.eEL (hgy_one.trans (map_one _).symm)
          have hy_ker : y ∈ (restrictRel T.eEL).ker := hrel_one
          rwa [ker_restrictRel T.eEL, ← range_inclusion_GK T.eEL] at hy_ker
        rw [Function.extend_apply' _ _ _ hnot_eME, Pi.zero_apply, mul_zero,
          Function.extend_apply' _ _ _ hy, Pi.zero_apply]
    simp_rw [hterm_one, hterm_nonid]
    rw [Pi.add_apply, Finset.sum_apply]
    congr 1
    rw [← T.orbitProdEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    let θ_o : CFT.Hecke L := (T.coboundaryHecke χ (T.orbitRep o))⁻¹
    have hcoind_EL :=
      Artin.character_coind_of_reps (θ_o.galois.toArtin) (inclusion_GK T.eEL)
        (isOpenMap_inclusion_GK T.eEL) (injective_inclusion_GK T.eEL) liftH hbij_liftH y
    change (∑ h : Gal(L/E),
        Function.extend (inclusion_GK T.eEL)
          (⇑(((T.coboundaryHecke χ (T.orbitProdEquiv (o, h)).1)⁻¹).galois)) 0 y) =
      ((θ_o.galois.toArtin).coind (inclusion_GK T.eEL) (isOpenMap_inclusion_GK T.eEL)).character y
    rw [hcoind_EL, CFT.Char.toArtin_character]
    refine Finset.sum_congr rfl fun h _ => ?_
    have horb_val : (T.orbitProdEquiv (o, h)).1 = T.conjGal h (T.orbitRep o) := rfl
    rw [horb_val, T.coboundaryHecke_conjGal]
    have hinv_bc :
        ((T.coboundaryHecke χ (T.orbitRep o)).baseChange h.toRingHom)⁻¹ =
          θ_o.baseChange h.toRingHom :=
      (map_inv (CFT.Hecke.baseChangeHom h.toRingHom) (T.coboundaryHecke χ (T.orbitRep o))).symm
    rw [hinv_bc]
    have hlift_h : GalLift ((liftH h : GK E) : GQ) h.toRingHom := by
      have hr := GalLift.restrictRel T.eEL (liftH h)
      rw [hliftH_spec h] at hr
      exact hr
    by_cases hy : y ∈ (inclusion_GK T.eEL).range
    · rcases hy with ⟨z, rfl⟩
      have hconj_E :
          (liftH h)⁻¹ * inclusion_GK T.eEL z * liftH h =
            inclusion_GK T.eEL (hlift_h.pull z) := by
        apply Subtype.ext
        change ((liftH h : GK E) : GQ)⁻¹ * (z : GQ) * ((liftH h : GK E) : GQ) =
          ((hlift_h.pull z : GK L) : GQ)
        rw [GalLift.coe_pull]
      rw [hconj_E, (injective_inclusion_GK T.eEL).extend_apply,
        (injective_inclusion_GK T.eEL).extend_apply]
      have hm : CFT.Match
          ((θ_o.galois).comp hlift_h.pull.toMonoidHom hlift_h.pull.continuous)
          (θ_o.baseChange h.toRingHom) :=
        (CFT.Hecke.match_galois θ_o).pull hlift_h
      have hgeq : (θ_o.baseChange h.toRingHom).galois =
          (θ_o.galois).comp hlift_h.pull.toMonoidHom hlift_h.pull.continuous :=
        (CFT.Hecke.match_galois _).unique_left hm
      rw [hgeq]
      rfl
    · have hnot_conj : (liftH h)⁻¹ * y * liftH h ∉ (inclusion_GK T.eEL).range := by
        intro hmem
        apply hy
        rw [range_inclusion_GK, ← ker_restrictRel T.eEL, MonoidHom.mem_ker] at hmem ⊢
        rw [map_mul, map_mul, map_inv, hliftH_spec] at hmem
        have h1 : h * (h⁻¹ * restrictRel T.eEL y * h) * h⁻¹ = h * 1 * h⁻¹ := by rw [hmem]
        have h2 : restrictRel T.eEL y = 1 := by
          calc restrictRel T.eEL y
              = h * (h⁻¹ * restrictRel T.eEL y * h) * h⁻¹ := by group
            _ = h * 1 * h⁻¹ := h1
            _ = 1 := by group
        exact h2
      rw [Function.extend_apply' _ _ _ hy, Function.extend_apply' _ _ _ hnot_conj]
      rfl
  obtain ⟨B_E, hB_E_char, _⟩ :=
    character_finsetSum_ind T.eEL (Finset.univ : Finset T.NonidOrbit)
      (fun o => ((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin)
  have hB_total :
      ((α.toArtin).tensor (A_art.dual.res T.eME)).character =
        (((1 : CFT.GalChar E).toArtin).prod B_E).character := by
    rw [Artin.character_prod, hB_E_char, hinner]
  have hind_M :=
    Artin.character_ind_congr T.eME hB_total
  rw [← Artin.character_tensor_ind (α.toArtin) A_art.dual T.eME, hind_M,
    Artin.character_prod_ind]
  congr 1
  have hBE_ind : (B_E.ind T.eME).character =
      ∑ o : T.NonidOrbit,
        (((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eEL).ind
          T.eME).character := by
    have hcongr_E : B_E.character =
        ∑ o ∈ (Finset.univ : Finset T.NonidOrbit),
          ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eEL).character :=
      hB_E_char
    rw [Artin.character_ind_eq, hcongr_E, map_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Artin.character_ind_eq]
  rw [hBE_ind]
  have htrans_sum :
      (∑ o : T.NonidOrbit,
          (((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eEL).ind
            T.eME).character) =
        ∑ o : T.NonidOrbit,
          ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eML).character := by
    refine Finset.sum_congr rfl fun o _ => ?_
    have heq_le : T.eME.trans T.eEL = T.eML := Subsingleton.elim _ _
    exact (Artin.character_ind_trans
      (((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin) T.eEL T.eME).trans
      (by rw [heq_le])
  rw [htrans_sum]
  calc (∑ o : T.NonidOrbit,
          ((((T.coboundaryHecke χ (T.orbitRep o))⁻¹).galois.toArtin).ind T.eML).character)
      = ∑ o : T.NonidOrbit,
          (((T.coboundaryHecke χ (T.orbitRep (T.invOrbitEquiv o))).galois.toArtin).ind
            T.eML).character :=
        Finset.sum_congr rfl fun o _ => T.character_ind_invOrbit χ o
    _ = ∑ o : T.NonidOrbit,
          (((T.coboundaryHecke χ (T.orbitRep o)).galois.toArtin).ind T.eML).character :=
        T.invOrbitEquiv.sum_comp fun o =>
          (((T.coboundaryHecke χ (T.orbitRep o)).galois.toArtin).ind T.eML).character

end MetacyclicTower

/-! ## Part IV: Global Artin Determinant Character & Unconditional Central-Character Pinning -/

section GlobalDeterminantPinning

attribute [local instance] Thesis.assemblyStepLTheory
  ExtendedRiemannHypothesis.classFieldTheory

/-- Continuous finite-order `qbar`-valued determinant character `g ↦ det (A.ρ g)` of any open-kernel
representation `A : Artin qbar G`. -/
def artinDetChar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Artin qbar G) : CFT.Char G where
  toMonoidHom := LinearMap.det.comp A.ρ
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.isOpen_ker.mem_nhds A.ρ.ker.one_mem] with g hg
    change LinearMap.det (A.ρ g) = 1
    rw [show A.ρ g = 1 from hg, map_one]

@[simp] theorem artinDetChar_apply {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Artin qbar G) (g : G) :
    artinDetChar A g = LinearMap.det (A.ρ g) := rfl

/-- Exact degree and top-degree determinant coefficient of any inverse Satake Euler polynomial
`∏_{α ∈ m} (1 - C α * X)`. -/
private lemma eulerProd_natDegree_and_top_coeff (m : Multiset ℂˣ) :
    ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).natDegree = m.card ∧
      ((m.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod).coeff m.card =
        (-1 : ℂ) ^ m.card * (m.map Units.val).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    let Q : Polynomial ℂ := (s.map fun β : ℂˣ => 1 - C (β : ℂ) * X).prod
    have hQ_deg : Q.natDegree = s.card := hdeg
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    change ((1 - C (α : ℂ) * X) * Q).natDegree = s.card + 1 ∧
      ((1 - C (α : ℂ) * X) * Q).coeff (s.card + 1) =
        (-1 : ℂ) ^ (s.card + 1) * ((α : ℂ) * (s.map Units.val).prod)
    have hsplit : (1 - C (α : ℂ) * X) * Q = Q - C (α : ℂ) * (Q * X) := by ring
    have htop : ((1 - C (α : ℂ) * X) * Q).coeff (s.card + 1) =
        (-1 : ℂ) ^ (s.card + 1) * ((α : ℂ) * (s.map Units.val).prod) := by
      have hQ_hi : Q.coeff (s.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        hQ_hi, hcoeff, pow_succ']
      ring
    have hprod_ne : (s.map Units.val).prod ≠ 0 := by
      intro h0
      have h0_mem : (0 : ℂ) ∈ s.map Units.val := Multiset.prod_eq_zero_iff.mp h0
      obtain ⟨β, _, hβ⟩ := Multiset.mem_map.mp h0_mem
      exact β.ne_zero hβ
    have htop_ne : ((1 - C (α : ℂ) * X) * Q).coeff (s.card + 1) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (mul_ne_zero α.ne_zero hprod_ne)
    refine ⟨?_, htop⟩
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ htop_ne
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
    rcases N with _ | k
    · omega
    · have hk : s.card < k := by omega
      have hQ1 : Q.coeff (k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ2 : Q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        hQ1, hQ2, mul_zero, sub_zero]

theorem satakeParameter_eulerPolynomial_natDegree {n : ℕ} (S : SatakeParameter n) :
    S.eulerPolynomial.natDegree = n := by
  have h := (eulerProd_natDegree_and_top_coeff S.eigenvalues).1
  rwa [S.card_eigenvalues] at h

theorem satakeParameter_eulerPolynomial_coeff_top {n : ℕ} (S : SatakeParameter n) :
    S.eulerPolynomial.coeff n = (-1 : ℂ) ^ n * (satakeDet S : ℂ) := by
  have h := (eulerProd_natDegree_and_top_coeff S.eigenvalues).2
  rw [S.card_eigenvalues] at h
  have hdet : (satakeDet S : ℂ) = (S.eigenvalues.map Units.val).prod := by
    unfold satakeDet
    exact map_multiset_prod (Units.coeHom ℂ) S.eigenvalues
  rwa [← hdet] at h

/-- Whenever `(A.localPoly v).natDegree = A.dim`, `A` is unramified at `v`
(`inertiaGroup v ≤ A.ρ.ker`), `A.localPoly v = (A.ρ (arithFrob v)).charpoly.reverse`, and
`artinDetChar A` is unramified at `v` with
`(A.localPoly v).coeff A.dim = (-1) ^ A.dim * (artinDetChar A).atPrime v`. -/
theorem inertiaGroup_le_ker_and_detChar_of_natDegree_localPoly_eq_dim
    {M : IntermediateField ℚ ℂ} [NumberField M]
    (A : Artin qbar (GK M)) (v : FinPlace M)
    (hdeg : (A.localPoly v).natDegree = A.dim) :
    inertiaGroup v ≤ A.ρ.ker ∧
      A.localPoly v = (A.ρ (arithFrob v)).charpoly.reverse ∧
      (artinDetChar A).IsUnramified v ∧
      (A.localPoly v).coeff A.dim = (-1 : qbar) ^ A.dim * (artinDetChar A).atPrime v := by
  have : Fact (Nat.Prime v.resPrime) := ⟨v.resPrime.2⟩
  let U := inertiaGroup v
  let g := arithFrob v
  have hg : g ∈ Subgroup.normalizer U :=
    decompAt_le_normalizer M _ (arithFrobAt_mem_decompAt M _)
  have hle1 : A.dim ≤ Module.finrank qbar (A.invariants U) := by
    rw [← hdeg, Artin.localPoly, Artin.eulerWith]
    exact (Polynomial.reverse_natDegree_le _).trans
      (LinearMap.charpoly_natDegree _).le
  have hle2 : Module.finrank qbar (A.invariants U) ≤ A.dim :=
    Submodule.finrank_le _
  have hfin_eq : Module.finrank qbar (A.invariants U) = Module.finrank qbar A.V :=
    le_antisymm hle2 hle1
  have htop : A.invariants U = ⊤ := Submodule.eq_top_of_finrank_eq hfin_eq
  have hker : U ≤ A.ρ.ker := (A.invariants_top_iff U).mp htop
  let eTop : ↥(A.invariants U) ≃ₗ[qbar] A.V := LinearEquiv.ofTop (A.invariants U) htop
  have hconj : eTop.conj (A.onInvariants U g hg) = A.ρ g := by
    ext x
    change ((A.onInvariants U g hg) (eTop.symm x)).val = A.ρ g x
    rfl
  have hcharpoly : (A.onInvariants U g hg).charpoly = (A.ρ g).charpoly := by
    rw [← hconj, eTop.charpoly_conj]
  have hlocal : A.localPoly v = (A.ρ g).charpoly.reverse := by
    rw [Artin.localPoly, Artin.eulerWith, hcharpoly]
  have hdet_unram : (artinDetChar A).IsUnramified v := by
    intro u hu
    change LinearMap.det (A.ρ u) = 1
    rw [show A.ρ u = 1 from hker hu, map_one]
  have hat : (artinDetChar A).atPrime v = LinearMap.det (A.ρ g) := by
    rw [CFT.Char.atPrime, ite_eq_left hdet_unram]
    rfl
  have hcoeff : (A.localPoly v).coeff A.dim = (-1 : qbar) ^ A.dim * (artinDetChar A).atPrime v := by
    rw [hlocal, hat]
    let Q := (A.ρ g).charpoly
    have hQ_deg : Q.natDegree = A.dim := LinearMap.charpoly_natDegree (A.ρ g)
    have hrev : Q.reverse.coeff A.dim = Q.coeff 0 := by
      rw [Polynomial.coeff_reverse, hQ_deg, Polynomial.revAt_le le_rfl, Nat.sub_self]
    rw [hrev, LinearMap.det_eq_sign_charpoly_coeff (A.ρ g)]
    change Q.coeff 0 = (-1 : qbar) ^ A.dim * ((-1 : qbar) ^ A.dim * Q.coeff 0)
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact ⟨hker, hlocal, hdet_unram, hcoeff⟩

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- At every good place `v : FinPlace M` unramified in `L / M` where `χ : CFT.Hecke E` is unramified
above `v`, mapping `(((χ.galois.toArtin).ind T.eME).localPoly v)` into `ℂ[X]` equals
`(T.targetSatake χ v hdegL hχ).eulerPolynomial`. -/
theorem map_localPoly_ind_eq_targetSatake_eulerPolynomial
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u) :
    Polynomial.map qbar.val.toRingHom (((χ.galois.toArtin).ind T.eME).localPoly v) =
      (T.targetSatake χ v hdegL hχ).eulerPolynomial := by
  unfold targetSatake
  rw [SatakeParameter.eulerPolynomial_cast, SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    Artin.localPoly_ind T.eME v, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Artin.localPoly_char, ← (CFT.Hecke.match_galois χ).euler_eq_atPrime u]
  simp [Polynomial.sub_comp, Polynomial.mul_comp]

/-- Global finite-order Hecke determinant character `det(Ind_{GK E}^{GK M}(χ.galois))` on `M`
corresponding via global Artin reciprocity (`CFT.Full`) to `T.targetSatake χ`. -/
def targetCentralChar (T : MetacyclicTower p d M K E L) (χ : CFT.Hecke E) :
    CFT.Hecke M :=
  CFT.GalChar.hecke (artinDetChar ((χ.galois.toArtin).ind T.eME))

/-- At every good place `v : FinPlace M` unramified in `L / M` where `χ` is unramified above `v`,
`T.targetCentralChar χ` is unramified at `v` and its local uniformizer value equals
`satakeDet (T.targetSatake χ v hdegL hχ)`. -/
theorem targetCentralChar_unramified_and_euler_eq_satakeDet
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u) :
    (T.targetCentralChar χ).Unramified v ∧
      ((T.targetCentralChar χ).euler v : ℂ) =
        (satakeDet (T.targetSatake χ v hdegL hχ) : ℂ) := by
  let A_art : Artin qbar (GK M) := (χ.galois.toArtin).ind T.eME
  have hdim : A_art.dim = p := by
    dsimp [A_art]
    rw [Artin.dim_ind (χ.galois.toArtin) T.eME, CFT.Char.toArtin_dim, mul_one, T.finrank_ME]
  have hmap := T.map_localPoly_ind_eq_targetSatake_eulerPolynomial χ v hdegL hχ
  have hdeg : (A_art.localPoly v).natDegree = A_art.dim := by
    have hinj : Function.Injective qbar.val.toRingHom := Subtype.val_injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinj (A_art.localPoly v), hmap,
      satakeParameter_eulerPolynomial_natDegree, hdim]
  obtain ⟨_, _, hdet_unram, hcoeff_qbar⟩ :=
    inertiaGroup_le_ker_and_detChar_of_natDegree_localPoly_eq_dim A_art v hdeg
  have hmatch : CFT.Match (artinDetChar A_art) (T.targetCentralChar χ) :=
    CFT.GalChar.match_hecke (artinDetChar A_art)
  refine ⟨(hmatch.isUnramified_iff v).mp hdet_unram, ?_⟩
  rw [hmatch.euler_eq_atPrime v]
  have hcoeff_C :
      ((-1 : ℂ) ^ p) * (((artinDetChar A_art).atPrime v : qbar) : ℂ) =
        ((-1 : ℂ) ^ p) * (satakeDet (T.targetSatake χ v hdegL hχ) : ℂ) := by
    have h1 := congrArg (fun z : qbar => (z : ℂ)) hcoeff_qbar
    rw [hdim] at h1
    have h2 : (((A_art.localPoly v).coeff p : qbar) : ℂ) =
        (Polynomial.map qbar.val.toRingHom (A_art.localPoly v)).coeff p :=
      (Polynomial.coeff_map qbar.val.toRingHom p).symm
    rw [h2, hmap, satakeParameter_eulerPolynomial_coeff_top] at h1
    simpa using h1.symm
  exact mul_left_cancel₀ (pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)) hcoeff_C

/-- Twisting a `SatakeParameter` by a base-change kernel character `η : heckeBaseChangeKer eMM'`
leaves its local base change along `eMM' : M ≤ M'` invariant. -/
theorem baseChange_twistHecke_of_mem_heckeBaseChangeKer
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (eMM' : M ≤ M') (v : FinPlace M)
    {v' : FinPlace M'} (hv' : v' ∈ Artin.above eMM' v)
    (η : heckeBaseChangeKer eMM') (hη : η.1.Unramified v)
    {n : ℕ} (B : SatakeParameter n) :
    (B.twistHecke η.1 v hη).baseChange (inc eMM') v' = B.baseChange (inc eMM') v' := by
  have hcom : v'.comap (inc eMM') = v := (Artin.mem_above eMM' v).mp hv'
  have hpow1_qbar : (η.1.euler v) ^ v'.relF (inc eMM') = 1 := by
    rw [← hη.euler_baseChange hcom, (mem_heckeBaseChangeKer eMM').mp η.2, CFT.Hecke.euler_one]
  let u : ℂˣ := Units.mk0 (η.1.euler v : ℂ) (by exact_mod_cast (η.1.euler_ne_zero.mpr hη))
  have hu_pow : u ^ v'.relF (inc eMM') = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    dsimp [u]
    exact_mod_cast hpow1_qbar
  apply Subtype.ext
  unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.twistHecke
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  change (u * α) ^ v'.relF (inc eMM') = α ^ v'.relF (inc eMM')
  rw [mul_pow, hu_pow, one_mul]

/-- **Unconditional Global Central-Character Twist Pinning Along Any Galois Step `M ≤ M' ≤ K`**:
Let `eMM' : M ≤ M'` (`M' ≤ K`) be a Galois step with `|Abelianization Gal(M'/M)| ∣ (p - 1)`.
Let `B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p` be any local Satake family on `M`
whose base change to `M'` agrees with `T.targetSatake χ` outside `S_bad` and whose determinant at
good places matches a global finite-order Hecke character `ω_B : CFT.Hecke M` (`(ω_B.euler v : ℂ) =
satakeDet (B v hv)`). Then:
1. `ω_B.baseChange (inc eMM') = (T.targetCentralChar χ).baseChange (inc eMM')` holds automatically,
2. There exists a **unique** character `η : heckeBaseChangeKer eMM'` with
   `ω_B * η.1 ^ p = T.targetCentralChar χ` (and `η.1 ^ p = η.1`),
3. Twisting `B v hv` by `η.1` preserves `(B_pin v hv).baseChange (inc eMM') v' =
   (T.targetSatake χ v _ _).baseChange (inc eMM') v'` AND satisfies
   `satakeDet (B_pin v hv) = satakeDet (T.targetSatake χ v _ _)` at **every** `v.resPrime ∉ S_bad`! -/
theorem existsUnique_centralChar_twist_pin
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    [letI := incAlg eMM'; IsGalois M M']
    (hdvd_ab : letI := incAlg eMM'; Nat.card (Abelianization Gal(M'/M)) ∣ (p - 1))
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v,
        (B v hv).baseChange (inc eMM') v' =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMM') v')
    (ω_B : CFT.Hecke M)
    (hω_B : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ω_B.Unramified v ∧ (ω_B.euler v : ℂ) = (satakeDet (B v hv) : ℂ)) :
    ω_B.baseChange (inc eMM') = (T.targetCentralChar χ).baseChange (inc eMM') ∧
      ∃! η : heckeBaseChangeKer eMM',
        ω_B * η.1 ^ p = T.targetCentralChar χ ∧
          ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
            ∃ hη_v : η.1.Unramified v,
              (∀ v' ∈ Artin.above eMM' v,
                ((B v hv).twistHecke η.1 v hη_v).baseChange (inc eMM') v' =
                  (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMM') v') ∧
              satakeDet ((B v hv).twistHecke η.1 v hη_v) =
                satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)) := by
  have hdet_pow : ∀ {n : ℕ} (S : SatakeParameter n) (f : ℕ),
      satakeDet (S.pow f) = (satakeDet S) ^ f := by
    intro n S f
    unfold satakeDet SatakeParameter.pow SatakeParameter.eigenvalues
    dsimp only
    induction S.1 using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [Multiset.map_cons, Multiset.prod_cons, ih, mul_pow]
  have hbc_ω : ω_B.baseChange (inc eMM') = (T.targetCentralChar χ).baseChange (inc eMM') := by
    have hev : ∀ᶠ q : Nat.Primes in cofinite,
        ∀ w : FinPlace M', w.resPrime = q → w.deg = 1 →
          (∀ _ : Fin 1, ((T.targetCentralChar χ).baseChange (inc eMM')).Unramified w) ∧
          (∀ _ : Fin 1, (ω_B.baseChange (inc eMM')).Unramified w) ∧
          (∑ _ : Fin 1, ((T.targetCentralChar χ).baseChange (inc eMM')).euler w) =
            ∑ _ : Fin 1, (ω_B.baseChange (inc eMM')).euler w := by
      have hnot_bad : ∀ᶠ q : Nat.Primes in cofinite, q ∉ S_bad := by
        rw [Filter.eventually_cofinite]
        simp
      filter_upwards [hnot_bad] with q hq w hw_q _
      let v : FinPlace M := w.comap (inc eMM')
      have hv_q : v.resPrime = q := (FinPlace.resPrime_comap (inc eMM') w).symm.trans hw_q
      have hv : v.resPrime ∉ S_bad := hv_q.symm ▸ hq
      have hw_ab : w ∈ Artin.above eMM' v := (Artin.mem_above eMM' v).mpr rfl
      obtain ⟨hA_unram, hA_det⟩ :=
        T.targetCentralChar_unramified_and_euler_eq_satakeDet χ v (hdegL v hv) (hχ v hv)
      obtain ⟨hB_unram, hB_det⟩ := hω_B v hv
      refine ⟨fun _ => hA_unram.baseChange rfl, fun _ => hB_unram.baseChange rfl, ?_⟩
      simp only [Fin.sum_univ_one]
      apply Subtype.ext
      have heulA : (((T.targetCentralChar χ).baseChange (inc eMM')).euler w : ℂ) =
          (satakeDet ((T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMM') w) : ℂ) := by
        rw [hA_unram.euler_baseChange rfl]
        push_cast
        rw [hA_det]
        unfold SatakeParameter.baseChange
        rw [hdet_pow, Units.val_pow_eq_pow_val]
      have heulB : ((ω_B.baseChange (inc eMM')).euler w : ℂ) =
          (satakeDet ((B v hv).baseChange (inc eMM') w) : ℂ) := by
        rw [hB_unram.euler_baseChange rfl]
        push_cast
        rw [hB_det]
        unfold SatakeParameter.baseChange
        rw [hdet_pow, Units.val_pow_eq_pow_val]
      change (((T.targetCentralChar χ).baseChange (inc eMM')).euler w : ℂ) =
        ((ω_B.baseChange (inc eMM')).euler w : ℂ)
      rw [heulA, heulB, hbc v hv w hw_ab]
    obtain ⟨π, hπ⟩ := exists_perm_hecke_eq_of_eventually_degree_one_euler_sum_eq
      (fun _ : Fin 1 => (T.targetCentralChar χ).baseChange (inc eMM'))
      (fun _ : Fin 1 => ω_B.baseChange (inc eMM')) hev
    exact hπ 0
  refine ⟨hbc_ω, ?_⟩
  obtain ⟨η, hη_eq, hη_uniq⟩ :=
    existsUnique_heckeBaseChangeKer_centralChar_pin eMM' T.hp_prime.one_le hdvd_ab
      ω_B (T.targetCentralChar χ) hbc_ω
  refine ⟨η, ⟨hη_eq, ?_⟩, fun η' hη' => hη_uniq η' hη'.1⟩
  intro v hv
  have hdegM' : (letI := incAlg eMM'
      ∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = Module.finrank M M') :=
    (above_relF_sum_of_tower_unramified eMM' (eM'K.trans T.eKL) v
      ((Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML).symm ▸ hdegL v hv)).2
  have hη_v : η.1.Unramified v := unramified_of_mem_heckeBaseChangeKer eMM' v hdegM' η
  refine ⟨hη_v, ?_, ?_⟩
  · intro v' hv'
    rw [baseChange_twistHecke_of_mem_heckeBaseChangeKer eMM' v hv' η hη_v (B v hv)]
    exact hbc v hv v' hv'
  · apply Units.ext
    unfold SatakeParameter.twistHecke
    rw [satakeDet_twist, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    obtain ⟨hB_unram, hB_det⟩ := hω_B v hv
    obtain ⟨_, hA_det⟩ :=
      T.targetCentralChar_unramified_and_euler_eq_satakeDet χ v (hdegL v hv) (hχ v hv)
    rw [← hB_det, ← hA_det, ← hη_eq]
    have hmul_eul := hB_unram.euler_mul (η := η.1 ^ p)
    have heul_eq : ((ω_B * η.1 ^ p).euler v : ℂ) =
        (ω_B.euler v : ℂ) * (η.1.euler v : ℂ) ^ p := by
      rw [hmul_eul, hη_v.euler_pow p]
      push_cast
      rfl
    rw [heul_eq, mul_comm]

end MetacyclicTower

end GlobalDeterminantPinning

/-! ## Part V: Local Endomorphism Euler-Factor Matching, `mackeyDenominatorL`, and Exponential Log-Quotient -/

section MackeyDenominatorEulerProduct

attribute [local instance] Thesis.assemblyStepLTheory
  ExtendedRiemannHypothesis.classFieldTheory

private def revChar {H : Type} [Group H] [TopologicalSpace H]
    (x₁ : H) (C : Artin qbar H) : Polynomial qbar :=
  (C.ρ x₁).charpoly.reverse

private lemma revChar_of_dim_zero {H : Type} [Group H] [TopologicalSpace H]
    (x₁ : H) {C : Artin qbar H} (h0 : C.dim = 0) :
    revChar x₁ C = 1 := by
  have : Subsingleton C.V := C.dim_eq_zero_iff.mp h0
  have hzero : C.ρ x₁ = 0 := Subsingleton.elim _ _
  have hfin : Module.finrank qbar C.V = 0 := h0
  rw [revChar, hzero, LinearMap.charpoly_zero, hfin, pow_zero, ← C_1, Polynomial.reverse_C]

private lemma revChar_of_acts {H : Type} [Group H] [TopologicalSpace H]
    (x₁ : H) {C : Artin qbar H} (h1 : C.dim = 1) {c : qbar} (hc : C.Acts x₁ c) :
    revChar x₁ C = 1 - Polynomial.C c * X := by
  have e : C.ρ x₁ = 0 - (-c) • 1 := by
    refine LinearMap.ext fun v => ?_
    change C.ρ x₁ v = 0 - (-c) • v
    rw [hc.apply, neg_smul, sub_neg_eq_add, zero_add]
  have hfin : Module.finrank qbar C.V = 1 := h1
  have reverse_one : Polynomial.reverse (1 : Polynomial qbar) = 1 := by
    rw [← C_1, Polynomial.reverse_C]
  have reverse_X : Polynomial.reverse (X : Polynomial qbar) = 1 := by
    rw [← mul_one X, Polynomial.reverse_X_mul, reverse_one]
  rw [revChar, e, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero, hfin,
    pow_one, X_comp, Polynomial.reverse_add_C]
  simp [sub_eq_add_neg, reverse_X, neg_mul]

private lemma revChar_iso {H : Type} [Group H] [TopologicalSpace H]
    (x₁ : H) {C₁ C₂ : Artin qbar H} (e : C₁.Iso C₂) :
    revChar x₁ C₁ = revChar x₁ C₂ := by
  have hconj : e.toLinearEquiv.conj (C₁.ρ x₁) = C₂.ρ x₁ := by
    ext y
    change e (C₁.ρ x₁ (e.symm y)) = C₂.ρ x₁ y
    rw [e.map_rho, e.apply_symm_apply]
  rw [revChar, revChar, ← hconj, e.toLinearEquiv.charpoly_conj]

private lemma revChar_prod {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (x₁ : H) (C₁ C₂ : Artin qbar H) :
    revChar x₁ (C₁.prod C₂) = revChar x₁ C₁ * revChar x₁ C₂ := by
  have hcp : ((C₁.prod C₂).ρ x₁).charpoly = (C₁.ρ x₁).charpoly * (C₂.ρ x₁).charpoly :=
    LinearMap.charpoly_prodMap (C₁.ρ x₁) (C₂.ρ x₁)
  rw [revChar, hcp, Polynomial.reverse_mul_of_domain]
  rfl

private lemma irred_acts_unit_norm_of_comm
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (hcomm : ∀ g t : H, g * t = t * g) (x₁ : H)
    {B : Artin qbar H} (hB : B.Irred) :
    ∃ (b : qbar) (α : ℂˣ),
      B.dim = 1 ∧
      B.Acts x₁ b ∧
      (α : ℂ) = (b : ℂ) ∧
      ‖(α : ℂ)‖ = 1 ∧
      ((b⁻¹ : qbar) : ℂ) = star (α : ℂ) := by
  have hdim : B.dim = 1 :=
    hB.dim_of_rho_comm fun g t => Commute.map (hcomm g t) B.ρ
  let b : qbar := B.character x₁
  have hb_acts : B.Acts x₁ b := B.acts_of_dim_one hdim x₁
  obtain ⟨m, hm_pos, hpow_all⟩ := B.uniform_order
  have hpow_smul : ∀ k : ℕ, (B.ρ x₁) ^ k = (b ^ k) • (1 : Module.End qbar B.V) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, hb_acts, smul_mul_assoc, one_mul, smul_smul, pow_succ']
  have hnt : Nontrivial B.V := B.dim_pos_iff.mp (by omega)
  have hbm : b ^ m = 1 := by
    have h1 : (b ^ m) • (1 : Module.End qbar B.V) = (1 : qbar) • (1 : Module.End qbar B.V) := by
      rw [one_smul, ← hpow_smul m, hpow_all x₁]
    exact (algebraMap qbar (Module.End qbar B.V)).injective h1
  have hbm_C : (b : ℂ) ^ m = 1 := by
    have := congrArg (fun z : qbar => (z : ℂ)) hbm
    simpa using this
  have hb_norm : ‖(b : ℂ)‖ = 1 := by
    have hnorm_m : ‖(b : ℂ)‖ ^ m = 1 ^ m := by
      rw [one_pow, ← norm_pow, hbm_C, norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm_pos.ne').mp hnorm_m
  have hb_ne : (b : ℂ) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hb_norm; exact zero_ne_one hb_norm
  let α : ℂˣ := Units.mk0 (b : ℂ) hb_ne
  have hα_norm : ‖(α : ℂ)‖ = 1 := hb_norm
  have hbinv_star : ((b⁻¹ : qbar) : ℂ) = star (α : ℂ) := by
    have hmul1 : star (α : ℂ) * (α : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hα_norm, Complex.ofReal_one, one_pow]
    have hbinv : ((b⁻¹ : qbar) : ℂ) = (α : ℂ)⁻¹ := by
      change ((b⁻¹ : qbar) : ℂ) = (b : ℂ)⁻¹
      exact map_inv₀ qbar.val.toRingHom b
    rw [hbinv]
    exact eq_comm.mp (mul_right_cancel₀ α.ne_zero (hmul1.trans (inv_mul_cancel₀ α.ne_zero).symm))
  exact ⟨b, α, hdim, hb_acts, rfl, hα_norm, hbinv_star⟩

private lemma exists_satake_of_comm
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (hcomm : ∀ g t : H, g * t = t * g) (x₁ : H) (C : Artin qbar H) :
    ∃ S : SatakeParameter C.dim,
      (∀ α ∈ S.eigenvalues, ‖(α : ℂ)‖ = 1) ∧
      Polynomial.map qbar.val.toRingHom (revChar x₁ C) = S.eulerPolynomial ∧
      Polynomial.map qbar.val.toRingHom (revChar x₁ C.dual) = S.conj.eulerPolynomial := by
  induction C using Artin.peel with
  | zero C h0 =>
    let S0 : SatakeParameter C.dim := ⟨0, by simp [h0]⟩
    refine ⟨S0, fun _ h => by simp [S0, SatakeParameter.eigenvalues] at h, ?_, ?_⟩
    · rw [revChar_of_dim_zero x₁ h0, Polynomial.map_one]
      simp [S0, SatakeParameter.eulerPolynomial, SatakeParameter.eigenvalues]
    · have h0_dual : C.dual.dim = 0 := by rw [Artin.dim_dual, h0]
      rw [revChar_of_dim_zero x₁ h0_dual, Polynomial.map_one]
      simp [S0, SatakeParameter.conj, SatakeParameter.eulerPolynomial, SatakeParameter.eigenvalues]
  | step C B C' hB e ih =>
    rcases ih with ⟨S', hS'_norm, hS'_poly, hS'_dual⟩
    obtain ⟨b, α, hB_dim, hb_acts, hα_eq, hα_norm, hbinv_star⟩ :=
      irred_acts_unit_norm_of_comm hcomm x₁ hB
    have hC_dim : (α ::ₘ S'.1).card = C.dim := by
      rw [Multiset.card_cons, S'.2, ← Artin.dim_iso _ _ e, Artin.dim_prod, hB_dim, add_comm]
    let S : SatakeParameter C.dim := ⟨α ::ₘ S'.1, hC_dim⟩
    refine ⟨S, ?_, ?_, ?_⟩
    · intro β hβ
      rcases Multiset.mem_cons.mp hβ with rfl | hmem
      · exact hα_norm
      · exact hS'_norm β hmem
    · rw [← revChar_iso x₁ e, revChar_prod, Polynomial.map_mul,
        revChar_of_acts x₁ hB_dim hb_acts, hS'_poly]
      simp only [S, SatakeParameter.eulerPolynomial, SatakeParameter.eigenvalues,
        Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      have hqb : qbar.val.toRingHom b = (b : ℂ) := rfl
      rw [hqb, ← hα_eq]
    · have he_dual : (B.dual.prod C'.dual).Iso C.dual := by
        apply Artin.isoOfCharacter
        funext g
        simp [Artin.character_prod, Artin.character_dual, ← e.character]
      have hB_dual_dim : B.dual.dim = 1 := by rw [Artin.dim_dual, hB_dim]
      rw [← revChar_iso x₁ he_dual, revChar_prod, Polynomial.map_mul,
        revChar_of_acts x₁ hB_dual_dim hb_acts.dual, hS'_dual]
      simp only [S, SatakeParameter.conj, SatakeParameter.eulerPolynomial,
        SatakeParameter.eigenvalues, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
      have hunit_star : (((Units.map (starRingEnd ℂ).toMonoidHom) α : ℂˣ) : ℂ) = star (α : ℂ) := rfl
      rw [hunit_star, ← hbinv_star]
      rfl

private lemma map_revChar_tensor_irred_left
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (hcomm : ∀ g t : H, g * t = t * g) (x₁ : H)
    {B : Artin qbar H} (hB : B.Irred) (S_B : SatakeParameter B.dim)
    (hSB : Polynomial.map qbar.val.toRingHom (revChar x₁ B) = S_B.eulerPolynomial)
    (D : Artin qbar H) (S_D : SatakeParameter D.dim)
    (hSD : Polynomial.map qbar.val.toRingHom (revChar x₁ D) = S_D.eulerPolynomial) :
    Polynomial.map qbar.val.toRingHom (revChar x₁ (B.tensor D)) =
      (S_B.tensor S_D).eulerPolynomial := by
  obtain ⟨b, α, hB_dim, hb_acts, hα_eq, _, _⟩ :=
    irred_acts_unit_norm_of_comm hcomm x₁ hB
  have hSB_val : S_B.1 = {α} := by
    let S1 : SatakeParameter B.dim := ⟨{α}, by simp [hB_dim]⟩
    have hpoly : S_B.eulerPolynomial = S1.eulerPolynomial := by
      rw [← hSB, revChar_of_acts x₁ hB_dim hb_acts]
      simp only [S1, SatakeParameter.eulerPolynomial, SatakeParameter.eigenvalues,
        Multiset.map_singleton, Multiset.prod_singleton, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
      have hqb : qbar.val.toRingHom b = (b : ℂ) := rfl
      rw [hqb, ← hα_eq]
    exact congrArg Subtype.val (SatakeParameter.eulerPolynomial_inj.mp hpoly)
  induction D using Artin.peel with
  | zero D hD0 =>
    have hBD0 : (B.tensor D).dim = 0 := by rw [Artin.dim_tensor, hD0, mul_zero]
    have hSD_empty : S_D.1 = 0 := Multiset.card_eq_zero.mp (S_D.2.trans hD0)
    rw [revChar_of_dim_zero x₁ hBD0, Polynomial.map_one]
    unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
    dsimp only
    rw [hSD_empty, Multiset.product_zero, Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero]
  | step D D₁ D₂ hD₁ eD ihD =>
    obtain ⟨d₁, β₁, hD₁_dim, hd₁_acts, hβ₁_eq, _, _⟩ :=
      irred_acts_unit_norm_of_comm hcomm x₁ hD₁
    obtain ⟨S_D₂, _, hSD₂_poly, _⟩ := exists_satake_of_comm hcomm x₁ D₂
    have hSD_decomp : S_D.1 = β₁ ::ₘ S_D₂.1 := by
      have hcard : (β₁ ::ₘ S_D₂.1).card = D.dim := by
        rw [Multiset.card_cons, S_D₂.2, ← Artin.dim_iso _ _ eD, Artin.dim_prod, hD₁_dim, add_comm]
      let S_sum : SatakeParameter D.dim := ⟨β₁ ::ₘ S_D₂.1, hcard⟩
      have hpoly : S_D.eulerPolynomial = S_sum.eulerPolynomial := by
        rw [← hSD, ← revChar_iso x₁ eD, revChar_prod, Polynomial.map_mul,
          revChar_of_acts x₁ hD₁_dim hd₁_acts, hSD₂_poly]
        simp only [S_sum, SatakeParameter.eulerPolynomial, SatakeParameter.eigenvalues,
          Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
        have hqd : qbar.val.toRingHom d₁ = (d₁ : ℂ) := rfl
        rw [hqd, ← hβ₁_eq]
      exact congrArg Subtype.val (SatakeParameter.eulerPolynomial_inj.mp hpoly)
    have he_tens : ((B.tensor D₁).prod (B.tensor D₂)).Iso (B.tensor D) := by
      apply Artin.isoOfCharacter
      funext g
      simp [Artin.character_prod, Artin.character_tensor, ← eD.character, mul_add]
    have hBD₁_dim : (B.tensor D₁).dim = 1 := by rw [Artin.dim_tensor, hB_dim, hD₁_dim, mul_one]
    rw [← revChar_iso x₁ he_tens, revChar_prod, Polynomial.map_mul,
      revChar_of_acts x₁ hBD₁_dim (hb_acts.tensor hd₁_acts), ihD S_D₂ hSD₂_poly]
    have hsing_prod : ∀ t : Multiset ℂˣ, ({α} : Multiset ℂˣ) ×ˢ t = t.map (Prod.mk α) := by
      intro t
      change (α ::ₘ 0) ×ˢ t = _
      rw [Multiset.cons_product, Multiset.zero_product, add_zero]
    unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
    dsimp only
    rw [hSB_val, hSD_decomp, hsing_prod, hsing_prod,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons]
    congr 1
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Units.val_mul, map_mul]
    have hqb : qbar.val.toRingHom b = (b : ℂ) := rfl
    have hqd : qbar.val.toRingHom d₁ = (d₁ : ℂ) := rfl
    rw [hqb, hqd, hα_eq, hβ₁_eq]

private lemma map_revChar_tensor_of_comm
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (hcomm : ∀ g t : H, g * t = t * g) (x₁ : H)
    (C : Artin qbar H) (S_C : SatakeParameter C.dim)
    (hSC : Polynomial.map qbar.val.toRingHom (revChar x₁ C) = S_C.eulerPolynomial)
    (D : Artin qbar H) (S_D : SatakeParameter D.dim)
    (hSD : Polynomial.map qbar.val.toRingHom (revChar x₁ D) = S_D.eulerPolynomial) :
    Polynomial.map qbar.val.toRingHom (revChar x₁ (C.tensor D)) =
      (S_C.tensor S_D).eulerPolynomial := by
  induction C using Artin.peel with
  | zero C hC0 =>
    have hCD0 : (C.tensor D).dim = 0 := by rw [Artin.dim_tensor, hC0, zero_mul]
    have hSC_empty : S_C.1 = 0 := Multiset.card_eq_zero.mp (S_C.2.trans hC0)
    rw [revChar_of_dim_zero x₁ hCD0, Polynomial.map_one]
    unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
    dsimp only
    rw [hSC_empty, Multiset.zero_product, Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero]
  | step C B C' hB eC ihC =>
    obtain ⟨S_B, _, hSB_poly, _⟩ := exists_satake_of_comm hcomm x₁ B
    obtain ⟨S_C', _, hSC'_poly, _⟩ := exists_satake_of_comm hcomm x₁ C'
    have hSC_decomp : S_C.1 = S_B.1 + S_C'.1 := by
      have hcard : (S_B.1 + S_C'.1).card = C.dim := by
        rw [Multiset.card_add, S_B.2, S_C'.2, ← Artin.dim_iso _ _ eC, Artin.dim_prod]
      let S_sum : SatakeParameter C.dim := ⟨S_B.1 + S_C'.1, hcard⟩
      have hpoly : S_C.eulerPolynomial = S_sum.eulerPolynomial := by
        rw [← hSC, ← revChar_iso x₁ eC, revChar_prod, Polynomial.map_mul, hSB_poly, hSC'_poly]
        unfold SatakeParameter.eulerPolynomial SatakeParameter.eigenvalues
        dsimp only [S_sum]
        rw [Multiset.map_add, Multiset.prod_add]
      exact congrArg Subtype.val (SatakeParameter.eulerPolynomial_inj.mp hpoly)
    have he_tens : ((B.tensor D).prod (C'.tensor D)).Iso (C.tensor D) := by
      apply Artin.isoOfCharacter
      funext g
      simp [Artin.character_prod, Artin.character_tensor, ← eC.character, add_mul]
    rw [← revChar_iso x₁ he_tens, revChar_prod, Polynomial.map_mul,
      map_revChar_tensor_irred_left hcomm x₁ hB S_B hSB_poly D S_D hSD,
      ihC S_C' hSC'_poly]
    unfold SatakeParameter.eulerPolynomial SatakeParameter.tensor SatakeParameter.eigenvalues
    dsimp only
    rw [hSC_decomp, Multiset.add_product, Multiset.map_add, Multiset.map_add, Multiset.prod_add]

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- **Exact Good-Place Endomorphism Local Euler-Factor Matching**:
At every good place `v : FinPlace M` unramified in `L / M` where `χ` is unramified above `v`,
the Artin endomorphism representation `A_art ⊗ A_art^∨` (`A_art = (χ.galois.toArtin).ind T.eME`)
has inverse local Euler factor `(A_art.tensor A_art.dual).eulerDen v s` equal to the self-Rankin–Selberg
factor `((T.targetSatake χ v hdegL hχ).tensor (T.targetSatake χ v hdegL hχ).conj).eulerDen v s`. -/
theorem eulerDen_artin_tensor_dual_eq_targetSatake
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u) (s : ℂ) :
    let A_art : Artin qbar (GK M) := (χ.galois.toArtin).ind T.eME
    (A_art.tensor A_art.dual).eulerDen v s =
      ((T.targetSatake χ v hdegL hχ).tensor
        (T.targetSatake χ v hdegL hχ).conj).eulerDen v s := by
  intro A_art
  have : Fact (Nat.Prime v.resPrime) := ⟨v.resPrime.2⟩
  have hdim : A_art.dim = p := by
    dsimp [A_art]
    rw [Artin.dim_ind (χ.galois.toArtin) T.eME, CFT.Char.toArtin_dim, mul_one, T.finrank_ME]
  have hmap := T.map_localPoly_ind_eq_targetSatake_eulerPolynomial χ v hdegL hχ
  have hdeg : (A_art.localPoly v).natDegree = A_art.dim := by
    have hinj : Function.Injective qbar.val.toRingHom := Subtype.val_injective
    rw [← Polynomial.natDegree_map_eq_of_injective hinj (A_art.localPoly v), hmap,
      satakeParameter_eulerPolynomial_natDegree, hdim]
  obtain ⟨hker_A, hlocal_A, _, _⟩ :=
    inertiaGroup_le_ker_and_detChar_of_natDegree_localPoly_eq_dim A_art v hdeg
  let E_art : Artin qbar (GK M) := A_art.tensor A_art.dual
  have hker_E : inertiaGroup v ≤ E_art.ρ.ker := by
    intro u hu
    have hu_A : A_art.ρ u = 1 := hker_A hu
    have hu_dual : A_art.dual.ρ u = 1 := by
      have : u ∈ A_art.dual.ρ.ker := by rwa [Artin.ker_dual]
      exact this
    change TensorProduct.map (A_art.ρ u) (A_art.dual.ρ u) = 1
    rw [hu_A, hu_dual, TensorProduct.map_one]
  have htop_E : E_art.invariants (inertiaGroup v) = ⊤ :=
    (E_art.invariants_top_iff (inertiaGroup v)).mpr hker_E
  have hlocal_E : E_art.localPoly v = (E_art.ρ (arithFrob v)).charpoly.reverse := by
    let U := inertiaGroup v
    let g := arithFrob v
    have hg : g ∈ Subgroup.normalizer U :=
      decompAt_le_normalizer M _ (arithFrobAt_mem_decompAt M _)
    let eTop : ↥(E_art.invariants U) ≃ₗ[qbar] E_art.V :=
      LinearEquiv.ofTop (E_art.invariants U) htop_E
    have hconj : eTop.conj (E_art.onInvariants U g hg) = E_art.ρ g := by
      ext x
      change ((E_art.onInvariants U g hg) (eTop.symm x)).val = E_art.ρ g x
      rfl
    rw [Artin.localPoly, Artin.eulerWith, ← hconj, eTop.charpoly_conj]
  let N_ker : Subgroup (GK M) := A_art.kernel.toSubgroup
  have : N_ker.Normal := A_art.kernel.isNormal'
  let Q := GK M ⧸ N_ker
  let : DiscreteTopology Q := QuotientGroup.discreteTopology_iff.mpr A_art.isOpen_ker
  have : Finite Q := finite_of_compact_of_discrete
  let q₀ : Q := (arithFrob v : Q)
  let H : Subgroup Q := Subgroup.zpowers q₀
  have : Finite H := Subtype.finite
  have : CompactSpace H := Finite.compactSpace
  have hcomm : ∀ a b : H, a * b = b * a := by
    intro a b
    obtain ⟨ia, hia⟩ := Subgroup.mem_zpowers_iff.mp a.2
    obtain ⟨ib, hib⟩ := Subgroup.mem_zpowers_iff.mp b.2
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← hia, ← hib, ← zpow_add, ← zpow_add, add_comm]
  let x₁ : H := ⟨q₀, Subgroup.mem_zpowers q₀⟩
  let C : Artin qbar H := (A_art.quotient N_ker le_rfl).restrict H
  have hC_rho : C.ρ x₁ = A_art.ρ (arithFrob v) :=
    A_art.quotient_apply N_ker le_rfl (arithFrob v)
  have hC_rho_inv : C.ρ x₁⁻¹ = A_art.ρ (arithFrob v)⁻¹ := by
    change (A_art.quotient N_ker le_rfl).ρ ((q₀)⁻¹ : Q) = A_art.ρ (arithFrob v)⁻¹
    rw [← QuotientGroup.mk_inv]
    exact A_art.quotient_apply N_ker le_rfl (arithFrob v)⁻¹
  have hCD_rho : (C.tensor C.dual).ρ x₁ = E_art.ρ (arithFrob v) := by
    change TensorProduct.map (C.ρ x₁) (Module.Dual.transpose (C.ρ x₁⁻¹)) =
      TensorProduct.map (A_art.ρ (arithFrob v))
        (Module.Dual.transpose (A_art.ρ (arithFrob v)⁻¹))
    rw [hC_rho, hC_rho_inv]
  have hrev_C : revChar x₁ C = A_art.localPoly v := by
    rw [hlocal_A, revChar, hC_rho]
  have hrev_E : revChar x₁ (C.tensor C.dual) = E_art.localPoly v := by
    rw [hlocal_E, revChar, hCD_rho]
  obtain ⟨S_C, _, hSC_poly, hSC_dual⟩ := exists_satake_of_comm hcomm x₁ C
  have hC_dim : C.dim = p := hdim
  have hSC_eq : S_C.cast hC_dim = T.targetSatake χ v hdegL hχ := by
    apply SatakeParameter.eulerPolynomial_inj.mp
    rw [SatakeParameter.eulerPolynomial_cast, ← hSC_poly, hrev_C, hmap]
  have hSC_dual_cast :
      Polynomial.map qbar.val.toRingHom (revChar x₁ C.dual) =
        (S_C.conj.cast (Artin.dim_dual C).symm).eulerPolynomial := by
    rw [SatakeParameter.eulerPolynomial_cast, hSC_dual]
  have hE_poly :
      Polynomial.map qbar.val.toRingHom (E_art.localPoly v) =
        ((T.targetSatake χ v hdegL hχ).tensor
          (T.targetSatake χ v hdegL hχ).conj).eulerPolynomial := by
    rw [← hrev_E,
      map_revChar_tensor_of_comm hcomm x₁ C S_C hSC_poly C.dual
        (S_C.conj.cast (Artin.dim_dual C).symm) hSC_dual_cast,
      ← hSC_eq]
    rfl
  rw [Artin.eulerDen, SatakeParameter.eulerDen, ← hE_poly, Polynomial.eval_map]

/-- Concrete Mackey endomorphism denominator `L`-function attached to `T : MetacyclicTower p d M K E L`,
`S_bad : Finset Nat.Primes`, and `χ : CFT.Hecke E`:
`D(s) = ζ_E^{S_E}(s) * ∏_{o : T.NonidOrbit} L_L^{S_L}(s, T.coboundaryHecke χ (T.orbitRep o))`. -/
def mackeyDenominatorL (T : MetacyclicTower p d M K E L)
    (S_bad : Finset Nat.Primes) (χ : CFT.Hecke E) (s : ℂ) : ℂ :=
  letI := T.instFintypeNonidOrbit
  (1 : CFT.Hecke E).L (saturatedPlaces E S_bad) s *
    ∏ o : T.NonidOrbit, (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) s

/-- **Global Euler Product, Simple Pole at `s = 1`, and Critical-Half-Plane Nonvanishing of
`T.mackeyDenominatorL S_bad χ`**:
Whenever `χ` has nontrivial normal-closure coboundary (`(χ ∘ N_{L/E})^{σ₀} ≠ χ ∘ N_{L/E}` for some
`σ₀ : Gal(L/K)`):
1. `T.mackeyDenominatorL S_bad χ` is meromorphic on `ℂ`, has a simple pole (`meromorphicOrderAt = -1`)
   at `s = 1`, and is analytic and nonzero at every `s` with `1 / 2 < s.re` and `s ≠ 1`;
2. On `{s : ℂ | 1 < s.re}`, `T.mackeyDenominatorL S_bad χ s` equals the convergent Euler product over
   all finite places `v : FinPlace M` outside `S_bad` of
   `(((T.targetSatake χ v (hdegL v hv) (hχ v hv)).tensor (T.targetSatake χ v (hdegL v hv) (hχ v hv)).conj).eulerDen v s)⁻¹`. -/
theorem mackeyDenominatorL_properties_and_hasProd
    (T : MetacyclicTower p d M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL)) :
    (∀ s : ℂ, MeromorphicAt (T.mackeyDenominatorL S_bad χ) s) ∧
      meromorphicOrderAt (T.mackeyDenominatorL S_bad χ) 1 = ((-1 : ℤ) : WithTop ℤ) ∧
      (∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 →
        AnalyticAt ℂ (T.mackeyDenominatorL S_bad χ) s ∧
          T.mackeyDenominatorL S_bad χ s ≠ 0) ∧
      (∀ {s : ℂ}, 1 < s.re →
        HasProd
          (fun v : FinPlace M =>
            if hv : v.resPrime ∈ S_bad then 1
            else (((T.targetSatake χ v (hdegL v hv) (hχ v hv)).tensor
              (T.targetSatake χ v (hdegL v hv) (hχ v hv)).conj).eulerDen v s)⁻¹)
          (T.mackeyDenominatorL S_bad χ s)) := by
  let : Fintype T.NonidOrbit := T.instFintypeNonidOrbit
  have hcob_ne : ∀ o : T.NonidOrbit, T.coboundaryHecke χ (T.orbitRep o) ≠ 1 :=
    fun o => T.coboundaryHecke_ne_one χ hχ_nontriv (T.orbitRep_ne_one o)
  obtain ⟨hpole1, hhalf⟩ :=
    mackeyEndomorphism_L_analytic_and_ne_zero_of_re_gt_half E L
      (saturatedPlaces E S_bad) (saturatedPlaces L S_bad)
      (fun o : T.NonidOrbit => T.coboundaryHecke χ (T.orbitRep o)) hcob_ne
  have hmero : ∀ s : ℂ, MeromorphicAt (T.mackeyDenominatorL S_bad χ) s := by
    intro s
    have hprod_m : MeromorphicAt
        (fun z => ∏ o : T.NonidOrbit,
          (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) z) s := by
      have hfn : (fun z => ∏ o : T.NonidOrbit,
          (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) z) =
        ∏ o : T.NonidOrbit, (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) := by
        ext z; simp
      rw [hfn]
      exact Finset.prod_induction _ (fun f => MeromorphicAt f s)
        (fun _ _ hf hg => hf.mul hg) analyticAt_const.meromorphicAt
        (fun o _ => (T.coboundaryHecke χ (T.orbitRep o)).L_meromorphicAt
          (saturatedPlaces L S_bad) s)
    exact ((1 : CFT.Hecke E).L_meromorphicAt (saturatedPlaces E S_bad) s).mul hprod_m
  refine ⟨hmero, hpole1, hhalf, ?_⟩
  intro s hs
  let S_M := saturatedPlaces M S_bad
  have hoverE : overPlaces (inc T.eME) S_M = saturatedPlaces E S_bad :=
    overPlaces_saturatedPlaces T.eME S_bad
  have hoverL : overPlaces (inc T.eML) S_M = saturatedPlaces L S_bad :=
    overPlaces_saturatedPlaces T.eML S_bad
  have h1_isL : (((1 : CFT.GalChar E).toArtin).ind T.eME).IsComplexL S_M
      ((1 : CFT.Hecke E).L (saturatedPlaces E S_bad)) := by
    refine Artin.IsComplexL.ind _ T.eME ?_
    rw [hoverE]
    exact Artin.IsComplexL.char _ CFT.Match.one
  obtain ⟨B_sum, hB_char, hB_prod⟩ :=
    character_finsetSum_ind T.eML (Finset.univ : Finset T.NonidOrbit)
      (fun o => (T.coboundaryHecke χ (T.orbitRep o)).galois.toArtin)
  have hprod_sum : HasProd (Artin.Euler.factors B_sum S_M s)
      (∏ o : T.NonidOrbit,
        (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad) s) := by
    refine hB_prod S_M
      (fun o => (T.coboundaryHecke χ (T.orbitRep o)).L (saturatedPlaces L S_bad)) ?_ s hs
    intro o _
    rw [hoverL]
    exact Artin.IsComplexL.char _ (CFT.Hecke.match_galois _)
  have hprod_tot : HasProd
      (Artin.Euler.factors ((((1 : CFT.GalChar E).toArtin).ind T.eME).prod B_sum) S_M s)
      (T.mackeyDenominatorL S_bad χ s) :=
    Artin.Euler.hasProd_prod (h1_isL.hasProd hs) hprod_sum
  let A_art : Artin qbar (GK M) := (χ.galois.toArtin).ind T.eME
  have hchar_tot :
      ((((1 : CFT.GalChar E).toArtin).ind T.eME).prod B_sum).character =
        (A_art.tensor A_art.dual).character := by
    rw [Artin.character_prod, hB_char]
    exact (T.mackey_artin_character_eq χ).symm
  rw [(Artin.Euler.isMultiplicative_factors S_M s).congr hchar_tot] at hprod_tot
  have hfac_eq :
      Artin.Euler.factors (A_art.tensor A_art.dual) S_M s =
        fun v : FinPlace M =>
          if hv : v.resPrime ∈ S_bad then 1
          else (((T.targetSatake χ v (hdegL v hv) (hχ v hv)).tensor
            (T.targetSatake χ v (hdegL v hv) (hχ v hv)).conj).eulerDen v s)⁻¹ := by
    funext v
    unfold Artin.Euler.factors
    by_cases hv : v.resPrime ∈ S_bad
    · have hvM : v ∈ S_M := (mem_saturatedPlaces (X := M)).mpr hv
      simp [hv, hvM]
    · have hvM : v ∉ S_M := fun hmem => hv ((mem_saturatedPlaces (X := M)).mp hmem)
      rw [ite_eq_right hvM, dite_eq_right hv]
      rw [T.eulerDen_artin_tensor_dual_eq_targetSatake χ v (hdegL v hv) (hχ v hv) s]
  rwa [hfac_eq] at hprod_tot

end MetacyclicTower

/-! ### Exponential Dirichlet Log-Quotient Identity for `N(s) / mackeyDenominatorL(s)` -/

private lemma hasSum_powerTrace_log_inv_eulerProd (m : Multiset ℂˣ)
    (hm : ∀ γ ∈ m, ‖(γ : ℂ)‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    ∃ L : ℂ,
      HasSum (fun j : ℕ => (RankinSelberg.powerTrace (m.map Units.val) j * x ^ j) / (j : ℂ)) L ∧
        Complex.exp L = (((m.map fun γ : ℂˣ => 1 - C (γ : ℂ) * X).prod).eval x)⁻¹ := by
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp⟩
    have h0 : (fun j : ℕ => (RankinSelberg.powerTrace ((0 : Multiset ℂˣ).map Units.val) j * x ^ j) /
        (j : ℂ)) = fun _ => 0 := by
      funext j; simp [RankinSelberg.powerTrace]
    rw [h0]
    exact hasSum_zero
  | cons γ s ih =>
    obtain ⟨L_s, hsum_s, hexp_s⟩ := ih fun δ hδ => hm δ (Multiset.mem_cons_of_mem hδ)
    have hγ_le : ‖(γ : ℂ)‖ ≤ 1 := hm γ (Multiset.mem_cons_self γ s)
    have hγx_lt : ‖(γ : ℂ) * x‖ < 1 := by
      rw [norm_mul]
      calc ‖(γ : ℂ)‖ * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hγ_le (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ < 1 := hx
    have h1_ne : 1 - (γ : ℂ) * x ≠ 0 := by
      intro h0
      have h1 : (γ : ℂ) * x = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hγx_lt
      exact lt_irrefl 1 hγx_lt
    have hsum_γ := Complex.hasSum_taylorSeries_neg_log hγx_lt
    refine ⟨-Complex.log (1 - (γ : ℂ) * x) + L_s, ?_, ?_⟩
    · have hadd := hsum_γ.add hsum_s
      have hfn :
          (fun j : ℕ => ((γ : ℂ) * x) ^ j / (j : ℂ) +
              RankinSelberg.powerTrace (s.map Units.val) j * x ^ j / (j : ℂ)) =
            (fun j : ℕ =>
              RankinSelberg.powerTrace ((γ ::ₘ s).map Units.val) j * x ^ j / (j : ℂ)) := by
        funext j
        have htr : RankinSelberg.powerTrace ((γ ::ₘ s).map Units.val) j =
            (γ : ℂ) ^ j + RankinSelberg.powerTrace (s.map Units.val) j := by
          unfold RankinSelberg.powerTrace
          simp
        rw [htr, mul_pow, add_mul, add_div]
      rwa [hfn] at hadd
    · rw [Complex.exp_add, Complex.exp_neg, Complex.exp_log h1_ne, hexp_s, ← mul_inv]
      congr 1
      simp [Polynomial.eval_mul]

private lemma norm_satakePowerTrace_le_of_unit {n : ℕ} (S : SatakeParameter n)
    (hunit : ∀ α ∈ S.eigenvalues, ‖(α : ℂ)‖ ≤ 1) (j : ℕ) :
    ‖satakePowerTrace S j‖ ≤ (n : ℝ) := by
  unfold satakePowerTrace RankinSelberg.powerTrace SatakeParameter.complexEigenvalues
  have haux : ∀ (M : Multiset ℂˣ), (∀ α ∈ M, ‖(α : ℂ)‖ ≤ 1) →
      ‖((M.map Units.val).map fun z : ℂ => z ^ j).sum‖ ≤ (M.card : ℝ) := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; simp
    | cons α M ih =>
      intro hM
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one]
      have hα : ‖(α : ℂ) ^ j‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hM α (Multiset.mem_cons_self α M))
      have hrest := ih fun β hβ => hM β (Multiset.mem_cons_of_mem hβ)
      calc ‖(α : ℂ) ^ j + ((M.map Units.val).map fun z : ℂ => z ^ j).sum‖
          ≤ ‖(α : ℂ) ^ j‖ + ‖((M.map Units.val).map fun z : ℂ => z ^ j).sum‖ := norm_add_le _ _
        _ ≤ 1 + (M.card : ℝ) := add_le_add hα hrest
        _ = (M.card : ℝ) + 1 := add_comm _ _
  have hres := haux S.eigenvalues hunit
  unfold SatakeParameter.eigenvalues at hres ⊢
  rwa [S.2] at hres

private lemma norm_eigenvalues_tensor_conj_le_one {n : ℕ} (S : SatakeParameter n)
    (hunit : ∀ α ∈ S.eigenvalues, ‖(α : ℂ)‖ ≤ 1) :
    ∀ γ ∈ (S.tensor S.conj).eigenvalues, ‖(γ : ℂ)‖ ≤ 1 := by
  intro γ hγ
  unfold SatakeParameter.tensor SatakeParameter.conj SatakeParameter.eigenvalues at hγ
  dsimp only at hγ
  obtain ⟨⟨α, β'⟩, hprod, rfl⟩ := Multiset.mem_map.mp hγ
  obtain ⟨hα, hβ'⟩ := Multiset.mem_product.mp hprod
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hβ'
  change ‖(α : ℂ) * star (β : ℂ)‖ ≤ 1
  rw [norm_mul, norm_star]
  calc ‖(α : ℂ)‖ * ‖(β : ℂ)‖ ≤ 1 * 1 :=
      mul_le_mul (hunit α hα) (hunit β hβ) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private def placePowerDiffTerm
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (s : ℂ) (vj : FinPlace M × ℕ) : ℂ :=
  if hv : vj.1.resPrime ∈ S_bad then 0
  else if vj.2 = 0 then 0
  else
    (((‖satakePowerTrace (B vj.1 hv) vj.2‖ ^ 2 -
        ‖satakePowerTrace (A vj.1 hv) vj.2‖ ^ 2 : ℝ) : ℂ) / (vj.2 : ℂ)) *
      Complex.exp (-(((vj.2 : ℝ) * Real.log (vj.1.asIdeal.absNorm : ℝ) : ℝ) : ℂ) * s)

private lemma local_eulerDen_ratio_eq_exp_tsum
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hA_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (A v hv).eigenvalues, ‖(α : ℂ)‖ ≤ 1)
    (hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ β ∈ (B v hv).eigenvalues, ‖(β : ℂ)‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) (v : FinPlace M) :
    ((if hv : v.resPrime ∈ S_bad then (1 : ℂ)
      else (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹) /
     (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
      else (((A v hv).tensor (A v hv).conj).eulerDen v s)⁻¹)) =
      Complex.exp (∑' j : ℕ, placePowerDiffTerm S_bad A B s (v, j)) ∧
    (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
      else (((A v hv).tensor (A v hv).conj).eulerDen v s)⁻¹) ≠ 0 := by
  by_cases hv : v.resPrime ∈ S_bad
  · have hzero : (fun j : ℕ => placePowerDiffTerm S_bad A B s (v, j)) = fun _ => 0 := by
      funext j; simp [placePowerDiffTerm, hv]
    simp [hv, hzero]
  · simp only [dite_eq_right hv]
    let x : ℂ := (v.asIdeal.absNorm : ℂ) ^ (-s)
    have hq_gt1 : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hq_pos : 0 < v.asIdeal.absNorm := Nat.lt_trans Nat.zero_lt_one hq_gt1
    have hx_norm : ‖x‖ < 1 := by
      dsimp [x]
      rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.neg_re]
      have hgt1_r : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast hq_gt1
      calc (v.asIdeal.absNorm : ℝ) ^ (-s.re)
          < (v.asIdeal.absNorm : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hgt1_r (by linarith)
        _ = 1 := Real.rpow_zero _
    obtain ⟨L_B, hsum_B, hexp_B⟩ :=
      hasSum_powerTrace_log_inv_eulerProd ((B v hv).tensor (B v hv).conj).eigenvalues
        (norm_eigenvalues_tensor_conj_le_one (B v hv) (hB_unit v hv)) hx_norm
    obtain ⟨L_A, hsum_A, hexp_A⟩ :=
      hasSum_powerTrace_log_inv_eulerProd ((A v hv).tensor (A v hv).conj).eigenvalues
        (norm_eigenvalues_tensor_conj_le_one (A v hv) (hA_unit v hv)) hx_norm
    have hden_B : (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹ = Complex.exp L_B :=
      hexp_B.symm
    have hden_A : (((A v hv).tensor (A v hv).conj).eulerDen v s)⁻¹ = Complex.exp L_A :=
      hexp_A.symm
    refine ⟨?_, by rw [hden_A]; exact Complex.exp_ne_zero L_A⟩
    rw [hden_B, hden_A, ← Complex.exp_sub]
    congr 1
    have hdiff : HasSum (fun j : ℕ => placePowerDiffTerm S_bad A B s (v, j)) (L_B - L_A) := by
      have hsub := hsum_B.sub hsum_A
      have hfn :
          (fun j : ℕ =>
              RankinSelberg.powerTrace
                  (((B v hv).tensor (B v hv).conj).eigenvalues.map Units.val) j * x ^ j / (j : ℂ) -
                RankinSelberg.powerTrace
                  (((A v hv).tensor (A v hv).conj).eigenvalues.map Units.val) j * x ^ j / (j : ℂ)) =
            (fun j : ℕ => placePowerDiffTerm S_bad A B s (v, j)) := by
        funext j
        unfold placePowerDiffTerm
        dsimp only
        rw [dite_eq_right hv]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [ite_eq_right hj0]
          have htrB : RankinSelberg.powerTrace
              (((B v hv).tensor (B v hv).conj).eigenvalues.map Units.val) j =
                ((‖satakePowerTrace (B v hv) j‖ ^ 2 : ℝ) : ℂ) :=
            rankinSelberg_self_powerTrace_eq_normSq (B v hv) j
          have htrA : RankinSelberg.powerTrace
              (((A v hv).tensor (A v hv).conj).eigenvalues.map Units.val) j =
                ((‖satakePowerTrace (A v hv) j‖ ^ 2 : ℝ) : ℂ) :=
            rankinSelberg_self_powerTrace_eq_normSq (A v hv) j
          rw [htrB, htrA]
          have hxj : x ^ j =
              Complex.exp (-(((j : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) * s) := by
            dsimp [x]
            have hq_ne : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
            rw [Complex.cpow_def_of_ne_zero hq_ne, ← Complex.exp_nat_mul]
            congr 1
            have hlog : Complex.log (v.asIdeal.absNorm : ℂ) =
                ((Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg _)]
            rw [hlog]
            push_cast
            ring
          rw [hxj]
          push_cast
          ring
      rwa [hfn] at hsub
    exact hdiff.tsum_eq.symm

private lemma summable_placePowerDiffTerm
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hA_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (A v hv).eigenvalues, ‖(α : ℂ)‖ ≤ 1)
    (hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ β ∈ (B v hv).eigenvalues, ‖(β : ℂ)‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (placePowerDiffTerm S_bad A B s) := by
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  let r : FinPlace M → ℝ := fun v => (v.asIdeal.absNorm : ℝ) ^ (-s.re)
  let C : ℝ := 2 * (p : ℝ) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hr_bounds : ∀ v : FinPlace M, 0 ≤ r v ∧ r v ≤ 1 / 2 := by
    intro v
    have hq_ge2 : (2 : ℝ) ≤ (v.asIdeal.absNorm : ℝ) := by
      have hgt1 : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
      exact_mod_cast hgt1
    refine ⟨by dsimp [r]; positivity, ?_⟩
    dsimp [r]
    calc (v.asIdeal.absNorm : ℝ) ^ (-s.re)
        ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hq_ge2 (by norm_num)
      _ = 1 / 2 := by norm_num
  have hterm_le : ∀ (v : FinPlace M) (j : ℕ),
      ‖placePowerDiffTerm S_bad A B s (v, j)‖ ≤
        if j = 0 then 0 else C * (r v) ^ j := by
    intro v j
    by_cases hj0 : j = 0
    · subst hj0; simp [placePowerDiffTerm]
    · rw [ite_eq_right hj0]
      by_cases hv : v.resPrime ∈ S_bad
      · simp only [placePowerDiffTerm, dite_eq_left hv, norm_zero]
        exact mul_nonneg hC_nn (pow_nonneg (hr_bounds v).1 j)
      · simp only [placePowerDiffTerm, dite_eq_right hv, ite_eq_right hj0, norm_mul, norm_div]
        have hB_le : ‖satakePowerTrace (B v hv) j‖ ^ 2 ≤ (p : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (satakePowerTrace (B v hv) j),
            show (0 : ℝ) ≤ p from Nat.cast_nonneg p])
            (norm_satakePowerTrace_le_of_unit (B v hv) (hB_unit v hv) j)
        have hA_le : ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ (p : ℝ) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (satakePowerTrace (A v hv) j),
            show (0 : ℝ) ≤ p from Nat.cast_nonneg p])
            (norm_satakePowerTrace_le_of_unit (A v hv) (hA_unit v hv) j)
        have hdiff_le :
            ‖((‖satakePowerTrace (B v hv) j‖ ^ 2 -
                ‖satakePowerTrace (A v hv) j‖ ^ 2 : ℝ) : ℂ)‖ / ‖(j : ℂ)‖ ≤ C := by
          rw [Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
          have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
          have habs : |‖satakePowerTrace (B v hv) j‖ ^ 2 -
              ‖satakePowerTrace (A v hv) j‖ ^ 2| ≤ C := by
            rw [abs_le]
            dsimp [C]
            have hB0 : 0 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2 := sq_nonneg _
            have hA0 : 0 ≤ ‖satakePowerTrace (A v hv) j‖ ^ 2 := sq_nonneg _
            constructor <;> linarith
          calc |‖satakePowerTrace (B v hv) j‖ ^ 2 -
                ‖satakePowerTrace (A v hv) j‖ ^ 2| / (j : ℝ)
              ≤ C / (j : ℝ) := div_le_div_of_nonneg_right habs (by positivity)
            _ ≤ C / 1 := div_le_div_of_nonneg_left hC_nn zero_lt_one hj_ge1
            _ = C := div_one C
        have hexp_eq :
            ‖Complex.exp (-(((j : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) * s)‖ =
              (r v) ^ j := by
          rw [Complex.norm_exp]
          have hre : (-(((j : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) : ℝ) : ℂ) * s).re =
              -(j : ℝ) * Real.log (v.asIdeal.absNorm : ℝ) * s.re := by
            rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero]
            ring
          rw [hre]
          dsimp [r]
          have hq_pos : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
            have := HeightOneSpectrum.one_lt_absNorm v
            exact_mod_cast Nat.lt_trans Nat.zero_lt_one this
          rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_nat_mul]
          congr 1
          ring
        rw [hexp_eq]
        exact mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg (hr_bounds v).1 j)
  have hrow_sum : ∀ v : FinPlace M,
      Summable (fun j : ℕ => if j = 0 then (0 : ℝ) else C * (r v) ^ j) ∧
        (∑' j : ℕ, if j = 0 then (0 : ℝ) else C * (r v) ^ j) ≤ 2 * C * r v := by
    intro v
    obtain ⟨hr0, hr_half⟩ := hr_bounds v
    have hr_lt1 : r v < 1 := by linarith
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr_lt1).mul_left C
    have hshift : HasSum (fun j : ℕ => C * (r v) ^ (j + 1)) (C * (r v * (1 - r v)⁻¹)) := by
      have h1 : (fun j : ℕ => C * (r v) ^ (j + 1)) = fun j : ℕ => r v * (C * (r v) ^ j) := by
        funext j; rw [pow_succ']; ring
      rw [h1]
      simpa [mul_left_comm, mul_assoc] using hgeom.mul_left (r v)
    have hsum_ite : HasSum (fun j : ℕ => if j = 0 then (0 : ℝ) else C * (r v) ^ j)
        (C * (r v * (1 - r v)⁻¹)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false]
      exact hshift
    refine ⟨hsum_ite.summable, ?_⟩
    rw [hsum_ite.tsum_eq]
    have hinv_le : (1 - r v)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc C * (r v * (1 - r v)⁻¹)
        ≤ C * (r v * 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinv_le hr0) hC_nn
      _ = 2 * C * r v := by ring
  refine ⟨fun v => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le v) (hrow_sum v).1,
    ?_⟩
  refine Summable.of_nonneg_of_le
    (fun v => tsum_nonneg fun _ => norm_nonneg _)
    (fun v => ?_)
    ((FinPlace.summable_absNorm M hs).mul_left (2 * C))
  exact ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le v)
    (hrow_sum v).1).tsum_le_tsum (hterm_le v) (hrow_sum v).1).trans (hrow_sum v).2

private lemma tsum_placePowerDiffTerm_eq_saturatedGoodPrimeLogCoeff
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (s : ℂ)
    (hsum : Summable (placePowerDiffTerm S_bad A B s)) :
    (∑' vj : FinPlace M × ℕ, placePowerDiffTerm S_bad A B s vj) =
      ∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad A B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s) := by
  let g : FinPlace M × ℕ → Nat.Primes × ℕ := fun vj => (vj.1.resPrime, vj.1.f * vj.2)
  have hfib := HasSum.tsum_fiberwise hsum.hasSum g
  rw [← hfib.tsum_eq]
  congr 1
  funext pk
  rcases pk with ⟨q, k⟩
  by_cases hq : q ∈ S_bad
  · have hzero : (fun b : g ⁻¹' {(q, k)} => placePowerDiffTerm S_bad A B s b.1) = fun _ => 0 := by
      funext b
      have hres : b.1.1.resPrime = q := (Prod.ext_iff.mp b.2).1
      simp [placePowerDiffTerm, hres, hq]
    rw [hzero, tsum_zero]
    simp [saturatedGoodPrimeLogCoeff, hq]
  · by_cases hk0 : k = 0
    · subst hk0
      have hzero : (fun b : g ⁻¹' {(q, 0)} => placePowerDiffTerm S_bad A B s b.1) = fun _ => 0 := by
        funext b
        have hmul0 : b.1.1.f * b.1.2 = 0 := (Prod.ext_iff.mp b.2).2
        have hj0 : b.1.2 = 0 := (Nat.mul_eq_zero.mp hmul0).resolve_left b.1.1.f_pos.ne'
        simp [placePowerDiffTerm, hj0]
      rw [hzero, tsum_zero]
      simp [saturatedGoodPrimeLogCoeff]
    · let F : Finset {v // v ∈ pPlaces M (q : ℕ)} :=
        (pPlaces M (q : ℕ)).attach.filter (fun w => w.1.f ∣ k)
      let eFib : ↥F ≃ g ⁻¹' {(q, k)} :=
        { toFun := fun w =>
            ⟨(w.1.1, k / w.1.1.f), by
              obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp w.2
              have hres : w.1.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.1.2)
              exact Set.mem_singleton_iff.mpr (Prod.ext hres (Nat.mul_div_cancel' hdvd))⟩
          invFun := fun b =>
            ⟨⟨b.1.1, mem_pPlaces.mpr (congrArg Subtype.val (Prod.ext_iff.mp b.2).1)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
                ⟨b.1.2, ((Prod.ext_iff.mp b.2).2).symm⟩⟩⟩
          left_inv := fun w => Subtype.ext (Subtype.ext rfl)
          right_inv := fun b => by
            apply Subtype.ext
            dsimp only
            refine Prod.ext rfl ?_
            change k / b.1.1.f = b.1.2
            have hmul : b.1.1.f * b.1.2 = k := (Prod.ext_iff.mp b.2).2
            calc k / b.1.1.f
                = (b.1.1.f * b.1.2) / b.1.1.f := congrArg (· / b.1.1.f) hmul.symm
              _ = b.1.2 := Nat.mul_div_cancel_left _ b.1.1.f_pos }
      rw [← eFib.tsum_eq, tsum_fintype]
      unfold saturatedGoodPrimeLogCoeff
      simp only [dite_eq_right hq, ite_eq_right hk0]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      have hlhs_coe :
          (∑ b : ↥F, placePowerDiffTerm S_bad A B s (eFib b).1) =
            ∑ w ∈ F, placePowerDiffTerm S_bad A B s (w.1, k / w.1.f) :=
        Finset.sum_coe_sort F (fun w => placePowerDiffTerm S_bad A B s (w.1, k / w.1.f))
      rw [hlhs_coe]
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨_, hdvd⟩ := Finset.mem_filter.mp hw
      have hres : w.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.2)
      have hw_not_bad : w.1.resPrime ∉ S_bad := hres.symm ▸ hq
      have hj_ne0 : k / w.1.f ≠ 0 := by
        intro hdiv0
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hdiv0, mul_zero] at hmul
        exact hk0 hmul.symm
      dsimp only [eFib, placePowerDiffTerm]
      rw [dite_eq_right hw_not_bad, ite_eq_right hj_ne0]
      have habs : (w.1.asIdeal.absNorm : ℝ) = ((q : ℕ) : ℝ) ^ w.1.f := by
        have ha := w.1.absNorm_eq
        rw [hres] at ha
        exact_mod_cast ha
      have hlog_eq :
          ((k / w.1.f : ℕ) : ℝ) * Real.log (w.1.asIdeal.absNorm : ℝ) =
            primePowLog (q, k) := by
        rw [habs, Real.log_pow]
        unfold primePowLog
        have hmul_r : (w.1.f : ℝ) * ((k / w.1.f : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        calc ((k / w.1.f : ℕ) : ℝ) * ((w.1.f : ℝ) * Real.log (q : ℝ))
            = ((w.1.f : ℝ) * ((k / w.1.f : ℕ) : ℝ)) * Real.log (q : ℝ) := by ring
          _ = (k : ℝ) * Real.log (q : ℝ) := by rw [hmul_r]
      rw [hlog_eq]
      have hk_c : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hj_c : ((k / w.1.f : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj_ne0
      have hmul_c : (w.1.f : ℂ) * ((k / w.1.f : ℕ) : ℂ) = (k : ℂ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hdiv_eq : (1 : ℂ) / ((k / w.1.f : ℕ) : ℂ) = (1 / (k : ℂ)) * (w.1.f : ℂ) := by
        rw [← hmul_c]
        field_simp [hj_c, show (w.1.f : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr w.1.f_pos.ne']
      calc (((‖satakePowerTrace (B w.1 hw_not_bad) (k / w.1.f)‖ ^ 2 -
                ‖satakePowerTrace (A w.1 hw_not_bad) (k / w.1.f)‖ ^ 2 : ℝ) : ℂ) /
              ((k / w.1.f : ℕ) : ℂ)) *
            Complex.exp (-(primePowLog (q, k) : ℂ) * s)
          = (1 / ((k / w.1.f : ℕ) : ℂ)) *
              ((‖satakePowerTrace (B w.1 hw_not_bad) (k / w.1.f)‖ ^ 2 -
                  ‖satakePowerTrace (A w.1 hw_not_bad) (k / w.1.f)‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (-(primePowLog (q, k) : ℂ) * s) := by ring
        _ = (1 / (k : ℂ)) *
              ((w.1.f : ℂ) *
                ((‖satakePowerTrace (B w.1 hw_not_bad) (k / w.1.f)‖ : ℂ) ^ 2 -
                  (‖satakePowerTrace (A w.1 hw_not_bad) (k / w.1.f)‖ : ℂ) ^ 2)) *
              Complex.exp (-(primePowLog (q, k) : ℂ) * s) := by
              rw [hdiv_eq]; push_cast; ring

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- **Automatic Construction of the Normal-Form Quotient `U = toMeromorphicNFOn (N / mackeyDenominatorL)`
Satisfying `hU_mero`, `hU_ana`, and `hU_exp` Unconditionally**:
Given any partial self-Rankin–Selberg `L`-function `N : ℂ → ℂ` on `M` outside `S_bad` that is
meromorphic on `Ω = {s | 1 / 2 - η < s.re}` (`η > 0`), analytic on `{s | 1 / 2 < s.re ∧ s ≠ 1}`
with a simple pole at `s = 1`, and equals the Euler product of
`(((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹` on `{s | σ₁ < s.re}` (`1 ≤ σ₁`, where every
eigenvalue of `B v hv` has modulus `≤ 1`), the normal-form quotient
`U := toMeromorphicNFOn (fun s => N s / T.mackeyDenominatorL S_bad χ s) Ω` satisfies:
1. `MeromorphicNFOn U {s | 1 / 2 - η < s.re}`,
2. `AnalyticOnNhd ℂ U {s | 1 / 2 < s.re}` (simple pole at `s = 1` cancelled),
3. `U s = N s / T.mackeyDenominatorL S_bad χ s` for every `1 / 2 < s.re` with `s ≠ 1`, and
4. `U s = Complex.exp (∑' pk : Nat.Primes × ℕ, (saturatedGoodPrimeLogCoeff S_bad A B pk.1 pk.2 : ℂ) *
   Complex.exp (-(primePowLog pk : ℂ) * s))` for every `s` with `σ₁ < s.re`! -/
theorem mackeyQuotient_mero_ana_and_exp_eq
    (T : MetacyclicTower p d M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    {σ₀ : letI := incAlg T.eKL; Gal(L/K)}
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ β ∈ (B v hv).eigenvalues, ‖(β : ℂ)‖ ≤ 1)
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (N : ℂ → ℂ)
    (hN_mero : MeromorphicOn N {s : ℂ | 1 / 2 - η < s.re})
    (hN_ana : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ N s)
    (hN_pole1 : meromorphicOrderAt N 1 = ((-1 : ℤ) : WithTop ℤ))
    (hN_euler : ∀ {s : ℂ}, σ₁ < s.re →
      HasProd
        (fun v : FinPlace M =>
          if hv : v.resPrime ∈ S_bad then 1
          else (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹)
        (N s)) :
    let Ω : Set ℂ := {s : ℂ | 1 / 2 - η < s.re}
    let U : ℂ → ℂ := toMeromorphicNFOn (fun s => N s / T.mackeyDenominatorL S_bad χ s) Ω
    MeromorphicNFOn U Ω ∧
      AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → U s = N s / T.mackeyDenominatorL S_bad χ s) ∧
      (∀ s : ℂ, σ₁ < s.re →
        U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad
            (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s))) := by
  intro Ω U
  let : Fintype T.NonidOrbit := T.instFintypeNonidOrbit
  have hcob_ne : ∀ o : T.NonidOrbit, T.coboundaryHecke χ (T.orbitRep o) ≠ 1 :=
    fun o => T.coboundaryHecke_ne_one χ hχ_nontriv (T.orbitRep_ne_one o)
  obtain ⟨hU_mero, hU_ana, hU_eval⟩ :=
    meromorphicNFOn_mackey_quotient_analyticOnNhd_re_gt_half hη E L
      (saturatedPlaces E S_bad) (saturatedPlaces L S_bad)
      (fun o : T.NonidOrbit => T.coboundaryHecke χ (T.orbitRep o)) hcob_ne
      N hN_mero hN_ana hN_pole1
  refine ⟨hU_mero, hU_ana, hU_eval, ?_⟩
  intro s hs_σ₁
  have hs_gt1 : 1 < s.re := lt_of_le_of_lt hσ₁ hs_σ₁
  have hs_gt_half : 1 / 2 < s.re := by linarith
  have hs_ne1 : s ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hs_gt1; exact lt_irrefl 1 hs_gt1
  have hU_eq : U s = N s / T.mackeyDenominatorL S_bad χ s :=
    hU_eval s hs_gt_half hs_ne1
  rw [hU_eq]
  obtain ⟨_, _, hD_half, hD_euler⟩ :=
    T.mackeyDenominatorL_properties_and_hasProd S_bad χ hdegL hχ hχ_nontriv
  have hD_ne : T.mackeyDenominatorL S_bad χ s ≠ 0 := (hD_half hs_gt_half hs_ne1).2
  have hA_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (T.targetSatake χ v (hdegL v hv) (hχ v hv)).eigenvalues, ‖(α : ℂ)‖ ≤ 1 :=
    fun v hv α hα => (T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα).le
  let A_fam : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p :=
    fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)
  have hN_p := hN_euler hs_σ₁
  have hD_p := hD_euler hs_gt1
  have hquot_prod :
      HasProd
        (fun v : FinPlace M =>
          (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
            else (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹) /
          (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
            else (((A_fam v hv).tensor (A_fam v hv).conj).eulerDen v s)⁻¹))
        (N s / T.mackeyDenominatorL S_bad χ s) := by
    refine (Tendsto.div hN_p hD_p hD_ne).congr fun F => ?_
    rw [Pi.div_apply, Finset.prod_div_distrib]
  have hsum_all : Summable (placePowerDiffTerm S_bad A_fam B s) :=
    summable_placePowerDiffTerm S_bad A_fam B hA_unit hB_unit hs_gt1
  have hsum_places :
      HasSum (fun v : FinPlace M => ∑' j : ℕ, placePowerDiffTerm S_bad A_fam B s (v, j))
        (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad A_fam B pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s)) := by
    rw [← tsum_placePowerDiffTerm_eq_saturatedGoodPrimeLogCoeff S_bad A_fam B s hsum_all]
    exact hsum_all.hasSum.prod_fiberwise fun v => (hsum_all.prod_factor v).hasSum
  have hexp_prod :
      HasProd (fun v : FinPlace M =>
          Complex.exp (∑' j : ℕ, placePowerDiffTerm S_bad A_fam B s (v, j)))
        (Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad A_fam B pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s))) :=
    hsum_places.cexp
  have hfac_eq :
      (fun v : FinPlace M =>
        (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
          else (((B v hv).tensor (B v hv).conj).eulerDen v s)⁻¹) /
        (if hv : v.resPrime ∈ S_bad then (1 : ℂ)
          else (((A_fam v hv).tensor (A_fam v hv).conj).eulerDen v s)⁻¹)) =
      (fun v : FinPlace M =>
        Complex.exp (∑' j : ℕ, placePowerDiffTerm S_bad A_fam B s (v, j))) := by
    funext v
    exact (local_eulerDen_ratio_eq_exp_tsum S_bad A_fam B hA_unit hB_unit hs_gt1 v).1
  rw [hfac_eq] at hquot_prod
  exact hquot_prod.unique hexp_prod

end MetacyclicTower

end MackeyDenominatorEulerProduct

/-! ## Part VI: Archimedean `{0, 1}`-Shift Integrality for Finite-Order Hecke Characters -/

section ArchimedeanShiftIntegrality

/-- **Triviality of Continuous Finite-Order Characters of `ℂˣ`**:
Because `ℂ` is connected and `Complex.exp : ℂ → ℂˣ` is surjective, every continuous finite-order
homomorphism `ψ : ℂˣ →* ℂˣ` (`∃ N > 0, ∀ u, ψ u ^ N = 1`) is identically `1`. Consequently, at
every complex place (or on `ℂˣ ≤ W_ℝ` at a real place after base change to `K`), finite-order Hecke
characters contribute zero archimedean `ℂˣ`-twist (`Gammaℂ(s + 0)`). -/
theorem continuous_finOrder_hom_complex_units_eq_one
    (ψ : ℂˣ →* ℂˣ) (hcont : Continuous ψ)
    {N : ℕ} (hN : 0 < N) (hpow : ∀ u : ℂˣ, ψ u ^ N = 1) :
    ∀ u : ℂˣ, ψ u = 1 := by
  let expUnit : ℂ → ℂˣ := fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)
  have hexp_cont : Continuous expUnit :=
    Units.continuous_iff.mpr ⟨Complex.continuous_exp, by
      have hfn : (fun z : ℂ => (((expUnit z)⁻¹ : ℂˣ) : ℂ)) = fun z : ℂ => Complex.exp (-z) := by
        funext z
        change (Complex.exp z)⁻¹ = Complex.exp (-z)
        exact (Complex.exp_neg z).symm
      rw [hfn]
      exact Complex.continuous_exp.comp continuous_neg⟩
  let f : ℂ → ℂ := fun z => (ψ (expUnit z) : ℂ)
  have hf_cont : Continuous f := Units.continuous_val.comp (hcont.comp hexp_cont)
  have hf0 : f 0 = 1 := by
    dsimp [f, expUnit]
    have h1 : Units.mk0 (Complex.exp 0) (Complex.exp_ne_zero 0) = (1 : ℂˣ) := by
      ext; simp
    rw [h1, map_one, Units.val_one]
  let R : Finset ℂ := ((X ^ N - 1 : Polynomial ℂ).roots.toFinset).erase 1
  have hf_pow : ∀ z : ℂ, f z ^ N = 1 := by
    intro z
    dsimp [f]
    rw [← Units.val_pow_eq_pow_val, hpow (expUnit z), Units.val_one]
  have hpoly_ne : (X ^ N - 1 : Polynomial ℂ) ≠ 0 := by
    have hmon : (X ^ N - C (1 : ℂ)).Monic := Polynomial.monic_X_pow_sub_C 1 hN.ne'
    simpa using hmon.ne_zero
  let S1 : Set ℂ := f ⁻¹' ({1} : Set ℂ)
  let S2 : Set ℂ := f ⁻¹' (R : Set ℂ)
  have hS1_closed : IsClosed S1 := isClosed_singleton.preimage hf_cont
  have hS2_closed : IsClosed S2 := R.finite_toSet.isClosed.preimage hf_cont
  have hunion : S1 ∪ S2 = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_univ, iff_true, S1, S2, Set.mem_preimage,
      Set.mem_singleton_iff]
    by_cases hz1 : f z = 1
    · exact Or.inl hz1
    · right
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hz1,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr (by
          simp [Polynomial.IsRoot, hf_pow z]))⟩)
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hmem : f z ∈ R := hz2
    rw [show f z = 1 from hz1] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hS1_univ : S1 = Set.univ := by
    have hclopen : IsClopen S1 := ⟨hS1_closed, by
      have hcompl : S1ᶜ = S2 := by
        ext z
        constructor
        · intro hz
          rcases (Set.eq_univ_iff_forall.mp hunion z) with h1 | h2
          · exact absurd h1 hz
          · exact h2
        · intro hz h1
          exact Set.disjoint_left.mp hdisj h1 hz
      rw [← isClosed_compl_iff, hcompl]
      exact hS2_closed⟩
    exact (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hf0⟩)
  intro u
  have hu_eq : expUnit (Complex.log (u : ℂ)) = u := by
    apply Units.ext
    dsimp [expUnit]
    exact Complex.exp_log u.ne_zero
  rw [← hu_eq]
  apply Units.ext
  have hmem : Complex.log (u : ℂ) ∈ S1 := by rw [hS1_univ]; trivial
  exact hmem

/-- **Parity Classification of Continuous Finite-Order Characters of `ℝˣ`**:
Every continuous finite-order homomorphism `ψ : ℝˣ →* ℂˣ` (`∃ N > 0, ∀ x, ψ x ^ N = 1`) is trivial
on all positive reals and satisfies `(ψ (-1) : ℂ) ∈ {1, -1}` (`Gammaℝ(s + 0)` or `Gammaℝ(s + 1)`). -/
theorem continuous_finOrder_hom_real_units_parity
    (ψ : ℝˣ →* ℂˣ) (hcont : Continuous ψ)
    {N : ℕ} (hN : 0 < N) (hpow : ∀ x : ℝˣ, ψ x ^ N = 1) :
    (∀ x : ℝˣ, 0 < (x : ℝ) → ψ x = 1) ∧
      ((ψ (-1) : ℂ) = 1 ∨ (ψ (-1) : ℂ) = -1) := by
  let expUnit : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have hexp_cont : Continuous expUnit :=
    Units.continuous_iff.mpr ⟨Real.continuous_exp, by
      have hfn : (fun t : ℝ => (((expUnit t)⁻¹ : ℝˣ) : ℝ)) = fun t : ℝ => Real.exp (-t) := by
        funext t
        change (Real.exp t)⁻¹ = Real.exp (-t)
        exact (Real.exp_neg t).symm
      rw [hfn]
      exact Real.continuous_exp.comp continuous_neg⟩
  let f : ℝ → ℂ := fun t => (ψ (expUnit t) : ℂ)
  have hf_cont : Continuous f := Units.continuous_val.comp (hcont.comp hexp_cont)
  have hf0 : f 0 = 1 := by
    dsimp [f, expUnit]
    have h1 : Units.mk0 (Real.exp 0) (Real.exp_ne_zero 0) = (1 : ℝˣ) := by
      ext; simp
    rw [h1, map_one, Units.val_one]
  let R : Finset ℂ := ((X ^ N - 1 : Polynomial ℂ).roots.toFinset).erase 1
  have hpoly_ne : (X ^ N - 1 : Polynomial ℂ) ≠ 0 := by
    have hmon : (X ^ N - C (1 : ℂ)).Monic := Polynomial.monic_X_pow_sub_C 1 hN.ne'
    simpa using hmon.ne_zero
  let S1 : Set ℝ := f ⁻¹' ({1} : Set ℂ)
  let S2 : Set ℝ := f ⁻¹' (R : Set ℂ)
  have hS1_closed : IsClosed S1 := isClosed_singleton.preimage hf_cont
  have hS2_closed : IsClosed S2 := R.finite_toSet.isClosed.preimage hf_cont
  have hunion : S1 ∪ S2 = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_univ, iff_true, S1, S2, Set.mem_preimage,
      Set.mem_singleton_iff]
    by_cases ht1 : f t = 1
    · exact Or.inl ht1
    · right
      have hft_pow : f t ^ N = 1 := by
        dsimp [f]
        rw [← Units.val_pow_eq_pow_val, hpow (expUnit t), Units.val_one]
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ht1,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly_ne).mpr (by
          simp [Polynomial.IsRoot, hft_pow]))⟩)
  have hdisj : Disjoint S1 S2 := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hmem : f t ∈ R := ht2
    rw [show f t = 1 from ht1] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hS1_univ : S1 = Set.univ := by
    have hclopen : IsClopen S1 := ⟨hS1_closed, by
      have hcompl : S1ᶜ = S2 := by
        ext t
        constructor
        · intro ht
          rcases (Set.eq_univ_iff_forall.mp hunion t) with h1 | h2
          · exact absurd h1 ht
          · exact h2
        · intro ht h1
          exact Set.disjoint_left.mp hdisj h1 ht
      rw [← isClosed_compl_iff, hcompl]
      exact hS2_closed⟩
    exact (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hf0⟩)
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx_eq : expUnit (Real.log (x : ℝ)) = x := by
      apply Units.ext
      dsimp [expUnit]
      exact Real.exp_log hx
    rw [← hx_eq]
    apply Units.ext
    have hmem : Real.log (x : ℝ) ∈ S1 := by rw [hS1_univ]; trivial
    exact hmem
  · have hsq : (ψ (-1) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]
      have hm1 : (-1 : ℝˣ) ^ 2 = 1 := by ext; norm_num
      rw [hm1, map_one, Units.val_one]
    exact sq_eq_one_iff.mp hsq

/-- **Real-Place `{0, 1}` Parity Self-Rankin–Selberg Critical-Line Functional-Equation Limit**:
For any finite collection of real places `i : Fin R` where candidate `Π_{M_i}` and target `A_{M_i}`
have `{0, 1}` Weil-`ℝ` parity multiplicities `(aB i, bB i)` and `(aA i, bA i)` (`a + b = p`,
so `Π_{M_i} × Π_{M_i}^∨` has `2 * aB i * bB i` factors `Gammaℝ(s + 1)` and `aB i ^ 2 + bB i ^ 2`
factors `Gammaℝ(s)`, while `A_{M_i} × A_{M_i}^∨` has `2 * aA i * bA i` factors `Gammaℝ(s + 1)` and
`aA i ^ 2 + bA i ^ 2` factors `Gammaℝ(s)`), the total archimedean critical-line functional-equation
ratio converges unconditionally as `t → +∞` to a unit-modulus constant `c₀` (`‖c₀‖ = 1`), with
complex places contributing identically `1` by `continuous_finOrder_hom_complex_units_eq_one`. -/
theorem tendsto_real_parity_selfRankinSelberg_archimedean_ratio
    {R : ℕ} (aB bB aA bA : Fin R → ℕ) :
    let eR : Fin R → ℤ := fun i =>
      ((2 * aB i * bB i : ℕ) : ℤ) - ((2 * aA i * bA i : ℕ) : ℤ)
    let c₀ : ℂ := ∏ i : Fin R, (-Complex.I) ^ (eR i)
    ‖c₀‖ = 1 ∧
      Tendsto (fun t : ℝ => ∏ i : Fin R, (gammaRShiftFERatio 1 t) ^ (eR i))
        atTop (𝓝 c₀) := by
  intro eR c₀
  obtain ⟨hnorm, hlim⟩ :=
    tendsto_archimedean_deligne_product (fun _ : Fin R => 1) eR
      (fun _ : Fin 0 => 0) (fun _ : Fin 0 => 0)
  simp only [pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hnorm hlim
  exact ⟨hnorm, hlim⟩

end ArchimedeanShiftIntegrality

/-! ## Part VII: Full Two-Step Tower Descent Assembly for `F_{20}` and `AGL_1(𝔽_7)` -/

section FullTowerAssembly

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- Base change of an `S_bad`-unramified Hecke character `χ` of `E` along `E → E ⊔ M'` remains
unramified above every place `v'` of `M'` with `v'.resPrime ∉ S_bad`. -/
theorem unramified_baseChange_compositum
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u) :
    letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
    ∀ (v' : FinPlace M'), v'.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above (le_sup_right : M' ≤ E ⊔ M') v',
        (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))).Unramified u' := by
  let : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
  intro v' hv' u' hu'
  let v : FinPlace M := v'.comap (inc eMM')
  have hv_res : v.resPrime = v'.resPrime := (FinPlace.resPrime_comap (inc eMM') v').symm
  have hv : v.resPrime ∉ S_bad := hv_res.symm ▸ hv'
  let u : FinPlace E := u'.comap (inc (le_sup_left : E ≤ E ⊔ M'))
  have hu : u ∈ Artin.above T.eME v := by
    rw [Artin.mem_above]
    change (u'.comap (inc (le_sup_left : E ≤ E ⊔ M'))).comap (inc T.eME) = v'.comap (inc eMM')
    rw [← FinPlace.comap_comp]
    have hcomp : (inc (le_sup_left : E ≤ E ⊔ M')).comp (inc T.eME) =
        (inc (le_sup_right : M' ≤ E ⊔ M')).comp (inc eMM') := rfl
    rw [hcomp, FinPlace.comap_comp, (Artin.mem_above (le_sup_right : M' ≤ E ⊔ M') v').mp hu']
  exact (hχ v hv u hu).baseChange rfl

private theorem baseChange_trans_satake
    {M M' K : IntermediateField ℚ ℂ} [NumberField M] [NumberField M'] [NumberField K]
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    {v' : FinPlace M'} {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above eM'K v')
    {n : ℕ} (S : SatakeParameter n) :
    (S.baseChange (inc eMM') v').baseChange (inc eM'K) v_K =
      S.baseChange (inc (eMM'.trans eM'K)) v_K := by
  have hcom : v_K.comap (inc eM'K) = v' := (Artin.mem_above eM'K v').mp hv_K
  have hrelF : v_K.relF (inc (eMM'.trans eM'K)) =
      v'.relF (inc eMM') * v_K.relF (inc eM'K) := by
    have hcomp : (inc eM'K).comp (inc eMM') = inc (eMM'.trans eM'K) := rfl
    rw [← hcomp, FinPlace.relF_comp, hcom]
  apply Subtype.ext
  unfold SatakeParameter.baseChange SatakeParameter.pow SatakeParameter.eigenvalues
  dsimp only
  rw [Multiset.map_map, hrelF]
  exact Multiset.map_congr rfl fun α _ => (pow_mul α _ _).symm

/-- **Full Two-Step Global Tower Descent — Family 3A (`p = 5, d = 4, G = F_{20}, m = 2`,
`K → K_0 → M`)**:
Chains Step 1 dihedral descent (`K → K_0`), unconditional `Gal(K_0 / M)`-invariance of `B_0`
(`intermediate_step_galois_invariance_satake`), and Step 2 `F_{20}` quadratic descent (`K_0 → M`)
from `(B v hv).baseChange (inc eMK₀) v₀ = B₀ v₀ hv₀` all the way to
`B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)` at every `v.resPrime ∉ S_bad`. -/
theorem global_full_tower_frobenius20_quadratic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (hfinrank_K₀K : letI := incAlg eK₀K; Module.finrank K₀ K = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B₀ : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₁ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₀K v₀,
        let v := v₀.comap (inc eMK₀)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
        (B₀ v₀ hv₀).baseChange (inc eK₀K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet₁ : letI : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
      let T₀ := T.restrictSubfield eMK₀ eK₀K
      ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        satakeDet (B₀ v₀ hv₀) =
          satakeDet (T₀.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))) v₀
            (above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL)
              (v₀.comap (inc eMK₀))
              ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
                hdegL (v₀.comap (inc eMK₀))
                  (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
              ((Artin.mem_above eMK₀ _).mpr rfl))
            (T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ v₀ hv₀)))
    {η₁ σ₁₁ : ℝ} (hη₁ : 0 < η₁) (hσ₁₁ : 1 ≤ σ₁₁)
    (U₁ : ℂ → ℂ)
    (hU₁_mero : MeromorphicNFOn U₁ {s : ℂ | 1 / 2 - η₁ < s.re})
    (hU₁_ana : AnalyticOnNhd ℂ U₁ {s : ℂ | 1 / 2 < s.re})
    (hU₁_exp : letI : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
      let T₀ := T.restrictSubfield eMK₀ eK₀K
      ∀ s : ℂ, σ₁₁ < s.re →
        U₁ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad
            (fun v₀ hv₀ =>
              T₀.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))) v₀
                (above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL)
                  (v₀.comap (inc eMK₀))
                  ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
                    hdegL (v₀.comap (inc eMK₀))
                      (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
                  ((Artin.mem_above eMK₀ _).mpr rfl))
                (T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ v₀ hv₀))
            B₀ pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₁ : ℕ} (q_bad₁ : Fin L_bad₁ → Nat.Primes) (hq_bad₁ : ∀ l, q_bad₁ l ∈ S_bad)
    (f_bad₁ : Fin L_bad₁ → ℕ) (u_bad₁ : Fin L_bad₁ → ℂ)
    (hae_nz₁ : ∀ l : Fin L_bad₁, ‖u_bad₁ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₁ l *
          Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₁ : ℝ → ℂ) (c₀₁ : ℂ) (hc₀₁ : ‖c₀₁‖ = 1)
    (hE_arch₁ : Tendsto E_arch₁ atTop (𝓝 c₀₁)) (b₀₁ : ℝ)
    (hFE_arch₁ : ∀ᵐ (t : ℝ) ∂volume,
      (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₁,
          (1 - starRingEnd ℂ (u_bad₁ l) *
              Complex.exp (↑(-(f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₁ l *
              Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I))) =
        E_arch₁ t * Complex.exp (↑(b₀₁ * t) * Complex.I))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
      (v₀ : FinPlace K₀) (hv₀ : v₀ ∈ Artin.above eMK₀ v),
        (B v hv).baseChange (inc eMK₀) v₀ =
          B₀ v₀ (by
            have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
            rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]))
    (hdet₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η₂ σ₁₂ : ℝ} (hη₂ : 0 < η₂) (hσ₁₂ : 1 ≤ σ₁₂)
    (U₂ : ℂ → ℂ)
    (hU₂_mero : MeromorphicNFOn U₂ {s : ℂ | 1 / 2 - η₂ < s.re})
    (hU₂_ana : AnalyticOnNhd ℂ U₂ {s : ℂ | 1 / 2 < s.re})
    (hU₂_exp : ∀ s : ℂ, σ₁₂ < s.re →
      U₂ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₂ : ℕ} (q_bad₂ : Fin L_bad₂ → Nat.Primes) (hq_bad₂ : ∀ l, q_bad₂ l ∈ S_bad)
    (f_bad₂ : Fin L_bad₂ → ℕ) (u_bad₂ : Fin L_bad₂ → ℂ)
    (hae_nz₂ : ∀ l : Fin L_bad₂, ‖u_bad₂ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₂ l *
          Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₂ : ℝ → ℂ) (c₀₂ : ℂ) (hc₀₂ : ‖c₀₂‖ = 1)
    (hE_arch₂ : Tendsto E_arch₂ atTop (𝓝 c₀₂)) (b₀₂ : ℝ)
    (hFE_arch₂ : ∀ᵐ (t : ℝ) ∂volume,
      (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₂,
          (1 - starRingEnd ℂ (u_bad₂ l) *
              Complex.exp (↑(-(f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₂ l *
              Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I))) =
        E_arch₂ t * Complex.exp (↑(b₀₂ * t) * Complex.I)) :
    (∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      (letI := incAlg eMK₀; B₀ (τ • v₀) (by rwa [FinPlace.resPrime_smul])) = B₀ v₀ hv₀) ∧
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) := by
  let : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
  let T₀_raw := T.restrictSubfield eMK₀ eK₀K
  let T₀ : MetacyclicTower 5 2 K₀ K (E ⊔ K₀) L :=
    { eMK := T₀_raw.eMK
      eKL := T₀_raw.eKL
      eME := T₀_raw.eME
      eEL := T₀_raw.eEL
      eML := T₀_raw.eML
      hp_prime := T₀_raw.hp_prime
      hp_odd := T₀_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₀_raw.galML
      galMK := T₀_raw.galMK
      finrank_ME := T₀_raw.finrank_ME
      finrank_KL := T₀_raw.finrank_KL
      finrank_MK := hfinrank_K₀K
      coreFree := T₀_raw.coreFree }
  let χ₀ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))
  have hχ₀_EL : χ₀.baseChange (inc T₀.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₀]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hdegL₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      (letI := incAlg T₀.eML
        ∑ w ∈ Artin.above T₀.eML v₀, w.relF (inc T₀.eML) = Module.finrank K₀ L) := fun v₀ hv₀ =>
    above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL) (v₀.comap (inc eMK₀))
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
        hdegL (v₀.comap (inc eMK₀)) (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
      ((Artin.mem_above eMK₀ _).mpr rfl)
  have hχ₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₀.eME v₀, χ₀.Unramified u' :=
    T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ
  have hbc₁' : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₀.eMK v₀,
        (B₀ v₀ hv₀).baseChange (inc T₀.eMK) v_K =
          (T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀)).baseChange (inc T₀.eMK) v_K := by
    intro v₀ hv₀ v_K hv_K
    let v := v₀.comap (inc eMK₀)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
    have hv₀_ab : v₀ ∈ Artin.above eMK₀ v := (Artin.mem_above eMK₀ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ =
          T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀_ab
        χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀)
    rw [hbc₁ v₀ hv₀ v_K hv_K, ← hcomp_sat, baseChange_trans_satake eMK₀ eK₀K hv_K]
  have hStep1 := (T₀.global_descent_satake_eq_dihedral_quadratic S_bad χ₀ hdegL₀ hχ₀
    σ₀ hσ₀_ne (by rwa [hχ₀_EL]) (by rwa [hχ₀_EL]) B₀ hbc₁' hdet₁
    hη₁ hσ₁₁ U₁ hU₁_mero hU₁_ana hU₁_exp q_bad₁ hq_bad₁ f_bad₁ u_bad₁ hae_nz₁
    E_arch₁ c₀₁ hc₀₁ hE_arch₁ b₀₁ hFE_arch₁).1
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        (letI := incAlg eMK₀; B₀ (τ • v₀) (by rwa [FinPlace.resPrime_smul])) = B₀ v₀ hv₀ :=
    fun τ v₀ hv₀ =>
      T.intermediate_step_galois_invariance_satake eMK₀ eK₀K S_bad χ hdegL hχ hχ₀ B₀ hStep1
        τ v₀ hv₀
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ := by
    intro v hv v₀ hv₀
    have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
    have hv₀_nb : v₀.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]
    rw [hbc₂ v hv v₀ hv₀, hStep1 v₀ hv₀_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀
      χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀_nb)).symm
  have hStep2 := (T.global_descent_satake_eq_frobenius20_quadratic eMK₀ eK₀K hfinrank_MK₀
    S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel2 B hbc₂' hdet₂
    hη₂ hσ₁₂ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  exact ⟨hgal_inv, hStep2⟩

/-- **Full Two-Step Global Tower Descent — Family 3B (`p = 5, d = 4, G = F_{20}, m = 3`,
`K → K_0 → M`)**:
Chains Step 1 dihedral cubic descent (`K → K_0`), unconditional `Gal(K_0 / M)`-invariance of `B_0`,
and Step 2 `F_{20}` cubic descent (`K_0 → M`) all the way to
`B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)` at every `v.resPrime ∉ S_bad`. -/
theorem global_full_tower_frobenius20_cubic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (hfinrank_K₀K : letI := incAlg eK₀K; Module.finrank K₀ K = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1)
    (B₀ : ∀ v₀ : FinPlace K₀, v₀.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₁ : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₀K v₀,
        let v := v₀.comap (inc eMK₀)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
        (B₀ v₀ hv₀).baseChange (inc eK₀K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet₁ : letI : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
      let T₀ := T.restrictSubfield eMK₀ eK₀K
      ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        satakeDet (B₀ v₀ hv₀) =
          satakeDet (T₀.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))) v₀
            (above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL)
              (v₀.comap (inc eMK₀))
              ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
                hdegL (v₀.comap (inc eMK₀))
                  (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
              ((Artin.mem_above eMK₀ _).mpr rfl))
            (T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ v₀ hv₀)))
    {η₁ σ₁₁ : ℝ} (hη₁ : 0 < η₁) (hσ₁₁ : 1 ≤ σ₁₁)
    (U₁ : ℂ → ℂ)
    (hU₁_mero : MeromorphicNFOn U₁ {s : ℂ | 1 / 2 - η₁ < s.re})
    (hU₁_ana : AnalyticOnNhd ℂ U₁ {s : ℂ | 1 / 2 < s.re})
    (hU₁_exp : letI : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
      let T₀ := T.restrictSubfield eMK₀ eK₀K
      ∀ s : ℂ, σ₁₁ < s.re →
        U₁ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad
            (fun v₀ hv₀ =>
              T₀.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))) v₀
                (above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL)
                  (v₀.comap (inc eMK₀))
                  ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
                    hdegL (v₀.comap (inc eMK₀))
                      (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
                  ((Artin.mem_above eMK₀ _).mpr rfl))
                (T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ v₀ hv₀))
            B₀ pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₁ : ℕ} (q_bad₁ : Fin L_bad₁ → Nat.Primes) (hq_bad₁ : ∀ l, q_bad₁ l ∈ S_bad)
    (f_bad₁ : Fin L_bad₁ → ℕ) (u_bad₁ : Fin L_bad₁ → ℂ)
    (hae_nz₁ : ∀ l : Fin L_bad₁, ‖u_bad₁ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₁ l *
          Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₁ : ℝ → ℂ) (c₀₁ : ℂ) (hc₀₁ : ‖c₀₁‖ = 1)
    (hE_arch₁ : Tendsto E_arch₁ atTop (𝓝 c₀₁)) (b₀₁ : ℝ)
    (hFE_arch₁ : ∀ᵐ (t : ℝ) ∂volume,
      (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₁,
          (1 - starRingEnd ℂ (u_bad₁ l) *
              Complex.exp (↑(-(f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₁ l *
              Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I))) =
        E_arch₁ t * Complex.exp (↑(b₀₁ * t) * Complex.I))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
      (v₀ : FinPlace K₀) (hv₀ : v₀ ∈ Artin.above eMK₀ v),
        (B v hv).baseChange (inc eMK₀) v₀ =
          B₀ v₀ (by
            have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
            rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]))
    (hdet₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η₂ σ₁₂ : ℝ} (hη₂ : 0 < η₂) (hσ₁₂ : 1 ≤ σ₁₂)
    (U₂ : ℂ → ℂ)
    (hU₂_mero : MeromorphicNFOn U₂ {s : ℂ | 1 / 2 - η₂ < s.re})
    (hU₂_ana : AnalyticOnNhd ℂ U₂ {s : ℂ | 1 / 2 < s.re})
    (hU₂_exp : ∀ s : ℂ, σ₁₂ < s.re →
      U₂ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₂ : ℕ} (q_bad₂ : Fin L_bad₂ → Nat.Primes) (hq_bad₂ : ∀ l, q_bad₂ l ∈ S_bad)
    (f_bad₂ : Fin L_bad₂ → ℕ) (u_bad₂ : Fin L_bad₂ → ℂ)
    (hae_nz₂ : ∀ l : Fin L_bad₂, ‖u_bad₂ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₂ l *
          Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₂ : ℝ → ℂ) (c₀₂ : ℂ) (hc₀₂ : ‖c₀₂‖ = 1)
    (hE_arch₂ : Tendsto E_arch₂ atTop (𝓝 c₀₂)) (b₀₂ : ℝ)
    (hFE_arch₂ : ∀ᵐ (t : ℝ) ∂volume,
      (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₂,
          (1 - starRingEnd ℂ (u_bad₂ l) *
              Complex.exp (↑(-(f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₂ l *
              Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I))) =
        E_arch₂ t * Complex.exp (↑(b₀₂ * t) * Complex.I)) :
    (∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      (letI := incAlg eMK₀; B₀ (τ • v₀) (by rwa [FinPlace.resPrime_smul])) = B₀ v₀ hv₀) ∧
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) := by
  let : NumberField ↥(E ⊔ K₀) := numberField_sup_of_le T.eEL (eK₀K.trans T.eKL)
  let T₀_raw := T.restrictSubfield eMK₀ eK₀K
  let T₀ : MetacyclicTower 5 2 K₀ K (E ⊔ K₀) L :=
    { eMK := T₀_raw.eMK
      eKL := T₀_raw.eKL
      eME := T₀_raw.eME
      eEL := T₀_raw.eEL
      eML := T₀_raw.eML
      hp_prime := T₀_raw.hp_prime
      hp_odd := T₀_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₀_raw.galML
      galMK := T₀_raw.galMK
      finrank_ME := T₀_raw.finrank_ME
      finrank_KL := T₀_raw.finrank_KL
      finrank_MK := hfinrank_K₀K
      coreFree := T₀_raw.coreFree }
  let χ₀ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₀))
  have hχ₀_EL : χ₀.baseChange (inc T₀.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₀]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hdegL₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      (letI := incAlg T₀.eML
        ∑ w ∈ Artin.above T₀.eML v₀, w.relF (inc T₀.eML) = Module.finrank K₀ L) := fun v₀ hv₀ =>
    above_unramified_relF_sum_subextension eMK₀ (eK₀K.trans T.eKL) (v₀.comap (inc eMK₀))
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML) ▸
        hdegL (v₀.comap (inc eMK₀)) (by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]))
      ((Artin.mem_above eMK₀ _).mpr rfl)
  have hχ₀ : ∀ (v₀ : FinPlace K₀), v₀.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₀.eME v₀, χ₀.Unramified u' :=
    T.unramified_baseChange_compositum eMK₀ eK₀K S_bad χ hχ
  have hbc₁' : ∀ (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₀.eMK v₀,
        (B₀ v₀ hv₀).baseChange (inc T₀.eMK) v_K =
          (T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀)).baseChange (inc T₀.eMK) v_K := by
    intro v₀ hv₀ v_K hv_K
    let v := v₀.comap (inc eMK₀)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₀) v₀]
    have hv₀_ab : v₀ ∈ Artin.above eMK₀ v := (Artin.mem_above eMK₀ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ =
          T₀.targetSatake χ₀ v₀ (hdegL₀ v₀ hv₀) (hχ₀ v₀ hv₀) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀_ab
        χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀)
    rw [hbc₁ v₀ hv₀ v_K hv_K, ← hcomp_sat, baseChange_trans_satake eMK₀ eK₀K hv_K]
  have hStep1 := (T₀.global_descent_satake_eq_dihedral_cubic S_bad χ₀ hdegL₀ hχ₀
    σ₀ hσ₀_ne (by rwa [hχ₀_EL]) (by rwa [hχ₀_EL]) B₀ hbc₁' hdet₁
    hη₁ hσ₁₁ U₁ hU₁_mero hU₁_ana hU₁_exp q_bad₁ hq_bad₁ f_bad₁ u_bad₁ hae_nz₁
    E_arch₁ c₀₁ hc₀₁ hE_arch₁ b₀₁ hFE_arch₁).1
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₀; Gal(K₀/M)) (v₀ : FinPlace K₀) (hv₀ : v₀.resPrime ∉ S_bad),
        (letI := incAlg eMK₀; B₀ (τ • v₀) (by rwa [FinPlace.resPrime_smul])) = B₀ v₀ hv₀ :=
    fun τ v₀ hv₀ =>
      T.intermediate_step_galois_invariance_satake eMK₀ eK₀K S_bad χ hdegL hχ hχ₀ B₀ hStep1
        τ v₀ hv₀
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀ := by
    intro v hv v₀ hv₀
    have hcom : v₀.comap (inc eMK₀) = v := (Artin.mem_above eMK₀ v).mp hv₀
    have hv₀_nb : v₀.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₀) v₀, hcom]
    rw [hbc₂ v hv v₀ hv₀, hStep1 v₀ hv₀_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₀ := (above_relF_sum_of_tower_unramified (le_sup_right : K₀ ≤ E ⊔ K₀)
      (sup_le T.eEL (eK₀K.trans T.eKL)) v₀ (hdegL₀ v₀ hv₀_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₀ eK₀K v (hdegL v hv) hdegE_v hv₀
      χ (hχ v hv) hdegE₀ (hχ₀ v₀ hv₀_nb)).symm
  have hStep2 := (T.global_descent_satake_eq_frobenius20_cubic eMK₀ eK₀K hfinrank_MK₀
    S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel3 B hbc₂' hdet₂
    hη₂ hσ₁₂ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  exact ⟨hgal_inv, hStep2⟩

/-- **Full Two-Step Global Tower Descent — Family 4 (`p = 7, d = 6, G = AGL_1(𝔽_7), m = 2`,
`K → K_1 = K^{C_3} → M`)**:
Chains Step 1 cubic metacyclic descent (`K → K_1`, `[K : K_1] = 3`), unconditional
`Gal(K_1 / M)`-invariance of `B_1`, and Step 2 `AGL_1(𝔽_7)` quadratic descent (`K_1 → M`,
`[K_1 : M] = 2`) all the way to `B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)` at every
`v.resPrime ∉ S_bad`. -/
theorem global_full_tower_agl1Seven_quadratic
    (T : MetacyclicTower 7 6 M K E L)
    {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (eMK₁ : M ≤ K₁) (eK₁K : K₁ ≤ K)
    [letI := incAlg eMK₁; IsGalois M K₁]
    (hfinrank_MK₁ : letI := incAlg eMK₁; Module.finrank M K₁ = 2)
    (hfinrank_K₁K : letI := incAlg eK₁K; Module.finrank K₁ K = 3)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hχ_nontriv : letI := incAlg T.eKL
      (χ.baseChange (inc T.eEL)).baseChange σ₀.toRingHom ≠ χ.baseChange (inc T.eEL))
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B₁ : ∀ v₁ : FinPlace K₁, v₁.resPrime ∉ S_bad → SatakeParameter 7)
    (hbc₁ : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above eK₁K v₁,
        let v := v₁.comap (inc eMK₁)
        have hv : v.resPrime ∉ S_bad := by
          rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]
        (B₁ v₁ hv₁).baseChange (inc eK₁K) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet₁ : letI : NumberField ↥(E ⊔ K₁) := numberField_sup_of_le T.eEL (eK₁K.trans T.eKL)
      let T₁ := T.restrictSubfield eMK₁ eK₁K
      ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
        satakeDet (B₁ v₁ hv₁) =
          satakeDet (T₁.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₁))) v₁
            (above_unramified_relF_sum_subextension eMK₁ (eK₁K.trans T.eKL)
              (v₁.comap (inc eMK₁))
              ((Subsingleton.elim (eMK₁.trans (eK₁K.trans T.eKL)) T.eML) ▸
                hdegL (v₁.comap (inc eMK₁))
                  (by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]))
              ((Artin.mem_above eMK₁ _).mpr rfl))
            (T.unramified_baseChange_compositum eMK₁ eK₁K S_bad χ hχ v₁ hv₁)))
    {η₁ σ₁₁ : ℝ} (hη₁ : 0 < η₁) (hσ₁₁ : 1 ≤ σ₁₁)
    (U₁ : ℂ → ℂ)
    (hU₁_mero : MeromorphicNFOn U₁ {s : ℂ | 1 / 2 - η₁ < s.re})
    (hU₁_ana : AnalyticOnNhd ℂ U₁ {s : ℂ | 1 / 2 < s.re})
    (hU₁_exp : letI : NumberField ↥(E ⊔ K₁) := numberField_sup_of_le T.eEL (eK₁K.trans T.eKL)
      let T₁ := T.restrictSubfield eMK₁ eK₁K
      ∀ s : ℂ, σ₁₁ < s.re →
        U₁ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
          (saturatedGoodPrimeLogCoeff S_bad
            (fun v₁ hv₁ =>
              T₁.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₁))) v₁
                (above_unramified_relF_sum_subextension eMK₁ (eK₁K.trans T.eKL)
                  (v₁.comap (inc eMK₁))
                  ((Subsingleton.elim (eMK₁.trans (eK₁K.trans T.eKL)) T.eML) ▸
                    hdegL (v₁.comap (inc eMK₁))
                      (by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]))
                  ((Artin.mem_above eMK₁ _).mpr rfl))
                (T.unramified_baseChange_compositum eMK₁ eK₁K S_bad χ hχ v₁ hv₁))
            B₁ pk.1 pk.2 : ℂ) *
            Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₁ : ℕ} (q_bad₁ : Fin L_bad₁ → Nat.Primes) (hq_bad₁ : ∀ l, q_bad₁ l ∈ S_bad)
    (f_bad₁ : Fin L_bad₁ → ℕ) (u_bad₁ : Fin L_bad₁ → ℂ)
    (hae_nz₁ : ∀ l : Fin L_bad₁, ‖u_bad₁ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₁ l *
          Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₁ : ℝ → ℂ) (c₀₁ : ℂ) (hc₀₁ : ‖c₀₁‖ = 1)
    (hE_arch₁ : Tendsto E_arch₁ atTop (𝓝 c₀₁)) (b₀₁ : ℝ)
    (hFE_arch₁ : ∀ᵐ (t : ℝ) ∂volume,
      (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₁,
          (1 - starRingEnd ℂ (u_bad₁ l) *
              Complex.exp (↑(-(f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₁ l *
              Complex.exp (↑((f_bad₁ l : ℝ) * Real.log (q_bad₁ l : ℝ) * t) * Complex.I))) =
        E_arch₁ t * Complex.exp (↑(b₀₁ * t) * Complex.I))
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 7)
    (hbc₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad)
      (v₁ : FinPlace K₁) (hv₁ : v₁ ∈ Artin.above eMK₁ v),
        (B v hv).baseChange (inc eMK₁) v₁ =
          B₁ v₁ (by
            have hcom : v₁.comap (inc eMK₁) = v := (Artin.mem_above eMK₁ v).mp hv₁
            rwa [← FinPlace.resPrime_comap (inc eMK₁) v₁, hcom]))
    (hdet₂ : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η₂ σ₁₂ : ℝ} (hη₂ : 0 < η₂) (hσ₁₂ : 1 ≤ σ₁₂)
    (U₂ : ℂ → ℂ)
    (hU₂_mero : MeromorphicNFOn U₂ {s : ℂ | 1 / 2 - η₂ < s.re})
    (hU₂_ana : AnalyticOnNhd ℂ U₂ {s : ℂ | 1 / 2 < s.re})
    (hU₂_exp : ∀ s : ℂ, σ₁₂ < s.re →
      U₂ s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad₂ : ℕ} (q_bad₂ : Fin L_bad₂ → Nat.Primes) (hq_bad₂ : ∀ l, q_bad₂ l ∈ S_bad)
    (f_bad₂ : Fin L_bad₂ → ℕ) (u_bad₂ : Fin L_bad₂ → ℂ)
    (hae_nz₂ : ∀ l : Fin L_bad₂, ‖u_bad₂ l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad₂ l *
          Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch₂ : ℝ → ℂ) (c₀₂ : ℂ) (hc₀₂ : ‖c₀₂‖ = 1)
    (hE_arch₂ : Tendsto E_arch₂ atTop (𝓝 c₀₂)) (b₀₂ : ℝ)
    (hFE_arch₂ : ∀ᵐ (t : ℝ) ∂volume,
      (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U₂ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad₂,
          (1 - starRingEnd ℂ (u_bad₂ l) *
              Complex.exp (↑(-(f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I)) /
            (1 - u_bad₂ l *
              Complex.exp (↑((f_bad₂ l : ℝ) * Real.log (q_bad₂ l : ℝ) * t) * Complex.I))) =
        E_arch₂ t * Complex.exp (↑(b₀₂ * t) * Complex.I)) :
    (∀ (τ : letI := incAlg eMK₁; Gal(K₁/M)) (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      (letI := incAlg eMK₁; B₁ (τ • v₁) (by rwa [FinPlace.resPrime_smul])) = B₁ v₁ hv₁) ∧
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) := by
  let : NumberField ↥(E ⊔ K₁) := numberField_sup_of_le T.eEL (eK₁K.trans T.eKL)
  let T₁_raw := T.restrictSubfield eMK₁ eK₁K
  let T₁ : MetacyclicTower 7 3 K₁ K (E ⊔ K₁) L :=
    { eMK := T₁_raw.eMK
      eKL := T₁_raw.eKL
      eME := T₁_raw.eME
      eEL := T₁_raw.eEL
      eML := T₁_raw.eML
      hp_prime := T₁_raw.hp_prime
      hp_odd := T₁_raw.hp_odd
      hd_pos := by norm_num
      hp_ndvd := by norm_num
      galML := T₁_raw.galML
      galMK := T₁_raw.galMK
      finrank_ME := T₁_raw.finrank_ME
      finrank_KL := T₁_raw.finrank_KL
      finrank_MK := hfinrank_K₁K
      coreFree := T₁_raw.coreFree }
  let χ₁ := χ.baseChange (inc (le_sup_left : E ≤ E ⊔ K₁))
  have hχ₁_EL : χ₁.baseChange (inc T₁.eEL) = χ.baseChange (inc T.eEL) := by
    dsimp [χ₁]; rw [← CFT.Hecke.baseChange_comp]; rfl
  have hdegL₁ : ∀ (v₁ : FinPlace K₁), v₁.resPrime ∉ S_bad →
      (letI := incAlg T₁.eML
        ∑ w ∈ Artin.above T₁.eML v₁, w.relF (inc T₁.eML) = Module.finrank K₁ L) := fun v₁ hv₁ =>
    above_unramified_relF_sum_subextension eMK₁ (eK₁K.trans T.eKL) (v₁.comap (inc eMK₁))
      ((Subsingleton.elim (eMK₁.trans (eK₁K.trans T.eKL)) T.eML) ▸
        hdegL (v₁.comap (inc eMK₁)) (by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]))
      ((Artin.mem_above eMK₁ _).mpr rfl)
  have hχ₁ : ∀ (v₁ : FinPlace K₁), v₁.resPrime ∉ S_bad →
      ∀ u' ∈ Artin.above T₁.eME v₁, χ₁.Unramified u' :=
    T.unramified_baseChange_compositum eMK₁ eK₁K S_bad χ hχ
  have hbc₁' : ∀ (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T₁.eMK v₁,
        (B₁ v₁ hv₁).baseChange (inc T₁.eMK) v_K =
          (T₁.targetSatake χ₁ v₁ (hdegL₁ v₁ hv₁) (hχ₁ v₁ hv₁)).baseChange (inc T₁.eMK) v_K := by
    intro v₁ hv₁ v_K hv_K
    let v := v₁.comap (inc eMK₁)
    have hv : v.resPrime ∉ S_bad := by rwa [FinPlace.resPrime_comap (inc eMK₁) v₁]
    have hv₁_ab : v₁ ∈ Artin.above eMK₁ v := (Artin.mem_above eMK₁ v).mpr rfl
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₁ := (above_relF_sum_of_tower_unramified (le_sup_right : K₁ ≤ E ⊔ K₁)
      (sup_le T.eEL (eK₁K.trans T.eKL)) v₁ (hdegL₁ v₁ hv₁)).2
    have hcomp_sat :
        (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁ =
          T₁.targetSatake χ₁ v₁ (hdegL₁ v₁ hv₁) (hχ₁ v₁ hv₁) :=
      T.baseChange_induceUnramifiedHecke_compositum eMK₁ eK₁K v (hdegL v hv) hdegE_v hv₁_ab
        χ (hχ v hv) hdegE₁ (hχ₁ v₁ hv₁)
    rw [hbc₁ v₁ hv₁ v_K hv_K, ← hcomp_sat, baseChange_trans_satake eMK₁ eK₁K hv_K]
  have hStep1 := (T₁.global_descent_satake_eq_metacyclic_cubic_quadratic S_bad χ₁ hdegL₁ hχ₁
    σ₀ hσ₀_ne (by rwa [hχ₁_EL]) (by rwa [hχ₁_EL]) B₁ hbc₁' hdet₁
    hη₁ hσ₁₁ U₁ hU₁_mero hU₁_ana hU₁_exp q_bad₁ hq_bad₁ f_bad₁ u_bad₁ hae_nz₁
    E_arch₁ c₀₁ hc₀₁ hE_arch₁ b₀₁ hFE_arch₁).1
  have hgal_inv :
      ∀ (τ : letI := incAlg eMK₁; Gal(K₁/M)) (v₁ : FinPlace K₁) (hv₁ : v₁.resPrime ∉ S_bad),
        (letI := incAlg eMK₁; B₁ (τ • v₁) (by rwa [FinPlace.resPrime_smul])) = B₁ v₁ hv₁ :=
    fun τ v₁ hv₁ =>
      T.intermediate_step_galois_invariance_satake eMK₁ eK₁K S_bad χ hdegL hχ hχ₁ B₁ hStep1
        τ v₁ hv₁
  have hbc₂' : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₁ ∈ Artin.above eMK₁ v,
        (B v hv).baseChange (inc eMK₁) v₁ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁ := by
    intro v hv v₁ hv₁
    have hcom : v₁.comap (inc eMK₁) = v := (Artin.mem_above eMK₁ v).mp hv₁
    have hv₁_nb : v₁.resPrime ∉ S_bad := by
      rwa [← FinPlace.resPrime_comap (inc eMK₁) v₁, hcom]
    rw [hbc₂ v hv v₁ hv₁, hStep1 v₁ hv₁_nb]
    have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
    have hdegE₁ := (above_relF_sum_of_tower_unramified (le_sup_right : K₁ ≤ E ⊔ K₁)
      (sup_le T.eEL (eK₁K.trans T.eKL)) v₁ (hdegL₁ v₁ hv₁_nb)).2
    exact (T.baseChange_induceUnramifiedHecke_compositum eMK₁ eK₁K v (hdegL v hv) hdegE_v hv₁
      χ (hχ v hv) hdegE₁ (hχ₁ v₁ hv₁_nb)).symm
  have hStep2 := (T.global_descent_satake_eq_agl1Seven_quadratic eMK₁ eK₁K hfinrank_MK₁
    hfinrank_K₁K S_bad χ hdegL hχ σ₀ hσ₀_ne hχ_nontriv hrel2 B hbc₂' hdet₂
    hη₂ hσ₁₂ U₂ hU₂_mero hU₂_ana hU₂_exp q_bad₂ hq_bad₂ f_bad₂ u_bad₂ hae_nz₂
    E_arch₂ c₀₂ hc₀₂ hE_arch₂ b₀₂ hFE_arch₂).1
  exact ⟨hgal_inv, hStep2⟩

end MetacyclicTower

end FullTowerAssembly

end TruthMines.NonNormalPrimeAutomorphicInduction

end
