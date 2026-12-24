/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.NonNormalPrimeAutomorphicInduction.GlobalMetacyclicDescent
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation
import TruthMines.Core.NumberTheory.Arith.Artin.CoindCharacter
import TruthMines.Core.NumberTheory.Arith.Artin.GaloisAPI
import Mathlib.GroupTheory.GroupAction.Quotient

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

end TruthMines.NonNormalPrimeAutomorphicInduction

end
