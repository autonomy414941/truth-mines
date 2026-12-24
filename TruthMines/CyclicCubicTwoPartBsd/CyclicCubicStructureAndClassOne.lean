module

public import TruthMines.CyclicCubicTwoPartBsd.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Galois Structure, Gauss-Period Integral Basis, Prime Inertness, and Class Number One for `CyclicCubicField p`

Establishes the foundational algebraic-number-theoretic structure of `CyclicCubicField p`
(`p` prime, `p % 3 = 1`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial Algebra Module NumberField IsCyclotomicExtension IntermediateField Matrix
open scoped BigOperators Classical

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Galois Structure, Degree `3`, and Total Reality of `CyclicCubicField p` -/

section GaloisAndTotallyReal

theorem prime_gt_three_of_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    3 < p := by
  by_contra hle
  push Not at hle
  interval_cases p <;> simp_all [Nat.Prime]

theorem three_dvd_sub_one_of_mod_three_eq_one {p : ℕ} (hp3 : p % 3 = 1) :
    3 ∣ p - 1 := by
  omega

instance instIsCyclotomicExtensionCyclotomicFieldRat (p : ℕ) [NeZero p] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := by
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne p)⟩
  exact CyclotomicField.isCyclotomicExtension p ℚ

instance instIsGaloisCyclotomicFieldRat (p : ℕ) [NeZero p] :
    IsGalois ℚ (CyclotomicField p ℚ) :=
  IsCyclotomicExtension.isGalois {p} ℚ (CyclotomicField p ℚ)

instance instIsMulCommutativeGalCyclotomicFieldRat (p : ℕ) [NeZero p] :
    IsMulCommutative (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) :=
  IsCyclotomicExtension.isMulCommutative {p} ℚ (CyclotomicField p ℚ)

instance instNormalCubicPowerGaloisSubgroup (p : ℕ) [NeZero p] :
    (cubicPowerGaloisSubgroup p).Normal :=
  Subgroup.normal_of_isMulCommutative (cubicPowerGaloisSubgroup p)

instance instIsGaloisCyclicCubicField (p : ℕ) [NeZero p] :
    IsGalois ℚ (CyclicCubicField p) :=
  IsGalois.of_fixedField_normal_subgroup (cubicPowerGaloisSubgroup p)

/-- Canonical Galois isomorphism `Gal(CyclotomicField p ℚ / ℚ) ≃* (ZMod p)ˣ` for prime `p`. -/
def galCyclotomicEquivZModUnits (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) ≃* (ZMod p)ˣ :=
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ)
    (Polynomial.cyclotomic.irreducible_rat hp.out.pos)

/-- Subgroup `{u³ | u : (ZMod p)ˣ} ≤ (ZMod p)ˣ` of cubic residues modulo `p`. -/
def cubicPowerZModSubgroup (p : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range

theorem map_cubicPowerGaloisSubgroup (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (cubicPowerGaloisSubgroup p).map (galCyclotomicEquivZModUnits p).toMonoidHom =
      cubicPowerZModSubgroup p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [cubicPowerGaloisSubgroup, MonoidHom.map_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨galCyclotomicEquivZModUnits p σ, (map_pow (galCyclotomicEquivZModUnits p) σ 3).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine Subgroup.subset_closure ⟨((galCyclotomicEquivZModUnits p).symm v) ^ 3,
      ⟨(galCyclotomicEquivZModUnits p).symm v, rfl⟩, ?_⟩
    change galCyclotomicEquivZModUnits p (((galCyclotomicEquivZModUnits p).symm v) ^ 3) = v ^ 3
    rw [map_pow, MulEquiv.apply_symm_apply]

theorem index_cubicPowerZModSubgroup (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    (cubicPowerZModSubgroup p).index = 3 := by
  unfold cubicPowerZModSubgroup
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out]
  exact Nat.gcd_eq_right (three_dvd_sub_one_of_mod_three_eq_one hp3)

theorem card_cubicPowerZModSubgroup (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    Nat.card (cubicPowerZModSubgroup p) = (p - 1) / 3 := by
  have hmul := (cubicPowerZModSubgroup p).card_mul_index
  rw [index_cubicPowerZModSubgroup p hp3, Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hmul
  omega

theorem index_cubicPowerGaloisSubgroup (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (cubicPowerGaloisSubgroup p).index = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let f := (galCyclotomicEquivZModUnits p).toMonoidHom
  have hf_inj : Function.Injective f := (galCyclotomicEquivZModUnits p).injective
  have hf_surj : Function.Surjective f := (galCyclotomicEquivZModUnits p).surjective
  have hcomap :
      cubicPowerGaloisSubgroup p = (cubicPowerZModSubgroup p).comap f := by
    rw [← map_cubicPowerGaloisSubgroup p]
    exact (Subgroup.comap_map_eq_self_of_injective hf_inj (cubicPowerGaloisSubgroup p)).symm
  rw [hcomap, Subgroup.index_comap_of_surjective (cubicPowerZModSubgroup p) hf_surj]
  exact index_cubicPowerZModSubgroup p hp3

/-- For every prime `p` with `p % 3 = 1`, `[CyclicCubicField p : ℚ] = 3`. -/
theorem finrank_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Module.finrank ℚ (CyclicCubicField p) = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField]
  exact index_cubicPowerGaloisSubgroup p hp3

theorem card_gal_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Nat.card (CyclicCubicField p ≃ₐ[ℚ] CyclicCubicField p) = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [IsGalois.card_aut_eq_finrank, finrank_cyclicCubicField p hp3]

/-- Membership in `cubicPowerZModSubgroup p` (`p` prime, `p % 3 = 1`) is equivalent to
`u ^ ((p - 1) / 3) = 1`. -/
theorem mem_cubicPowerZModSubgroup_iff_pow_eq_one (p : ℕ) [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) (u : (ZMod p)ˣ) :
    u ∈ cubicPowerZModSubgroup p ↔ u ^ ((p - 1) / 3) = 1 := by
  have hdvd : 3 ∣ p - 1 := three_dvd_sub_one_of_mod_three_eq_one hp3
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  constructor
  · rintro ⟨v, rfl⟩
    change (v ^ 3) ^ ((p - 1) / 3) = 1
    rw [← pow_mul, Nat.mul_div_cancel' hdvd, ← hcard, pow_card_eq_one]
  · intro hu
    obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers
        (fun x ↦ let ⟨k, hk⟩ := hg x; ⟨k, by simpa using hk⟩),
        Nat.card_eq_fintype_card, hcard]
    obtain ⟨k, rfl⟩ := hg u
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord] at hu
    have hm_pos : 0 < (p - 1) / 3 := by
      have hp3' := prime_gt_three_of_mod_three_eq_one hp.out hp3
      omega
    have h3k : 3 ∣ k := by
      have hmul : 3 * ((p - 1) / 3) ∣ k * ((p - 1) / 3) := by
        rwa [Nat.mul_div_cancel' hdvd]
      exact (Nat.mul_dvd_mul_iff_right hm_pos).mp hmul
    obtain ⟨r, rfl⟩ := h3k
    refine ⟨g ^ r, ?_⟩
    change (g ^ r) ^ 3 = g ^ (3 * r)
    rw [← pow_mul, mul_comm]

/-- For every prime `p` with `p % 3 = 1`, `CyclicCubicField p` is totally real. -/
theorem isTotallyReal_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.IsTotallyReal (CyclicCubicField p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : 2 < p := lt_trans (by decide : 2 < 3) (prime_gt_three_of_mod_three_eq_one hp.out hp3)
  have : NumberField.IsCMField (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField p ℚ) (S := {p}) ⟨p, rfl, hp2⟩
  let τ_cm := NumberField.IsCMField.complexConj (CyclotomicField p ℚ)
  let τ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ := τ_cm.restrictScalars ℚ
  have hτ2 : τ ^ 2 = 1 := by
    ext x
    change τ_cm (τ_cm x) = x
    exact NumberField.IsCMField.complexConj_apply_apply (CyclotomicField p ℚ) x
  have hτ_mem : τ ∈ cubicPowerGaloisSubgroup p := by
    have h3 : τ ^ 3 = τ := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, hτ2, one_mul]
    rw [← h3]
    exact Subgroup.subset_closure ⟨τ, rfl⟩
  let E : IntermediateField ℚ (CyclotomicField p ℚ) :=
    IntermediateField.fixedField (cubicPowerGaloisSubgroup p)
  have hle : E.toSubfield ≤ NumberField.maximalRealSubfield (CyclotomicField p ℚ) := by
    intro x hx
    rw [← NumberField.IsCMField.complexConj_eq_self_iff]
    exact (IntermediateField.mem_fixedField_iff (cubicPowerGaloisSubgroup p) x).mp hx τ hτ_mem
  change NumberField.IsTotallyReal E.toSubfield
  exact NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr hle

theorem nrComplexPlaces_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.InfinitePlace.nrComplexPlaces (CyclicCubicField p) = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := isTotallyReal_cyclicCubicField p hp3
  exact NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (CyclicCubicField p)

theorem nrRealPlaces_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.InfinitePlace.nrRealPlaces (CyclicCubicField p) = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := isTotallyReal_cyclicCubicField p hp3
  rw [← NumberField.IsTotallyReal.finrank (CyclicCubicField p),
    finrank_cyclicCubicField p hp3]

theorem card_infinitePlace_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Fintype.card (NumberField.InfinitePlace (CyclicCubicField p)) = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    nrRealPlaces_cyclicCubicField p hp3, nrComplexPlaces_cyclicCubicField p hp3]

end GaloisAndTotallyReal

/-! ## Section 2: Gauss-Period Normal Integral Basis `(η₀, η₁, η₂)` and `discr = p²` -/

section GaussPeriodBasisAndDiscr

/-- Chosen cyclic generator of `(ZMod p)ˣ` for prime `p`. -/
def zmodPrimitiveRoot (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ :=
  (IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)).choose

theorem zmodPrimitiveRoot_powers (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    u ∈ Submonoid.powers (zmodPrimitiveRoot p) :=
  (IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)).choose_spec u

theorem orderOf_zmodPrimitiveRoot (p : ℕ) [hp : Fact p.Prime] :
    orderOf (zmodPrimitiveRoot p) = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers
    (fun u ↦ let ⟨k, hk⟩ := zmodPrimitiveRoot_powers p u; ⟨k, by simpa using hk⟩),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

/-- The `i`-th coset `(zmodPrimitiveRoot p)^i · cubicPowerZModSubgroup p` inside `(ZMod p)ˣ`
(`i : Fin 3`). -/
def cubicCosetFinset (p : ℕ) [Fact p.Prime] (i : Fin 3) : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun u : (ZMod p)ˣ ↦
    ((zmodPrimitiveRoot p) ^ (i : ℕ))⁻¹ * u ∈ cubicPowerZModSubgroup p

theorem mem_cubicCosetFinset_iff (p : ℕ) [Fact p.Prime] (i : Fin 3) (u : (ZMod p)ˣ) :
    u ∈ cubicCosetFinset p i ↔
      ((zmodPrimitiveRoot p) ^ (i : ℕ))⁻¹ * u ∈ cubicPowerZModSubgroup p := by
  simp [cubicCosetFinset]

theorem card_cubicCosetFinset (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (i : Fin 3) :
    (cubicCosetFinset p i).card = (p - 1) / 3 := by
  let H : Finset (ZMod p)ˣ := Finset.univ.filter fun v : (ZMod p)ˣ ↦ v ∈ cubicPowerZModSubgroup p
  have hH : H.card = (p - 1) / 3 := by
    have hc := card_cubicPowerZModSubgroup p hp3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc
  rw [← hH]
  refine Finset.card_bij (fun u _ ↦ ((zmodPrimitiveRoot p) ^ (i : ℕ))⁻¹ * u)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_cubicCosetFinset_iff p i u).mp hu⟩)
    (fun u₁ _ u₂ _ h ↦ mul_left_cancel h)
    (fun v hv ↦ ⟨(zmodPrimitiveRoot p) ^ (i : ℕ) * v,
      (mem_cubicCosetFinset_iff p i _).mpr
        (by simpa [inv_mul_cancel_left] using (Finset.mem_filter.mp hv).2),
      inv_mul_cancel_left _ _⟩)

theorem existsUnique_mem_cubicCosetFinset (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : (ZMod p)ˣ) :
    ∃! i : Fin 3, u ∈ cubicCosetFinset p i := by
  obtain ⟨k, rfl⟩ := zmodPrimitiveRoot_powers p u
  dsimp only
  let i₀ : Fin 3 := ⟨k % 3, Nat.mod_lt k (by decide)⟩
  refine ⟨i₀, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    rw [mem_cubicCosetFinset_iff]
    refine ⟨(zmodPrimitiveRoot p) ^ (k / 3), ?_⟩
    change ((zmodPrimitiveRoot p) ^ (k / 3)) ^ 3 =
      ((zmodPrimitiveRoot p) ^ (k % 3))⁻¹ * (zmodPrimitiveRoot p) ^ k
    rw [eq_inv_mul_iff_mul_eq, ← pow_mul, ← pow_add, mul_comm _ 3, Nat.mod_add_div]
  · dsimp only at hj
    rw [mem_cubicCosetFinset_iff, mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3] at hj
    have hdvd3 : 3 ∣ p - 1 := three_dvd_sub_one_of_mod_three_eq_one hp3
    have hm_pos : 0 < (p - 1) / 3 := by
      have := prime_gt_three_of_mod_three_eq_one hp.out hp3
      omega
    have hpow : (zmodPrimitiveRoot p) ^ ((j : ℕ) * ((p - 1) / 3)) =
        (zmodPrimitiveRoot p) ^ (k * ((p - 1) / 3)) := by
      have h1 : (((zmodPrimitiveRoot p) ^ (j : ℕ))⁻¹ * (zmodPrimitiveRoot p) ^ k) ^ ((p - 1) / 3) =
          (((zmodPrimitiveRoot p) ^ (j : ℕ)) ^ ((p - 1) / 3))⁻¹ *
            ((zmodPrimitiveRoot p) ^ k) ^ ((p - 1) / 3) := by
        rw [mul_pow, inv_pow]
      rw [h1, inv_mul_eq_one] at hj
      simpa only [← pow_mul] using hj
    have hmod : (j : ℕ) * ((p - 1) / 3) ≡ k * ((p - 1) / 3) [MOD p - 1] := by
      have hord := pow_eq_pow_iff_modEq.mp hpow
      rwa [orderOf_zmodPrimitiveRoot p] at hord
    have hmod3 : (j : ℕ) % 3 = k % 3 := by
      set m : ℕ := (p - 1) / 3
      have hEq : 3 * m = p - 1 := Nat.mul_div_cancel' hdvd3
      have hm_eq : ((j : ℕ) * m) % (m * 3) = (k * m) % (m * 3) := by
        simpa [Nat.ModEq, ← hEq, mul_comm 3 m] using hmod
      rw [mul_comm m 3, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hm_eq
      exact Nat.eq_of_mul_eq_mul_right hm_pos hm_eq
    ext
    dsimp [i₀]
    rw [← hmod3, Nat.mod_eq_of_lt j.isLt]

theorem disjoint_cubicCosetFinset (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (cubicCosetFinset p i) (cubicCosetFinset p j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  obtain ⟨_, _, huniq⟩ := existsUnique_mem_cubicCosetFinset p hp3 u
  exact hij ((huniq i hui).trans (huniq j huj).symm)

theorem neg_mem_cubicCosetFinset_iff (p : ℕ) [Fact p.Prime] (i : Fin 3) (u : (ZMod p)ˣ) :
    -u ∈ cubicCosetFinset p i ↔ u ∈ cubicCosetFinset p i := by
  have hneg1 : (-1 : (ZMod p)ˣ) ∈ cubicPowerZModSubgroup p :=
    ⟨-1, by
      change (-1 : (ZMod p)ˣ) ^ 3 = -1
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, neg_one_sq, one_mul]⟩
  rw [mem_cubicCosetFinset_iff, mem_cubicCosetFinset_iff]
  have hfac : ((zmodPrimitiveRoot p) ^ (i : ℕ))⁻¹ * (-u) =
      (-1 : (ZMod p)ˣ) * (((zmodPrimitiveRoot p) ^ (i : ℕ))⁻¹ * u) := by
    simp
  rw [hfac]
  exact Subgroup.mul_mem_cancel_left (cubicPowerZModSubgroup p) hneg1

theorem mul_mem_cubicCosetFinset_iff (p : ℕ) [Fact p.Prime]
    {c i : Fin 3} {w : (ZMod p)ˣ} (hw : w ∈ cubicCosetFinset p c) (u : (ZMod p)ˣ) :
    w * u ∈ cubicCosetFinset p ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ ↔
      u ∈ cubicCosetFinset p i := by
  rw [mem_cubicCosetFinset_iff] at hw ⊢
  rw [mem_cubicCosetFinset_iff]
  set g := zmodPrimitiveRoot p
  let q : ℕ := ((i : ℕ) + (c : ℕ)) / 3
  have hdiv : ((i : ℕ) + (c : ℕ)) % 3 + 3 * q = (i : ℕ) + (c : ℕ) := Nat.mod_add_div _ 3
  have hg3 : (g ^ q) ^ 3 ∈ cubicPowerZModSubgroup p := ⟨g ^ q, rfl⟩
  have hrel : (g ^ (((i : ℕ) + (c : ℕ)) % 3))⁻¹ * (w * u) =
      (g ^ q) ^ 3 * ((g ^ (c : ℕ))⁻¹ * w) * ((g ^ (i : ℕ))⁻¹ * u) := by
    have hpow : g ^ ((i : ℕ) + (c : ℕ)) = g ^ (((i : ℕ) + (c : ℕ)) % 3) * (g ^ q) ^ 3 := by
      conv_lhs => rw [← hdiv]
      rw [pow_add, mul_comm 3 q, pow_mul]
    have hpow_inv : (g ^ (((i : ℕ) + (c : ℕ)) % 3))⁻¹ =
        (g ^ q) ^ 3 * (g ^ (i : ℕ))⁻¹ * (g ^ (c : ℕ))⁻¹ := by
      rw [inv_eq_iff_mul_eq_one]
      calc (g ^ (((i : ℕ) + (c : ℕ)) % 3)) * ((g ^ q) ^ 3 * (g ^ (i : ℕ))⁻¹ * (g ^ (c : ℕ))⁻¹)
          = (g ^ (((i : ℕ) + (c : ℕ)) % 3) * (g ^ q) ^ 3) * ((g ^ (i : ℕ))⁻¹ * (g ^ (c : ℕ))⁻¹) := by
              simp only [mul_assoc]
        _ = g ^ ((i : ℕ) + (c : ℕ)) * (g ^ ((i : ℕ) + (c : ℕ)))⁻¹ := by
              rw [← hpow]
              congr 1
              rw [pow_add, _root_.mul_inv_rev, mul_comm]
        _ = 1 := mul_inv_cancel _
    rw [hpow_inv]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hrel]
  exact Subgroup.mul_mem_cancel_left (cubicPowerZModSubgroup p)
    (Subgroup.mul_mem _ hg3 hw)

private theorem pow_eq_of_mod_eq {M : Type*} [CommMonoid M] {ζ : M} {p : ℕ}
    (hζ : ζ ^ p = 1) {a b : ℕ} (h : a % p = b % p) : ζ ^ a = ζ ^ b := by
  have ha : ζ ^ a = ζ ^ (a % p) := by
    conv_lhs => rw [← Nat.div_add_mod a p]
    rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  have hb : ζ ^ b = ζ ^ (b % p) := by
    conv_lhs => rw [← Nat.div_add_mod b p]
    rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [ha, hb, h]

/-- Raw `i`-th cubic Gauss period `∑_{u ∈ C_i} ζ^u ∈ CyclotomicField p ℚ`. -/
def gaussPeriodRaw (p : ℕ) [hp : Fact p.Prime] (i : Fin 3) : CyclotomicField p ℚ :=
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  ∑ u ∈ cubicCosetFinset p i,
    (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ ((u : ZMod p).val)

theorem aut_zeta_pow_unit (p : ℕ) [hp : Fact p.Prime]
    (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) (u : (ZMod p)ˣ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    σ ((IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ ((u : ZMod p).val)) =
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^
        ((((galCyclotomicEquivZModUnits p σ) * u : (ZMod p)ˣ) : ZMod p).val) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set ζ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ : IsPrimitiveRoot ζ p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  set w := galCyclotomicEquivZModUnits p σ
  have hσζ : σ ζ = ζ ^ ((w : ZMod p).val) :=
    (hζ.autToPow_spec ℚ σ).symm
  rw [map_pow, hσζ, ← pow_mul]
  refine pow_eq_of_mod_eq hζ.pow_eq_one ?_
  rw [Units.val_mul, ZMod.val_mul]
  exact (Nat.mod_mod _ _).symm

theorem aut_gaussPeriodRaw (p : ℕ) [hp : Fact p.Prime]
    {c : Fin 3} (σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ)
    (hσ : galCyclotomicEquivZModUnits p σ ∈ cubicCosetFinset p c) (i : Fin 3) :
    gaussPeriodRaw p ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ =
      σ (gaussPeriodRaw p i) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set w := galCyclotomicEquivZModUnits p σ
  unfold gaussPeriodRaw
  rw [map_sum]
  symm
  refine Finset.sum_bij (fun u _ ↦ w * u)
    (fun u hu ↦ (mul_mem_cubicCosetFinset_iff p hσ u).mpr hu)
    (fun u₁ _ u₂ _ h ↦ mul_left_cancel h)
    (fun v hv ↦ ⟨w⁻¹ * v,
      (mul_mem_cubicCosetFinset_iff p hσ (w⁻¹ * v)).mp (by simpa using hv),
      mul_inv_cancel_left _ _⟩)
    (fun u _ ↦ aut_zeta_pow_unit p σ u)

theorem gaussPeriodRaw_mem_cyclicCubicField (p : ℕ) [hp : Fact p.Prime]
    (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    gaussPeriodRaw p i ∈ IntermediateField.fixedField (cubicPowerGaloisSubgroup p) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hw_mem : galCyclotomicEquivZModUnits p σ ∈ cubicCosetFinset p 0 := by
    rw [mem_cubicCosetFinset_iff]
    simp only [Fin.val_zero, pow_zero, inv_one, one_mul]
    rw [← map_cubicPowerGaloisSubgroup p]
    exact Subgroup.mem_map_of_mem _ hσ
  have h := (aut_gaussPeriodRaw p σ hw_mem i).symm
  have hi : (⟨((i : ℕ) + (0 : Fin 3)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i := by
    ext
    simp [Nat.mod_eq_of_lt i.isLt]
  rwa [hi] at h

/-- The `i`-th cubic Gauss period `η_i ∈ CyclicCubicField p` (`i : Fin 3`). -/
def gaussPeriod (p : ℕ) [hp : Fact p.Prime] (_hp3 : p % 3 = 1) (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    CyclicCubicField p :=
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  ⟨gaussPeriodRaw p i, gaussPeriodRaw_mem_cyclicCubicField p i⟩

theorem isIntegral_gaussPeriod (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    IsIntegral ℤ (gaussPeriod p hp3 i) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hint_raw : IsIntegral ℤ (gaussPeriodRaw p i) :=
    IsIntegral.sum _ fun u _ ↦ (hζ.isIntegral hp.out.pos).pow _
  let E : IntermediateField ℚ (CyclotomicField p ℚ) :=
    IntermediateField.fixedField (cubicPowerGaloisSubgroup p)
  exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) Subtype.val_injective).mp hint_raw

/-- The `i`-th cubic Gauss period `η_i ∈ 𝓞 (CyclicCubicField p)` (`i : Fin 3`). -/
def gaussPeriodInt (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    𝓞 (CyclicCubicField p) :=
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  ⟨gaussPeriod p hp3 i, isIntegral_gaussPeriod p hp3 i⟩

theorem sum_zeta_units_eq_neg_one (p : ℕ) [hp : Fact p.Prime] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ∑ u : (ZMod p)ˣ,
      (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ ((u : ZMod p).val) = -1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set ζ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ : IsPrimitiveRoot ζ p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hgeom : ∑ k ∈ Finset.range p, ζ ^ k = 0 :=
    hζ.geom_sum_eq_zero hp.out.one_lt
  rw [Finset.sum_range_eq_add_Ico _ hp.out.pos, pow_zero] at hgeom
  have hbij : ∑ u : (ZMod p)ˣ, ζ ^ ((u : ZMod p).val) = ∑ k ∈ Finset.Ico 1 p, ζ ^ k := by
    refine Finset.sum_bij (fun u _ ↦ (u : ZMod p).val)
      (fun u _ ↦ Finset.mem_Ico.mpr
        ⟨ZMod.val_pos.mpr u.ne_zero, (u : ZMod p).val_lt⟩)
      (fun u₁ _ u₂ _ h ↦ Units.ext (ZMod.val_injective p h))
      (fun k hk ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
    refine ⟨Units.mk0 (k : ZMod p) hk_ne, Finset.mem_univ _, ?_⟩
    dsimp only [Units.val_mk0]
    exact ZMod.val_natCast_of_lt hkp
  rw [hbij]
  exact eq_neg_of_add_eq_zero_right hgeom

theorem sum_gaussPeriod_eq_neg_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    gaussPeriod p hp3 0 + gaussPeriod p hp3 1 + gaussPeriod p hp3 2 = -1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  ext
  change gaussPeriodRaw p 0 + gaussPeriodRaw p 1 + gaussPeriodRaw p 2 = -1
  have hunion :
      (Finset.univ : Finset (Fin 3)).biUnion (cubicCosetFinset p) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨i, hi, _⟩ := existsUnique_mem_cubicCosetFinset p hp3 u
    exact ⟨i, hi⟩
  have hsum :
      ∑ i : Fin 3, gaussPeriodRaw p i =
        ∑ u : (ZMod p)ˣ,
          (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ ((u : ZMod p).val) := by
    unfold gaussPeriodRaw
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ disjoint_cubicCosetFinset p hp3 hij), hunion]
  rw [Fin.sum_univ_three] at hsum
  exact hsum.trans (sum_zeta_units_eq_neg_one p)

private theorem trace_algEquiv_apply {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃ₐ[R] S) (x : S) :
    Algebra.trace R S (σ x) = Algebra.trace R S x := by
  rw [Algebra.trace_apply, Algebra.trace_apply]
  have hconj : Algebra.lmul R S (σ x) = σ.toLinearEquiv.conj (Algebra.lmul R S x) := by
    ext y
    change σ x * y = σ (x * σ.symm y)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

theorem trace_cyclotomic_zeta_pow_unit (p : ℕ) [hp : Fact p.Prime] (u : (ZMod p)ˣ) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Algebra.trace ℚ (CyclotomicField p ℚ)
      ((IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ ((u : ZMod p).val)) = -1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set ζ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ : IsPrimitiveRoot ζ p :=
    IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  have hall : ∀ v : (ZMod p)ˣ,
      Algebra.trace ℚ (CyclotomicField p ℚ) (ζ ^ ((v : ZMod p).val)) =
        Algebra.trace ℚ (CyclotomicField p ℚ) ζ := by
    intro v
    let σ := (galCyclotomicEquivZModUnits p).symm v
    have hσ : σ ζ = ζ ^ ((v : ZMod p).val) := by
      have h1 := (hζ.autToPow_spec ℚ σ).symm
      have h2 : (galCyclotomicEquivZModUnits p) σ = v := MulEquiv.apply_symm_apply _ v
      exact h1.trans (congrArg (fun w : (ZMod p)ˣ ↦ ζ ^ ((w : ZMod p).val)) h2)
    rw [← hσ, trace_algEquiv_apply]
  have hsum := congrArg (Algebra.trace ℚ (CyclotomicField p ℚ)) (sum_zeta_units_eq_neg_one p)
  have htr1 : Algebra.trace ℚ (CyclotomicField p ℚ) 1 = ((p - 1 : ℕ) : ℚ) := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := CyclotomicField p ℚ) (1 : ℚ)
    rw [map_one, IsCyclotomicExtension.Rat.finrank p, Nat.totient_prime hp.out,
      nsmul_eq_mul, mul_one] at h1
    exact h1
  rw [map_sum, map_neg, htr1] at hsum
  rw [Finset.sum_congr rfl fun v _ ↦ hall v] at hsum
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime hp.out, nsmul_eq_mul] at hsum
  have hp1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
    have := hp.out.one_lt
    exact Nat.cast_ne_zero.mpr (by omega)
  have htr : Algebra.trace ℚ (CyclotomicField p ℚ) ζ = -1 := by
    apply mul_left_cancel₀ hp1_ne
    linarith
  exact (hall u).trans htr

theorem trace_cyclicCubic_gaussPeriod_mul (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (i j : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Algebra.trace ℚ (CyclicCubicField p) (gaussPeriod p hp3 i * gaussPeriod p hp3 j) =
      if i = j then (2 * (((p - 1) / 3 : ℕ) : ℚ) + 1) else -(((p - 1) / 3 : ℕ) : ℚ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set m : ℕ := (p - 1) / 3
  have hm3 : 3 * m = p - 1 := Nat.mul_div_cancel' (three_dvd_sub_one_of_mod_three_eq_one hp3)
  have hm_pos : 0 < m := by
    have := prime_gt_three_of_mod_three_eq_one hp.out hp3
    omega
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let K := CyclicCubicField p
  let L := CyclotomicField p ℚ
  have hfinKL : Module.finrank K L = m := by
    have hmul := Module.finrank_mul_finrank ℚ K L
    rw [finrank_cyclicCubicField p hp3, IsCyclotomicExtension.Rat.finrank p L,
      Nat.totient_prime hp.out, ← hm3] at hmul
    omega
  have htr_tower : ∀ y : K,
      (m : ℚ) * Algebra.trace ℚ K y = Algebra.trace ℚ L (algebraMap K L y) := by
    intro y
    rw [← Algebra.trace_trace (R := ℚ) (S := K) (T := L), Algebra.trace_algebraMap, hfinKL,
      map_nsmul, nsmul_eq_mul]
  apply mul_left_cancel₀ hm_ne
  rw [htr_tower]
  set ζ := IsCyclotomicExtension.zeta p ℚ L
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
  have hmap : algebraMap K L (gaussPeriod p hp3 i * gaussPeriod p hp3 j) =
      ∑ u ∈ cubicCosetFinset p i, ∑ v ∈ cubicCosetFinset p j,
        ζ ^ (((u : ZMod p) + (v : ZMod p)).val) := by
    change gaussPeriodRaw p i * gaussPeriodRaw p j = _
    unfold gaussPeriodRaw
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← pow_add]
    refine pow_eq_of_mod_eq hζ.pow_eq_one ?_
    rw [ZMod.val_add]
    exact (Nat.mod_mod _ _).symm
  have htr1 : Algebra.trace ℚ L 1 = 3 * (m : ℚ) := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := L) (1 : ℚ)
    rw [map_one, IsCyclotomicExtension.Rat.finrank p L, Nat.totient_prime hp.out, ← hm3,
      nsmul_eq_mul, mul_one] at h1
    exact h1.trans (by push_cast; ring)
  have hterm : ∀ (u v : (ZMod p)ˣ),
      Algebra.trace ℚ L (ζ ^ (((u : ZMod p) + (v : ZMod p)).val)) =
        if v = -u then (3 * (m : ℚ)) else -1 := by
    intro u v
    split_ifs with hvu
    · rw [hvu]
      have h0 : (u : ZMod p) + ((-u : (ZMod p)ˣ) : ZMod p) = 0 := by simp
      rw [h0, ZMod.val_zero, pow_zero, htr1]
    · have hne0 : (u : ZMod p) + (v : ZMod p) ≠ 0 := by
        intro h0
        apply hvu
        ext
        simpa using eq_neg_of_add_eq_zero_right h0
      let w : (ZMod p)ˣ := Units.mk0 ((u : ZMod p) + (v : ZMod p)) hne0
      have hw : (w : ZMod p) = (u : ZMod p) + (v : ZMod p) := rfl
      rw [← hw]
      exact trace_cyclotomic_zeta_pow_unit p w
  rw [hmap, map_sum]
  simp_rw [map_sum, hterm]
  split_ifs with hij
  · subst hij
    have hinner : ∀ u ∈ cubicCosetFinset p i,
        (∑ v ∈ cubicCosetFinset p i, if v = -u then (3 * (m : ℚ)) else -1) = 2 * (m : ℚ) + 1 := by
      intro u hu
      have hnegu : -u ∈ cubicCosetFinset p i := (neg_mem_cubicCosetFinset_iff p i u).mpr hu
      rw [← Finset.add_sum_erase _ _ hnegu]
      simp only [↓reduceIte]
      have herase : ∑ v ∈ (cubicCosetFinset p i).erase (-u),
          (if v = -u then (3 * (m : ℚ)) else -1) =
          ∑ _v ∈ (cubicCosetFinset p i).erase (-u), (-1 : ℚ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hne : v ≠ -u := Finset.ne_of_mem_erase hv
        simp [hne]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem hnegu,
        card_cubicCosetFinset p hp3 i]
      change 3 * (m : ℚ) + (m - 1) • (-1 : ℚ) = 2 * (m : ℚ) + 1
      rw [nsmul_eq_mul, Nat.cast_sub hm_pos]
      push_cast; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_cubicCosetFinset p hp3 i, nsmul_eq_mul]
  · have hinner : ∀ u ∈ cubicCosetFinset p i,
        (∑ v ∈ cubicCosetFinset p j, if v = -u then (3 * (m : ℚ)) else -1) = -(m : ℚ) := by
      intro u hu
      have hnegu : -u ∈ cubicCosetFinset p i := (neg_mem_cubicCosetFinset_iff p i u).mpr hu
      have hnotj : -u ∉ cubicCosetFinset p j :=
        Finset.disjoint_left.mp (disjoint_cubicCosetFinset p hp3 hij) hnegu
      have hall : ∑ v ∈ cubicCosetFinset p j, (if v = -u then (3 * (m : ℚ)) else -1) =
          ∑ _v ∈ cubicCosetFinset p j, (-1 : ℚ) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hne : v ≠ -u := fun h ↦ hnotj (h ▸ hv)
        simp [hne]
      rw [hall, Finset.sum_const, card_cubicCosetFinset p hp3 j, nsmul_eq_mul]
      change (m : ℚ) * (-1) = -(m : ℚ)
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_cubicCosetFinset p hp3 i, nsmul_eq_mul]

theorem det_traceMatrix_gaussPeriod (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (Algebra.traceMatrix ℚ (gaussPeriod p hp3)).det = (p : ℚ) ^ 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set m : ℕ := (p - 1) / 3
  have hm3 : 3 * (m : ℚ) + 1 = (p : ℚ) := by
    have hnat : 3 * m + 1 = p := by
      have := prime_gt_three_of_mod_three_eq_one hp.out hp3
      have hdvd := Nat.mul_div_cancel' (three_dvd_sub_one_of_mod_three_eq_one hp3)
      omega
    exact_mod_cast hnat
  have hentry : ∀ i j : Fin 3,
      Algebra.traceMatrix ℚ (gaussPeriod p hp3) i j =
        if i = j then (2 * (m : ℚ) + 1) else -(m : ℚ) := by
    intro i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    exact trace_cyclicCubic_gaussPeriod_mul p hp3 i j
  rw [Matrix.det_fin_three]
  simp only [hentry]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, h01, h02, h10, h12, h20, h21]
  rw [← hm3]
  ring

/-- The three cubic Gauss periods `(η₀, η₁, η₂)` form a `ℚ`-basis of `CyclicCubicField p`. -/
def gaussPeriodRatBasis (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Module.Basis (Fin 3) ℚ (CyclicCubicField p) := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  have hli : LinearIndependent ℚ (gaussPeriod p hp3) := by
    by_contra hnot
    rw [Fintype.not_linearIndependent_iff] at hnot
    obtain ⟨c, hc_sum, i₀, hci₀⟩ := hnot
    have hmulVec : (Algebra.traceMatrix ℚ (gaussPeriod p hp3)).mulVec c = 0 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply]
      calc ∑ i : Fin 3, Algebra.trace ℚ (CyclicCubicField p)
            (gaussPeriod p hp3 j * gaussPeriod p hp3 i) * c i
          = Algebra.trace ℚ (CyclicCubicField p)
              (gaussPeriod p hp3 j * ∑ i : Fin 3, c i • gaussPeriod p hp3 i) := by
              rw [Finset.mul_sum, map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
        _ = 0 := by rw [hc_sum, mul_zero, map_zero]
    have hdet_ne : (Algebra.traceMatrix ℚ (gaussPeriod p hp3)).det ≠ 0 := by
      rw [det_traceMatrix_gaussPeriod p hp3]
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hc0 : c = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmulVec
    exact hci₀ (congrFun hc0 i₀)
  exact basisOfLinearIndependentOfCardEqFinrank hli (by
    rw [Fintype.card_fin, finrank_cyclicCubicField p hp3])

/-- **Normal Integral Basis & Absolute Discriminant of `CyclicCubicField p`**:
For every prime `p` with `p % 3 = 1`, `NumberField.discr (CyclicCubicField p) = (p : ℤ) ^ 2` and
the three cubic Gauss periods `gaussPeriodInt p hp3 : Fin 3 → 𝓞 (CyclicCubicField p)` form a
`ℤ`-basis of `𝓞 (CyclicCubicField p)`. -/
theorem discr_cyclicCubicField_and_isUnit_gaussPeriodToIntBasis
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.discr (CyclicCubicField p) = (p : ℤ) ^ 2 ∧
      ∃ b : Module.Basis (Fin 3) ℤ (𝓞 (CyclicCubicField p)),
        ∀ i : Fin 3, b i = gaussPeriodInt p hp3 i := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let bInt₀ := NumberField.RingOfIntegers.basis K
  let bRat₀ := NumberField.integralBasis K
  let eIdx : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank K,
        finrank_cyclicCubicField p hp3, Fintype.card_fin])
  let bInt : Module.Basis (Fin 3) ℤ (𝓞 K) := bInt₀.reindex eIdx
  let bRat : Module.Basis (Fin 3) ℚ K := bRat₀.reindex eIdx
  have hbRat_apply : ∀ j : Fin 3, bRat j = (bInt j : K) := by
    intro j
    dsimp [bRat, bInt, bRat₀, bInt₀]
    simp [NumberField.integralBasis_apply]
  let M_Z : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦ bInt.repr (gaussPeriodInt p hp3 i) j
  have hvecMul : ∀ i : Fin 3,
      gaussPeriod p hp3 i = ∑ j : Fin 3, (M_Z i j : ℚ) • bRat j := by
    intro i
    have hrepr := (bInt.sum_repr (gaussPeriodInt p hp3 i)).symm
    have hcoe := congrArg (algebraMap (𝓞 K) K) hrepr
    change (gaussPeriod p hp3 i : K) = _ at hcoe
    rw [hcoe, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbRat_apply j]
    change algebraMap (𝓞 K) K ((M_Z i j) • bInt j) = (M_Z i j : ℚ) • (bInt j : K)
    rw [zsmul_eq_mul, map_mul, map_intCast, ← Rat.cast_intCast, Rat.smul_def]
  have hdiscr_rat :
      Algebra.discr ℚ (gaussPeriod p hp3) =
        ((M_Z.det : ℤ) : ℚ) ^ 2 * Algebra.discr ℚ bRat := by
    let P_Q : Matrix (Fin 3) (Fin 3) ℚ := (Int.castRingHom ℚ).mapMatrix M_Z
    have hfn : gaussPeriod p hp3 = (P_Q.map (algebraMap ℚ K)).mulVec (bRat : Fin 3 → K) := by
      funext i
      change gaussPeriod p hp3 i =
        ∑ j : Fin 3, algebraMap ℚ K (M_Z i j : ℚ) * bRat j
      rw [hvecMul i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact Algebra.smul_def (M_Z i j : ℚ) (bRat j)
    rw [hfn, Algebra.discr_of_matrix_mulVec, ← RingHom.map_det (Int.castRingHom ℚ) M_Z,
      Int.coe_castRingHom]
  have hbRat_discr : Algebra.discr ℚ bRat = (NumberField.discr K : ℚ) := by
    dsimp [bRat]
    rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr K]
  have hdet_gauss : Algebra.discr ℚ (gaussPeriod p hp3) = ((p : ℤ) ^ 2 : ℚ) := by
    rw [Algebra.discr_def, det_traceMatrix_gaussPeriod p hp3]
    push_cast; rfl
  rw [hbRat_discr, hdet_gauss] at hdiscr_rat
  have hZ_eq : (p : ℤ) ^ 2 = M_Z.det ^ 2 * NumberField.discr K := by
    exact_mod_cast hdiscr_rat
  have hsign : 0 < NumberField.discr K := by
    have hs := NumberField.sign_discr K
    rw [nrComplexPlaces_cyclicCubicField p hp3, pow_zero] at hs
    exact Int.sign_eq_one_iff_pos.mp hs
  have hgt2 : (2 : ℤ) < |NumberField.discr K| := by
    refine NumberField.abs_discr_gt_two ?_
    rw [finrank_cyclicCubicField p hp3]
    decide
  rw [abs_of_pos hsign] at hgt2
  have hdet_natAbs : M_Z.det.natAbs = 1 := by
    have hnat_eq : p ^ 2 = M_Z.det.natAbs ^ 2 * (NumberField.discr K).natAbs := by
      have h1 := congrArg Int.natAbs hZ_eq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hdiscr_gt2 : 2 < (NumberField.discr K).natAbs := by
      omega
    have hdvd : M_Z.det.natAbs ∣ p ^ 2 :=
      ⟨M_Z.det.natAbs * (NumberField.discr K).natAbs, by linarith⟩
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
    rw [hk_eq] at hnat_eq ⊢
    interval_cases k
    · rfl
    · exfalso
      rw [pow_one] at hnat_eq
      have hp_pos : 0 < p ^ 2 := pow_pos hp.out.pos 2
      have h1 : (NumberField.discr K).natAbs = 1 := by
        nlinarith
      omega
    · exfalso
      have hp_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.out.one_lt (by decide)
      nlinarith
  have hdet_sq : M_Z.det ^ 2 = 1 := by
    rw [← Int.natAbs_sq, hdet_natAbs]
    norm_num
  have hdiscr_eq : NumberField.discr K = (p : ℤ) ^ 2 := by
    rw [hdet_sq, one_mul] at hZ_eq
    exact hZ_eq.symm
  have hM_unit : IsUnit M_Z.det :=
    Int.isUnit_iff_natAbs_eq.mpr hdet_natAbs
  have hM_mat_unit : IsUnit M_Z := (Matrix.isUnit_iff_isUnit_det M_Z).mpr hM_unit
  let N_Z : Matrix (Fin 3) (Fin 3) ℤ := ↑hM_mat_unit.unit⁻¹
  have hMN : M_Z * N_Z = 1 := hM_mat_unit.mul_val_inv
  have hNM : N_Z * M_Z = 1 := hM_mat_unit.val_inv_mul
  have hInt_sum : ∀ i : Fin 3,
      gaussPeriodInt p hp3 i = ∑ j : Fin 3, M_Z i j • bInt j := by
    intro i
    exact (bInt.sum_repr (gaussPeriodInt p hp3 i)).symm
  have hbInt_in_span : ∀ k : Fin 3,
      bInt k = ∑ i : Fin 3, N_Z k i • gaussPeriodInt p hp3 i := by
    intro k
    simp_rw [hInt_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hcoeff : ∀ j : Fin 3,
        (∑ i : Fin 3, N_Z k i • (M_Z i j • bInt j)) = (N_Z * M_Z) k j • bInt j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    simp_rw [hcoeff, hNM, Matrix.one_apply]
    simp
  have hli_Z : LinearIndependent ℤ (gaussPeriodInt p hp3) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hc_b : ∑ j : Fin 3, (∑ i : Fin 3, c i * M_Z i j) • bInt j = 0 := by
      calc ∑ j : Fin 3, (∑ i : Fin 3, c i * M_Z i j) • bInt j
          = ∑ i : Fin 3, c i • ∑ j : Fin 3, M_Z i j • bInt j := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
              exact Finset.sum_comm
        _ = ∑ i : Fin 3, c i • gaussPeriodInt p hp3 i := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [← hInt_sum i]
        _ = 0 := hc
    have hzero_j : ∀ j : Fin 3, ∑ i : Fin 3, c i * M_Z i j = 0 :=
      Fintype.linearIndependent_iff.mp bInt.linearIndependent _ hc_b
    calc c i₀
        = ∑ k : Fin 3, c k * (M_Z * N_Z) k i₀ := by
            rw [hMN]
            simp [Matrix.one_apply]
      _ = ∑ j : Fin 3, (∑ k : Fin 3, c k * M_Z k j) * N_Z j i₀ := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
      _ = 0 := by simp [hzero_j]
  have hspan_Z : ⊤ ≤ Submodule.span ℤ (Set.range (gaussPeriodInt p hp3)) := by
    rw [← bInt.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [hbInt_in_span k]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hdiscr_eq, ⟨Module.Basis.mk hli_Z hspan_Z, fun i ↦ Module.Basis.mk_apply hli_Z hspan_Z i⟩⟩

/-- Absolute discriminant formula `NumberField.discr (CyclicCubicField p) = (p : ℤ) ^ 2` for every
prime `p` with `p % 3 = 1`. -/
theorem discr_cyclicCubicField (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.discr (CyclicCubicField p) = (p : ℤ) ^ 2 :=
  (discr_cyclicCubicField_and_isUnit_gaussPeriodToIntBasis p hp3).1

/-- Explicit normal `ℤ`-basis `(η₀, η₁, η₂)` of `𝓞 (CyclicCubicField p)` formed by the three cubic
Gauss periods (`p` prime, `p % 3 = 1`). -/
def gaussPeriodIntegralBasis (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Module.Basis (Fin 3) ℤ (𝓞 (CyclicCubicField p)) :=
  (discr_cyclicCubicField_and_isUnit_gaussPeriodToIntBasis p hp3).2.choose

@[simp]
theorem gaussPeriodIntegralBasis_apply (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (i : Fin 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    gaussPeriodIntegralBasis p hp3 i = gaussPeriodInt p hp3 i :=
  (discr_cyclicCubicField_and_isUnit_gaussPeriodToIntBasis p hp3).2.choose_spec i

theorem sum_gaussPeriodInt_eq_neg_one (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    gaussPeriodInt p hp3 0 + gaussPeriodInt p hp3 1 + gaussPeriodInt p hp3 2 = -1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact Subtype.ext (sum_gaussPeriod_eq_neg_one p hp3)

end GaussPeriodBasisAndDiscr

/-! ## Section 3: Prime Inertness Criterion, Infinite `q ≡ 5 (mod 24)` Inert Family, and `h(K_p) = 1` for `p ∈ {7, 13, 19}` -/

section PrimeInertnessInfiniteFamilyAndClassOne

theorem mem_span_nat_ringOfIntegers_iff_repr_dvd (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (ℓ : ℕ) (x : letI : NeZero p := ⟨hp.out.ne_zero⟩; 𝓞 (CyclicCubicField p)) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    x ∈ Ideal.span {(ℓ : 𝓞 (CyclicCubicField p))} ↔
      ∀ i : Fin 3, (ℓ : ℤ) ∣ (gaussPeriodIntegralBasis p hp3).repr x i := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let b := gaussPeriodIntegralBasis p hp3
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩ i
    have hsmul : (ℓ : 𝓞 (CyclicCubicField p)) * y = (ℓ : ℤ) • y := by
      rw [zsmul_eq_mul, Int.cast_natCast]
    rw [hsmul, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right (ℓ : ℤ) (b.repr y i)
  · intro hdvd
    let c : Fin 3 → ℤ := fun i ↦ (hdvd i).choose
    have hc : ∀ i : Fin 3, b.repr x i = (ℓ : ℤ) * c i := fun i ↦ (hdvd i).choose_spec
    refine ⟨∑ i : Fin 3, c i • b i, ?_⟩
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i, mul_smul, zsmul_eq_mul, Int.cast_natCast]

/-- Canonical inclusion `𝓞 (CyclicCubicField p) →+* 𝓞 (CyclotomicField p ℚ)`. -/
def ringOfIntegersToCyclotomic (p : ℕ) [NeZero p] :
    𝓞 (CyclicCubicField p) →+* 𝓞 (CyclotomicField p ℚ) where
  toFun x :=
    let E : IntermediateField ℚ (CyclotomicField p ℚ) :=
      IntermediateField.fixedField (cubicPowerGaloisSubgroup p)
    ⟨E.val x.1, (isIntegral_algHom_iff (E.val.restrictScalars ℤ) Subtype.val_injective).mpr x.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem pullback_span_nat_from_cyclotomic (p : ℕ) [NeZero p] {ℓ : ℕ} (hℓ0 : ℓ ≠ 0)
    (x : 𝓞 (CyclicCubicField p))
    (hx : ringOfIntegersToCyclotomic p x ∈ Ideal.span {(ℓ : 𝓞 (CyclotomicField p ℚ))}) :
    x ∈ Ideal.span {(ℓ : 𝓞 (CyclicCubicField p))} := by
  rw [Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  let K := CyclicCubicField p
  let L := CyclotomicField p ℚ
  let E : IntermediateField ℚ L := IntermediateField.fixedField (cubicPowerGaloisSubgroup p)
  have hℓK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ0
  have hℓL : (ℓ : L) ≠ 0 := Nat.cast_ne_zero.mpr hℓ0
  let q : K := (x : K) / (ℓ : K)
  have hqL : E.val q = (z : L) := by
    change E.val ((x : K) / (ℓ : K)) = (z : L)
    rw [map_div₀, map_natCast]
    have hzL : (E.val (x : K) : L) = (ℓ : L) * (z : L) :=
      congrArg (fun w : 𝓞 L ↦ (w : L)) hz
    rw [hzL, mul_div_cancel_left₀ _ hℓL]
  have hq_int : IsIntegral ℤ q := by
    refine (isIntegral_algHom_iff (E.val.restrictScalars ℤ) Subtype.val_injective).mp ?_
    change IsIntegral ℤ (E.val q)
    rw [hqL]
    exact z.2
  refine ⟨⟨q, hq_int⟩, ?_⟩
  apply Subtype.ext
  change (x : K) = (ℓ : K) * ((x : K) / (ℓ : K))
  exact (mul_div_cancel₀ (x : K) hℓK).symm

/-- **Exact Cubic-Residue Criterion for Rational Prime Inertness in `CyclicCubicField p`**:
For every prime `p` (`p % 3 = 1`) and every natural number `ℓ` (`ℓ ≠ p`), `ℓ` is an inert prime in
`CyclicCubicField p` if and only if `ℓ` is prime and `(ℓ : ZMod p) ^ ((p - 1) / 3) ≠ 1`. -/
theorem isInertPrimeInNumberField_cyclicCubic_iff (p : ℕ) [hp : Fact p.Prime]
    (hp3 : p % 3 = 1) {ℓ : ℕ} (hℓp : ℓ ≠ p) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    IsInertPrimeInNumberField (CyclicCubicField p) ℓ ↔
      ℓ.Prime ∧ (ℓ : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  unfold IsInertPrimeInNumberField
  refine ⟨fun ⟨hℓ, hprime⟩ ↦ ⟨hℓ, ?_⟩, fun ⟨hℓ, hpow_ne⟩ ↦ ⟨hℓ, ?_⟩⟩
  all_goals
    have hℓ_fact : Fact ℓ.Prime := ⟨hℓ⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hℓ_ne_zero_zmod : (ℓ : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact hℓp ((Nat.prime_dvd_prime_iff_eq hp.out hℓ).mp h0).symm
    let K := CyclicCubicField p
    let L := CyclotomicField p ℚ
    let b := gaussPeriodIntegralBasis p hp3
    let I_K : Ideal (𝓞 K) := Ideal.span {(ℓ : 𝓞 K)}
    let I_L : Ideal (𝓞 L) := Ideal.span {(ℓ : 𝓞 L)}
    let A := 𝓞 K ⧸ I_K
    let B := 𝓞 L ⧸ I_L
    let π_K : 𝓞 K →+* A := Ideal.Quotient.mk I_K
    let π_L : 𝓞 L →+* B := Ideal.Quotient.mk I_L
    have hℓA : (ℓ : A) = 0 := by
      change π_K (ℓ : 𝓞 K) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hℓB : (ℓ : B) = 0 := by
      change π_L (ℓ : 𝓞 L) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    have hnat_mod_A : ∀ m : ℕ, (m : A) = ((m % ℓ : ℕ) : A) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m ℓ]
      rw [Nat.cast_add, Nat.cast_mul, hℓA, zero_mul, zero_add]
    let e : Fin 3 → A := fun i ↦ π_K (b i)
    have he_sum : e 0 + e 1 + e 2 = -1 := by
      dsimp [e, b]
      simp only [gaussPeriodIntegralBasis_apply, ← map_add, sum_gaussPeriodInt_eq_neg_one p hp3,
        map_neg, map_one]
    let fZMod : ZMod ℓ →+* A :=
      { toFun := fun r ↦ ((r.val : ℕ) : A)
        map_zero' := by simp
        map_one' := by
          rw [ZMod.val_one'' hℓ.ne_one, Nat.cast_one]
        map_add' := fun r s ↦ by
          rw [ZMod.val_add, ← hnat_mod_A, Nat.cast_add]
        map_mul' := fun r s ↦ by
          rw [ZMod.val_mul, ← hnat_mod_A, Nat.cast_mul] }
    let vecToQuot : (Fin 3 → ZMod ℓ) → A :=
      fun v ↦ ∑ i : Fin 3, fZMod (v i) * e i
    have hvec_inj : Function.Injective vecToQuot := by
      intro u v huv
      have hdiff : π_K (∑ i : Fin 3,
          ((((u i).val : ℕ) : ℤ) - (((v i).val : ℕ) : ℤ)) • b i) = 0 := by
        rw [map_sum]
        have h1 : (∑ i : Fin 3, π_K (((((u i).val : ℕ) : ℤ) - (((v i).val : ℕ) : ℤ)) • b i)) =
            vecToQuot u - vecToQuot v := by
          dsimp only [vecToQuot]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [zsmul_eq_mul, map_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
            map_sub, map_natCast, map_natCast, sub_mul]
          rfl
        rw [h1, huv, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem,
        mem_span_nat_ringOfIntegers_iff_repr_dvd p hp3 ℓ] at hdiff
      funext i₀
      have hrepr_i₀ :
          b.repr (∑ i : Fin 3, ((((u i).val : ℕ) : ℤ) - (((v i).val : ℕ) : ℤ)) • b i) i₀ =
            (((u i₀).val : ℕ) : ℤ) - (((v i₀).val : ℕ) : ℤ) := by
        rw [map_sum, Finsupp.finsetSum_apply]
        simp_rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          b.repr_self, Finsupp.single_apply]
        simp
      have hdvd_i₀ := hdiff i₀
      rw [hrepr_i₀, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd_i₀
      push_cast at hdvd_i₀
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hdvd_i₀
      exact hdvd_i₀
    have hvec_surj : Function.Surjective vecToQuot := by
      intro a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨fun i ↦ ((b.repr x i : ℤ) : ZMod ℓ), ?_⟩
      dsimp only [vecToQuot]
      have hx_eq : x = ∑ i : Fin 3, (b.repr x i) • b i := (b.sum_repr x).symm
      conv_rhs => rw [hx_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zsmul_eq_mul, map_mul]
      have hcoeff : fZMod ((b.repr x i : ℤ) : ZMod ℓ) = ((b.repr x i : ℤ) : A) := by
        have hdvd : (ℓ : ℤ) ∣ (((((b.repr x i : ℤ) : ZMod ℓ).val : ℕ) : ℤ) - b.repr x i) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, sub_self]
        obtain ⟨q, hq⟩ := hdvd
        have hEqInt : ((((b.repr x i : ℤ) : ZMod ℓ).val : ℕ) : ℤ) = b.repr x i + (ℓ : ℤ) * q :=
          eq_add_of_sub_eq' hq
        have hcast := congrArg (Int.castRingHom A) hEqInt
        rw [map_add, map_mul, map_natCast, map_natCast, hℓA, zero_mul, add_zero] at hcast
        exact hcast
      rw [hcoeff, map_intCast]
    have hvec_const : ∀ r : ZMod ℓ, vecToQuot (fun _ ↦ r) = -fZMod r := by
      intro r
      dsimp [vecToQuot]
      rw [Fin.sum_univ_three, ← mul_add, ← mul_add, he_sum, mul_neg, mul_one]
    have hfZMod_eq : ∀ r : ZMod ℓ, fZMod r = vecToQuot (fun _ ↦ -r) := by
      intro r
      rw [hvec_const (-r), map_neg, neg_neg]
    have hCharA : CharP A ℓ := by
      refine ⟨fun n ↦ ?_⟩
      have hn : (n : A) = fZMod (n : ZMod ℓ) := by
        change (n : A) = (((n : ZMod ℓ).val : ℕ) : A)
        rw [ZMod.val_natCast, ← hnat_mod_A]
      rw [hn, hfZMod_eq (n : ZMod ℓ)]
      have h0 : (0 : A) = vecToQuot 0 := by simp [vecToQuot]
      rw [h0, hvec_inj.eq_iff]
      constructor
      · intro hfn
        have h0' : -((n : ZMod ℓ)) = 0 := congrFun hfn 0
        exact (ZMod.natCast_eq_zero_iff n ℓ).mp (neg_eq_zero.mp h0')
      · intro hdvd
        funext _
        simp [(ZMod.natCast_eq_zero_iff n ℓ).mpr hdvd]
    have hCharB : CharP B ℓ := by
      refine ⟨fun n ↦ ?_⟩
      constructor
      · intro hnB
        have hmemL : (n : 𝓞 L) ∈ I_L := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          simpa using hnB
        have hmemK : (n : 𝓞 K) ∈ I_K :=
          pullback_span_nat_from_cyclotomic p hℓ.ne_zero (n : 𝓞 K) (by simpa using hmemL)
        have hnA : (n : A) = 0 := by
          change π_K (n : 𝓞 K) = 0
          rwa [Ideal.Quotient.eq_zero_iff_mem]
        exact (CharP.cast_eq_zero_iff A ℓ n).mp hnA
      · rintro ⟨k, rfl⟩
        rw [Nat.cast_mul, hℓB, zero_mul]
    let u_ℓ : (ZMod p)ˣ := Units.mk0 (ℓ : ZMod p) hℓ_ne_zero_zmod
    obtain ⟨c, hc_mem, _⟩ := existsUnique_mem_cubicCosetFinset p hp3 u_ℓ
    have he_frob : ∀ i : Fin 3,
        frobenius A ℓ (e i) = e ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ := by
      intro i
      let ζ := IsCyclotomicExtension.zeta p ℚ L
      have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ L
      let ζ_int : 𝓞 L := ⟨ζ, hζ.isIntegral hp.out.pos⟩
      have hζ_pow_p : ζ_int ^ p = 1 := Subtype.ext hζ.pow_eq_one
      have hb_map : ∀ j : Fin 3,
          ringOfIntegersToCyclotomic p (b j) =
            ∑ u ∈ cubicCosetFinset p j, ζ_int ^ ((u : ZMod p).val) := by
        intro j
        apply Subtype.ext
        simp only [b, gaussPeriodIntegralBasis_apply]
        change gaussPeriodRaw p j =
          algebraMap (𝓞 L) L (∑ u ∈ cubicCosetFinset p j, ζ_int ^ ((u : ZMod p).val))
        unfold gaussPeriodRaw
        rw [map_sum]
        rfl
      have hB_eq : π_L (ringOfIntegersToCyclotomic p ((b i) ^ ℓ)) =
          π_L (ringOfIntegersToCyclotomic p
            (b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩)) := by
        rw [map_pow, map_pow, hb_map i, hb_map ⟨((i : ℕ) + (c : ℕ)) % 3, _⟩,
          map_sum, map_sum, ← frobenius_def (R := B) ℓ, map_sum]
        refine Finset.sum_bij (fun u _ ↦ u_ℓ * u)
          (fun u hu ↦ (mul_mem_cubicCosetFinset_iff p hc_mem u).mpr hu)
          (fun u₁ _ u₂ _ h ↦ mul_left_cancel h)
          (fun v hv ↦ ⟨u_ℓ⁻¹ * v,
            (mul_mem_cubicCosetFinset_iff p hc_mem (u_ℓ⁻¹ * v)).mp (by simpa using hv),
            mul_inv_cancel_left _ _⟩)
          (fun u _ ↦ ?_)
        rw [frobenius_def, map_pow, map_pow, ← pow_mul]
        refine pow_eq_of_mod_eq (by rw [← map_pow, hζ_pow_p, map_one]) ?_
        rw [Units.val_mul, Units.val_mk0, ZMod.val_mul, ZMod.val_natCast,
          Nat.mul_comm ((u : ZMod p).val)]
        conv_rhs => rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have hsub_mem_L :
          ringOfIntegersToCyclotomic p
            ((b i) ^ ℓ - b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩) ∈ I_L := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, hB_eq, sub_self]
      have hsub_mem_K :
          (b i) ^ ℓ - b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ ∈ I_K :=
        pullback_span_nat_from_cyclotomic p hℓ.ne_zero _ hsub_mem_L
      change (π_K (b i)) ^ ℓ = π_K (b ⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩)
      rw [← map_pow, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub_mem_K
    have hfZMod_frob : ∀ r : ZMod ℓ, frobenius A ℓ (fZMod r) = fZMod r := by
      intro r
      rw [frobenius_def, ← map_pow, ZMod.pow_card]
    have hvec_frob : ∀ v : Fin 3 → ZMod ℓ,
        frobenius A ℓ (vecToQuot v) =
          vecToQuot (fun j ↦ v ⟨((j : ℕ) + 3 - (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩) := by
      intro v
      dsimp [vecToQuot]
      rw [map_sum]
      simp_rw [map_mul, hfZMod_frob, he_frob]
      refine Finset.sum_bij
        (fun i _ ↦ (⟨((i : ℕ) + (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ by
          have hv_eq := congrArg Fin.val h
          dsimp only at hv_eq
          have : i₁.val = i₂.val := by omega
          exact Fin.ext this)
        (fun j _ ↦ ⟨⟨((j : ℕ) + 3 - (c : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _,
          by
            ext
            dsimp only
            have := j.isLt
            have := c.isLt
            omega⟩)
        (fun i _ ↦ by
          have hidx : (⟨((((i : ℕ) + (c : ℕ)) % 3) + 3 - (c : ℕ)) % 3,
              Nat.mod_lt _ (by decide)⟩ : Fin 3) = i := by
            ext
            dsimp only
            have := i.isLt
            have := c.isLt
            omega
          rw [hidx])
  · intro hpow1
    have hu_mem : u_ℓ ∈ cubicPowerZModSubgroup p := by
      rw [mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3]
      ext
      simpa [u_ℓ] using hpow1
    have hc0 : c = 0 := by
      have hu0 : u_ℓ ∈ cubicCosetFinset p 0 := by
        rw [mem_cubicCosetFinset_iff]
        simpa using hu_mem
      obtain ⟨_, _, huniq⟩ := existsUnique_mem_cubicCosetFinset p hp3 u_ℓ
      exact (huniq c hc_mem).trans (huniq 0 hu0).symm
    have hall_frob : ∀ a : A, a ^ ℓ = a := by
      intro a
      obtain ⟨v, rfl⟩ := hvec_surj a
      change frobenius A ℓ (vecToQuot v) = vecToQuot v
      rw [hvec_frob, hc0]
      congr 1
      funext j
      congr 1
      ext
      dsimp only
      have := j.isLt
      omega
    have : IsDomain A := (Ideal.Quotient.isDomain_iff_prime I_K).mpr hprime
    let eEquiv : (Fin 3 → ZMod ℓ) ≃ A := Equiv.ofBijective vecToQuot ⟨hvec_inj, hvec_surj⟩
    let _ : Fintype A := Fintype.ofEquiv (Fin 3 → ZMod ℓ) eEquiv
    have hcardA : Fintype.card A = ℓ ^ 3 := by
      rw [Fintype.ofEquiv_card eEquiv, Fintype.card_fun, ZMod.card ℓ, Fintype.card_fin]
    let P : A[X] := X ^ ℓ - X
    have hdeg : P.natDegree = ℓ := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow ℓ
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        exact hℓ.one_lt
    have hP_ne : P ≠ 0 := by
      intro h0
      have := congrArg Polynomial.natDegree h0
      rw [hdeg, Polynomial.natDegree_zero] at this
      exact hℓ.ne_zero this
    have hsub : (Finset.univ : Finset A).val ⊆ P.roots := by
      rw [Multiset.subset_iff]
      intro a _
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hall_frob a]
    have hle : (Finset.univ : Finset A).card ≤ P.natDegree :=
      Polynomial.card_le_degree_of_subset_roots hsub
    rw [Finset.card_univ, hcardA, hdeg] at hle
    have hgt : ℓ < ℓ ^ 3 := by
      have h2 : 2 ≤ ℓ := hℓ.two_le
      have hmul : ℓ * 1 < ℓ * (ℓ * ℓ) :=
        Nat.mul_lt_mul_of_pos_left (by nlinarith) hℓ.pos
      simpa [pow_three] using hmul
    omega
  · have hc_ne0 : c ≠ 0 := by
      intro hc0
      rw [hc0, mem_cubicCosetFinset_iff] at hc_mem
      simp only [Fin.val_zero, pow_zero, inv_one, one_mul,
        mem_cubicPowerZModSubgroup_iff_pow_eq_one p hp3] at hc_mem
      apply hpow_ne
      have h1 := congrArg (fun w : (ZMod p)ˣ ↦ (w : ZMod p)) hc_mem
      simpa [u_ℓ] using h1
    have hfrob3 : ∀ a : A, frobenius A ℓ (frobenius A ℓ (frobenius A ℓ a)) = a := by
      intro a
      obtain ⟨v, rfl⟩ := hvec_surj a
      rw [hvec_frob, hvec_frob, hvec_frob]
      congr 1
      funext j
      congr 1
      ext
      dsimp only
      have := j.isLt
      have := c.isLt
      omega
    have hfixed : ∀ a : A, frobenius A ℓ a = a → ∃ r : ZMod ℓ, a = fZMod r := by
      intro a ha
      obtain ⟨v, rfl⟩ := hvec_surj a
      rw [hvec_frob] at ha
      have hv_eq := hvec_inj ha
      have hv01 : v 1 = v 0 := by
        fin_cases c
        · exact absurd rfl hc_ne0
        · exact (congrFun hv_eq 1).symm
        · exact congrFun hv_eq 0
      have hv02 : v 2 = v 0 := by
        fin_cases c
        · exact absurd rfl hc_ne0
        · exact congrFun hv_eq 0
        · exact (congrFun hv_eq 2).symm
      have hv_const : v = fun _ ↦ v 0 := by
        funext j
        fin_cases j
        · rfl
        · exact hv01
        · exact hv02
      refine ⟨-(v 0), ?_⟩
      rw [hfZMod_eq (-(v 0)), neg_neg, ← hv_const]
    have h01_ne : (0 : A) ≠ (1 : A) := by
      intro h01
      have h10 : ((1 : ℕ) : A) = 0 := by simpa using h01.symm
      exact hℓ.ne_one (Nat.dvd_one.mp ((CharP.cast_eq_zero_iff A ℓ 1).mp h10))
    have hfield : IsField A := by
      refine
        { exists_pair_ne := ⟨0, 1, h01_ne⟩
          mul_comm := mul_comm
          mul_inv_cancel := fun {a} ha ↦ ?_ }
      let a1 := frobenius A ℓ a
      let a2 := frobenius A ℓ a1
      let N := a * a1 * a2
      have hN_fix : frobenius A ℓ N = N := by
        dsimp [N]
        rw [map_mul, map_mul]
        change a1 * a2 * frobenius A ℓ (frobenius A ℓ (frobenius A ℓ a)) = a * a1 * a2
        rw [hfrob3 a]
        ring
      obtain ⟨r, hr⟩ := hfixed N hN_fix
      have hN_pow : N = a ^ (1 + ℓ + ℓ ^ 2) := by
        dsimp [N, a1, a2]
        rw [frobenius_def, frobenius_def, ← pow_mul]
        ring
      have ha_pow3 : a ^ (ℓ ^ 3) = a := by
        have h := hfrob3 a
        rw [frobenius_def, frobenius_def, frobenius_def, ← pow_mul, ← pow_mul] at h
        have hexp : ℓ * (ℓ * ℓ) = ℓ ^ 3 := by ring
        rwa [hexp] at h
      have hexp_id : (1 + ℓ + ℓ ^ 2) * (ℓ - 1) + 1 = ℓ ^ 3 := by
        have h2 : 2 ≤ ℓ := hℓ.two_le
        zify [h2.trans' (by decide : 1 ≤ 2)]
        ring
      have haN : a * N ^ (ℓ - 1) = a := by
        rw [hN_pow, ← pow_mul, ← pow_succ', hexp_id, ha_pow3]
      have hr_ne : r ≠ 0 := by
        intro hr0
        rw [hr0, map_zero] at hr
        have hℓ1 : ℓ - 1 ≠ 0 := by
          have := hℓ.two_le
          omega
        rw [hr, zero_pow hℓ1, mul_zero] at haN
        exact ha haN.symm
      refine ⟨a1 * a2 * fZMod (r⁻¹), ?_⟩
      calc a * (a1 * a2 * fZMod (r⁻¹))
          = N * fZMod (r⁻¹) := by dsimp [N]; ring
        _ = fZMod (r * r⁻¹) := by rw [hr, ← map_mul]
        _ = 1 := by rw [mul_inv_cancel₀ hr_ne, map_one]
    let _ : Field A := hfield.toField
    exact (Ideal.Quotient.isDomain_iff_prime I_K).mp inferInstance

/-- For every prime `p` (`p % 3 = 1`), infinitely many primes `q` (`q ≠ p`, `q % 24 = 5`) are inert
in `CyclicCubicField p`. -/
theorem infinite_inert_primes_mod24_eq_five (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    {q : ℕ | q.Prime ∧ q ≠ p ∧ q % 24 = 5 ∧
      IsInertPrimeInNumberField (CyclicCubicField p) q}.Infinite := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_gt3 : 3 < p := prime_gt_three_of_mod_three_eq_one hp.out hp3
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne3 : p ≠ 3 := by omega
  have hcop24p : Nat.Coprime 24 p := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).mpr hp_ne2.symm
    have h3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp.out).mpr hp_ne3.symm
    have h8p : Nat.Coprime (2 ^ 3) p := h2p.pow_left 3
    simpa using h8p.mul_left h3p
  let g := zmodPrimitiveRoot p
  let gval : ℕ := (g : ZMod p).val
  have hgval_pos : 0 < gval := ZMod.val_pos.mpr g.ne_zero
  have hgval_lt : gval < p := (g : ZMod p).val_lt
  have hgval_cop : Nat.Coprime gval p :=
    (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦
      not_le_of_gt hgval_lt (Nat.le_of_dvd hgval_pos hdvd)).symm
  let crt := Nat.chineseRemainder hcop24p 5 gval
  let a : ℕ := crt.val
  have ha24 : a ≡ 5 [MOD 24] := crt.prop.1
  have hap : a ≡ gval [MOD p] := crt.prop.2
  have ha_cop24 : a.Coprime 24 := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec 24 a]
    have hmod24 : a % 24 = 5 % 24 := ha24
    rw [hmod24]
    decide
  have ha_copp : a.Coprime p := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec p a]
    have hmodp : a % p = gval % p := hap
    rw [hmodp, ← Nat.gcd_rec p gval]
    exact hgval_cop.symm
  have ha_cop : a.Coprime (24 * p) := ha_cop24.mul_right ha_copp
  have h24p_ne : 24 * p ≠ 0 := mul_ne_zero (by decide) hp.out.ne_zero
  have hT_inf : Set.Infinite {q : ℕ | q.Prime ∧ q ≡ a [MOD 24 * p]} :=
    Nat.infinite_setOfPred_prime_and_modEq h24p_ne ha_cop
  refine hT_inf.mono ?_
  rintro q ⟨hq_prime, hq_mod⟩
  have hq24 : q ≡ 5 [MOD 24] :=
    (hq_mod.of_dvd (dvd_mul_right 24 p)).trans ha24
  have hqp_mod : q ≡ gval [MOD p] :=
    (hq_mod.of_dvd (dvd_mul_left p 24)).trans hap
  have hq_zmod : (q : ZMod p) = (g : ZMod p) := by
    rw [← ZMod.natCast_zmod_val (g : ZMod p)]
    exact (ZMod.natCast_eq_natCast_iff q gval p).mpr hqp_mod
  have hqp_ne : q ≠ p := by
    intro hEq
    rw [hEq] at hq_zmod
    have h0 : (g : ZMod p) = 0 := by simpa using hq_zmod.symm
    exact g.ne_zero h0
  have hq24_eq : q % 24 = 5 := by
    simpa [Nat.ModEq] using hq24
  have hg_pow_ne1 : (g : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
    intro h1
    have h1_unit : g ^ ((p - 1) / 3) = 1 := by
      ext
      simpa using h1
    have hdvd_ord : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_iff_pow_eq_one.mpr h1_unit
    rw [orderOf_zmodPrimitiveRoot p] at hdvd_ord
    have hle := Nat.le_of_dvd (by omega) hdvd_ord
    omega
  have hq_inert : IsInertPrimeInNumberField (CyclicCubicField p) q := by
    rw [isInertPrimeInNumberField_cyclicCubic_iff p hp3 hqp_ne]
    exact ⟨hq_prime, by rwa [hq_zmod]⟩
  exact ⟨hq_prime, hqp_ne, hq24_eq, hq_inert⟩

/-- Whenever `p` is prime with `p % 3 = 1`, `p ≤ 19`, and `2` and `3` are inert in
`CyclicCubicField p`, the class number `NumberField.classNumber (CyclicCubicField p)` equals `1`. -/
theorem classNumber_cyclicCubicField_eq_one_of_le_nineteen
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) (hp19 : p ≤ 19)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩; IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩; IsInertPrimeInNumberField (CyclicCubicField p) 3) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.classNumber (CyclicCubicField p) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  rw [NumberField.classNumber_eq_one_iff]
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
    (K := K) fun ℓ hℓ_mem hℓ_prime ↦ ?_
  have hfloor_le :
      ⌊(4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
        (((Module.finrank ℚ K).factorial : ℝ) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
          Real.sqrt |(NumberField.discr K : ℝ)|)⌋₊ ≤ 4 := by
    rw [nrComplexPlaces_cyclicCubicField p hp3, finrank_cyclicCubicField p hp3,
      discr_cyclicCubicField p hp3]
    have hsqrt : Real.sqrt |(((p : ℤ) ^ 2 : ℤ) : ℝ)| = (p : ℝ) := by
      push_cast
      rw [abs_of_nonneg (sq_nonneg (p : ℝ)), Real.sqrt_sq (Nat.cast_nonneg p)]
    rw [hsqrt]
    have hlt5 :
        (4 / Real.pi) ^ (0 : ℕ) *
          (((Nat.factorial 3 : ℕ) : ℝ) / (3 : ℝ) ^ (3 : ℕ) * (p : ℝ)) < 5 := by
      have hp19_real : (p : ℝ) ≤ 19 := by exact_mod_cast hp19
      have hfac : (Nat.factorial 3 : ℕ) = 6 := by decide
      rw [hfac]
      push_cast
      linarith
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by simpa using hlt5))
  have hℓ_le4 : ℓ ≤ 4 := (Finset.mem_Icc.mp hℓ_mem).2.trans hfloor_le
  have hℓ_ge2 : 2 ≤ ℓ := hℓ_prime.two_le
  have hlies : ∀ {q : ℕ}, q.Prime → IsInertPrimeInNumberField K q →
      Ideal.span {(q : 𝓞 K)} ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K) := by
    intro q hq_prime hq_inert
    have hP : (Ideal.span {(q : 𝓞 K)}).IsPrime := hq_inert.2
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hq_int_prime.irreducible
    have hle : Ideal.span {(q : ℤ)} ≤ (Ideal.span {(q : 𝓞 K)}).under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 K) (q : ℤ) ∈ Ideal.span {(q : 𝓞 K)}
      simp
    have hne_top : (Ideal.span {(q : 𝓞 K)}).under ℤ ≠ ⊤ :=
      (Ideal.IsPrime.under ℤ (Ideal.span {(q : 𝓞 K)})).ne_top
    exact ⟨hP, ⟨hmax.eq_of_le hne_top hle⟩⟩
  interval_cases ℓ
  · exact ⟨Ideal.span {(2 : 𝓞 K)}, hlies hℓ_prime h2, Or.inr ⟨⟨(2 : 𝓞 K), rfl⟩⟩⟩
  · exact ⟨Ideal.span {(3 : 𝓞 K)}, hlies hℓ_prime h3, Or.inr ⟨⟨(3 : 𝓞 K), rfl⟩⟩⟩
  · exact absurd hℓ_prime (by decide)

/-- Explicit unconditional realization of `CyclicCubicField p` for `p ∈ {7, 13, 19}`:
every `p ∈ {7, 13, 19}` is prime with `p % 3 = 1`, `[CyclicCubicField p : ℚ] = 3`, `2` and `3`
inert in `CyclicCubicField p`, and `NumberField.classNumber (CyclicCubicField p) = 1`. -/
theorem cyclicCubicField_seven_thirteen_nineteen :
    ∀ p ∈ ({7, 13, 19} : Set ℕ),
      ∃ hp : Fact p.Prime,
        letI : NeZero p := ⟨hp.out.ne_zero⟩
        p % 3 = 1 ∧
        Module.finrank ℚ (CyclicCubicField p) = 3 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 2 ∧
        IsInertPrimeInNumberField (CyclicCubicField p) 3 ∧
        NumberField.classNumber (CyclicCubicField p) = 1 := by
  intro p hp_set
  rcases hp_set with rfl | rfl | rfl
  · refine ⟨⟨by decide⟩, rfl, finrank_cyclicCubicField (hp := ⟨by decide⟩) 7 rfl, ?_, ?_, ?_⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 7 rfl (by decide)]
      exact ⟨Nat.prime_two, by decide⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 7 rfl (by decide)]
      exact ⟨Nat.prime_three, by decide⟩
    · refine classNumber_cyclicCubicField_eq_one_of_le_nineteen (hp := ⟨by decide⟩) 7 rfl
        (by decide) ?_ ?_
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 7 rfl (by decide)]
        exact ⟨Nat.prime_two, by decide⟩
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 7 rfl (by decide)]
        exact ⟨Nat.prime_three, by decide⟩
  · refine ⟨⟨by decide⟩, rfl, finrank_cyclicCubicField (hp := ⟨by decide⟩) 13 rfl, ?_, ?_, ?_⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 13 rfl (by decide)]
      exact ⟨Nat.prime_two, by decide⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 13 rfl (by decide)]
      exact ⟨Nat.prime_three, by decide⟩
    · refine classNumber_cyclicCubicField_eq_one_of_le_nineteen (hp := ⟨by decide⟩) 13 rfl
        (by decide) ?_ ?_
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 13 rfl (by decide)]
        exact ⟨Nat.prime_two, by decide⟩
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 13 rfl (by decide)]
        exact ⟨Nat.prime_three, by decide⟩
  · refine ⟨⟨by decide⟩, rfl, finrank_cyclicCubicField (hp := ⟨by decide⟩) 19 rfl, ?_, ?_, ?_⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 19 rfl (by decide)]
      exact ⟨Nat.prime_two, by decide⟩
    · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 19 rfl (by decide)]
      exact ⟨Nat.prime_three, by decide⟩
    · refine classNumber_cyclicCubicField_eq_one_of_le_nineteen (hp := ⟨by decide⟩) 19 rfl
        (by decide) ?_ ?_
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 19 rfl (by decide)]
        exact ⟨Nat.prime_two, by decide⟩
      · rw [isInertPrimeInNumberField_cyclicCubic_iff (hp := ⟨by decide⟩) 19 rfl (by decide)]
        exact ⟨Nat.prime_three, by decide⟩

end PrimeInertnessInfiniteFamilyAndClassOne

end TruthMines.CyclicCubicTwoPartBsd

end
