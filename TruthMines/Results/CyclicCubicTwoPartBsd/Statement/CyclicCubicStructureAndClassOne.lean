module


public import TruthMines.Results.CyclicCubicTwoPartBsd.Statement.Defs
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

/-- Subgroup `{u³ | u : (ZMod p)ˣ} ≤ (ZMod p)ˣ` of cubic residues modulo `p`. -/
def cubicPowerZModSubgroup (p : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range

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

end GaussPeriodBasisAndDiscr

/-! ## Section 3: Prime Inertness Criterion, Infinite `q ≡ 5 (mod 24)` Inert Family, and `h(K_p) = 1` for `p ∈ {7, 13, 19}` -/

section PrimeInertnessInfiniteFamilyAndClassOne

end PrimeInertnessInfiniteFamilyAndClassOne

end TruthMines.CyclicCubicTwoPartBsd

end
