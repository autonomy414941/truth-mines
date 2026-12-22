module

public import TruthMines.CyclicCubicTwoPartBsd.NumberFieldKummerAndTwoSelmer
public import TruthMines.Core.NumberTheory.Arith.Place.Residue

/-!
# Totally Positive Units, `2`-Selmer Descent, and Class-Number Parity Equivalence Over `CyclicCubicField p`

Completes the bidirectional `2`-descent / odd-class-number equivalence over
`K_p = CyclicCubicField p` (`p` prime, `p % 3 = 1`):

1. **Section 1 (`TotPosUnitsSquareInCyclicCubicField`)**:
   - Proves `totpos_unit_isSquare_cyclicCubicField`: when `2` and `3` are inert in `K_p` and
     `¬ (2 ∣ NumberField.classNumber K_p)`, every totally positive unit `u : (𝓞 K_p)ˣ` is a square
     in `(𝓞 K_p)ˣ`.
2. **Section 2 (`OddClassNumberImpliesRankZeroAndShaTwoZero`)**:
   - Proves `x024Curve_rank_zero_and_shaTwo_of_odd_classNumber` and
     `x024Twist_rank_zero_and_shaTwo_of_odd_classNumber`.
3. **Section 3 (`EvenClassNumberImpliesNontrivialTwoSelmerAndEquivalence`)**:
   - Proves Lang–Frobenius finite-field Kummer surjectivity, Hensel lifting at good odd primes,
     and the exact bidirectional equivalences `x024Curve_twoDescent_iff_odd_classNumber` and
     `x024Twist_twoDescent_iff_odd_classNumber`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology Polynomial
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing WithZero
open scoped Classical BigOperators nonZeroDivisors
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.CFT

namespace TruthMines.CyclicCubicTwoPartBsd

/-! ## Section 1: Totally Positive Units Are Squares When `2, 3` Are Inert and `2 ∤ h(K_p)` -/

section TotPosUnitsSquareInCyclicCubicField

theorem card_infinitePlace_cyclicCubicField
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Fintype.card (InfinitePlace (CyclicCubicField p)) = 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    nrRealPlaces_cyclicCubicField p hp3, nrComplexPlaces_cyclicCubicField p hp3]

theorem units_rank_cyclicCubicField
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    NumberField.Units.rank (CyclicCubicField p) = 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  unfold NumberField.Units.rank
  rw [card_infinitePlace_cyclicCubicField p hp3]

/-- Explicit `8` coset representatives of `(𝓞 (CyclicCubicField p))ˣ` modulo squares via
Dirichlet's fundamental unit system `{ε₀, ε₁}` and torsion `{±1}`. -/
def unitCosetRep (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (Bool × Bool × Bool) → (𝓞 (CyclicCubicField p))ˣ := by
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hrank : NumberField.Units.rank K = 2 := units_rank_cyclicCubicField p hp3
  let i₀ : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  let i₁ : Fin (NumberField.Units.rank K) := ⟨1, by omega⟩
  let ε₀ : (𝓞 K)ˣ := NumberField.Units.fundSystem K i₀
  let ε₁ : (𝓞 K)ˣ := NumberField.Units.fundSystem K i₁
  exact fun ⟨b₀, b₁, b₂⟩ ↦
    (if b₀ then (-1 : (𝓞 K)ˣ) else 1) *
      (if b₁ then ε₀ else 1) *
      (if b₂ then ε₁ else 1)

theorem exists_unitCosetRep_mul_sq_and_unique
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    (∀ x : (𝓞 (CyclicCubicField p))ˣ,
      ∃ (b : Bool × Bool × Bool) (w : (𝓞 (CyclicCubicField p))ˣ),
        x = unitCosetRep p hp3 b * w ^ 2) ∧
    (∀ b₁ b₂ : Bool × Bool × Bool,
      IsSquare (unitCosetRep p hp3 b₁ * unitCosetRep p hp3 b₂) → b₁ = b₂) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hodd_finrank : Odd (Module.finrank ℚ K) := by
    rw [finrank_cyclicCubicField p hp3]; exact ⟨1, rfl⟩
  have hrank : NumberField.Units.rank K = 2 := units_rank_cyclicCubicField p hp3
  let i₀ : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  let i₁ : Fin (NumberField.Units.rank K) := ⟨1, by omega⟩
  have hfin2_univ : (Finset.univ : Finset (Fin (NumberField.Units.rank K))) = {i₀, i₁} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hj := j.isLt
    rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hprod_two : ∀ f : Fin (NumberField.Units.rank K) → ℤ,
      (∏ i, (NumberField.Units.fundSystem K i) ^ (f i)) =
        (NumberField.Units.fundSystem K i₀) ^ (f i₀) *
          (NumberField.Units.fundSystem K i₁) ^ (f i₁) := by
    intro f
    rw [hfin2_univ, Finset.prod_insert (by simp [hi₀_ne_i₁]), Finset.prod_singleton]
  have h1_mem_tors : (1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K :=
    (NumberField.Units.torsion K).one_mem
  have hm1_mem_tors : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
    change (-1 : (𝓞 K)ˣ) ∈ CommGroup.torsion (𝓞 K)ˣ
    rw [CommGroup.mem_torsion]
    have hneg1_sq : (-1 : (𝓞 K)ˣ) ^ 2 = 1 := Units.ext (by simp)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hneg1_sq⟩
  have h1_ne_m1 : (1 : (𝓞 K)ˣ) ≠ (-1 : (𝓞 K)ˣ) := by
    intro hEq
    have hK : (1 : K) = -1 := congrArg (fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K) : K)) hEq
    have h2 : (2 : K) = 0 := by linear_combination hK
    exact two_ne_zero h2
  constructor
  · intro x
    obtain ⟨⟨ζ, e⟩, hxe, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
    dsimp only at hxe
    rw [hprod_two e] at hxe
    have hζ_cases : (ζ : (𝓞 K)ˣ) = 1 ∨ (ζ : (𝓞 K)ˣ) = -1 :=
      NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd_finrank ζ
    have hmod2_split : ∀ n : ℤ,
        n = (if decide (n % 2 ≠ 0) then (1 : ℤ) else 0) +
          2 * ((n - if decide (n % 2 ≠ 0) then 1 else 0) / 2) := by
      intro n
      by_cases h : n % 2 ≠ 0 <;> simp [h] <;> omega
    let b₀ : Bool := decide ((ζ : (𝓞 K)ˣ) = -1)
    let b₁ : Bool := decide (e i₀ % 2 ≠ 0)
    let b₂ : Bool := decide (e i₁ % 2 ≠ 0)
    let q₁ : ℤ := (e i₀ - if b₁ then 1 else 0) / 2
    let q₂ : ℤ := (e i₁ - if b₂ then 1 else 0) / 2
    have he₀ : e i₀ = (if b₁ then 1 else 0) + 2 * q₁ := hmod2_split (e i₀)
    have he₁ : e i₁ = (if b₂ then 1 else 0) + 2 * q₂ := hmod2_split (e i₁)
    have hζ_eq : (ζ : (𝓞 K)ˣ) = if b₀ then (-1 : (𝓞 K)ˣ) else 1 := by
      change (ζ : (𝓞 K)ˣ) = if decide ((ζ : (𝓞 K)ˣ) = -1) = true then -1 else 1
      rcases hζ_cases with h1 | hm1
      · rw [h1]; simp [h1_ne_m1]
      · rw [hm1]; simp
    let w : (𝓞 K)ˣ :=
      (NumberField.Units.fundSystem K i₀) ^ q₁ * (NumberField.Units.fundSystem K i₁) ^ q₂
    refine ⟨(b₀, b₁, b₂), w, ?_⟩
    rw [hxe, hζ_eq, he₀, he₁]
    dsimp [unitCosetRep, i₀, i₁, w]
    have hpow_b : ∀ (u : (𝓞 K)ˣ) (b : Bool) (q : ℤ),
        u ^ ((if b then (1 : ℤ) else 0) + 2 * q) = (if b then u else 1) * (u ^ q) ^ 2 := by
      intro u b q
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, two_mul, zpow_add, sq]
      · simp only [↓reduceIte, zpow_add, zpow_one, two_mul, sq]
    rw [hpow_b _ b₁ q₁, hpow_b _ b₂ q₂, mul_pow]
    ac_rfl
  · rintro ⟨b₀, b₁, b₂⟩ ⟨c₀, c₁, c₂⟩ ⟨w, hw⟩
    obtain ⟨⟨ζ_w, e_w⟩, hwe, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K w
    dsimp only at hwe
    rw [hprod_two e_w] at hwe
    have hζw_sq : (ζ_w : (𝓞 K)ˣ) ^ 2 = 1 := by
      rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd_finrank ζ_w
        with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1, neg_one_sq]
    let d₀ : Bool := bne b₀ c₀
    let ζ_lhs : NumberField.Units.torsion K :=
      if d₀ then ⟨-1, hm1_mem_tors⟩ else ⟨1, h1_mem_tors⟩
    let e_lhs : Fin (NumberField.Units.rank K) → ℤ := fun j ↦
      if j = i₀ then (if b₁ then 1 else 0) + (if c₁ then 1 else 0)
      else (if b₂ then 1 else 0) + (if c₂ then 1 else 0)
    let ζ_rhs : NumberField.Units.torsion K := ⟨1, h1_mem_tors⟩
    let e_rhs : Fin (NumberField.Units.rank K) → ℤ := fun j ↦ 2 * e_w j
    have hlhs_eq :
        unitCosetRep p hp3 (b₀, b₁, b₂) * unitCosetRep p hp3 (c₀, c₁, c₂) =
          (ζ_lhs : (𝓞 K)ˣ) * ∏ j, (NumberField.Units.fundSystem K j) ^ (e_lhs j) := by
      rw [hprod_two e_lhs]
      dsimp [unitCosetRep, ζ_lhs, e_lhs, d₀, i₀, i₁]
      have hsign : (if b₀ then (-1 : (𝓞 K)ˣ) else 1) * (if c₀ then -1 else 1) =
          if bne b₀ c₀ then -1 else 1 := by
        cases b₀ <;> cases c₀ <;> (dsimp [bne]; apply Units.ext; push_cast; ring)
      have hpow_bool : ∀ (u : (𝓞 K)ˣ) (x y : Bool),
          (if x then u else 1) * (if y then u else 1) =
            u ^ ((if x then (1 : ℤ) else 0) + (if y then 1 else 0)) := by
        intro u x y; cases x <;> cases y <;> simp [sq]
      calc ((if b₀ then (-1 : (𝓞 K)ˣ) else 1) *
              (if b₁ then NumberField.Units.fundSystem K ⟨0, _⟩ else 1) *
              (if b₂ then NumberField.Units.fundSystem K ⟨1, _⟩ else 1)) *
            ((if c₀ then -1 else 1) *
              (if c₁ then NumberField.Units.fundSystem K ⟨0, _⟩ else 1) *
              (if c₂ then NumberField.Units.fundSystem K ⟨1, _⟩ else 1))
          = ((if b₀ then (-1 : (𝓞 K)ˣ) else 1) * (if c₀ then -1 else 1)) *
              (((if b₁ then NumberField.Units.fundSystem K ⟨0, _⟩ else 1) *
                (if c₁ then NumberField.Units.fundSystem K ⟨0, _⟩ else 1)) *
              ((if b₂ then NumberField.Units.fundSystem K ⟨1, _⟩ else 1) *
                (if c₂ then NumberField.Units.fundSystem K ⟨1, _⟩ else 1))) := by
              ac_rfl
        _ = _ := by
              rw [hsign, hpow_bool, hpow_bool]
              cases b₀ <;> cases c₀ <;> rfl
    have hrhs_eq :
        w * w = (ζ_rhs : (𝓞 K)ˣ) * ∏ j, (NumberField.Units.fundSystem K j) ^ (e_rhs j) := by
      rw [hprod_two e_rhs, hwe]
      dsimp [ζ_rhs, e_rhs]
      calc ((ζ_w : (𝓞 K)ˣ) *
              ((NumberField.Units.fundSystem K i₀) ^ e_w i₀ *
                (NumberField.Units.fundSystem K i₁) ^ e_w i₁)) *
            ((ζ_w : (𝓞 K)ˣ) *
              ((NumberField.Units.fundSystem K i₀) ^ e_w i₀ *
                (NumberField.Units.fundSystem K i₁) ^ e_w i₁))
          = (ζ_w : (𝓞 K)ˣ) ^ 2 *
              (((NumberField.Units.fundSystem K i₀) ^ e_w i₀ *
                (NumberField.Units.fundSystem K i₀) ^ e_w i₀) *
              ((NumberField.Units.fundSystem K i₁) ^ e_w i₁ *
                (NumberField.Units.fundSystem K i₁) ^ e_w i₁)) := by
              rw [sq]; ac_rfl
        _ = 1 * ((NumberField.Units.fundSystem K i₀) ^ (2 * e_w i₀) *
              (NumberField.Units.fundSystem K i₁) ^ (2 * e_w i₁)) := by
              rw [hζw_sq, ← zpow_add, ← zpow_add, ← two_mul, ← two_mul]
    obtain ⟨_, _, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod K
      (unitCosetRep p hp3 (b₀, b₁, b₂) * unitCosetRep p hp3 (c₀, c₁, c₂))
    have hpair_eq : (ζ_lhs, e_lhs) = (ζ_rhs, e_rhs) :=
      (huniq (ζ_lhs, e_lhs) hlhs_eq).trans (huniq (ζ_rhs, e_rhs) (hw.trans hrhs_eq)).symm
    have hζ_eq : (ζ_lhs : (𝓞 K)ˣ) = (ζ_rhs : (𝓞 K)ˣ) :=
      congrArg (fun p ↦ (p.1 : (𝓞 K)ˣ)) hpair_eq
    have he0_eq : e_lhs i₀ = e_rhs i₀ := congrFun (congrArg Prod.snd hpair_eq) i₀
    have he1_eq : e_lhs i₁ = e_rhs i₁ := congrFun (congrArg Prod.snd hpair_eq) i₁
    dsimp [ζ_lhs, ζ_rhs, d₀] at hζ_eq
    dsimp [e_lhs, e_rhs] at he0_eq he1_eq
    have hi : ¬ (i₁ = i₀) := hi₀_ne_i₁.symm
    simp only [↓reduceIte, hi] at he0_eq he1_eq
    have hbool_even : ∀ (x y : Bool) (n : ℤ),
        (if x then (1 : ℤ) else 0) + (if y then 1 else 0) = 2 * n → x = y := by
      clear * -
      intro x y n h; cases x <;> cases y <;> simp at h ⊢ <;> omega
    have hb₀ : b₀ = c₀ := by
      cases b₀ <;> cases c₀ <;> simp [h1_ne_m1.symm] at hζ_eq ⊢
    have hb₁ : b₁ = c₁ := hbool_even b₁ c₁ (e_w i₀) he0_eq
    have hb₂ : b₂ = c₂ := hbool_even b₂ c₂ (e_w i₁) he1_eq
    rw [hb₀, hb₁, hb₂]

/-- When `2` is inert in `K_p` and `¬ (2 ∣ NumberField.classNumber K_p)`, global units cover every
congruence class `1 + 2 * β` modulo `4 * 𝓞 K_p`. -/
theorem exists_global_unit_eq_one_add_two_mul_add_four_mul
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (hh : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    ∀ β : 𝓞 (CyclicCubicField p),
      ∃ (w : (𝓞 (CyclicCubicField p))ˣ) (c : 𝓞 (CyclicCubicField p)),
        (w : 𝓞 (CyclicCubicField p)) = 1 + 2 * β + 4 * c := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let I₂ := v₂.asIdeal
  let A₂ := 𝓞 K ⧸ I₂
  have _ : Finite A₂ := Ideal.finiteQuotientOfFreeOfNeBot I₂ v₂.ne_bot
  let _ : Fintype A₂ := Fintype.ofFinite A₂
  let _ : Field A₂ := Ideal.Quotient.field I₂
  have hnorm2_int : Algebra.norm ℤ (2 : 𝓞 K) = 8 := by
    have hcoe := Algebra.coe_norm_int (K := K) (2 : 𝓞 K)
    have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (2 : 𝓞 K)) = 8 := by
      have : algebraMap (𝓞 K) K (2 : 𝓞 K) = algebraMap ℚ K (2 : ℚ) := by simp only [map_ofNat]
      rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]; norm_num
    rw [hq] at hcoe; exact_mod_cast hcoe
  have hcard_A₂ : Fintype.card A₂ = 8 := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm v₂.asIdeal = 8
    rw [inertHeightOneSpectrum_asIdeal 2 h2]
    have hspan : Ideal.span {((2 : ℕ) : 𝓞 K)} = Ideal.span {(2 : 𝓞 K)} := by simp
    rw [hspan, Ideal.absNorm_span_singleton, hnorm2_int]; decide
  have hcard_units : Fintype.card A₂ˣ = 7 := by
    rw [Fintype.card_units, hcard_A₂]
  let unitOneModTwo (b : Bool × Bool × Bool) : (𝓞 K)ˣ := (unitCosetRep p hp3 b)⁻¹ ^ 7
  have hmod2 : ∀ b : Bool × Bool × Bool,
      ∃ α : 𝓞 K, (unitOneModTwo b : 𝓞 K) = 1 + 2 * α := by
    intro b
    let u_A : A₂ˣ := Units.map (Ideal.Quotient.mk I₂).toMonoidHom (unitCosetRep p hp3 b)⁻¹
    have hpow7 : u_A ^ 7 = 1 := by rw [← hcard_units]; exact pow_card_eq_one
    have hquot : Ideal.Quotient.mk I₂ ((unitOneModTwo b : 𝓞 K) - 1) = 0 := by
      rw [map_sub, map_one]
      have hcoe : Ideal.Quotient.mk I₂ (unitOneModTwo b : 𝓞 K) = ((u_A ^ 7 : A₂ˣ) : A₂) := by
        dsimp [unitOneModTwo, u_A]; simp [map_pow]
      rw [hcoe, hpow7]; simp
    have hmem : (unitOneModTwo b : 𝓞 K) - 1 ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp hquot
    change _ ∈ v₂.asIdeal at hmem
    rw [inertHeightOneSpectrum_asIdeal 2 h2, Ideal.mem_span_singleton] at hmem
    have h2_coe : ((2 : ℕ) : 𝓞 K) = (2 : 𝓞 K) := rfl
    rw [h2_coe] at hmem
    obtain ⟨α, hα⟩ := hmem
    exact ⟨α, by linear_combination hα⟩
  choose αOf hαOf using hmod2
  let g : (Bool × Bool × Bool) → A₂ := fun b ↦ Ideal.Quotient.mk I₂ (αOf b)
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ hEq
    have hmem : αOf b₁ - αOf b₂ ∈ I₂ :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hEq)
    change _ ∈ v₂.asIdeal at hmem
    rw [inertHeightOneSpectrum_asIdeal 2 h2, Ideal.mem_span_singleton] at hmem
    have h2_coe : ((2 : ℕ) : 𝓞 K) = (2 : 𝓞 K) := rfl
    rw [h2_coe] at hmem
    obtain ⟨δ, hδ⟩ := hmem
    have hα₁ : αOf b₁ = αOf b₂ + 2 * δ := by linear_combination hδ
    have hmul_mod4 : (unitOneModTwo b₁ * unitOneModTwo b₂ : 𝓞 K) =
        (1 : 𝓞 K) ^ 2 + 4 * (αOf b₂ + δ + αOf b₁ * αOf b₂) := by
      rw [hαOf b₁, hαOf b₂]
      calc (1 + 2 * αOf b₁) * (1 + 2 * αOf b₂)
          = 1 + 2 * (αOf b₁ + αOf b₂) + 4 * (αOf b₁ * αOf b₂) := by ring
        _ = 1 ^ 2 + 4 * (αOf b₂ + δ + αOf b₁ * αOf b₂) := by rw [hα₁]; ring
    have hsq_12 : IsSquare (unitOneModTwo b₁ * unitOneModTwo b₂) :=
      unit_isSquare_of_four_dvd_sub_sq p hp3 hh _ ⟨1, _, hmul_mod4⟩
    obtain ⟨z, hz⟩ := hsq_12
    have hsq_rep : IsSquare (unitCosetRep p hp3 b₁ * unitCosetRep p hp3 b₂) := by
      refine ⟨z * (unitCosetRep p hp3 b₁) ^ 4 * (unitCosetRep p hp3 b₂) ^ 4, ?_⟩
      dsimp [unitOneModTwo] at hz
      have hpow78 : ∀ a : (𝓞 K)ˣ, a = a⁻¹ ^ 7 * (a ^ 4) ^ 2 := fun a ↦ by group
      have hcomm4 : ∀ A B C D : (𝓞 K)ˣ, (A * C) * (B * D) = (A * B) * C * D :=
        fun _ _ _ _ ↦ by ac_rfl
      have hcomm_sq : ∀ Z U V : (𝓞 K)ˣ, (Z * Z) * U ^ 2 * V ^ 2 = (Z * U * V) * (Z * U * V) :=
        fun _ _ _ ↦ by simp only [sq]; ac_rfl
      calc unitCosetRep p hp3 b₁ * unitCosetRep p hp3 b₂
          = ((unitCosetRep p hp3 b₁)⁻¹ ^ 7 * ((unitCosetRep p hp3 b₁) ^ 4) ^ 2) *
              ((unitCosetRep p hp3 b₂)⁻¹ ^ 7 * ((unitCosetRep p hp3 b₂) ^ 4) ^ 2) :=
              congrArg₂ (· * ·) (hpow78 _) (hpow78 _)
        _ = ((unitCosetRep p hp3 b₁)⁻¹ ^ 7 * (unitCosetRep p hp3 b₂)⁻¹ ^ 7) *
              ((unitCosetRep p hp3 b₁) ^ 4) ^ 2 * ((unitCosetRep p hp3 b₂) ^ 4) ^ 2 :=
              hcomm4 _ _ _ _
        _ = (z * z) * ((unitCosetRep p hp3 b₁) ^ 4) ^ 2 * ((unitCosetRep p hp3 b₂) ^ 4) ^ 2 := by
              rw [hz]
        _ = (z * (unitCosetRep p hp3 b₁) ^ 4 * (unitCosetRep p hp3 b₂) ^ 4) *
              (z * (unitCosetRep p hp3 b₁) ^ 4 * (unitCosetRep p hp3 b₂) ^ 4) :=
              hcomm_sq _ _ _
    exact (exists_unitCosetRep_mul_sq_and_unique p hp3).2 b₁ b₂ hsq_rep
  have hcard_bool3 : Fintype.card (Bool × Bool × Bool) = Fintype.card A₂ := by
    rw [hcard_A₂]; decide
  have hg_surj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_bool3⟩).2
  intro β
  obtain ⟨b, hb⟩ := hg_surj (Ideal.Quotient.mk I₂ β)
  have hmem : αOf b - β ∈ I₂ :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr hb)
  change _ ∈ v₂.asIdeal at hmem
  rw [inertHeightOneSpectrum_asIdeal 2 h2, Ideal.mem_span_singleton] at hmem
  have h2_coe : ((2 : ℕ) : 𝓞 K) = (2 : 𝓞 K) := rfl
  rw [h2_coe] at hmem
  obtain ⟨c₀, hc₀⟩ := hmem
  refine ⟨unitOneModTwo b, c₀, ?_⟩
  rw [hαOf b, show αOf b = β + 2 * c₀ by linear_combination hc₀]
  ring

/-- Every totally positive unit `u : (𝓞 (CyclicCubicField p))ˣ` (`p` prime, `p % 3 = 1`) has
`ℤ`-norm `+1`. -/
theorem norm_eq_one_of_totpos_unit_cyclicCubicField
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (u : letI : NeZero p := ⟨hp.out.ne_zero⟩; (𝓞 (CyclicCubicField p))ˣ)
    (hpos : letI : NeZero p := ⟨hp.out.ne_zero⟩
      let hTR := isTotallyReal_cyclicCubicField p hp3
      ∀ w : InfinitePlace (CyclicCubicField p),
        0 < w.embedding_of_isReal (hTR.isReal w)
          (algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) (u : 𝓞 (CyclicCubicField p)))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Algebra.norm ℤ (u : 𝓞 (CyclicCubicField p)) = 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  have hTR := isTotallyReal_cyclicCubicField p hp3
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  let emb₀ : K →+* ℝ := w₀.embedding_of_isReal (hTR.isReal w₀)
  have hσ_pos : ∀ τ : K ≃ₐ[ℚ] K,
      0 < emb₀ (τ (algebraMap (𝓞 K) K (u : 𝓞 K))) := by
    intro τ
    let w_τ : InfinitePlace K := w₀.comap τ.toRingHom
    have hEq : emb₀ (τ (algebraMap (𝓞 K) K (u : 𝓞 K))) =
        w_τ.embedding_of_isReal (hTR.isReal w_τ) (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
      have hmk : InfinitePlace.mk (w₀.embedding.comp τ.toRingHom) = w_τ := by
        dsimp [w_τ]; rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      have hreal₀ : ComplexEmbedding.conjugate w₀.embedding = w₀.embedding :=
        ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp (hTR.isReal w₀))
      have hemb : w₀.embedding.comp τ.toRingHom = w_τ.embedding := by
        rcases InfinitePlace.mk_eq_iff.mp (hmk.trans (InfinitePlace.mk_embedding w_τ).symm) with h1 | h2
        · exact h1
        · have hconj : ComplexEmbedding.conjugate (w₀.embedding.comp τ.toRingHom) =
              (ComplexEmbedding.conjugate w₀.embedding).comp τ.toRingHom := rfl
          rw [hconj, hreal₀] at h2
          exact h2
      exact RingHom.congr_fun hemb (algebraMap (𝓞 K) K (u : 𝓞 K))
    rw [hEq]
    exact hpos w_τ
  have hnorm_pos_R : (0 : ℝ) < ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ) := by
    have hcoe_Q : ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℚ) =
        Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)) :=
      Algebra.coe_norm_int (K := K) (u : 𝓞 K)
    have hR : ((Algebra.norm ℤ (u : 𝓞 K) : ℤ) : ℝ) =
        emb₀ (algebraMap ℚ K (Algebra.norm ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)))) := by
      rw [← hcoe_Q]; simp
    rw [hR, Algebra.norm_eq_prod_automorphisms ℚ (algebraMap (𝓞 K) K (u : 𝓞 K)), map_prod]
    exact Finset.prod_pos fun τ _ ↦ hσ_pos τ
  have hunit_norm : IsUnit (Algebra.norm ℤ (u : 𝓞 K)) := u.isUnit.map (Algebra.norm ℤ)
  rcases Int.isUnit_iff.mp hunit_norm with h1 | hm1
  · exact h1
  · exfalso; rw [hm1] at hnorm_pos_R; norm_num at hnorm_pos_R

/-- Hensel square-lifting lemma for `1 + 4 * r` in any `2`-adic completion `F₂` whose residue field
has `(2 : Local.res F₂) = 0`: whenever `residue r = s_res ^ 2 + s_res`, `1 + 4 * (r : F₂)` is a
square in `F₂ˣ`. -/
theorem inertTwo_hensel_sq_one_add_four_mul
    {K_C : Type*} [Field K_C] [NumberField K_C]
    (v₂_C : FinPlace K_C)
    (h2_eq0_res : (2 : Local.res (Place.fin v₂_C).Completion) = 0)
    (r : Local.integers (Place.fin v₂_C).Completion)
    (s_res : Local.res (Place.fin v₂_C).Completion)
    (hs_eq : s_res ^ 2 + s_res =
      IsLocalRing.residue (Local.integers (Place.fin v₂_C).Completion) r) :
    let F₂ := (Place.fin v₂_C).Completion
    ∃ z : F₂ˣ, (z : F₂) ^ 2 = 1 + 4 * (r : F₂) := by
  let F₂ := (Place.fin v₂_C).Completion
  let R₂ := Local.integers F₂
  obtain ⟨s₀, rfl⟩ := IsLocalRing.residue_surjective s_res
  let P_hen : Polynomial R₂ := Polynomial.X ^ 2 + Polynomial.X - Polynomial.C r
  have hP_monic : P_hen.Monic := by
    dsimp [P_hen]; rw [add_sub_assoc]
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) ?_
    refine (Polynomial.degree_sub_le Polynomial.X (Polynomial.C r)).trans_lt ?_
    rw [Polynomial.degree_X_pow]
    exact max_lt (by rw [Polynomial.degree_X]; norm_num)
      ((Polynomial.degree_C_le).trans_lt (by norm_num))
  have hP_eval : P_hen.eval s₀ ∈ IsLocalRing.maximalIdeal R₂ := by
    rw [← IsLocalRing.residue_eq_zero_iff]; dsimp [P_hen]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, map_sub, map_add, map_pow]
    rw [hs_eq, sub_self]
  have hderiv_unit : IsUnit (P_hen.derivative.eval s₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hderiv_eq : P_hen.derivative.eval s₀ = 2 * s₀ + 1 := by
      dsimp [P_hen]
      rw [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]; simp
    rw [hderiv_eq, map_add, map_mul, map_ofNat, h2_eq0_res, zero_mul, zero_add, map_one]
    exact one_ne_zero
  obtain ⟨z_R, hz_eval, _⟩ :=
    HenselianRing.is_henselian P_hen hP_monic s₀ hP_eval
      (hderiv_unit.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R₂)))
  have hz_eq : (z_R : F₂) ^ 2 + (z_R : F₂) = (r : F₂) := by
    have h0 : ((P_hen.eval z_R : R₂) : F₂) = 0 := by
      rw [Polynomial.IsRoot.def.mp hz_eval]; rfl
    dsimp [P_hen] at h0
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h0
    push_cast at h0; linear_combination h0
  let w_R : R₂ := 1 + 2 * z_R
  have hw_unit : IsUnit w_R := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]; dsimp [w_R]
    rw [map_add, map_one, map_mul, map_ofNat, h2_eq0_res, zero_mul, add_zero]
    exact one_ne_zero
  have hw_ne0 : (w_R : F₂) ≠ 0 := fun h0 ↦
    one_ne_zero (by
      have hm := congrArg (fun a : R₂ ↦ (a : F₂)) hw_unit.unit.mul_inv
      have hval : ((hw_unit.unit : R₂) : F₂) = (w_R : F₂) := rfl
      rw [Subring.coe_mul, hval, h0, zero_mul] at hm
      exact hm.symm)
  refine ⟨Units.mk0 (w_R : F₂) hw_ne0, ?_⟩
  change (1 + 2 * (z_R : F₂)) ^ 2 = 1 + 4 * (r : F₂)
  linear_combination 4 * hz_eq

/-- In the inert `2`-adic completion `F₂ = (Place.fin v₂_C).Completion` over `K_C`, `(2 : R₂)`
generates `maximalIdeal R₂`, `#(Local.res F₂) = 8`, and for every `t_R : R₂` either `1 + 4 * t_R`
or `(1 + 4 * t_R) * (-3)` is a square in `F₂ˣ`. -/
theorem inertTwo_completion_max_card_and_mod_four_dichotomy
    (p : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    {K_C : Type*} [Field K_C] [NumberField K_C] [Algebra ℚ K_C]
    (eK : CyclicCubicField p ≃ₐ[ℚ] K_C) :
    let v₂_K : FinPlace (CyclicCubicField p) :=
      inertHeightOneSpectrum (CyclicCubicField p) 2 h2
    let v₂_C : FinPlace K_C := v₂_K.comap eK.symm.toRingHom
    let F₂ := (Place.fin v₂_C).Completion
    let R₂ := Local.integers F₂
    (∀ x : R₂, x ∈ IsLocalRing.maximalIdeal R₂ ↔ (2 : R₂) ∣ x) ∧
    Nat.card (Local.res F₂) = 8 ∧
    (∀ t_R : R₂,
      (∃ z : F₂ˣ, (z : F₂) ^ 2 = 1 + 4 * (t_R : F₂)) ∨
      (∃ z : F₂ˣ, (z : F₂) ^ 2 = (1 + 4 * (t_R : F₂)) * (-3 : F₂))) := by
  let K := CyclicCubicField p
  let eInt : 𝓞 K ≃+* 𝓞 K_C := ringOfIntegersRingEquiv eK.toRingEquiv
  let v₂_K : FinPlace K := inertHeightOneSpectrum K 2 h2
  let v₂_C : FinPlace K_C := v₂_K.comap eK.symm.toRingHom
  have hv₂_C_res : v₂_C.resPrime.val = 2 := by
    have := FinPlace.resPrime_comap eK.symm.toRingHom v₂_K
    exact congrArg Subtype.val this |>.trans (resPrime_inertHeightOneSpectrum 2 h2)
  let F₂ := (Place.fin v₂_C).Completion
  let R₂ := Local.integers F₂
  have heInt_map_symm : ∀ z : 𝓞 K_C,
      eInt (RingOfIntegers.mapRingHom eK.symm.toRingHom z) = z := by
    intro z; ext; exact eK.apply_symm_apply z.1
  have hv₂_C_ideal : v₂_C.asIdeal = Ideal.span {(2 : 𝓞 K_C)} := by
    ext z
    rw [FinPlace.mem_comap_asIdeal, inertHeightOneSpectrum_asIdeal 2 h2,
      Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨eInt q, ?_⟩
      have h1 := congrArg eInt hq
      rw [map_mul, map_natCast, heInt_map_symm z] at h1
      simpa using h1
    · rintro ⟨q_C, hq_C⟩
      refine ⟨eInt.symm q_C, ?_⟩
      apply eInt.injective
      rw [map_mul, map_natCast, RingEquiv.apply_symm_apply, heInt_map_symm z]
      simpa using hq_C
  have habv_two_C : v₂_C.abv (2 : K_C) = (2 : ℝ)⁻¹ := by
    have hres := FinPlace.abv_resPrime v₂_C
    rw [hv₂_C_res] at hres
    have h2_nat : ((2 : ℕ) : K_C) = (2 : K_C) := by norm_num
    have h2_real : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rwa [h2_nat, h2_real] at hres
  have hnorm_two_R₂ : ‖(2 : R₂)‖ = (2 : ℝ)⁻¹ := by
    change ‖(2 : F₂)‖ = (2 : ℝ)⁻¹
    have : (2 : F₂) = algebraMap K_C F₂ (2 : K_C) := (map_ofNat (algebraMap K_C F₂) 2).symm
    rw [this, Place.norm_algebraMap, Place.abv_fin, habv_two_C]
  have hmem_max_iff_dvd_two : ∀ x : R₂, x ∈ IsLocalRing.maximalIdeal R₂ ↔ (2 : R₂) ∣ x := by
    intro x
    rw [Local.mem_maximalIdeal_iff_norm, Local.dvd_iff_norm_le, hnorm_two_R₂]
    constructor
    · intro hlt
      by_cases hx0 : (x : F₂) = 0
      · change ‖(x : F₂)‖ ≤ 2⁻¹; rw [hx0, norm_zero]; norm_num
      · have hpos_norm : 0 < ‖(x : F₂)‖ := norm_pos_iff.mpr hx0
        obtain ⟨k_C, hk_C⟩ := FinPlace.approx_integer v₂_C x x.2 hpos_norm
        have hk_diff_lt : ‖(FinPlace.intHom v₂_C k_C : F₂) - (x : F₂)‖ < ‖(x : F₂)‖ := hk_C
        have hx_le_k : ‖(x : F₂)‖ ≤ v₂_C.abv (k_C : K_C) := by
          have hmax0 := IsUltrametricDist.norm_add_le_max
            ((x : F₂) - (FinPlace.intHom v₂_C k_C : F₂)) (FinPlace.intHom v₂_C k_C : F₂)
          rw [sub_add_cancel, norm_sub_rev] at hmax0
          rcases le_max_iff.mp hmax0 with h1 | h2
          · exact absurd h1 (not_le_of_gt hk_diff_lt)
          · rwa [← FinPlace.norm_intHom v₂_C k_C]
        have hk_lt1 : v₂_C.abv (k_C : K_C) < 1 := by
          rw [← FinPlace.norm_intHom v₂_C k_C]
          have hmax0 := IsUltrametricDist.norm_add_le_max
            ((FinPlace.intHom v₂_C k_C : F₂) - (x : F₂)) (x : F₂)
          rw [sub_add_cancel] at hmax0
          exact hmax0.trans_lt (max_lt (hk_diff_lt.trans hlt) hlt)
        have hk_mem : k_C ∈ v₂_C.asIdeal := (FinPlace.abv_lt_one_iff v₂_C k_C).mp hk_lt1
        rw [hv₂_C_ideal, Ideal.mem_span_singleton] at hk_mem
        obtain ⟨q_C, hq_C⟩ := hk_mem
        have hk_coe : (k_C : K_C) = 2 * (q_C : K_C) := by
          change algebraMap (𝓞 K_C) K_C k_C = 2 * algebraMap (𝓞 K_C) K_C q_C
          rw [hq_C, map_mul, map_ofNat]
        change ‖(x : F₂)‖ ≤ (2 : ℝ)⁻¹
        refine hx_le_k.trans ?_
        rw [hk_coe, map_mul, habv_two_C]
        nlinarith [FinPlace.abv_le_one v₂_C q_C]
    · intro hle
      exact lt_of_le_of_lt hle (by norm_num)
  have _ : Finite (Local.res F₂) := by
    have : Finite (𝓞 K_C ⧸ v₂_C.asIdeal) :=
      Ideal.finiteQuotientOfFreeOfNeBot v₂_C.asIdeal v₂_C.ne_bot
    exact Finite.of_equiv _ (FinPlace.residueEquiv v₂_C).toEquiv
  let _ : Fintype (Local.res F₂) := Fintype.ofFinite (Local.res F₂)
  have hnat_card_res₂ : Nat.card (Local.res F₂) = 8 := by
    rw [FinPlace.card_res v₂_C]
    have hnorm2_int : Algebra.norm ℤ (2 : 𝓞 K) = 8 := by
      have hcoe := Algebra.coe_norm_int (K := K) (2 : 𝓞 K)
      have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (2 : 𝓞 K)) = 8 := by
        have : algebraMap (𝓞 K) K (2 : 𝓞 K) = algebraMap ℚ K (2 : ℚ) := by simp only [map_ofNat]
        rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]; norm_num
      rw [hq] at hcoe; exact_mod_cast hcoe
    have hcard_K : Nat.card (𝓞 K ⧸ v₂_K.asIdeal) = 8 := by
      change Ideal.absNorm v₂_K.asIdeal = 8
      rw [inertHeightOneSpectrum_asIdeal 2 h2]
      have hspan : Ideal.span {((2 : ℕ) : 𝓞 K)} = Ideal.span {(2 : 𝓞 K)} := by simp
      rw [hspan, Ideal.absNorm_span_singleton, hnorm2_int]; decide
    have hspan2 : Ideal.span {((2 : ℕ) : 𝓞 K)} = Ideal.span {(2 : 𝓞 K)} := by simp
    let eQ : (𝓞 K ⧸ v₂_K.asIdeal) ≃+* (𝓞 K_C ⧸ v₂_C.asIdeal) :=
      Ideal.quotEquivOfEq (by rw [inertHeightOneSpectrum_asIdeal 2 h2, hspan2]) |>.trans
        ((Ideal.quotientEquiv (Ideal.span {(2 : 𝓞 K)}) (Ideal.span {(2 : 𝓞 K_C)}) eInt
          (by rw [Ideal.map_span, Set.image_singleton, map_ofNat])).trans
          (Ideal.quotEquivOfEq hv₂_C_ideal.symm))
    change Nat.card (𝓞 K_C ⧸ v₂_C.asIdeal) = 8
    exact (Nat.card_congr eQ.symm.toEquiv).trans hcard_K
  have hcard_res₂ : Fintype.card (Local.res F₂) = 8 := by
    rw [← Nat.card_eq_fintype_card, hnat_card_res₂]
  have h2_res0 : IsLocalRing.residue R₂ (2 : R₂) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((hmem_max_iff_dvd_two 2).mpr (dvd_refl 2))
  have hres_not1 : ∀ z : Local.res F₂, z ^ 2 + z ≠ 1 := by
    intro z hz
    obtain ⟨x_C, hx_C⟩ := FinPlace.red_surjective v₂_C z
    let x_K : 𝓞 K := eInt.symm x_C
    have hx_mem_C : x_C ^ 2 + x_C - 1 ∈ v₂_C.asIdeal := by
      rw [← FinPlace.red_eq_zero v₂_C, map_sub, map_add, map_pow, map_one, hx_C, hz, sub_self]
    rw [hv₂_C_ideal, Ideal.mem_span_singleton] at hx_mem_C
    obtain ⟨q_C, hq_C⟩ := hx_mem_C
    have hx_mem_K : x_K ^ 2 + x_K - 1 ∈ Ideal.span {(2 : 𝓞 K)} := by
      rw [Ideal.mem_span_singleton]
      refine ⟨eInt.symm q_C, ?_⟩
      apply eInt.injective
      rw [map_sub, map_add, map_pow, map_one, map_mul, map_ofNat]
      simp only [x_K, RingEquiv.apply_symm_apply]
      exact hq_C
    exact not_mem_span_two_sq_add_self_sub_one p hp3 x_K hx_mem_K
  let asFn : Local.res F₂ → Local.res F₂ := fun s ↦ s ^ 2 + s
  let S₁ : Finset (Local.res F₂) := Finset.univ.image asFn
  let S₂_res : Finset (Local.res F₂) := S₁.image (fun x ↦ x + 1)
  have h2_eq0_res : (2 : Local.res F₂) = 0 := by
    rw [← map_ofNat (IsLocalRing.residue R₂) 2, h2_res0]
  have hS₁_card : 4 ≤ S₁.card := by
    have hle : (Finset.univ : Finset (Local.res F₂)).card ≤ 2 * S₁.card := by
      have hbi : (Finset.univ : Finset (Local.res F₂)) =
          S₁.biUnion (fun y ↦ Finset.univ.filter (fun s ↦ asFn s = y)) := by
        ext s; simp [S₁]
      rw [hbi]
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ y ∈ S₁, (Finset.univ.filter (fun s ↦ asFn s = y)).card
          ≤ ∑ _y ∈ S₁, 2 := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            obtain ⟨s₀, _, rfl⟩ := Finset.mem_image.mp hy
            have hsub : Finset.univ.filter (fun s ↦ asFn s = asFn s₀) ⊆ {s₀, s₀ + 1} := by
              intro s hs
              have hEq : s ^ 2 + s = s₀ ^ 2 + s₀ := (Finset.mem_filter.mp hs).2
              have hfac : (s - s₀) * (s - s₀ + 1) = 0 := by
                calc (s - s₀) * (s - s₀ + 1)
                    = (s ^ 2 + s) - (s₀ ^ 2 + s₀) - (2 : Local.res F₂) * s₀ * (s - s₀) := by ring
                  _ = 0 := by rw [hEq, h2_eq0_res]; ring
              rcases mul_eq_zero.mp hfac with h0 | h1
              · rw [Finset.mem_insert, Finset.mem_singleton]
                exact Or.inl (sub_eq_zero.mp h0)
              · rw [Finset.mem_insert, Finset.mem_singleton]
                refine Or.inr ?_
                have h2s : (s - (s₀ + 1)) + (2 : Local.res F₂) = s - s₀ + 1 := by ring
                rw [h2_eq0_res, add_zero] at h2s
                exact sub_eq_zero.mp (h2s.trans h1)
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
        _ = 2 * S₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.card_univ, hcard_res₂] at hle
    omega
  have hdisj : Disjoint S₁ S₂_res := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w, hw₁, hw_eq⟩ := Finset.mem_image.mp hz₂
    obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp hw₁
    dsimp [asFn] at hw_eq
    have hsum : (s₁ - s₂) ^ 2 + (s₁ - s₂) = 1 := by
      have hid : (s₁ - s₂) ^ 2 + (s₁ - s₂) =
          (s₁ ^ 2 + s₁) - (s₂ ^ 2 + s₂) + (2 : Local.res F₂) * (s₂ ^ 2 - s₁ * s₂) := by ring
      rw [hid, ← hw_eq, h2_eq0_res]; ring
    exact hres_not1 (s₁ - s₂) hsum
  have hS₂_card : S₂_res.card = S₁.card :=
    Finset.card_image_of_injective S₁ (fun _ _ h ↦ add_right_cancel h)
  have hunion_univ : S₁ ∪ S₂_res = Finset.univ := by
    refine Finset.eq_univ_of_card (S₁ ∪ S₂_res) ?_
    have hle : (S₁ ∪ S₂_res).card ≤ 8 :=
      (Finset.card_le_univ _).trans (le_of_eq hcard_res₂)
    have hge : 8 ≤ (S₁ ∪ S₂_res).card := by
      rw [Finset.card_union_of_disjoint hdisj, hS₂_card]; omega
    rw [hcard_res₂]; omega
  have hhensel_sq : ∀ r : R₂, IsLocalRing.residue R₂ r ∈ S₁ →
      ∃ z : F₂ˣ, (z : F₂) ^ 2 = 1 + 4 * (r : F₂) := by
    intro r hr
    obtain ⟨s_res, _, hs_eq⟩ := Finset.mem_image.mp hr
    exact inertTwo_hensel_sq_one_add_four_mul v₂_C h2_eq0_res r s_res hs_eq
  refine ⟨hmem_max_iff_dvd_two, hnat_card_res₂, fun t_R ↦ ?_⟩
  have hmem_u : IsLocalRing.residue R₂ t_R ∈ S₁ ∪ S₂_res := by
    rw [hunion_univ]; exact Finset.mem_univ _
  rcases Finset.mem_union.mp hmem_u with hS1 | hS2
  · exact Or.inl (hhensel_sq t_R hS1)
  · obtain ⟨w_res, hw_S1, hw_eq⟩ := Finset.mem_image.mp hS2
    let t'_R : R₂ := t_R - 1 - 4 * t_R
    have ht'_S1 : IsLocalRing.residue R₂ t'_R ∈ S₁ := by
      have hEq_res : IsLocalRing.residue R₂ t'_R = w_res := by
        apply add_right_cancel (b := (1 : Local.res F₂))
        rw [hw_eq]
        dsimp only [t'_R]
        rw [map_sub, map_sub, map_one, map_mul]
        have h40 : IsLocalRing.residue R₂ (4 : R₂) = 0 := by
          rw [show (4 : R₂) = 2 * 2 by norm_num, map_mul, h2_res0, zero_mul]
        rw [h40, zero_mul, sub_zero]; ring
      rwa [hEq_res]
    obtain ⟨z_Fu, hz_Fu⟩ := hhensel_sq t'_R ht'_S1
    refine Or.inr ⟨z_Fu, ?_⟩
    rw [hz_Fu]
    change 1 + 4 * ((t_R : F₂) - 1 - 4 * (t_R : F₂)) = (1 + 4 * (t_R : F₂)) * (-3 : F₂)
    ring

/-- Auxiliary local `2`-adic unramifiedness lemma: if `ψ : Hecke K_C` (`ψ ^ 2 = 1`) vanishes on
all global integral units `(𝓞 K_C)ˣ` and on `-3` at the unique inert place `v₂_C` above `2`, and
`¬ (2 ∣ NumberField.classNumber K_p)`, then `ψ.Unramified v₂_C`. -/
theorem hecke_unramified_inertTwo_of_global_and_negThree [Reciprocity]
    (p : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (hh : ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)))
    {K_C : Type} [Field K_C] [NumberField K_C] [Algebra ℚ K_C] [Algebra K_C ℂ]
    (eK : CyclicCubicField p ≃ₐ[ℚ] K_C)
    (v₂_C : FinPlace K_C)
    (hv₂_C : v₂_C = FinPlace.comap eK.symm.toRingHom
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2))
    (ψ : Hecke K_C)
    (hψ2 : ψ ^ 2 = 1)
    (hψ₂_global_unit : ∀ t : (𝓞 K_C)ˣ,
      ψ.component (.fin v₂_C)
        (Idele.diag (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t) (.fin v₂_C)) = 1)
    (hψ₂_neg3 :
      let neg3_K : K_Cˣ := Units.mk0 (-3 : K_C) (by norm_num)
      ψ.component (.fin v₂_C) (Idele.diag neg3_K (.fin v₂_C)) = 1) :
    ψ.Unramified v₂_C := by
  let K := CyclicCubicField p
  let eInt : 𝓞 K ≃+* 𝓞 K_C := ringOfIntegersRingEquiv eK.toRingEquiv
  let neg3_K : K_Cˣ := Units.mk0 (-3 : K_C) (by norm_num)
  let F₂ := (Place.fin v₂_C).Completion
  let R₂ := Local.integers F₂
  have hdic :
      (∀ x : R₂, x ∈ IsLocalRing.maximalIdeal R₂ ↔ (2 : R₂) ∣ x) ∧
      Nat.card (Local.res F₂) = 8 ∧
      (∀ t_R : R₂,
        (∃ z : F₂ˣ, (z : F₂) ^ 2 = 1 + 4 * (t_R : F₂)) ∨
        (∃ z : F₂ˣ, (z : F₂) ^ 2 = (1 + 4 * (t_R : F₂)) * (-3 : F₂))) := by
    subst hv₂_C
    exact inertTwo_completion_max_card_and_mod_four_dichotomy p hp3 h2 eK
  obtain ⟨hmem_max_iff_dvd_two, hnat_card_res₂, hdichot⟩ := hdic
  have _ : Finite (Local.res F₂) := Nat.finite_of_card_ne_zero (by rw [hnat_card_res₂]; decide)
  let _ : Fintype (Local.res F₂) := Fintype.ofFinite (Local.res F₂)
  have hcard_res₂ : Fintype.card (Local.res F₂) = 8 := by
    rw [← Nat.card_eq_fintype_card, hnat_card_res₂]
  intro y hy
  have hy_norm1 : ‖(y : F₂)‖ = 1 := by
    rw [← Idele.mem_subgroup_ord, FinPlace.ord_eq_iff, neg_zero, zpow_zero] at hy
    exact hy
  let y_R : R₂ := ⟨(y : F₂), hy_norm1.le⟩
  have hy_inv_norm1 : ‖((y⁻¹ : F₂ˣ) : F₂)‖ = 1 := by
    have hmul : ‖(y : F₂)‖ * ‖((y⁻¹ : F₂ˣ) : F₂)‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    rw [hy_norm1, one_mul] at hmul; exact hmul
  let y_R_inv : R₂ := ⟨((y⁻¹ : F₂ˣ) : F₂), hy_inv_norm1.le⟩
  let y_Ru : R₂ˣ :=
    { val := y_R
      inv := y_R_inv
      val_inv := Subtype.ext y.mul_inv
      inv_val := Subtype.ext y.inv_mul }
  have hcard_res_units : Fintype.card (Local.res F₂)ˣ = 7 := by
    rw [Fintype.card_units, hcard_res₂]
  let res_u : (Local.res F₂)ˣ := Units.map (IsLocalRing.residue R₂).toMonoidHom y_Ru⁻¹
  have hpow7 : res_u ^ 7 = 1 := by rw [← hcard_res_units]; exact pow_card_eq_one
  have hy7_mem : ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) - 1 ∈ IsLocalRing.maximalIdeal R₂ := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one]
    have hcoe : IsLocalRing.residue R₂ ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) =
        ((res_u ^ 7 : (Local.res F₂)ˣ) : Local.res F₂) := by
      dsimp [res_u]; simp [map_pow]
    rw [hcoe, hpow7]; simp
  obtain ⟨α_R, hα_R⟩ := (hmem_max_iff_dvd_two _).mp hy7_mem
  have hy7_eq : ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) = 1 + 2 * α_R := by linear_combination hα_R
  obtain ⟨β_C, hβ_C⟩ := v₂_C.approx_integer α_R α_R.2 zero_lt_one
  have hα_sub_mem : α_R - FinPlace.intHom v₂_C β_C ∈ IsLocalRing.maximalIdeal R₂ := by
    rw [Local.mem_maximalIdeal_iff_norm]
    change ‖(α_R : F₂) - (FinPlace.intHom v₂_C β_C : F₂)‖ < 1
    rw [norm_sub_rev]
    exact hβ_C
  obtain ⟨δ_R, hδ_R⟩ := (hmem_max_iff_dvd_two _).mp hα_sub_mem
  have hα_eq : α_R = FinPlace.intHom v₂_C β_C + 2 * δ_R := by linear_combination hδ_R
  obtain ⟨w_K, c_K, hw_K⟩ :=
    exists_global_unit_eq_one_add_two_mul_add_four_mul p hp3 h2 hh (eInt.symm β_C)
  let w_C : (𝓞 K_C)ˣ := Units.map eInt.toMonoidHom w_K
  have hw_C : (w_C : 𝓞 K_C) = 1 + 2 * β_C + 4 * eInt c_K := by
    change eInt (w_K : 𝓞 K) = 1 + 2 * β_C + 4 * eInt c_K
    rw [hw_K, map_add, map_add, map_one, map_mul, map_mul, map_ofNat, map_ofNat,
      RingEquiv.apply_symm_apply]
  let w_Ru : R₂ˣ := Units.map (FinPlace.intHom v₂_C).toMonoidHom w_C
  have hdiff_mod4 : ∃ d_R : R₂,
      ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) - (w_Ru : R₂) = 4 * d_R := by
    refine ⟨δ_R - FinPlace.intHom v₂_C (eInt c_K), ?_⟩
    apply Subtype.ext
    have h1 : (((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) : F₂) = 1 + 2 * (α_R : F₂) :=
      congrArg Subtype.val hy7_eq
    have h2 : (α_R : F₂) = algebraMap K_C F₂ (β_C : K_C) + 2 * (δ_R : F₂) :=
      congrArg Subtype.val hα_eq
    have h3 : ((w_Ru : R₂) : F₂) =
        1 + 2 * algebraMap K_C F₂ (β_C : K_C) + 4 * algebraMap K_C F₂ (eInt c_K : K_C) := by
      let f_int : 𝓞 K_C →+* F₂ := (algebraMap K_C F₂).comp (algebraMap (𝓞 K_C) K_C)
      change f_int (w_C : 𝓞 K_C) = 1 + 2 * f_int β_C + 4 * f_int (eInt c_K)
      rw [hw_C, map_add, map_add, map_one, map_mul, map_mul, map_ofNat, map_ofNat]
    change (((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) : F₂) - ((w_Ru : R₂) : F₂) =
      4 * ((δ_R : F₂) - algebraMap K_C F₂ (eInt c_K : K_C))
    rw [h1, h2, h3]; ring
  obtain ⟨d_R, hd_R⟩ := hdiff_mod4
  let q_Ru : R₂ˣ := (y_Ru⁻¹ ^ 7) * w_Ru⁻¹
  have hq_mod4 : ∃ t_R : R₂, (q_Ru : R₂) = 1 + 4 * t_R := by
    refine ⟨d_R * ((w_Ru⁻¹ : R₂ˣ) : R₂), ?_⟩
    change ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) * ((w_Ru⁻¹ : R₂ˣ) : R₂) = _
    have h1 : ((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) = (w_Ru : R₂) + 4 * d_R := by linear_combination hd_R
    rw [h1, add_mul, Units.mul_inv]; ring
  obtain ⟨t_R, ht_R⟩ := hq_mod4
  have hcomp2 : (ψ.component (.fin v₂_C)) ^ 2 = 1 := by
    rw [← Hecke.component_pow, hψ2, Hecke.component_one]
  have hsq_triv : ∀ z : F₂ˣ, ψ.component (.fin v₂_C) (z ^ 2) = 1 := by
    intro z; rw [map_pow, ← Char.pow_apply, hcomp2, Char.one_apply]
  let w_Fu : F₂ˣ := Idele.diag (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom w_C) (.fin v₂_C)
  have hw_Fu_coe : (w_Fu : F₂) = ((w_Ru : R₂) : F₂) := rfl
  let q_Fu : F₂ˣ := (y⁻¹ ^ 7) * w_Fu⁻¹
  have hq_Fu_coe : (q_Fu : F₂) = 1 + 4 * (t_R : F₂) := by
    have h1 : (q_Fu : F₂) = ((q_Ru : R₂) : F₂) := by
      have hinv_eq : ((w_Fu⁻¹ : F₂ˣ) : F₂) = (((w_Ru⁻¹ : R₂ˣ) : R₂) : F₂) := by
        apply mul_left_cancel₀ w_Fu.ne_zero
        rw [Units.mul_inv, hw_Fu_coe]
        exact (congrArg (fun a : R₂ ↦ (a : F₂)) w_Ru.mul_inv).symm
      change ((y⁻¹ ^ 7 * w_Fu⁻¹ : F₂ˣ) : F₂) = (((y_Ru⁻¹ ^ 7 : R₂ˣ) : R₂) : F₂) *
        (((w_Ru⁻¹ : R₂ˣ) : R₂) : F₂)
      rw [Units.val_mul, Units.val_pow_eq_pow_val, hinv_eq]
      rfl
    rw [h1, ht_R]; rfl
  have hψ_q : ψ.component (.fin v₂_C) q_Fu = 1 := by
    rcases hdichot t_R with ⟨z_Fu, hz_Fu⟩ | ⟨z_Fu, hz_Fu⟩
    · have hq_sq : q_Fu = z_Fu ^ 2 := by
        apply Units.ext; rw [Units.val_pow_eq_pow_val, hz_Fu, hq_Fu_coe]
      rw [hq_sq]; exact hsq_triv z_Fu
    · let neg3_Fu : F₂ˣ := Idele.diag neg3_K (.fin v₂_C)
      have hneg3_coe : (neg3_Fu : F₂) = -3 := by
        change algebraMap K_C F₂ (-3 : K_C) = -3
        rw [map_neg, map_ofNat]
      have hmul_sq : q_Fu * neg3_Fu = z_Fu ^ 2 := by
        apply Units.ext
        rw [Units.val_mul, Units.val_pow_eq_pow_val, hz_Fu, hq_Fu_coe, hneg3_coe]
      have hmul1 : ψ.component (.fin v₂_C) (q_Fu * neg3_Fu) = 1 := by
        rw [hmul_sq]; exact hsq_triv z_Fu
      rw [map_mul, hψ₂_neg3, mul_one] at hmul1
      exact hmul1
  have hy7_ψ : ψ.component (.fin v₂_C) (y⁻¹ ^ 7) = 1 := by
    have heq : y⁻¹ ^ 7 = q_Fu * w_Fu := by
      dsimp only [q_Fu]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [heq, map_mul, hψ_q, hψ₂_global_unit w_C, one_mul]
  have hy_eq : y = (y⁻¹ ^ 7) * (y ^ 4) ^ 2 := by
    calc y = y * 1 := (mul_one y).symm
      _ = y * ((y⁻¹) ^ 7 * y ^ 7) := by rw [← mul_pow, inv_mul_cancel, one_pow]
      _ = (y⁻¹ ^ 7) * (y ^ 4) ^ 2 := by group
  rw [hy_eq, map_mul, hy7_ψ, hsq_triv (y ^ 4), one_mul]

/-- **Totally Positive Units Are Global Squares Over Odd-`h` Cyclic Cubic Fields (`2, 3` Inert)**:
Whenever `p` is prime (`p % 3 = 1`), `2` and `3` are inert in `K_p = CyclicCubicField p`, and
`¬ (2 ∣ NumberField.classNumber K_p)`, every totally positive unit `u : (𝓞 K_p)ˣ` is a square in
`(𝓞 K_p)ˣ`. -/
theorem totpos_unit_isSquare_cyclicCubicField
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hh : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p)))
    (u : letI : NeZero p := ⟨hp.out.ne_zero⟩; (𝓞 (CyclicCubicField p))ˣ)
    (hpos : letI : NeZero p := ⟨hp.out.ne_zero⟩
      let hTR := isTotallyReal_cyclicCubicField p hp3
      ∀ w : InfinitePlace (CyclicCubicField p),
        0 < w.embedding_of_isReal (hTR.isReal w)
          (algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) (u : 𝓞 (CyclicCubicField p)))) :
    IsSquare u := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hCFT : CFT.Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have : Reciprocity := hCFT.toReciprocity
  let K := CyclicCubicField p
  have hTR_K := isTotallyReal_cyclicCubicField p hp3
  let K_C := cyclicCubicComplexSubfield p
  have hTR_C : NumberField.IsTotallyReal K_C := isTotallyReal_cyclicCubicComplexSubfield p hp3
  let eK := cyclicCubicComplexEquiv p
  let eInt : 𝓞 K ≃+* 𝓞 K_C := ringOfIntegersRingEquiv eK.toRingEquiv
  let u_C : (𝓞 K_C)ˣ := Units.map eInt.toMonoidHom u
  let u_K : K_Cˣ := Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom u_C
  have hnorm1 : Algebra.norm ℤ (u : 𝓞 K) = 1 :=
    norm_eq_one_of_totpos_unit_cyclicCubicField p hp3 u hpos
  have hu_C_pos : ∀ w : InfinitePlace K_C,
      0 < w.embedding_of_isReal (hTR_C.isReal w) (u_K : K_C) := by
    intro w
    let w_K : InfinitePlace K := w.comap eK.toRingHom
    have hEq : w.embedding_of_isReal (hTR_C.isReal w) (u_K : K_C) =
        w_K.embedding_of_isReal (hTR_K.isReal w_K) (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
      apply Complex.ofReal_injective
      rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_of_isReal_apply]
      have hmk : InfinitePlace.mk (w.embedding.comp eK.toRingHom) = w_K := by
        dsimp [w_K]; rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      have hreal_w : ComplexEmbedding.conjugate w.embedding = w.embedding :=
        ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp (hTR_C.isReal w))
      have hemb : w.embedding.comp eK.toRingHom = w_K.embedding := by
        rcases InfinitePlace.mk_eq_iff.mp (hmk.trans (InfinitePlace.mk_embedding w_K).symm) with h1 | h2
        · exact h1
        · have hconj : ComplexEmbedding.conjugate (w.embedding.comp eK.toRingHom) =
              (ComplexEmbedding.conjugate w.embedding).comp eK.toRingHom := rfl
          rw [hconj, hreal_w] at h2; exact h2
      have hval : eK (algebraMap (𝓞 K) K (u : 𝓞 K)) = (u_K : K_C) := rfl
      rw [← hval]
      exact RingHom.congr_fun hemb (algebraMap (𝓞 K) K (u : 𝓞 K))
    rw [hEq]; exact hpos w_K
  have h_neg1 : IsPrimitiveRoot (-1 : K_C) 2 := isPrimitiveRoot_neg_one_two
  let χ : GalChar K_C := Kummer.symbol h_neg1 u_K
  let ψ : Hecke K_C := χ.hecke
  have hm : Match χ ψ := GalChar.match_hecke χ
  have hχ2 : χ ^ 2 = 1 := Kummer.symbol_pow h_neg1 u_K
  have hψ2 : ψ ^ 2 = 1 := by
    dsimp [ψ]; rw [← GalChar.hecke_pow, hχ2, GalChar.hecke_one]
  -- Step 1: `ψ.parity w = 1` and `ψ.component (.inf w) ≡ 1` at every infinite place `w`.
  have hpar_all_one : ∀ w : InfinitePlace K_C, ψ.parity w = 1 :=
    fun w ↦ (hecke_parity_kummer_two_iff_pos h_neg1 u_K hm w).1.mpr (hu_C_pos w)
  have hinf_triv : ∀ (w : InfinitePlace K_C) (y : (Place.inf w).Completionˣ),
      ψ.component (.inf w) y = 1 := by
    intro w y
    have hw_real := hTR_C.isReal w
    let eR : (Place.inf w).Completion ≃+* ℝ := Place.Infinity.ringEquivReal hw_real
    set y_R : ℝ := eR (y : (Place.inf w).Completion)
    have hy_R_ne : y_R ≠ 0 := (_root_.map_ne_zero eR).mpr y.ne_zero
    have hcomp2 : (ψ.component (.inf w)) ^ 2 = 1 := by
      rw [← Hecke.component_pow, hψ2, Hecke.component_one]
    rcases lt_or_gt_of_ne hy_R_ne with hneg | hpos_y
    · let z_u : (Place.inf w).Completionˣ :=
        Units.mk0 (eR.symm (Real.sqrt (-y_R)))
          ((_root_.map_ne_zero eR.symm).mpr (Real.sqrt_ne_zero'.mpr (by linarith)))
      have hy_eq : y = (-1 : (Place.inf w).Completionˣ) * z_u ^ 2 := by
        apply Units.ext; apply eR.injective
        rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val,
          map_mul, map_neg, map_one, map_pow]
        dsimp [z_u]; rw [RingEquiv.apply_symm_apply, Real.sq_sqrt (by linarith)]; ring
      rw [hy_eq, map_mul, map_pow, ← Char.pow_apply, hcomp2, Char.one_apply, mul_one]
      exact hpar_all_one w
    · let z_u : (Place.inf w).Completionˣ :=
        Units.mk0 (eR.symm (Real.sqrt y_R))
          ((_root_.map_ne_zero eR.symm).mpr (Real.sqrt_ne_zero'.mpr hpos_y))
      have hy_eq : y = z_u ^ 2 := by
        apply Units.ext; apply eR.injective
        rw [Units.val_pow_eq_pow_val, map_pow]
        dsimp [z_u]; rw [RingEquiv.apply_symm_apply, Real.sq_sqrt hpos_y.le]
      rw [hy_eq, map_pow, ← Char.pow_apply, hcomp2, Char.one_apply]
  -- Step 2: `ψ.Unramified v` for every finite place `v` with `v.resPrime.val ≠ 2`.
  have hu_C_ord0 : ∀ (t : (𝓞 K_C)ˣ) (v : FinPlace K_C),
      v.ord ((Place.fin v).algebraUnits (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t)) = 0 := by
    intro t v
    rw [FinPlace.ord_eq_iff, neg_zero, zpow_zero, Place.coe_algebraUnits, Place.norm_algebraMap,
      Place.abv_fin]
    have hval_eq : ((Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t : K_Cˣ) : K_C) =
        ((t : 𝓞 K_C) : K_C) := rfl
    rw [hval_eq]
    have hle1 : v.abv ((t : 𝓞 K_C) : K_C) ≤ 1 := v.abv_le_one (t : 𝓞 K_C)
    have hle2 : v.abv (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) ≤ 1 := v.abv_le_one ↑t⁻¹
    have hmul1 : v.abv ((t : 𝓞 K_C) : K_C) * v.abv (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) = 1 := by
      rw [← map_mul]
      have : ((t : 𝓞 K_C) : K_C) * (((t⁻¹ : (𝓞 K_C)ˣ) : 𝓞 K_C) : K_C) = 1 :=
        congrArg (algebraMap (𝓞 K_C) K_C) t.mul_inv
      rw [this, map_one]
    exact le_antisymm hle1 (by nlinarith [v.abv.nonneg ((t : 𝓞 K_C) : K_C)])
  have hψ_unram_odd : ∀ v : FinPlace K_C, v.resPrime.val ≠ 2 → ψ.Unramified v := by
    intro v hv2
    have hndvd : ¬ v.resPrime.val ∣ 2 := fun hdvd ↦
      hv2 ((Nat.prime_dvd_prime_iff_eq v.resPrime.2 Nat.prime_two).mp hdvd)
    refine Kummer.symbol_unramified h_neg1 u_K v hndvd ?_
    rw [hu_C_ord0 u_C v]
    exact dvd_zero 2
  -- Step 3: At every place `v` above `3`, `u` is a local square, so `ψ.component (.fin v) ≡ 1`.
  have hψ_three_triv : ∀ (v : FinPlace K_C), v.resPrime.val = 3 →
      ∀ y : (Place.fin v).Completionˣ, ψ.component (.fin v) y = 1 := by
    intro v hv3 y
    let v_K : FinPlace K := v.comap eK.toRingHom
    have hv_K_res : v_K.resPrime.val = 3 := by
      have := FinPlace.resPrime_comap eK.toRingHom v
      exact congrArg Subtype.val this |>.trans hv3
    have hv_K_eq : (v_K : HeightOneSpectrum (𝓞 K)) = inertHeightOneSpectrum K 3 h3 :=
      (eq_inertHeightOneSpectrum_iff_resPrime h3 v_K).mpr hv_K_res
    obtain ⟨s_adic, hs_adic⟩ :=
      isSquare_adicCompletion_of_norm_eq_one_and_odd_inert p hp3 (by decide : 3 ≠ 2) h3 u hnorm1
    let v₃ := inertHeightOneSpectrum K 3 h3
    let e_adic := adicCompletionAlgEquivPlaceCompletion v₃
    let s_pl₃ : (Place.fin (v₃ : FinPlace K)).Completion := e_adic.symm s_adic
    have hs_pl₃_sq : s_pl₃ * s_pl₃ =
        algebraMap K (Place.fin (v₃ : FinPlace K)).Completion (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
      apply e_adic.injective
      rw [map_mul, AlgEquiv.apply_symm_apply, ← hs_adic, AlgEquiv.commutes]
    obtain ⟨ι, hι⟩ := exists_finPlace K_C v
    have hpl_comap_inv : ((pPlace K_C ι).place).comap eK.toRingHom = Place.fin (v₃ : FinPlace K) := by
      change (Place.fin (finPlace K_C ι)).comap eK.toRingHom = Place.fin (v₃ : FinPlace K)
      rw [hι, Place.comap_fin]
      exact congrArg Place.fin hv_K_eq
    let φ_map : (Place.fin (v₃ : FinPlace K)).Completion →+* (pPlace K_C ι).place.Completion :=
      Place.map eK.toRingHom hpl_comap_inv
    let s_loc : localField K_C ι := Local.completionEquiv K_C ι (φ_map s_pl₃)
    have hs_loc_sq : (s_loc : Qpbar v.resPrime) ^ 2 = ι (inclQbar K_C (u_K : K_C)) := by
      have h1 : φ_map s_pl₃ * φ_map s_pl₃ =
          algebraMap K_C (pPlace K_C ι).place.Completion (u_K : K_C) := by
        rw [← map_mul, hs_pl₃_sq, Place.map_algebraMap]
        rfl
      have h2 := congrArg (Local.completionEquiv K_C ι) h1
      rw [map_mul, Local.completionEquiv_apply] at h2
      have h3 := congrArg Subtype.val h2
      rw [sq]
      exact h3
    let r : qbar := Kummer.root 2 u_K
    have hr_ne : r ≠ 0 := Kummer.root_ne u_K
    have hr_pow : (ι r) ^ 2 = (s_loc : Qpbar v.resPrime) ^ 2 := by
      rw [hs_loc_sq, ← map_pow, Kummer.root_pow]
    have hr_mem_loc : ι r ∈ localField K_C ι := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_pow with hEq | hNeg
      · rw [hEq]; exact s_loc.2
      · rw [hNeg]; exact neg_mem s_loc.2
    have hdec := (hm.localInfo ι).decomposition
    rw [hι] at hdec
    have hy_mem : ψ.component (.fin v) y ∈ Set.range (ψ.component (.fin v)) := ⟨y, rfl⟩
    rw [← hdec] at hy_mem
    obtain ⟨g, hg_eq⟩ := hy_mem
    rw [← hg_eq]
    change Kummer.symbol h_neg1 u_K (resK K_C ι g) = 1
    rw [Kummer.symbol_apply, div_eq_one_iff_eq hr_ne]
    change resQ ι g r = r
    apply ι.injective
    rw [resQ_apply]
    rw [mem_localField] at hr_mem_loc
    exact hr_mem_loc g.1 g.2
  -- Step 4: Unique inert place `v₂_C` above `2`, and `ψ_2(w_C) = 1` for global units & `ψ_2(-3) = 1`.
  let v₂_K : FinPlace K := inertHeightOneSpectrum K 2 h2
  let v₂_C : FinPlace K_C := v₂_K.comap eK.symm.toRingHom
  have hv₂_C_res : v₂_C.resPrime.val = 2 := by
    have := FinPlace.resPrime_comap eK.symm.toRingHom v₂_K
    exact congrArg Subtype.val this |>.trans (resPrime_inertHeightOneSpectrum 2 h2)
  have hv₂_C_unique : ∀ v : FinPlace K_C, v.resPrime.val = 2 → v = v₂_C := by
    intro v hv2
    let v' : FinPlace K := v.comap eK.toRingHom
    have hv'_res : v'.resPrime.val = 2 :=
      (congrArg Subtype.val (FinPlace.resPrime_comap eK.toRingHom v)).trans hv2
    have hv'_eq : (v' : HeightOneSpectrum (𝓞 K)) = v₂_K :=
      (eq_inertHeightOneSpectrum_iff_resPrime h2 v').mpr hv'_res
    have h1 : (Place.fin v').comap eK.symm.toRingHom = Place.fin v := by
      apply Place.ext; intro z
      rw [Place.abv_comap, Place.abv_fin, Place.abv_fin, FinPlace.abv_comap]
      change v.abv (eK (eK.symm z)) = v.abv z
      rw [eK.apply_symm_apply]
    have h2 : (Place.fin v').comap eK.symm.toRingHom = Place.fin v₂_C := by
      have : v' = v₂_K := hv'_eq
      rw [this]; rfl
    exact Place.fin.inj (h1.symm.trans h2)
  have hdiag_eval_at_two : ∀ x_K : K_Cˣ,
      (∀ v : FinPlace K_C, v ≠ v₂_C →
        ψ.component (.fin v) (Idele.diag x_K (.fin v)) = 1) →
      ψ.component (.fin v₂_C) (Idele.diag x_K (.fin v₂_C)) = 1 := by
    intro x_K hother
    let x := Idele.diag x_K
    let S₂ : Finset (Place K_C) := {Place.fin v₂_C}
    have hsupp : ∀ w : Place K_C,
        w ∉ S₂ → ψ.toChar.toMonoidHom (Idele.single w (x w)) = 1 := by
      intro w hw
      change ψ.component w (x w) = 1
      cases w with
      | inf w_inf => exact hinf_triv w_inf (x (.inf w_inf))
      | fin v_fin =>
        have hv_ne : v_fin ≠ v₂_C := fun hEq ↦ hw (by simp [S₂, hEq])
        exact hother v_fin hv_ne
    have hhas1 : HasProd (fun w : Place K_C ↦ ψ.toChar.toMonoidHom (Idele.single w (x w)))
        (ψ.toChar.toMonoidHom x) :=
      (Idele.hasProd_single x).map ψ.toChar.toMonoidHom ψ.continuous
    have hhas2 : HasProd (fun w : Place K_C ↦ ψ.toChar.toMonoidHom (Idele.single w (x w)))
        (∏ w ∈ S₂, ψ.toChar.toMonoidHom (Idele.single w (x w))) :=
      hasProd_prod_of_ne_finset_one hsupp
    have hprod_eq := hhas2.unique hhas1
    dsimp [S₂] at hprod_eq
    rw [Finset.prod_singleton] at hprod_eq
    have hx1 : ψ x = 1 := ψ.apply_diag x_K
    simpa [Hecke.component_apply, x] using hprod_eq.trans hx1
  have hψ₂_global_unit : ∀ t : (𝓞 K_C)ˣ,
      ψ.component (.fin v₂_C)
        (Idele.diag (Units.map (algebraMap (𝓞 K_C) K_C).toMonoidHom t) (.fin v₂_C)) = 1 := by
    intro t
    refine hdiag_eval_at_two _ fun v hv_ne ↦ ?_
    have hv2 : v.resPrime.val ≠ 2 := fun h2' ↦ hv_ne (hv₂_C_unique v h2')
    apply hψ_unram_odd v hv2
    rw [← Idele.mem_subgroup_ord]
    exact hu_C_ord0 t v
  let neg3_K : K_Cˣ := Units.mk0 (-3 : K_C) (by norm_num)
  have hψ₂_neg3 : ψ.component (.fin v₂_C) (Idele.diag neg3_K (.fin v₂_C)) = 1 := by
    refine hdiag_eval_at_two neg3_K fun v hv_ne ↦ ?_
    have hv2 : v.resPrime.val ≠ 2 := fun h2' ↦ hv_ne (hv₂_C_unique v h2')
    by_cases hv3 : v.resPrime.val = 3
    · exact hψ_three_triv v hv3 _
    · apply hψ_unram_odd v hv2
      rw [← Idele.mem_subgroup_ord, FinPlace.ord_eq_iff, neg_zero, zpow_zero]
      change ‖((Idele.diag neg3_K (.fin v) : (Place.fin v).Completionˣ) :
        (Place.fin v).Completion)‖ = 1
      rw [Idele.diag_apply_val, Place.norm_algebraMap, Place.abv_fin]
      change v.abv (-3 : K_C) = 1
      have hneg : v.abv (-3 : K_C) = v.abv ((3 : 𝓞 K_C) : K_C) := by
        rw [map_neg_eq_map]; rfl
      rw [hneg, FinPlace.abv_eq_one_iff]
      intro h3_mem
      exact hv3 ((FinPlace.prime_mem_iff v 3 (by decide)).mp h3_mem)
  have hψ_unram_two : ψ.Unramified v₂_C :=
    hecke_unramified_inertTwo_of_global_and_negThree p hp3 h2 hh eK v₂_C rfl ψ hψ2
      hψ₂_global_unit hψ₂_neg3
  -- Step 6: `ψ` is unramified at all finite places and trivial at all infinite places, so `ψ = 1`!
  have hψ_unram : ∀ v : FinPlace K_C, ψ.Unramified v := by
    intro v
    by_cases hv2 : v.resPrime.val = 2
    · rw [hv₂_C_unique v hv2]; exact hψ_unram_two
    · exact hψ_unram_odd v hv2
  have hlevel_le : Idele.level (∅ : Set (Place K_C)) ≤ ψ.ker := by
    refine Idele.box_le (ψ.ker.isClosed_of_isOpen ψ.isOpen_ker) fun pl ↦ ?_
    intro y hy
    simp only [Set.mem_empty_iff_false, ↓reduceIte] at hy
    change ψ (Idele.single pl y) = 1
    rw [← Hecke.component_apply]
    cases pl with
    | fin v => exact hψ_unram v y hy
    | inf w => exact hinf_triv w y
  have hker_le : Idele.classMap.ker ≤ ψ.ker := by
    rw [Idele.ker_classMap]
    refine sup_le hlevel_le ?_
    rintro _ ⟨a, rfl⟩
    exact ψ.apply_diag a
  have hψ_eq_one : ψ = 1 := by
    refine Hecke.ext fun x ↦ ?_
    have hx2 : (ψ x) ^ 2 = 1 := by rw [← Hecke.pow_apply, hψ2, Hecke.one_apply]
    have hx_cl : (Idele.classMap x) ^ NumberField.classNumber K_C = 1 := by
      unfold NumberField.classNumber; exact pow_card_eq_one
    have hx_pow_ker : x ^ NumberField.classNumber K_C ∈ Idele.classMap.ker := by
      change Idele.classMap (x ^ NumberField.classNumber K_C) = 1; rw [map_pow, hx_cl]
    have hx_pow1 : (ψ x) ^ NumberField.classNumber K_C = 1 := by
      rw [← map_pow]; exact hker_le hx_pow_ker
    have hh_C : ¬ (2 ∣ NumberField.classNumber K_C) := by
      rwa [classNumber_cyclicCubicComplexSubfield p]
    have hcop : Nat.Coprime 2 (NumberField.classNumber K_C) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hh_C
    have hgcd : (ψ x) ^ Nat.gcd 2 (NumberField.classNumber K_C) = 1 :=
      pow_gcd_eq_one.mpr ⟨hx2, hx_pow1⟩
    rw [hcop.gcd_eq_one, pow_one] at hgcd
    rw [Hecke.one_apply]; exact hgcd
  have hχ_eq_one : χ = 1 :=
    GalChar.injective_hecke (hψ_eq_one.trans GalChar.hecke_one.symm)
  obtain ⟨y_C, hy_C⟩ := (Kummer.symbol_eq_one h_neg1 u_K).mp hχ_eq_one
  let y_K : K := eK.symm (y_C : K_C)
  have hy_K_sq : y_K ^ 2 = algebraMap (𝓞 K) K (u : 𝓞 K) := by
    apply eK.injective
    dsimp [y_K]
    rw [map_pow, AlgEquiv.apply_symm_apply]
    have h1 : ((y_C ^ 2 : K_Cˣ) : K_C) = (u_K : K_C) := congrArg (fun w : K_Cˣ ↦ (w : K_C)) hy_C
    rw [Units.val_pow_eq_pow_val] at h1
    exact h1
  have hy_K_ne : y_K ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hy_K_sq
    exact (Units.map (algebraMap (𝓞 K) K).toMonoidHom u).ne_zero hy_K_sq.symm
  have hy_K_int : IsIntegral ℤ y_K := by
    refine IsIntegral.of_pow (by decide : 0 < 2) ?_
    rw [hy_K_sq]; exact (u : 𝓞 K).2
  have hy_K_inv_int : IsIntegral ℤ y_K⁻¹ := by
    refine IsIntegral.of_pow (by decide : 0 < 2) ?_
    rw [inv_pow, hy_K_sq]
    have : (algebraMap (𝓞 K) K (u : 𝓞 K))⁻¹ = algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
      have hmul : algebraMap (𝓞 K) K (u : 𝓞 K) * algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        rw [← map_mul]; exact congrArg (algebraMap (𝓞 K) K) u.mul_inv
      exact inv_eq_of_mul_eq_one_right hmul
    rw [this]; exact ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2
  let v_unit : (𝓞 K)ˣ :=
    { val := ⟨y_K, hy_K_int⟩
      inv := ⟨y_K⁻¹, hy_K_inv_int⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hy_K_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hy_K_ne) }
  refine ⟨v_unit, ?_⟩
  apply Units.ext; apply Subtype.ext
  symm
  change y_K * y_K = algebraMap (𝓞 K) K (u : 𝓞 K)
  rwa [← sq]

end TotPosUnitsSquareInCyclicCubicField


/-! ## Section 2: Odd Class Number Implies Rank Zero and `Ш[2^∞] = 0` on `E_p` and `E_{p, q}` -/

section OddClassNumberImpliesRankZeroAndShaTwoZero

/-- Every element of `FieldSquareClass F` is represented by some nonzero `d : F`. -/
theorem exists_rep_of_fieldSquareClass {F : Type*} [Field F] (c : FieldSquareClass F) :
    ∃ (d : F) (hd : d ≠ 0), c = fieldSquareClassOf F hd := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective c.toQuot
  refine ⟨(u : F), u.ne_zero, ?_⟩
  apply FieldSquareClass.ext
  rw [← hu, fieldSquareClassOf_toQuot]
  congr 1; ext; rfl

/-- Over any `K`-algebra field `L`, equality of square classes preserves valuation parity in any
`ℤᵐ⁰`-valued completion: if `fieldSquareClassOf K_v ha = fieldSquareClassOf K_v hb` and
`Valued.v b = exp (2 * k)`, then `Valued.v a = exp (2 * k')`. -/
theorem even_adic_val_of_fieldSquareClassOf_eq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {a b : v.adicCompletion K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hEq : fieldSquareClassOf (v.adicCompletion K) ha =
      fieldSquareClassOf (v.adicCompletion K) hb)
    (hEven : ∃ k : ℤ,
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) b = WithZero.exp (2 * k)) :
    ∃ k' : ℤ,
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) a = WithZero.exp (2 * k') := by
  obtain ⟨r, hr0, hab⟩ := (fieldSquareClassOf_eq_iff ha hb).mp hEq
  obtain ⟨k, hk⟩ := hEven
  have hvr_ne : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hr0
  let kr : ℤ := WithZero.log ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r)
  have hvr : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r = WithZero.exp kr :=
    (WithZero.exp_log hvr_ne).symm
  refine ⟨k + kr, ?_⟩
  rw [hab, Valuation.map_mul, Valuation.map_pow, hk, hvr, ← WithZero.exp_nsmul,
    ← WithZero.exp_add, nsmul_eq_mul]
  congr 1; ring

/-- Helper connecting `Valued.v` on `v.adicCompletion K` to `v.valuation K`. -/
theorem adic_val_eq_valuation
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (algebraMap K (v.adicCompletion K) x) =
      v.valuation K x :=
  v.valuedAdicCompletion_eq_valuation' x

theorem adic_val_natCast_eq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (n : v.adicCompletion K) =
      v.valuation K (n : K) := by
  rw [← map_natCast (algebraMap K (v.adicCompletion K))]
  exact adic_val_eq_valuation v (n : K)

theorem adic_val_sq_le_one_imp
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {r : v.adicCompletion K}
    (hsq : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (r ^ 2) ≤ 1) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r ≤ 1 := by
  by_contra hgt
  have h1 : (1 : ℤᵐ⁰) < (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r := not_le.mp hgt
  have hr_ne : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r ≠ 0 :=
    ne_of_gt (lt_trans zero_lt_one h1)
  let k : ℤ := WithZero.log ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r)
  have hvr : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r = WithZero.exp k :=
    (WithZero.exp_log hr_ne).symm
  rw [hvr, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [Valuation.map_pow, hvr, ← WithZero.exp_nsmul, ← WithZero.exp_zero,
    WithZero.exp_le_exp, nsmul_eq_mul] at hsq
  omega

/-- In any `v`-adic completion of `K`, `Valued.v x` for `x ≠ 0` takes the form `WithZero.exp m`
with `m = WithZero.log (Valued.v x)`, so `(Valued.v y) ^ 2` always has even exponent. -/
theorem even_adic_val_sq
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {y : v.adicCompletion K} (hy : y ≠ 0) :
    ∃ k : ℤ,
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (y ^ 2) = WithZero.exp (2 * k) := by
  have hvy_ne : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) y ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hy
  refine ⟨WithZero.log ((Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) y), ?_⟩
  rw [Valuation.map_pow, ← WithZero.exp_log hvy_ne, ← WithZero.exp_nsmul, nsmul_eq_mul]
  rfl

/-- No element of `v.adicCompletion K` squares to an element of odd valuation `exp (2 * k + 1)`. -/
theorem not_isSquare_of_odd_adic_val
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {a : v.adicCompletion K} {k : ℤ}
    (hodd : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) a = WithZero.exp (2 * k + 1)) :
    ¬ ∃ r : v.adicCompletion K, r ^ 2 = a := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr
    rw [← hr, Valuation.map_zero] at hodd
    exact WithZero.exp_ne_zero hodd.symm
  obtain ⟨m, hm⟩ := even_adic_val_sq v hr0
  rw [hr, hodd] at hm
  have := WithZero.exp_injective hm
  omega

/-- Unified model `y² = (x + 2d)(x - d)(x - 2d)` over `K` for `d : ℕ` (`d = 1` gives
`x024Curve.baseChange K`, and `d = q` gives `(x024Twist q).baseChange K`). -/
abbrev cubicTwistKCurve (K : Type*) [Field K] (d : ℕ) : WeierstrassCurve K :=
  cubicTwoTorsionCurve (-2 * (d : K)) (d : K) (2 * (d : K))

theorem x024Curve_baseChange_eq_cubicTwistKCurve (K : Type*) [Field K] [CharZero K] :
    x024Curve.baseChange K = cubicTwistKCurve K 1 := by
  dsimp [x024Curve, cubicTwistKCurve]
  rw [cubicTwoTorsionCurve_baseChange_eq]
  simp

theorem x024Twist_baseChange_eq_cubicTwistKCurve (K : Type*) [Field K] [CharZero K] (q : ℕ) :
    (x024Twist q).baseChange K = cubicTwistKCurve K q := by
  dsimp [x024Twist, cubicTwistKCurve]
  rw [cubicTwoTorsionCurve_baseChange_eq]
  simp

theorem cubicTwistKCurve_roots_distinct {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 0 < d) :
    (-2 * (d : K) ≠ (d : K)) ∧
    ((d : K) ≠ 2 * (d : K)) ∧
    (2 * (d : K) ≠ -2 * (d : K)) := by
  have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro h; exact hd_ne (mul_left_cancel₀ (by norm_num : (3 : K) ≠ 0) (by linear_combination -h))
  · intro h; exact hd_ne (by linear_combination -h)
  · intro h; exact hd_ne (mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) (by linear_combination h))

/-- **Archimedean Positivity of the First Kummer Coordinate on `cubicTwistKCurve K d`**:
At every real infinite place `w : InfinitePlace K` (`hw : w.IsReal`) and for every `0 < d`,
every local point `P_w` on `(cubicTwistKCurve K d).toAffine.baseChange w.Completion` has trivial
first square-class coordinate `(cubicClassicalKummer ... w.Completion P_w).1 = 0`, and hence every
global `d₁ : K` (`d₁ ≠ 0`) matching that local class satisfies `0 < w.embedding_of_isReal hw d₁`. -/
theorem cubicTwistKCurve_first_kummer_pos_real
    {K : Type} [Field K] [NumberField K] {d : ℕ} (hd : 0 < d)
    (w : InfinitePlace K) (hw : w.IsReal)
    (P_w : ((cubicTwistKCurve K d).toAffine.baseChange w.Completion).Point)
    {d₁ : K} (hd₁ : d₁ ≠ 0)
    (hmatch : mapFieldSquareClassHom (algebraMap K w.Completion) (fieldSquareClassOf K hd₁) =
      (cubicClassicalKummer (cubicTwistKCurve_roots_distinct (K := K) hd).1
        (cubicTwistKCurve_roots_distinct (K := K) hd).2.1
        (cubicTwistKCurve_roots_distinct (K := K) hd).2.2 w.Completion P_w).1) :
    0 < w.embedding_of_isReal hw d₁ := by
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hd
  let eR_P : (Place.inf w).Completion ≃+* ℝ := Place.Infinity.ringEquivReal hw
  let eM : (Place.inf w).Completion ≃ₐ[K] w.Completion := Place.Infinity.equivMathlib w
  let φ_R : w.Completion ≃+* ℝ := eM.symm.toRingEquiv.trans eR_P
  have hφ_K : ∀ a : K, φ_R (algebraMap K w.Completion a) = w.embedding_of_isReal hw a := by
    intro a
    change eR_P (eM.symm (algebraMap K w.Completion a)) = w.embedding_of_isReal hw a
    rw [AlgEquiv.commutes]
    apply Complex.ofReal_injective
    rw [Place.Infinity.coe_ringEquivReal hw, Place.Infinity.embedding_algebraMap,
      InfinitePlace.embedding_of_isReal_apply hw]
  have hd_R_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq_of_pos : ∀ {z : w.Completion} (hz : z ≠ 0), 0 < φ_R z →
      fieldSquareClassOf w.Completion hz = 0 := by
    intro z hz hpos
    rw [fieldSquareClassOf_eq_zero_iff]
    refine ⟨φ_R.symm (Real.sqrt (φ_R z)), ?_⟩
    apply φ_R.injective
    rw [map_pow, RingEquiv.apply_symm_apply, Real.sq_sqrt hpos.le]
  have hc₁_zero : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ w.Completion P_w).1 = 0 := by
    rcases P_w with _ | ⟨x, y, hns⟩
    · rfl
    · dsimp only [cubicClassicalKummer]
      split_ifs with hx1 hx2 <;> dsimp only
      · apply hsq_of_pos
        rw [map_mul, hφ_K, hφ_K]
        simp only [map_sub, map_mul, map_neg, map_ofNat, map_natCast]
        nlinarith [sq_pos_of_pos hd_R_pos]
      · apply hsq_of_pos
        rw [hφ_K]
        simp only [map_sub, map_mul, map_neg, map_ofNat, map_natCast]
        linarith
      · apply hsq_of_pos
        have h2_w : (2 : w.Completion) ≠ 0 := by
          intro h0
          have h1 : φ_R 2 = φ_R 0 := congrArg φ_R h0
          rw [map_ofNat, map_zero] at h1
          norm_num at h1
        have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := w.Completion)
          h2_w h₁₂ h₂₃ h₃₁ x y).mp hns
        have heq_R := congrArg φ_R heq
        simp only [map_pow, map_mul, map_sub, map_neg, map_ofNat, map_natCast] at heq_R
        have hx1_ne : φ_R x - (-2 * (d : ℝ)) ≠ 0 := by
          intro h0
          apply hx1
          apply φ_R.injective
          rw [hφ_K]; simp only [map_mul, map_neg, map_ofNat, map_natCast]; linarith
        by_contra hnot_pos
        have hlt : φ_R x < -2 * (d : ℝ) := by
          rcases lt_or_gt_of_ne hx1_ne with h1 | h2
          · linarith
          · exfalso
            apply hnot_pos
            rw [map_sub, hφ_K]
            simp only [map_mul, map_neg, map_ofNat, map_natCast]
            linarith
        have hf1 : φ_R x - (-2 * (d : ℝ)) < 0 := by linarith
        have hf2 : φ_R x - (d : ℝ) < 0 := by linarith
        have hf3 : φ_R x - 2 * (d : ℝ) < 0 := by linarith
        have hprod_neg :
            (φ_R x - (-2 * (d : ℝ))) * (φ_R x - (d : ℝ)) * (φ_R x - 2 * (d : ℝ)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf1 hf2) hf3
        nlinarith [sq_nonneg (φ_R y)]
  rw [hc₁_zero, mapFieldSquareClassHom_of, fieldSquareClassOf_eq_zero_iff] at hmatch
  obtain ⟨r, hr⟩ := hmatch
  have hr_R := congrArg φ_R hr
  rw [map_pow, hφ_K] at hr_R
  have hne : w.embedding_of_isReal hw d₁ ≠ 0 :=
    (_root_.map_ne_zero (w.embedding_of_isReal hw)).mpr hd₁
  have hnonneg : 0 ≤ w.embedding_of_isReal hw d₁ := by
    rw [← hr_R]; exact sq_nonneg (φ_R r)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- **Good-Place Valuation Parity Lemma**:
At any finite place `v` of `K` where `e₁, e₂, e₃` are `v`-integral and all three pairwise root
differences have `v`-valuation `1`, every local point `P_v` on `(cubicTwoTorsionCurve e₁ e₂ e₃)`
over `v.adicCompletion K` produces Kummer classes whose global representatives `(d₁, d₂)` have
even `v`-adic valuation. -/
theorem even_val_cubicClassicalKummer_of_unit_diffs
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (v : HeightOneSpectrum (𝓞 K))
    (he₁ : v.valuation K e₁ ≤ 1) (he₂ : v.valuation K e₂ ≤ 1) (he₃ : v.valuation K e₃ ≤ 1)
    (hdiff₁₂ : v.valuation K (e₁ - e₂) = 1)
    (hdiff₂₃ : v.valuation K (e₂ - e₃) = 1)
    (hdiff₃₁ : v.valuation K (e₃ - e₁) = 1)
    (P_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (v.adicCompletion K)).Point)
    {d₁ d₂ : K} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hmatch₁ : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
      (fieldSquareClassOf K hd₁) =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).1)
    (hmatch₂ : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
      (fieldSquareClassOf K hd₂) =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).2) :
    (∃ k₁ : ℤ, v.valuation K d₁ = WithZero.exp (2 * k₁)) ∧
    (∃ k₂ : ℤ, v.valuation K d₂ = WithZero.exp (2 * k₂)) := by
  let K_v := v.adicCompletion K
  let f_v := algebraMap K K_v
  have hval_K : ∀ z : K, (Valued.v : Valuation K_v ℤᵐ⁰) (f_v z) = v.valuation K z :=
    fun z ↦ v.valuedAdicCompletion_eq_valuation' z
  have hv_e₁ : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v e₁) ≤ 1 := by rwa [hval_K]
  have hv_e₂ : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v e₂) ≤ 1 := by rwa [hval_K]
  have hv_e₃ : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v e₃) ≤ 1 := by rwa [hval_K]
  have hv_12 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₁ - e₂)) = 1 := by rwa [hval_K]
  have hv_23 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₂ - e₃)) = 1 := by rwa [hval_K]
  have hv_31 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₃ - e₁)) = 1 := by rwa [hval_K]
  have hv_13 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₁ - e₃)) = 1 := by
    have : e₁ - e₃ = -(e₃ - e₁) := by ring
    rw [this, map_neg, Valuation.map_neg, hv_31]
  have hv_21 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₂ - e₁)) = 1 := by
    have : e₂ - e₁ = -(e₁ - e₂) := by ring
    rw [this, map_neg, Valuation.map_neg, hv_12]
  rw [mapFieldSquareClassHom_of] at hmatch₁ hmatch₂
  rw [← hval_K d₁, ← hval_K d₂]
  have hd₁_v : f_v d₁ ≠ 0 := (_root_.map_ne_zero f_v).mpr hd₁
  have hd₂_v : f_v d₂ ≠ 0 := (_root_.map_ne_zero f_v).mpr hd₂
  rcases P_v with _ | ⟨x, y, hns⟩
  · have h0_one : (0 : FieldSquareClass K_v) = fieldSquareClassOf K_v (one_ne_zero : (1 : K_v) ≠ 0) :=
      (fieldSquareClassOf_one K_v).symm
    dsimp [cubicClassicalKummer] at hmatch₁ hmatch₂
    rw [h0_one] at hmatch₁ hmatch₂
    exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v one_ne_zero hmatch₁
        ⟨0, by simp⟩,
      even_adic_val_of_fieldSquareClassOf_eq v hd₂_v one_ne_zero hmatch₂
        ⟨0, by simp⟩⟩
  · dsimp [cubicClassicalKummer] at hmatch₁ hmatch₂
    split_ifs at hmatch₁ hmatch₂ with hx1 hx2
    · exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v _ hmatch₁
          ⟨0, by rw [Valuation.map_mul, hv_12, hv_13]; simp⟩,
        even_adic_val_of_fieldSquareClassOf_eq v hd₂_v _ hmatch₂
          ⟨0, by rw [hv_12]; simp⟩⟩
    · exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v _ hmatch₁
          ⟨0, by rw [hv_21]; simp⟩,
        even_adic_val_of_fieldSquareClassOf_eq v hd₂_v _ hmatch₂
          ⟨0, by rw [Valuation.map_mul, hv_21, hv_23]; simp⟩⟩
    · have h2_Kv : (2 : K_v) ≠ 0 := by
        rw [← map_ofNat f_v 2]; exact (_root_.map_ne_zero f_v).mpr (by norm_num)
      have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := K_v)
        h2_Kv h₁₂ h₂₃ h₃₁ x y).mp hns
      by_cases hgt : 1 < (Valued.v : Valuation K_v ℤᵐ⁰) x
      · have hx_ne : (Valued.v : Valuation K_v ℤᵐ⁰) x ≠ 0 :=
          ne_of_gt (lt_trans zero_lt_one hgt)
        have hsub1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) =
            (Valued.v : Valuation K_v ℤᵐ⁰) x :=
          Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hv_e₁ hgt)
        have hsub2 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) =
            (Valued.v : Valuation K_v ℤᵐ⁰) x :=
          Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hv_e₂ hgt)
        have hsub3 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) =
            (Valued.v : Valuation K_v ℤᵐ⁰) x :=
          Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hv_e₃ hgt)
        have hy_ne : y ≠ 0 := by
          intro hy0
          have hv0 : (Valued.v : Valuation K_v ℤᵐ⁰) (y ^ 2) = 0 := by
            rw [hy0, zero_pow two_ne_zero, Valuation.map_zero]
          rw [heq, Valuation.map_mul, Valuation.map_mul, hsub1, hsub2, hsub3] at hv0
          exact pow_ne_zero 3 hx_ne (by simpa [pow_three] using hv0)
        obtain ⟨ky, hky⟩ := even_adic_val_sq v hy_ne
        let kx : ℤ := WithZero.log ((Valued.v : Valuation K_v ℤᵐ⁰) x)
        have hvx_exp : (Valued.v : Valuation K_v ℤᵐ⁰) x = WithZero.exp kx :=
          (WithZero.exp_log hx_ne).symm
        have h23 : 2 * ky = 3 * kx := by
          rw [heq, Valuation.map_mul, Valuation.map_mul, hsub1, hsub2, hsub3, hvx_exp,
            ← WithZero.exp_add, ← WithZero.exp_add] at hky
          have := WithZero.exp_injective hky
          omega
        have hkx_even : ∃ m : ℤ,
            (Valued.v : Valuation K_v ℤᵐ⁰) x = WithZero.exp (2 * m) :=
          ⟨ky - kx, by rw [hvx_exp]; congr 1; omega⟩
        exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v _ hmatch₁
            (hsub1 ▸ hkx_even),
          even_adic_val_of_fieldSquareClassOf_eq v hd₂_v _ hmatch₂
            (hsub2 ▸ hkx_even)⟩
      · have hx_le1 : (Valued.v : Valuation K_v ℤᵐ⁰) x ≤ 1 := not_lt.mp hgt
        have hf1_le1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le hx_le1 hv_e₁)
        have hf2_le1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le hx_le1 hv_e₂)
        have hf3_le1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le hx_le1 hv_e₃)
        have hcop12 : ¬ ((Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) < 1 ∧
            (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) < 1) := by
          rintro ⟨hl1, hl2⟩
          have hid : f_v (e₁ - e₂) = (x - f_v e₂) - (x - f_v e₁) := by
            rw [map_sub]; ring
          have hlt1 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₁ - e₂)) < 1 := by
            rw [hid]
            exact (Valuation.map_sub _ _ _).trans_lt (max_lt hl2 hl1)
          rw [hv_12] at hlt1
          exact lt_irrefl 1 hlt1
        have hcop13 : ¬ ((Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) < 1 ∧
            (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) < 1) := by
          rintro ⟨hl1, hl3⟩
          have hid : f_v (e₁ - e₃) = (x - f_v e₃) - (x - f_v e₁) := by
            rw [map_sub]; ring
          have hlt1 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₁ - e₃)) < 1 := by
            rw [hid]
            exact (Valuation.map_sub _ _ _).trans_lt (max_lt hl3 hl1)
          rw [hv_13] at hlt1
          exact lt_irrefl 1 hlt1
        have hcop23 : ¬ ((Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) < 1 ∧
            (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) < 1) := by
          rintro ⟨hl2, hl3⟩
          have hid : f_v (e₂ - e₃) = (x - f_v e₃) - (x - f_v e₂) := by
            rw [map_sub]; ring
          have hlt1 : (Valued.v : Valuation K_v ℤᵐ⁰) (f_v (e₂ - e₃)) < 1 := by
            rw [hid]
            exact (Valuation.map_sub _ _ _).trans_lt (max_lt hl3 hl2)
          rw [hv_23] at hlt1
          exact lt_irrefl 1 hlt1
        by_cases hy0 : y = 0
        · have hprod0 : (x - f_v e₁) * (x - f_v e₂) * (x - f_v e₃) = 0 := by
            rw [← heq, hy0, zero_pow two_ne_zero]
          have hx3 : x = f_v e₃ := by
            rcases mul_eq_zero.mp hprod0 with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2
              · exact (hx1 (sub_eq_zero.mp h1)).elim
              · exact (hx2 (sub_eq_zero.mp h2)).elim
            · exact sub_eq_zero.mp h3
          have hf1_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) = 1 := by
            rw [hx3, ← map_sub, hv_31]
          have hf2_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) = 1 := by
            rw [hx3]
            have : f_v e₃ - f_v e₂ = -f_v (e₂ - e₃) := by rw [map_sub]; ring
            rw [this, Valuation.map_neg, hv_23]
          exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v _ hmatch₁
              ⟨0, by rw [hf1_eq1]; simp⟩,
            even_adic_val_of_fieldSquareClassOf_eq v hd₂_v _ hmatch₂
              ⟨0, by rw [hf2_eq1]; simp⟩⟩
        · obtain ⟨ky, hky⟩ := even_adic_val_sq v hy0
          change y ^ 2 = (x - f_v e₁) * (x - f_v e₂) * (x - f_v e₃) at heq
          rw [heq, Valuation.map_mul, Valuation.map_mul] at hky
          have hf1_even : ∃ m : ℤ,
              (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) = WithZero.exp (2 * m) := by
            rcases lt_or_eq_of_le hf1_le1 with hl1 | heq1
            · have hf2_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) = 1 :=
                le_antisymm hf2_le1 (not_lt.mp fun hl2 ↦ hcop12 ⟨hl1, hl2⟩)
              have hf3_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hl3 ↦ hcop13 ⟨hl1, hl3⟩)
              rw [hf2_eq1, hf3_eq1, mul_one, mul_one] at hky
              exact ⟨ky, hky⟩
            · exact ⟨0, by rw [heq1]; simp⟩
          have hf2_even : ∃ m : ℤ,
              (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₂) = WithZero.exp (2 * m) := by
            rcases lt_or_eq_of_le hf2_le1 with hl2 | heq2
            · have hf1_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₁) = 1 :=
                le_antisymm hf1_le1 (not_lt.mp fun hl1 ↦ hcop12 ⟨hl1, hl2⟩)
              have hf3_eq1 : (Valued.v : Valuation K_v ℤᵐ⁰) (x - f_v e₃) = 1 :=
                le_antisymm hf3_le1 (not_lt.mp fun hl3 ↦ hcop23 ⟨hl2, hl3⟩)
              rw [hf1_eq1, hf3_eq1, one_mul, mul_one] at hky
              exact ⟨ky, hky⟩
            · exact ⟨0, by rw [heq2]; simp⟩
          exact ⟨even_adic_val_of_fieldSquareClassOf_eq v hd₁_v _ hmatch₁ hf1_even,
            even_adic_val_of_fieldSquareClassOf_eq v hd₂_v _ hmatch₂ hf2_even⟩

/-- Over `K_p = CyclicCubicField p` (`p` prime, `p % 3 = 1`) with `2` inert, no element of the form
`3 + 4 * c` (`c : R₂`) in `K₂ = v₂.adicCompletion K_p` is a square in `K₂`. -/
theorem inertTwo_not_isSquare_three_add_four_mul
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (_hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (c : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletionIntegers
      (CyclicCubicField p)) :
    ¬ ∃ r : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p),
      r ^ 2 = 3 + 4 * (c : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p)) := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let K₂ := v₂.adicCompletion K
  let R₂ := v₂.adicCompletionIntegers K
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    have : (2 : K₂) = ((2 : ℕ) : K₂) := by norm_num
    rw [this, adic_val_natCast_eq v₂ 2, valuation_inertHeightOneSpectrum_self 2 h2]
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have hv3 : (Valued.v : Valuation K₂ ℤᵐ⁰) (3 : K₂) = 1 := by
    have h3 : (3 : K₂) = 1 + 2 := by norm_num
    rw [h3, Valuation.map_add_eq_of_lt_left]
    · simp
    · rw [hv2, Valuation.map_one, ← WithZero.exp_zero]; decide
  have hv_rhs : (Valued.v : Valuation K₂ ℤᵐ⁰) (3 + 4 * (c : K₂)) = 1 := by
    have h4c : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 * (c : K₂)) < 1 := by
      rw [Valuation.map_mul, hv4]
      calc WithZero.exp (-2 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) (c : K₂)
          ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left c.2 zero_le
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [hv3]), hv3]
  rintro ⟨r, hr⟩
  have hvr1 : (Valued.v : Valuation K₂ ℤᵐ⁰) r ≤ 1 :=
    adic_val_sq_le_one_imp v₂ (by rw [hr, hv_rhs])
  let r_R : R₂ := ⟨r, hvr1⟩
  have hr_R : r_R ^ 2 = 3 + 4 * c := by
    apply Subtype.ext
    change r ^ 2 = 3 + 4 * (c : K₂)
    exact hr
  have hres2 : IsLocalRing.residue R₂ (2 : R₂) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hmul := congrArg (fun a : R₂ ↦ (Valued.v : Valuation K₂ ℤᵐ⁰) (a : K₂)) u.mul_inv
    have hval_u : ((u : R₂) : K₂) = (2 : K₂) := congrArg Subtype.val hu_eq
    change (Valued.v : Valuation K₂ ℤᵐ⁰) (((u : R₂) : K₂) * (((u⁻¹ : R₂ˣ) : R₂) : K₂)) =
      (Valued.v : Valuation K₂ ℤᵐ⁰) (1 : K₂) at hmul
    rw [Valuation.map_mul, hval_u, hv2, Valuation.map_one] at hmul
    have hle : WithZero.exp (-1 : ℤ) *
        (Valued.v : Valuation K₂ ℤᵐ⁰) (((u⁻¹ : R₂ˣ) : R₂) : K₂) ≤ WithZero.exp (-1 : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left ((u⁻¹ : R₂ˣ) : R₂).2 zero_le
    rw [hmul, mul_one, ← WithZero.exp_zero] at hle
    exact absurd hle (by decide)
  have hres_r1 : IsLocalRing.residue R₂ (r_R - 1) = 0 := by
    apply sq_eq_zero_iff.mp
    have hid : (r_R - 1) ^ 2 = (r_R ^ 2 - 3 - 4 * c) + 2 * (2 + 2 * c - r_R) := by ring
    have h0 : r_R ^ 2 - 3 - 4 * c = 0 := by rw [hr_R]; ring
    rw [← map_pow, hid, h0, zero_add, map_mul, hres2, zero_mul]
  have hlt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((r_R - 1 : R₂) : K₂) < 1 := by
    by_contra hge
    have heq1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((r_R - 1 : R₂) : K₂) = 1 :=
      le_antisymm (r_R - 1).2 (not_lt.mp hge)
    have hne0 : ((r_R - 1 : R₂) : K₂) ≠ 0 :=
      (Valuation.ne_zero_iff _).mp (by rw [heq1]; exact one_ne_zero)
    have hinv_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (((r_R - 1 : R₂) : K₂)⁻¹) ≤ 1 := by
      rw [map_inv₀, heq1, inv_one]
    let u_diff : R₂ˣ :=
      { val := r_R - 1
        inv := ⟨(((r_R - 1 : R₂) : K₂)⁻¹), hinv_le1⟩
        val_inv := Subtype.ext (mul_inv_cancel₀ hne0)
        inv_val := Subtype.ext (inv_mul_cancel₀ hne0) }
    have hu_res : IsUnit (IsLocalRing.residue R₂ (r_R - 1)) :=
      u_diff.isUnit.map (IsLocalRing.residue R₂)
    rw [hres_r1] at hu_res
    exact not_isUnit_zero hu_res
  obtain ⟨w_R, hw_R⟩ := (inertAdic_val_lt_one_iff_dvd h2 (r_R - 1)).mp hlt1
  have hr_eq : r_R = 1 + 2 * w_R := by
    have h2_nat : ((2 : ℕ) : R₂) = (2 : R₂) := by norm_num
    rw [h2_nat] at hw_R
    linear_combination hw_R
  have htwo_eq : (2 : K₂) = 4 * ((w_R ^ 2 + w_R - c : R₂) : K₂) := by
    have hsub : (1 + 2 * (w_R : K₂)) ^ 2 = 3 + 4 * (c : K₂) := by
      have h1 := congrArg (fun a : R₂ ↦ (a : K₂)) hr_R
      have h2 := congrArg (fun a : R₂ ↦ (a : K₂)) hr_eq
      change (r_R : K₂) ^ 2 = 3 + 4 * (c : K₂) at h1
      change (r_R : K₂) = 1 + 2 * (w_R : K₂) at h2
      rw [← h2]; exact h1
    change (2 : K₂) = 4 * ((w_R : K₂) ^ 2 + (w_R : K₂) - (c : K₂))
    linear_combination -hsub
  have hv_le : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) ≤ WithZero.exp (-2 : ℤ) := by
    rw [htwo_eq, Valuation.map_mul, hv4]
    calc WithZero.exp (-2 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) ((w_R ^ 2 + w_R - c : R₂) : K₂)
        ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left (w_R ^ 2 + w_R - c).2 zero_le
      _ = WithZero.exp (-2 : ℤ) := mul_one _
  rw [hv2] at hv_le
  exact absurd hv_le (by decide)

/-- Helper connecting `IsLocalRing.residue R_v x = 0` and `Valued.v (x : K_v) < 1` on
`v.adicCompletionIntegers K`. -/
theorem adicIntegers_residue_eq_zero_iff_val_lt_one
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletionIntegers K) :
    IsLocalRing.residue (v.adicCompletionIntegers K) x = 0 ↔
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (x : v.adicCompletion K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff _ _

/-- **Inert-`2` First Kummer Valuation Parity on `cubicTwistKCurve K_p q` (`q % 8 = 5`)**:
When `2` is inert in `K_p = CyclicCubicField p` and `q % 8 = 5`, every local point `P₂` on
`(cubicTwistKCurve K_p q).toAffine.baseChange K_{p, (2)}` gives a first Kummer class whose global
representatives have even `v₂`-valuation. -/
theorem inertTwo_first_kummer_even_val_of_mod_eight_five
    (p q : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) (hq8 : q % 8 = 5)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (P₂ : ((cubicTwistKCurve (CyclicCubicField p) q).toAffine.baseChange
      ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p))).Point)
    {d₁ : CyclicCubicField p} (hd₁ : d₁ ≠ 0)
    (hmatch₁ : mapFieldSquareClassHom
      (algebraMap (CyclicCubicField p)
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)))
      (fieldSquareClassOf (CyclicCubicField p) hd₁) =
        (cubicClassicalKummer
          (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < q)).1
          (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < q)).2.1
          (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < q)).2.2
          ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
            (CyclicCubicField p)) P₂).1) :
    ∃ k₁ : ℤ,
      (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation (CyclicCubicField p) d₁ =
        WithZero.exp (2 * k₁) := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let K₂ := v₂.adicCompletion K
  let R₂ := v₂.adicCompletionIntegers K
  let f₂ := algebraMap K K₂
  have hq_pos : 0 < q := by omega
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hq_pos
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    have : (2 : K₂) = ((2 : ℕ) : K₂) := by norm_num
    rw [this, adic_val_natCast_eq v₂ 2, valuation_inertHeightOneSpectrum_self 2 h2]
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have hv3 : (Valued.v : Valuation K₂ ℤᵐ⁰) (3 : K₂) = 1 := by
    have h3 : (3 : K₂) = 1 + 2 := by norm_num
    rw [h3, Valuation.map_add_eq_of_lt_left _ (by rw [hv2, Valuation.map_one, ← WithZero.exp_zero]; decide)]
    simp
  have hvq : (Valued.v : Valuation K₂ ℤᵐ⁰) (q : K₂) = 1 := by
    have hq_split : (q : K₂) = 1 + 2 * (((q - 1) / 2 : ℕ) : K₂) := by
      have hnat : q = 1 + ((q - 1) / 2 + (q - 1) / 2) := by omega
      have h1 := congrArg (fun n : ℕ ↦ (n : K₂)) hnat
      simp only [Nat.cast_add, Nat.cast_one] at h1
      linear_combination h1
    have h2m_lt : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (((q - 1) / 2 : ℕ) : K₂)) < 1 := by
      rw [Valuation.map_mul, hv2]
      have hnat_le : (Valued.v : Valuation K₂ ℤᵐ⁰) (((q - 1) / 2 : ℕ) : K₂) ≤ 1 :=
        ((((q - 1) / 2 : ℕ) : R₂)).2
      calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) (((q - 1) / 2 : ℕ) : K₂)
          ≤ WithZero.exp (-1 : ℤ) * 1 := mul_le_mul_of_nonneg_left hnat_le zero_le
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
    rw [hq_split, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  rw [mapFieldSquareClassHom_of] at hmatch₁
  rw [← adic_val_eq_valuation v₂ d₁]
  have hd₁_v : f₂ d₁ ≠ 0 := (_root_.map_ne_zero f₂).mpr hd₁
  rcases P₂ with _ | ⟨x, y, hns⟩
  · have h0_one : (0 : FieldSquareClass K₂) = fieldSquareClassOf K₂ (one_ne_zero : (1 : K₂) ≠ 0) :=
      (fieldSquareClassOf_one K₂).symm
    dsimp [cubicClassicalKummer] at hmatch₁
    rw [h0_one] at hmatch₁
    exact even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v one_ne_zero hmatch₁ ⟨0, by simp⟩
  · dsimp [cubicClassicalKummer] at hmatch₁
    split_ifs at hmatch₁ with hx1 hx2
    · refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨-1, ?_⟩
      have heq12 : f₂ (-2 * (q : K) - (q : K)) * f₂ (-2 * (q : K) - 2 * (q : K)) =
          (3 : K₂) * 4 * (q : K₂) ^ 2 := by
        simp only [map_sub, map_mul, map_neg, map_ofNat, map_natCast]; ring
      rw [heq12, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hv3, hv4, hvq,
        one_pow, mul_one, one_mul]
      norm_num
    · refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨0, ?_⟩
      have heq21 : f₂ ((q : K) - -2 * (q : K)) = (3 : K₂) * (q : K₂) := by
        simp only [map_sub, map_mul, map_neg, map_ofNat, map_natCast]; ring
      rw [heq21, Valuation.map_mul, hv3, hvq, mul_one]; simp
    · have h2_K₂ : (2 : K₂) ≠ 0 :=
        (Valuation.ne_zero_iff _).mp (by rw [hv2]; exact WithZero.exp_ne_zero)
      have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := K₂)
        h2_K₂ h₁₂ h₂₃ h₃₁ x y).mp hns
      simp only [map_mul, map_neg, map_ofNat, map_natCast] at heq
      have hns_twist : (((x024Twist q).baseChange K).baseChange K₂).toAffine.Nonsingular x y := by
        rw [x024Twist_baseChange_eq_cubicTwistKCurve]
        exact hns
      have hgt_m2 : WithZero.exp (-2 : ℤ) < (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
        x024Twist_inertTwo_val_gt_exp_neg_two p q hp3 hq8 h2 hns_twist
      have hv_2q : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (q : K₂)) = WithZero.exp (-1 : ℤ) := by
        rw [Valuation.map_mul, hv2, hvq, mul_one]
      have hf1_rw : x - f₂ (-2 * (q : K)) = x + 2 * (q : K₂) := by
        simp only [map_mul, map_neg, map_ofNat, map_natCast]; ring
      by_cases hgt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) x
      · have hx_ne : (Valued.v : Valuation K₂ ℤᵐ⁰) x ≠ 0 :=
          ne_of_gt (lt_trans zero_lt_one hgt1)
        have h2q_lt : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (q : K₂)) <
            (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          lt_trans (by rw [hv_2q, ← WithZero.exp_zero]; decide) hgt1
        have hsub1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x + 2 * (q : K₂)) =
            (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          Valuation.map_add_eq_of_lt_left _ h2q_lt
        have hsub2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (q : K₂)) =
            (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          Valuation.map_sub_eq_of_lt_left _ (by rwa [hvq])
        have hsub3 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - 2 * (q : K₂)) =
            (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          Valuation.map_sub_eq_of_lt_left _ h2q_lt
        have heq' : y ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := by
          linear_combination heq
        have hy_ne : y ≠ 0 := by
          intro hy0
          have hv0 : (Valued.v : Valuation K₂ ℤᵐ⁰) (y ^ 2) = 0 := by
            rw [hy0, zero_pow two_ne_zero, Valuation.map_zero]
          rw [heq', Valuation.map_mul, Valuation.map_mul, hsub1, hsub2, hsub3] at hv0
          exact pow_ne_zero 3 hx_ne (by simpa [pow_three] using hv0)
        obtain ⟨ky, hky⟩ := even_adic_val_sq v₂ hy_ne
        let kx : ℤ := WithZero.log ((Valued.v : Valuation K₂ ℤᵐ⁰) x)
        have hvx_exp : (Valued.v : Valuation K₂ ℤᵐ⁰) x = WithZero.exp kx :=
          (WithZero.exp_log hx_ne).symm
        have h23 : 2 * ky = 3 * kx := by
          rw [heq', Valuation.map_mul, Valuation.map_mul, hsub1, hsub2, hsub3, hvx_exp,
            ← WithZero.exp_add, ← WithZero.exp_add] at hky
          have := WithZero.exp_injective hky
          omega
        refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨ky - kx, ?_⟩
        rw [hf1_rw, hsub1, hvx_exp]; congr 1; omega
      · rcases lt_or_eq_of_le (not_lt.mp hgt1) with hlt1 | heq1
        · have hx_ne : (Valued.v : Valuation K₂ ℤᵐ⁰) x ≠ 0 :=
            ne_of_gt (lt_trans (by decide : (0 : ℤᵐ⁰) < WithZero.exp (-2 : ℤ)) hgt_m2)
          let kx : ℤ := WithZero.log ((Valued.v : Valuation K₂ ℤᵐ⁰) x)
          have hvx_exp : (Valued.v : Valuation K₂ ℤᵐ⁰) x = WithZero.exp kx :=
            (WithZero.exp_log hx_ne).symm
          have hkx_eq : kx = -1 := by
            rw [hvx_exp] at hgt_m2 hlt1
            rw [← WithZero.exp_zero] at hlt1
            have h1 := (WithZero.exp_lt_exp).mp hgt_m2
            have h2 := (WithZero.exp_lt_exp).mp hlt1
            omega
          rw [hkx_eq] at hvx_exp
          have h2_ne : (2 : K₂) ≠ 0 := h2_K₂
          have hu_val1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x / 2) = 1 := by
            rw [map_div₀, hvx_exp, hv2, div_self WithZero.exp_ne_zero]
          let u_R : R₂ := ⟨x / 2, le_of_eq hu_val1⟩
          have hx_2u : x = 2 * (u_R : K₂) := (mul_div_cancel₀ x h2_ne).symm
          by_cases hx3 : x = 2 * (q : K₂)
          · refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨-1, ?_⟩
            rw [hf1_rw, hx3, show 2 * (q : K₂) + 2 * (q : K₂) = 4 * (q : K₂) by ring,
              Valuation.map_mul, hv4, hvq, mul_one]
            norm_num
          · have hy_div2_sq : (y / 2) ^ 2 =
                ((u_R : K₂) ^ 2 - (q : K₂) ^ 2) * (2 * (u_R : K₂) - (q : K₂)) := by
              have h4 : (4 : K₂) ≠ 0 :=
                (Valuation.ne_zero_iff _).mp (by rw [hv4]; exact WithZero.exp_ne_zero)
              apply mul_left_cancel₀ h4
              have h1 : 4 * (y / 2) ^ 2 = y ^ 2 := by
                rw [div_pow]; have : (2 : K₂) ^ 2 = 4 := by ring
                rw [this, mul_div_cancel₀ _ h4]
              rw [h1]
              calc y ^ 2 = (x - -2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := heq
                _ = 4 * (((u_R : K₂) ^ 2 - (q : K₂) ^ 2) * (2 * (u_R : K₂) - (q : K₂))) := by
                  rw [hx_2u]; ring
            have hy_div2_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ≤ 1 := by
              refine adic_val_sq_le_one_imp v₂ ?_
              rw [hy_div2_sq]
              exact (((u_R ^ 2 - (q : R₂) ^ 2) * (2 * u_R - (q : R₂)) : R₂)).2
            let y₁ : R₂ := ⟨y / 2, hy_div2_le1⟩
            let m_q : ℕ := q / 4
            have hq_mod4 : (q : R₂) = 1 + 4 * (m_q : R₂) := by
              have hnat : q = 1 + 4 * m_q := by dsimp [m_q]; omega
              have h1 := congrArg (fun n : ℕ ↦ (n : R₂)) hnat
              simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h1
              exact h1
            have hy₁_eq : y₁ ^ 2 = (u_R ^ 2 - (q : R₂) ^ 2) * (2 * u_R - (q : R₂)) :=
              Subtype.ext hy_div2_sq
            obtain ⟨t_R, ht_R⟩ := inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half
              p hp3 h2 hu_val1 hq_mod4 hy₁_eq
            let A_R : R₂ := 1 + t_R + 2 * (m_q : R₂)
            let B_R : R₂ := t_R - 2 * (m_q : R₂)
            let C_R : R₂ := 1 + 4 * (t_R - (m_q : R₂))
            have hA_coe : (A_R : K₂) = 1 + (t_R : K₂) + 2 * (m_q : K₂) := rfl
            have hB_coe : (B_R : K₂) = (t_R : K₂) - 2 * (m_q : K₂) := rfl
            have hC_coe : (C_R : K₂) = 1 + 4 * ((t_R : K₂) - (m_q : K₂)) := rfl
            have hu_coe : (u_R : K₂) = 1 + 2 * (t_R : K₂) := congrArg Subtype.val ht_R
            have hq_coe : (q : K₂) = 1 + 4 * (m_q : K₂) := congrArg Subtype.val hq_mod4
            have hf1_A : x + 2 * (q : K₂) = 4 * (A_R : K₂) := by
              rw [hx_2u, hu_coe, hq_coe, hA_coe]; ring
            have hf3_B : x - 2 * (q : K₂) = 4 * (B_R : K₂) := by
              rw [hx_2u, hu_coe, hq_coe, hB_coe]; ring
            have hf2_C : x - (q : K₂) = (C_R : K₂) := by
              rw [hx_2u, hu_coe, hq_coe, hC_coe]; ring
            have hvC1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (C_R : K₂) = 1 := by
              rw [hC_coe]
              have hlt : (Valued.v : Valuation K₂ ℤᵐ⁰)
                  (4 * ((t_R : K₂) - (m_q : K₂))) < 1 := by
                rw [Valuation.map_mul, hv4]
                calc WithZero.exp (-2 : ℤ) *
                      (Valued.v : Valuation K₂ ℤᵐ⁰) (((t_R - (m_q : R₂) : R₂) : K₂))
                    ≤ WithZero.exp (-2 : ℤ) * 1 :=
                      mul_le_mul_of_nonneg_left (t_R - (m_q : R₂)).2 zero_le
                  _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
              rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]),
                Valuation.map_one]
            have hy_ne : y ≠ 0 := by
              intro hy0
              have h0 : (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) = 0 := by
                have : y ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := by
                  linear_combination heq
                rw [← this, hy0, zero_pow two_ne_zero]
              rcases mul_eq_zero.mp h0 with h12 | h3
              · rcases mul_eq_zero.mp h12 with h1 | h2
                · apply hx1
                  simp only [map_mul, map_neg, map_ofNat, map_natCast]
                  linear_combination h1
                · rw [hf2_C] at h2
                  have := hvC1; rw [h2, Valuation.map_zero] at this
                  exact one_ne_zero this.symm
              · exact hx3 (sub_eq_zero.mp h3)
            obtain ⟨ky, hky⟩ := even_adic_val_sq v₂ hy_ne
            have hy_ABC : y ^ 2 = 16 * (A_R : K₂) * (B_R : K₂) * (C_R : K₂) := by
              calc y ^ 2 = (x + 2 * (q : K₂)) * (x - (q : K₂)) * (x - 2 * (q : K₂)) := by
                    linear_combination heq
                _ = 16 * (A_R : K₂) * (B_R : K₂) * (C_R : K₂) := by
                    rw [hf1_A, hf2_C, hf3_B]; ring
            have hv16 : (Valued.v : Valuation K₂ ℤᵐ⁰) (16 : K₂) = WithZero.exp (-4 : ℤ) := by
              have : (16 : K₂) = (4 : K₂) ^ 2 := by norm_num
              rw [this, Valuation.map_pow, hv4, ← WithZero.exp_nsmul]; norm_num
            have hAB_cop : ¬ ((Valued.v : Valuation K₂ ℤᵐ⁰) (A_R : K₂) < 1 ∧
                (Valued.v : Valuation K₂ ℤᵐ⁰) (B_R : K₂) < 1) := by
              rintro ⟨hA, hB⟩
              have hdiff : (A_R : K₂) - (B_R : K₂) = (q : K₂) := by
                rw [hA_coe, hB_coe, hq_coe]; ring
              have hlt : (Valued.v : Valuation K₂ ℤᵐ⁰) (q : K₂) < 1 := by
                rw [← hdiff]
                exact (Valuation.map_sub _ _ _).trans_lt (max_lt hA hB)
              rw [hvq] at hlt; exact lt_irrefl 1 hlt
            have hA_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (A_R : K₂) ≤ 1 := A_R.2
            have hB_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (B_R : K₂) ≤ 1 := B_R.2
            have hA_even : ∃ m : ℤ,
                (Valued.v : Valuation K₂ ℤᵐ⁰) (A_R : K₂) = WithZero.exp (2 * m) := by
              rcases lt_or_eq_of_le hA_le1 with hA_lt | hA_eq1
              · have hB_eq1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (B_R : K₂) = 1 :=
                  le_antisymm hB_le1 (not_lt.mp fun hB_lt ↦ hAB_cop ⟨hA_lt, hB_lt⟩)
                rw [hy_ABC, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
                  hv16, hB_eq1, hvC1, mul_one, mul_one] at hky
                refine ⟨ky + 2, ?_⟩
                calc (Valued.v : Valuation K₂ ℤᵐ⁰) (A_R : K₂)
                    = WithZero.exp (4 : ℤ) *
                        (WithZero.exp (-4 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) (A_R : K₂)) := by
                      rw [← mul_assoc, ← WithZero.exp_add]; simp
                  _ = WithZero.exp (4 : ℤ) * WithZero.exp (2 * ky) := by rw [hky]
                  _ = WithZero.exp (2 * (ky + 2)) := by rw [← WithZero.exp_add]; congr 1; ring
              · exact ⟨0, by rw [hA_eq1]; simp⟩
            obtain ⟨mA, hmA⟩ := hA_even
            refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨mA - 1, ?_⟩
            rw [hf1_rw, hf1_A, Valuation.map_mul, hv4, hmA, ← WithZero.exp_add]
            congr 1; ring
        · refine even_adic_val_of_fieldSquareClassOf_eq v₂ hd₁_v _ hmatch₁ ⟨0, ?_⟩
          rw [hf1_rw, Valuation.map_add_eq_of_lt_left _
            (by rw [hv_2q, heq1, ← WithZero.exp_zero]; decide), heq1]
          simp

/-- **Unified Inert-`2` Second Kummer `B² + 4 C` Theorem (`d % 4 = 1`)**:
Over `K_p = CyclicCubicField p` (`2` inert) and for any `d : ℕ` with `d % 4 = 1` (covering both
`d = 1` and `d = q` with `q % 24 = 5`), whenever a local point `P₂` on
`(cubicTwistKCurve K_p d).toAffine.baseChange K_{p, (2)}` has trivial first Kummer class
`(cubicClassicalKummer ... K_{p, (2)} P₂).1 = 0`, there exist `B_R C_R : R₂` with
`Valued.v (B_R : K₂) = 1` such that `Valued.v ((B_R : K₂) ^ 2 + 4 * (C_R : K₂)) = 1` and
`(cubicClassicalKummer ... K_{p, (2)} P₂).2 = fieldSquareClassOf K₂ _`. -/
theorem inertTwo_second_kummer_sq_add_four_mul_of_first_zero
    (p d : ℕ) [hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) (hd4 : d % 4 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (P₂ : ((cubicTwistKCurve (CyclicCubicField p) d).toAffine.baseChange
      ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p))).Point)
    (hc₁ : (cubicClassicalKummer
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.2
      ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p)) P₂).1 = 0) :
    let K := CyclicCubicField p
    let v₂ := inertHeightOneSpectrum K 2 h2
    let K₂ := v₂.adicCompletion K
    let R₂ := v₂.adicCompletionIntegers K
    ∃ (B_R C_R : R₂) (hBC_ne : (B_R : K₂) ^ 2 + 4 * (C_R : K₂) ≠ 0),
      (Valued.v : Valuation K₂ ℤᵐ⁰) (B_R : K₂) = 1 ∧
      (Valued.v : Valuation K₂ ℤᵐ⁰) ((B_R : K₂) ^ 2 + 4 * (C_R : K₂)) = 1 ∧
      (cubicClassicalKummer
        (cubicTwistKCurve_roots_distinct (K := K) (by omega : 0 < d)).1
        (cubicTwistKCurve_roots_distinct (K := K) (by omega : 0 < d)).2.1
        (cubicTwistKCurve_roots_distinct (K := K) (by omega : 0 < d)).2.2
        K₂ P₂).2 = fieldSquareClassOf K₂ hBC_ne := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let K₂ := v₂.adicCompletion K
  let R₂ := v₂.adicCompletionIntegers K
  let f₂ := algebraMap K K₂
  have hd_pos : 0 < d := by omega
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hd_pos
  let m_d : ℕ := d / 4
  have hd_mod4_R : (d : R₂) = 1 + 4 * (m_d : R₂) := by
    have hnat : d = 1 + (m_d + m_d + m_d + m_d) := by dsimp [m_d]; omega
    have h1 := congrArg (fun n : ℕ ↦ (n : R₂)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at h1
    linear_combination h1
  have hd_mod4_K : (d : K₂) = 1 + 4 * (m_d : K₂) := by
    have hnat : d = 1 + (m_d + m_d + m_d + m_d) := by dsimp [m_d]; omega
    have h1 := congrArg (fun n : ℕ ↦ (n : K₂)) hnat
    simp only [Nat.cast_add, Nat.cast_one] at h1
    linear_combination h1
  have hv2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
    have : (2 : K₂) = ((2 : ℕ) : K₂) := by norm_num
    rw [this, adic_val_natCast_eq v₂ 2, valuation_inertHeightOneSpectrum_self 2 h2]
  have h2_K₂ : (2 : K₂) ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hv2]; exact WithZero.exp_ne_zero)
  have hv4 : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2, ← WithZero.exp_nsmul]; norm_num
  have h4_K₂ : (4 : K₂) ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hv4]; exact WithZero.exp_ne_zero)
  have hval_sq_add_4 : ∀ (B_R C_R : R₂),
      (Valued.v : Valuation K₂ ℤᵐ⁰) (B_R : K₂) = 1 →
      (Valued.v : Valuation K₂ ℤᵐ⁰) ((B_R : K₂) ^ 2 + 4 * (C_R : K₂)) = 1 := by
    intro B_R C_R hB1
    have hB2 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((B_R : K₂) ^ 2) = 1 := by
      rw [Valuation.map_pow, hB1, one_pow]
    have h4C : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 * (C_R : K₂)) < 1 := by
      rw [Valuation.map_mul, hv4]
      calc WithZero.exp (-2 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) (C_R : K₂)
          ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left C_R.2 zero_le
        _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [hB2]), hB2]
  have hvd : (Valued.v : Valuation K₂ ℤᵐ⁰) (d : K₂) = 1 := by
    have h1 := hval_sq_add_4 1 (m_d : R₂) (by simp)
    simpa [hd_mod4_K] using h1
  rcases P₂ with _ | ⟨x, y, hns⟩
  · have h1_ne : ((1 : R₂) : K₂) ^ 2 + 4 * ((0 : R₂) : K₂) ≠ 0 := by simp
    refine ⟨1, 0, h1_ne, by simp, hval_sq_add_4 1 0 (by simp), ?_⟩
    dsimp [cubicClassicalKummer]
    symm
    convert fieldSquareClassOf_one K₂
    simp
  · dsimp [cubicClassicalKummer] at hc₁ ⊢
    split_ifs at hc₁ ⊢ with hx1 hx2
    · exfalso
      dsimp only at hc₁
      rw [fieldSquareClassOf_eq_zero_iff] at hc₁
      obtain ⟨r, hr⟩ := hc₁
      have h2d_ne : 2 * (d : K₂) ≠ 0 := mul_ne_zero h2_K₂
        ((Valuation.ne_zero_iff _).mp (by rw [hvd]; exact one_ne_zero))
      have hr3 : (r / (2 * (d : K₂))) ^ 2 = 3 + 4 * ((0 : R₂) : K₂) := by
        have hrhs : f₂ (-2 * (d : K) - (d : K)) * f₂ (-2 * (d : K) - 2 * (d : K)) =
            3 * (2 * (d : K₂)) ^ 2 := by
          rw [map_sub, map_sub, map_mul, map_mul, map_neg, map_ofNat, map_natCast]; ring
        rw [hrhs] at hr
        rw [div_pow, hr, mul_div_cancel_right₀ _ (pow_ne_zero 2 h2d_ne)]
        simp
      exact inertTwo_not_isSquare_three_add_four_mul p hp3 h2 0 ⟨r / (2 * (d : K₂)), hr3⟩
    · exfalso
      dsimp only at hc₁
      rw [fieldSquareClassOf_eq_zero_iff] at hc₁
      obtain ⟨r, hr⟩ := hc₁
      have hr3 : r ^ 2 = 3 + 4 * (((3 * (m_d : R₂) : R₂)) : K₂) := by
        have hrhs : f₂ ((d : K) - -2 * (d : K)) = 3 * (d : K₂) := by
          rw [map_sub, map_mul, map_neg, map_ofNat, map_natCast]; ring
        rw [hrhs, hd_mod4_K] at hr
        change r ^ 2 = 3 + 4 * (3 * (m_d : K₂))
        linear_combination hr
      exact inertTwo_not_isSquare_three_add_four_mul p hp3 h2 (3 * (m_d : R₂)) ⟨r, hr3⟩
    · dsimp only at hc₁ ⊢
      rw [fieldSquareClassOf_eq_zero_iff] at hc₁
      obtain ⟨z₁, hz₁⟩ := hc₁
      have hf1_rw : x - f₂ (-2 * (d : K)) = x + 2 * (d : K₂) := by
        rw [map_mul, map_neg, map_ofNat, map_natCast]; ring
      have hf2_rw : x - f₂ (d : K) = x - (d : K₂) := by rw [map_natCast]
      rw [hf1_rw] at hz₁
      have hz₁_ne : z₁ ≠ 0 := by
        intro h0
        have : x - f₂ (-2 * (d : K)) = 0 := by rw [hf1_rw, ← hz₁, h0, zero_pow two_ne_zero]
        exact hx1 (sub_eq_zero.mp this)
      have hv_2d : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (d : K₂)) = WithZero.exp (-1 : ℤ) := by
        rw [Valuation.map_mul, hv2, hvd, mul_one]
      have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := K₂)
        h2_K₂ h₁₂ h₂₃ h₃₁ x y).mp hns
      rw [hf1_rw, hf2_rw, map_mul, map_ofNat, map_natCast] at heq
      have heq' : y ^ 2 = (x + 2 * (d : K₂)) * (x - (d : K₂)) * (x - 2 * (d : K₂)) := heq
      by_cases hgt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) x
      · have h2d_lt : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (d : K₂)) <
            (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
          lt_trans (by rw [hv_2d, ← WithZero.exp_zero]; decide) hgt1
        have hv_z1_sq : (Valued.v : Valuation K₂ ℤᵐ⁰) (z₁ ^ 2) =
            (Valued.v : Valuation K₂ ℤᵐ⁰) x := by
          rw [hz₁]; exact Valuation.map_add_eq_of_lt_left _ h2d_lt
        have hz1_gt1 : 1 < (Valued.v : Valuation K₂ ℤᵐ⁰) z₁ := by
          by_contra hle
          have hle1 : (Valued.v : Valuation K₂ ℤᵐ⁰) z₁ ≤ 1 := not_lt.mp hle
          have hle_sq : (Valued.v : Valuation K₂ ℤᵐ⁰) (z₁ ^ 2) ≤ 1 := by
            rw [sq, Valuation.map_mul]
            calc _ ≤ (1 : ℤᵐ⁰) * 1 := mul_le_mul' hle1 hle1
              _ = 1 := mul_one 1
          rw [hv_z1_sq] at hle_sq
          exact not_lt_of_ge hle_sq hgt1
        have hz₁_v_ne : (Valued.v : Valuation K₂ ℤᵐ⁰) z₁ ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hz₁_ne
        let kz : ℤ := WithZero.log ((Valued.v : Valuation K₂ ℤᵐ⁰) z₁)
        have hvz_exp : (Valued.v : Valuation K₂ ℤᵐ⁰) z₁ = WithZero.exp kz :=
          (WithZero.exp_log hz₁_v_ne).symm
        have hkz_pos : 0 < kz := by
          rw [hvz_exp, ← WithZero.exp_zero] at hz1_gt1
          exact (WithZero.exp_lt_exp).mp hz1_gt1
        have hzinv_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (z₁⁻¹) < 1 := by
          rw [map_inv₀, hvz_exp, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
          omega
        let π_z : R₂ := ⟨z₁⁻¹, le_of_lt hzinv_lt1⟩
        obtain ⟨g_R, hg_R⟩ := (inertAdic_val_lt_one_iff_dvd h2 π_z).mp hzinv_lt1
        let C_R : R₂ := -3 * (d : R₂) * g_R ^ 2
        have hv_BC1 : (Valued.v : Valuation K₂ ℤᵐ⁰)
            (((1 : R₂) : K₂) ^ 2 + 4 * (C_R : K₂)) = 1 :=
          hval_sq_add_4 1 C_R (by simp)
        have hBC_ne : ((1 : R₂) : K₂) ^ 2 + 4 * (C_R : K₂) ≠ 0 :=
          (Valuation.ne_zero_iff _).mp (by rw [hv_BC1]; exact one_ne_zero)
        refine ⟨1, C_R, hBC_ne, by simp, hv_BC1, ?_⟩
        rw [fieldSquareClassOf_eq_iff]
        refine ⟨z₁, hz₁_ne, ?_⟩
        rw [hf2_rw]
        have hπ_coe : z₁⁻¹ = 2 * (g_R : K₂) := by
          have h2_nat : ((2 : ℕ) : R₂) = (2 : R₂) := by norm_num
          rw [h2_nat] at hg_R
          exact congrArg Subtype.val hg_R
        have hmul_z : ((x - (d : K₂)) * (z₁⁻¹) ^ 2) * z₁ ^ 2 = x - (d : K₂) := by
          field_simp
        rw [← hmul_z]
        congr 1
        have hx_z : (x + 2 * (d : K₂)) * (z₁⁻¹) ^ 2 = 1 := by
          rw [← hz₁]; field_simp
        have hC_coe : (C_R : K₂) = -3 * (d : K₂) * (g_R : K₂) ^ 2 := rfl
        have h1_coe : ((1 : R₂) : K₂) = 1 := rfl
        calc (x - (d : K₂)) * (z₁⁻¹) ^ 2
            = (x + 2 * (d : K₂)) * (z₁⁻¹) ^ 2 - 3 * (d : K₂) * (z₁⁻¹) ^ 2 := by ring
          _ = 1 - 3 * (d : K₂) * (2 * (g_R : K₂)) ^ 2 := by rw [hx_z, hπ_coe]
          _ = ((1 : R₂) : K₂) ^ 2 + 4 * (C_R : K₂) := by rw [h1_coe, hC_coe]; ring
      · rcases lt_or_eq_of_le (not_lt.mp hgt1) with hlt1 | heq1
        · have hnot_le_m2 : ¬ ((Valued.v : Valuation K₂ ℤᵐ⁰) x ≤ WithZero.exp (-2 : ℤ)) := by
            intro hle_m2
            have hlt_2d : (Valued.v : Valuation K₂ ℤᵐ⁰) x <
                (Valued.v : Valuation K₂ ℤᵐ⁰) (2 * (d : K₂)) :=
              lt_of_le_of_lt hle_m2 (by rw [hv_2d]; decide)
            have hv_sum : (Valued.v : Valuation K₂ ℤᵐ⁰) (x + 2 * (d : K₂)) =
                WithZero.exp (2 * (-1 : ℤ) + 1) := by
              rw [Valuation.map_add_eq_of_lt_right _ hlt_2d, hv_2d]; norm_num
            exact not_isSquare_of_odd_adic_val v₂ hv_sum ⟨z₁, hz₁⟩
          have hgt_m2 : WithZero.exp (-2 : ℤ) < (Valued.v : Valuation K₂ ℤᵐ⁰) x :=
            not_le.mp hnot_le_m2
          have hx_ne : (Valued.v : Valuation K₂ ℤᵐ⁰) x ≠ 0 :=
            ne_of_gt (lt_trans (by decide : (0 : ℤᵐ⁰) < WithZero.exp (-2 : ℤ)) hgt_m2)
          let kx : ℤ := WithZero.log ((Valued.v : Valuation K₂ ℤᵐ⁰) x)
          have hvx_exp : (Valued.v : Valuation K₂ ℤᵐ⁰) x = WithZero.exp kx :=
            (WithZero.exp_log hx_ne).symm
          have hkx_eq : kx = -1 := by
            rw [hvx_exp] at hgt_m2 hlt1
            rw [← WithZero.exp_zero] at hlt1
            have h1 := (WithZero.exp_lt_exp).mp hgt_m2
            have h2 := (WithZero.exp_lt_exp).mp hlt1
            omega
          rw [hkx_eq] at hvx_exp
          have hu_val1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x / 2) = 1 := by
            rw [map_div₀, hvx_exp, hv2, div_self WithZero.exp_ne_zero]
          let u_R : R₂ := ⟨x / 2, le_of_eq hu_val1⟩
          have hx_2u : x = 2 * (u_R : K₂) := (mul_div_cancel₀ x h2_K₂).symm
          by_cases hx3 : x = 2 * (d : K₂)
          · have hv_BC1 : (Valued.v : Valuation K₂ ℤᵐ⁰)
                (((1 : R₂) : K₂) ^ 2 + 4 * ((m_d : R₂) : K₂)) = 1 :=
              hval_sq_add_4 1 (m_d : R₂) (by simp)
            have hBC_ne : ((1 : R₂) : K₂) ^ 2 + 4 * ((m_d : R₂) : K₂) ≠ 0 :=
              (Valuation.ne_zero_iff _).mp (by rw [hv_BC1]; exact one_ne_zero)
            refine ⟨1, (m_d : R₂), hBC_ne, by simp, hv_BC1, ?_⟩
            rw [fieldSquareClassOf_eq_iff]
            refine ⟨1, one_ne_zero, ?_⟩
            have h1_coe : ((1 : R₂) : K₂) = 1 := rfl
            have hm_coe : ((m_d : R₂) : K₂) = (m_d : K₂) := by simp
            rw [hf2_rw, hx3, hd_mod4_K, h1_coe, hm_coe]; ring
          · have hy_div2_sq : (y / 2) ^ 2 =
                ((u_R : K₂) ^ 2 - (d : K₂) ^ 2) * (2 * (u_R : K₂) - (d : K₂)) := by
              apply mul_left_cancel₀ h4_K₂
              have h1 : 4 * (y / 2) ^ 2 = y ^ 2 := by
                rw [div_pow]; have : (2 : K₂) ^ 2 = 4 := by ring
                rw [this, mul_div_cancel₀ _ h4_K₂]
              rw [h1, heq', hx_2u]; ring
            have hy_div2_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (y / 2) ≤ 1 := by
              refine adic_val_sq_le_one_imp v₂ ?_
              rw [hy_div2_sq]
              exact (((u_R ^ 2 - (d : R₂) ^ 2) * (2 * u_R - (d : R₂)) : R₂)).2
            let y₁ : R₂ := ⟨y / 2, hy_div2_le1⟩
            have hy₁_eq : y₁ ^ 2 = (u_R ^ 2 - (d : R₂) ^ 2) * (2 * u_R - (d : R₂)) :=
              Subtype.ext hy_div2_sq
            obtain ⟨t_R, ht_R⟩ := inertTwo_unit_eq_one_add_two_mul_of_weierstrass_half
              p hp3 h2 hu_val1 hd_mod4_R hy₁_eq
            let C_R : R₂ := t_R - (m_d : R₂)
            have hv_BC1 : (Valued.v : Valuation K₂ ℤᵐ⁰)
                (((1 : R₂) : K₂) ^ 2 + 4 * (C_R : K₂)) = 1 :=
              hval_sq_add_4 1 C_R (by simp)
            have hBC_ne : ((1 : R₂) : K₂) ^ 2 + 4 * (C_R : K₂) ≠ 0 :=
              (Valuation.ne_zero_iff _).mp (by rw [hv_BC1]; exact one_ne_zero)
            refine ⟨1, C_R, hBC_ne, by simp, hv_BC1, ?_⟩
            rw [fieldSquareClassOf_eq_iff]
            refine ⟨1, one_ne_zero, ?_⟩
            have hu_coe : (u_R : K₂) = 1 + 2 * (t_R : K₂) := congrArg Subtype.val ht_R
            have h1_coe : ((1 : R₂) : K₂) = 1 := rfl
            have hC_coe : (C_R : K₂) = (t_R : K₂) - (m_d : K₂) := by
              change (t_R : K₂) - ((m_d : R₂) : K₂) = (t_R : K₂) - (m_d : K₂)
              simp
            rw [hf2_rw, hx_2u, hu_coe, hd_mod4_K, h1_coe, hC_coe]; ring
        · let x_R : R₂ := ⟨x, le_of_eq heq1⟩
          have hv_f1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x + 2 * (d : K₂)) = 1 := by
            rw [Valuation.map_add_eq_of_lt_left _
              (by rw [hv_2d, heq1, ← WithZero.exp_zero]; decide), heq1]
          have hv_f3 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - 2 * (d : K₂)) = 1 := by
            rw [Valuation.map_sub_eq_of_lt_left _
              (by rw [hv_2d, heq1, ← WithZero.exp_zero]; decide), heq1]
          have hy_ne : y ≠ 0 := by
            intro hy0
            have h0 : (x + 2 * (d : K₂)) * (x - (d : K₂)) * (x - 2 * (d : K₂)) = 0 := by
              rw [← heq', hy0, zero_pow two_ne_zero]
            rcases mul_eq_zero.mp h0 with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1 | h2
              · have := hv_f1; rw [h1, Valuation.map_zero] at this
                exact one_ne_zero this.symm
              · exact hx2 (sub_eq_zero.mp (by rwa [← hf2_rw] at h2))
            · have := hv_f3; rw [h3, Valuation.map_zero] at this
              exact one_ne_zero this.symm
          obtain ⟨ky, hky⟩ := even_adic_val_sq v₂ hy_ne
          have hv_f2_even : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (d : K₂)) =
              WithZero.exp (2 * ky) := by
            rw [heq', Valuation.map_mul, Valuation.map_mul, hv_f1, hv_f3,
              one_mul, mul_one] at hky
            exact hky
          have _hv_f2_eq1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (d : K₂)) = 1 := by
            have hle1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (d : K₂)) ≤ 1 :=
              (Valuation.map_sub _ _ _).trans (max_le (le_of_eq heq1) (le_of_eq hvd))
            rcases lt_or_eq_of_le hle1 with hlt_f2 | heq_f2
            · exfalso
              have hky_le : ky ≤ -1 := by
                rw [hv_f2_even, ← WithZero.exp_zero] at hlt_f2
                have := (WithZero.exp_lt_exp).mp hlt_f2
                omega
              have hf2_le_m2 : (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (d : K₂)) ≤
                  WithZero.exp (-2 : ℤ) := by
                rw [hv_f2_even, WithZero.exp_le_exp]; omega
              have hdiv4_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((x - (d : K₂)) / 4) ≤ 1 := by
                rw [map_div₀, hv4]
                calc (Valued.v : Valuation K₂ ℤᵐ⁰) (x - (d : K₂)) / WithZero.exp (-2 : ℤ)
                    ≤ WithZero.exp (-2 : ℤ) / WithZero.exp (-2 : ℤ) :=
                      div_le_div_of_nonneg_right hf2_le_m2 zero_le
                  _ = 1 := div_self WithZero.exp_ne_zero
              let c_R : R₂ := ⟨(x - (d : K₂)) / 4, hdiv4_le1⟩
              have hxd_4c : x - (d : K₂) = 4 * (c_R : K₂) :=
                (mul_div_cancel₀ (x - (d : K₂)) h4_K₂).symm
              have hz1_3 : z₁ ^ 2 = 3 + 4 * (((3 * (m_d : R₂) + c_R : R₂)) : K₂) := by
                rw [hz₁]
                have hx_eq : x = (d : K₂) + 4 * (c_R : K₂) := by linear_combination hxd_4c
                have hmc_coe : (((3 * (m_d : R₂) + c_R : R₂)) : K₂) =
                    3 * (m_d : K₂) + (c_R : K₂) := by
                  change ((3 : R₂) : K₂) * ((m_d : R₂) : K₂) + (c_R : K₂) =
                    3 * (m_d : K₂) + (c_R : K₂)
                  have h3_R : ((3 : R₂) : K₂) = 3 := rfl
                  have hm_R : ((m_d : R₂) : K₂) = (m_d : K₂) := by simp
                  rw [h3_R, hm_R]
                rw [hx_eq, hd_mod4_K, hmc_coe]; ring
              exact inertTwo_not_isSquare_three_add_four_mul p hp3 h2
                (3 * (m_d : R₂) + c_R) ⟨z₁, hz1_3⟩
            · exact heq_f2
          let C_R : R₂ := -((d : R₂) ^ 2)
          have hv_BC1 : (Valued.v : Valuation K₂ ℤᵐ⁰)
              ((x_R : K₂) ^ 2 + 4 * (C_R : K₂)) = 1 :=
            hval_sq_add_4 x_R C_R heq1
          have hBC_ne : (x_R : K₂) ^ 2 + 4 * (C_R : K₂) ≠ 0 :=
            (Valuation.ne_zero_iff _).mp (by rw [hv_BC1]; exact one_ne_zero)
          refine ⟨x_R, C_R, hBC_ne, heq1, hv_BC1, ?_⟩
          rw [fieldSquareClassOf_eq_iff]
          have hprod_ne : (x + 2 * (d : K₂)) * (x - 2 * (d : K₂)) ≠ 0 :=
            (Valuation.ne_zero_iff (Valued.v : Valuation K₂ ℤᵐ⁰)).mp
              (by rw [Valuation.map_mul, hv_f1, hv_f3, mul_one]; exact one_ne_zero)
          refine ⟨y / ((x + 2 * (d : K₂)) * (x - 2 * (d : K₂))),
            div_ne_zero hy_ne hprod_ne, ?_⟩
          have hBC_eq : (x_R : K₂) ^ 2 + 4 * (C_R : K₂) =
              (x + 2 * (d : K₂)) * (x - 2 * (d : K₂)) := by
            have hxR_coe : (x_R : K₂) = x := rfl
            have hCR_coe : (C_R : K₂) = -((d : K₂) ^ 2) := by
              change -(((d : R₂) : K₂) ^ 2) = -((d : K₂) ^ 2)
              simp
            rw [hxR_coe, hCR_coe]; ring
          rw [hf2_rw, hBC_eq, div_pow, heq', sq, mul_div_assoc']
          symm
          rw [show (x + 2 * (d : K₂)) * (x - 2 * (d : K₂)) *
                ((x + 2 * (d : K₂)) * (x - (d : K₂)) * (x - 2 * (d : K₂))) =
              (x - (d : K₂)) * (((x + 2 * (d : K₂)) * (x - 2 * (d : K₂))) *
                ((x + 2 * (d : K₂)) * (x - 2 * (d : K₂)))) by ring]
          exact mul_div_cancel_right₀ _ (mul_ne_zero hprod_ne hprod_ne)

/-- If `a_K : 𝓞 K_p` (`v₂.intValuation a_K = 1`) maps in `FieldSquareClass K_{p, (2)}` to
`[B_R ^ 2 + 4 * C_R]` with `Valued.v (B_R : K₂) = 1`, then `a_K = b_K ^ 2 + 4 * c_K` in `𝓞 K_p` for
some `b_K c_K : 𝓞 K_p`. -/
theorem inertTwo_global_eq_sq_add_four_mul_of_class_eq
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (_hp3 : p % 3 = 1)
    (h2 : IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (a_K : 𝓞 (CyclicCubicField p))
    (ha_val1 : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).valuation
      (CyclicCubicField p) (algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) a_K) = 1)
    {B_R C_R : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletionIntegers
      (CyclicCubicField p)}
    (hBC_ne : (B_R : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p)) ^ 2 +
      4 * (C_R : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
        (CyclicCubicField p)) ≠ 0)
    (hBC_val1 : (Valued.v : Valuation
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) ℤᵐ⁰)
      ((B_R : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) ^ 2 +
        4 * (C_R : (inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p))) = 1)
    (ha_ne : algebraMap (𝓞 (CyclicCubicField p)) (CyclicCubicField p) a_K ≠ 0)
    (hEq : mapFieldSquareClassHom
      (algebraMap (CyclicCubicField p)
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)))
      (fieldSquareClassOf (CyclicCubicField p) ha_ne) =
      fieldSquareClassOf
        ((inertHeightOneSpectrum (CyclicCubicField p) 2 h2).adicCompletion
          (CyclicCubicField p)) hBC_ne) :
    ∃ b_K c_K : 𝓞 (CyclicCubicField p), a_K = b_K ^ 2 + 4 * c_K := by
  let K := CyclicCubicField p
  let v₂ := inertHeightOneSpectrum K 2 h2
  let K₂ := v₂.adicCompletion K
  let R₂ := v₂.adicCompletionIntegers K
  let f₂ := algebraMap K K₂
  rw [mapFieldSquareClassHom_of, fieldSquareClassOf_eq_iff] at hEq
  obtain ⟨r, _hr_ne, hr_eq⟩ := hEq
  have ha_K₂_val1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (f₂ (algebraMap (𝓞 K) K a_K)) = 1 := by
    rw [adic_val_eq_valuation v₂]; exact ha_val1
  have hr_sq_val1 : (Valued.v : Valuation K₂ ℤᵐ⁰) (r ^ 2) = 1 := by
    have h1 := congrArg (Valued.v : Valuation K₂ ℤᵐ⁰) hr_eq
    rw [ha_K₂_val1, Valuation.map_mul, hBC_val1, one_mul] at h1
    exact h1.symm
  have hr_le1 : (Valued.v : Valuation K₂ ℤᵐ⁰) r ≤ 1 :=
    adic_val_sq_le_one_imp v₂ (le_of_eq hr_sq_val1)
  let r_R : R₂ := ⟨r, hr_le1⟩
  let B'_R : R₂ := B_R * r_R
  let C'_R : R₂ := C_R * r_R ^ 2
  have ha_BC' : f₂ (algebraMap (𝓞 K) K a_K) = (B'_R : K₂) ^ 2 + 4 * (C'_R : K₂) := by
    rw [hr_eq]
    change ((B_R : K₂) ^ 2 + 4 * (C_R : K₂)) * r ^ 2 =
      ((B_R : K₂) * r) ^ 2 + 4 * ((C_R : K₂) * r ^ 2)
    ring
  obtain ⟨q_b, hq_b⟩ :=
    (adicCompletionResidueFieldEquiv (𝓞 K) K v₂).surjective (IsLocalRing.residue R₂ B'_R)
  obtain ⟨b_K, rfl⟩ := Ideal.Quotient.mk_surjective q_b
  rw [adicCompletionResidueFieldEquiv_mk] at hq_b
  let b_R : R₂ := algebraMap (𝓞 K) R₂ b_K
  have hb_diff_lt1 : (Valued.v : Valuation K₂ ℤᵐ⁰) ((B'_R - b_R : R₂) : K₂) < 1 := by
    rw [← adicIntegers_residue_eq_zero_iff_val_lt_one v₂, map_sub]
    exact sub_eq_zero.mpr hq_b.symm
  obtain ⟨t_R, ht_R⟩ := (inertAdic_val_lt_one_iff_dvd h2 (B'_R - b_R)).mp hb_diff_lt1
  have hB'_eq : (B'_R : K₂) = (b_R : K₂) + 2 * (t_R : K₂) := by
    have h2_nat : ((2 : ℕ) : R₂) = (2 : R₂) := by norm_num
    rw [h2_nat] at ht_R
    have := congrArg Subtype.val ht_R
    change (B'_R : K₂) - (b_R : K₂) = 2 * (t_R : K₂) at this
    linear_combination this
  let D_R : R₂ := b_R * t_R + t_R ^ 2 + C'_R
  have hdiff_4D : f₂ (algebraMap (𝓞 K) K (a_K - b_K ^ 2)) = 4 * (D_R : K₂) := by
    have hb_coe : (b_R : K₂) = f₂ (algebraMap (𝓞 K) K b_K) := rfl
    rw [map_sub, map_pow, map_sub, map_pow, ha_BC', hB'_eq, ← hb_coe]
    change ((b_R : K₂) + 2 * (t_R : K₂)) ^ 2 + 4 * (C'_R : K₂) - (b_R : K₂) ^ 2 =
      4 * ((b_R : K₂) * (t_R : K₂) + (t_R : K₂) ^ 2 + (C'_R : K₂))
    ring
  have hv2_self : v₂.valuation K ((2 : ℕ) : K) = WithZero.exp (-1 : ℤ) :=
    valuation_inertHeightOneSpectrum_self 2 h2
  have hv4_K₂ : (Valued.v : Valuation K₂ ℤᵐ⁰) (4 : K₂) = WithZero.exp (-2 : ℤ) := by
    have h2_K₂ : (Valued.v : Valuation K₂ ℤᵐ⁰) (2 : K₂) = WithZero.exp (-1 : ℤ) := by
      have : (2 : K₂) = ((2 : ℕ) : K₂) := by norm_num
      rw [this, adic_val_natCast_eq v₂ 2, hv2_self]
    have : (4 : K₂) = (2 : K₂) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, h2_K₂, ← WithZero.exp_nsmul]; norm_num
  have hval_diff_le : v₂.valuation K (algebraMap (𝓞 K) K (a_K - b_K ^ 2)) ≤
      WithZero.exp (-2 : ℤ) := by
    rw [← adic_val_eq_valuation v₂]
    change (Valued.v : Valuation K₂ ℤᵐ⁰) (f₂ (algebraMap (𝓞 K) K (a_K - b_K ^ 2))) ≤ _
    rw [hdiff_4D, Valuation.map_mul, hv4_K₂]
    calc WithZero.exp (-2 : ℤ) * (Valued.v : Valuation K₂ ℤᵐ⁰) (D_R : K₂)
        ≤ WithZero.exp (-2 : ℤ) * 1 := mul_le_mul_of_nonneg_left D_R.2 zero_le
      _ = WithZero.exp (-2 : ℤ) := mul_one _
  have hint_mem : ∀ z : 𝓞 K,
      v₂.valuation K (algebraMap (𝓞 K) K z) < 1 → ∃ w : 𝓞 K, z = 2 * w := by
    intro z hz
    rw [v₂.valuation_of_algebraMap] at hz
    have hmem : z ∈ v₂.asIdeal := (v₂.intValuation_lt_one_iff_mem z).mp hz
    rw [inertHeightOneSpectrum_asIdeal 2 h2, Ideal.mem_span_singleton] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, by simpa using hw⟩
  obtain ⟨w₁, hw₁⟩ := hint_mem (a_K - b_K ^ 2)
    (lt_of_le_of_lt hval_diff_le (by rw [← WithZero.exp_zero]; decide))
  have hw₁_lt1 : v₂.valuation K (algebraMap (𝓞 K) K w₁) < 1 := by
    rw [hw₁, map_mul, map_ofNat, Valuation.map_mul] at hval_diff_le
    have h2_val : v₂.valuation K (2 : K) = WithZero.exp (-1 : ℤ) := by
      simpa using hv2_self
    rw [h2_val] at hval_diff_le
    have hle_m1 : v₂.valuation K (algebraMap (𝓞 K) K w₁) ≤ WithZero.exp (-1 : ℤ) := by
      calc v₂.valuation K (algebraMap (𝓞 K) K w₁)
          = WithZero.exp (1 : ℤ) *
              (WithZero.exp (-1 : ℤ) * v₂.valuation K (algebraMap (𝓞 K) K w₁)) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-2 : ℤ) :=
            mul_le_mul_of_nonneg_left hval_diff_le zero_le
        _ = WithZero.exp (-1 : ℤ) := by rw [← WithZero.exp_add]; norm_num
    exact lt_of_le_of_lt hle_m1 (by rw [← WithZero.exp_zero]; decide)
  obtain ⟨c_K, hc_K⟩ := hint_mem w₁ hw₁_lt1
  refine ⟨b_K, c_K, ?_⟩
  have : a_K - b_K ^ 2 = 4 * c_K := by rw [hw₁, hc_K]; ring
  linear_combination this

/-- Hensel square lifting for `1 + r` (`Valued.v r < 1`) at any odd finite place `v` (`v` does not
contain `2`). -/
theorem oddAdic_hensel_isSquare_one_add_max
    {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (h2_val1 : v.valuation K (2 : K) = 1)
    {r : v.adicCompletion K}
    (hr : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) r < 1) :
    ∃ z : v.adicCompletion K, z ^ 2 = 1 + r := by
  let K_v := v.adicCompletion K
  let R_loc := Local.integers K_v
  have hr_norm : ‖r‖ < 1 := by simpa using hr
  let r_loc : R_loc := ⟨r, le_of_lt hr_norm⟩
  have hr_res0 : IsLocalRing.residue R_loc r_loc = 0 :=
    Local.residue_eq_zero_iff_norm.mpr hr_norm
  have h2_val_Kv : (Valued.v : Valuation K_v ℤᵐ⁰) (2 : K_v) = 1 := by
    have h1 : (2 : K_v) = ((2 : ℕ) : K_v) := by norm_num
    have h2 : ((2 : ℕ) : K) = (2 : K) := by norm_num
    rw [h1, adic_val_natCast_eq v 2, h2, h2_val1]
  have h2_norm1 : ‖(2 : K_v)‖ = 1 :=
    le_antisymm (by simpa using le_of_eq h2_val_Kv)
      (not_lt.mp fun hlt ↦ ne_of_lt (by simpa using hlt) h2_val_Kv)
  have h2_res_ne0 : (2 : Local.res K_v) ≠ 0 := by
    rw [← map_ofNat (IsLocalRing.residue R_loc) 2, Ne, Local.residue_eq_zero_iff_norm]
    change ¬ ‖(2 : K_v)‖ < 1; rw [h2_norm1]; exact lt_irrefl 1
  obtain ⟨y_loc, hy_eval, _⟩ :=
    Local.exists_simple_lift (R := R_loc) (f := Polynomial.X ^ 2 - Polynomial.C (1 + r_loc))
      (Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
        ((Polynomial.degree_C_le).trans_lt (by rw [Polynomial.degree_X_pow]; norm_num)))
      1
      (by simp [hr_res0])
      (by
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
          sub_zero]
        have hderiv : (Polynomial.aeval (1 : Local.res K_v))
            (Polynomial.C ((2 : ℕ) : Local.integers K_v) * Polynomial.X ^ (2 - 1)) =
            (2 : Local.res K_v) := by
          simp
          exact map_ofNat (IsLocalRing.residue (Local.integers K_v)) 2
        rw [hderiv]
        exact h2_res_ne0)
  refine ⟨(y_loc : K_v), ?_⟩
  have h0 : (((Polynomial.X ^ 2 - Polynomial.C (1 + r_loc)).eval y_loc : R_loc) : K_v) = 0 := by
    rw [hy_eval]; rfl
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h0
  change (y_loc : K_v) ^ 2 - (1 + r) = 0 at h0
  linear_combination h0

/-- **Unified Inert-`3` Second Kummer Vanishing Theorem (`d % 3 ≠ 0`)**:
Over `K_p = CyclicCubicField p` (`3` inert) and for any `d : ℕ` with `d % 3 ≠ 0` (covering both
`d = 1` and `d = q` with `q % 24 = 5`), whenever a local point `P₃` on
`(cubicTwistKCurve K_p d).toAffine.baseChange K_{p, (3)}` has trivial first Kummer class
`(cubicClassicalKummer ... K_{p, (3)} P₃).1 = 0`, its second Kummer class is ALSO trivial:
`(cubicClassicalKummer ... K_{p, (3)} P₃).2 = 0`! -/
theorem inertThree_second_kummer_eq_zero_of_first_zero
    (p d : ℕ) [_hp : Fact p.Prime] [NeZero p] (_hp3 : p % 3 = 1) (hd3 : d % 3 ≠ 0)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (P₃ : ((cubicTwistKCurve (CyclicCubicField p) d).toAffine.baseChange
      ((inertHeightOneSpectrum (CyclicCubicField p) 3 h3).adicCompletion
        (CyclicCubicField p))).Point)
    (hc₁ : (cubicClassicalKummer
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.2
      ((inertHeightOneSpectrum (CyclicCubicField p) 3 h3).adicCompletion
        (CyclicCubicField p)) P₃).1 = 0) :
    (cubicClassicalKummer
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.1
      (cubicTwistKCurve_roots_distinct (K := CyclicCubicField p) (by omega : 0 < d)).2.2
      ((inertHeightOneSpectrum (CyclicCubicField p) 3 h3).adicCompletion
        (CyclicCubicField p)) P₃).2 = 0 := by
  let K := CyclicCubicField p
  let v₃ := inertHeightOneSpectrum K 3 h3
  let K₃ := v₃.adicCompletion K
  let R₃ := v₃.adicCompletionIntegers K
  let f₃ := algebraMap K K₃
  have hd_pos : 0 < d := by omega
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hd_pos
  have hv3 : (Valued.v : Valuation K₃ ℤᵐ⁰) (3 : K₃) = WithZero.exp (-1 : ℤ) := by
    have : (3 : K₃) = ((3 : ℕ) : K₃) := by norm_num
    rw [this, adic_val_natCast_eq v₃ 3, valuation_inertHeightOneSpectrum_self 3 h3]
  have hv2_K : v₃.valuation K (2 : K) = 1 := by
    have h2 : (2 : K) = 3 - 1 := by norm_num
    rw [h2]
    have hv3_K : v₃.valuation K (3 : K) = WithZero.exp (-1 : ℤ) := by
      simpa using valuation_inertHeightOneSpectrum_self (K := K) 3 h3
    rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [hv3_K, Valuation.map_one, ← WithZero.exp_zero]; decide), Valuation.map_one]
  have hv2_K₃ : (Valued.v : Valuation K₃ ℤᵐ⁰) (2 : K₃) = 1 := by
    have h1 : (2 : K₃) = ((2 : ℕ) : K₃) := by norm_num
    have h2 : ((2 : ℕ) : K) = (2 : K) := by norm_num
    rw [h1, adic_val_natCast_eq v₃ 2, h2, hv2_K]
  have h2_K₃_ne : (2 : K₃) ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hv2_K₃]; exact one_ne_zero)
  have hv4 : (Valued.v : Valuation K₃ ℤᵐ⁰) (4 : K₃) = 1 := by
    have : (4 : K₃) = (2 : K₃) ^ 2 := by norm_num
    rw [this, Valuation.map_pow, hv2_K₃, one_pow]
  have hvd : (Valued.v : Valuation K₃ ℤᵐ⁰) (d : K₃) = 1 := by
    have hd_mod : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hd_mod with hm1 | hm2
    · have hnat : (d : K₃) = 1 + 3 * ((d / 3 : ℕ) : K₃) := by
        have h : d = 1 + (d / 3 + d / 3 + d / 3) := by omega
        have hc := congrArg (fun n : ℕ ↦ (n : K₃)) h
        simp only [Nat.cast_add, Nat.cast_one] at hc
        linear_combination hc
      have hlt : (Valued.v : Valuation K₃ ℤᵐ⁰) (3 * ((d / 3 : ℕ) : K₃)) < 1 := by
        rw [Valuation.map_mul, hv3]
        calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K₃ ℤᵐ⁰) ((d / 3 : ℕ) : K₃)
            ≤ WithZero.exp (-1 : ℤ) * 1 :=
              mul_le_mul_of_nonneg_left (((d / 3 : ℕ) : R₃)).2 zero_le
          _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
      rw [hnat, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
    · have hnat : (d : K₃) = 2 + 3 * ((d / 3 : ℕ) : K₃) := by
        have h : d = (1 + 1) + (d / 3 + d / 3 + d / 3) := by omega
        have hc := congrArg (fun n : ℕ ↦ (n : K₃)) h
        simp only [Nat.cast_add, Nat.cast_one] at hc
        linear_combination hc
      have hlt : (Valued.v : Valuation K₃ ℤᵐ⁰) (3 * ((d / 3 : ℕ) : K₃)) < 1 := by
        rw [Valuation.map_mul, hv3]
        calc WithZero.exp (-1 : ℤ) * (Valued.v : Valuation K₃ ℤᵐ⁰) ((d / 3 : ℕ) : K₃)
            ≤ WithZero.exp (-1 : ℤ) * 1 :=
              mul_le_mul_of_nonneg_left (((d / 3 : ℕ) : R₃)).2 zero_le
          _ < 1 := by rw [mul_one, ← WithZero.exp_zero]; decide
      rw [hnat, Valuation.map_add_eq_of_lt_left _ (by rwa [hv2_K₃]), hv2_K₃]
  rcases P₃ with _ | ⟨x, y, hns⟩
  · rfl
  · dsimp [cubicClassicalKummer] at hc₁ ⊢
    split_ifs at hc₁ ⊢ with hx1 hx2 <;> dsimp only at hc₁ ⊢
    · exfalso
      rw [fieldSquareClassOf_eq_zero_iff] at hc₁
      obtain ⟨r, hr⟩ := hc₁
      have hv_odd : (Valued.v : Valuation K₃ ℤᵐ⁰)
          (f₃ (-2 * (d : K) - (d : K)) * f₃ (-2 * (d : K) - 2 * (d : K))) =
          WithZero.exp (2 * (-1 : ℤ) + 1) := by
        have hrhs : f₃ (-2 * (d : K) - (d : K)) * f₃ (-2 * (d : K) - 2 * (d : K)) =
            3 * 4 * (d : K₃) ^ 2 := by
          rw [map_sub, map_sub, map_mul, map_mul, map_neg, map_ofNat, map_natCast]; ring
        rw [hrhs, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hv3, hv4, hvd]
        norm_num
      exact not_isSquare_of_odd_adic_val v₃ hv_odd ⟨r, hr⟩
    · exfalso
      rw [fieldSquareClassOf_eq_zero_iff] at hc₁
      obtain ⟨r, hr⟩ := hc₁
      have hv_odd : (Valued.v : Valuation K₃ ℤᵐ⁰) (f₃ ((d : K) - -2 * (d : K))) =
          WithZero.exp (2 * (-1 : ℤ) + 1) := by
        have hrhs : f₃ ((d : K) - -2 * (d : K)) = 3 * (d : K₃) := by
          rw [map_sub, map_mul, map_neg, map_ofNat, map_natCast]; ring
        rw [hrhs, Valuation.map_mul, hv3, hvd, mul_one]; norm_num
      exact not_isSquare_of_odd_adic_val v₃ hv_odd ⟨r, hr⟩
    · rw [fieldSquareClassOf_eq_zero_iff] at hc₁ ⊢
      obtain ⟨z₁, hz₁⟩ := hc₁
      have hf1_rw : x - f₃ (-2 * (d : K)) = x + 2 * (d : K₃) := by
        rw [map_mul, map_neg, map_ofNat, map_natCast]; ring
      have hf2_rw : x - f₃ (d : K) = x - (d : K₃) := by rw [map_natCast]
      rw [hf1_rw] at hz₁
      have hz₁_ne : z₁ ≠ 0 := by
        intro h0
        have : x - f₃ (-2 * (d : K)) = 0 := by rw [hf1_rw, ← hz₁, h0, zero_pow two_ne_zero]
        exact hx1 (sub_eq_zero.mp this)
      obtain ⟨k₁, hk₁⟩ := even_adic_val_sq v₃ hz₁_ne
      rw [hz₁] at hk₁
      have hv_3d : (Valued.v : Valuation K₃ ℤᵐ⁰) (3 * (d : K₃)) = WithZero.exp (-1 : ℤ) := by
        rw [Valuation.map_mul, hv3, hvd, mul_one]
      have hv_4d : (Valued.v : Valuation K₃ ℤᵐ⁰) (4 * (d : K₃)) = 1 := by
        rw [Valuation.map_mul, hv4, hvd, mul_one]
      have hk₁_nonneg : 0 ≤ k₁ := by
        by_contra hneg
        have h2k_le : 2 * k₁ ≤ -2 := by omega
        have hf1_le_m2 : (Valued.v : Valuation K₃ ℤᵐ⁰) (x + 2 * (d : K₃)) ≤
            WithZero.exp (-2 : ℤ) := by
          rw [hk₁, WithZero.exp_le_exp]; exact h2k_le
        have heq := (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := K₃)
          h2_K₃_ne h₁₂ h₂₃ h₃₁ x y).mp hns
        rw [hf1_rw, hf2_rw, map_mul, map_ofNat, map_natCast] at heq
        have heq' : y ^ 2 = (x + 2 * (d : K₃)) * (x - (d : K₃)) * (x - 2 * (d : K₃)) := heq
        have hv_f2 : (Valued.v : Valuation K₃ ℤᵐ⁰) (x - (d : K₃)) = WithZero.exp (-1 : ℤ) := by
          have hid : x - (d : K₃) = (x + 2 * (d : K₃)) - 3 * (d : K₃) := by ring
          rw [hid, Valuation.map_sub_eq_of_lt_right _
            (lt_of_le_of_lt hf1_le_m2 (by rw [hv_3d]; decide)), hv_3d]
        have hv_f3 : (Valued.v : Valuation K₃ ℤᵐ⁰) (x - 2 * (d : K₃)) = 1 := by
          have hid : x - 2 * (d : K₃) = (x + 2 * (d : K₃)) - 4 * (d : K₃) := by ring
          rw [hid, Valuation.map_sub_eq_of_lt_right _
            (lt_of_le_of_lt hf1_le_m2 (by rw [hv_4d, ← WithZero.exp_zero]; decide)), hv_4d]
        have hv_ysq : (Valued.v : Valuation K₃ ℤᵐ⁰) (y ^ 2) =
            WithZero.exp (2 * (k₁ - 1) + 1) := by
          rw [heq', Valuation.map_mul, Valuation.map_mul, hk₁, hv_f2, hv_f3, mul_one,
            ← WithZero.exp_add]
          congr 1; ring
        exact not_isSquare_of_odd_adic_val v₃ hv_ysq ⟨y, rfl⟩
      have hf1_ge1 : (1 : ℤᵐ⁰) ≤ (Valued.v : Valuation K₃ ℤᵐ⁰) (x + 2 * (d : K₃)) := by
        rw [hk₁, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      have hf1_ne : x + 2 * (d : K₃) ≠ 0 := by rw [← hz₁]; exact pow_ne_zero 2 hz₁_ne
      have hr_lt1 : (Valued.v : Valuation K₃ ℤᵐ⁰) ((-3 * (d : K₃)) / (x + 2 * (d : K₃))) < 1 := by
        rw [map_div₀]
        have hnum : (Valued.v : Valuation K₃ ℤᵐ⁰) (-3 * (d : K₃)) = WithZero.exp (-1 : ℤ) := by
          rw [neg_mul, Valuation.map_neg, hv_3d]
        rw [hnum]
        calc WithZero.exp (-1 : ℤ) / (Valued.v : Valuation K₃ ℤᵐ⁰) (x + 2 * (d : K₃))
            ≤ WithZero.exp (-1 : ℤ) / 1 := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_one hf1_ge1) zero_le
          _ < 1 := by rw [div_one, ← WithZero.exp_zero]; decide
      obtain ⟨w₃, hw₃⟩ := oddAdic_hensel_isSquare_one_add_max v₃ hv2_K hr_lt1
      refine ⟨z₁ * w₃, ?_⟩
      rw [hf2_rw, mul_pow, hz₁, hw₃]
      field_simp; ring

/-- At the inert prime `v₃` above `3` in `CyclicCubicField p` (`p % 3 = 1`), no integer `n : ℤ` with
`n % 3 = 2` (in particular `-1` or any prime `q` with `q % 24 = 5`) is a square in
`v₃.adicCompletion (CyclicCubicField p)`. -/
theorem inertThree_not_isSquare_int_mod_three_two
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1)
    (h3 : IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (n : ℤ) (hn3 : n % 3 = 2) :
    ¬ ∃ r : (inertHeightOneSpectrum (CyclicCubicField p) 3 h3).adicCompletion
        (CyclicCubicField p),
      r ^ 2 = (n : (inertHeightOneSpectrum (CyclicCubicField p) 3 h3).adicCompletion
        (CyclicCubicField p)) := by
  let K := CyclicCubicField p
  let v₃ := inertHeightOneSpectrum K 3 h3
  let K₃ := v₃.adicCompletion K
  let R₃ := v₃.adicCompletionIntegers K
  let F₃ := IsLocalRing.ResidueField R₃
  let _ : Fintype F₃ := Fintype.ofFinite F₃
  have hnorm3_int : Algebra.norm ℤ (3 : 𝓞 K) = 27 := by
    have hcoe := Algebra.coe_norm_int (K := K) (3 : 𝓞 K)
    have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (3 : 𝓞 K)) = 27 := by
      have : algebraMap (𝓞 K) K (3 : 𝓞 K) = algebraMap ℚ K (3 : ℚ) := by simp only [map_ofNat]
      rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]; norm_num
    rw [hq] at hcoe; exact_mod_cast hcoe
  have hcard_F₃ : Fintype.card F₃ = 27 := by
    rw [← Nat.card_eq_fintype_card, card_residueField_adicCompletionIntegers_eq_absNorm v₃,
      inertHeightOneSpectrum_asIdeal 3 h3]
    have hspan : Ideal.span {((3 : ℕ) : 𝓞 K)} = Ideal.span {(3 : 𝓞 K)} := by simp
    rw [hspan, Ideal.absNorm_span_singleton, hnorm3_int]; decide
  have hcard_units : Fintype.card F₃ˣ = 26 := by
    rw [Fintype.card_units, hcard_F₃]
  have hres3 : IsLocalRing.residue R₃ (3 : R₃) = 0 := by
    rw [adicIntegers_residue_eq_zero_iff_val_lt_one v₃]
    have h1 : ((3 : R₃) : K₃) = ((3 : ℕ) : K₃) := by change (3 : K₃) = ((3 : ℕ) : K₃); norm_num
    rw [h1, adic_val_natCast_eq v₃ 3, valuation_inertHeightOneSpectrum_self 3 h3,
      ← WithZero.exp_zero]
    decide
  have h3_F₃ : (3 : F₃) = 0 := by rw [← map_ofNat (IsLocalRing.residue R₃) 3, hres3]
  have h2_ne0_F₃ : (2 : F₃) ≠ 0 := by
    intro h20
    have h10 : (1 : F₃) = 0 := by
      calc (1 : F₃) = 3 - 2 := by norm_num
        _ = 0 := by rw [h3_F₃, h20, sub_self]
    exact one_ne_zero h10
  have hn_res : IsLocalRing.residue R₃ (n : R₃) = -1 := by
    have hn_eq : n = 3 * (n / 3) + 2 := by omega
    have hn_R : (n : R₃) = 3 * ((n / 3 : ℤ) : R₃) + 2 := by
      have hc := congrArg (fun z : ℤ ↦ (z : R₃)) hn_eq
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hc; exact hc
    rw [hn_R, map_add, map_mul, hres3, zero_mul, zero_add, map_ofNat]
    have h2_m1 : (2 : F₃) + 1 = 0 := by
      calc (2 : F₃) + 1 = 3 := by norm_num
        _ = 0 := h3_F₃
    linear_combination h2_m1
  have hn_val1 : (Valued.v : Valuation K₃ ℤᵐ⁰) (n : K₃) = 1 := by
    have hn_le1 : (Valued.v : Valuation K₃ ℤᵐ⁰) (n : K₃) ≤ 1 := ((n : R₃)).2
    rcases lt_or_eq_of_le hn_le1 with hlt | heq
    · exfalso
      have h0 : IsLocalRing.residue R₃ (n : R₃) = 0 :=
        (adicIntegers_residue_eq_zero_iff_val_lt_one v₃ (n : R₃)).mpr hlt
      rw [hn_res] at h0
      exact neg_ne_zero.mpr one_ne_zero h0
    · exact heq
  rintro ⟨r, hr⟩
  have hr_le1 : (Valued.v : Valuation K₃ ℤᵐ⁰) r ≤ 1 :=
    adic_val_sq_le_one_imp v₃ (by rw [hr, hn_val1])
  let r_R : R₃ := ⟨r, hr_le1⟩
  have hr_R : r_R ^ 2 = (n : R₃) := by
    apply Subtype.ext
    change r ^ 2 = (n : K₃)
    exact hr
  have hres_sq : (IsLocalRing.residue R₃ r_R) ^ 2 = -1 := by
    rw [← map_pow, hr_R, hn_res]
  have hres_ne0 : IsLocalRing.residue R₃ r_R ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hres_sq
    exact neg_ne_zero.mpr one_ne_zero hres_sq.symm
  let u : F₃ˣ := Units.mk0 (IsLocalRing.residue R₃ r_R) hres_ne0
  have hu2 : u ^ 2 = -1 := Units.ext (by simpa [u] using hres_sq)
  have hu26 : u ^ 26 = 1 := by rw [← hcard_units]; exact pow_card_eq_one
  have hm1_13 : (u ^ 2) ^ 13 = 1 := by rw [← pow_mul]; exact hu26
  rw [hu2] at hm1_13
  have hm1_eq1 : (-1 : F₃) = 1 := by
    have hcoe := congrArg (fun z : F₃ˣ ↦ (z : F₃)) hm1_13
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hcoe
    have hodd13 : (-1 : F₃) ^ 13 = -1 := Odd.neg_one_pow ⟨6, by decide⟩
    rwa [hodd13] at hcoe
  exact h2_ne0_F₃ (by linear_combination -hm1_eq1)

/-- In any number field `K`, if `x = b ^ 2 + 4 * c` in `𝓞 K`, then `Algebra.norm ℤ x` reduces modulo
`4` to `(Algebra.norm ℤ b) ^ 2` (in `ZMod 4`, i.e. `0` or `1`), and hence `Algebra.norm ℤ x` cannot
be congruent to `3` modulo `4` (`(n : ZMod 4) ≠ 3`). -/
theorem norm_int_mod_four_eq_sq_of_eq_sq_add_four_mul
    {K : Type*} [Field K] [NumberField K] {x b c : 𝓞 K}
    (h : x = b ^ 2 + 4 * c) :
    ((Algebra.norm ℤ x : ℤ) : ZMod 4) = ((Algebra.norm ℤ b : ℤ) : ZMod 4) ^ 2 ∧
    ((Algebra.norm ℤ x : ℤ) : ZMod 4) ≠ 3 := by
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  let f := Int.castRingHom (ZMod 4)
  have hsq : f (Algebra.norm ℤ x) = (f (Algebra.norm ℤ b)) ^ 2 := by
    rw [← map_pow, ← map_pow, Algebra.norm_eq_matrix_det B x, Algebra.norm_eq_matrix_det B (b ^ 2),
      f.map_det, f.map_det]
    congr 1
    have hmat : Algebra.leftMulMatrix B x =
        Algebra.leftMulMatrix B (b ^ 2) + (4 : ℕ) • Algebra.leftMulMatrix B c := by
      have h4c : (4 : 𝓞 K) * c = (4 : ℕ) • c := (nsmul_eq_mul 4 c).symm
      rw [h, h4c, map_add, map_nsmul]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hmat, Matrix.add_apply, Matrix.smul_apply, nsmul_eq_mul, map_add, map_mul, map_natCast]
    have hf4 : ((4 : ℕ) : ZMod 4) = 0 := rfl
    rw [hf4, zero_mul, add_zero]
  refine ⟨hsq, ?_⟩
  change f (Algebra.norm ℤ x) ≠ 3
  rw [hsq]
  have hnot3 : ∀ z : ZMod 4, z ^ 2 ≠ 3 := by decide
  exact hnot3 _

theorem norm_int_neg_one_cyclicCubicField
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) :
    Algebra.norm ℤ (-1 : 𝓞 (CyclicCubicField p)) = -1 := by
  let K := CyclicCubicField p
  have hcoe := Algebra.coe_norm_int (K := K) (-1 : 𝓞 K)
  have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (-1 : 𝓞 K)) = (-1 : ℚ) := by
    have : algebraMap (𝓞 K) K (-1 : 𝓞 K) = algebraMap ℚ K (-1 : ℚ) := by simp
    rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]; norm_num
  rw [hq] at hcoe; exact_mod_cast hcoe

theorem norm_int_natCast_cyclicCubicField
    (p : ℕ) [_hp : Fact p.Prime] [NeZero p] (hp3 : p % 3 = 1) (q : ℕ) :
    Algebra.norm ℤ (q : 𝓞 (CyclicCubicField p)) = (q : ℤ) ^ 3 := by
  let K := CyclicCubicField p
  have hcoe := Algebra.coe_norm_int (K := K) (q : 𝓞 K)
  have hq : Algebra.norm ℚ (algebraMap (𝓞 K) K (q : 𝓞 K)) = (q : ℚ) ^ 3 := by
    have : algebraMap (𝓞 K) K (q : 𝓞 K) = algebraMap ℚ K (q : ℚ) := by simp
    rw [this, Algebra.norm_algebraMap, finrank_cyclicCubicField p hp3]
  rw [hq] at hcoe; exact_mod_cast hcoe

theorem exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))
    (hs : s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (v.adicCompletion K)).Point,
      mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1 =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).1 ∧
      mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2 =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).2 := by
  obtain ⟨P_v, hPv⟩ :=
    exists_local_completion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs (.inr v)
  exact ⟨P_v, congrArg Prod.fst hPv, congrArg Prod.snd hPv⟩

theorem exists_infinitePlace_point_of_mem_cubicNumberFieldTwoSelmer
    {K : Type} [Field K] [NumberField K]
    {e₁ e₂ e₃ : K} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (s : continuousCohomology 1 (numberFieldTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))
    (hs : s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁)
    (w : InfinitePlace K) :
    ∃ P_w : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange w.Completion).Point,
      mapFieldSquareClassHom (algebraMap K w.Completion)
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1 =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ w.Completion P_w).1 ∧
      mapFieldSquareClassHom (algebraMap K w.Completion)
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2 =
        (cubicClassicalKummer h₁₂ h₂₃ h₃₁ w.Completion P_w).2 := by
  obtain ⟨P_w, hPw⟩ :=
    exists_local_completion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs (.inl w)
  exact ⟨P_w, congrArg Prod.fst hPw, congrArg Prod.snd hPw⟩

theorem rank_zero_and_shaPrimary_of_eq
    {K : Type} [Field K] [NumberField K] (d₁ d₂ : DecidableEq K)
    {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (hrk : ∀ P : W₂.toAffine.Point,
      @IsOfFinAddOrder W₂.toAffine.Point
        (@Point.instAddCommGroup K _ W₂.toAffine d₁).toAddMonoid P)
    (hsha : Subsingleton (numberFieldShaPrimary W₂ 2)) :
    (∀ P : W₁.toAffine.Point,
      @IsOfFinAddOrder W₁.toAffine.Point
        (@Point.instAddCommGroup K _ W₁.toAffine d₂).toAddMonoid P) ∧
    Subsingleton (numberFieldShaPrimary W₁ 2) := by
  subst h
  rw [Subsingleton.elim d₂ d₁]
  exact ⟨hrk, hsha⟩

/-- Helper: for any subset `T ⊆ ({s₁, s₂} : Finset α)`, `∏ t ∈ T, f t` is one of
`{1, f s₁, f s₂, f s₁ * f s₂}` (when `s₁ ≠ s₂`), and for `T ⊆ ({s₁} : Finset α)`, `∏ t ∈ T, f t`
is `1` or `f s₁`. -/
theorem prod_sub_singleton_cases {α β : Type*} [DecidableEq α] [CommMonoid β]
    (s₁ : α) (f : α → β) {T : Finset α} (hT : T ⊆ {s₁}) :
    (∏ t ∈ T, f t) = 1 ∨ (∏ t ∈ T, f t) = f s₁ := by
  by_cases hs₁ : s₁ ∈ T
  · have hEq : T = {s₁} := Finset.Subset.antisymm hT (Finset.singleton_subset_iff.mpr hs₁)
    rw [hEq, Finset.prod_singleton]; exact Or.inr rfl
  · have hEq : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hs₁ ((Finset.mem_singleton.mp (hT hx)) ▸ hx)
    rw [hEq, Finset.prod_empty]; exact Or.inl rfl

theorem prod_sub_pair_cases {α β : Type*} [DecidableEq α] [CommMonoid β]
    {s₁ s₂ : α} (hne : s₁ ≠ s₂) (f : α → β) {T : Finset α} (hT : T ⊆ {s₁, s₂}) :
    (∏ t ∈ T, f t) = 1 ∨ (∏ t ∈ T, f t) = f s₁ ∨
    (∏ t ∈ T, f t) = f s₂ ∨ (∏ t ∈ T, f t) = f s₁ * f s₂ := by
  by_cases h1 : s₁ ∈ T <;> by_cases h2 : s₂ ∈ T
  · have hEq : T = {s₁, s₂} := by
      refine Finset.Subset.antisymm hT fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · exact (Finset.mem_singleton.mp hx2) ▸ h2
    rw [hEq, Finset.prod_pair hne]; exact Or.inr (Or.inr (Or.inr rfl))
  · have hEq : T = {s₁} := by
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h1)
      intro x hx
      rcases Finset.mem_insert.mp (hT hx) with rfl | hx2
      · exact Finset.mem_singleton_self _
      · exact (h2 ((Finset.mem_singleton.mp hx2) ▸ hx)).elim
    rw [hEq, Finset.prod_singleton]; exact Or.inr (Or.inl rfl)
  · have hEq : T = {s₂} := by
      refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h2)
      intro x hx
      rcases Finset.mem_insert.mp (hT hx) with rfl | hx2
      · exact (h1 hx).elim
      · exact hx2
    rw [hEq, Finset.prod_singleton]; exact Or.inr (Or.inr (Or.inl rfl))
  · have hEq : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases Finset.mem_insert.mp (hT hx) with rfl | hx2
      · exact h1 hx
      · exact h2 ((Finset.mem_singleton.mp hx2) ▸ hx)
    rw [hEq, Finset.prod_empty]; exact Or.inl rfl

/-- Helper: every finite place `v` of `K` outside `{v₂, v₃}` (for `d = 1`) or `{v₂, v₃, v_q}`
(for `d = q` inert) has `v`-integral roots and unit root differences on `cubicTwistKCurve K d`. -/
theorem cubicTwistKCurve_good_place_even_val
    {K : Type} [Field K] [NumberField K]
    (h2 : IsInertPrimeInNumberField K 2)
    (h3 : IsInertPrimeInNumberField K 3)
    {d : ℕ} (hd_pos : 0 < d)
    (v : HeightOneSpectrum (𝓞 K))
    (hv2 : v ≠ inertHeightOneSpectrum K 2 h2)
    (hv3 : v ≠ inertHeightOneSpectrum K 3 h3)
    (hvd : v.valuation K (d : K) = 1)
    (P_v : ((cubicTwistKCurve K d).toAffine.baseChange (v.adicCompletion K)).Point)
    {d₁ d₂ : K} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hmatch₁ : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
      (fieldSquareClassOf K hd₁) =
        (cubicClassicalKummer
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).1
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.1
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.2
          (v.adicCompletion K) P_v).1)
    (hmatch₂ : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
      (fieldSquareClassOf K hd₂) =
        (cubicClassicalKummer
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).1
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.1
          (cubicTwistKCurve_roots_distinct (K := K) hd_pos).2.2
          (v.adicCompletion K) P_v).2) :
    (∃ k₁ : ℤ, v.valuation K d₁ = WithZero.exp (2 * k₁)) ∧
    (∃ k₂ : ℤ, v.valuation K d₂ = WithZero.exp (2 * k₂)) := by
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hd_pos
  have hv_two1 : v.valuation K (2 : K) = 1 := by
    simpa using valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h2 hv2
  have hv_three1 : v.valuation K (3 : K) = 1 := by
    simpa using valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum h3 hv3
  have he₁ : v.valuation K (-2 * (d : K)) ≤ 1 := by
    rw [neg_mul, Valuation.map_neg, Valuation.map_mul, hv_two1, hvd, mul_one]
  have he₂ : v.valuation K (d : K) ≤ 1 := le_of_eq hvd
  have he₃ : v.valuation K (2 * (d : K)) ≤ 1 := by
    rw [Valuation.map_mul, hv_two1, hvd, mul_one]
  have hd12 : v.valuation K (-2 * (d : K) - (d : K)) = 1 := by
    have : -2 * (d : K) - (d : K) = -(3 * (d : K)) := by ring
    rw [this, Valuation.map_neg, Valuation.map_mul, hv_three1, hvd, mul_one]
  have hd23 : v.valuation K ((d : K) - 2 * (d : K)) = 1 := by
    have : (d : K) - 2 * (d : K) = -(d : K) := by ring
    rw [this, Valuation.map_neg, hvd]
  have hd31 : v.valuation K (2 * (d : K) - -2 * (d : K)) = 1 := by
    have : 2 * (d : K) - -2 * (d : K) = (2 : K) ^ 2 * (d : K) := by ring
    rw [this, Valuation.map_mul, Valuation.map_pow, hv_two1, hvd, one_pow, one_mul]
  exact even_val_cubicClassicalKummer_of_unit_diffs h₁₂ h₂₃ h₃₁ v he₁ he₂ he₃
    hd12 hd23 hd31 P_v hd₁ hd₂ hmatch₁ hmatch₂

set_option linter.style.haveILetI false in
/-- Abstract `4`-torsion point `P₆ = (4, 6)` on `cubicTwistKCurve K 1` over any `CharZero` field `K`,
with first Kummer class `[6] ∈ FieldSquareClass K` (proved directly over abstract `K` without
unfolding `K`). -/
theorem cubicTwistOne_exists_P6_torsion {K : Type} [Field K] [CharZero K] :
    letI : DecidableEq K := Classical.decEq K
    ∃ P₆ : (cubicTwistKCurve K 1).toAffine.Point,
      IsOfFinAddOrder P₆ ∧
      (cubicGlobalCohomologyEquiv
        (cubicTwistKCurve_roots_distinct (K := K) one_pos).1
        (cubicTwistKCurve_roots_distinct (K := K) one_pos).2.1
        (cubicTwistKCurve_roots_distinct (K := K) one_pos).2.2
        (cubicGlobalTwoKummerHom
          (cubicTwistKCurve_roots_distinct (K := K) one_pos).1
          (cubicTwistKCurve_roots_distinct (K := K) one_pos).2.1
          (cubicTwistKCurve_roots_distinct (K := K) one_pos).2.2 P₆)).1 =
      fieldSquareClassOf K (mul_ne_zero (two_ne_zero (α := K)) (three_ne_zero' K)) := by
  letI : DecidableEq K := Classical.decEq K
  let W := cubicTwistKCurve K 1
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) one_pos
  have hns₆ : (W.toAffine.baseChange K).Nonsingular (4 : K) (6 : K) :=
    (cubicTwoTorsionCurve_nonsingular_iff_alg (K := K) (F := K)
      two_ne_zero h₁₂ h₂₃ h₃₁ 4 6).mpr
      (by
        change (6 : K) ^ 2 =
          (4 - (-2 * ((1 : ℕ) : K))) * (4 - ((1 : ℕ) : K)) * (4 - 2 * ((1 : ℕ) : K))
        norm_num)
  let P₆_base : (W.toAffine.baseChange K).Point := Point.some 4 6 hns₆
  have hy6_ne : (6 : K) ≠ (W.toAffine.baseChange K).negY 4 6 := by
    rw [cubicTwoTorsionCurve_negY_alg]; norm_num
  have h2P₆ : (2 : ℕ) • P₆_base =
      cubicTorsionPt₃ (K := K) (F := K) two_ne_zero h₁₂ h₂₃ h₃₁ := by
    dsimp [P₆_base, cubicTorsionPt₃]
    rw [two_nsmul, Point.add_self_of_Y_ne hy6_ne]
    refine (Point.some.injEq _ _ _ _ _ _).mpr ⟨?_, ?_⟩ <;>
      (rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy6_ne];
       simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
         WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
         WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
         WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄];
       dsimp [W, cubicTwistKCurve, cubicTwoTorsionCurve];
       norm_num)
  have h4P₆ : (4 : ℕ) • P₆_base = 0 := by
    have : (4 : ℕ) = 2 * 2 := rfl
    rw [this, mul_nsmul', h2P₆]
    exact two_nsmul_cubicTorsion_zero _
  let P₆ : W.toAffine.Point := (fieldBaseChangePointEquiv W).symm P₆_base
  have hP₆_fin : IsOfFinAddOrder P₆ := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, ?_⟩
    apply (fieldBaseChangePointEquiv W).injective
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply, h4P₆]
  refine ⟨P₆, hP₆_fin, ?_⟩
  rw [cubicGlobalCohomologyEquiv_globalKummerHom]
  dsimp [P₆]; rw [AddEquiv.apply_symm_apply]
  dsimp only [P₆_base, cubicClassicalKummer]
  have h4_ne_m2 : (4 : K) ≠ algebraMap K K (-2 * ((1 : ℕ) : K)) := by
    change (4 : K) ≠ -2 * ((1 : ℕ) : K); norm_num
  have h4_ne_1 : (4 : K) ≠ algebraMap K K ((1 : ℕ) : K) := by
    change (4 : K) ≠ ((1 : ℕ) : K); norm_num
  rw [dite_eq_right_of_eq_false (eq_false h4_ne_m2), dite_eq_right_of_eq_false (eq_false h4_ne_1)]
  dsimp only
  rw [fieldSquareClassOf_eq_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  change (4 : K) - -2 * ((1 : ℕ) : K) = (2 : K) * (3 : K) * 1 ^ 2
  norm_num

set_option linter.style.haveILetI false in
/-- **Section 2A (`x024Curve_rank_zero_and_shaTwo_of_odd_classNumber`)**:
When `2` and `3` are inert in `K_p = CyclicCubicField p` (`p` prime, `p % 3 = 1`) and
`¬ (2 ∣ NumberField.classNumber K_p)`, `E_p = x024Curve.baseChange K_p` has rank `0`
(`∀ P : E_p.toAffine.Point, IsOfFinAddOrder P`) and `Subsingleton (numberFieldShaPrimary E_p 2)`. -/
theorem x024Curve_rank_zero_and_shaTwo_of_odd_classNumber
    (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 3 = 1)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hh : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_p := x024Curve.baseChange (CyclicCubicField p)
    (∀ P : E_p.toAffine.Point, IsOfFinAddOrder P) ∧
    Subsingleton (numberFieldShaPrimary E_p 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let d_orig : DecidableEq K := inferInstance
  letI : DecidableEq K := Classical.decEq K
  have hTR := isTotallyReal_cyclicCubicField p hp3
  let W := cubicTwistKCurve K 1
  have hW_eq : x024Curve.baseChange K = W := x024Curve_baseChange_eq_cubicTwistKCurve K
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) one_pos
  -- Build the 4 explicit torsion points `{0, T₁, P₆, T₁ + P₆}` on `W` covering `[1], [3], [6], [2]`.
  let T₁_base := cubicTorsionPt₁ (K := K) (F := K) two_ne_zero h₁₂ h₂₃ h₃₁
  let T₁ : W.toAffine.Point := (fieldBaseChangePointEquiv W).symm T₁_base
  have hT₁_fin : IsOfFinAddOrder T₁ := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, ?_⟩
    apply (fieldBaseChangePointEquiv W).injective
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
    exact two_nsmul_cubicTorsion_zero _
  obtain ⟨P₆, hP₆_fin, hc₁_P₆⟩ := cubicTwistOne_exists_P6_torsion (K := K)
  let F_tors : Finset W.toAffine.Point := {0, T₁, P₆, T₁ + P₆}
  have hF_tors : ∀ T ∈ F_tors, IsOfFinAddOrder T := by
    intro T hT
    simp only [F_tors, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
    · exact hT₁_fin
    · exact hP₆_fin
    · exact hT₁_fin.add hP₆_fin
  have h3_ne : (3 : K) ≠ 0 := three_ne_zero' K
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have hc₁_T₁ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T₁)).1 = fieldSquareClassOf K h3_ne := by
    rw [cubicGlobalCohomologyEquiv_globalKummerHom]
    dsimp [T₁]; rw [AddEquiv.apply_symm_apply]
    dsimp only [T₁_base, cubicTorsionPt₁, cubicClassicalKummer]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    dsimp only; rw [fieldSquareClassOf_eq_iff]
    refine ⟨2, two_ne_zero, ?_⟩
    change (-2 * ((1 : ℕ) : K) - ((1 : ℕ) : K)) * (-2 * ((1 : ℕ) : K) - 2 * ((1 : ℕ) : K)) =
      3 * (2 : K) ^ 2
    norm_num
  have hc₁_T₁_P₆ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ (T₁ + P₆))).1 = fieldSquareClassOf K h2_ne := by
    rw [map_add, map_add, Prod.fst_add, hc₁_T₁, hc₁_P₆, ← fieldSquareClassOf_mul,
      fieldSquareClassOf_eq_iff]
    exact ⟨3, h3_ne, by ring⟩
  -- Show `F_tors` covers `cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁`!
  have hcover : ∀ s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁,
      ∃ T ∈ F_tors, cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T = s := by
    intro s hs
    obtain ⟨d₁, hd₁, hd₁_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1
    obtain ⟨d₂_0, hd₂_0, hd₂_0_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2
    let S₂₃ : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ} := {⟨2, h2⟩, ⟨3, h3⟩}
    have heven₁ : ∀ v : HeightOneSpectrum (𝓞 K),
        (∀ t ∈ S₂₃, v ≠ inertHeightOneSpectrum K t.1 t.2) →
        ∃ k : ℤ, v.valuation K d₁ = WithZero.exp (2 * k) := by
      intro v hv_not
      obtain ⟨P_v, hPv₁, hPv₂⟩ :=
        exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs v
      have hv2 : v ≠ inertHeightOneSpectrum K 2 h2 := hv_not ⟨2, h2⟩ (by simp [S₂₃])
      have hv3 : v ≠ inertHeightOneSpectrum K 3 h3 := hv_not ⟨3, h3⟩ (by simp [S₂₃])
      exact (cubicTwistKCurve_good_place_even_val h2 h3 one_pos v hv2 hv3
        (by simp) P_v hd₁ hd₂_0
        (by rwa [← hd₁_eq]) (by rwa [← hd₂_0_eq])).1
    obtain ⟨z₁, u₀_1, T_sub, hT_sub, hd₁_fac⟩ :=
      exists_unit_mul_inert_prod_of_even_valuation hh S₂₃ hd₁ heven₁
    have hu₀_1_pos : ∀ w : InfinitePlace K,
        0 < w.embedding_of_isReal (hTR.isReal w) (algebraMap (𝓞 K) K (u₀_1 : 𝓞 K)) := by
      intro w
      obtain ⟨P_w, hPw₁, _⟩ :=
        exists_infinitePlace_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs w
      have hd₁_pos : 0 < w.embedding_of_isReal (hTR.isReal w) d₁ :=
        cubicTwistKCurve_first_kummer_pos_real one_pos w (hTR.isReal w) P_w hd₁
          (by rwa [← hd₁_eq])
      let emb := w.embedding_of_isReal (hTR.isReal w)
      have hfac_R := congrArg emb hd₁_fac
      rw [map_mul, map_mul, map_pow, map_prod] at hfac_R
      have hz_pos : 0 < (emb (z₁ : K)) ^ 2 :=
        sq_pos_of_ne_zero ((_root_.map_ne_zero emb).mpr z₁.ne_zero)
      have hprod_pos : 0 < ∏ t ∈ T_sub, emb (t.1 : K) :=
        Finset.prod_pos fun t _ ↦ by simp [Nat.cast_pos.mpr t.2.1.pos]
      rw [hfac_R] at hd₁_pos
      nlinarith [mul_pos hz_pos hprod_pos]
    obtain ⟨v_sq, hv_sq⟩ := totpos_unit_isSquare_cyclicCubicField p hp3 h2 h3 hh u₀_1 hu₀_1_pos
    have h23_ne : (⟨2, h2⟩ : {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}) ≠ ⟨3, h3⟩ := by
      intro h; have hEq : (2 : ℕ) = 3 := congrArg Subtype.val h; omega
    have hT_choice : ∃ T ∈ F_tors,
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
          (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T)).1 =
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1 := by
      have hu_sq_K : algebraMap (𝓞 K) K (u₀_1 : 𝓞 K) =
          (algebraMap (𝓞 K) K (v_sq : 𝓞 K)) ^ 2 := by
        have := congrArg (fun u : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (u : 𝓞 K)) hv_sq
        simpa [sq] using this
      have hv_sq_ne : algebraMap (𝓞 K) K (v_sq : 𝓞 K) ≠ 0 :=
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom v_sq).ne_zero
      rcases prod_sub_pair_cases h23_ne (fun t ↦ (t.1 : K)) hT_sub with hp1 | hp2 | hp3' | hp6
      · refine ⟨0, by simp [F_tors], ?_⟩
        rw [map_zero, map_zero, Prod.fst_zero, hd₁_eq]
        symm
        rw [fieldSquareClassOf_eq_zero_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          by rw [hd₁_fac, hp1, hu_sq_K]; ring⟩
      · refine ⟨T₁ + P₆, by simp [F_tors], ?_⟩
        rw [hc₁_T₁_P₆, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hp2, hu_sq_K]; dsimp; ring⟩
      · refine ⟨T₁, by simp [F_tors], ?_⟩
        rw [hc₁_T₁, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hp3', hu_sq_K]; dsimp; ring⟩
      · refine ⟨P₆, by simp [F_tors], ?_⟩
        rw [hc₁_P₆, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hp6, hu_sq_K]; dsimp; ring⟩
    obtain ⟨T, hTF, hT_c₁⟩ := hT_choice
    refine ⟨T, hTF, ?_⟩
    let s' := s - cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T
    have hs'_sel : s' ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ :=
      (cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁).sub_mem hs
        (cubicGlobalTwoKummerHom_mem_twoSelmer h₁₂ h₂₃ h₃₁ T)
    have hs'_c₁ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').1 = 0 := by
      dsimp [s']; rw [map_sub, Prod.fst_sub, hT_c₁, sub_self]
    suffices hs'_zero : s' = 0 by
      dsimp [s'] at hs'_zero; exact (sub_eq_zero.mp hs'_zero).symm
    apply (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).injective
    rw [map_zero]
    apply Prod.ext hs'_c₁
    change (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').2 = 0
    obtain ⟨d₂, hd₂, hd₂_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').2
    -- Prove `c₂(s') = 0`!
    let v₂ := inertHeightOneSpectrum K 2 h2
    let v₃ := inertHeightOneSpectrum K 3 h3
    obtain ⟨P₂, hP₂₁, hP₂₂⟩ :=
      exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s' hs'_sel v₂
    obtain ⟨P₃, hP₃₁, hP₃₂⟩ :=
      exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s' hs'_sel v₃
    have hP₂_c₁ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₂.adicCompletion K) P₂).1 = 0 := by
      rw [← hP₂₁, hs'_c₁, map_zero]
    have hP₃_c₁ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₃.adicCompletion K) P₃).1 = 0 := by
      rw [← hP₃₁, hs'_c₁, map_zero]
    have hP₃_c₂ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₃.adicCompletion K) P₃).2 = 0 :=
      inertThree_second_kummer_eq_zero_of_first_zero p 1 hp3 (by decide) h3 P₃ hP₃_c₁
    obtain ⟨B_R, C_R, hBC_ne, _, hBC_val1, hP₂_c₂⟩ :=
      inertTwo_second_kummer_sq_add_four_mul_of_first_zero p 1 hp3 (by decide) h2 P₂ hP₂_c₁
    have heven₂_all : ∀ v : HeightOneSpectrum (𝓞 K),
        (∀ t ∈ (∅ : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}),
          v ≠ inertHeightOneSpectrum K t.1 t.2) →
        ∃ k : ℤ, v.valuation K d₂ = WithZero.exp (2 * k) := by
      intro v _
      by_cases hv2_eq : v = v₂
      · subst hv2_eq
        have hm2 := hP₂₂
        rw [hd₂_eq, hP₂_c₂, mapFieldSquareClassHom_of] at hm2
        rw [← v₂.valuedAdicCompletion_eq_valuation' d₂]
        exact even_adic_val_of_fieldSquareClassOf_eq v₂
          ((_root_.map_ne_zero (algebraMap K (v₂.adicCompletion K))).mpr hd₂) hBC_ne hm2
          ⟨0, by rw [hBC_val1]; simp⟩
      · by_cases hv3_eq : v = v₃
        · subst hv3_eq
          have hm3 := hP₃₂
          rw [hd₂_eq, hP₃_c₂, mapFieldSquareClassHom_of] at hm3
          have h0_1 : (0 : FieldSquareClass (v₃.adicCompletion K)) =
              fieldSquareClassOf (v₃.adicCompletion K) one_ne_zero :=
            (fieldSquareClassOf_one _).symm
          rw [h0_1] at hm3
          rw [← v₃.valuedAdicCompletion_eq_valuation' d₂]
          exact even_adic_val_of_fieldSquareClassOf_eq v₃
            ((_root_.map_ne_zero (algebraMap K (v₃.adicCompletion K))).mpr hd₂) one_ne_zero hm3
            ⟨0, by simp⟩
        · obtain ⟨P_v, hPv₁, hPv₂⟩ :=
            exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer
              h₁₂ h₂₃ h₃₁ s' hs'_sel v
          have hm1 : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
              (fieldSquareClassOf K one_ne_zero) =
              (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).1 := by
            rw [fieldSquareClassOf_one, ← hs'_c₁]; exact hPv₁
          exact (cubicTwistKCurve_good_place_even_val h2 h3 one_pos v hv2_eq hv3_eq
            (by simp) P_v one_ne_zero hd₂ hm1 (by rwa [← hd₂_eq])).2
    obtain ⟨z₂, u₀_2, T_empty, hT_empty, hd₂_fac⟩ :=
      exists_unit_mul_inert_prod_of_even_valuation hh ∅ hd₂ heven₂_all
    have hT_eq_empty : T_empty = ∅ := Finset.subset_empty.mp hT_empty
    rw [hT_eq_empty, Finset.prod_empty, mul_one] at hd₂_fac
    obtain ⟨s_sign, u_norm1, hu₀_eq, hnorm_u1⟩ :=
      exists_norm_one_unit_mul_neg_pow_cyclicCubicField p hp3 u₀_2
    have hu₀_ne : algebraMap (𝓞 K) K (u₀_2 : 𝓞 K) ≠ 0 :=
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₀_2).ne_zero
    have hc₂_u₀ : fieldSquareClassOf K hd₂ = fieldSquareClassOf K hu₀_ne := by
      rw [fieldSquareClassOf_eq_iff]
      exact ⟨(z₂ : K), z₂.ne_zero, by rw [hd₂_fac]; ring⟩
    have hu₀_val1 : v₂.valuation K (algebraMap (𝓞 K) K (u₀_2 : 𝓞 K)) = 1 := by
      rw [v₂.valuation_of_algebraMap]
      have hle1 : v₂.intValuation (u₀_2 : 𝓞 K) ≤ 1 := v₂.intValuation_le_one _
      have hle2 : v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ≤ 1 := v₂.intValuation_le_one _
      have hmul : v₂.intValuation (u₀_2 : 𝓞 K) *
          v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      exact le_antisymm hle1 (by
        calc (1 : ℤᵐ⁰) = v₂.intValuation (u₀_2 : 𝓞 K) *
              v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := hmul.symm
          _ ≤ v₂.intValuation (u₀_2 : 𝓞 K) * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
          _ = v₂.intValuation (u₀_2 : 𝓞 K) := mul_one _)
    have hm2_u₀ : mapFieldSquareClassHom (algebraMap K (v₂.adicCompletion K))
        (fieldSquareClassOf K hu₀_ne) = fieldSquareClassOf (v₂.adicCompletion K) hBC_ne := by
      rw [← hc₂_u₀, ← hd₂_eq, hP₂₂, hP₂_c₂]
    obtain ⟨b_K, c_K, hu₀_mod4⟩ := inertTwo_global_eq_sq_add_four_mul_of_class_eq
      p hp3 h2 (u₀_2 : 𝓞 K) hu₀_val1 hBC_ne hBC_val1 hu₀_ne hm2_u₀
    have hnot3 := (norm_int_mod_four_eq_sq_of_eq_sq_add_four_mul hu₀_mod4).2
    have hneg_norm : Algebra.norm ℤ (-1 : 𝓞 K) = -1 := norm_int_neg_one_cyclicCubicField p hp3
    have hs_zero : (s_sign : ℕ) = 0 := by
      fin_cases s_sign
      · rfl
      · exfalso
        have hu₀_neg : (u₀_2 : 𝓞 K) = (-1 : 𝓞 K) * (u_norm1 : 𝓞 K) := by
          have := congrArg (fun u : (𝓞 K)ˣ ↦ (u : 𝓞 K)) hu₀_eq
          simpa using this
        have hnorm_m1 : Algebra.norm ℤ (u₀_2 : 𝓞 K) = -1 := by
          rw [hu₀_neg, map_mul, hneg_norm, hnorm_u1]; norm_num
        rw [hnorm_m1] at hnot3
        exact hnot3 rfl
    have hu₀_eq_u : u₀_2 = u_norm1 := by rw [hu₀_eq, hs_zero, pow_zero, one_mul]
    rw [hu₀_eq_u] at hu₀_mod4
    obtain ⟨w_sq, hw_sq⟩ :=
      unit_isSquare_of_four_dvd_sub_sq p hp3 hh u_norm1 ⟨b_K, c_K, hu₀_mod4⟩
    rw [hd₂_eq, hc₂_u₀, fieldSquareClassOf_eq_zero_iff]
    refine ⟨algebraMap (𝓞 K) K (w_sq : 𝓞 K), ?_⟩
    have := congrArg (fun u : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (u : 𝓞 K)) (hu₀_eq_u.trans hw_sq)
    simpa [sq] using this.symm
  obtain ⟨hrk0, hsha0⟩ :=
    rank_zero_and_subsingleton_shaPrimary_two_of_torsion_cover h₁₂ h₂₃ h₃₁ F_tors hF_tors hcover
  exact rank_zero_and_shaPrimary_of_eq (Classical.decEq K) d_orig hW_eq hrk0 hsha0

set_option linter.style.haveILetI false in
/-- **Section 2B (`x024Twist_rank_zero_and_shaTwo_of_odd_classNumber`)**:
When `2`, `3`, and `q` (`q ≠ p`, `q % 24 = 5` prime) are inert in `K_p = CyclicCubicField p`
(`p` prime, `p % 3 = 1`) and `¬ (2 ∣ NumberField.classNumber K_p)`,
`E_{p, q} = (x024Twist q).baseChange K_p` has rank `0`
(`∀ P : E_{p, q}.toAffine.Point, IsOfFinAddOrder P`) and
`Subsingleton (numberFieldShaPrimary E_{p, q} 2)`. -/
theorem x024Twist_rank_zero_and_shaTwo_of_odd_classNumber
    (p q : ℕ) [hp : Fact p.Prime] [_hq : Fact q.Prime] (hp3 : p % 3 = 1) (hq24 : q % 24 = 5)
    (h2 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 2)
    (h3 : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) 3)
    (hq_inert : letI : NeZero p := ⟨hp.out.ne_zero⟩
      IsInertPrimeInNumberField (CyclicCubicField p) q)
    (hh : letI : NeZero p := ⟨hp.out.ne_zero⟩
      ¬ (2 ∣ NumberField.classNumber (CyclicCubicField p))) :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    let E_pq := (x024Twist q).baseChange (CyclicCubicField p)
    (∀ P : E_pq.toAffine.Point, IsOfFinAddOrder P) ∧
    Subsingleton (numberFieldShaPrimary E_pq 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K := CyclicCubicField p
  let d_orig : DecidableEq K := inferInstance
  letI : DecidableEq K := Classical.decEq K
  have hTR := isTotallyReal_cyclicCubicField p hp3
  have hq_pos : 0 < q := by omega
  let W := cubicTwistKCurve K q
  have hW_eq : (x024Twist q).baseChange K = W := x024Twist_baseChange_eq_cubicTwistKCurve K q
  obtain ⟨h₁₂, h₂₃, h₃₁⟩ := cubicTwistKCurve_roots_distinct (K := K) hq_pos
  -- Build the 4 explicit 2-torsion points `{0, T₁, T₃, T₁ + T₃}` covering `[1], [3], [q], [3q]`.
  let T₁_base := cubicTorsionPt₁ (K := K) (F := K) two_ne_zero h₁₂ h₂₃ h₃₁
  let T₃_base := cubicTorsionPt₃ (K := K) (F := K) two_ne_zero h₁₂ h₂₃ h₃₁
  let T₁ : W.toAffine.Point := (fieldBaseChangePointEquiv W).symm T₁_base
  let T₃ : W.toAffine.Point := (fieldBaseChangePointEquiv W).symm T₃_base
  have hT₁_fin : IsOfFinAddOrder T₁ := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, ?_⟩
    apply (fieldBaseChangePointEquiv W).injective
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
    exact two_nsmul_cubicTorsion_zero _
  have hT₃_fin : IsOfFinAddOrder T₃ := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, ?_⟩
    apply (fieldBaseChangePointEquiv W).injective
    rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply]
    exact two_nsmul_cubicTorsion_zero _
  let F_tors : Finset W.toAffine.Point := {0, T₁, T₃, T₁ + T₃}
  have hF_tors : ∀ T ∈ F_tors, IsOfFinAddOrder T := by
    intro T hT
    simp only [F_tors, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, nsmul_zero 1⟩
    · exact hT₁_fin
    · exact hT₃_fin
    · exact hT₁_fin.add hT₃_fin
  have h3_ne : (3 : K) ≠ 0 := three_ne_zero' K
  have hq_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have h3q_ne : (3 : K) * (q : K) ≠ 0 := mul_ne_zero h3_ne hq_ne
  have hc₁_T₁ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T₁)).1 = fieldSquareClassOf K h3_ne := by
    rw [cubicGlobalCohomologyEquiv_globalKummerHom]
    dsimp [T₁]; rw [AddEquiv.apply_symm_apply]
    dsimp only [T₁_base, cubicTorsionPt₁, cubicClassicalKummer]
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    dsimp only; rw [fieldSquareClassOf_eq_iff]
    refine ⟨2 * (q : K), mul_ne_zero two_ne_zero hq_ne, ?_⟩
    change (-2 * (q : K) - (q : K)) * (-2 * (q : K) - 2 * (q : K)) = 3 * (2 * (q : K)) ^ 2
    ring
  have hc₁_T₃ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T₃)).1 = fieldSquareClassOf K hq_ne := by
    rw [cubicGlobalCohomologyEquiv_globalKummerHom]
    dsimp [T₃]; rw [AddEquiv.apply_symm_apply]
    dsimp only [T₃_base, cubicTorsionPt₃, cubicClassicalKummer]
    have he₃_ne_e₁ : algebraMap K K (2 * (q : K)) ≠ algebraMap K K (-2 * (q : K)) := h₃₁
    have he₃_ne_e₂ : algebraMap K K (2 * (q : K)) ≠ algebraMap K K (q : K) := h₂₃.symm
    rw [dite_eq_right_of_eq_false (eq_false he₃_ne_e₁),
      dite_eq_right_of_eq_false (eq_false he₃_ne_e₂)]
    dsimp only; rw [fieldSquareClassOf_eq_iff]
    refine ⟨2, two_ne_zero, ?_⟩
    change 2 * (q : K) - -2 * (q : K) = (q : K) * (2 : K) ^ 2
    ring
  have hc₁_T₁_T₃ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
      (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ (T₁ + T₃))).1 = fieldSquareClassOf K h3q_ne := by
    rw [map_add, map_add, Prod.fst_add, hc₁_T₁, hc₁_T₃, ← fieldSquareClassOf_mul]
  -- Show `F_tors` covers `cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁`!
  have hcover : ∀ s ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁,
      ∃ T ∈ F_tors, cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T = s := by
    intro s hs
    obtain ⟨d₁, hd₁, hd₁_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1
    obtain ⟨d₂_0, hd₂_0, hd₂_0_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2
    let v₂ := inertHeightOneSpectrum K 2 h2
    let v₃ := inertHeightOneSpectrum K 3 h3
    let v_q := inertHeightOneSpectrum K q hq_inert
    let S₃q : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ} := {⟨3, h3⟩, ⟨q, hq_inert⟩}
    have heven₁ : ∀ v : HeightOneSpectrum (𝓞 K),
        (∀ t ∈ S₃q, v ≠ inertHeightOneSpectrum K t.1 t.2) →
        ∃ k : ℤ, v.valuation K d₁ = WithZero.exp (2 * k) := by
      intro v hv_not
      obtain ⟨P_v, hPv₁, hPv₂⟩ :=
        exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs v
      by_cases hv2_eq : v = v₂
      · subst hv2_eq
        exact inertTwo_first_kummer_even_val_of_mod_eight_five p q hp3 (by omega) h2 P_v hd₁
          (by rwa [← hd₁_eq])
      · have hv3 : v ≠ v₃ := hv_not ⟨3, h3⟩ (by simp [S₃q])
        have hvq : v ≠ v_q := hv_not ⟨q, hq_inert⟩ (by simp [S₃q])
        have hvd1 : v.valuation K (q : K) = 1 :=
          valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hq_inert hvq
        exact (cubicTwistKCurve_good_place_even_val h2 h3 hq_pos v hv2_eq hv3
          hvd1 P_v hd₁ hd₂_0
          (by rwa [← hd₁_eq]) (by rwa [← hd₂_0_eq])).1
    obtain ⟨z₁, u₀_1, T_sub, hT_sub, hd₁_fac⟩ :=
      exists_unit_mul_inert_prod_of_even_valuation hh S₃q hd₁ heven₁
    have hu₀_1_pos : ∀ w : InfinitePlace K,
        0 < w.embedding_of_isReal (hTR.isReal w) (algebraMap (𝓞 K) K (u₀_1 : 𝓞 K)) := by
      intro w
      obtain ⟨P_w, hPw₁, _⟩ :=
        exists_infinitePlace_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s hs w
      have hd₁_pos : 0 < w.embedding_of_isReal (hTR.isReal w) d₁ :=
        cubicTwistKCurve_first_kummer_pos_real hq_pos w (hTR.isReal w) P_w hd₁
          (by rwa [← hd₁_eq])
      let emb := w.embedding_of_isReal (hTR.isReal w)
      have hfac_R := congrArg emb hd₁_fac
      rw [map_mul, map_mul, map_pow, map_prod] at hfac_R
      have hz_pos : 0 < (emb (z₁ : K)) ^ 2 :=
        sq_pos_of_ne_zero ((_root_.map_ne_zero emb).mpr z₁.ne_zero)
      have hprod_pos : 0 < ∏ t ∈ T_sub, emb (t.1 : K) :=
        Finset.prod_pos fun t _ ↦ by simp [Nat.cast_pos.mpr t.2.1.pos]
      rw [hfac_R] at hd₁_pos
      nlinarith [mul_pos hz_pos hprod_pos]
    obtain ⟨v_sq, hv_sq⟩ := totpos_unit_isSquare_cyclicCubicField p hp3 h2 h3 hh u₀_1 hu₀_1_pos
    have h3q_ne_sub : (⟨3, h3⟩ : {ℓ : ℕ // IsInertPrimeInNumberField K ℓ}) ≠ ⟨q, hq_inert⟩ := by
      intro h; have hEq : 3 = q := congrArg Subtype.val h; omega
    have hT_choice : ∃ T ∈ F_tors,
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
          (cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T)).1 =
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1 := by
      have hu_sq_K : algebraMap (𝓞 K) K (u₀_1 : 𝓞 K) =
          (algebraMap (𝓞 K) K (v_sq : 𝓞 K)) ^ 2 := by
        have := congrArg (fun u : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (u : 𝓞 K)) hv_sq
        simpa [sq] using this
      have hv_sq_ne : algebraMap (𝓞 K) K (v_sq : 𝓞 K) ≠ 0 :=
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom v_sq).ne_zero
      rcases prod_sub_pair_cases h3q_ne_sub (fun t ↦ (t.1 : K)) hT_sub with hp1 | hp3' | hpq | hp3q
      · refine ⟨0, by simp [F_tors], ?_⟩
        rw [map_zero, map_zero, Prod.fst_zero, hd₁_eq]
        symm
        rw [fieldSquareClassOf_eq_zero_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          by rw [hd₁_fac, hp1, hu_sq_K]; ring⟩
      · refine ⟨T₁, by simp [F_tors], ?_⟩
        rw [hc₁_T₁, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hp3', hu_sq_K]; dsimp; ring⟩
      · refine ⟨T₃, by simp [F_tors], ?_⟩
        rw [hc₁_T₃, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hpq, hu_sq_K]; dsimp; ring⟩
      · refine ⟨T₁ + T₃, by simp [F_tors], ?_⟩
        rw [hc₁_T₁_T₃, hd₁_eq]; symm; rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₁ : K) * algebraMap (𝓞 K) K (v_sq : 𝓞 K),
          mul_ne_zero z₁.ne_zero hv_sq_ne,
          by rw [hd₁_fac, hp3q, hu_sq_K]; dsimp; ring⟩
    obtain ⟨T, hTF, hT_c₁⟩ := hT_choice
    refine ⟨T, hTF, ?_⟩
    let s' := s - cubicGlobalTwoKummerHom h₁₂ h₂₃ h₃₁ T
    have hs'_sel : s' ∈ cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ :=
      (cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁).sub_mem hs
        (cubicGlobalTwoKummerHom_mem_twoSelmer h₁₂ h₂₃ h₃₁ T)
    have hs'_c₁ : (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').1 = 0 := by
      dsimp [s']; rw [map_sub, Prod.fst_sub, hT_c₁, sub_self]
    suffices hs'_zero : s' = 0 by
      dsimp [s'] at hs'_zero; exact (sub_eq_zero.mp hs'_zero).symm
    apply (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁).injective
    rw [map_zero]
    apply Prod.ext hs'_c₁
    change (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').2 = 0
    obtain ⟨d₂, hd₂, hd₂_eq⟩ :=
      exists_rep_of_fieldSquareClass (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s').2
    -- Prove `c₂(s') = 0`!
    obtain ⟨P₂, hP₂₁, hP₂₂⟩ :=
      exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s' hs'_sel v₂
    obtain ⟨P₃, hP₃₁, hP₃₂⟩ :=
      exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer h₁₂ h₂₃ h₃₁ s' hs'_sel v₃
    have hP₂_c₁ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₂.adicCompletion K) P₂).1 = 0 := by
      rw [← hP₂₁, hs'_c₁, map_zero]
    have hP₃_c₁ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₃.adicCompletion K) P₃).1 = 0 := by
      rw [← hP₃₁, hs'_c₁, map_zero]
    have hP₃_c₂ : (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v₃.adicCompletion K) P₃).2 = 0 :=
      inertThree_second_kummer_eq_zero_of_first_zero p q hp3 (by omega) h3 P₃ hP₃_c₁
    obtain ⟨B_R, C_R, hBC_ne, _, hBC_val1, hP₂_c₂⟩ :=
      inertTwo_second_kummer_sq_add_four_mul_of_first_zero p q hp3 (by omega) h2 P₂ hP₂_c₁
    let Sq : Finset {ℓ : ℕ // IsInertPrimeInNumberField K ℓ} := {⟨q, hq_inert⟩}
    have heven₂_outside_q : ∀ v : HeightOneSpectrum (𝓞 K),
        (∀ t ∈ Sq, v ≠ inertHeightOneSpectrum K t.1 t.2) →
        ∃ k : ℤ, v.valuation K d₂ = WithZero.exp (2 * k) := by
      intro v hv_not
      by_cases hv2_eq : v = v₂
      · subst hv2_eq
        have hm2 := hP₂₂
        rw [hd₂_eq, hP₂_c₂, mapFieldSquareClassHom_of] at hm2
        rw [← v₂.valuedAdicCompletion_eq_valuation' d₂]
        exact even_adic_val_of_fieldSquareClassOf_eq v₂
          ((_root_.map_ne_zero (algebraMap K (v₂.adicCompletion K))).mpr hd₂) hBC_ne hm2
          ⟨0, by rw [hBC_val1]; simp⟩
      · by_cases hv3_eq : v = v₃
        · subst hv3_eq
          have hm3 := hP₃₂
          rw [hd₂_eq, hP₃_c₂, mapFieldSquareClassHom_of] at hm3
          have h0_1 : (0 : FieldSquareClass (v₃.adicCompletion K)) =
              fieldSquareClassOf (v₃.adicCompletion K) one_ne_zero :=
            (fieldSquareClassOf_one _).symm
          rw [h0_1] at hm3
          rw [← v₃.valuedAdicCompletion_eq_valuation' d₂]
          exact even_adic_val_of_fieldSquareClassOf_eq v₃
            ((_root_.map_ne_zero (algebraMap K (v₃.adicCompletion K))).mpr hd₂) one_ne_zero hm3
            ⟨0, by simp⟩
        · have hvq_ne : v ≠ v_q := hv_not ⟨q, hq_inert⟩ (by simp [Sq])
          have hvd1 : v.valuation K (q : K) = 1 :=
            valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hq_inert hvq_ne
          obtain ⟨P_v, hPv₁, hPv₂⟩ :=
            exists_adicCompletion_point_of_mem_cubicNumberFieldTwoSelmer
              h₁₂ h₂₃ h₃₁ s' hs'_sel v
          have hm1 : mapFieldSquareClassHom (algebraMap K (v.adicCompletion K))
              (fieldSquareClassOf K one_ne_zero) =
              (cubicClassicalKummer h₁₂ h₂₃ h₃₁ (v.adicCompletion K) P_v).1 := by
            rw [fieldSquareClassOf_one, ← hs'_c₁]; exact hPv₁
          exact (cubicTwistKCurve_good_place_even_val h2 h3 hq_pos v hv2_eq hv3_eq
            hvd1 P_v one_ne_zero hd₂ hm1 (by rwa [← hd₂_eq])).2
    obtain ⟨z₂, u₀_2, T_q, hT_q, hd₂_fac⟩ :=
      exists_unit_mul_inert_prod_of_even_valuation hh Sq hd₂ heven₂_outside_q
    obtain ⟨s_sign, u_norm1, hu₀_eq, hnorm_u1⟩ :=
      exists_norm_one_unit_mul_neg_pow_cyclicCubicField p hp3 u₀_2
    have hu₀_val1 : v₂.valuation K (algebraMap (𝓞 K) K (u₀_2 : 𝓞 K)) = 1 := by
      rw [v₂.valuation_of_algebraMap]
      have hle1 : v₂.intValuation (u₀_2 : 𝓞 K) ≤ 1 := v₂.intValuation_le_one _
      have hle2 : v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ≤ 1 := v₂.intValuation_le_one _
      have hmul : v₂.intValuation (u₀_2 : 𝓞 K) *
          v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      exact le_antisymm hle1 (by
        calc (1 : ℤᵐ⁰) = v₂.intValuation (u₀_2 : 𝓞 K) *
              v₂.intValuation ((u₀_2⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := hmul.symm
          _ ≤ v₂.intValuation (u₀_2 : 𝓞 K) * 1 := mul_le_mul_of_nonneg_left hle2 zero_le
          _ = v₂.intValuation (u₀_2 : 𝓞 K) := mul_one _)
    have hneg_norm : Algebra.norm ℤ (-1 : 𝓞 K) = -1 := norm_int_neg_one_cyclicCubicField p hp3
    rcases prod_sub_singleton_cases
        (⟨q, hq_inert⟩ : {ℓ : ℕ // IsInertPrimeInNumberField K ℓ})
        (fun t ↦ (t.1 : K)) hT_q with hTq_1 | hTq_q
    · rw [hTq_1, mul_one] at hd₂_fac
      have hu₀_ne : algebraMap (𝓞 K) K (u₀_2 : 𝓞 K) ≠ 0 :=
        (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₀_2).ne_zero
      have hc₂_u₀ : fieldSquareClassOf K hd₂ = fieldSquareClassOf K hu₀_ne := by
        rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₂ : K), z₂.ne_zero, by rw [hd₂_fac]; ring⟩
      have hm2_u₀ : mapFieldSquareClassHom (algebraMap K (v₂.adicCompletion K))
          (fieldSquareClassOf K hu₀_ne) = fieldSquareClassOf (v₂.adicCompletion K) hBC_ne := by
        rw [← hc₂_u₀, ← hd₂_eq, hP₂₂, hP₂_c₂]
      obtain ⟨b_K, c_K, hu₀_mod4⟩ := inertTwo_global_eq_sq_add_four_mul_of_class_eq
        p hp3 h2 (u₀_2 : 𝓞 K) hu₀_val1 hBC_ne hBC_val1 hu₀_ne hm2_u₀
      have hnot3 := (norm_int_mod_four_eq_sq_of_eq_sq_add_four_mul hu₀_mod4).2
      have hs_zero : (s_sign : ℕ) = 0 := by
        fin_cases s_sign
        · rfl
        · exfalso
          have hu₀_neg : (u₀_2 : 𝓞 K) = (-1 : 𝓞 K) * (u_norm1 : 𝓞 K) := by
            have := congrArg (fun u : (𝓞 K)ˣ ↦ (u : 𝓞 K)) hu₀_eq; simpa using this
          have hnorm_m1 : Algebra.norm ℤ (u₀_2 : 𝓞 K) = -1 := by
            rw [hu₀_neg, map_mul, hneg_norm, hnorm_u1]; norm_num
          rw [hnorm_m1] at hnot3; exact hnot3 rfl
      have hu₀_eq_u : u₀_2 = u_norm1 := by rw [hu₀_eq, hs_zero, pow_zero, one_mul]
      rw [hu₀_eq_u] at hu₀_mod4
      obtain ⟨w_sq, hw_sq⟩ :=
        unit_isSquare_of_four_dvd_sub_sq p hp3 hh u_norm1 ⟨b_K, c_K, hu₀_mod4⟩
      rw [hd₂_eq, hc₂_u₀, fieldSquareClassOf_eq_zero_iff]
      refine ⟨algebraMap (𝓞 K) K (w_sq : 𝓞 K), ?_⟩
      have := congrArg (fun u : (𝓞 K)ˣ ↦ algebraMap (𝓞 K) K (u : 𝓞 K)) (hu₀_eq_u.trans hw_sq)
      simpa [sq] using this.symm
    · exfalso
      dsimp only at hTq_q
      rw [hTq_q] at hd₂_fac
      let a_K : 𝓞 K := (u₀_2 : 𝓞 K) * (q : 𝓞 K)
      have ha_coe : algebraMap (𝓞 K) K a_K =
          algebraMap (𝓞 K) K (u₀_2 : 𝓞 K) * (q : K) := by
        dsimp [a_K]; simp
      have ha_ne : algebraMap (𝓞 K) K a_K ≠ 0 := by
        rw [ha_coe]
        exact mul_ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom u₀_2).ne_zero hq_ne
      have hc₂_a : fieldSquareClassOf K hd₂ = fieldSquareClassOf K ha_ne := by
        rw [fieldSquareClassOf_eq_iff]
        exact ⟨(z₂ : K), z₂.ne_zero, by rw [hd₂_fac, ha_coe]; ring⟩
      have hv2_ne_vq : v₂ ≠ v_q := by
        intro hEq
        have h1 : (FinPlace.resPrime v₂ : ℕ) = 2 := resPrime_inertHeightOneSpectrum 2 h2
        have h2' : (FinPlace.resPrime v_q : ℕ) = q := resPrime_inertHeightOneSpectrum q hq_inert
        rw [hEq] at h1
        have : 2 = q := h1.symm.trans h2'
        omega
      have ha_val1 : v₂.valuation K (algebraMap (𝓞 K) K a_K) = 1 := by
        rw [ha_coe, Valuation.map_mul, hu₀_val1,
          valuation_natCast_eq_one_of_ne_inertHeightOneSpectrum hq_inert hv2_ne_vq, mul_one]
      have hm2_a : mapFieldSquareClassHom (algebraMap K (v₂.adicCompletion K))
          (fieldSquareClassOf K ha_ne) = fieldSquareClassOf (v₂.adicCompletion K) hBC_ne := by
        rw [← hc₂_a, ← hd₂_eq, hP₂₂, hP₂_c₂]
      obtain ⟨b_K, c_K, ha_mod4⟩ := inertTwo_global_eq_sq_add_four_mul_of_class_eq
        p hp3 h2 a_K ha_val1 hBC_ne hBC_val1 ha_ne hm2_a
      have hnot3 := (norm_int_mod_four_eq_sq_of_eq_sq_add_four_mul ha_mod4).2
      have hnorm_q : Algebra.norm ℤ (q : 𝓞 K) = (q : ℤ) ^ 3 :=
        norm_int_natCast_cyclicCubicField p hp3 q
      have hq_zmod4 : (((q : ℤ) ^ 3 : ℤ) : ZMod 4) = 1 := by
        have hq1 : ((q : ℤ) : ZMod 4) = 1 := by
          have hq_nat : (q : ZMod 4) = 1 := by
            have hnat : q = 1 + (q / 4 + q / 4 + q / 4 + q / 4) := by omega
            have hc := congrArg (fun n : ℕ ↦ (n : ZMod 4)) hnat
            simp only [Nat.cast_add, Nat.cast_one] at hc
            have h40 : (4 : ZMod 4) = 0 := rfl
            have hsum4 : ((q / 4 : ℕ) : ZMod 4) + ((q / 4 : ℕ) : ZMod 4) +
                ((q / 4 : ℕ) : ZMod 4) + ((q / 4 : ℕ) : ZMod 4) =
                (4 : ZMod 4) * ((q / 4 : ℕ) : ZMod 4) := by ring
            rw [hc, hsum4, h40, zero_mul, add_zero]
          simpa using hq_nat
        rw [Int.cast_pow, hq1, one_pow]
      have hs_zero : (s_sign : ℕ) = 0 := by
        fin_cases s_sign
        · rfl
        · exfalso
          have hu₀_neg : (u₀_2 : 𝓞 K) = (-1 : 𝓞 K) * (u_norm1 : 𝓞 K) := by
            have := congrArg (fun u : (𝓞 K)ˣ ↦ (u : 𝓞 K)) hu₀_eq; simpa using this
          have hnorm_a : ((Algebra.norm ℤ a_K : ℤ) : ZMod 4) = 3 := by
            dsimp [a_K]
            rw [map_mul, hu₀_neg, map_mul, hneg_norm, hnorm_u1, mul_one, hnorm_q,
              Int.cast_mul, hq_zmod4]
            rfl
          exact hnot3 hnorm_a
      have hu₀_eq_u : u₀_2 = u_norm1 := by rw [hu₀_eq, hs_zero, pow_zero, one_mul]
      have hm3_a : mapFieldSquareClassHom (algebraMap K (v₃.adicCompletion K))
          (fieldSquareClassOf K ha_ne) = 0 := by
        rw [← hc₂_a, ← hd₂_eq, hP₃₂, hP₃_c₂]
      rw [mapFieldSquareClassHom_of, fieldSquareClassOf_eq_zero_iff] at hm3_a
      obtain ⟨r_a, hr_a⟩ := hm3_a
      obtain ⟨r_u, hr_u⟩ :=
        isSquare_adicCompletion_of_norm_eq_one_and_odd_inert p hp3 (by decide : 3 ≠ 2) h3
          u_norm1 hnorm_u1
      have hr_u_ne : r_u ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hr_u
        exact ((_root_.map_ne_zero (algebraMap K (v₃.adicCompletion K))).mpr
          (Units.map (algebraMap (𝓞 K) K).toMonoidHom u_norm1).ne_zero) hr_u
      have hq_sq : (r_a / r_u) ^ 2 = ((q : ℤ) : v₃.adicCompletion K) := by
        rw [div_pow, hr_a, sq, ← hr_u, ha_coe, hu₀_eq_u, map_mul, map_natCast]
        have hu_K3_ne : algebraMap K (v₃.adicCompletion K)
            (algebraMap (𝓞 K) K (u_norm1 : 𝓞 K)) ≠ 0 := by
          rw [hr_u]; exact mul_ne_zero hr_u_ne hr_u_ne
        rw [mul_comm _ (q : v₃.adicCompletion K), mul_div_cancel_right₀ _ hu_K3_ne]
        simp
      exact inertThree_not_isSquare_int_mod_three_two p hp3 h3 (q : ℤ) (by omega)
        ⟨r_a / r_u, hq_sq⟩
  obtain ⟨hrk0, hsha0⟩ :=
    rank_zero_and_subsingleton_shaPrimary_two_of_torsion_cover h₁₂ h₂₃ h₃₁ F_tors hF_tors hcover
  exact rank_zero_and_shaPrimary_of_eq (Classical.decEq K) d_orig hW_eq hrk0 hsha0

end OddClassNumberImpliesRankZeroAndShaTwoZero

end TruthMines.CyclicCubicTwoPartBsd

end
