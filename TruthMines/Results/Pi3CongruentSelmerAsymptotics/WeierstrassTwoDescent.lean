module

public import TruthMines.Results.Pi3CongruentSelmerAsymptotics.Statement
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Universal Complete Two-Descent on `(π/3)`-Congruent Weierstrass Curves

For any field `K` and integer `m` with `(6 : K) * (m : K) ≠ 0`, this module studies the genuine
Weierstrass curve

  `E_{m, π/3} : y² = x³ + 2 m x² - 3 m² x = x (x + 3 m) (x - m)`

(`pi3CongruentCurve K m : WeierstrassCurve K`):

1. Nonsingularity (`Δ = 2304 m⁶ ≠ 0`) and exact 4-element `2`-torsion subgroup
   `{0, (0, 0), (-3 m, 0), (m, 0)}`.
2. Complete `2`-descent Kummer group homomorphism
   `pi3KummerHom : E_{m, π/3}(K) →+ Additive (FieldSquareClass K × FieldSquareClass K)`
   sending `(x, y) ↦ ([x + 3 m], [x - m])`, `(0, 0) ↦ ([3 m], [-m])`,
   `(-3 m, 0) ↦ ([3], [-m])`, `(m, 0) ↦ ([m], [1])`.
3. Exact kernel theorem `ker (pi3KummerHom) = 2 E_{m, π/3}(K)` over every field `K` with
   `(6 : K) * (m : K) ≠ 0` via the universal halving formula
   `(x_R, y_R) = ((a + b)(a + c), (a + b)(a + c)(b + c))`.
4. Finite-field Kummer surjectivity over `ZMod ℓ` for every prime `ℓ` with `(6 : ZMod ℓ) * (m : ZMod ℓ) ≠ 0`
   via finite abelian group cardinality cancellation (`#im(δ) = #E[2] = 4 = #(Kˣ/(Kˣ)²)²`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.Pi3CongruentSelmerAsymptotics

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Classical

@[simp] theorem pi3CongruentCurve_a₁ (K : Type*) [Field K] (m : ℤ) :
    (pi3CongruentCurve K m).a₁ = 0 := rfl
@[simp] theorem pi3CongruentCurve_a₂ (K : Type*) [Field K] (m : ℤ) :
    (pi3CongruentCurve K m).a₂ = 2 * (m : K) := rfl
@[simp] theorem pi3CongruentCurve_a₃ (K : Type*) [Field K] (m : ℤ) :
    (pi3CongruentCurve K m).a₃ = 0 := rfl
@[simp] theorem pi3CongruentCurve_a₄ (K : Type*) [Field K] (m : ℤ) :
    (pi3CongruentCurve K m).a₄ = -3 * (m : K) ^ 2 := rfl
@[simp] theorem pi3CongruentCurve_a₆ (K : Type*) [Field K] (m : ℤ) :
    (pi3CongruentCurve K m).a₆ = 0 := rfl

theorem pi3CongruentCurveIsElliptic {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) : (pi3CongruentCurve K m).IsElliptic :=
  ⟨Units.mk0 (pi3CongruentCurve K m).Δ (pi3CongruentCurve_delta_ne_zero hm6), rfl⟩

theorem fieldSquareClassOf_eq_one_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    fieldSquareClassOf a ha = 1 ↔ ∃ r : K, r ≠ 0 ∧ r ^ 2 = a := by
  unfold fieldSquareClassOf
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨(v : K), Units.ne_zero v, ?_⟩
    simpa using congrArg Units.val hv
  · rintro ⟨r, hr, hsq⟩
    refine ⟨Units.mk0 r hr, ?_⟩
    ext
    simpa using hsq

@[simp] theorem fieldSquareClassMap_of {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {a : K} (ha : a ≠ 0) :
    fieldSquareClassMap f (fieldSquareClassOf a ha) =
      fieldSquareClassOf (f a) ((map_ne_zero f).mpr ha) := by
  unfold fieldSquareClassMap fieldSquareClassOf
  erw [QuotientGroup.map_mk]
  congr 1
  ext
  rfl

/-! ## Section 1: Weierstrass Curve Model, Discriminant, and Two-Torsion Subgroup -/


/-- The finite set of four `K`-rational `2`-torsion points on `E_{m, π/3}(K)`. -/
noncomputable def pi3TwoTorsionFinset {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) : Finset (pi3CongruentCurve K m).toAffine.Point :=
  {0, pi3OriginTorsion hm6, pi3NegThreeTorsion hm6, pi3PosOneTorsion hm6}

theorem mem_pi3TwoTorsionFinset_iff {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (P : (pi3CongruentCurve K m).toAffine.Point) :
    P ∈ pi3TwoTorsionFinset hm6 ↔ IsPi3TwoTorsion P := by
  simp only [pi3TwoTorsionFinset, Finset.mem_insert, Finset.mem_singleton,
    isPi3TwoTorsion_iff hm6]

theorem card_pi3TwoTorsionFinset {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    (pi3TwoTorsionFinset hm6).card = 4 := by
  classical
  have h3 := three_ne_zero_of_six_mul_ne_zero hm6
  have h4 := four_ne_zero_of_six_mul_ne_zero hm6
  have hm := cast_ne_zero_of_six_mul_ne_zero hm6
  have hne_on : pi3OriginTorsion hm6 ≠ pi3NegThreeTorsion hm6 := by
    intro h; injection h with hx _
    exact mul_ne_zero (neg_ne_zero.mpr h3) hm hx.symm
  have hne_op : pi3OriginTorsion hm6 ≠ pi3PosOneTorsion hm6 := by
    intro h; injection h with hx _
    exact hm hx.symm
  have hne_np : pi3NegThreeTorsion hm6 ≠ pi3PosOneTorsion hm6 := by
    intro h; injection h with hx _
    have : (4 : K) * (m : K) = 0 := by linear_combination -hx
    exact mul_ne_zero h4 hm this
  unfold pi3TwoTorsionFinset
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne_np]
  · simp [hne_on, hne_op]
  · simp [pi3OriginTorsion, pi3NegThreeTorsion, pi3PosOneTorsion, mkPi3Point]

/-! ## Section 2: Multiplicative Square Classes and Complete Two-Descent Kummer Homomorphism -/


theorem pi3KummerHom_double_eq_zero {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (R : (pi3CongruentCurve K m).toAffine.Point) :
    pi3KummerHom hm6 (R + R) = 0 := by
  rw [map_add]
  change Additive.ofMul ((pi3KummerFirst hm6 R * pi3KummerFirst hm6 R,
    pi3KummerSecond R * pi3KummerSecond R)) = Additive.ofMul (1, 1)
  rw [fieldSquareClass_mul_self, fieldSquareClass_mul_self]

/-! ## Section 3: Universal Halving Theorem `ker (pi3KummerHom) = 2 E_{m, π/3}(K)` -/

private theorem exists_double_of_root_triple {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) {x y a b c : K}
    (hns : (pi3CongruentCurve K m).toAffine.Nonsingular x y)
    (ha : a ^ 2 = x) (hb : b ^ 2 = x + 3 * (m : K)) (hc : c ^ 2 = x - (m : K))
    (habc : a * b * c = y) :
    ∃ R : (pi3CongruentCurve K m).toAffine.Point, R + R = Point.some x y hns := by
  have h2 := two_ne_zero_of_six_mul_ne_zero hm6
  have h3 := three_ne_zero_of_six_mul_ne_zero hm6
  have h4 := four_ne_zero_of_six_mul_ne_zero hm6
  have hm := cast_ne_zero_of_six_mul_ne_zero hm6
  let xR : K := (a + b) * (a + c)
  let yR : K := (a + b) * (a + c) * (b + c)
  have hba : b ^ 2 = a ^ 2 + 3 * (m : K) := by linear_combination hb - ha
  have hca : c ^ 2 = a ^ 2 - (m : K) := by linear_combination hc - ha
  have heqR : yR ^ 2 = xR * (xR + 3 * (m : K)) * (xR - (m : K)) := by
    dsimp only [xR, yR]
    have hp : (a + b) * (a + c) + 3 * (m : K) = (a + b) * (b + c) := by
      linear_combination -hba
    have hq : (a + b) * (a + c) - (m : K) = (a + c) * (b + c) := by
      linear_combination -hca
    rw [hp, hq]
    ring
  have hyR_ne : yR ≠ 0 := by
    have hab_ne : a + b ≠ 0 := by
      intro h0
      have : (3 : K) * (m : K) = 0 := by linear_combination -hba + (b - a) * h0
      exact mul_ne_zero h3 hm this
    have hac_ne : a + c ≠ 0 := by
      intro h0
      have : (m : K) = 0 := by linear_combination hca - (c - a) * h0
      exact hm this
    have hbc_ne : b + c ≠ 0 := by
      intro h0
      have : (4 : K) * (m : K) = 0 := by linear_combination hca - hba - (c - b) * h0
      exact mul_ne_zero h4 hm this
    exact mul_ne_zero (mul_ne_zero hab_ne hac_ne) hbc_ne
  have hnsR : (pi3CongruentCurve K m).toAffine.Nonsingular xR yR :=
    (pi3CongruentCurve_nonsingular_iff hm6 xR yR).mpr heqR
  refine ⟨Point.some xR yR hnsR, ?_⟩
  have hyR_neg : yR ≠ (pi3CongruentCurve K m).toAffine.negY xR yR := by
    rw [pi3CongruentCurve_negY]
    intro h
    have : (2 : K) * yR = 0 := by linear_combination h
    exact hyR_ne ((mul_eq_zero.mp this).resolve_left h2)
  rw [Point.add_self_of_Y_ne (h₁ := hnsR) hyR_neg]
  have hslope : (pi3CongruentCurve K m).toAffine.slope xR xR yR yR = a + b + c := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyR_neg]
    simp only [pi3CongruentCurve_a₁, pi3CongruentCurve_a₂, pi3CongruentCurve_a₄,
      pi3CongruentCurve_negY, zero_mul, sub_zero]
    have hnum : 3 * xR ^ 2 + 2 * (2 * (m : K)) * xR + -3 * (m : K) ^ 2 =
        2 * yR * (a + b + c) := by
      dsimp only [xR, yR]
      linear_combination -(a + c) * (a + 2 * b + c) * hba -
        (2 * a ^ 2 + 2 * a * b + 2 * a * c + 2 * b * c + 3 * (m : K)) * hca
    have hden : yR - -yR = (2 : K) * yR := by ring
    rw [hnum, hden]
    exact mul_div_cancel_left₀ (a + b + c) (mul_ne_zero h2 hyR_ne)
  have haddX : (pi3CongruentCurve K m).toAffine.addX xR xR
      ((pi3CongruentCurve K m).toAffine.slope xR xR yR yR) = x := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addX, pi3CongruentCurve_a₁, pi3CongruentCurve_a₂]
    dsimp only [xR]
    linear_combination hba + hca + ha
  have haddY : (pi3CongruentCurve K m).toAffine.addY xR xR yR
      ((pi3CongruentCurve K m).toAffine.slope xR xR yR yR) = y := by
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      pi3CongruentCurve_negY]
    rw [haddX, hslope, ← ha, ← habc]
    dsimp only [xR, yR]
    ring
  simp only [Point.some.injEq]
  exact ⟨haddX, haddY⟩

/-- **Universal Halving Theorem**: over any field `K` with `(6 : K) * (m : K) ≠ 0`, every point in
the kernel of `pi3KummerHom` is an exact double `R + R = P` in `E_{m, π/3}(K)`. -/
theorem exists_double_of_pi3KummerHom_eq_zero {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (P : (pi3CongruentCurve K m).toAffine.Point)
    (hk : pi3KummerHom hm6 P = 0) :
    ∃ R : (pi3CongruentCurve K m).toAffine.Point, R + R = P := by
  have h2 := two_ne_zero_of_six_mul_ne_zero hm6
  have h3 := three_ne_zero_of_six_mul_ne_zero hm6
  have h4 := four_ne_zero_of_six_mul_ne_zero hm6
  have hm := cast_ne_zero_of_six_mul_ne_zero hm6
  have hk_pair : (pi3KummerFirst hm6 P, pi3KummerSecond P) = (1, 1) :=
    Additive.toMul.injective hk
  have hk₁ : pi3KummerFirst hm6 P = 1 := congrArg Prod.fst hk_pair
  have hk₂ : pi3KummerSecond P = 1 := congrArg Prod.snd hk_pair
  rcases P with _ | ⟨x, y, hns⟩
  · exact ⟨0, zero_add 0⟩
  · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
    by_cases hx1 : x + 3 * (m : K) = 0
    · have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [hx1, mul_zero, zero_mul] at heq; exact heq)
      have hxm : x - (m : K) ≠ 0 := by
        intro h0
        have : (4 : K) * (m : K) = 0 := by linear_combination hx1 - h0
        exact mul_ne_zero h4 hm this
      have hk1' : fieldSquareClassOf 3 h3 = 1 := by
        classical
        simpa [pi3KummerFirst, hx1] using hk₁
      rw [pi3KummerSecond_some_of_ne hns hxm] at hk₂
      rcases (fieldSquareClassOf_eq_one_iff h3).mp hk1' with ⟨s, _, hs⟩
      rcases (fieldSquareClassOf_eq_one_iff hxm).mp hk₂ with ⟨c, _, hc⟩
      let a : K := s * (c / 2)
      refine exists_double_of_root_triple hm6 hns (a := a) (b := 0) (c := c) ?_ ?_ hc ?_
      · dsimp only [a]
        field_simp [h2]
        have h1 : s ^ 2 * c ^ 2 = 3 * (x - (m : K)) := by rw [hs, hc]
        linear_combination h1 - hx1
      · linear_combination -hx1
      · simp [hy0]
    · by_cases hx2 : x - (m : K) = 0
      · have hy0 : y = 0 := sq_eq_zero_iff.mp (by rw [hx2, mul_zero] at heq; exact heq)
        rw [pi3KummerFirst_some_of_ne hm6 hns hx1] at hk₁
        rcases (fieldSquareClassOf_eq_one_iff hx1).mp hk₁ with ⟨b, _, hb⟩
        let a : K := b / 2
        refine exists_double_of_root_triple hm6 hns (a := a) (b := b) (c := 0) ?_ hb ?_ ?_
        · dsimp only [a]
          field_simp [h2]
          linear_combination hb - 3 * hx2
        · linear_combination -hx2
        · simp [hy0]
      · rw [pi3KummerFirst_some_of_ne hm6 hns hx1] at hk₁
        rw [pi3KummerSecond_some_of_ne hns hx2] at hk₂
        rcases (fieldSquareClassOf_eq_one_iff hx1).mp hk₁ with ⟨b, hb_ne, hb⟩
        rcases (fieldSquareClassOf_eq_one_iff hx2).mp hk₂ with ⟨c, hc_ne, hc⟩
        have hbc_ne : b * c ≠ 0 := mul_ne_zero hb_ne hc_ne
        let a : K := y / (b * c)
        refine exists_double_of_root_triple hm6 hns (a := a) (b := b) (c := c) ?_ hb hc ?_
        · have hmul : (b * c) ^ 2 * a ^ 2 = (b * c) ^ 2 * x := by
            have hdiv : b * c * a = y := by dsimp only [a]; field_simp [hbc_ne]
            calc
              (b * c) ^ 2 * a ^ 2 = (b * c * a) ^ 2 := by ring
              _ = y ^ 2 := by rw [hdiv]
              _ = x * (x + 3 * (m : K)) * (x - (m : K)) := heq
              _ = x * b ^ 2 * c ^ 2 := by rw [hb, hc]
              _ = (b * c) ^ 2 * x := by ring
          exact mul_left_cancel₀ (pow_ne_zero 2 hbc_ne) hmul
        · dsimp only [a]
          field_simp [hbc_ne]

/-- Exact kernel characterization: `pi3KummerHom hm6 P = 0` iff `P ∈ 2 E_{m, π/3}(K)`. -/
theorem ker_pi3KummerHom_eq_double_range {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (P : (pi3CongruentCurve K m).toAffine.Point) :
    pi3KummerHom hm6 P = 0 ↔
      ∃ R : (pi3CongruentCurve K m).toAffine.Point, R + R = P :=
  ⟨exists_double_of_pi3KummerHom_eq_zero hm6 P,
   fun ⟨R, hR⟩ ↦ hR ▸ pi3KummerHom_double_eq_zero hm6 R⟩

/-! ## Section 4: Finite-Field Kummer Surjectivity Over `ZMod ℓ` (`ℓ ∤ 6 m`) -/

/-- For any finite field `F`, `(pi3CongruentCurve F m).toAffine.Point` is finite. -/
instance instFinitePi3Point {F : Type*} [Field F] [Finite F] (m : ℤ) :
    Finite (pi3CongruentCurve F m).toAffine.Point := by
  let toOpt : (pi3CongruentCurve F m).toAffine.Point → Option (F × F)
    | 0 => none
    | .some x y _ => some (x, y)
  have hinj : Function.Injective toOpt := by
    intro P Q h
    rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [toOpt] at h
    · simp [toOpt] at h
    · simp only [toOpt, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  exact Finite.of_injective toOpt hinj

/-- Over any finite field `F` of characteristic `≠ 2`, `FieldSquareClass F` has cardinality `2`. -/
theorem natCard_fieldSquareClass_of_finite {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) : Nat.card (FieldSquareClass F) = 2 := by
  let sqHom : Fˣ →* Fˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := one_pow 2
      map_mul' := fun u v ↦ mul_pow u v 2 }
  have hrange : sqHom.range = fieldSquareSubgroup F := by
    ext u
    simp [sqHom, fieldSquareSubgroup]
  have hker_card : Nat.card sqHom.ker = 2 := by
    let _ := Fintype.ofFinite Fˣ
    have hne : (1 : Fˣ) ≠ (-1 : Fˣ) := by
      intro h
      have hv := congrArg Units.val h
      have : (2 : F) = 0 := by
        change (1 : F) = -1 at hv
        linear_combination hv
      exact h2 this
    have hker_set : (sqHom.ker : Set Fˣ) = ({1, -1} : Finset Fˣ) := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · intro hu
        have hval : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      · rintro (rfl | rfl) <;> ext <;> simp
    have hcard_eq : Nat.card sqHom.ker = Nat.card (({1, -1} : Finset Fˣ) : Set Fˣ) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hker_set x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  have h1 := Subgroup.card_mul_index (fieldSquareSubgroup F)
  unfold Subgroup.index at h1
  have h2_iso : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card Fˣ := by
    have heq := Subgroup.card_mul_index sqHom.ker
    unfold Subgroup.index at heq
    have hq : Nat.card (Fˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [hrange, hker_card] at h2_iso
  have hpos : 0 < Nat.card (fieldSquareSubgroup F) := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2_iso.symm)

/-- **Finite-Field Complete `2`-Descent Surjectivity**: over any finite field `F` with
`(6 : F) * (m : F) ≠ 0` (in particular `F = ZMod ℓ` for every prime `ℓ ∤ 6 m`), `pi3KummerHom hm6`
is surjective onto `Additive (FieldSquareClass F × FieldSquareClass F)`. -/
theorem pi3KummerHom_surjective_of_finite {F : Type*} [Field F] [Finite F] {m : ℤ}
    (hm6 : (6 : F) * (m : F) ≠ 0) :
    Function.Surjective (pi3KummerHom hm6) := by
  classical
  let G := (pi3CongruentCurve F m).toAffine.Point
  let H := Additive (FieldSquareClass F × FieldSquareClass F)
  let dbl : G →+ G :=
    { toFun := fun P ↦ P + P
      map_zero' := zero_add 0
      map_add' := fun P Q ↦ by abel }
  have hker_dbl : Nat.card dbl.ker = 4 := by
    have hset : (dbl.ker : Set G) = (pi3TwoTorsionFinset hm6 : Set G) := by
      ext P
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker,
        mem_pi3TwoTorsionFinset_iff hm6, IsPi3TwoTorsion, dbl, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hcard_eq : Nat.card dbl.ker = Nat.card (pi3TwoTorsionFinset hm6 : Set G) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hset x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_pi3TwoTorsionFinset hm6]
  have hker_eq : (pi3KummerHom hm6).ker = dbl.range := by
    ext P
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, dbl, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ker_pi3KummerHom_eq_double_range hm6]
    rfl
  have hdbl_card : Nat.card dbl.range * Nat.card dbl.ker = Nat.card G := by
    have heq := AddSubgroup.card_mul_index dbl.ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (G ⧸ dbl.ker) = Nat.card dbl.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange dbl).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  have hkum_card : Nat.card (pi3KummerHom hm6).range * Nat.card (pi3KummerHom hm6).ker =
      Nat.card G := by
    have heq := AddSubgroup.card_mul_index (pi3KummerHom hm6).ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (G ⧸ (pi3KummerHom hm6).ker) = Nat.card (pi3KummerHom hm6).range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (pi3KummerHom hm6)).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [hker_eq] at hkum_card
  rw [hker_dbl] at hdbl_card
  have hpos_dbl : 0 < Nat.card dbl.range := Nat.card_pos
  have hrange_card : Nat.card (pi3KummerHom hm6).range = 4 := by
    have : Nat.card dbl.range * Nat.card (pi3KummerHom hm6).range = Nat.card dbl.range * 4 := by
      calc
        Nat.card dbl.range * Nat.card (pi3KummerHom hm6).range
          = Nat.card (pi3KummerHom hm6).range * Nat.card dbl.range := mul_comm _ _
        _ = Nat.card G := hkum_card
        _ = Nat.card dbl.range * 4 := by rw [← hdbl_card, mul_comm]
    exact Nat.eq_of_mul_eq_mul_left hpos_dbl this
  have hH_card : Nat.card H = 4 := by
    have h2 := two_ne_zero_of_six_mul_ne_zero hm6
    have hc : Nat.card (FieldSquareClass F) = 2 := natCard_fieldSquareClass_of_finite h2
    have hprod : Nat.card H = Nat.card (FieldSquareClass F × FieldSquareClass F) :=
      Nat.card_congr Additive.toMul
    rw [hprod, Nat.card_prod, hc]
  have htop : (pi3KummerHom hm6).range = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (hrange_card.trans hH_card.symm)
  intro c
  have hc : c ∈ (pi3KummerHom hm6).range := by rw [htop]; trivial
  exact hc

end TruthMines.Results.Pi3CongruentSelmerAsymptotics
