module

public import TruthMines.Results.BirchSwinnertonDyer.TwoIsogenyFiniteHaarAndLocalDuality

/-!
# Cassels' Universal `2`-Isogeny Local Norm-Orthogonality Over Arbitrary Fields (`char ≠ 2`) and All Number-Field Completions

Formalizes Cassels' local Kummer isotropy / norm-orthogonality law
(`J. W. S. Cassels, Arithmetic on Curves of Genus 1 (VIII), J. Reine Angew. Math. 217 (1965),
Lemma 3.1`; `Milne, Arithmetic Duality Theorems, Ch. I, §7, Lemma I.7.1(a)`) without any
characteristic-`2` residue restriction:

1. **Hilbert Conic Norm-Orthogonality on Square-Class Quotients (`UnitsHilbertOrthogonal`,
   `ClassHilbertOrthogonal`)**:
   - Defines `UnitsHilbertOrthogonal u w ↔ ∃ r s : K, u * r² + w * s² = 1` on `Kˣ`, proves symmetry,
     reflexivity on `1`, and square-class invariance `(u t², w) ↔ (u, w)`, and descends the pairing
     predicate to `ClassHilbertOrthogonal` on `Additive (SingleFold.Descent.Classes K)`.
   - Proves over every field `K` with `(2 : K) ≠ 0` the equivalence with quadratic normability:
     `UnitsHilbertOrthogonal u w ↔ (∃ t : K, t² = u) ∨ (∃ α β : K, α² - u * β² = w)`.
2. **Denominator-Free Brahmagupta–Cassels Universal `2`-Isogeny Orthogonality
   (`classHilbertOrthogonal_dualTwoIsogenyKummer_twoIsogenyKummer`)**:
   - Identifies `dualTwoIsogenyKummerHom h2 hb hdisc P = Additive.ofMul (twoIsogenySelfKummerFun P)`
     for all `P ∈ E_{a, b}(K)`.
   - Proves via the denominator-free Brahmagupta–Cassels polynomial identity
     `x² (Y² - x (2 X)²) = X (A₁² - x B₁²)` (`A₁ = x (X - a - 2 x)`, `B₁ = 2 y`) and
     `(x (Y A₁ + 2 x X B₁))² - x (x (Y B₁ + 2 X A₁))² = X (A₁² - x B₁²)²` that **every**
     `c ∈ im(δ_{φ̂, K})` and **every** `d ∈ im(δ_{φ, K})` satisfy `ClassHilbertOrthogonal c d` over
     *every* field `K` of characteristic `≠ 2` — and hence at **100% of completions `v.Completion`
     (`v : Place F`)** (real, complex, odd finite, and ramified dyadic finite) of any algebraic
     number field `F`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.BirchSwinnertonDyer

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.SingleFold
open TruthMines.Core.NumberTheory.EllipticArithmetic
open scoped Classical

/-! ## 1. Hilbert Conic Norm-Orthogonality on `Kˣ` and `Additive (Descent.Classes K)` -/

section HilbertConicOrthogonality

/-- Hilbert conic norm-orthogonality on units `u, w ∈ Kˣ`: the projective conic
`u X² + w Y² = Z²` has a `K`-rational point with `Z ≠ 0` (i.e. `∃ r s : K, u r² + w s² = 1`). -/
def UnitsHilbertOrthogonal {K : Type*} [Field K] (u w : Kˣ) : Prop :=
  ∃ r s : K, (u : K) * r ^ 2 + (w : K) * s ^ 2 = 1

theorem unitsHilbertOrthogonal_symm {K : Type*} [Field K] {u w : Kˣ}
    (h : UnitsHilbertOrthogonal u w) : UnitsHilbertOrthogonal w u := by
  obtain ⟨r, s, hrs⟩ := h
  exact ⟨s, r, by linear_combination hrs⟩

theorem unitsHilbertOrthogonal_comm {K : Type*} [Field K] (u w : Kˣ) :
    UnitsHilbertOrthogonal u w ↔ UnitsHilbertOrthogonal w u :=
  ⟨unitsHilbertOrthogonal_symm, unitsHilbertOrthogonal_symm⟩

@[simp]
theorem unitsHilbertOrthogonal_one_left {K : Type*} [Field K] (w : Kˣ) :
    UnitsHilbertOrthogonal 1 w :=
  ⟨1, 0, by simp⟩

@[simp]
theorem unitsHilbertOrthogonal_one_right {K : Type*} [Field K] (u : Kˣ) :
    UnitsHilbertOrthogonal u 1 :=
  ⟨0, 1, by simp⟩

theorem unitsHilbertOrthogonal_mul_sq_left {K : Type*} [Field K] {u w : Kˣ} (t : Kˣ) :
    UnitsHilbertOrthogonal (u * t ^ 2) w ↔ UnitsHilbertOrthogonal u w := by
  have ht : (t : K) ≠ 0 := t.ne_zero
  constructor
  · rintro ⟨r, s, hrs⟩
    refine ⟨(t : K) * r, s, ?_⟩
    push_cast at hrs
    linear_combination hrs
  · rintro ⟨r, s, hrs⟩
    refine ⟨r / (t : K), s, ?_⟩
    push_cast
    field_simp [ht]
    linear_combination hrs

theorem unitsHilbertOrthogonal_mul_sq_right {K : Type*} [Field K] {u w : Kˣ} (t : Kˣ) :
    UnitsHilbertOrthogonal u (w * t ^ 2) ↔ UnitsHilbertOrthogonal u w := by
  rw [unitsHilbertOrthogonal_comm u _, unitsHilbertOrthogonal_mul_sq_left,
    unitsHilbertOrthogonal_comm]

theorem unitsHilbertOrthogonal_congr {K : Type*} [Field K] {u₁ u₂ w₁ w₂ : Kˣ}
    (hu : (QuotientGroup.mk u₁ : Descent.Classes K) = QuotientGroup.mk u₂)
    (hw : (QuotientGroup.mk w₁ : Descent.Classes K) = QuotientGroup.mk w₂) :
    UnitsHilbertOrthogonal u₁ w₁ ↔ UnitsHilbertOrthogonal u₂ w₂ := by
  rw [QuotientGroup.eq] at hu hw
  obtain ⟨t₁, ht₁⟩ := hu
  obtain ⟨t₂, ht₂⟩ := hw
  have hu_eq : u₂ = u₁ * t₁ ^ 2 := by
    change t₁ ^ 2 = u₁⁻¹ * u₂ at ht₁
    rw [ht₁, mul_inv_cancel_left]
  have hw_eq : w₂ = w₁ * t₂ ^ 2 := by
    change t₂ ^ 2 = w₁⁻¹ * w₂ at ht₂
    rw [ht₂, mul_inv_cancel_left]
  rw [hu_eq, hw_eq, unitsHilbertOrthogonal_mul_sq_left, unitsHilbertOrthogonal_mul_sq_right]

/-- Hilbert conic norm-orthogonality descended to `Additive (Descent.Classes K)`. -/
def ClassHilbertOrthogonal {K : Type*} [Field K]
    (c d : Additive (Descent.Classes K)) : Prop :=
  Quotient.lift₂ UnitsHilbertOrthogonal
    (fun _ _ _ _ hu hw ↦ propext
      (unitsHilbertOrthogonal_congr (Quotient.sound hu) (Quotient.sound hw)))
    (Additive.toMul c) (Additive.toMul d)

theorem classHilbertOrthogonal_comm {K : Type*} [Field K]
    (c d : Additive (Descent.Classes K)) :
    ClassHilbertOrthogonal c d ↔ ClassHilbertOrthogonal d c := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
  unfold ClassHilbertOrthogonal
  rw [← hu, ← hw]
  exact unitsHilbertOrthogonal_comm u w

@[simp]
theorem classHilbertOrthogonal_zero_left {K : Type*} [Field K]
    (d : Additive (Descent.Classes K)) :
    ClassHilbertOrthogonal 0 d := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Additive.toMul d)
  unfold ClassHilbertOrthogonal
  change Quotient.lift₂ _ _ (1 : Descent.Classes K) (Additive.toMul d)
  rw [← hw]
  exact unitsHilbertOrthogonal_one_left w

@[simp]
theorem classHilbertOrthogonal_zero_right {K : Type*} [Field K]
    (c : Additive (Descent.Classes K)) :
    ClassHilbertOrthogonal c 0 :=
  (classHilbertOrthogonal_comm c 0).mpr (classHilbertOrthogonal_zero_left c)

theorem classHilbertOrthogonal_classOf {K : Type*} [Field K] [DecidableEq K]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ClassHilbertOrthogonal (Additive.ofMul (Descent.classOf x))
      (Additive.ofMul (Descent.classOf y)) ↔
      UnitsHilbertOrthogonal (Units.mk0 x hx) (Units.mk0 y hy) := by
  have hx_mk : Descent.classOf x = QuotientGroup.mk (Units.mk0 x hx) := by
    simp [Descent.classOf, hx]
  have hy_mk : Descent.classOf y = QuotientGroup.mk (Units.mk0 y hy) := by
    simp [Descent.classOf, hy]
  unfold ClassHilbertOrthogonal
  change Quotient.lift₂ _ _ (Descent.classOf x) (Descent.classOf y) ↔ _
  rw [hx_mk, hy_mk]
  rfl

/-- **Equivalence of Hilbert Conic Orthogonality and Quadratic Normability (`char(K) ≠ 2`)**:
Over any field `K` with `(2 : K) ≠ 0`, `u r² + w s² = 1` is solvable in `K` if and only if either
`u` is a square in `K` or `w` is a norm `α² - u β²` from `K(√u) / K`. -/
theorem unitsHilbertOrthogonal_iff_sq_or_quadNorm {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (u w : Kˣ) :
    UnitsHilbertOrthogonal u w ↔
      (∃ t : K, t ^ 2 = (u : K)) ∨ (∃ α β : K, α ^ 2 - (u : K) * β ^ 2 = (w : K)) := by
  have hu : (u : K) ≠ 0 := u.ne_zero
  have hw : (w : K) ≠ 0 := w.ne_zero
  constructor
  · rintro ⟨r, s, hrs⟩
    by_cases hs : s = 0
    · left
      rw [hs] at hrs
      have hur : (u : K) * r ^ 2 = 1 := by linear_combination hrs
      have hr : r ≠ 0 := fun hr0 ↦ by rw [hr0] at hur; norm_num at hur
      refine ⟨1 / r, ?_⟩
      field_simp [hr]
      linear_combination -hur
    · right
      refine ⟨1 / s, r / s, ?_⟩
      field_simp [hs]
      linear_combination -hrs
  · rintro (⟨t, ht⟩ | ⟨α, β, hαβ⟩)
    · have ht_ne : t ≠ 0 := fun h0 ↦ hu (by rw [← ht, h0]; ring)
      refine ⟨1 / t, 0, ?_⟩
      rw [← ht]
      field_simp [ht_ne]
      ring
    · by_cases hα : α = 0
      · rw [hα] at hαβ
        have hβ_ne : β ≠ 0 := fun h0 ↦ hw (by rw [← hαβ, h0]; ring)
        let z : K := (u : K)⁻¹
        refine ⟨(z + 1) / 2, (z - 1) / (2 * β), ?_⟩
        rw [← hαβ]
        dsimp [z]
        have h2β : 2 * β ≠ 0 := mul_ne_zero h2 hβ_ne
        field_simp [h2, hβ_ne, h2β, hu]
        ring
      · refine ⟨β / α, 1 / α, ?_⟩
        rw [← hαβ]
        field_simp [hα]
        ring

end HilbertConicOrthogonality

/-! ## 2. Denominator-Free Brahmagupta–Cassels Universal `2`-Isogeny Kummer Orthogonality -/

section CasselsTwoIsogenyOrthogonality

/-- Explicit evaluation of `dualTwoIsogenyKummerHom`: on `E_{a, b}(K)`, `δ_{φ̂}` coincides with
`Additive.ofMul ∘ twoIsogenySelfKummerFun` (`0 ↦ 0`, `(0, 0) ↦ [b]`, `(x, y) ↦ [x]` for `x ≠ 0`). -/
theorem dualTwoIsogenyKummerHom_eq_selfKummer
    {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    dualTwoIsogenyKummerHom h2 hb hdisc P =
      Additive.ofMul (twoIsogenySelfKummerFun P) :=
  rfl

/-- **Denominator-Free Brahmagupta–Cassels Polynomial Identity**:
For any `(x, y)` with `y² = x³ + a x² + b x` and `(X, Y)` with
`Y² = X³ - 2 a X² + (a² - 4 b) X`, setting `A₁ = x (X - a - 2 x)` and `B₁ = 2 y` yields:
1. `x² (Y² - x (2 X)²) = X (A₁² - x B₁²)`, and
2. `(x (Y A₁ + 2 x X B₁))² - x (x (Y B₁ + 2 X A₁))² = X (A₁² - x B₁²)²`. -/
theorem brahmagupta_cassels_twoIsogeny_identity
    {R : Type*} [CommRing R] {a b x y X Y : R}
    (hP : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x)
    (hQ : Y ^ 2 = X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X) :
    let A₁ := x * (X - a - 2 * x)
    let B₁ := 2 * y
    x ^ 2 * (Y ^ 2 - x * (2 * X) ^ 2) = X * (A₁ ^ 2 - x * B₁ ^ 2) ∧
      (x * (Y * A₁ + 2 * x * X * B₁)) ^ 2 - x * (x * (Y * B₁ + 2 * X * A₁)) ^ 2 =
        X * (A₁ ^ 2 - x * B₁ ^ 2) ^ 2 := by
  dsimp only
  have h1 : x ^ 2 * (Y ^ 2 - x * (2 * X) ^ 2) =
      X * ((x * (X - a - 2 * x)) ^ 2 - x * (2 * y) ^ 2) := by
    linear_combination x ^ 2 * hQ + 4 * x * X * hP
  refine ⟨h1, ?_⟩
  have hbrahm :
      (x * (Y * (x * (X - a - 2 * x)) + 2 * x * X * (2 * y))) ^ 2 -
        x * (x * (Y * (2 * y) + 2 * X * (x * (X - a - 2 * x)))) ^ 2 =
      (x ^ 2 * (Y ^ 2 - x * (2 * X) ^ 2)) *
        ((x * (X - a - 2 * x)) ^ 2 - x * (2 * y) ^ 2) := by ring
  rw [hbrahm, h1]
  ring

/-- **Cassels' Universal `2`-Isogeny Kummer Norm-Orthogonality Theorem
(`Cassels 1965, Paper VIII, Lemma 3.1` / `Milne ADT Lemma I.7.1(a)`)**:
Over *every* field `K` of characteristic `≠ 2` (`(2 : K) ≠ 0`, `hb : b ≠ 0`,
`hdisc : a ^ 2 - 4 * b ≠ 0`), for every `P ∈ E_{a, b}(K)` and every `Q ∈ E'_{a, b}(K)`,
`ClassHilbertOrthogonal (dualTwoIsogenyKummerHom h2 hb hdisc P) (twoIsogenyKummerHom h2 hb hdisc Q)`. -/
theorem classHilbertOrthogonal_dualTwoIsogenyKummer_twoIsogenyKummer
    {K : Type*} [Field K] [DecidableEq K]
    {a b : K} (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    ClassHilbertOrthogonal
      (dualTwoIsogenyKummerHom h2 hb hdisc P)
      (twoIsogenyKummerHom h2 hb hdisc Q) := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := twoIsogenyDualDisc_ne_zero h2 hb
  rw [dualTwoIsogenyKummerHom_eq_selfKummer h2 hb hdisc P]
  change ClassHilbertOrthogonal
    (Additive.ofMul (twoIsogenySelfKummerFun P))
    (Additive.ofMul (twoIsogenySelfKummerFun Q))
  rcases P with _ | ⟨x, y, hnsP⟩
  · exact classHilbertOrthogonal_zero_left _
  rcases Q with _ | ⟨X, Y, hnsQ⟩
  · exact classHilbertOrthogonal_zero_right _
  have hP := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hnsP
  have hQ := (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hnsQ
  dsimp [twoIsogenySelfKummerFun]
  by_cases hx : x = 0
  · rw [ite_eq_left hx]
    by_cases hX : X = 0
    · rw [ite_eq_left hX, classHilbertOrthogonal_classOf hb hdisc,
        unitsHilbertOrthogonal_iff_sq_or_quadNorm h2]
      exact Or.inr ⟨a, 2, by simp; ring⟩
    · rw [ite_eq_right hX, classHilbertOrthogonal_classOf hb hX,
        unitsHilbertOrthogonal_comm, unitsHilbertOrthogonal_iff_sq_or_quadNorm h2]
      refine Or.inr ⟨(X - a) / 2, Y / (2 * X), ?_⟩
      have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX
      dsimp only [Units.val_mk0]
      field_simp [h2, hX, h2X]
      linear_combination -hQ
  · rw [ite_eq_right hx]
    by_cases hX : X = 0
    · rw [ite_eq_left hX, classHilbertOrthogonal_classOf hx hdisc,
        unitsHilbertOrthogonal_iff_sq_or_quadNorm h2]
      refine Or.inr ⟨2 * x + a, 2 * y / x, ?_⟩
      dsimp only [Units.val_mk0]
      field_simp [hx]
      linear_combination -4 * hP
    · rw [ite_eq_right hX, classHilbertOrthogonal_classOf hx hX,
        unitsHilbertOrthogonal_iff_sq_or_quadNorm h2]
      dsimp only [Units.val_mk0]
      let A₁ : K := x * (X - a - 2 * x)
      let B₁ : K := 2 * y
      obtain ⟨hBC₁, hBC₂⟩ := brahmagupta_cassels_twoIsogeny_identity hP hQ
      change x ^ 2 * (Y ^ 2 - x * (2 * X) ^ 2) = X * (A₁ ^ 2 - x * B₁ ^ 2) at hBC₁
      change (x * (Y * A₁ + 2 * x * X * B₁)) ^ 2 - x * (x * (Y * B₁ + 2 * X * A₁)) ^ 2 =
        X * (A₁ ^ 2 - x * B₁ ^ 2) ^ 2 at hBC₂
      by_cases hAB : A₁ ^ 2 - x * B₁ ^ 2 = 0
      · left
        by_cases hB₁ : B₁ = 0
        · have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX
          rw [hAB, mul_zero] at hBC₁
          have hY_sq : Y ^ 2 - x * (2 * X) ^ 2 = 0 :=
            (mul_eq_zero.mp hBC₁).resolve_left (pow_ne_zero 2 hx)
          refine ⟨Y / (2 * X), ?_⟩
          field_simp [h2X]
          linear_combination hY_sq
        · refine ⟨A₁ / B₁, ?_⟩
          field_simp [hB₁]
          linear_combination hAB
      · right
        refine ⟨x * (Y * A₁ + 2 * x * X * B₁) / (A₁ ^ 2 - x * B₁ ^ 2),
          x * (Y * B₁ + 2 * X * A₁) / (A₁ ^ 2 - x * B₁ ^ 2), ?_⟩
        field_simp [hAB]
        linear_combination hBC₂

/-- **All-Place Number-Field Completion Orthogonality of Local `2`-Isogeny Kummer Images**:
For every algebraic number field `F`, every `a b : F` (`hb : b ≠ 0`, `hdisc : a ^ 2 - 4 * b ≠ 0`),
and **every** place `v : Place F` (real, complex, odd finite, or ramified dyadic finite), every
class in `Set.range (dualTwoIsogenyKummerHom ...)` over `v.Completion` is Hilbert-orthogonal to
every class in `Set.range (twoIsogenyKummerHom ...)` over `v.Completion`. -/
theorem localCompletion_classHilbertOrthogonal_dualKummer_kummer
    {F : Type*} [Field F] [NumberField F]
    {a b : F} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (v : Place F) :
    have h2v : (2 : v.Completion) ≠ 0 := by
      rw [← map_ofNat (algebraMap F v.Completion) 2]
      exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr two_ne_zero
    have hbv : algebraMap F v.Completion b ≠ 0 :=
      (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hb
    have hdv : (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b ≠ 0 := by
      have hm : algebraMap F v.Completion (a ^ 2 - 4 * b) =
          (algebraMap F v.Completion a) ^ 2 - 4 * algebraMap F v.Completion b := by
        simp [map_sub, map_pow, map_mul, map_ofNat]
      rw [← hm]
      exact (map_ne_zero_iff (algebraMap F v.Completion) (RingHom.injective _)).mpr hdisc
    ∀ c ∈ Set.range (dualTwoIsogenyKummerHom h2v hbv hdv),
      ∀ d ∈ Set.range (twoIsogenyKummerHom h2v hbv hdv),
        ClassHilbertOrthogonal c d := by
  intro h2v hbv hdv
  rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
  exact classHilbertOrthogonal_dualTwoIsogenyKummer_twoIsogenyKummer h2v hbv hdv P Q

end CasselsTwoIsogenyOrthogonality

end TruthMines.Results.BirchSwinnertonDyer

end
