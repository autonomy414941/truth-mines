module

public import Mathlib.Data.Fintype.Option
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.MultipartiteQuadrilateralRamsey.ParityCodegreeEngine

/-!
# Finite-Field Parabolic Polarity and Infinite Exact Multipartite Families

This module formalizes the parabolic polarity edge-coloring of `K_{q^2 + 1}` in `q` colors over
any finite field `F` of cardinality `q` using affine-parabolic coordinates on
`Option (F × F)`. The classical lower bound is due to Lazebnik–Woldar for odd prime powers
and Lazebnik–Mubayi for arbitrary prime powers. Here we give a single construction for all finite fields.

Combining this universal lower bound `r_p(C_4, q) ≥ 2` for `1 ≤ p ≤ q^2 + 1` with Engine II
(`upper_of_allColorParityCodegree`) at part size `n = 2` yields an **infinite two-parameter exact
family** of multipartite quadrilateral Ramsey numbers:

For every prime power `q = ℓ^r ≥ 3` and every part count `p` satisfying
`(q^2 + q) / 2 + 2 ≤ p ≤ q^2 + 1`, we have `r_p(C_4, q) = 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.MultipartiteQuadrilateralRamsey

/-- Symmetric `F`-valued edge coloring of `Option (F × F)` (`q^2 + 1` vertices) defined by the
parabolic polarity `χ((x₁, y₁), (x₂, y₂)) = y₁ + y₂ - x₁ x₂` and `χ(∞, (x, y)) = x`. -/
def polarityColor {F : Type*} [Field F] : Option (F × F) → Option (F × F) → F
  | some p₁, some p₂ => p₁.2 + p₂.2 - p₁.1 * p₂.1
  | none, some p => p.1
  | some p, none => p.1
  | none, none => 0

theorem polarityColor_symm {F : Type*} [Field F] (u v : Option (F × F)) :
    polarityColor u v = polarityColor v u := by
  cases u with
  | none =>
    cases v <;> rfl
  | some p₁ =>
    cases v with
    | none => rfl
    | some p₂ =>
      dsimp [polarityColor]
      ring

private theorem polarityColor_none_some_unique {F : Type*} [Field F]
    (c : F × F) {b₁ b₂ : Option (F × F)} (hb₁n : b₁ ≠ none) (hb₂n : b₂ ≠ none)
    {col : F}
    (ha₁ : polarityColor none b₁ = col) (hc₁ : polarityColor (some c) b₁ = col)
    (ha₂ : polarityColor none b₂ = col) (hc₂ : polarityColor (some c) b₂ = col) :
    b₁ = b₂ := by
  cases b₁ with
  | none => exact absurd rfl hb₁n
  | some p₁ =>
    cases b₂ with
    | none => exact absurd rfl hb₂n
    | some p₂ =>
      dsimp [polarityColor] at ha₁ hc₁ ha₂ hc₂
      have hx : p₁.1 = p₂.1 := ha₁.trans ha₂.symm
      have hy : p₁.2 = p₂.2 := by
        linear_combination hc₁ - hc₂ + c.1 * hx
      exact congrArg some (Prod.ext hx hy)

/-- Unique-common-neighbor theorem for the parabolic polarity coloring: any two distinct vertices
`a ≠ c` in `Option (F × F)` have at most one common neighbor `b ∉ {a, c}` in any color `col : F`. -/
theorem polarityColor_common_neighbor_unique {F : Type*} [Field F]
    {a c b₁ b₂ : Option (F × F)} (hac : a ≠ c)
    (hb₁a : b₁ ≠ a) (hb₁c : b₁ ≠ c) (hb₂a : b₂ ≠ a) (hb₂c : b₂ ≠ c)
    {col : F}
    (ha₁ : polarityColor a b₁ = col) (hc₁ : polarityColor c b₁ = col)
    (ha₂ : polarityColor a b₂ = col) (hc₂ : polarityColor c b₂ = col) :
    b₁ = b₂ := by
  cases a with
  | none =>
    cases c with
    | none => exact absurd rfl hac
    | some pc =>
      exact polarityColor_none_some_unique pc hb₁a hb₂a ha₁ hc₁ ha₂ hc₂
  | some pa =>
    cases c with
    | none =>
      exact polarityColor_none_some_unique pa hb₁c hb₂c hc₁ ha₁ hc₂ ha₂
    | some pc =>
      have hne_pair : pa ≠ pc := fun h => hac (congrArg some h)
      cases b₁ with
      | none =>
        cases b₂ with
        | none => rfl
        | some p₂ =>
          dsimp [polarityColor] at ha₁ hc₁ ha₂ hc₂
          have hxa : pa.1 = pc.1 := ha₁.trans hc₁.symm
          have hya : pa.2 = pc.2 := by
            linear_combination ha₂ - hc₂ + p₂.1 * hxa
          exact absurd (Prod.ext hxa hya) hne_pair
      | some p₁ =>
        cases b₂ with
        | none =>
          dsimp [polarityColor] at ha₁ hc₁ ha₂ hc₂
          have hxa : pa.1 = pc.1 := ha₂.trans hc₂.symm
          have hya : pa.2 = pc.2 := by
            linear_combination ha₁ - hc₁ + p₁.1 * hxa
          exact absurd (Prod.ext hxa hya) hne_pair
        | some p₂ =>
          dsimp [polarityColor] at ha₁ hc₁ ha₂ hc₂
          have hdiff₁ : (pa.1 - pc.1) * p₁.1 = pa.2 - pc.2 := by
            linear_combination hc₁ - ha₁
          have hdiff₂ : (pa.1 - pc.1) * p₂.1 = pa.2 - pc.2 := by
            linear_combination hc₂ - ha₂
          have hxa_ne : pa.1 ≠ pc.1 := by
            intro hxeq
            have hyeq : pa.2 = pc.2 := by
              linear_combination -hdiff₁ + p₁.1 * hxeq
            exact hne_pair (Prod.ext hxeq hyeq)
          have hx : p₁.1 = p₂.1 :=
            mul_left_cancel₀ (sub_ne_zero.mpr hxa_ne) (hdiff₁.trans hdiff₂.symm)
          have hy : p₁.2 = p₂.2 := by
            linear_combination ha₁ - ha₂ + pa.1 * hx
          exact congrArg some (Prod.ext hx hy)

/-- Parabolic polarity lower bound over any finite field `F` of cardinality `q`:
`K_{q^2 + 1}` admits a `q`-coloring with no monochromatic quadrilateral, so `R_q(C_4) ≥ q^2 + 2`. -/
theorem not_classicalQuadrilateralRamseyUpper_of_finiteField
    (F : Type*) [Field F] [Fintype F] {q : ℕ} (hq : Fintype.card F = q) :
    ¬ ClassicalQuadrilateralRamseyUpper q (q * q + 1) := by
  intro hram
  have hcard_opt : Fintype.card (Option (F × F)) = q * q + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, hq]
  let eCol : F ≃ Fin q := Fintype.equivFinOfCardEq hq
  let eVert : Option (F × F) ≃ Fin (q * q + 1) := Fintype.equivFinOfCardEq hcard_opt
  let f : Fin (q * q + 1) → Fin (q * q + 1) → Fin q :=
    fun u v => eCol (polarityColor (eVert.symm u) (eVert.symm v))
  have hf_symm : ∀ u v, f u v = f v u := fun u v =>
    congrArg eCol (polarityColor_symm (eVert.symm u) (eVert.symm v))
  rcases hram.2 (coloringOfSymm f hf_symm) with ⟨col, hquad⟩
  rw [hasQuadrilateral_iff] at hquad
  rcases hquad with ⟨u, v, w, z, huw, hvz, huv, hvw, hwz, hzu⟩
  have heuw : eVert.symm u ≠ eVert.symm w := fun h => huw (eVert.symm.injective h)
  have heuv : eVert.symm v ≠ eVert.symm u := fun h => huv.1.symm (eVert.symm.injective h)
  have hewv : eVert.symm v ≠ eVert.symm w := fun h => hvw.1 (eVert.symm.injective h)
  have heuz : eVert.symm z ≠ eVert.symm u := fun h => hzu.1 (eVert.symm.injective h)
  have hewz : eVert.symm z ≠ eVert.symm w := fun h => hwz.1.symm (eVert.symm.injective h)
  have hc_uv : polarityColor (eVert.symm u) (eVert.symm v) = eCol.symm col :=
    eCol.injective (by simpa [f] using huv.2)
  have hc_wv : polarityColor (eVert.symm w) (eVert.symm v) = eCol.symm col := by
    rw [polarityColor_symm]
    exact eCol.injective (by simpa [f] using hvw.2)
  have hc_uz : polarityColor (eVert.symm u) (eVert.symm z) = eCol.symm col := by
    rw [polarityColor_symm]
    exact eCol.injective (by simpa [f] using hzu.2)
  have hc_wz : polarityColor (eVert.symm w) (eVert.symm z) = eCol.symm col :=
    eCol.injective (by simpa [f] using hwz.2)
  have heq_vz := polarityColor_common_neighbor_unique heuw heuv hewv heuz hewz
    hc_uv hc_wv hc_uz hc_wz
  exact hvz (eVert.symm.injective heq_vz)

/-- Prime-power classical Ramsey lower bound: for every prime `ell` and positive exponent `r`,
`R_{ell^r}(C_4) ≥ ell^{2r} + 2`. -/
theorem not_classicalQuadrilateralRamseyUpper_primePower
    (ell r : ℕ) [Fact (Nat.Prime ell)] (hr : r ≠ 0) :
    ¬ ClassicalQuadrilateralRamseyUpper (ell ^ r) ((ell ^ r) * (ell ^ r) + 1) := by
  classical
  have : Fintype (GaloisField ell r) := Fintype.ofFinite (GaloisField ell r)
  have hcard : Fintype.card (GaloisField ell r) = ell ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card ell r hr
  exact not_classicalQuadrilateralRamseyUpper_of_finiteField (GaloisField ell r) hcard

/-- Multipartite part-size-`1` counterexample over any finite field `F` of size `q` whenever
`1 ≤ p ≤ q^2 + 1`. -/
theorem not_multipartiteQuadrilateralRamseyUpper_1_of_finiteField
    (F : Type*) [Field F] [Fintype F] {p q : ℕ} (hq : Fintype.card F = q)
    (hp_pos : 1 ≤ p) (hp_le : p ≤ q * q + 1) :
    ¬ MultipartiteQuadrilateralRamseyUpper p q 1 := by
  intro hmp
  have hcl := ((multipartiteQuadrilateralRamseyUpper_1_iff hp_pos).mp hmp).mono_order hp_le
  exact not_classicalQuadrilateralRamseyUpper_of_finiteField F hq hcl

/-- For every `k ≥ 3` and every `p ≥ (k^2 + k) / 2 + 2`, part size `2` forces a monochromatic
quadrilateral (`r_p(C_4, k) ≤ 2`). -/
theorem upper_2_above_halfQuadratic {p k : ℕ} (hk : 3 ≤ k)
    (hp : (k * k + k) / 2 + 2 ≤ p) :
    MultipartiteQuadrilateralRamseyUpper p k 2 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  refine MultipartiteQuadrilateralRamseyUpper.mono_partCount hp ?_
  let halfQ := ((t + 3) * (t + 3) + (t + 3)) / 2
  have htwo_half : 2 * halfQ = (t + 3) * (t + 3) + (t + 3) := by
    dsimp [halfQ]
    rcases Nat.mod_two_eq_zero_or_one t with ht0 | ht1
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      have heq : (2 * s + 3) * (2 * s + 3) + (2 * s + 3) = 2 * (2 * s * s + 7 * s + 6) := by ring
      rw [heq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      have heq : (2 * s + 1 + 3) * (2 * s + 1 + 3) + (2 * s + 1 + 3) =
          2 * (2 * s * s + 9 * s + 10) := by ring
      rw [heq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  refine upper_of_allColorParityCodegree (by omega) (by omega) (by decide : 0 < 2) ?_
  change (t + 3) * ((halfQ + 2) * 2 - 1) <
    balancedSum parityCodegreeTerm ((halfQ + 2 - 1) * 2) (t + 3)
  have htot : (halfQ + 2 - 1) * 2 = (t + 3) * (t + 4) + 2 := by
    have : (halfQ + 2 - 1) * 2 = 2 * halfQ + 2 := by omega
    rw [this, htwo_half]
    ring
  have hrhs_arg : (halfQ + 2) * 2 - 1 = (t + 3) * (t + 3) + (t + 3) + 3 := by
    have : (halfQ + 2) * 2 - 1 = 2 * halfQ + 3 := by omega
    rw [this, htwo_half]
  rw [htot, hrhs_arg]
  have hdiv : ((t + 3) * (t + 4) + 2) / (t + 3) = t + 4 := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : 2 < t + 3), Nat.add_zero]
  have hmod : ((t + 3) * (t + 4) + 2) % (t + 3) = 2 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < t + 3)]
  dsimp [balancedSum]
  rw [hdiv, hmod]
  have hsub : t + 3 - 2 = t + 1 := by omega
  rw [hsub]
  have hge1 : (t + 4 + 1) * (t + 4) ≤ parityCodegreeTerm (t + 4 + 1) := by
    dsimp [parityCodegreeTerm]
    omega
  have hge2 : (t + 4) * (t + 3) ≤ parityCodegreeTerm (t + 4) := by
    dsimp [parityCodegreeTerm]
    omega
  have hmul1 : 2 * ((t + 4 + 1) * (t + 4)) ≤ 2 * parityCodegreeTerm (t + 4 + 1) :=
    Nat.mul_le_mul_left 2 hge1
  have hmul2 : (t + 1) * ((t + 4) * (t + 3)) ≤ (t + 1) * parityCodegreeTerm (t + 4) :=
    Nat.mul_le_mul_left (t + 1) hge2
  have hid : 2 * ((t + 4 + 1) * (t + 4)) + (t + 1) * ((t + 4) * (t + 3)) =
      (t + 3) * ((t + 3) * (t + 3) + (t + 3) + 3) + (t + 7) := by ring
  omega

/-- **Infinite two-parameter exact family over finite fields**: for every finite field `F` with
`q = |F| ≥ 3` and every `(q^2 + q) / 2 + 2 ≤ p ≤ q^2 + 1`, `r_p(C_4, q) = 2`. -/
theorem exact_2_of_finiteField (F : Type*) [Field F] [Fintype F]
    {p q : ℕ} (hq : Fintype.card F = q) (hq_ge : 3 ≤ q)
    (hp_low : (q * q + q) / 2 + 2 ≤ p) (hp_high : p ≤ q * q + 1) :
    MultipartiteQuadrilateralRamseyExact p q 2 :=
  multipartiteQuadrilateralRamseyExact_succ
    (upper_2_above_halfQuadratic hq_ge hp_low)
    (not_multipartiteQuadrilateralRamseyUpper_1_of_finiteField F hq (by omega) hp_high)

/-- **Infinite prime-power exact family**: for every prime `ell`, positive exponent `r` with
`q = ell^r ≥ 3`, and `(q^2 + q) / 2 + 2 ≤ p ≤ q^2 + 1`, `r_p(C_4, ell^r) = 2`. -/
theorem exact_2_primePower (ell r p : ℕ) [Fact (Nat.Prime ell)] (hr : r ≠ 0)
    (hq_ge : 3 ≤ ell ^ r)
    (hp_low : ((ell ^ r) * (ell ^ r) + ell ^ r) / 2 + 2 ≤ p)
    (hp_high : p ≤ (ell ^ r) * (ell ^ r) + 1) :
    MultipartiteQuadrilateralRamseyExact p (ell ^ r) 2 := by
  classical
  have : Fintype (GaloisField ell r) := Fintype.ofFinite (GaloisField ell r)
  have hcard : Fintype.card (GaloisField ell r) = ell ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card ell r hr
  exact exact_2_of_finiteField (GaloisField ell r) hcard hq_ge hp_low hp_high

end TruthMines.Results.MultipartiteQuadrilateralRamsey
