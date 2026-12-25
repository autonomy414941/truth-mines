module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.Results.PadicQuarticArtinBounds.DyadicSingleQuadratic

/-!
# Dyadic Cubic-Form Elimination (Dumke Lemma 6) and Quartic Multilinear Bridge

This module provides two core components connecting standard `MvPolynomial (Fin n) ℚ_[2]`
homogeneous quartics to our dyadic quadratic-linear system engine:

1. **Trilinear cubic forms & Dumke's Lemma 6 over `ℚ_[2]`** (`cubicQuadLinBound_step_padic_two`,
   `cubicQuadLinBound_padic_two`): proving `V₃(r₃ + 1, r₂, r₁; 2) ≤ V₃(r₃, 3(r₃ + 1) + r₂,
   3(r₃ + 1) + 3r₂ + r₁; 2)` by pairwise cubic diagonalization across 4 vectors and Hensel lifting
   on two equal-level mod-3 vectors (`exists_dyadic_binary_cubic_zero`).
2. **Quadrilinear representation of homogeneous degree-4 `MvPolynomial`s**
   (`exists_quadrilinear_of_isHomogeneous_four`): converting any `F : MvPolynomial σ K` with
   `F.IsHomogeneous 4` into a 4-linear form `M` (`F(x) = M x x x x`), together with exact degree-1
   (`LinearMap`), degree-2 (`PolarizedQuadForm`), and degree-3 (`TrilinearForm`) shift extractors.
-/

@[expose] public section

namespace TruthMines.Results.PadicQuarticArtinBounds

open Module

section TrilinearCubicForms

/-- A `K`-trilinear form `V →ₗ[K] V →ₗ[K] V →ₗ[K] K`, representing the homogeneous cubic form
`x ↦ T x x x`. -/
abbrev TrilinearForm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] K

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The zero polarized quadratic form on `V`. -/
def PolarizedQuadForm.zero (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    PolarizedQuadForm K V where
  toFun _ := 0
  polar := 0
  map_smul_sq _ _ := by simp
  map_add_polar _ _ := by simp

@[simp]
lemma PolarizedQuadForm.zero_apply (x : V) : (PolarizedQuadForm.zero K V) x = 0 := rfl

/-- Homogeneous cubic evaluation `C(x) = T x x x`. -/
def cubicEval (T : TrilinearForm K V) (x : V) : K := T x x x

@[simp]
lemma cubicEval_zero (T : TrilinearForm K V) : cubicEval T 0 = 0 := by
  simp [cubicEval]

lemma cubicEval_smul (T : TrilinearForm K V) (a : K) (x : V) :
    cubicEval T (a • x) = a ^ 3 * cubicEval T x := by
  simp only [cubicEval, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Degree-1-in-`v` shift functional `v ↦ T x y v + T x v y + T v x y`. -/
def cubicLin (T : TrilinearForm K V) (x y : V) : V →ₗ[K] K where
  toFun v := T x y v + T x v y + T v x y
  map_add' v₁ v₂ := by
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
lemma cubicLin_apply (T : TrilinearForm K V) (x y v : V) :
    cubicLin T x y v = T x y v + T x v y + T v x y := rfl

/-- Degree-2-in-`v` shift quadratic form `v ↦ T x v v + T v x v + T v v x`. -/
def cubicQuad (T : TrilinearForm K V) (x : V) : PolarizedQuadForm K V where
  toFun v := T x v v + T v x v + T v v x
  polar :=
    { toFun := fun v =>
        { toFun := fun w =>
            (T x v w + T x w v) + (T v x w + T w x v) + (T v w x + T w v x)
          map_add' := fun w₁ w₂ => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c w => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c v => by
        ext w
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]
        ring }
  map_smul_sq a v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  map_add_polar v w := by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

@[simp]
lemma cubicQuad_apply (T : TrilinearForm K V) (x v : V) :
    cubicQuad T x v = T x v v + T v x v + T v v x := rfl

lemma cubicEval_add (T : TrilinearForm K V) (x y : V) :
    cubicEval T (x + y) =
      cubicEval T x + cubicLin T x x y + cubicQuad T x y + cubicEval T y := by
  simp only [cubicEval, cubicLin_apply, cubicQuad_apply, map_add, LinearMap.add_apply]
  ring

lemma cubicEval_comb_of_orth (T : TrilinearForm K V) {x y : V}
    (hlin : cubicLin T x x y = 0) (hquad : cubicQuad T x y = 0) (a b : K) :
    cubicEval T (a • x + b • y) = a ^ 3 * cubicEval T x + b ^ 3 * cubicEval T y := by
  rw [cubicEval_add, cubicEval_smul, cubicEval_smul]
  have h1 : cubicLin T (a • x) (a • x) (b • y) = a ^ 2 * b * cubicLin T x x y := by
    simp only [cubicLin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h2 : cubicQuad T (a • x) (b • y) = a * b ^ 2 * cubicQuad T x y := by
    simp only [cubicQuad_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2, hlin, hquad]
  ring

/-- Dumke's Lemma 3 for a pair of vectors: if `(3 : K) ≠ 0`, `C(x) ≠ 0`, `y ≠ 0`, and the degree-1
shift `cubicLin T x x y = 0`, then `x` and `y` are linearly independent. -/
lemma linearIndependent_pair_of_cubicLin_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : TrilinearForm K V) (h3 : (3 : K) ≠ 0) {x y : V}
    (hx : cubicEval T x ≠ 0) (hy : y ≠ 0) (horth : cubicLin T x x y = 0)
    {a b : K} (hcomb : a • x + b • y = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at hcomb
    have hx_ne : x ≠ 0 := fun h0 => hx (by simp [h0])
    exact ⟨(smul_eq_zero.mp hcomb).resolve_right hx_ne, rfl⟩
  · exfalso
    have hy_eq : y = (-b⁻¹ * a) • x := by
      have h1 : b • y = -(a • x) := eq_neg_of_add_eq_zero_right hcomb
      calc y = b⁻¹ • (b • y) := by rw [inv_smul_smul₀ hb]
        _ = b⁻¹ • (-(a • x)) := by rw [h1]
        _ = (-b⁻¹ * a) • x := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
    have happ : cubicLin T x x y = (-b⁻¹ * a) * (3 * cubicEval T x) := by
      rw [hy_eq, map_smul, smul_eq_mul]
      dsimp [cubicLin, cubicEval]
      ring
    rw [horth] at happ
    have hfac : 3 * cubicEval T x ≠ 0 := mul_ne_zero h3 hx
    have hcoef : -b⁻¹ * a = 0 := (mul_eq_zero.mp happ.symm).resolve_right hfac
    have ha : a = 0 := (mul_eq_zero.mp hcoef).resolve_left (neg_ne_zero.mpr (inv_ne_zero hb))
    rw [ha, zero_smul, zero_add] at hcomb
    exact hb ((smul_eq_zero.mp hcomb).resolve_right hy)

end TrilinearCubicForms

section DyadicBinaryCubic

lemma dyadic_unit_add_unit_norm_le_half (u₁ u₂ : ℤ_[2]) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖u₁ + u₂‖ ≤ (1 / 2 : ℝ) := by
  have hodd : ∀ u : ℤ_[2], ‖u‖ = 1 → (2 : ℤ_[2]) ∣ (u - 1) := by
    intro u hu
    have hlt : u.appr 1 < 2 := by simpa using PadicInt.appr_lt u 1
    have hdvd : (2 : ℤ_[2]) ∣ (u - (u.appr 1 : ℤ_[2])) := by
      simpa using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 1 u)
    have hne0 : u.appr 1 ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      rcases (by simpa using hdvd : (2 : ℤ_[2]) ∣ u) with ⟨d, rfl⟩
      have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
      have hd : ‖d‖ ≤ 1 := PadicInt.norm_le_one d
      rw [norm_mul, h2] at hu
      linarith
    have happr1 : u.appr 1 = 1 := by omega
    simpa [happr1] using hdvd
  rcases hodd u₁ hu₁ with ⟨d₁, hd₁⟩
  rcases hodd u₂ hu₂ with ⟨d₂, hd₂⟩
  have hsum : u₁ + u₂ = (2 : ℤ_[2]) * (d₁ + d₂ + 1) := by
    linear_combination hd₁ + hd₂
  have h2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
  have hd : ‖d₁ + d₂ + 1‖ ≤ 1 := PadicInt.norm_le_one _
  rw [hsum, norm_mul, h2]
  linarith

/-- Any two nonzero dyadic numbers `c₁, c₂ : ℚ_[2]` in the same mod-3 valuation class satisfy
`c₁ * a ^ 3 + c₂ * b ^ 3 = 0` for some `(a, b) ≠ (0, 0)` in `ℚ_[2]²`. -/
theorem exists_dyadic_binary_cubic_zero {c₁ c₂ : ℚ_[2]} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hmod : c₁.valuation % 3 = c₂.valuation % 3) :
    ∃ a b : ℚ_[2], (a ≠ 0 ∨ b ≠ 0) ∧ c₁ * a ^ 3 + c₂ * b ^ 3 = 0 := by
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  let v₁ : ℤ := c₁.valuation
  let v₂ : ℤ := c₂.valuation
  let u₁_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v₁) * c₁
  let u₂_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v₂) * c₂
  have hu₁_norm : ‖u₁_q‖ = 1 := by
    have hc_norm : ‖c₁‖ = (2 : ℝ) ^ (-v₁) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc₁)
    rw [norm_mul, norm_zpow, h2_norm, hc_norm, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  have hu₂_norm : ‖u₂_q‖ = 1 := by
    have hc_norm : ‖c₂‖ = (2 : ℝ) ^ (-v₂) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc₂)
    rw [norm_mul, norm_zpow, h2_norm, hc_norm, inv_zpow,
      inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
  let u₁ : ℤ_[2] := ⟨u₁_q, le_of_eq hu₁_norm⟩
  let u₂ : ℤ_[2] := ⟨u₂_q, le_of_eq hu₂_norm⟩
  have hu₁_z : ‖u₁‖ = 1 := by rw [← PadicInt.norm_coe]; exact hu₁_norm
  have hu₂_z : ‖u₂‖ = 1 := by rw [← PadicInt.norm_coe]; exact hu₂_norm
  have hc₁_eq : c₁ = (2 : ℚ_[2]) ^ v₁ * (u₁ : ℚ_[2]) := by
    change c₁ = (2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-v₁) * c₁)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  have hc₂_eq : c₂ = (2 : ℚ_[2]) ^ v₂ * (u₂ : ℚ_[2]) := by
    change c₂ = (2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-v₂) * c₂)
    rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
  let P : Polynomial ℤ_[2] := Polynomial.C u₁ * Polynomial.X ^ 3 + Polynomial.C u₂
  have hP_eval : ‖P.eval 1‖ ≤ (1 / 2 : ℝ) := by
    have : P.eval 1 = u₁ + u₂ := by simp [P]
    rw [this]
    exact dyadic_unit_add_unit_norm_le_half u₁ u₂ hu₁_z hu₂_z
  have hP_deriv : ‖P.derivative.eval 1‖ = 1 := by
    have hd : P.derivative.eval 1 = (3 : ℤ_[2]) * u₁ := by
      simp [P]
      ring
    have h3 : ‖(3 : ℤ_[2])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
    rw [hd, norm_mul, h3, hu₁_z, mul_one]
  have hlt : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by
    rw [hP_deriv]; linarith
  obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P 1 (Or.inl hlt)
  have hz_eq : u₁ * z ^ 3 + u₂ = 0 := by simpa [P] using hz
  let k₁ : ℤ := v₁ / 3
  let k₂ : ℤ := v₂ / 3
  let r : ℤ := v₁ % 3
  have hv₁_split : v₁ + (-k₁ + (-k₁ + -k₁)) = r := by dsimp [k₁, r]; omega
  have hv₂_split : v₂ + (-k₂ + (-k₂ + -k₂)) = r := by dsimp [k₂, r]; omega
  let a : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₁) * (z : ℚ_[2])
  let b : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₂)
  refine ⟨a, b, Or.inr (zpow_ne_zero (-k₂) h2_ne), ?_⟩
  have hp₁ : (2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-k₁)) ^ 3 = (2 : ℚ_[2]) ^ r := by
    have hc3 : ((2 : ℚ_[2]) ^ (-k₁)) ^ 3 =
        (2 : ℚ_[2]) ^ (-k₁) * ((2 : ℚ_[2]) ^ (-k₁) * (2 : ℚ_[2]) ^ (-k₁)) := by ring
    rw [hc3, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, hv₁_split]
  have hp₂ : (2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3 = (2 : ℚ_[2]) ^ r := by
    have hc3 : ((2 : ℚ_[2]) ^ (-k₂)) ^ 3 =
        (2 : ℚ_[2]) ^ (-k₂) * ((2 : ℚ_[2]) ^ (-k₂) * (2 : ℚ_[2]) ^ (-k₂)) := by ring
    rw [hc3, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, hv₂_split]
  have hcalc :
      c₁ * a ^ 3 + c₂ * b ^ 3 =
      (2 : ℚ_[2]) ^ r * (((u₁ * z ^ 3 + u₂ : ℤ_[2]) : ℚ_[2])) := by
    dsimp [a, b]
    calc c₁ * ((2 : ℚ_[2]) ^ (-k₁) * (z : ℚ_[2])) ^ 3 + c₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3
        = ((2 : ℚ_[2]) ^ v₁ * ((2 : ℚ_[2]) ^ (-k₁)) ^ 3) * ((u₁ : ℚ_[2]) * (z : ℚ_[2]) ^ 3) +
          ((2 : ℚ_[2]) ^ v₂ * ((2 : ℚ_[2]) ^ (-k₂)) ^ 3) * (u₂ : ℚ_[2]) := by
            rw [hc₁_eq, hc₂_eq]; ring
      _ = (2 : ℚ_[2]) ^ r * ((u₁ : ℚ_[2]) * (z : ℚ_[2]) ^ 3 + (u₂ : ℚ_[2])) := by
            rw [hp₁, hp₂]; ring
  rw [hcalc, hz_eq, PadicInt.coe_zero, mul_zero]

end DyadicBinaryCubic

section DumkeCubicElimination

/-- `CubicQuadLinBound K r₃ r₂ r₁ B` asserts that every system of `r₃` trilinear cubic forms,
`r₂` polarized quadratic forms, and at most `r₁` linear functionals on `Fin n → K` (`n > B`)
admits a common nontrivial zero. -/
def CubicQuadLinBound (K : Type*) [Field K] (r₃ r₂ r₁ B : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, B < n →
    ∀ (C : Fin r₃ → TrilinearForm K (Fin n → K))
      (Q : Fin r₂ → PolarizedQuadForm K (Fin n → K))
      (L : List ((Fin n → K) →ₗ[K] K)),
      L.length ≤ r₁ →
      ∃ x : Fin n → K, x ≠ 0 ∧
        (∀ j : Fin r₃, cubicEval (C j) x = 0) ∧
        (∀ q : Fin r₂, Q q x = 0) ∧
        (∀ φ ∈ L, φ x = 0)

lemma cubicQuadLinBound_mono {K : Type*} [Field K] {r₃ r₂ r₁ B₁ B₂ : ℕ}
    (h : CubicQuadLinBound K r₃ r₂ r₁ B₁) (hle : B₁ ≤ B₂) :
    CubicQuadLinBound K r₃ r₂ r₁ B₂ :=
  fun _ hn C Q L hL => h (lt_of_le_of_lt hle hn) C Q L hL

theorem cubicQuadLinBound_zero_padic_two (r₂ r₁ : ℕ) :
    CubicQuadLinBound ℚ_[2] 0 r₂ r₁ (2 * r₂ * (r₂ + 1) + r₁) := by
  intro n hn C Q L hL
  have hdim : 2 * r₂ * (r₂ + 1) + L.length < finrank ℚ_[2] (Fin n → ℚ_[2]) := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨v, hv0, hvQ, hvL⟩ :=
    quadratic_linear_system_exists_zero (quadraticSystemBound_padic_two r₂) Q L hdim
  exact ⟨v, hv0, fun j => Fin.elim0 j, hvQ, hvL⟩

/-- **Dumke's Lemma 6 over `ℚ_[2]`**:
`V₃(r₃ + 1, r₂, r₁; 2) ≤ V₃(r₃, 3(r₃ + 1) + r₂, 3(r₃ + 1) + 3r₂ + r₁; 2)`. -/
theorem cubicQuadLinBound_step_padic_two {r₃ r₂ r₁ B : ℕ}
    (hB : CubicQuadLinBound ℚ_[2] r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁) B) :
    CubicQuadLinBound ℚ_[2] (r₃ + 1) r₂ r₁ B := by
  intro n hn C Q L hL
  let V := Fin n → ℚ_[2]
  let C_init : Fin r₃ → TrilinearForm ℚ_[2] V := fun j => C (Fin.castSucc j)
  let C_last : TrilinearForm ℚ_[2] V := C (Fin.last r₃)
  have hbuild :
      ∀ (s : ℕ), s ≤ 4 →
        (∃ x : V, x ≠ 0 ∧ (∀ j, cubicEval (C j) x = 0) ∧ (∀ q, Q q x = 0) ∧ (∀ φ ∈ L, φ x = 0)) ∨
        ∃ e : Fin s → V,
          (∀ a : Fin s, cubicEval C_last (e a) ≠ 0) ∧
          (∀ a : Fin s, ∀ j : Fin r₃, cubicEval (C_init j) (e a) = 0) ∧
          (∀ a : Fin s, ∀ q : Fin r₂, Q q (e a) = 0) ∧
          (∀ a : Fin s, ∀ φ ∈ L, φ (e a) = 0) ∧
          (∀ (a b : Fin s), a.1 < b.1 →
            (∀ j : Fin (r₃ + 1),
              cubicLin (C j) (e a) (e a) (e b) = 0 ∧ cubicQuad (C j) (e a) (e b) = 0) ∧
            (∀ q : Fin r₂, (Q q).polar (e a) (e b) = 0)) := by
    intro s
    induction s with
    | zero =>
      intro _
      exact Or.inr ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ s ih =>
      intro hs
      rcases ih (by omega) with hsol | ⟨e, hClast, hCinit, hQe, hLe, hpair⟩
      · exact Or.inl hsol
      · have hs3 : s ≤ 3 := by omega
        let Q_extra : Fin (3 * (r₃ + 1)) → PolarizedQuadForm ℚ_[2] V := fun idx =>
          let p := finProdFinEquiv.symm idx
          if h : p.1.1 < s then cubicQuad (C p.2) (e ⟨p.1.1, h⟩)
          else PolarizedQuadForm.zero ℚ_[2] V
        let Q_all : Fin (3 * (r₃ + 1) + r₂) → PolarizedQuadForm ℚ_[2] V :=
          Fin.addCases Q_extra Q
        let L_cub : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
          (List.finRange s).flatMap fun a =>
            (List.finRange (r₃ + 1)).map fun j => cubicLin (C j) (e a) (e a)
        let L_quad : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
          (List.finRange s).flatMap fun a =>
            (List.finRange r₂).map fun q => (Q q).polar (e a)
        let L_all : List (V →ₗ[ℚ_[2]] ℚ_[2]) := L ++ L_cub ++ L_quad
        have hL_all_len : L_all.length ≤ 3 * (r₃ + 1) + 3 * r₂ + r₁ := by
          have hc : L_cub.length = s * (r₃ + 1) := by simp [L_cub, List.length_flatMap]
          have hq : L_quad.length = s * r₂ := by simp [L_quad, List.length_flatMap]
          simp only [L_all, List.length_append, hc, hq]
          nlinarith
        obtain ⟨v, hv0, hvC, hvQ, hvL⟩ := hB hn C_init Q_all L_all hL_all_len
        have hvQ_orig : ∀ q : Fin r₂, Q q v = 0 := fun q => by
          simpa [Q_all] using hvQ (Fin.natAdd (3 * (r₃ + 1)) q)
        have hvQ_cub : ∀ (a : Fin s) (j : Fin (r₃ + 1)), cubicQuad (C j) (e a) v = 0 := by
          intro a j
          let p : Fin 3 × Fin (r₃ + 1) := (⟨a.1, lt_of_lt_of_le a.2 hs3⟩, j)
          have h := hvQ (Fin.castAdd r₂ (finProdFinEquiv p))
          simp only [Q_all, Fin.addCases_left, Q_extra, Equiv.symm_apply_apply] at h
          have ha_lt : p.1.1 < s := a.2
          simpa [p, ha_lt] using h
        have hvL_orig : ∀ φ ∈ L, φ v = 0 := fun φ hφ =>
          hvL φ (by simp [L_all, hφ])
        have hvL_cub : ∀ (a : Fin s) (j : Fin (r₃ + 1)), cubicLin (C j) (e a) (e a) v = 0 := by
          intro a j
          apply hvL (cubicLin (C j) (e a) (e a))
          have hmem : cubicLin (C j) (e a) (e a) ∈ L_cub := by
            simp only [L_cub, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨a, j, rfl⟩
          simp [L_all, hmem]
        have hvL_quad : ∀ (a : Fin s) (q : Fin r₂), (Q q).polar (e a) v = 0 := by
          intro a q
          apply hvL ((Q q).polar (e a))
          have hmem : (Q q).polar (e a) ∈ L_quad := by
            simp only [L_quad, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨a, q, rfl⟩
          simp [L_all, hmem]
        by_cases hlast : cubicEval C_last v = 0
        · refine Or.inl ⟨v, hv0, ?_, hvQ_orig, hvL_orig⟩
          intro j
          refine Fin.lastCases hlast (fun j' => hvC j') j
        · refine Or.inr ⟨Fin.snoc e v, ?_, ?_, ?_, ?_, ?_⟩
          · intro a
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hlast
            · simpa [Fin.snoc_castSucc] using hClast a'
          · intro a j
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvC j
            · simpa [Fin.snoc_castSucc] using hCinit a' j
          · intro a q
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvQ_orig q
            · simpa [Fin.snoc_castSucc] using hQe a' q
          · intro a φ hφ
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · simpa [Fin.snoc_last] using hvL_orig φ hφ
            · simpa [Fin.snoc_castSucc] using hLe a' φ hφ
          · intro a b
            refine Fin.lastCases ?_ (fun a' => ?_) a
            · intro hab
              exfalso
              have : b.1 < s + 1 := b.2
              simp [Fin.last] at hab
              omega
            · refine Fin.lastCases ?_ (fun b' => ?_) b
              · intro _
                simp only [Fin.snoc_castSucc, Fin.snoc_last]
                exact ⟨fun j => ⟨hvL_cub a' j, hvQ_cub a' j⟩, fun q => hvL_quad a' q⟩
              · intro hab
                simp only [Fin.snoc_castSucc]
                have hab' : a'.1 < b'.1 := by simpa using hab
                exact hpair a' b' hab'
  rcases hbuild 4 (le_refl 4) with hsol | ⟨e, hClast, hCinit, hQe, hLe, hpair⟩
  · exact hsol
  · let lvl : Fin 4 → Fin 3 := fun a =>
      let r := (cubicEval C_last (e a)).valuation % 3
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
      have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
      ⟨r.toNat, by omega⟩
    obtain ⟨a₁, a₂, hne, hlvl⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt lvl (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
    have hmod_eq : ∀ x y : Fin 4, lvl x = lvl y →
        (cubicEval C_last (e x)).valuation % 3 = (cubicEval C_last (e y)).valuation % 3 := by
      intro x y hxy
      have hval : (lvl x).1 = (lvl y).1 := congr_arg Fin.val hxy
      dsimp [lvl] at hval
      have hx0 : 0 ≤ (cubicEval C_last (e x)).valuation % 3 := Int.emod_nonneg _ (by norm_num)
      have hy0 : 0 ≤ (cubicEval C_last (e y)).valuation % 3 := Int.emod_nonneg _ (by norm_num)
      omega
    have hordered : ∃ i₁ i₂ : Fin 4, i₁.1 < i₂.1 ∧
        (cubicEval C_last (e i₁)).valuation % 3 = (cubicEval C_last (e i₂)).valuation % 3 := by
      rcases lt_trichotomy a₁.1 a₂.1 with hlt | heq | hgt
      · exact ⟨a₁, a₂, hlt, hmod_eq a₁ a₂ hlvl⟩
      · exact (hne (Fin.ext heq)).elim
      · exact ⟨a₂, a₁, hgt, hmod_eq a₂ a₁ hlvl.symm⟩
    obtain ⟨i₁, i₂, hi_lt, hmod⟩ := hordered
    obtain ⟨t₁, t₂, ht_nz, ht_cub⟩ :=
      exists_dyadic_binary_cubic_zero (hClast i₁) (hClast i₂) hmod
    let x : V := t₁ • e i₁ + t₂ • e i₂
    have hei₂_ne : e i₂ ≠ 0 := fun h0 => hClast i₂ (by simp [h0])
    have h3_ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
    refine ⟨x, ?_, ?_, ?_, ?_⟩
    · intro hx0
      have h0 := linearIndependent_pair_of_cubicLin_zero C_last h3_ne (hClast i₁) hei₂_ne
        ((hpair i₁ i₂ hi_lt).1 (Fin.last r₃)).1 hx0
      rcases ht_nz with ht₁ | ht₂
      · exact ht₁ h0.1
      · exact ht₂ h0.2
    · intro j
      have hpj := (hpair i₁ i₂ hi_lt).1 j
      dsimp [x]
      rw [cubicEval_comb_of_orth (C j) hpj.1 hpj.2 t₁ t₂]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · change t₁ ^ 3 * cubicEval C_last (e i₁) + t₂ ^ 3 * cubicEval C_last (e i₂) = 0
        linear_combination ht_cub
      · change t₁ ^ 3 * cubicEval (C_init j') (e i₁) + t₂ ^ 3 * cubicEval (C_init j') (e i₂) = 0
        rw [hCinit i₁ j', hCinit i₂ j']
        ring
    · intro q
      dsimp [x]
      simp [(Q q).map_add_polar, (Q q).map_smul_sq, hQe i₁ q, hQe i₂ q, (hpair i₁ i₂ hi_lt).2 q]
    · intro φ hφ
      dsimp [x]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hLe i₁ φ hφ, hLe i₂ φ hφ]
      ring

/-- Recursive variable threshold `dyadicCQLThreshold r₃ r₂ r₁` obtained by applying Dumke's Lemma 6
`r₃` times down to `2 r₂ (r₂ + 1) + r₁`. -/
def dyadicCQLThreshold : ℕ → ℕ → ℕ → ℕ
  | 0, r₂, r₁ => 2 * r₂ * (r₂ + 1) + r₁
  | r₃ + 1, r₂, r₁ =>
      dyadicCQLThreshold r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁)

theorem cubicQuadLinBound_padic_two :
    ∀ (r₃ r₂ r₁ : ℕ), CubicQuadLinBound ℚ_[2] r₃ r₂ r₁ (dyadicCQLThreshold r₃ r₂ r₁)
  | 0, r₂, r₁ => cubicQuadLinBound_zero_padic_two r₂ r₁
  | r₃ + 1, r₂, r₁ =>
      cubicQuadLinBound_step_padic_two
        (cubicQuadLinBound_padic_two r₃ (3 * (r₃ + 1) + r₂) (3 * (r₃ + 1) + 3 * r₂ + r₁))

end DumkeCubicElimination

section ZahidSingleCubicElimination

/-- Symmetrized degree-1-in-`v` trilinear shift functional `(x, y) ↦ (v ↦ ∑_{perm} T(x, y, v))`. -/
def cubicLinSym {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : TrilinearForm K V) (x y : V) : V →ₗ[K] K :=
  cubicLin T x y + cubicLin T y x

@[simp]
lemma cubicLinSym_apply {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : TrilinearForm K V) (x y v : V) :
    cubicLinSym T x y v = cubicLin T x y v + cubicLin T y x v := rfl

lemma cubicEval_ternary_semi_diag {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : TrilinearForm K V) {g₀ g₁ g₂ : V}
    (h01 : cubicLin T g₀ g₀ g₁ = 0)
    (h02 : cubicLin T g₀ g₀ g₂ = 0)
    (h12 : cubicLin T g₁ g₁ g₂ = 0)
    (h012 : cubicLinSym T g₀ g₁ g₂ = 0)
    (x y z : K) :
    cubicEval T (x • g₀ + y • g₁ + z • g₂) =
      cubicEval T g₀ * x ^ 3 + cubicQuad T g₀ g₁ * (x * y ^ 2) + cubicEval T g₁ * y ^ 3 +
        (cubicQuad T g₀ g₂ * x + cubicQuad T g₁ g₂ * y) * z ^ 2 + cubicEval T g₂ * z ^ 3 := by
  simp only [cubicEval, cubicLinSym_apply, cubicLin_apply, cubicQuad_apply,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h01 h02 h12 h012 ⊢
  linear_combination x ^ 2 * y * h01 + x ^ 2 * z * h02 + y ^ 2 * z * h12 + x * y * z * h012

lemma linearIndependent_triple_of_cubicLin_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (T : TrilinearForm K V) (h3 : (3 : K) ≠ 0)
    {g₀ g₁ g₂ : V}
    (hc₀ : cubicEval T g₀ ≠ 0) (hc₁ : cubicEval T g₁ ≠ 0) (hc₂ : cubicEval T g₂ ≠ 0)
    (h01 : cubicLin T g₀ g₀ g₁ = 0)
    (h02 : cubicLin T g₀ g₀ g₂ = 0)
    (h12 : cubicLin T g₁ g₁ g₂ = 0)
    {x y z : K} (hcomb : x • g₀ + y • g₁ + z • g₂ = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have happ : cubicLin T g₀ g₀ (x • g₀ + y • g₁ + z • g₂) = 0 := by
    rw [hcomb, map_zero]
  have hself : cubicLin T g₀ g₀ g₀ = 3 * cubicEval T g₀ := by
    dsimp [cubicLin, cubicEval]; ring
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, h01, h02, hself] at happ
  simp only [mul_zero, add_zero] at happ
  have hx : x = 0 := (mul_eq_zero.mp happ).resolve_right (mul_ne_zero h3 hc₀)
  subst hx
  simp only [zero_smul, zero_add] at hcomb
  have hg₂_ne : g₂ ≠ 0 := fun h => hc₂ (by simp [h])
  have hyz := linearIndependent_pair_of_cubicLin_zero T h3 hc₁ hg₂_ne h12 hcomb
  exact ⟨rfl, hyz.1, hyz.2⟩

private lemma exists_dyadic_skew_binary_unit_zero (u₀ u₁ : ℤ_[2])
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (b : ℚ_[2]) (hb : 1 < ‖b‖ ∨ ‖b‖ < 1) :
    ∃ X Y : ℚ_[2], Y ≠ 0 ∧ (u₀ : ℚ_[2]) * X ^ 3 + b * X * Y ^ 2 + (u₁ : ℚ_[2]) * Y ^ 3 = 0 := by
  have h3_norm : ‖(3 : ℤ_[2])‖ = 1 :=
    (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
  rcases hb with hgt | hlt
  · have hb_ne : b ≠ 0 := fun h => by simp [h] at hgt; linarith
    let v : ℤ := b.valuation
    have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    have hb_norm : ‖b‖ = (2 : ℝ) ^ (-v) := by
      simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hb_ne)
    have hv_neg : v < 0 := by
      by_contra hge
      have hge' : 0 ≤ v := le_of_not_gt hge
      have hle : (2 : ℝ) ^ (-v) ≤ (2 : ℝ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [← hb_norm, zpow_zero] at hle
      linarith
    let s : ℕ := (-v).toNat
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hs_eq : (s : ℤ) = -v := by dsimp [s]; omega
    let ub_q : ℚ_[2] := (2 : ℚ_[2]) ^ (-v) * b
    have hub_q_norm : ‖ub_q‖ = 1 := by
      rw [norm_mul, norm_zpow, h2_norm, hb_norm, inv_zpow,
        inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
    let ub : ℤ_[2] := ⟨ub_q, le_of_eq hub_q_norm⟩
    have hub_norm : ‖ub‖ = 1 := by rw [← PadicInt.norm_coe]; exact hub_q_norm
    let c₃ : ℤ_[2] := (2 : ℤ_[2]) ^ (3 * s) * u₀
    have hc₃_lt : ‖c₃‖ < 1 := by
      have h2z : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by simpa using (PadicInt.norm_p (p := 2))
      rw [norm_mul, norm_pow, h2z, hu₀, mul_one]
      have hpow_le : (1 / 2 : ℝ) ^ (3 * s) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    let P : Polynomial ℤ_[2] := Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C ub * Polynomial.X +
      Polynomial.C u₁
    have hP_eval : ‖P.eval 1‖ < 1 := by
      have he : P.eval 1 = c₃ + (ub + u₁) := by simp [P]; ring
      rw [he]
      have hsum : ‖ub + u₁‖ < 1 :=
        lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half ub u₁ hub_norm hu₁) (by norm_num)
      exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hc₃_lt hsum)
    have hP_deriv : ‖P.derivative.eval 1‖ = 1 := by
      have hd : P.derivative.eval 1 = ub + (3 : ℤ_[2]) * c₃ := by simp [P]; ring
      have h3c : ‖(3 : ℤ_[2]) * c₃‖ < ‖ub‖ := by
        rw [norm_mul, h3_norm, one_mul, hub_norm]; exact hc₃_lt
      rw [hd, PadicInt.norm_add_eq_max_of_ne (ne_of_gt h3c), max_eq_left (le_of_lt h3c), hub_norm]
    have hhensel : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by rw [hP_deriv]; linarith
    obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P 1 (Or.inl hhensel)
    have hz_eq : c₃ * z ^ 3 + ub * z + u₁ = 0 := by simpa [P] using hz
    refine ⟨(2 : ℚ_[2]) ^ s * (z : ℚ_[2]), 1, one_ne_zero, ?_⟩
    have hpow_s : (2 : ℚ_[2]) ^ s = (2 : ℚ_[2]) ^ (-v) := by
      rw [← hs_eq, zpow_natCast]
    have hub_coe : (ub : ℚ_[2]) = (2 : ℚ_[2]) ^ s * b := by
      change (2 : ℚ_[2]) ^ (-v) * b = (2 : ℚ_[2]) ^ s * b
      rw [hpow_s]
    have hc₃_coe : (c₃ : ℚ_[2]) = ((2 : ℚ_[2]) ^ s) ^ 3 * (u₀ : ℚ_[2]) := by
      dsimp [c₃]; rw [mul_comm 3 s, pow_mul]; norm_cast
    have hcoe0 : ((c₃ * z ^ 3 + ub * z + u₁ : ℤ_[2]) : ℚ_[2]) = 0 := by
      rw [hz_eq, PadicInt.coe_zero]
    push_cast at hcoe0
    rw [hc₃_coe, hub_coe] at hcoe0
    linear_combination hcoe0
  · let bz : ℤ_[2] := ⟨b, le_of_lt hlt⟩
    have hbz_lt : ‖bz‖ < 1 := by rw [← PadicInt.norm_coe]; exact hlt
    let P : Polynomial ℤ_[2] :=
      Polynomial.C u₀ * Polynomial.X ^ 3 + Polynomial.C bz * Polynomial.X + Polynomial.C u₁
    have hP_eval : ‖P.eval 1‖ < 1 := by
      have he : P.eval 1 = (u₀ + u₁) + bz := by simp [P]; ring
      rw [he]
      have hsum : ‖u₀ + u₁‖ < 1 :=
        lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half u₀ u₁ hu₀ hu₁) (by norm_num)
      exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt hsum hbz_lt)
    have hP_deriv : ‖P.derivative.eval 1‖ = 1 := by
      have hd : P.derivative.eval 1 = (3 : ℤ_[2]) * u₀ + bz := by simp [P]; ring
      have h3u : ‖(3 : ℤ_[2]) * u₀‖ = 1 := by rw [norm_mul, h3_norm, hu₀, mul_one]
      have hlt' : ‖bz‖ < ‖(3 : ℤ_[2]) * u₀‖ := by rw [h3u]; exact hbz_lt
      rw [hd, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt'), max_eq_left (le_of_lt hlt'), h3u]
    have hhensel : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by rw [hP_deriv]; linarith
    obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P 1 (Or.inl hhensel)
    have hz_eq : u₀ * z ^ 3 + bz * z + u₁ = 0 := by simpa [P] using hz
    refine ⟨(z : ℚ_[2]), 1, one_ne_zero, ?_⟩
    have hcoe0 : ((u₀ * z ^ 3 + bz * z + u₁ : ℤ_[2]) : ℚ_[2]) = 0 := by
      rw [hz_eq, PadicInt.coe_zero]
    push_cast at hcoe0
    change (u₀ : ℚ_[2]) * (z : ℚ_[2]) ^ 3 + (bz : ℚ_[2]) * (z : ℚ_[2]) * 1 ^ 2 +
      (u₁ : ℚ_[2]) * 1 ^ 3 = 0
    linear_combination hcoe0

/-- Every semi-diagonal ternary dyadic cubic form with equal mod-3 diagonal valuations has a
nontrivial zero over `ℚ_[2]` (Heath-Brown 2010, Section 4 over `ℚ_[2]`). -/
theorem exists_dyadic_ternary_semi_diag_zero {c₀ c₁ c₂ d₀₁ d₀₂ d₁₂ : ℚ_[2]}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hmod01 : c₀.valuation % 3 = c₁.valuation % 3)
    (hmod12 : c₁.valuation % 3 = c₂.valuation % 3) :
    ∃ x y z : ℚ_[2], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      c₀ * x ^ 3 + d₀₁ * (x * y ^ 2) + c₁ * y ^ 3 +
        (d₀₂ * x + d₁₂ * y) * z ^ 2 + c₂ * z ^ 3 = 0 := by
  have h2_ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  have h2_norm : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
  let r : ℤ := c₀.valuation % 3
  have hdecomp : ∀ c : ℚ_[2], c ≠ 0 → c.valuation % 3 = r →
      ∃ (k : ℤ) (u : ℤ_[2]), ‖u‖ = 1 ∧ (2 : ℚ_[2]) ^ (-k) ≠ 0 ∧
        c * ((2 : ℚ_[2]) ^ (-k)) ^ 3 = (2 : ℚ_[2]) ^ r * (u : ℚ_[2]) := by
    intro c hc hcr
    let v := c.valuation
    let uq : ℚ_[2] := (2 : ℚ_[2]) ^ (-v) * c
    have huq : ‖uq‖ = 1 := by
      have hcn : ‖c‖ = (2 : ℝ) ^ (-v) := by
        simpa using (Padic.norm_eq_zpow_neg_valuation (p := 2) hc)
      rw [norm_mul, norm_zpow, h2_norm, hcn, inv_zpow,
        inv_mul_cancel₀ (zpow_ne_zero _ (by norm_num))]
    let u : ℤ_[2] := ⟨uq, le_of_eq huq⟩
    have hu : ‖u‖ = 1 := by rw [← PadicInt.norm_coe]; exact huq
    have hc_eq : c = (2 : ℚ_[2]) ^ v * (u : ℚ_[2]) := by
      change c = (2 : ℚ_[2]) ^ v * ((2 : ℚ_[2]) ^ (-v) * c)
      rw [← mul_assoc, ← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero, one_mul]
    let k : ℤ := v / 3
    have hv_split : v + (-k + (-k + -k)) = r := by dsimp [k]; omega
    refine ⟨k, u, hu, zpow_ne_zero (-k) h2_ne, ?_⟩
    have hc3 : ((2 : ℚ_[2]) ^ (-k)) ^ 3 =
        (2 : ℚ_[2]) ^ (-k) * ((2 : ℚ_[2]) ^ (-k) * (2 : ℚ_[2]) ^ (-k)) := by ring
    rw [hc_eq, mul_right_comm, hc3, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne, ← zpow_add₀ h2_ne,
      hv_split]
  obtain ⟨k₀, u₀, hu₀, hs₀, heq₀⟩ := hdecomp c₀ hc₀ rfl
  obtain ⟨k₁, u₁, hu₁, hs₁, heq₁⟩ := hdecomp c₁ hc₁ hmod01.symm
  obtain ⟨k₂, u₂, hu₂, hs₂, heq₂⟩ := hdecomp c₂ hc₂ (hmod01.trans hmod12).symm
  let s₀ : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₀)
  let s₁ : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₁)
  let s₂ : ℚ_[2] := (2 : ℚ_[2]) ^ (-k₂)
  let b₀₁ : ℚ_[2] := (2 : ℚ_[2]) ^ (-r) * d₀₁ * s₀ * s₁ ^ 2
  let b₀₂ : ℚ_[2] := (2 : ℚ_[2]) ^ (-r) * d₀₂ * s₀ * s₂ ^ 2
  let b₁₂ : ℚ_[2] := (2 : ℚ_[2]) ^ (-r) * d₁₂ * s₁ * s₂ ^ 2
  have hlift :
      (∃ X Y Z : ℚ_[2], (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧
        (u₀ : ℚ_[2]) * X ^ 3 + b₀₁ * (X * Y ^ 2) + (u₁ : ℚ_[2]) * Y ^ 3 +
          (b₀₂ * X + b₁₂ * Y) * Z ^ 2 + (u₂ : ℚ_[2]) * Z ^ 3 = 0) →
      ∃ x y z : ℚ_[2], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
        c₀ * x ^ 3 + d₀₁ * (x * y ^ 2) + c₁ * y ^ 3 +
          (d₀₂ * x + d₁₂ * y) * z ^ 2 + c₂ * z ^ 3 = 0 := by
    rintro ⟨X, Y, Z, hnz, hzero⟩
    refine ⟨s₀ * X, s₁ * Y, s₂ * Z, ?_, ?_⟩
    · rcases hnz with hX | hY | hZ
      · exact Or.inl (mul_ne_zero hs₀ hX)
      · exact Or.inr (Or.inl (mul_ne_zero hs₁ hY))
      · exact Or.inr (Or.inr (mul_ne_zero hs₂ hZ))
    · have hr_cancel : (2 : ℚ_[2]) ^ r * (2 : ℚ_[2]) ^ (-r) = 1 := by
        rw [← zpow_add₀ h2_ne, add_neg_cancel, zpow_zero]
      calc c₀ * (s₀ * X) ^ 3 + d₀₁ * ((s₀ * X) * (s₁ * Y) ^ 2) + c₁ * (s₁ * Y) ^ 3 +
            (d₀₂ * (s₀ * X) + d₁₂ * (s₁ * Y)) * (s₂ * Z) ^ 2 + c₂ * (s₂ * Z) ^ 3
          = (c₀ * s₀ ^ 3) * X ^ 3 + ((2 : ℚ_[2]) ^ r * (2 : ℚ_[2]) ^ (-r)) * d₀₁ * s₀ * s₁ ^ 2 *
              (X * Y ^ 2) + (c₁ * s₁ ^ 3) * Y ^ 3 +
            (((2 : ℚ_[2]) ^ r * (2 : ℚ_[2]) ^ (-r)) * d₀₂ * s₀ * s₂ ^ 2 * X +
              ((2 : ℚ_[2]) ^ r * (2 : ℚ_[2]) ^ (-r)) * d₁₂ * s₁ * s₂ ^ 2 * Y) * Z ^ 2 +
            (c₂ * s₂ ^ 3) * Z ^ 3 := by
              rw [hr_cancel]; ring
        _ = (2 : ℚ_[2]) ^ r * ((u₀ : ℚ_[2]) * X ^ 3 + b₀₁ * (X * Y ^ 2) + (u₁ : ℚ_[2]) * Y ^ 3 +
              (b₀₂ * X + b₁₂ * Y) * Z ^ 2 + (u₂ : ℚ_[2]) * Z ^ 3) := by
              dsimp [s₀, s₁, s₂, b₀₁, b₀₂, b₁₂] at heq₀ heq₁ heq₂ ⊢
              rw [heq₀, heq₁, heq₂]; ring
        _ = 0 := by rw [hzero, mul_zero]
  apply hlift
  rcases lt_trichotomy ‖b₀₁‖ 1 with hlt01 | heq01 | hgt01
  · obtain ⟨X, Y, hY, h0⟩ := exists_dyadic_skew_binary_unit_zero u₀ u₁ hu₀ hu₁ b₀₁ (Or.inr hlt01)
    exact ⟨X, Y, 0, Or.inr (Or.inl hY), by linear_combination h0⟩
  · rcases lt_trichotomy ‖b₀₂‖ 1 with hlt02 | heq02 | hgt02
    · obtain ⟨X, Z, hZ, h0⟩ := exists_dyadic_skew_binary_unit_zero u₀ u₂ hu₀ hu₂ b₀₂ (Or.inr hlt02)
      exact ⟨X, 0, Z, Or.inr (Or.inr hZ), by linear_combination h0⟩
    · rcases lt_trichotomy ‖b₁₂‖ 1 with hlt12 | heq12 | hgt12
      · obtain ⟨Y, Z, hZ, h0⟩ :=
          exists_dyadic_skew_binary_unit_zero u₁ u₂ hu₁ hu₂ b₁₂ (Or.inr hlt12)
        exact ⟨0, Y, Z, Or.inr (Or.inr hZ), by linear_combination h0⟩
      · let z₀₁ : ℤ_[2] := ⟨b₀₁, le_of_eq heq01⟩
        let z₀₂ : ℤ_[2] := ⟨b₀₂, le_of_eq heq02⟩
        let z₁₂ : ℤ_[2] := ⟨b₁₂, le_of_eq heq12⟩
        have hz₀₁ : ‖z₀₁‖ = 1 := by rw [← PadicInt.norm_coe]; exact heq01
        have hz₀₂ : ‖z₀₂‖ = 1 := by rw [← PadicInt.norm_coe]; exact heq02
        have hz₁₂ : ‖z₁₂‖ = 1 := by rw [← PadicInt.norm_coe]; exact heq12
        let P : Polynomial ℤ_[2] :=
          Polynomial.C u₀ * Polynomial.X ^ 3 + Polynomial.C (z₀₁ + z₀₂) * Polynomial.X +
            Polynomial.C (u₁ + z₁₂ + u₂)
        have hP_eval : ‖P.eval 1‖ < 1 := by
          have he : P.eval 1 = ((u₀ + u₁) + (z₀₁ + z₀₂)) + (z₁₂ + u₂) := by simp [P]; ring
          rw [he]
          have h1 : ‖u₀ + u₁‖ < 1 :=
            lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half u₀ u₁ hu₀ hu₁) (by norm_num)
          have h2 : ‖z₀₁ + z₀₂‖ < 1 :=
            lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half z₀₁ z₀₂ hz₀₁ hz₀₂) (by norm_num)
          have h3 : ‖z₁₂ + u₂‖ < 1 :=
            lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half z₁₂ u₂ hz₁₂ hu₂) (by norm_num)
          have h12 : ‖(u₀ + u₁) + (z₀₁ + z₀₂)‖ < 1 :=
            lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt h1 h2)
          exact lt_of_le_of_lt (PadicInt.nonarchimedean _ _) (max_lt h12 h3)
        have hP_deriv : ‖P.derivative.eval 1‖ = 1 := by
          have hd : P.derivative.eval 1 = (3 : ℤ_[2]) * u₀ + (z₀₁ + z₀₂) := by simp [P]; ring
          have h3_norm : ‖(3 : ℤ_[2])‖ = 1 :=
            (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).mpr (by decide)
          have h3u : ‖(3 : ℤ_[2]) * u₀‖ = 1 := by rw [norm_mul, h3_norm, hu₀, mul_one]
          have hsum : ‖z₀₁ + z₀₂‖ < ‖(3 : ℤ_[2]) * u₀‖ := by
            rw [h3u]
            exact lt_of_le_of_lt (dyadic_unit_add_unit_norm_le_half z₀₁ z₀₂ hz₀₁ hz₀₂) (by norm_num)
          rw [hd, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsum), max_eq_left (le_of_lt hsum), h3u]
        have hhensel : ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2 := by rw [hP_deriv]; linarith
        obtain ⟨z, hz, _⟩ := dumke_hensel_lemma P 1 (Or.inl hhensel)
        have hz_eq : u₀ * z ^ 3 + (z₀₁ + z₀₂) * z + (u₁ + z₁₂ + u₂) = 0 := by simpa [P] using hz
        refine ⟨(z : ℚ_[2]), 1, 1, Or.inr (Or.inl one_ne_zero), ?_⟩
        have hcoe0 : ((u₀ * z ^ 3 + (z₀₁ + z₀₂) * z + (u₁ + z₁₂ + u₂) : ℤ_[2]) : ℚ_[2]) = 0 := by
          rw [hz_eq, PadicInt.coe_zero]
        push_cast at hcoe0
        change (u₀ : ℚ_[2]) * (z : ℚ_[2]) ^ 3 + (z₀₁ : ℚ_[2]) * ((z : ℚ_[2]) * 1 ^ 2) +
          (u₁ : ℚ_[2]) * 1 ^ 3 + ((z₀₂ : ℚ_[2]) * (z : ℚ_[2]) + (z₁₂ : ℚ_[2]) * 1) * 1 ^ 2 +
          (u₂ : ℚ_[2]) * 1 ^ 3 = 0
        linear_combination hcoe0
      · obtain ⟨Y, Z, hZ, h0⟩ :=
          exists_dyadic_skew_binary_unit_zero u₁ u₂ hu₁ hu₂ b₁₂ (Or.inl hgt12)
        exact ⟨0, Y, Z, Or.inr (Or.inr hZ), by linear_combination h0⟩
    · obtain ⟨X, Z, hZ, h0⟩ := exists_dyadic_skew_binary_unit_zero u₀ u₂ hu₀ hu₂ b₀₂ (Or.inl hgt02)
      exact ⟨X, 0, Z, Or.inr (Or.inr hZ), by linear_combination h0⟩
  · obtain ⟨X, Y, hY, h0⟩ := exists_dyadic_skew_binary_unit_zero u₀ u₁ hu₀ hu₁ b₀₁ (Or.inl hgt01)
    exact ⟨X, Y, 0, Or.inr (Or.inl hY), by linear_combination h0⟩

private noncomputable def bucketCubLins {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (T : TrilinearForm ℚ_[2] V) : List V → List (V →ₗ[ℚ_[2]] ℚ_[2])
  | [] => []
  | [g₀] => [cubicLin T g₀ g₀]
  | g₀ :: g₁ :: _ => [cubicLin T g₀ g₀, cubicLin T g₁ g₁, cubicLinSym T g₀ g₁]

private lemma bucketCubLins_length_le {V : Type*} [AddCommGroup V] [Module ℚ_[2] V]
    (T : TrilinearForm ℚ_[2] V) : ∀ B : List V, (bucketCubLins T B).length ≤ 3
  | [] => by simp [bucketCubLins]
  | [_] => by simp [bucketCubLins]
  | _ :: _ :: _ => by simp [bucketCubLins]

private structure CubicBucketInv {n r₂ : ℕ}
    (T : TrilinearForm ℚ_[2] (Fin n → ℚ_[2]))
    (Q : Fin r₂ → PolarizedQuadForm ℚ_[2] (Fin n → ℚ_[2]))
    (L : List ((Fin n → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]))
    (m : ℤ) (B : List (Fin n → ℚ_[2])) : Prop where
  len_le : B.length ≤ 2
  nz : ∀ g ∈ B, cubicEval T g ≠ 0
  val_mod : ∀ g ∈ B, (cubicEval T g).valuation % 3 = m
  quad_zero : ∀ g ∈ B, ∀ q : Fin r₂, Q q g = 0
  lin_zero : ∀ g ∈ B, ∀ φ ∈ L, φ g = 0
  pair_orth : ∀ g₀ g₁, B = [g₀, g₁] →
    cubicLin T g₀ g₀ g₁ = 0 ∧ ∀ q : Fin r₂, (Q q).polar g₀ g₁ = 0

/-- **Zahid's Single-Cubic Elimination Lemma over `ℚ_[2]`** (Zahid 2009 / Dumke 2014 Lemma 2 at
`r₃ = 1`): `V₃(1, r₂, r₁; 2) ≤ 2 r₂ (r₂ + 1) + 9 + 6 r₂ + r₁`. -/
theorem cubicQuadLinBound_one_padic_two (r₂ r₁ : ℕ) :
    CubicQuadLinBound ℚ_[2] 1 r₂ r₁ (2 * r₂ * (r₂ + 1) + 9 + 6 * r₂ + r₁) := by
  intro n hn C Q L hL
  let V := Fin n → ℚ_[2]
  let T : TrilinearForm ℚ_[2] V := C 0
  have h3_ne : (3 : ℚ_[2]) ≠ 0 := by norm_num
  have finish_bucket :
      ∀ (m : ℤ) (B : List V) (v : V),
        CubicBucketInv T Q L m B →
        B.length = 2 →
        cubicEval T v ≠ 0 →
        (cubicEval T v).valuation % 3 = m →
        (∀ q : Fin r₂, Q q v = 0) →
        (∀ φ ∈ L, φ v = 0) →
        (∀ φ ∈ bucketCubLins T B, φ v = 0) →
        (∀ g ∈ B, ∀ q : Fin r₂, (Q q).polar g v = 0) →
        ∃ x : V, x ≠ 0 ∧ (∀ j : Fin 1, cubicEval (C j) x = 0) ∧
          (∀ q : Fin r₂, Q q x = 0) ∧ (∀ φ ∈ L, φ x = 0) := by
    intro m B v hInv hlen hTv hvm hvQ hvL hvCub hvPol
    rcases B with _ | ⟨g₀, _ | ⟨g₁, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · obtain ⟨h01, hpol01⟩ := hInv.pair_orth g₀ g₁ rfl
      have hc₀ : cubicEval T g₀ ≠ 0 := hInv.nz g₀ (by simp)
      have hc₁ : cubicEval T g₁ ≠ 0 := hInv.nz g₁ (by simp)
      have hm₀ : (cubicEval T g₀).valuation % 3 = m := hInv.val_mod g₀ (by simp)
      have hm₁ : (cubicEval T g₁).valuation % 3 = m := hInv.val_mod g₁ (by simp)
      have h02 : cubicLin T g₀ g₀ v = 0 := hvCub _ (by simp [bucketCubLins])
      have h12 : cubicLin T g₁ g₁ v = 0 := hvCub _ (by simp [bucketCubLins])
      have h012 : cubicLinSym T g₀ g₁ v = 0 := hvCub _ (by simp [bucketCubLins])
      obtain ⟨a, b, c, hnz, hcub0⟩ :=
        exists_dyadic_ternary_semi_diag_zero
          (d₀₁ := cubicQuad T g₀ g₁) (d₀₂ := cubicQuad T g₀ v) (d₁₂ := cubicQuad T g₁ v)
          hc₀ hc₁ hTv (hm₀.trans hm₁.symm) (hm₁.trans hvm.symm)
      let w : V := a • g₀ + b • g₁ + c • v
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro hw0
        have h0 := linearIndependent_triple_of_cubicLin_zero T h3_ne hc₀ hc₁ hTv h01 h02 h12 hw0
        rcases hnz with ha | hb | hc
        · exact ha h0.1
        · exact hb h0.2.1
        · exact hc h0.2.2
      · intro j
        fin_cases j
        change cubicEval T w = 0
        dsimp [w]
        rw [cubicEval_ternary_semi_diag T h01 h02 h12 h012 a b c]
        exact hcub0
      · intro q
        dsimp [w]
        have hq0 : Q q g₀ = 0 := hInv.quad_zero g₀ (by simp) q
        have hq1 : Q q g₁ = 0 := hInv.quad_zero g₁ (by simp) q
        have hp02 : (Q q).polar g₀ v = 0 := hvPol g₀ (by simp) q
        have hp12 : (Q q).polar g₁ v = 0 := hvPol g₁ (by simp) q
        rw [(Q q).map_add_polar, (Q q).map_add_polar]
        simp only [(Q q).map_smul_sq, hq0, hq1, hvQ q, mul_zero, add_zero,
          map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hpol01 q, hp02, hp12]
      · intro φ hφ
        dsimp [w]
        rw [map_add, map_add, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hInv.lin_zero g₀ (by simp) φ hφ, hInv.lin_zero g₁ (by simp) φ hφ, hvL φ hφ]
        ring
    · simp at hlen
  have hAppendInv :
      ∀ (m : ℤ) (B : List V) (v : V),
        CubicBucketInv T Q L m B →
        B.length < 2 →
        cubicEval T v ≠ 0 →
        (cubicEval T v).valuation % 3 = m →
        (∀ q : Fin r₂, Q q v = 0) →
        (∀ φ ∈ L, φ v = 0) →
        (∀ φ ∈ bucketCubLins T B, φ v = 0) →
        (∀ g ∈ B, ∀ q : Fin r₂, (Q q).polar g v = 0) →
        CubicBucketInv T Q L m (B ++ [v]) := by
    intro m B v hInv hlt hTv hvm hvQ hvL hvCub hvPol
    refine
      { len_le := by simp; omega
        nz := fun g hg => by
          rcases List.mem_append.mp hg with hgB | hgv
          · exact hInv.nz g hgB
          · simp only [List.mem_singleton] at hgv; subst hgv; exact hTv
        val_mod := fun g hg => by
          rcases List.mem_append.mp hg with hgB | hgv
          · exact hInv.val_mod g hgB
          · simp only [List.mem_singleton] at hgv; subst hgv; exact hvm
        quad_zero := fun g hg q => by
          rcases List.mem_append.mp hg with hgB | hgv
          · exact hInv.quad_zero g hgB q
          · simp only [List.mem_singleton] at hgv; subst hgv; exact hvQ q
        lin_zero := fun g hg φ hφ => by
          rcases List.mem_append.mp hg with hgB | hgv
          · exact hInv.lin_zero g hgB φ hφ
          · simp only [List.mem_singleton] at hgv; subst hgv; exact hvL φ hφ
        pair_orth := ?_ }
    intro g₀ g₁ heq
    rcases B with _ | ⟨b₀, _ | _⟩
    · simp at heq
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl, _⟩ := heq
      exact ⟨hvCub _ (by simp [bucketCubLins]), fun q => hvPol b₀ (by simp) q⟩
    · simp at hlt
  have hloop :
      ∀ (fuel : ℕ) (B₀ B₁ B₂ : List V),
        B₀.length + B₁.length + B₂.length + fuel = 7 →
        CubicBucketInv T Q L 0 B₀ →
        CubicBucketInv T Q L 1 B₁ →
        CubicBucketInv T Q L 2 B₂ →
        ∃ x : V, x ≠ 0 ∧ (∀ j : Fin 1, cubicEval (C j) x = 0) ∧
          (∀ q : Fin r₂, Q q x = 0) ∧ (∀ φ ∈ L, φ x = 0) := by
    intro fuel
    induction fuel with
    | zero =>
      intro B₀ B₁ B₂ hsum h0 h1 h2
      exfalso
      have := h0.len_le; have := h1.len_le; have := h2.len_le
      omega
    | succ fuel ih =>
      intro B₀ B₁ B₂ hsum h0 h1 h2
      let allB : List V := B₀ ++ B₁ ++ B₂
      let L_cub : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
        bucketCubLins T B₀ ++ bucketCubLins T B₁ ++ bucketCubLins T B₂
      let L_pol : List (V →ₗ[ℚ_[2]] ℚ_[2]) :=
        allB.flatMap fun g => (List.finRange r₂).map fun q => (Q q).polar g
      let L_all : List (V →ₗ[ℚ_[2]] ℚ_[2]) := L ++ L_cub ++ L_pol
      have hallB_len : allB.length ≤ 6 := by
        simp only [allB, List.length_append]
        have := h0.len_le; have := h1.len_le; have := h2.len_le
        omega
      have hL_all_len : L_all.length ≤ 9 + 6 * r₂ + r₁ := by
        have hcub_le : L_cub.length ≤ 9 := by
          simp only [L_cub, List.length_append]
          have a0 := bucketCubLins_length_le T B₀
          have a1 := bucketCubLins_length_le T B₁
          have a2 := bucketCubLins_length_le T B₂
          omega
        have hpol_eq : L_pol.length = allB.length * r₂ := by
          simp [L_pol, List.length_flatMap]
        have hpol_le : L_pol.length ≤ 6 * r₂ := by
          rw [hpol_eq]; exact Nat.mul_le_mul_right r₂ hallB_len
        simp only [L_all, List.length_append]
        omega
      have hdim : 2 * r₂ * (r₂ + 1) + L_all.length < finrank ℚ_[2] V := by
        rw [Module.finrank_fin_fun]; omega
      obtain ⟨v, hv0, hvQ, hvL_all⟩ :=
        quadratic_linear_system_exists_zero (quadraticSystemBound_padic_two r₂) Q L_all hdim
      have hvL : ∀ φ ∈ L, φ v = 0 := fun φ hφ => hvL_all φ (by simp [L_all, hφ])
      have hvCub0 : ∀ φ ∈ bucketCubLins T B₀, φ v = 0 :=
        fun φ hφ => hvL_all φ (by simp [L_all, L_cub, hφ])
      have hvCub1 : ∀ φ ∈ bucketCubLins T B₁, φ v = 0 :=
        fun φ hφ => hvL_all φ (by simp [L_all, L_cub, hφ])
      have hvCub2 : ∀ φ ∈ bucketCubLins T B₂, φ v = 0 :=
        fun φ hφ => hvL_all φ (by simp [L_all, L_cub, hφ])
      have hvPol_all : ∀ g ∈ allB, ∀ q : Fin r₂, (Q q).polar g v = 0 := by
        intro g hg q
        apply hvL_all ((Q q).polar g)
        have hmem : (Q q).polar g ∈ L_pol := by
          simp only [L_pol, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨g, hg, q, rfl⟩
        simp [L_all, hmem]
      by_cases hTv : cubicEval T v = 0
      · exact ⟨v, hv0, fun j => by fin_cases j; exact hTv, hvQ, hvL⟩
      · let m := (cubicEval T v).valuation % 3
        have hm0 : 0 ≤ m := Int.emod_nonneg _ (by norm_num)
        have hm3 : m < 3 := Int.emod_lt_of_pos _ (by norm_num)
        have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm_cases with hm | hm | hm
        · by_cases hlen : B₀.length = 2
          · exact finish_bucket 0 B₀ v h0 hlen hTv hm hvQ hvL hvCub0
              (fun g hg => hvPol_all g (by simp [allB, hg]))
          · have hlt : B₀.length < 2 := by have := h0.len_le; omega
            exact ih (B₀ ++ [v]) B₁ B₂ (by simp; omega)
              (hAppendInv 0 B₀ v h0 hlt hTv hm hvQ hvL hvCub0
                (fun g hg => hvPol_all g (by simp [allB, hg]))) h1 h2
        · by_cases hlen : B₁.length = 2
          · exact finish_bucket 1 B₁ v h1 hlen hTv hm hvQ hvL hvCub1
              (fun g hg => hvPol_all g (by simp [allB, hg]))
          · have hlt : B₁.length < 2 := by have := h1.len_le; omega
            exact ih B₀ (B₁ ++ [v]) B₂ (by simp; omega) h0
              (hAppendInv 1 B₁ v h1 hlt hTv hm hvQ hvL hvCub1
                (fun g hg => hvPol_all g (by simp [allB, hg]))) h2
        · by_cases hlen : B₂.length = 2
          · exact finish_bucket 2 B₂ v h2 hlen hTv hm hvQ hvL hvCub2
              (fun g hg => hvPol_all g (by simp [allB, hg]))
          · have hlt : B₂.length < 2 := by have := h2.len_le; omega
            exact ih B₀ B₁ (B₂ ++ [v]) (by simp; omega) h0 h1
              (hAppendInv 2 B₂ v h2 hlt hTv hm hvQ hvL hvCub2
                (fun g hg => hvPol_all g (by simp [allB, hg])))
  have hempty : ∀ m : ℤ, CubicBucketInv T Q L m [] := fun m =>
    { len_le := by simp
      nz := by simp
      val_mod := by simp
      quad_zero := by simp
      lin_zero := by simp
      pair_orth := by simp }
  exact hloop 7 [] [] [] rfl (hempty 0) (hempty 1) (hempty 2)

/-- Improved dyadic cubic-quadratic-linear variable threshold combining Dumke's Lemma 6 down to
`r₃ = 1` with Zahid's single-cubic elimination (`cubicQuadLinBound_one_padic_two`).
In particular, `dyadicCQLBound 3 15 35 = 2216`. -/
def dyadicCQLBound : ℕ → ℕ → ℕ → ℕ
  | 0, r₂, r₁ => 2 * r₂ * (r₂ + 1) + r₁
  | 1, r₂, r₁ => 2 * r₂ * (r₂ + 1) + 9 + 6 * r₂ + r₁
  | r₃ + 2, r₂, r₁ =>
      dyadicCQLBound (r₃ + 1) (3 * (r₃ + 2) + r₂) (3 * (r₃ + 2) + 3 * r₂ + r₁)

theorem cubicQuadLinBound_improved_padic_two :
    ∀ (r₃ r₂ r₁ : ℕ), CubicQuadLinBound ℚ_[2] r₃ r₂ r₁ (dyadicCQLBound r₃ r₂ r₁)
  | 0, r₂, r₁ => cubicQuadLinBound_zero_padic_two r₂ r₁
  | 1, r₂, r₁ => cubicQuadLinBound_one_padic_two r₂ r₁
  | r₃ + 2, r₂, r₁ =>
      cubicQuadLinBound_step_padic_two
        (cubicQuadLinBound_improved_padic_two (r₃ + 1)
          (3 * (r₃ + 2) + r₂) (3 * (r₃ + 2) + 3 * r₂ + r₁))

end ZahidSingleCubicElimination

section QuadrilinearForms

/-- A `K`-quadrilinear form `V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K`, representing the homogeneous
quartic form `x ↦ M x x x x`. -/
abbrev QuadrilinearForm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V →ₗ[K] V →ₗ[K] K

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Homogeneous quartic evaluation `F(x) = M x x x x`. -/
def quarticEval (M : QuadrilinearForm K V) (x : V) : K := M x x x x

@[simp]
lemma quarticEval_zero (M : QuadrilinearForm K V) : quarticEval M 0 = 0 := by
  simp [quarticEval]

lemma quarticEval_smul (M : QuadrilinearForm K V) (a : K) (x : V) :
    quarticEval M (a • x) = a ^ 4 * quarticEval M x := by
  simp only [quarticEval, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Degree-1-in-`v` shift linear functional from a quadrilinear form. -/
def quarticLin (M : QuadrilinearForm K V) (x₁ x₂ x₃ : V) : V →ₗ[K] K where
  toFun v := M x₁ x₂ x₃ v + M x₁ x₂ v x₃ + M x₁ v x₂ x₃ + M v x₁ x₂ x₃
  map_add' v₁ v₂ := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma quarticLin_apply (M : QuadrilinearForm K V) (x₁ x₂ x₃ v : V) :
    quarticLin M x₁ x₂ x₃ v = M x₁ x₂ x₃ v + M x₁ x₂ v x₃ + M x₁ v x₂ x₃ + M v x₁ x₂ x₃ := rfl

/-- Degree-2-in-`v` shift polarized quadratic form from a quadrilinear form. -/
def quarticQuad (M : QuadrilinearForm K V) (x₁ x₂ : V) : PolarizedQuadForm K V where
  toFun v :=
    M x₁ x₂ v v + M x₁ v x₂ v + M x₁ v v x₂ + M v x₁ x₂ v + M v x₁ v x₂ + M v v x₁ x₂
  polar :=
    { toFun := fun v =>
        { toFun := fun w =>
            (M x₁ x₂ v w + M x₁ x₂ w v) + (M x₁ v x₂ w + M x₁ w x₂ v) +
            (M x₁ v w x₂ + M x₁ w v x₂) + (M v x₁ x₂ w + M w x₁ x₂ v) +
            (M v x₁ w x₂ + M w x₁ v x₂) + (M v w x₁ x₂ + M w v x₁ x₂)
          map_add' := fun w₁ w₂ => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c w => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v₁ v₂ => by
        ext w; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c v => by
        ext w
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]
        ring }
  map_smul_sq a v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  map_add_polar v w := by
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring

@[simp]
lemma quarticQuad_apply (M : QuadrilinearForm K V) (x₁ x₂ v : V) :
    quarticQuad M x₁ x₂ v =
      M x₁ x₂ v v + M x₁ v x₂ v + M x₁ v v x₂ + M v x₁ x₂ v + M v x₁ v x₂ + M v v x₁ x₂ := rfl

/-- Degree-3-in-`v` shift trilinear cubic form from a quadrilinear form. -/
def quarticCubic (M : QuadrilinearForm K V) (x₁ : V) : TrilinearForm K V where
  toFun v₁ :=
    { toFun := fun v₂ =>
        { toFun := fun v₃ => M x₁ v₁ v₂ v₃ + M v₁ x₁ v₂ v₃ + M v₁ v₂ x₁ v₃ + M v₁ v₂ v₃ x₁
          map_add' := fun a b => by simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c a => by
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun a b => by
        ext v₃; simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
      map_smul' := fun c a => by
        ext v₃
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, RingHom.id_apply]; ring }
  map_add' a b := by
    ext v₂ v₃
    simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  map_smul' c a := by
    ext v₂ v₃
    simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      smul_eq_mul, RingHom.id_apply]; ring

@[simp]
lemma quarticCubic_eval (M : QuadrilinearForm K V) (x₁ v : V) :
    cubicEval (quarticCubic M x₁) v = M x₁ v v v + M v x₁ v v + M v v x₁ v + M v v v x₁ := rfl

lemma quarticEval_add (M : QuadrilinearForm K V) (y v : V) :
    quarticEval M (y + v) =
      quarticEval M y + quarticLin M y y y v + quarticQuad M y y v +
        cubicEval (quarticCubic M y) v + quarticEval M v := by
  simp only [quarticEval, quarticLin_apply, quarticQuad_apply, quarticCubic_eval,
    map_add, LinearMap.add_apply]
  ring

/-- Four-variable coordinate-product quadrilinear form `x ↦ r * x i₀ * x i₁ * x i₂ * x i₃`. -/
def monoQuadrilinear {σ : Type*} (r : K) (i₀ i₁ i₂ i₃ : σ) :
    QuadrilinearForm K (σ → K) :=
  let π := fun i : σ => LinearMap.proj (R := K) (φ := fun _ : σ => K) i
  (π i₀).smulRight ((π i₁).smulRight ((π i₂).smulRight (r • π i₃)))

lemma quarticEval_monoQuadrilinear {σ : Type*} (r : K) (i₀ i₁ i₂ i₃ : σ) (x : σ → K) :
    quarticEval (monoQuadrilinear r i₀ i₁ i₂ i₃) x = r * (x i₀ * x i₁ * x i₂ * x i₃) := by
  simp only [quarticEval, monoQuadrilinear, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma finsupp_prod_pow_eq_list {σ : Type*} [DecidableEq σ] (d : σ →₀ ℕ) :
    ∃ L : List σ, L.length = d.degree ∧
      ∀ x : σ → K, (d.prod fun i k => (x i) ^ k) = (L.map x).prod := by
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨[], ?_, fun _ => by simp⟩
    simp [Finsupp.degree]
  | single_add a b f ha hb ih =>
    obtain ⟨Lf, hlen, hprod⟩ := ih
    refine ⟨List.replicate b a ++ Lf, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, map_add, Finsupp.degree_single, hlen]
    · intro x
      have hs : ((Finsupp.single a b).prod fun i k => (x i) ^ k) = (x a) ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hs, hprod x, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate]

/-- **MvPolynomial-to-Quadrilinear Bridge**:
every homogeneous degree-4 multivariate polynomial `F : MvPolynomial σ K` (`F.IsHomogeneous 4`)
admits a quadrilinear form `M` on `σ → K` such that `MvPolynomial.eval x F = quarticEval M x` for
all `x : σ → K`. -/
theorem exists_quadrilinear_of_isHomogeneous_four {σ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ K) (hF : F.IsHomogeneous 4) :
    ∃ M : QuadrilinearForm K (σ → K), ∀ x : σ → K, MvPolynomial.eval x F = quarticEval M x := by
  induction hF using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    exact ⟨0, fun x => by simp [quarticEval]⟩
  | add p q _ _ ihp ihq =>
    obtain ⟨Mp, hMp⟩ := ihp
    obtain ⟨Mq, hMq⟩ := ihq
    refine ⟨Mp + Mq, fun x => ?_⟩
    simp [quarticEval, hMp x, hMq x]
  | monomial d r hd =>
    have hdeg : d.degree = 4 := by
      rwa [Finsupp.degree_eq_weight_one]
    obtain ⟨L, hL_len, hL_prod⟩ := finsupp_prod_pow_eq_list (K := K) d
    rw [hdeg] at hL_len
    rcases L with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | _⟩⟩⟩⟩
    · simp at hL_len
    · simp at hL_len
    · simp at hL_len
    · simp at hL_len
    · refine ⟨monoQuadrilinear r i₀ i₁ i₂ i₃, fun x => ?_⟩
      rw [MvPolynomial.eval_monomial, hL_prod x, quarticEval_monoQuadrilinear]
      simp [mul_assoc]
    · simp at hL_len

end QuadrilinearForms

end TruthMines.Results.PadicQuarticArtinBounds
