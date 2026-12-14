import TruthMines.PlanarJacobianCremona.InfiniteCenterExclusion

/-!
# Double-Infinity Two-Sided Cremona Exclusions (`Case B2 Φ × Non-Automorphism Ψ ∈ Cr₂(K)`)

In `ArbitraryCremonaExclusion.lean` and `InfiniteCenterExclusion.lean`, we eliminated:
1. All finite-center `Φ ∈ Cr₂(K)` composed with arbitrary-depth `Ψ ∈ Cr₂(K)` on all curves;
2. All arbitrary-depth `Φ ∈ Cr₂(K)` (including 100% of infinite-center Case B2) composed with
   arbitrary-depth `Ψ ∈ Aut(𝔸²_K)` on all curves;
3. All arbitrary-depth two-sided `Φ, Ψ ∈ Cr₂(K)` (including simultaneous Case B2 `Φ ∉ Aut` and
   `Ψ ∉ Aut`) on all non-collinear conic / quadratic curves (`deg p ≤ 2, deg q ≤ 2`).

In this module we attack the remaining **double-infinity regime** (`deg(v p - u q) ≥ 3`,
infinite-center Case B2 `Φ ∈ Cr₂(K) \ Aut(𝔸²_K)`, and non-automorphism `Ψ ∈ Cr₂(K) \ Aut(𝔸²_K)`):

1. **Canonical Base-Change of Arbitrary 2D Cremona Transformations (`baseChangeCremona`)**:
   every `φ : K(x, y) ≃ₐ[K] K(x, y)` in `Cr₂(K)` extends canonically to
   `baseChangeCremona L φ : L(x, y) ≃ₐ[L] L(x, y)` in `Cr₂(L)` for any field extension `L / K`
   (in particular `L = AlgebraicClosure K`), commuting with the fraction-field embedding `liftF`.
2. **Cleared-Denominator Rational Substitution Jacobian Identity (`cleared_jacobianBracket_aeval_div`)**:
   pure polynomial chain-rule identity `D³ [G₁, G₂] = ([F₁, F₂])(Ax/D, Ay/D) · numJac(D, Ax, Ay)`
   whenever `Fᵢ(Ax/D, Ay/D) = Gᵢ`.
3. **Fibered / Ruling-Supported Pre-Cremona × Arbitrary-Depth Post-Cremona Exclusion**:
   for **every** non-collinear curve `(p, q)` of **any** degree (smooth or singular), **every**
   pre-Cremona `Φ ∈ Cr₂(K)` whose inverse `(x₀, y₀)` has poles and Jacobian divisor supported on
   `{γ = 0} ∪ ⋃_j {w = α_j}` (followed by any `Θ ∈ Aut(𝔸²_K)`), and **every** arbitrary-depth
   post-Cremona `Ψ ∈ Cr₂(K)`, `F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair.
4. **Unconditional Invertible Laurent Monomial (`GL₂(ℤ)`) × Arbitrary-Depth `Ψ ∈ Cr₂(K)` Exclusion**:
   completely resolves all two-sided compositions where the pre-map is any invertible Laurent
   monomial blow-up `(x^a y^b, x^c y^d)` (`ad - bc = ±1`, including all positive-discrepancy
   Case B2 infinite-center blow-ups such as `(1/x, x³ y)`) pre-composed with any
   `Θ ∈ Aut(𝔸²_K)` and post-composed with **any** `Ψ ∈ Cr₂(K)` of arbitrary depth.
5. **Unconditional Ruling-Preserving de Jonquières (`Jonq_w(K)`) × Arbitrary-Depth `Ψ ∈ Cr₂(K)`
   Exclusion**:
   unifies our finite-center theorem (`d(w) ≠ 0`) and our fibered double-infinity theorem
   (`d(w) = 0`, where `D = γ c(w) r₂(w)` and `numJac = γ b(w) c(w)² r₂(w) (r₁ r₂' - r₁' r₂)`)
   to eliminate **100%** of ruling-preserving de Jonquières Cremona transformations
   `((a(w) γ + b(w)) / (c(w) γ + d(w)), r₁(w) / r₂(w))` pre-composed with any `Θ ∈ Aut(𝔸²_K)`
   and post-composed with **any** `Ψ ∈ Cr₂(K)` across all curves of all degrees, accompanied by
   the explicit non-monomial Case B2 de Jonquières witness `(γ, w) ↦ ((w² γ + 1) / γ, w)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

/-! ### 1. Cleared-Denominator Rational Substitution Jacobian Identity -/

section ClearedRationalSubstitutionJacobian

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Cleared-denominator Jacobian numerator of `(Ax / D, Ay / D)`:
equals `D³ · [Ax / D, Ay / D]`. -/
noncomputable def numJac (D Ax Ay : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  D * jacobianBracket Ax Ay - Ax * jacobianBracket D Ay - Ay * jacobianBracket Ax D

omit [IsDomain R] in
theorem numJac_eq_det (D Ax Ay : MvPolynomial (Fin 2) R) :
    D * numJac D Ax Ay =
      (D * pderiv 0 Ax - Ax * pderiv 0 D) * (D * pderiv 1 Ay - Ay * pderiv 1 D) -
      (D * pderiv 1 Ax - Ax * pderiv 1 D) * (D * pderiv 0 Ay - Ay * pderiv 0 D) := by
  unfold numJac jacobianBracket
  ring

omit [IsDomain R] in
theorem pderiv_pow_mvPoly (D : MvPolynomial (Fin 2) R) (j : Fin 2) (k : ℕ) :
    pderiv j (D ^ k) = (k : MvPolynomial (Fin 2) R) * D ^ (k - 1) * pderiv j D := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [pow_succ, Derivation.leibniz, ih]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, smul_eq_mul]
      have hpow : D ^ (m + 1) = D ^ m * D := pow_succ D m
      rw [hpow]
      ring

/-- Structural rational-substitution chain rule for `MvPolynomial.aeval ![am Ax / am D, am Ay / am D]`. -/
theorem exists_cleared_pderiv_aeval_div {Ax Ay D : MvPolynomial (Fin 2) R} (hD : D ≠ 0)
    (F : MvPolynomial (Fin 2) R) :
    let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    let ev := MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    ∃ (k : ℕ) (N : MvPolynomial (Fin 2) R),
      ev F = am N / (am D) ^ k ∧
      ∀ j : Fin 2,
        (am D * am (pderiv j N) - (k : FractionRing (MvPolynomial (Fin 2) R)) *
            am N * am (pderiv j D)) / (am D) ^ (k + 1) =
          ev (pderiv 0 F) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
          ev (pderiv 1 F) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) := by
  intro am ev
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_, ?_⟩
    · simp only [ev, MvPolynomial.aeval_C, pow_zero, div_one]
      rfl
    · intro j
      simp
  | add F₁ F₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, N₁, hev₁, hd₁⟩
    rcases ih₂ with ⟨k₂, N₂, hev₂, hd₂⟩
    refine ⟨k₁ + k₂, N₁ * D ^ k₂ + N₂ * D ^ k₁, ?_, ?_⟩
    · rw [map_add, hev₁, hev₂, map_add, map_mul, map_mul, map_pow, map_pow]
      have hD1 : (am D) ^ k₁ ≠ 0 := pow_ne_zero k₁ hDF
      have hD2 : (am D) ^ k₂ ≠ 0 := pow_ne_zero k₂ hDF
      have hD12 : (am D) ^ (k₁ + k₂) = (am D) ^ k₁ * (am D) ^ k₂ := pow_add (am D) k₁ k₂
      rw [hD12]
      field_simp [hD1, hD2]
    · intro j
      have hrhs : ev (pderiv 0 (F₁ + F₂)) *
            ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
          ev (pderiv 1 (F₁ + F₂)) *
            ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) =
          (ev (pderiv 0 F₁) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
            ev (pderiv 1 F₁) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2)) +
          (ev (pderiv 0 F₂) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
            ev (pderiv 1 F₂) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2)) := by
        simp only [map_add]
        ring
      rw [hrhs, ← hd₁ j, ← hd₂ j]
      rw [Derivation.map_add, Derivation.leibniz, Derivation.leibniz,
        pderiv_pow_mvPoly D j k₂, pderiv_pow_mvPoly D j k₁]
      simp only [smul_eq_mul, map_add, map_mul, map_pow, map_natCast, Nat.cast_add]
      have hD1 : (am D) ^ (k₁ + 1) ≠ 0 := pow_ne_zero _ hDF
      have hD2 : (am D) ^ (k₂ + 1) ≠ 0 := pow_ne_zero _ hDF
      have hD12 : (am D) ^ (k₁ + k₂ + 1) ≠ 0 := pow_ne_zero _ hDF
      have hpow1 : (am D) * (am D) ^ (k₁ - 1) =
          if k₁ = 0 then (am D) else (am D) ^ k₁ := by
        split_ifs with hk₁
        · subst hk₁; simp
        · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₁)]
      have hpow2 : (am D) * (am D) ^ (k₂ - 1) =
          if k₂ = 0 then (am D) else (am D) ^ k₂ := by
        split_ifs with hk₂
        · subst hk₂; simp
        · rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₂)]
      rw [div_add_div _ _ hD1 hD2, div_eq_div_iff hD12 (mul_ne_zero hD1 hD2)]
      cases k₁ with
      | zero =>
        cases k₂ with
        | zero => simp; ring
        | succ m₂ =>
          simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_zero, mul_one,
            pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
      | succ m₁ =>
        cases k₂ with
        | zero =>
          simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, pow_zero, mul_one,
            pow_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
        | succ m₂ =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          have e1 : (am D) ^ (m₁ + 1 + (m₂ + 1) + 1) =
              (am D) ^ m₁ * (am D) ^ m₂ * (am D) ^ 3 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have e2 : (am D) ^ (m₁ + 1) = (am D) ^ m₁ * am D := pow_succ _ _
          have e3 : (am D) ^ (m₁ + 1 + 1) = (am D) ^ m₁ * (am D) ^ 2 := by
            rw [← pow_add]
          have e4 : (am D) ^ (m₂ + 1) = (am D) ^ m₂ * am D := pow_succ _ _
          have e5 : (am D) ^ (m₂ + 1 + 1) = (am D) ^ m₂ * (am D) ^ 2 := by
            rw [← pow_add]
          rw [e1, e2, e3, e4, e5]
          ring
  | mul_X F₁ i ih =>
    rcases ih with ⟨k₁, N₁, hev₁, hd₁⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨k₁ + 1, N₁ * Ax, ?_, ?_⟩
      · rw [map_mul, hev₁, show ev (X 0) = am Ax / am D by simp [ev],
          map_mul, pow_succ, div_mul_div_comm]
      · intro j
        have h00 : pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 1 :=
          pderiv_X_self 0
        have h10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
          rw [pderiv_X]; simp
        rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, h00, h10]
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add, map_add, map_mul,
          show ev (X 0) = am Ax / am D by simp [ev], Nat.cast_add, Nat.cast_one]
        have hcalc : (ev F₁ + am Ax / am D * ev (pderiv 0 F₁)) *
              ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
            (am Ax / am D * ev (pderiv 1 F₁)) *
              ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) =
            (ev (pderiv 0 F₁) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
              ev (pderiv 1 F₁) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2)) *
              (am Ax / am D) +
            ev F₁ * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) := by
          ring
        rw [hcalc, ← hd₁ j, hev₁]
        have hDk1 : (am D) ^ (k₁ + 1) ≠ 0 := pow_ne_zero _ hDF
        have hDk2 : (am D) ^ (k₁ + 1 + 1) ≠ 0 := pow_ne_zero _ hDF
        have hD2 : (am D) ^ 2 ≠ 0 := pow_ne_zero 2 hDF
        have hDk : (am D) ^ k₁ ≠ 0 := pow_ne_zero k₁ hDF
        rw [div_mul_div_comm, div_mul_div_comm,
          show (am D) ^ (k₁ + 1) * am D = (am D) ^ (k₁ + 2) from (pow_succ _ _).symm,
          show (am D) ^ k₁ * (am D) ^ 2 = (am D) ^ (k₁ + 2) from (pow_add _ _ _).symm,
          ← add_div]
        congr 1
        ring
    · refine ⟨k₁ + 1, N₁ * Ay, ?_, ?_⟩
      · rw [map_mul, hev₁, show ev (X 1) = am Ay / am D by simp [ev],
          map_mul, pow_succ, div_mul_div_comm]
      · intro j
        have h01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
          rw [pderiv_X]; simp
        have h11 : pderiv (1 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 1 :=
          pderiv_X_self 1
        rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, h01, h11]
        simp only [smul_eq_mul, mul_one, mul_zero, zero_add, map_add, map_mul,
          show ev (X 1) = am Ay / am D by simp [ev], Nat.cast_add, Nat.cast_one]
        have hcalc : (am Ay / am D * ev (pderiv 0 F₁)) *
              ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
            (ev F₁ + am Ay / am D * ev (pderiv 1 F₁)) *
              ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) =
            (ev (pderiv 0 F₁) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
              ev (pderiv 1 F₁) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2)) *
              (am Ay / am D) +
            ev F₁ * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) := by
          ring
        rw [hcalc, ← hd₁ j, hev₁]
        rw [div_mul_div_comm, div_mul_div_comm,
          show (am D) ^ (k₁ + 1) * am D = (am D) ^ (k₁ + 2) from (pow_succ _ _).symm,
          show (am D) ^ k₁ * (am D) ^ 2 = (am D) ^ (k₁ + 2) from (pow_add _ _ _).symm,
          ← add_div]
        congr 1
        ring

/-- Chain rule when `F(Ax / D, Ay / D) = G` lands in `MvPolynomial (Fin 2) R`. -/
theorem pderiv_of_aeval_div_eq {Ax Ay D F G : MvPolynomial (Fin 2) R} (hD : D ≠ 0)
    (hFG : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) G)
    (j : Fin 2) :
    let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    let ev := MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    am (pderiv j G) =
      ev (pderiv 0 F) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
      ev (pderiv 1 F) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) := by
  intro am ev
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  obtain ⟨k, N, hev, hdj⟩ := exists_cleared_pderiv_aeval_div hD F
  have hN_eq : N = G * D ^ k := by
    apply hinj
    have hDk : (am D) ^ k ≠ 0 := pow_ne_zero k hDF
    have h1 : am G = am N / (am D) ^ k := hFG.symm.trans hev
    rw [eq_div_iff hDk] at h1
    rw [map_mul, map_pow, h1]
  rw [← hdj j, hN_eq, Derivation.leibniz, pderiv_pow_mvPoly D j k]
  dsimp only [am] at *
  simp only [smul_eq_mul, map_add, map_mul, map_pow, map_natCast]
  have hDk1 : (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^
      (k + 1) ≠ 0 := pow_ne_zero (k + 1) hDF
  rw [eq_div_iff hDk1]
  cases k with
  | zero =>
    simp [mul_comm]
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have e1 : (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^
        (m + 1 + 1) =
        (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^ m *
          (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^ 2 := by
      rw [← pow_add]
    have e2 : (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^
        (m + 1) =
        (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^ m *
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D :=
      pow_succ _ _
    rw [e1, e2]
    ring

/-- **Cleared-Denominator Rational Substitution Jacobian Identity**:
if `F₁(Ax / D, Ay / D) = G₁` and `F₂(Ax / D, Ay / D) = G₂` for polynomials
`F₁, F₂, G₁, G₂, Ax, Ay, D` (`D ≠ 0`), then
`am (D ^ 3 * [G₁, G₂]) = ([F₁, F₂])(Ax / D, Ay / D) * am (numJac D Ax Ay)`. -/
theorem cleared_jacobianBracket_aeval_div {Ax Ay D F₁ F₂ G₁ G₂ : MvPolynomial (Fin 2) R}
    (hD : D ≠ 0)
    (hF₁ : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F₁ =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) G₁)
    (hF₂ : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F₂ =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) G₂) :
    let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    am (D ^ 3 * jacobianBracket G₁ G₂) =
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
        am (numJac D Ax Ay) := by
  intro am
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  have hd10 := pderiv_of_aeval_div_eq hD hF₁ 0
  have hd11 := pderiv_of_aeval_div_eq hD hF₁ 1
  have hd20 := pderiv_of_aeval_div_eq hD hF₂ 0
  have hd21 := pderiv_of_aeval_div_eq hD hF₂ 1
  have hdet := congrArg am (numJac_eq_det D Ax Ay)
  simp only [map_mul, map_sub] at hdet
  dsimp only [am] at *
  apply mul_left_cancel₀ hDF
  let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
  change am D * am (D ^ 3 * jacobianBracket G₁ G₂) =
    am D * (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
      am (numJac D Ax Ay))
  dsimp only [am]
  calc (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) *
        (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
          (D ^ 3 * jacobianBracket G₁ G₂))
      = (am D) ^ 4 * (am (pderiv 0 G₁) * am (pderiv 1 G₂) -
          am (pderiv 1 G₁) * am (pderiv 0 G₂)) := by
        unfold jacobianBracket
        simp only [map_mul, map_sub, map_pow]
        ring
    _ = MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
          ((am D * am (pderiv 0 Ax) - am Ax * am (pderiv 0 D)) *
            (am D * am (pderiv 1 Ay) - am Ay * am (pderiv 1 D)) -
          (am D * am (pderiv 1 Ax) - am Ax * am (pderiv 1 D)) *
            (am D * am (pderiv 0 Ay) - am Ay * am (pderiv 0 D))) := by
        rw [hd10, hd11, hd20, hd21]
        unfold jacobianBracket
        simp only [map_sub, map_mul]
        have hD2 : (am D) ^ 2 ≠ 0 := pow_ne_zero 2 hDF
        field_simp [hD2]
        ring
    _ = am D * (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
          am (numJac D Ax Ay)) := by
        rw [← hdet]
        ring

end ClearedRationalSubstitutionJacobian

/-! ### 2. Canonical Base-Change of Arbitrary 2D Cremona Transformations (`Cr₂(K) → Cr₂(L)`) -/

section BaseChangeCremona

variable {K L : Type*} [Field K] [Field L] (iKL : K →+* L)

/-- Gaussian-elimination descent from `L`-linear dependence of mapped `K`-polynomials to
`K`-linear dependence. -/
theorem exists_K_dep_of_L_dep {α : Type*} [DecidableEq α] (s : Finset α)
    (c : α → L) (N : α → MvPolynomial (Fin 2) K)
    (hne : ∃ m ∈ s, c m ≠ 0)
    (hsum : ∑ m ∈ s, MvPolynomial.C (c m) * MvPolynomial.map iKL (N m) = 0) :
    ∃ d : α → K, (∃ m ∈ s, d m ≠ 0) ∧
      ∑ m ∈ s, MvPolynomial.C (d m) * N m = 0 := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s c N with
  | h n ih =>
    rcases hne with ⟨m₀, hm₀, hcm₀⟩
    by_cases hNm₀ : N m₀ = 0
    · refine ⟨fun m => if m = m₀ then 1 else 0, ⟨m₀, hm₀, by simp⟩, ?_⟩
      rw [Finset.sum_eq_single m₀]
      · simp [hNm₀]
      · intro m _ hm; simp [hm]
      · intro hm; exact absurd hm₀ hm
    · have hsupp : (N m₀).support.Nonempty := MvPolynomial.support_nonempty.mpr hNm₀
      rcases hsupp with ⟨μ₀, hμ₀⟩
      have hq₀ : (N m₀).coeff μ₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ₀
      let r : α → K := fun m => (N m).coeff μ₀ * ((N m₀).coeff μ₀)⁻¹
      have hcoeff_μ₀ : ∑ m ∈ s, c m * iKL ((N m).coeff μ₀) = 0 := by
        have h1 := congrArg (fun P => P.coeff μ₀) hsum
        simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at h1
        simpa using h1
      have hcm₀_eq : c m₀ = - ∑ m ∈ s.erase m₀, c m * iKL (r m) := by
        rw [← Finset.add_sum_erase s _ hm₀] at hcoeff_μ₀
        have hmul := congrArg (fun z => z * (iKL ((N m₀).coeff μ₀))⁻¹) hcoeff_μ₀
        simp only [zero_mul, add_mul, Finset.sum_mul, mul_assoc] at hmul
        have hinv : iKL ((N m₀).coeff μ₀) * (iKL ((N m₀).coeff μ₀))⁻¹ = 1 :=
          mul_inv_cancel₀ (by
            rw [← map_zero iKL]
            exact fun h => hq₀ (iKL.injective h))
        rw [hinv, mul_one] at hmul
        have hr_eq : ∀ m, iKL ((N m).coeff μ₀) * (iKL ((N m₀).coeff μ₀))⁻¹ = iKL (r m) := by
          intro m; simp [r, map_mul, map_inv₀]
        simp_rw [hr_eq] at hmul
        linear_combination hmul
      let s' := s.erase m₀
      let N' : α → MvPolynomial (Fin 2) K := fun m => N m - MvPolynomial.C (r m) * N m₀
      have hsum' : ∑ m ∈ s', MvPolynomial.C (c m) * MvPolynomial.map iKL (N' m) = 0 := by
        rw [← Finset.add_sum_erase s _ hm₀, hcm₀_eq, map_neg, map_sum, neg_mul,
          Finset.sum_mul] at hsum
        change - (∑ x ∈ s', MvPolynomial.C (c x * iKL (r x)) * MvPolynomial.map iKL (N m₀)) +
            ∑ m ∈ s', MvPolynomial.C (c m) * MvPolynomial.map iKL (N m) = 0 at hsum
        have hassoc : ∑ x ∈ s', MvPolynomial.C (c x * iKL (r x)) * MvPolynomial.map iKL (N m₀) =
            ∑ x ∈ s', MvPolynomial.C (c x) *
              (MvPolynomial.C (iKL (r x)) * MvPolynomial.map iKL (N m₀)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_mul, mul_assoc]
        rw [hassoc] at hsum
        have hgoal : ∑ m ∈ s', MvPolynomial.C (c m) * MvPolynomial.map iKL (N' m) =
            ∑ m ∈ s', MvPolynomial.C (c m) * MvPolynomial.map iKL (N m) -
            ∑ x ∈ s', MvPolynomial.C (c x) *
              (MvPolynomial.C (iKL (r x)) * MvPolynomial.map iKL (N m₀)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [N', map_sub, map_mul, MvPolynomial.map_C, mul_sub]
        rw [hgoal]
        linear_combination hsum
      have hne' : ∃ m ∈ s', c m ≠ 0 := by
        by_contra hall
        have hzero : ∑ m ∈ s.erase m₀, c m * iKL (r m) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          have hcm0 : c m = 0 := by_contra fun hne => hall ⟨m, hm, hne⟩
          rw [hcm0, zero_mul]
        exact hcm₀ (by rw [hcm₀_eq, hzero, neg_zero])
      have hcard' : s'.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hm₀
      obtain ⟨d', ⟨m₁, hm₁, hdm₁⟩, hsum_d'⟩ := ih s'.card hcard' s' c N' hne' hsum' rfl
      let d : α → K := fun m =>
        if m = m₀ then - ∑ x ∈ s', d' x * r x else d' m
      have hm₁_ne : m₁ ≠ m₀ := Finset.ne_of_mem_erase hm₁
      refine ⟨d, ⟨m₁, Finset.mem_of_mem_erase hm₁, by simp [d, hm₁_ne, hdm₁]⟩, ?_⟩
      rw [← Finset.add_sum_erase s _ hm₀]
      have hsum_eq : ∑ x ∈ s', MvPolynomial.C (d x) * N x =
          ∑ x ∈ s', MvPolynomial.C (d' x) * N x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_ne : x ≠ m₀ := Finset.ne_of_mem_erase hx
        simp [d, hx_ne]
      rw [hsum_eq, show d m₀ = - ∑ x ∈ s', d' x * r x by simp [d]]
      simp only [N', mul_sub, Finset.sum_sub_distrib] at hsum_d'
      have hassoc_K : ∑ x ∈ s', MvPolynomial.C (d' x) * (MvPolynomial.C (r x) * N m₀) =
          MvPolynomial.C (∑ x ∈ s', d' x * r x) * N m₀ := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, ← map_mul]
      rw [hassoc_K] at hsum_d'
      rw [map_neg, neg_mul]
      linear_combination hsum_d'

/-- Canonical fraction-field embedding `K(x, y) →+* L(x, y)` induced by `iKL : K →+* L`. -/
noncomputable def baseChangeFracHom :
    FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
    (g := (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))).comp
      (MvPolynomial.map iKL)) (fun y => by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hy : (y : MvPolynomial (Fin 2) K) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hinjL := IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L))
    have hmap_inj : Function.Injective (MvPolynomial.map iKL :
        MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) L) :=
      MvPolynomial.map_injective iKL iKL.injective
    have h0' : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (MvPolynomial.map iKL (y : MvPolynomial (Fin 2) K)) =
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) 0 := by
      simpa only [RingHom.comp_apply, map_zero] using h0
    have h1 : MvPolynomial.map iKL (y : MvPolynomial (Fin 2) K) =
        MvPolynomial.map iKL 0 := by
      rw [hinjL h0', map_zero]
    exact hy (hmap_inj h1))

theorem baseChangeFracHom_algebraMap (G : MvPolynomial (Fin 2) K) :
    baseChangeFracHom iKL
        (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) G) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (MvPolynomial.map iKL G) :=
  IsLocalization.lift_eq _ G

private theorem baseChange_aeval_injective
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    Function.Injective
      (MvPolynomial.aeval (R := L)
        ![baseChangeFracHom iKL (φ (amK (X 0))),
          baseChangeFracHom iKL (φ (amK (X 1)))] :
        MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L)) := by
  classical
  intro amK
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinjK := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hinjL := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let evL : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    MvPolynomial.aeval (R := L)
      ![baseChangeFracHom iKL (φ (amK (X 0))),
        baseChangeFracHom iKL (φ (amK (X 1)))]
  have hevL_map : ∀ G : MvPolynomial (Fin 2) K,
      evL (MvPolynomial.map iKL G) = baseChangeFracHom iKL (φ (amK G)) := by
    let h1 : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) L) :=
      evL.toRingHom.comp (MvPolynomial.map iKL)
    let h2 : MvPolynomial (Fin 2) K →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (baseChangeFracHom iKL).comp (φ.toRingHom.comp amK)
    have heq : h1 = h2 := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change evL (MvPolynomial.map iKL (MvPolynomial.C c)) =
          baseChangeFracHom iKL (φ (amK (MvPolynomial.C c)))
        rw [MvPolynomial.map_C]
        have hcK : amK (MvPolynomial.C c) =
            algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c := rfl
        rw [hcK, φ.commutes c, ← hcK, baseChangeFracHom_algebraMap, MvPolynomial.map_C]
        change evL (MvPolynomial.C (iKL c)) = amL (MvPolynomial.C (iKL c))
        rw [MvPolynomial.aeval_C]
        rfl
      · intro i
        fin_cases i <;> simp [h1, h2, evL]
    exact fun G => congrArg (fun f => f G) heq
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro P hP
  by_contra hP_ne
  obtain ⟨A₀, B₀, hB₀_mem, hAB₀⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (φ (amK (X 0)))
  obtain ⟨A₁, B₁, hB₁_mem, hAB₁⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (φ (amK (X 1)))
  have hB₀_ne : B₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₀_mem
  have hB₁_ne : B₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₁_mem
  let D : MvPolynomial (Fin 2) K := (B₀ : MvPolynomial (Fin 2) K) * (B₁ : MvPolynomial (Fin 2) K)
  have hD_ne : D ≠ 0 := mul_ne_zero hB₀_ne hB₁_ne
  let M : ℕ := P.totalDegree
  let N : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    (A₀ * (B₁ : MvPolynomial (Fin 2) K)) ^ (m 0) *
      ((B₀ : MvPolynomial (Fin 2) K) * A₁) ^ (m 1) *
      D ^ (M - (m 0 + m 1))
  have hB₀F : amK B₀ ≠ 0 := fun h0 => hB₀_ne (hinjK (h0.trans (map_zero amK).symm))
  have hB₁F : amK B₁ ≠ 0 := fun h0 => hB₁_ne (hinjK (h0.trans (map_zero amK).symm))
  have hDF : amK D ≠ 0 := fun h0 => hD_ne (hinjK (h0.trans (map_zero amK).symm))
  have hNm_eq : ∀ m ∈ P.support,
      φ (amK (MvPolynomial.monomial m 1)) * (amK D) ^ M = amK (N m) := by
    intro m hm
    have hm_le : m 0 + m 1 ≤ M := by
      have hle := MvPolynomial.le_totalDegree hm
      have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      omega
    have hmon : (MvPolynomial.monomial m (1 : K)) = X 0 ^ (m 0) * X 1 ^ (m 1) := by
      ext μ
      rw [MvPolynomial.coeff_monomial]
      have hX : (X 0 ^ (m 0) * X 1 ^ (m 1) : MvPolynomial (Fin 2) K) =
          MvPolynomial.monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hX, MvPolynomial.coeff_monomial]
      have hfeq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single 1 (m 1) = m := by
        ext i; fin_cases i <;> simp
      rw [hfeq]
    rw [hmon, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, ← hAB₀, ← hAB₁,
      div_pow, div_pow]
    have hD_split : (amK D) ^ M =
        (amK D) ^ (m 0) * (amK D) ^ (m 1) * (amK D) ^ (M - (m 0 + m 1)) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hm_le]
    rw [hD_split]
    dsimp [N, D]
    dsimp only [amK] at hB₀F hB₁F ⊢
    simp only [map_mul, map_pow]
    have hB0p : (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₀) ^
        (m 0) ≠ 0 := pow_ne_zero _ hB₀F
    have hB1p : (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) B₁) ^
        (m 1) ≠ 0 := pow_ne_zero _ hB₁F
    field_simp [hB0p, hB1p]
    ring
  have hP_decomp : P = ∑ m ∈ P.support,
      MvPolynomial.C (P.coeff m) *
        MvPolynomial.map iKL (MvPolynomial.monomial m (1 : K)) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
  have hev_zero : evL P * (baseChangeFracHom iKL (amK D)) ^ M = 0 := by
    rw [hP, zero_mul]
  rw [hP_decomp, map_sum, Finset.sum_mul] at hev_zero
  have hsum_L : amL (∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * MvPolynomial.map iKL (N m)) =
      0 := by
    rw [map_sum]
    rw [← hev_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul amL, map_mul evL, hevL_map, mul_assoc,
      ← (baseChangeFracHom iKL).map_pow, ← (baseChangeFracHom iKL).map_mul,
      hNm_eq m hm, baseChangeFracHom_algebraMap]
    congr 1
    rw [MvPolynomial.aeval_C]
    rfl
  have hpoly_L : ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * MvPolynomial.map iKL (N m) = 0 :=
    hinjL (hsum_L.trans (map_zero amL).symm)
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨d, ⟨m₁, hm₁, hdm₁⟩, hsum_K⟩ :=
    exists_K_dep_of_L_dep iKL P.support P.coeff N
      ⟨m₀, hm₀, MvPolynomial.mem_support_iff.mp hm₀⟩ hpoly_L
  let Q_K : MvPolynomial (Fin 2) K := ∑ m ∈ P.support, MvPolynomial.monomial m (d m)
  have hQ_ne : Q_K ≠ 0 := by
    intro h0
    have hcoeff : Q_K.coeff m₁ = d m₁ := by
      simp only [Q_K, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro b _ hb
        simp only [ite_eq_right_iff]
        intro hbm
        exact absurd hbm hb
      · intro h; exact absurd hm₁ h
    have h0c := congrArg (fun R => R.coeff m₁) h0
    rw [hcoeff] at h0c
    exact hdm₁ (by simpa using h0c)
  have hphi_Q : φ (amK Q_K) * (amK D) ^ M = 0 := by
    have hQ_rw : Q_K = ∑ m ∈ P.support, MvPolynomial.C (d m) * MvPolynomial.monomial m 1 := by
      dsimp [Q_K]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hQ_rw, map_sum, map_sum, Finset.sum_mul]
    have h1 : ∑ m ∈ P.support, φ (amK (MvPolynomial.C (d m) * MvPolynomial.monomial m 1)) *
        (amK D) ^ M = amK (∑ m ∈ P.support, MvPolynomial.C (d m) * N m) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [map_mul, map_mul, mul_assoc, hNm_eq m hm]
      have hc : amK (MvPolynomial.C (d m)) =
          algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) (d m) := rfl
      rw [hc, φ.commutes, ← hc, ← map_mul]
    rw [h1, hsum_K, map_zero]
  have hphi_zero : φ (amK Q_K) = 0 :=
    (mul_eq_zero.mp hphi_Q).resolve_right (pow_ne_zero M hDF)
  have ham_zero : amK Q_K = 0 := φ.injective (hphi_zero.trans (map_zero φ).symm)
  exact hQ_ne (hinjK (ham_zero.trans (map_zero amK).symm))

private noncomputable def baseChangeCremonaHom
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    FractionRing (MvPolynomial (Fin 2) L) →+* FractionRing (MvPolynomial (Fin 2) L) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) L))
    (g := (MvPolynomial.aeval (R := L)
      ![baseChangeFracHom iKL
          (φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))),
        baseChangeFracHom iKL
          (φ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))] :
      MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L)).toRingHom)
    (fun y => by
    let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    rw [isUnit_iff_ne_zero]
    intro h0
    have hy : (y : MvPolynomial (Fin 2) L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hinj := baseChange_aeval_injective iKL φ
    have h1 : MvPolynomial.aeval (R := L)
        ![baseChangeFracHom iKL (φ (amK (X 0))),
          baseChangeFracHom iKL (φ (amK (X 1)))] (y : MvPolynomial (Fin 2) L) =
        MvPolynomial.aeval (R := L)
        ![baseChangeFracHom iKL (φ (amK (X 0))),
          baseChangeFracHom iKL (φ (amK (X 1)))] 0 := by
      rw [map_zero]
      exact h0
    exact hy (hinj h1))

private theorem baseChangeCremonaHom_comp_fracHom
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    (baseChangeCremonaHom iKL φ).comp (baseChangeFracHom iKL) =
      (baseChangeFracHom iKL).comp φ.toRingHom := by
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply]
    change baseChangeCremonaHom iKL φ (baseChangeFracHom iKL (amK (MvPolynomial.C c))) =
      baseChangeFracHom iKL (φ (amK (MvPolynomial.C c)))
    rw [baseChangeFracHom_algebraMap, MvPolynomial.map_C]
    unfold baseChangeCremonaHom
    rw [IsLocalization.lift_eq]
    have hcK : amK (MvPolynomial.C c) =
        algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) c := rfl
    rw [hcK, φ.commutes c, ← hcK, baseChangeFracHom_algebraMap, MvPolynomial.map_C]
    change MvPolynomial.aeval (R := L) _ (MvPolynomial.C (iKL c)) = amL (MvPolynomial.C (iKL c))
    rw [MvPolynomial.aeval_C]
    rfl
  · intro i
    simp only [RingHom.comp_apply]
    change baseChangeCremonaHom iKL φ (baseChangeFracHom iKL (amK (X i))) =
      baseChangeFracHom iKL (φ (amK (X i)))
    rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    unfold baseChangeCremonaHom
    rw [IsLocalization.lift_eq]
    fin_cases i <;> simp [amK]

/-- Canonical extension of any planar Cremona transformation `φ ∈ Cr₂(K)` along any field
embedding `iKL : K →+* L` to `baseChangeCremona iKL φ ∈ Cr₂(L)`. -/
noncomputable def baseChangeCremona
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K)) :
    FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L) := by
  let L₁ := baseChangeCremonaHom iKL φ
  let L₂ := baseChangeCremonaHom iKL φ.symm
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hcomp : ∀ (ψ₁ ψ₂ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin 2) K)),
      ψ₁.symm = ψ₂ →
      (baseChangeCremonaHom iKL ψ₂).comp (baseChangeCremonaHom iKL ψ₁) = RingHom.id _ := by
    intro ψ₁ ψ₂ hsymm
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) L))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change baseChangeCremonaHom iKL ψ₂ (baseChangeCremonaHom iKL ψ₁ (amL (MvPolynomial.C c))) =
        amL (MvPolynomial.C c)
      unfold baseChangeCremonaHom
      rw [IsLocalization.lift_eq]
      change IsLocalization.lift _ (MvPolynomial.aeval (R := L) _ (MvPolynomial.C c)) = _
      rw [MvPolynomial.aeval_C]
      change IsLocalization.lift _ (amL (MvPolynomial.C c)) = _
      rw [IsLocalization.lift_eq]
      change MvPolynomial.aeval (R := L) _ (MvPolynomial.C c) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change baseChangeCremonaHom iKL ψ₂ (baseChangeCremonaHom iKL ψ₁ (amL (X i))) = amL (X i)
      have h1 : baseChangeCremonaHom iKL ψ₁ (amL (X i)) =
          baseChangeFracHom iKL (ψ₁ (amK (X i))) := by
        unfold baseChangeCremonaHom
        rw [IsLocalization.lift_eq]
        fin_cases i <;> simp [amK]
      rw [h1]
      have h2 := congrArg (fun f => f (ψ₁ (amK (X i)))) (baseChangeCremonaHom_comp_fracHom iKL ψ₂)
      simp only [RingHom.comp_apply] at h2
      rw [h2]
      change baseChangeFracHom iKL (ψ₂ (ψ₁ (amK (X i)))) = amL (X i)
      rw [← hsymm, AlgEquiv.symm_apply_apply, baseChangeFracHom_algebraMap, MvPolynomial.map_X]
  let re : FractionRing (MvPolynomial (Fin 2) L) ≃+* FractionRing (MvPolynomial (Fin 2) L) :=
    { toFun := L₁
      invFun := L₂
      left_inv := fun z => congrArg (fun f => f z) (hcomp φ φ.symm rfl)
      right_inv := fun z => congrArg (fun f => f z) (hcomp φ.symm φ (AlgEquiv.symm_symm φ))
      map_mul' := L₁.map_mul
      map_add' := L₁.map_add }
  refine AlgEquiv.ofRingEquiv (f := re) ?_
  intro c
  change L₁ (amL (MvPolynomial.C c)) = amL (MvPolynomial.C c)
  dsimp [L₁]
  unfold baseChangeCremonaHom
  rw [IsLocalization.lift_eq]
  change MvPolynomial.aeval (R := L) _ (MvPolynomial.C c) = amL (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C]
  rfl

theorem baseChangeCremona_fracHom
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (z : FractionRing (MvPolynomial (Fin 2) K)) :
    baseChangeCremona iKL φ (baseChangeFracHom iKL z) = baseChangeFracHom iKL (φ z) :=
  congrArg (fun f => f z) (baseChangeCremonaHom_comp_fracHom iKL φ)

theorem baseChangeCremona_symm_fracHom
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (z : FractionRing (MvPolynomial (Fin 2) K)) :
    (baseChangeCremona iKL φ).symm (baseChangeFracHom iKL z) =
      baseChangeFracHom iKL (φ.symm z) :=
  congrArg (fun f => f z) (baseChangeCremonaHom_comp_fracHom iKL φ.symm)

end BaseChangeCremona

/-! ### 3. Primitive Velocity Factorization, Pointwise Surjectivity & Coprimality Transfer -/

section PrimitiveSweepProperties

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]

omit [CharZero L] [IsAlgClosed L] in
/-- Factor any tangent-parallel velocity `(u, v)` (`u ≠ 0`) into `d * u₀, d * v₀` with `d ≠ 0`,
`u₀ ≠ 0`, `p' * v₀ = q' * u₀`, and Bézout identity `au * u₀ + bv * v₀ = 1`. -/
theorem exists_primitive_velocity {p q u v : Polynomial L}
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) :
    ∃ (d u₀ v₀ au bv : Polynomial L),
      d ≠ 0 ∧ u₀ ≠ 0 ∧ u = d * u₀ ∧ v = d * v₀ ∧
      p.derivative * v₀ = q.derivative * u₀ ∧ au * u₀ + bv * v₀ = 1 := by
  classical
  let d := EuclideanDomain.gcd u v
  have hd_u : d ∣ u := EuclideanDomain.gcd_dvd_left u v
  have hd_v : d ∣ v := EuclideanDomain.gcd_dvd_right u v
  obtain ⟨u₀, hu_eq⟩ := hd_u
  obtain ⟨v₀, hv_eq⟩ := hd_v
  have hd_ne : d ≠ 0 := fun h0 => hu (by rw [hu_eq, h0, zero_mul])
  have hu₀_ne : u₀ ≠ 0 := fun h0 => hu (by rw [hu_eq, h0, mul_zero])
  have hpar₀ : p.derivative * v₀ = q.derivative * u₀ := by
    apply mul_left_cancel₀ hd_ne
    calc d * (p.derivative * v₀) = p.derivative * (d * v₀) := by ring
      _ = p.derivative * v := by rw [← hv_eq]
      _ = q.derivative * u := hpar
      _ = q.derivative * (d * u₀) := by rw [← hu_eq]
      _ = d * (q.derivative * u₀) := by ring
  let au := EuclideanDomain.gcdA u v
  let bv := EuclideanDomain.gcdB u v
  have hbez : au * u₀ + bv * v₀ = 1 := by
    apply mul_left_cancel₀ hd_ne
    have hab := EuclideanDomain.gcd_eq_gcd_ab u v
    change d = u * au + v * bv at hab
    rw [hu_eq, hv_eq] at hab
    linear_combination -hab
  exact ⟨d, u₀, v₀, au, bv, hd_ne, hu₀_ne, hu_eq, hv_eq, hpar₀, hbez⟩

/-- Over an algebraically closed characteristic-zero field `L`, a primitive non-collinear planar
tangent sweep `(γ, w) ↦ (p(w) + γ u₀(w), q(w) + γ v₀(w))` (`au * u₀ + bv * v₀ = 1`) is **surjective**
onto `L × L`. -/
theorem primitive_sweep_surjective {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1) (α β : L) :
    ∃ γ₀ w₀ : L,
      Polynomial.eval w₀ p + γ₀ * Polynomial.eval w₀ u₀ = α ∧
      Polynomial.eval w₀ q + γ₀ * Polynomial.eval w₀ v₀ = β := by
  obtain ⟨hS_ne, hmax_lt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar₀ hu₀
  let S₀ := v₀ * p - u₀ * q
  let lin := Polynomial.C β * u₀ - Polynomial.C α * v₀
  have hlin_lt : lin.natDegree < S₀.natDegree := by
    refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (lt_of_le_of_lt (le_max_right _ _) hmax_lt)
  let E := S₀ + lin
  have hE_deg : E.natDegree = S₀.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlin_lt
  have hS_pos : 1 ≤ S₀.natDegree := by
    have := Nat.zero_le (max u₀.natDegree v₀.natDegree)
    omega
  have hE_deg_ne : E.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hE_deg; omega)]
    exact_mod_cast (show E.natDegree ≠ 0 by omega)
  obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root E hE_deg_ne
  rw [Polynomial.IsRoot.def] at hw₀
  have hrel : Polynomial.eval w₀ v₀ * (Polynomial.eval w₀ p - α) -
      Polynomial.eval w₀ u₀ * (Polynomial.eval w₀ q - β) = 0 := by
    have h1 : Polynomial.eval w₀ E =
        Polynomial.eval w₀ v₀ * (Polynomial.eval w₀ p - α) -
        Polynomial.eval w₀ u₀ * (Polynomial.eval w₀ q - β) := by
      dsimp [E, S₀, lin]
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    rw [← h1, hw₀]
  have hbez_ev : Polynomial.eval w₀ au * Polynomial.eval w₀ u₀ +
      Polynomial.eval w₀ bv * Polynomial.eval w₀ v₀ = 1 := by
    have h1 := congrArg (Polynomial.eval w₀) hbez
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using h1
  let γ₀ : L := Polynomial.eval w₀ au * (α - Polynomial.eval w₀ p) +
    Polynomial.eval w₀ bv * (β - Polynomial.eval w₀ q)
  refine ⟨γ₀, w₀, ?_, ?_⟩
  · have hlin1 : Polynomial.eval w₀ p + γ₀ * Polynomial.eval w₀ u₀ - α =
        (Polynomial.eval w₀ p - α) *
          (1 - (Polynomial.eval w₀ au * Polynomial.eval w₀ u₀ +
            Polynomial.eval w₀ bv * Polynomial.eval w₀ v₀)) +
        Polynomial.eval w₀ bv *
          (Polynomial.eval w₀ v₀ * (Polynomial.eval w₀ p - α) -
            Polynomial.eval w₀ u₀ * (Polynomial.eval w₀ q - β)) := by
      dsimp [γ₀]; ring
    rw [hbez_ev, hrel] at hlin1
    linear_combination hlin1
  · have hlin2 : Polynomial.eval w₀ q + γ₀ * Polynomial.eval w₀ v₀ - β =
        (Polynomial.eval w₀ q - β) *
          (1 - (Polynomial.eval w₀ au * Polynomial.eval w₀ u₀ +
            Polynomial.eval w₀ bv * Polynomial.eval w₀ v₀)) -
        Polynomial.eval w₀ au *
          (Polynomial.eval w₀ v₀ * (Polynomial.eval w₀ p - α) -
            Polynomial.eval w₀ u₀ * (Polynomial.eval w₀ q - β)) := by
      dsimp [γ₀]; ring
    rw [hbez_ev, hrel] at hlin2
    linear_combination hlin2

/-- **Coprimality Preservation under Primitive Planar Tangent Sweeps**:
if `P, Q ∈ MvPolynomial (Fin 2) L` are coprime (`IsRelPrime P Q`) and `au * u₀ + bv * v₀ = 1`,
then `P(sweepT₁ p u₀, sweepT₂ q v₀)` and `Q(sweepT₁ p u₀, sweepT₂ q v₀)` remain coprime in
`MvPolynomial (Fin 2) L`. -/
theorem isRelPrime_aeval_primitive_sweep {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {P Q : MvPolynomial (Fin 2) L} (hPQ : IsRelPrime P Q) :
    IsRelPrime (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P)
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) := by
  intro d₀ hdP₀ hdQ₀
  by_contra hd₀_nu
  let evT : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀]
  have hevT_inj : Function.Injective evT := aeval_sweep_injective hwr hpar₀ hu₀
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdP₀ hdQ₀
    have hP0 : P = 0 := hevT_inj (hdP₀.trans (map_zero evT).symm)
    have hQ0 : Q = 0 := hevT_inj (hdQ₀.trans (map_zero evT).symm)
    subst hP0; subst hQ0
    exact not_isUnit_zero (hPQ dvd_rfl dvd_rfl)
  obtain ⟨π, hπ_irr, hπ_d₀⟩ := WfDvdMonoid.exists_irreducible_factor hd₀_nu hd₀_ne
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hdP' : π ∣ evT P := dvd_trans hπ_d₀ hdP₀
  have hdQ' : π ∣ evT Q := dvd_trans hπ_d₀ hdQ₀
  obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hR₁_eq⟩, ⟨A₂, B₂, R₂, hR₂_ne, hR₂_eq⟩⟩ :=
    exists_univariate_eliminants_of_isRelPrime hPQ
  have hdR₁ : π ∣ Polynomial.aeval (sweepT₁ p u₀) R₁ := by
    have h1 := congrArg (fun z => evT z) hR₁_eq
    have hrhs : evT (Polynomial.aeval (X (0 : Fin 2)) R₁) = Polynomial.aeval (sweepT₁ p u₀) R₁ := by
      let f1 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
        evT.comp (Polynomial.aeval (X (0 : Fin 2)))
      have hf : f1 = Polynomial.aeval (sweepT₁ p u₀) := by
        apply Polynomial.algHom_ext; simp [f1, evT]
      exact congrArg (fun g => g R₁) hf
    rw [map_add evT, map_mul evT, map_mul evT, hrhs] at h1
    rw [← h1]
    exact dvd_add (dvd_mul_of_dvd_right hdP' (evT A₁)) (dvd_mul_of_dvd_right hdQ' (evT B₁))
  have hdR₂ : π ∣ Polynomial.aeval (sweepT₂ q v₀) R₂ := by
    have h2 := congrArg (fun z => evT z) hR₂_eq
    have hrhs : evT (Polynomial.aeval (X (1 : Fin 2)) R₂) = Polynomial.aeval (sweepT₂ q v₀) R₂ := by
      let f2 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
        evT.comp (Polynomial.aeval (X (1 : Fin 2)))
      have hf : f2 = Polynomial.aeval (sweepT₂ q v₀) := by
        apply Polynomial.algHom_ext; simp [f2, evT]
      exact congrArg (fun g => g R₂) hf
    rw [map_add evT, map_mul evT, map_mul evT, hrhs] at h2
    rw [← h2]
    exact dvd_add (dvd_mul_of_dvd_right hdP' (evT A₂)) (dvd_mul_of_dvd_right hdQ' (evT B₂))
  obtain ⟨α, hdT₁⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hR₁_ne hdR₁
  obtain ⟨β, hdT₂⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hR₂_ne hdR₂
  obtain ⟨hS_ne, hmax_lt⟩ := natDegree_sub_mul_gt_max_of_wronskian hwr hpar₀ hu₀
  let E : Polynomial L := (v₀ * p - u₀ * q) + (Polynomial.C β * u₀ - Polynomial.C α * v₀)
  have hE_ne : E ≠ 0 := by
    intro h0
    have hlt : (Polynomial.C β * u₀ - Polynomial.C α * v₀).natDegree <
        (v₀ * p - u₀ * q).natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (lt_of_le_of_lt (le_max_right _ _) hmax_lt)
    have hdeg := Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
    change E.natDegree = (v₀ * p - u₀ * q).natDegree at hdeg
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hdE : π ∣ Polynomial.aeval (X (1 : Fin 2)) E := by
    have hid : Polynomial.aeval (X (1 : Fin 2)) E =
        Polynomial.aeval (X (1 : Fin 2)) v₀ * (sweepT₁ p u₀ - MvPolynomial.C α) -
        Polynomial.aeval (X (1 : Fin 2)) u₀ * (sweepT₂ q v₀ - MvPolynomial.C β) := by
      dsimp [E, sweepT₁, sweepT₂]
      simp only [map_add, map_sub, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hdT₁ _) (dvd_mul_of_dvd_right hdT₂ _)
  obtain ⟨w₀, hdw⟩ := exists_dvd_sub_C_of_prime_dvd_aeval hπ_prime hE_ne hdE
  let g_poly : Polynomial L := au * (Polynomial.C α - p) + bv * (Polynomial.C β - q)
  have hd_gamma_poly : π ∣ X (0 : Fin 2) - Polynomial.aeval (X (1 : Fin 2)) g_poly := by
    have hid2 : X (0 : Fin 2) - Polynomial.aeval (X (1 : Fin 2)) g_poly =
        Polynomial.aeval (X (1 : Fin 2)) au * (sweepT₁ p u₀ - MvPolynomial.C α) +
        Polynomial.aeval (X (1 : Fin 2)) bv * (sweepT₂ q v₀ - MvPolynomial.C β) +
        X (0 : Fin 2) * (1 - Polynomial.aeval (X (1 : Fin 2)) (au * u₀ + bv * v₀)) := by
      dsimp [g_poly, sweepT₁, sweepT₂]
      simp only [map_add, map_sub, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    rw [hbez, map_one, sub_self, mul_zero, add_zero] at hid2
    rw [hid2]
    exact dvd_add (dvd_mul_of_dvd_right hdT₁ _) (dvd_mul_of_dvd_right hdT₂ _)
  have hrem_dvd : X (1 : Fin 2) - MvPolynomial.C w₀ ∣
      Polynomial.aeval (X (1 : Fin 2)) g_poly - MvPolynomial.C (Polynomial.eval w₀ g_poly) := by
    have hroot : Polynomial.IsRoot (g_poly - Polynomial.C (Polynomial.eval w₀ g_poly)) w₀ := by
      simp [Polynomial.IsRoot]
    rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨q_rem, hq_rem⟩
    have h1 := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L)) hq_rem
    simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq] at h1
    exact ⟨Polynomial.aeval (X 1) q_rem, h1⟩
  have hd_gamma : π ∣ X (0 : Fin 2) - MvPolynomial.C (Polynomial.eval w₀ g_poly) := by
    have hsum_eq : X (0 : Fin 2) - MvPolynomial.C (Polynomial.eval w₀ g_poly) =
        (X (0 : Fin 2) - Polynomial.aeval (X (1 : Fin 2)) g_poly) +
        (Polynomial.aeval (X (1 : Fin 2)) g_poly - MvPolynomial.C (Polynomial.eval w₀ g_poly)) := by
      ring
    rw [hsum_eq]
    exact dvd_add hd_gamma_poly (dvd_trans hdw hrem_dvd)
  have hd_jb := dvd_jacobianBracket_of_dvd_sub_C hd_gamma hdw
  have hjb_one : jacobianBracket (X 0 : MvPolynomial (Fin 2) L) (X 1) = 1 := by
    unfold jacobianBracket; simp [pderiv_X]
  rw [hjb_one] at hd_jb
  exact hπ_prime.not_isUnit (isUnit_of_dvd_one hd_jb)

end PrimitiveSweepProperties


/-! ### 4. Classification of Irreducible Curves Pulling Back to Ruling-Supported Divisors -/

section FiberedDivisorClassification

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]

omit [CharZero L] [IsAlgClosed L] in
private theorem bivToPolyPoly_C_const (c : L) :
    bivToPolyPoly L (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  have h1 : (MvPolynomial.C c : MvPolynomial (Fin 2) L) =
      Polynomial.aeval (X (1 : Fin 2)) (Polynomial.C c) := by
    simp
  rw [h1, bivToPolyPoly_aeval_X_one]

omit [CharZero L] [IsAlgClosed L] in
/-- Any polynomial `F ∈ (Polynomial L)[X]` dividing `X ^ k * C g` (`g ≠ 0`) is a single monomial
`X ^ r * C h` with `r = F.natTrailingDegree = F.natDegree` and `h ≠ 0`. -/
theorem eq_X_pow_mul_C_of_dvd_X_pow_mul_C {F : Polynomial (Polynomial L)} {g : Polynomial L}
    {k : ℕ} (hg : g ≠ 0) (hdvd : F ∣ Polynomial.X ^ k * Polynomial.C g) :
    F.natTrailingDegree = F.natDegree ∧
      F.coeff F.natTrailingDegree ≠ 0 ∧
      F = Polynomial.X ^ F.natTrailingDegree * Polynomial.C (F.coeff F.natTrailingDegree) := by
  rcases hdvd with ⟨G, hFG⟩
  have hM_eq : Polynomial.X ^ k * Polynomial.C g = Polynomial.monomial k g := by
    rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
  have hM_ne : Polynomial.X ^ k * Polynomial.C g ≠ 0 := by
    intro h0
    have hc := congrArg (fun P => P.coeff k) h0
    rw [hM_eq, Polynomial.coeff_monomial] at hc
    simp at hc
    exact hg hc
  have hFG_ne : F * G ≠ 0 := hFG ▸ hM_ne
  have hF_ne : F ≠ 0 := left_ne_zero_of_mul hFG_ne
  have hG_ne : G ≠ 0 := right_ne_zero_of_mul hFG_ne
  have hdeg_M : (Polynomial.X ^ k * Polynomial.C g).natDegree ≤ k := by
    rw [hM_eq]; exact Polynomial.natDegree_monomial_le g
  have htrail_M : k ≤ (Polynomial.X ^ k * Polynomial.C g).natTrailingDegree := by
    refine Polynomial.le_natTrailingDegree hM_ne fun i hi => ?_
    rw [hM_eq, Polynomial.coeff_monomial, ite_eq_right_iff]
    intro hki; exact absurd hki (Nat.ne_of_gt hi)
  have hdeg_mul : (F * G).natDegree = F.natDegree + G.natDegree :=
    Polynomial.natDegree_mul hF_ne hG_ne
  have htrail_mul : (F * G).natTrailingDegree = F.natTrailingDegree + G.natTrailingDegree :=
    Polynomial.natTrailingDegree_mul hF_ne hG_ne
  have hleF : F.natTrailingDegree ≤ F.natDegree := Polynomial.natTrailingDegree_le_natDegree F
  have hleG : G.natTrailingDegree ≤ G.natDegree := Polynomial.natTrailingDegree_le_natDegree G
  rw [hFG] at hdeg_M htrail_M
  have heq_deg : F.natTrailingDegree = F.natDegree := by omega
  let r := F.natTrailingDegree
  have hF_monom : F = Polynomial.X ^ r * Polynomial.C (F.coeff r) := by
    rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_monomial]
    split_ifs with hrn
    · subst hrn; rfl
    · rcases lt_or_gt_of_ne hrn with hgt | hlt
      · have hgt' : F.natDegree < n := by dsimp [r] at hgt; omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt'
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
  have hcoeff_ne : F.coeff r ≠ 0 := by
    intro h0
    apply hF_ne
    rw [hF_monom, h0, Polynomial.C_0, mul_zero]
  exact ⟨heq_deg, hcoeff_ne, hF_monom⟩

omit [CharZero L] [IsAlgClosed L] in
/-- Units of `MvPolynomial (Fin 2) L` over a field `L` are nonzero constants `C c` (`c ≠ 0`). -/
theorem exists_eq_C_of_isUnit_mvPoly {U : MvPolynomial (Fin 2) L} (hU : IsUnit U) :
    ∃ c : L, c ≠ 0 ∧ U = MvPolynomial.C c := by
  rcases hU with ⟨u, rfl⟩
  let e := bivToPolyPoly L
  have hmul : e ↑u * e ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have heu_ne : e ↑u ≠ 0 := left_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
  have heui_ne : e ↑u⁻¹ ≠ 0 := right_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
  have hdeg1 : (e ↑u).natDegree + (e ↑u⁻¹).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul heu_ne heui_ne, hmul, Polynomial.natDegree_one]
  have heu_C : e ↑u = Polynomial.C ((e ↑u).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have heui_C : e ↑u⁻¹ = Polynomial.C ((e ↑u⁻¹).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hmul0 : (e ↑u).coeff 0 * (e ↑u⁻¹).coeff 0 = 1 := by
    have h1 := congrArg (fun P => P.coeff 0) hmul
    rw [heu_C, heui_C, ← Polynomial.C_mul, Polynomial.coeff_C_zero, Polynomial.coeff_one_zero] at h1
    exact h1
  let f := (e ↑u).coeff 0
  let g := (e ↑u⁻¹).coeff 0
  have hf_ne : f ≠ 0 := left_ne_zero_of_mul (by rw [hmul0]; exact one_ne_zero)
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (by rw [hmul0]; exact one_ne_zero)
  have hdeg2 : f.natDegree + g.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hf_ne hg_ne, hmul0, Polynomial.natDegree_one]
  let c₀ : L := f.coeff 0
  have hf_C : f = Polynomial.C c₀ :=
    Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hc_ne : c₀ ≠ 0 := fun h0 => hf_ne (by rw [hf_C, h0, Polynomial.C_0])
  refine ⟨c₀, hc_ne, ?_⟩
  apply e.injective
  rw [heu_C]
  change Polynomial.C f = bivToPolyPoly L (MvPolynomial.C c₀)
  rw [hf_C, bivToPolyPoly_C_const]

omit [IsAlgClosed L] in
private theorem exists_eval_ne_zero_of_ne_zero {R : Polynomial L} (hR : R ≠ 0) :
    ∃ x : L, Polynomial.eval x R ≠ 0 := by
  classical
  by_contra hall
  have hall' : ∀ x : L, Polynomial.eval x R = 0 :=
    fun x => Classical.not_not.mp (not_exists.mp hall x)
  let S : Finset L := (Finset.range (R.roots.card + 1)).image (Nat.cast : ℕ → L)
  have hS_sub : S ⊆ R.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr (hall' x))
  have hcard_S : S.card = R.roots.card + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle1 : S.card ≤ R.roots.toFinset.card := Finset.card_le_card hS_sub
  have hle2 : R.roots.toFinset.card ≤ R.roots.card := Multiset.toFinset_card_le R.roots
  omega

/-- Over an algebraically closed field of characteristic zero, if `¬ IsUnit A` and every common zero
`(x, y) ∈ L × L` of `A` is also a zero of `B`, then `A` and `B` are **not** relatively prime. -/
theorem not_isRelPrime_of_forall_aeval_eq_zero {A B : MvPolynomial (Fin 2) L}
    (hA_nu : ¬ IsUnit A)
    (hzero : ∀ x y : L, MvPolynomial.aeval ![x, y] A = 0 → MvPolynomial.aeval ![x, y] B = 0) :
    ¬ IsRelPrime A B := by
  intro hRel
  by_cases hA0 : A = 0
  · subst hA0
    have hB_unit : IsUnit B := hRel (dvd_zero B) dvd_rfl
    obtain ⟨c, hc_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly hB_unit
    have h0 := hzero 0 0 (map_zero _)
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
    exact hc_ne h0
  · obtain ⟨⟨A₁, B₁, R₁, hR₁_ne, hAB₁⟩, ⟨A₂, B₂, R₂, hR₂_ne, hAB₂⟩⟩ :=
      exists_univariate_eliminants_of_isRelPrime hRel
    let P := bivToPolyPoly L A
    have hP_ne : P ≠ 0 := fun h0 => hA0 ((bivToPolyPoly L).injective (by simpa [P] using h0))
    have haev_P : ∀ x y : L, MvPolynomial.aeval ![x, y] A =
        Polynomial.eval x (P.map (Polynomial.evalRingHom y)) := by
      intro x y
      have hA_eq : A = (bivToPolyPoly L).symm P := ((bivToPolyPoly L).symm_apply_apply A).symm
      rw [hA_eq]
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
      | monomial n f =>
        have hsymm_m : (bivToPolyPoly L).symm (Polynomial.monomial n f) =
            Polynomial.aeval (X (1 : Fin 2)) f * (X (0 : Fin 2)) ^ n := by
          apply (bivToPolyPoly L).injective
          rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, bivToPolyPoly_aeval_X_one,
            bivToPolyPoly_X_zero, Polynomial.C_mul_X_pow_eq_monomial]
        rw [hsymm_m, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.coe_evalRingHom]
        congr 1
        let hom1 : Polynomial L →ₐ[L] L :=
          (MvPolynomial.aeval ![x, y]).comp (Polynomial.aeval (X (1 : Fin 2)))
        have heq : hom1 = Polynomial.aeval y := by
          apply Polynomial.algHom_ext
          simp [hom1]
        exact congrArg (fun g => g f) heq
    by_cases hPdeg : P.natDegree = 0
    · have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hPdeg
      let f := P.coeff 0
      have hf_ne : f ≠ 0 := fun h0 => hP_ne (by rw [hPC]; change Polynomial.C f = 0; rw [h0, Polynomial.C_0])
      have hf_deg : f.degree ≠ 0 := by
        intro hfd0
        let c₀ : L := f.coeff 0
        have hfC : f = Polynomial.C c₀ :=
          Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
            (le_of_eq hfd0))
        have hc_ne : c₀ ≠ 0 := fun h0 => hf_ne (by rw [hfC, h0, Polynomial.C_0])
        have hAC : A = MvPolynomial.C c₀ := by
          apply (bivToPolyPoly L).injective
          change P = bivToPolyPoly L (MvPolynomial.C c₀)
          rw [hPC, show P.coeff 0 = f from rfl, hfC, bivToPolyPoly_C_const]
        exact hA_nu (hAC ▸ (IsUnit.mk0 c₀ hc_ne).map MvPolynomial.C)
      obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root f hf_deg
      rw [Polynomial.IsRoot.def] at hy₀
      obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero_of_ne_zero hR₁_ne
      have hA_zero : MvPolynomial.aeval ![x₀, y₀] A = 0 := by
        rw [haev_P, hPC, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom]
        exact hy₀
      have hB_zero : MvPolynomial.aeval ![x₀, y₀] B = 0 := hzero x₀ y₀ hA_zero
      have hR₁_zero := congrArg (MvPolynomial.aeval ![x₀, y₀]) hAB₁
      simp only [map_add, map_mul, hA_zero, hB_zero, mul_zero, add_zero] at hR₁_zero
      have hR₁_ev : MvPolynomial.aeval ![x₀, y₀]
            (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) R₁) =
          Polynomial.eval x₀ R₁ := by
        let hom1 : Polynomial L →ₐ[L] L :=
          (MvPolynomial.aeval (R := L) ![x₀, y₀]).comp
            (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L))
        have heq : hom1 = Polynomial.aeval x₀ := by
          apply Polynomial.algHom_ext; simp [hom1]
        exact congrArg (fun g => g R₁) heq
      rw [hR₁_ev] at hR₁_zero
      exact hx₀ hR₁_zero.symm
    · have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
      obtain ⟨y₀, hy₀⟩ := exists_eval_ne_zero_of_ne_zero (mul_ne_zero hlc_ne hR₂_ne)
      rw [Polynomial.eval_mul] at hy₀
      have hlc_y₀ : Polynomial.eval y₀ P.leadingCoeff ≠ 0 := left_ne_zero_of_mul hy₀
      have hR₂_y₀ : Polynomial.eval y₀ R₂ ≠ 0 := right_ne_zero_of_mul hy₀
      let Py := P.map (Polynomial.evalRingHom y₀)
      have hPy_coeff : Py.coeff P.natDegree ≠ 0 := by
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
        exact hlc_y₀
      have hPy_ne : Py ≠ 0 := fun h0 => hPy_coeff (by simp [h0])
      have hPy_deg_pos : 1 ≤ Py.natDegree := by
        have hle : P.natDegree ≤ Py.natDegree := Polynomial.le_natDegree_of_ne_zero hPy_coeff
        omega
      have hPy_deg_ne : Py.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hPy_ne]
        exact_mod_cast (show Py.natDegree ≠ 0 by omega)
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root Py hPy_deg_ne
      rw [Polynomial.IsRoot.def] at hx₀
      have hA_zero : MvPolynomial.aeval ![x₀, y₀] A = 0 := (haev_P x₀ y₀).trans hx₀
      have hB_zero : MvPolynomial.aeval ![x₀, y₀] B = 0 := hzero x₀ y₀ hA_zero
      have hR₂_zero := congrArg (MvPolynomial.aeval ![x₀, y₀]) hAB₂
      simp only [map_add, map_mul, hA_zero, hB_zero, mul_zero, add_zero] at hR₂_zero
      have hR₂_ev : MvPolynomial.aeval ![x₀, y₀]
            (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) R₂) =
          Polynomial.eval y₀ R₂ := by
        let hom1 : Polynomial L →ₐ[L] L :=
          (MvPolynomial.aeval (R := L) ![x₀, y₀]).comp
            (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
        have heq : hom1 = Polynomial.aeval y₀ := by
          apply Polynomial.algHom_ext; simp [hom1]
        exact congrArg (fun g => g R₂) heq
      rw [hR₂_ev] at hR₂_zero
      exact hR₂_y₀ hR₂_zero.symm

omit [CharZero L] [IsAlgClosed L] in
private theorem coeff_add_eq_mul_of_natDegree_le {R : Type*} [CommSemiring R]
    {F G : Polynomial R} {i j : ℕ} (hF : F.natDegree ≤ i) (hG : G.natDegree ≤ j) :
    (F * G).coeff (i + j) = F.coeff i * G.coeff j := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (i, j)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases hxi : i < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF hxi), zero_mul]
    · have hxj : j < x.2 := by
        have : x.1 ≠ i := fun h1 => hne (Prod.ext h1 (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hG hxj), mul_zero]
  · intro hnot
    have hmem : (i, j) ∈ Finset.antidiagonal (i + j) := Finset.mem_antidiagonal.mpr rfl
    exact absurd hmem hnot

omit [CharZero L] [IsAlgClosed L] in
private theorem natDegree_and_coeff_linear_pow {a b : Polynomial L} (n : ℕ) :
    ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).natDegree ≤ n ∧
      ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).coeff n = b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hlin_deg : (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      rw [mul_comm, Polynomial.C_mul_X_eq_monomial]
      exact Polynomial.natDegree_monomial_le b
    have hlin_coeff : (Polynomial.C a + Polynomial.X * Polynomial.C b).coeff 1 = b := by
      simp [Polynomial.coeff_C]
    rw [pow_succ, pow_succ]
    refine ⟨?_, ?_⟩
    · exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add ih.1 hlin_deg)
    · rw [coeff_add_eq_mul_of_natDegree_le ih.1 hlin_deg, ih.2, hlin_coeff]

omit [CharZero L] [IsAlgClosed L] in
/-- For any nonzero bivariate polynomial `P ∈ L[U, V]` and any non-collinear curve `(p, q)` with
tangent-parallel velocity `(u, v)` (`u ≠ 0`), the coefficient of `γ ^ P.totalDegree` in
`P(sweepT₁ p u, sweepT₂ q v)` is **nonzero** and equals the top homogeneous part of `P` evaluated
at `(u, v)`. -/
theorem coeff_totalDegree_sweep_ne_zero {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    {P : MvPolynomial (Fin 2) L} (hP : P ≠ 0) :
    let d := P.totalDegree
    (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)).coeff d =
      (∑ m ∈ P.support, if m 0 + m 1 = d then
        Polynomial.C (P.coeff m) * u ^ (m 0) * v ^ (m 1) else 0) ∧
    (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)).coeff d ≠ 0 := by
  classical
  intro d
  have hm_sum : ∀ m : Fin 2 →₀ ℕ, (m.sum fun _ e => e) = m 0 + m 1 := by
    intro m
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hm_le : ∀ m ∈ P.support, m 0 + m 1 ≤ d := by
    intro m hm
    rw [← hm_sum m]
    exact Finset.le_sup (f := fun μ : Fin 2 →₀ ℕ => μ.sum fun _ e => e) hm
  have hP_sum : P = ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m) := P.as_sum
  have hcoeff_eq :
      (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P)).coeff d =
        ∑ m ∈ P.support, if m 0 + m 1 = d then
          Polynomial.C (P.coeff m) * u ^ (m 0) * v ^ (m 1) else 0 := by
    conv_lhs => rw [hP_sum]
    rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.aeval_monomial, map_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
      map_mul, map_pow, map_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      bivToPolyPoly_sweepT₁, bivToPolyPoly_sweepT₂]
    have hC : bivToPolyPoly L (algebraMap L (MvPolynomial (Fin 2) L) (P.coeff m)) =
        Polynomial.C (Polynomial.C (P.coeff m)) := by
      rw [MvPolynomial.algebraMap_eq, bivToPolyPoly_C_const]
    rw [hC, mul_assoc, Polynomial.coeff_C_mul]
    obtain ⟨hdeg1, hcf1⟩ := natDegree_and_coeff_linear_pow (a := p) (b := u) (m 0)
    obtain ⟨hdeg2, hcf2⟩ := natDegree_and_coeff_linear_pow (a := q) (b := v) (m 1)
    split_ifs with hmd
    · rw [← hmd, coeff_add_eq_mul_of_natDegree_le hdeg1 hdeg2, hcf1, hcf2, ← mul_assoc]
    · have hlt : m 0 + m 1 < d := lt_of_le_of_ne (hm_le m hm) hmd
      have hdeg_prod : (((Polynomial.C p + Polynomial.X * Polynomial.C u) ^ m 0) *
          ((Polynomial.C q + Polynomial.X * Polynomial.C v) ^ m 1)).natDegree < d :=
        lt_of_le_of_lt Polynomial.natDegree_mul_le (lt_of_le_of_lt (Nat.add_le_add hdeg1 hdeg2) hlt)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_prod, mul_zero]
  refine ⟨hcoeff_eq, ?_⟩
  rw [hcoeff_eq]
  intro hsum0
  let mkExp : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun i j => Finsupp.single 0 i + Finsupp.single 1 j
  have hmk0 : ∀ i j, mkExp i j 0 = i := fun i j => by simp [mkExp]
  have hmk1 : ∀ i j, mkExp i j 1 = j := fun i j => by simp [mkExp]
  have hmk_eq : ∀ m : Fin 2 →₀ ℕ, mkExp (m 0) (m 1) = m := by
    intro m; ext k; fin_cases k <;> simp [mkExp]
  obtain ⟨m₀, hm₀, hm₀_sup⟩ :=
    Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP)
      (fun m => m.sum fun _ e => e)
  have hm₀_d : m₀ 0 + m₀ 1 = d := by
    rw [← hm_sum m₀]
    exact hm₀_sup.symm
  let R_top : Polynomial L :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial j (P.coeff (mkExp (d - j) j))
  have hR_ne : R_top ≠ 0 := by
    intro h0
    have h1 := congrArg (fun R => R.coeff (m₀ 1)) h0
    simp only [R_top, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at h1
    rw [Finset.sum_eq_single (m₀ 1)] at h1
    · simp only [ ↓reduceIte] at h1
      have hsub : d - m₀ 1 = m₀ 0 := by omega
      rw [hsub, hmk_eq m₀] at h1
      exact (MvPolynomial.mem_support_iff.mp hm₀) h1
    · intro b _ hb; simp [hb]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hR_eval_eq :
      ∑ j ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff (mkExp (d - j) j)) * u ^ (d - j) * v ^ j =
      ∑ m ∈ P.support, if m 0 + m 1 = d then
        Polynomial.C (P.coeff m) * u ^ (m 0) * v ^ (m 1) else 0 := by
    rw [← Finset.sum_filter]
    let S_d : Finset (Fin 2 →₀ ℕ) := (Finset.range (d + 1)).image (fun j => mkExp (d - j) j)
    have himg : ∑ m ∈ S_d, Polynomial.C (P.coeff m) * u ^ (m 0) * v ^ (m 1) =
        ∑ j ∈ Finset.range (d + 1),
          Polynomial.C (P.coeff (mkExp (d - j) j)) * u ^ (d - j) * v ^ j := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmk0, hmk1]
      · intro j₁ _ j₂ _ h12
        have := congrArg (fun m => m 1) h12
        simpa [hmk1] using this
    rw [← himg]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      refine Finset.mem_image.mpr ⟨m 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show d - m 1 = m 0 by omega, hmk_eq]
    · intro m hmS hnot
      rw [Finset.mem_image] at hmS
      rcases hmS with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have hmd : mkExp (d - j) j 0 + mkExp (d - j) j 1 = d := by
        rw [hmk0, hmk1]; omega
      have hnsupp : mkExp (d - j) j ∉ P.support := fun hs =>
        hnot (Finset.mem_filter.mpr ⟨hs, hmd⟩)
      have hc0 : P.coeff (mkExp (d - j) j) = 0 := MvPolynomial.notMem_support_iff.mp hnsupp
      simp [hc0]
  rw [← hR_eval_eq] at hsum0
  let amP := algebraMap (Polynomial L) (FractionRing (Polynomial L))
  have hinjP := IsFractionRing.injective (Polynomial L) (FractionRing (Polynomial L))
  have huF : amP u ≠ 0 := fun h0 => hu (hinjP (h0.trans (map_zero amP).symm))
  have haev_R : (amP u) ^ d * Polynomial.aeval (amP v / amP u) R_top =
      amP (∑ j ∈ Finset.range (d + 1),
        Polynomial.C (P.coeff (mkExp (d - j) j)) * u ^ (d - j) * v ^ j) := by
    dsimp [R_top]
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.aeval_monomial]
    have h1 : algebraMap L (FractionRing (Polynomial L)) (P.coeff (mkExp (d - j) j)) =
        amP (Polynomial.C (P.coeff (mkExp (d - j) j))) := rfl
    rw [h1, div_pow, ← mul_assoc, mul_comm ((amP u) ^ d)]
    have hpow_split : (amP u) ^ d = (amP u) ^ (d - j) * (amP u) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow_split, mul_assoc, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j huF)]
    simp only [map_mul, map_pow]
    ring
  rw [hsum0, map_zero] at haev_R
  have haev0 : Polynomial.aeval (amP v / amP u) R_top = 0 :=
    (mul_eq_zero.mp haev_R).resolve_left (pow_ne_zero d huF)
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_aeval_eq_zero_ratFunc hR_ne haev0
  have hc' : amP (Polynomial.C c) = amP v / amP u := hc
  rw [eq_div_iff huF, ← map_mul] at hc'
  have hv_eq : v = Polynomial.C c * u := (hinjP hc').symm
  have hqp : q.derivative = Polynomial.C c * p.derivative := by
    apply mul_right_cancel₀ hu
    calc q.derivative * u = p.derivative * v := hpar.symm
      _ = p.derivative * (Polynomial.C c * u) := by rw [hv_eq]
      _ = (Polynomial.C c * p.derivative) * u := by ring
  have hqp' : q.derivative.derivative = Polynomial.C c * p.derivative.derivative := by
    rw [hqp, Polynomial.derivative_C_mul]
  apply hwr
  rw [hqp', hqp]
  ring

omit [CharZero L] [IsAlgClosed L] in
private theorem wronskian_zero_of_linear_deriv_eq_zero {p q : Polynomial L} {α β : L}
    (hne : α ≠ 0 ∨ β ≠ 0) (hlin : Polynomial.C α * p.derivative + Polynomial.C β * q.derivative = 0) :
    p.derivative * q.derivative.derivative = q.derivative * p.derivative.derivative := by
  have hlin' : Polynomial.C α * p.derivative.derivative +
      Polynomial.C β * q.derivative.derivative = 0 := by
    have h1 := congrArg Polynomial.derivative hlin
    simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_zero] using h1
  rcases hne with hα | hβ
  · have hCα : Polynomial.C α ≠ 0 := Polynomial.C_ne_zero.mpr hα
    apply mul_left_cancel₀ hCα
    linear_combination q.derivative.derivative * hlin - q.derivative * hlin'
  · have hCβ : Polynomial.C β ≠ 0 := Polynomial.C_ne_zero.mpr hβ
    apply mul_left_cancel₀ hCβ
    linear_combination p.derivative * hlin' - p.derivative.derivative * hlin

omit [CharZero L] [IsAlgClosed L] in
private theorem irreducible_ringEquiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) {x : A} (hx : Irreducible x) : Irreducible (e x) := by
  refine irreducible_iff.mpr ⟨fun hu => hx.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map e.symm.toRingHom.toMonoidHom
    simpa using this
  · have h1 : x = e.symm a * e.symm b := by
      rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit h1 with hua | hub
    · left
      have := hua.map e.toRingHom.toMonoidHom
      simpa using this
    · right
      have := hub.map e.toRingHom.toMonoidHom
      simpa using this

omit [CharZero L] [IsAlgClosed L] in
/-- Any nondegenerate affine-linear bivariate polynomial `C α * X 0 + C β * X 1 + C δ`
(`(α, β) ≠ (0, 0)`) over a field `L` is irreducible in `MvPolynomial (Fin 2) L`. -/
theorem irreducible_linear_mvPoly {α β δ : L} (hne : α ≠ 0 ∨ β ≠ 0) :
    Irreducible (MvPolynomial.C α * X (0 : Fin 2) + MvPolynomial.C β * X (1 : Fin 2) +
      MvPolynomial.C δ) := by
  have hirr_X0 : Irreducible (X (0 : Fin 2) : MvPolynomial (Fin 2) L) := by
    let e := bivToPolyPoly L
    have hirr_X : Irreducible (Polynomial.X : Polynomial (Polynomial L)) := by
      refine irreducible_iff.mpr ⟨?_, ?_⟩
      · intro hu
        rcases hu with ⟨u, hu_eq⟩
        have hmul : ↑u * ↑u⁻¹ = (1 : Polynomial (Polynomial L)) := Units.mul_inv u
        have hu_ne : (↑u : Polynomial (Polynomial L)) ≠ 0 :=
          left_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
        have hui_ne : (↑u⁻¹ : Polynomial (Polynomial L)) ≠ 0 :=
          right_ne_zero_of_mul (by rw [hmul]; exact one_ne_zero)
        have hdeg := Polynomial.natDegree_mul hu_ne hui_ne
        rw [hmul, Polynomial.natDegree_one, hu_eq, Polynomial.natDegree_X] at hdeg
        omega
      · intro a b hab
        have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ Polynomial.X_ne_zero)
        have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ Polynomial.X_ne_zero)
        have hdeg := Polynomial.natDegree_mul ha_ne hb_ne
        rw [← hab, Polynomial.natDegree_X] at hdeg
        rcases (show a.natDegree = 0 ∨ b.natDegree = 0 by omega) with ha0 | hb0
        · left
          have haC : a = Polynomial.C (a.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero ha0
          have hc1 := congrArg (fun P => P.coeff 1) hab
          rw [Polynomial.coeff_X_one, haC, Polynomial.coeff_C_mul] at hc1
          have ha0_ne : a.coeff 0 ≠ 0 := left_ne_zero_of_mul (hc1 ▸ one_ne_zero)
          have hb1_ne : b.coeff 1 ≠ 0 := right_ne_zero_of_mul (hc1 ▸ one_ne_zero)
          have hdeg0 := Polynomial.natDegree_mul ha0_ne hb1_ne
          rw [← hc1, Polynomial.natDegree_one] at hdeg0
          have ha0C : a.coeff 0 = Polynomial.C ((a.coeff 0).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have hc00_ne : (a.coeff 0).coeff 0 ≠ 0 :=
            fun h0 => ha0_ne (by rw [ha0C, h0, Polynomial.C_0])
          rw [haC, ha0C]
          exact ((IsUnit.mk0 _ hc00_ne).map Polynomial.C).map Polynomial.C
        · right
          have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hb0
          have hc1 := congrArg (fun P => P.coeff 1) hab
          rw [mul_comm a b] at hc1
          rw [Polynomial.coeff_X_one, hbC, Polynomial.coeff_C_mul] at hc1
          have hb0_ne : b.coeff 0 ≠ 0 := left_ne_zero_of_mul (hc1 ▸ one_ne_zero)
          have ha1_ne : a.coeff 1 ≠ 0 := right_ne_zero_of_mul (hc1 ▸ one_ne_zero)
          have hdeg0 := Polynomial.natDegree_mul hb0_ne ha1_ne
          rw [← hc1, Polynomial.natDegree_one] at hdeg0
          have hb0C : b.coeff 0 = Polynomial.C ((b.coeff 0).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero (by omega)
          have hc00_ne : (b.coeff 0).coeff 0 ≠ 0 :=
            fun h0 => hb0_ne (by rw [hb0C, h0, Polynomial.C_0])
          rw [hbC, hb0C]
          exact ((IsUnit.mk0 _ hc00_ne).map Polynomial.C).map Polynomial.C
    have hX0 : e.symm Polynomial.X = X (0 : Fin 2) := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      exact bivToPolyPoly_X_zero.symm
    rw [← hX0]
    exact irreducible_ringEquiv e.symm.toRingEquiv hirr_X
  by_cases hα : α ≠ 0
  · let f1 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      MvPolynomial.aeval ![MvPolynomial.C α * X 0 + MvPolynomial.C β * X 1 + MvPolynomial.C δ, X 1]
    let f2 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      MvPolynomial.aeval ![MvPolynomial.C α⁻¹ * (X 0 - MvPolynomial.C β * X 1 - MvPolynomial.C δ), X 1]
    have h12 : f2.comp f1 = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change f2 (f1 (X 0)) = X 0
        simp only [f1, f2, map_add, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hα1 : MvPolynomial.C α * MvPolynomial.C α⁻¹ = (1 : MvPolynomial (Fin 2) L) := by
          rw [← map_mul, mul_inv_cancel₀ hα, map_one]
        linear_combination
          (X (0 : Fin 2) - MvPolynomial.C β * X 1 - MvPolynomial.C δ) * hα1
      · change f2 (f1 (X 1)) = X 1; simp [f1, f2]
    have h21 : f1.comp f2 = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change f1 (f2 (X 0)) = X 0
        simp only [f1, f2, map_sub, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hα1 : MvPolynomial.C α⁻¹ * MvPolynomial.C α = (1 : MvPolynomial (Fin 2) L) := by
          rw [← map_mul, inv_mul_cancel₀ hα, map_one]
        linear_combination (X (0 : Fin 2) : MvPolynomial (Fin 2) L) * hα1
      · change f1 (f2 (X 1)) = X 1; simp [f1, f2]
    let Φ : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
      AlgEquiv.ofAlgHom f1 f2 h21 h12
    have hΦX : Φ (X 0) = MvPolynomial.C α * X 0 + MvPolynomial.C β * X 1 + MvPolynomial.C δ := by
      simp [Φ, f1]
    rw [← hΦX]
    exact irreducible_ringEquiv Φ.toRingEquiv hirr_X0
  · have hα0 : α = 0 := Classical.not_not.mp hα
    have hβ : β ≠ 0 := hne.resolve_left hα
    subst hα0
    let f1 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      MvPolynomial.aeval ![MvPolynomial.C β * X 1 + MvPolynomial.C δ, X 0]
    let f2 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      MvPolynomial.aeval ![X 1, MvPolynomial.C β⁻¹ * (X 0 - MvPolynomial.C δ)]
    have h12 : f2.comp f1 = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change f2 (f1 (X 0)) = X 0
        simp only [f1, f2, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ1 : MvPolynomial.C β * MvPolynomial.C β⁻¹ = (1 : MvPolynomial (Fin 2) L) := by
          rw [← map_mul, mul_inv_cancel₀ hβ, map_one]
        linear_combination (X (0 : Fin 2) - MvPolynomial.C δ) * hβ1
      · change f2 (f1 (X 1)) = X 1
        simp [f1, f2]
    have h21 : f1.comp f2 = AlgHom.id L _ := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change f1 (f2 (X 0)) = X 0; simp [f1, f2]
      · change f1 (f2 (X 1)) = X 1
        simp only [f1, f2, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hβ1 : MvPolynomial.C β⁻¹ * MvPolynomial.C β = (1 : MvPolynomial (Fin 2) L) := by
          rw [← map_mul, inv_mul_cancel₀ hβ, map_one]
        linear_combination (X (1 : Fin 2) : MvPolynomial (Fin 2) L) * hβ1
    let Φ : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
      AlgEquiv.ofAlgHom f1 f2 h21 h12
    have hΦX : Φ (X 0) = MvPolynomial.C 0 * X 0 + MvPolynomial.C β * X 1 + MvPolynomial.C δ := by
      simp [Φ, f1]
    rw [← hΦX]
    exact irreducible_ringEquiv Φ.toRingEquiv hirr_X0

omit [CharZero L] [IsAlgClosed L] in
/-- Explicit 6-monomial decomposition of any bivariate polynomial `Q₀` of `totalDegree ≤ 2`,
together with its `(bivToPolyPoly L (Q₀(T₁, T₂))).coeff 2` formula. -/
theorem eq_quadratic_of_totalDegree_le_two {Q₀ : MvPolynomial (Fin 2) L}
    (hdeg : Q₀.totalDegree ≤ 2) :
    ∃ a20 a11 a02 a10 a01 a00 : L,
      Q₀ = MvPolynomial.C a20 * (X 0) ^ 2 + MvPolynomial.C a11 * X 0 * X 1 +
          MvPolynomial.C a02 * (X 1) ^ 2 + MvPolynomial.C a10 * X 0 +
          MvPolynomial.C a01 * X 1 + MvPolynomial.C a00 := by
  classical
  let mkExp : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun i j => Finsupp.single 0 i + Finsupp.single 1 j
  have hmk0 : ∀ i j, mkExp i j 0 = i := fun i j => by simp [mkExp]
  have hmk1 : ∀ i j, mkExp i j 1 = j := fun i j => by simp [mkExp]
  have hmk_eq : ∀ m : Fin 2 →₀ ℕ, mkExp (m 0) (m 1) = m := by
    intro m; ext k; fin_cases k <;> simp [mkExp]
  refine ⟨Q₀.coeff (mkExp 2 0), Q₀.coeff (mkExp 1 1), Q₀.coeff (mkExp 0 2),
    Q₀.coeff (mkExp 1 0), Q₀.coeff (mkExp 0 1), Q₀.coeff (mkExp 0 0), ?_⟩
  have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) L) = MvPolynomial.monomial (mkExp 1 0) 1 := by
    simp [MvPolynomial.X, mkExp]
  have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) L) = MvPolynomial.monomial (mkExp 0 1) 1 := by
    simp [MvPolynomial.X, mkExp]
  have hmon :
      MvPolynomial.C (Q₀.coeff (mkExp 2 0)) * (X 0) ^ 2 +
        MvPolynomial.C (Q₀.coeff (mkExp 1 1)) * X 0 * X 1 +
        MvPolynomial.C (Q₀.coeff (mkExp 0 2)) * (X 1) ^ 2 +
        MvPolynomial.C (Q₀.coeff (mkExp 1 0)) * X 0 +
        MvPolynomial.C (Q₀.coeff (mkExp 0 1)) * X 1 +
        MvPolynomial.C (Q₀.coeff (mkExp 0 0)) =
      MvPolynomial.monomial (mkExp 2 0) (Q₀.coeff (mkExp 2 0)) +
        MvPolynomial.monomial (mkExp 1 1) (Q₀.coeff (mkExp 1 1)) +
        MvPolynomial.monomial (mkExp 0 2) (Q₀.coeff (mkExp 0 2)) +
        MvPolynomial.monomial (mkExp 1 0) (Q₀.coeff (mkExp 1 0)) +
        MvPolynomial.monomial (mkExp 0 1) (Q₀.coeff (mkExp 0 1)) +
        MvPolynomial.monomial (mkExp 0 0) (Q₀.coeff (mkExp 0 0)) := by
    rw [hX0, hX1, sq, sq]
    simp only [MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
    have e20 : mkExp 1 0 + mkExp 1 0 = mkExp 2 0 := by ext k; fin_cases k <;> simp [mkExp]
    have e11 : mkExp 1 0 + mkExp 0 1 = mkExp 1 1 := by ext k; fin_cases k <;> simp [mkExp]
    have e02 : mkExp 0 1 + mkExp 0 1 = mkExp 0 2 := by ext k; fin_cases k <;> simp [mkExp]
    have e00 : (0 : Fin 2 →₀ ℕ) = mkExp 0 0 := by ext k; fin_cases k <;> simp [mkExp]
    rw [e20, e11, e02, MvPolynomial.C_apply, e00]
  rw [hmon]
  ext m
  have hadd_c : ∀ A B : MvPolynomial (Fin 2) L, (A + B).coeff m = A.coeff m + B.coeff m :=
    fun A B => by simp
  simp only [hadd_c, MvPolynomial.coeff_monomial]
  have hm_sum : (m.sum fun _ e => e) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hneq : ∀ i j, mkExp i j = m ↔ i = m 0 ∧ j = m 1 := by
    intro i j
    constructor
    · intro h; rw [← h, hmk0, hmk1]; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact hmk_eq m
  simp only [hneq]
  by_cases hle : m 0 + m 1 ≤ 2
  · have hcases : (m 0 = 2 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 2) ∨
        (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) ∨ (m 0 = 0 ∧ m 1 = 0) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
    · conv_lhs => rw [← hmk_eq m, h0, h1]
      simp [h0, h1]
  · have hnsupp : m ∉ Q₀.support := by
      intro hs
      have := Finset.le_sup (f := fun μ : Fin 2 →₀ ℕ => μ.sum fun _ e => e) hs
      rw [hm_sum] at this
      exact hle (le_trans this hdeg)
    have hQ0 : Q₀.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnsupp
    rw [hQ0]
    have n1 : ¬ (2 = m 0 ∧ 0 = m 1) := by omega
    have n2 : ¬ (1 = m 0 ∧ 1 = m 1) := by omega
    have n3 : ¬ (0 = m 0 ∧ 2 = m 1) := by omega
    have n4 : ¬ (1 = m 0 ∧ 0 = m 1) := by omega
    have n5 : ¬ (0 = m 0 ∧ 1 = m 1) := by omega
    have n6 : ¬ (0 = m 0 ∧ 0 = m 1) := by omega
    simp [n1, n2, n3, n4, n5, n6]

/-- For any quadratic curve relation `Q₀(p, q) = 0` (`Q₀.totalDegree = 2`) on a non-collinear
curve `(p, q)` with primitive velocity `(u₀, v₀)` (`au * u₀ + bv * v₀ = 1`), the `γ²`-coefficient
of `Q₀(sweepT₁ p u₀, sweepT₂ q v₀)` is a **nonzero constant** in `L`. -/
theorem exists_eq_C_of_quadratic_curve_sweep {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {Q₀ : MvPolynomial (Fin 2) L} (hQ_deg : Q₀.totalDegree = 2)
    (hQ_curve : MvPolynomial.aeval ![p, q] Q₀ = 0) :
    ∃ c : L, c ≠ 0 ∧
      (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff 2 =
        Polynomial.C c := by
  have hp' : p.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  have hQ_ne : Q₀ ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hQ_deg; omega
  obtain ⟨_, hcoeff2_ne⟩ := coeff_totalDegree_sweep_ne_zero hwr hpar₀ hu₀ hQ_ne
  rw [hQ_deg] at hcoeff2_ne
  obtain ⟨a20, a11, a02, a10, a01, a00, hQ_eq⟩ :=
    eq_quadratic_of_totalDegree_le_two (le_of_eq hQ_deg)
  let h := (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff 2
  have hh_eq : h = Polynomial.C a20 * u₀ ^ 2 + Polynomial.C a11 * u₀ * v₀ +
      Polynomial.C a02 * v₀ ^ 2 := by
    dsimp [h]
    rw [hQ_eq]
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      bivToPolyPoly_sweepT₁, bivToPolyPoly_sweepT₂, bivToPolyPoly_C_const]
    let Ep := Polynomial.C p + Polynomial.X * Polynomial.C u₀
    let Eq := Polynomial.C q + Polynomial.X * Polynomial.C v₀
    change (Polynomial.C (Polynomial.C a20) * Ep ^ 2 +
      Polynomial.C (Polynomial.C a11) * Ep * Eq +
      Polynomial.C (Polynomial.C a02) * Eq ^ 2 +
      Polynomial.C (Polynomial.C a10) * Ep +
      Polynomial.C (Polynomial.C a01) * Eq +
      Polynomial.C (Polynomial.C a00)).coeff 2 = _
    have hexp :
        Polynomial.C (Polynomial.C a20) * Ep ^ 2 +
          Polynomial.C (Polynomial.C a11) * Ep * Eq +
          Polynomial.C (Polynomial.C a02) * Eq ^ 2 +
          Polynomial.C (Polynomial.C a10) * Ep +
          Polynomial.C (Polynomial.C a01) * Eq +
          Polynomial.C (Polynomial.C a00) =
        Polynomial.C (Polynomial.C a20 * p ^ 2 + Polynomial.C a11 * p * q +
            Polynomial.C a02 * q ^ 2 + Polynomial.C a10 * p +
            Polynomial.C a01 * q + Polynomial.C a00) +
          Polynomial.X * Polynomial.C (Polynomial.C (2 * a20) * p * u₀ +
            Polynomial.C a11 * p * v₀ + Polynomial.C a11 * q * u₀ +
            Polynomial.C (2 * a02) * q * v₀ + Polynomial.C a10 * u₀ +
            Polynomial.C a01 * v₀) +
          Polynomial.X ^ 2 * Polynomial.C (Polynomial.C a20 * u₀ ^ 2 +
            Polynomial.C a11 * u₀ * v₀ + Polynomial.C a02 * v₀ ^ 2) := by
      dsimp [Ep, Eq]
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
      ring
    rw [hexp]
    have hc2_gen : ∀ (r0 r1 r2 : Polynomial L),
        (Polynomial.C r0 + Polynomial.X * Polynomial.C r1 +
          Polynomial.X ^ 2 * Polynomial.C r2).coeff 2 = r2 := by
      intro r0 r1 r2
      have hX1 : Polynomial.X * Polynomial.C r1 = Polynomial.monomial 1 r1 := by
        rw [mul_comm, Polynomial.C_mul_X_eq_monomial]
      have hX2 : Polynomial.X ^ 2 * Polynomial.C r2 = Polynomial.monomial 2 r2 := by
        rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hX1, hX2]
      simp [Polynomial.coeff_monomial]
    exact hc2_gen _ _ _
  have htop_ne : a20 ≠ 0 ∨ a11 ≠ 0 ∨ a02 ≠ 0 := by
    by_contra h0
    rcases not_or.mp h0 with ⟨h1, h23⟩
    rcases not_or.mp h23 with ⟨h2, h3⟩
    apply hcoeff2_ne
    change h = 0
    rw [hh_eq, Classical.not_not.mp h1, Classical.not_not.mp h2, Classical.not_not.mp h3]
    simp
  have hfac_bin : ∃ α₁ β₁ α₂ β₂ : L,
      (∀ (U V : Polynomial L),
        Polynomial.C a20 * U ^ 2 + Polynomial.C a11 * U * V + Polynomial.C a02 * V ^ 2 =
          (Polynomial.C α₁ * U + Polynomial.C β₁ * V) *
            (Polynomial.C α₂ * U + Polynomial.C β₂ * V)) := by
    by_cases ha20 : a20 = 0
    · refine ⟨0, 1, a11, a02, fun U V => ?_⟩
      rw [ha20, map_zero, map_one]
      ring
    · let Pq : Polynomial L := Polynomial.C a20 * Polynomial.X ^ 2 +
        Polynomial.C a11 * Polynomial.X + Polynomial.C a02
      have hPq_c2 : Pq.coeff 2 = a20 := by
        dsimp [Pq]
        simp [Polynomial.coeff_X_pow]
      have hPq_ne : Pq ≠ 0 := fun h0 => ha20 (by simpa [h0] using hPq_c2.symm)
      have hPq_deg : Pq.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hPq_ne]
        have hle : 2 ≤ Pq.natDegree := Polynomial.le_natDegree_of_ne_zero (hPq_c2 ▸ ha20)
        exact_mod_cast (show Pq.natDegree ≠ 0 by omega)
      obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root Pq hPq_deg
      rw [Polynomial.IsRoot.def] at hr₁
      have hr₁_eq : a20 * r₁ ^ 2 + a11 * r₁ + a02 = 0 := by
        simpa [Pq] using hr₁
      have ha02_eq : a02 = - (a20 * r₁ ^ 2 + a11 * r₁) := by
        linear_combination hr₁_eq
      refine ⟨1, -r₁, a20, a20 * r₁ + a11, fun U V => ?_⟩
      rw [ha02_eq]
      simp only [map_one, map_neg, map_add, map_mul, map_pow]
      ring
  obtain ⟨α₁, β₁, α₂, β₂, hfac⟩ := hfac_bin
  have h1_ne : α₁ ≠ 0 ∨ β₁ ≠ 0 := by
    by_contra h0
    rcases not_or.mp h0 with ⟨h1, h2⟩
    apply hcoeff2_ne
    change h = 0
    rw [hh_eq, hfac u₀ v₀, Classical.not_not.mp h1, Classical.not_not.mp h2, map_zero]
    ring
  have h2_ne : α₂ ≠ 0 ∨ β₂ ≠ 0 := by
    by_contra h0
    rcases not_or.mp h0 with ⟨h1, h2⟩
    apply hcoeff2_ne
    change h = 0
    rw [hh_eq, hfac u₀ v₀, Classical.not_not.mp h1, Classical.not_not.mp h2, map_zero]
    ring
  have hcurve_exp : Polynomial.C a20 * p ^ 2 + Polynomial.C a11 * p * q +
      Polynomial.C a02 * q ^ 2 + Polynomial.C a10 * p + Polynomial.C a01 * q +
      Polynomial.C a00 = 0 := by
    have h1 := hQ_curve
    rw [hQ_eq] at h1
    simpa only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] using h1
  let D_lin : L := α₁ * β₂ - α₂ * β₁
  by_cases hD_lin : D_lin ≠ 0
  · exfalso
    let c₂ : L := (a10 * β₂ - a01 * α₂) * D_lin⁻¹
    let c₁ : L := (a01 * α₁ - a10 * β₁) * D_lin⁻¹
    have hc_10 : α₁ * c₂ + α₂ * c₁ = a10 := by
      apply mul_right_cancel₀ hD_lin
      have hinv : D_lin⁻¹ * D_lin = 1 := inv_mul_cancel₀ hD_lin
      calc (α₁ * c₂ + α₂ * c₁) * D_lin
          = (α₁ * (a10 * β₂ - a01 * α₂) + α₂ * (a01 * α₁ - a10 * β₁)) * (D_lin⁻¹ * D_lin) := by
            dsimp [c₁, c₂]; ring
        _ = a10 * D_lin := by rw [hinv]; dsimp [D_lin]; ring
    have hc_01 : β₁ * c₂ + β₂ * c₁ = a01 := by
      apply mul_right_cancel₀ hD_lin
      have hinv : D_lin⁻¹ * D_lin = 1 := inv_mul_cancel₀ hD_lin
      calc (β₁ * c₂ + β₂ * c₁) * D_lin
          = (β₁ * (a10 * β₂ - a01 * α₂) + β₂ * (a01 * α₁ - a10 * β₁)) * (D_lin⁻¹ * D_lin) := by
            dsimp [c₁, c₂]; ring
        _ = a01 * D_lin := by rw [hinv]; dsimp [D_lin]; ring
    let L₁p : Polynomial L := Polynomial.C α₁ * p + Polynomial.C β₁ * q + Polynomial.C c₁
    let L₂p : Polynomial L := Polynomial.C α₂ * p + Polynomial.C β₂ * q + Polynomial.C c₂
    let κ : L := c₁ * c₂ - a00
    have hprod_κ : L₁p * L₂p = Polynomial.C κ := by
      have hquad_pq := hfac p q
      dsimp only [L₁p, L₂p, κ]
      have h10C : Polynomial.C α₁ * Polynomial.C c₂ + Polynomial.C α₂ * Polynomial.C c₁ =
          Polynomial.C a10 := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, hc_10]
      have h01C : Polynomial.C β₁ * Polynomial.C c₂ + Polynomial.C β₂ * Polynomial.C c₁ =
          Polynomial.C a01 := by
        rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add, hc_01]
      have hc12 : Polynomial.C (c₁ * c₂) = Polynomial.C c₁ * Polynomial.C c₂ := Polynomial.C_mul
      rw [Polynomial.C_sub, hc12]
      linear_combination hcurve_exp - hquad_pq + p * h10C + q * h01C
    by_cases hκ : κ = 0
    · rw [hκ, Polynomial.C_0] at hprod_κ
      rcases mul_eq_zero.mp hprod_κ with hL1 | hL2
      · have hd := congrArg Polynomial.derivative hL1
        simp only [L₁p, Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, add_zero, Polynomial.derivative_zero] at hd
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero h1_ne hd)
      · have hd := congrArg Polynomial.derivative hL2
        simp only [L₂p, Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, add_zero, Polynomial.derivative_zero] at hd
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero h2_ne hd)
    · have hCκ_ne : Polynomial.C κ ≠ (0 : Polynomial L) := Polynomial.C_ne_zero.mpr hκ
      have hL1_ne : L₁p ≠ 0 := left_ne_zero_of_mul (hprod_κ ▸ hCκ_ne)
      have hL2_ne : L₂p ≠ 0 := right_ne_zero_of_mul (hprod_κ ▸ hCκ_ne)
      have hdeg := Polynomial.natDegree_mul hL1_ne hL2_ne
      rw [hprod_κ, Polynomial.natDegree_C] at hdeg
      have hL1_C : L₁p = Polynomial.C (L₁p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hd := congrArg Polynomial.derivative hL1_C
      simp only [L₁p, Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_C, add_zero] at hd
      exact hwr (wronskian_zero_of_linear_deriv_eq_zero h1_ne hd)
  · have hD0 : α₁ * β₂ = α₂ * β₁ := sub_eq_zero.mp (Classical.not_not.mp hD_lin)
    have hex_c : ∃ c₀ : L, c₀ ≠ 0 ∧ α₂ = c₀ * α₁ ∧ β₂ = c₀ * β₁ := by
      by_cases hα₁ : α₁ ≠ 0
      · refine ⟨α₂ * α₁⁻¹, ?_, by field_simp [hα₁], ?_⟩
        · intro h0
          have hα₂0 : α₂ = 0 := by
            have := congrArg (· * α₁) h0
            simpa [inv_mul_cancel_right₀ hα₁] using this
          have hβ₂0 : β₂ = 0 := by
            rw [hα₂0, zero_mul] at hD0
            exact (mul_eq_zero.mp hD0).resolve_left hα₁
          exact h2_ne.elim (fun h => h hα₂0) (fun h => h hβ₂0)
        · apply mul_right_cancel₀ hα₁
          symm
          calc α₂ * α₁⁻¹ * β₁ * α₁ = α₂ * β₁ * (α₁⁻¹ * α₁) := by ring
            _ = α₁ * β₂ * 1 := by rw [← hD0, inv_mul_cancel₀ hα₁]
            _ = β₂ * α₁ := by ring
      · have hα₁0 : α₁ = 0 := Classical.not_not.mp hα₁
        have hβ₁ : β₁ ≠ 0 := h1_ne.resolve_left hα₁
        have hα₂0 : α₂ = 0 := by
          rw [hα₁0, zero_mul] at hD0
          exact (mul_eq_zero.mp hD0.symm).resolve_right hβ₁
        have hβ₂ : β₂ ≠ 0 := h2_ne.resolve_left (by simp [hα₂0])
        exact ⟨β₂ * β₁⁻¹, mul_ne_zero hβ₂ (inv_ne_zero hβ₁),
          by simp [hα₁0, hα₂0], by field_simp [hβ₁]⟩
    obtain ⟨c₀, hc₀_ne, hα₂_eq, hβ₂_eq⟩ := hex_c
    let Δ : L := α₁ * a01 - β₁ * a10
    by_cases hΔ : Δ = 0
    · exfalso
      have hΔ0 : α₁ * a01 = β₁ * a10 := sub_eq_zero.mp hΔ
      have hex_μ : ∃ μ : L, a10 = μ * α₁ ∧ a01 = μ * β₁ := by
        by_cases hα₁ : α₁ ≠ 0
        · refine ⟨a10 * α₁⁻¹, by field_simp [hα₁], ?_⟩
          apply mul_right_cancel₀ hα₁
          symm
          calc a10 * α₁⁻¹ * β₁ * α₁ = β₁ * a10 * (α₁⁻¹ * α₁) := by ring
            _ = α₁ * a01 * 1 := by rw [← hΔ0, inv_mul_cancel₀ hα₁]
            _ = a01 * α₁ := by ring
        · have hα₁0 : α₁ = 0 := Classical.not_not.mp hα₁
          have hβ₁ : β₁ ≠ 0 := h1_ne.resolve_left hα₁
          have ha10_0 : a10 = 0 := by
            rw [hα₁0, zero_mul] at hΔ0
            exact (mul_eq_zero.mp hΔ0.symm).resolve_left hβ₁
          exact ⟨a01 * β₁⁻¹, by simp [hα₁0, ha10_0], by field_simp [hβ₁]⟩
      obtain ⟨μ, ha10_eq, ha01_eq⟩ := hex_μ
      let Pz : Polynomial L := Polynomial.C c₀ * Polynomial.X ^ 2 +
        Polynomial.C μ * Polynomial.X + Polynomial.C a00
      have hPz_c2 : Pz.coeff 2 = c₀ := by
        dsimp [Pz]; simp [Polynomial.coeff_X_pow]
      have hPz_ne : Pz ≠ 0 := fun h0 => hc₀_ne (by simpa [h0] using hPz_c2.symm)
      have hPz_deg : Pz.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hPz_ne]
        have hle : 2 ≤ Pz.natDegree := Polynomial.le_natDegree_of_ne_zero (hPz_c2 ▸ hc₀_ne)
        exact_mod_cast (show Pz.natDegree ≠ 0 by omega)
      obtain ⟨z₁, hz₁⟩ := IsAlgClosed.exists_root Pz hPz_deg
      rw [Polynomial.IsRoot.def] at hz₁
      have hz₁_eq : c₀ * z₁ ^ 2 + μ * z₁ + a00 = 0 := by simpa [Pz] using hz₁
      have ha00_eq : a00 = - (c₀ * z₁ ^ 2 + μ * z₁) := by linear_combination hz₁_eq
      let Zp : Polynomial L := Polynomial.C α₁ * p + Polynomial.C β₁ * q
      have hZ_fac : (Zp - Polynomial.C z₁) *
          (Polynomial.C c₀ * Zp + Polynomial.C (c₀ * z₁ + μ)) = 0 := by
        have hquad_pq := hfac p q
        rw [hα₂_eq, hβ₂_eq] at hquad_pq
        rw [ha10_eq, ha01_eq, ha00_eq] at hcurve_exp
        dsimp [Zp]
        simp only [Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul, Polynomial.C_pow] at hquad_pq hcurve_exp ⊢
        linear_combination hcurve_exp - hquad_pq
      rcases mul_eq_zero.mp hZ_fac with hZ1 | hZ2
      · have hd := congrArg Polynomial.derivative hZ1
        simp only [Zp, Polynomial.derivative_sub, Polynomial.derivative_add,
          Polynomial.derivative_C_mul, Polynomial.derivative_C, sub_zero,
          Polynomial.derivative_zero] at hd
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero h1_ne hd)
      · have hd := congrArg Polynomial.derivative hZ2
        simp only [Zp, Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, add_zero, Polynomial.derivative_zero] at hd
        have hd' : Polynomial.C α₁ * p.derivative + Polynomial.C β₁ * q.derivative = 0 := by
          apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hc₀_ne)
          linear_combination hd
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero h1_ne hd')
    · let Ap : Polynomial L := Polynomial.C α₁ * p + Polynomial.C β₁ * q
      let Bp : Polynomial L := Polynomial.C a10 * p + Polynomial.C a01 * q + Polynomial.C a00
      have hBA : Bp = - Polynomial.C c₀ * Ap ^ 2 := by
        have hquad_pq := hfac p q
        rw [hα₂_eq, hβ₂_eq] at hquad_pq
        dsimp [Ap, Bp]
        simp only [Polynomial.C_mul] at hquad_pq ⊢
        linear_combination hcurve_exp - hquad_pq
      have hB_deriv : Polynomial.C a10 * p.derivative + Polynomial.C a01 * q.derivative =
          - Polynomial.C (2 * c₀) * Ap * Ap.derivative := by
        have hd := congrArg Polynomial.derivative hBA
        have hdB : Bp.derivative = Polynomial.C a10 * p.derivative +
            Polynomial.C a01 * q.derivative := by
          dsimp [Bp]
          simp [Polynomial.derivative_add]
        have hdA2 : (- Polynomial.C c₀ * Ap ^ 2).derivative =
            - Polynomial.C (2 * c₀) * Ap * Ap.derivative := by
          rw [sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
          simp [Polynomial.C_mul, map_ofNat]
          ring
        rw [hdB, hdA2] at hd
        exact hd
      have hA_deriv : Ap.derivative = Polynomial.C α₁ * p.derivative +
          Polynomial.C β₁ * q.derivative := by
        dsimp [Ap]
        simp [Polynomial.derivative_add]
      let F₁ : Polynomial L := Polynomial.C a01 + Polynomial.C (2 * c₀ * β₁) * Ap
      let F₂ : Polynomial L := - Polynomial.C a10 - Polynomial.C (2 * c₀ * α₁) * Ap
      have hCramer1 : Polynomial.C Δ * p.derivative = Ap.derivative * F₁ := by
        dsimp [Δ, F₁]
        simp only [Polynomial.C_sub, Polynomial.C_mul, map_ofNat] at hB_deriv ⊢
        linear_combination Polynomial.C a01 * hA_deriv.symm - Polynomial.C β₁ * hB_deriv
      have hCramer2 : Polynomial.C Δ * q.derivative = Ap.derivative * F₂ := by
        dsimp [Δ, F₂]
        simp only [Polynomial.C_sub, Polynomial.C_mul, map_ofNat] at hB_deriv ⊢
        linear_combination - Polynomial.C a10 * hA_deriv.symm + Polynomial.C α₁ * hB_deriv
      have hCΔ_ne : Polynomial.C Δ ≠ (0 : Polynomial L) := Polynomial.C_ne_zero.mpr hΔ
      have hAp'_ne : Ap.derivative ≠ 0 :=
        left_ne_zero_of_mul (hCramer1 ▸ mul_ne_zero hCΔ_ne hp')
      have hF_rel : F₁ * v₀ = F₂ * u₀ := by
        apply mul_left_cancel₀ hAp'_ne
        calc Ap.derivative * (F₁ * v₀) = (Ap.derivative * F₁) * v₀ := by ring
          _ = Polynomial.C Δ * (p.derivative * v₀) := by rw [← hCramer1]; ring
          _ = Polynomial.C Δ * (q.derivative * u₀) := by rw [hpar₀]
          _ = (Ap.derivative * F₂) * u₀ := by rw [← hCramer2]; ring
          _ = Ap.derivative * (F₂ * u₀) := by ring
      let μ_p : Polynomial L := au * F₁ + bv * F₂
      have hμ_u : μ_p * u₀ = F₁ := by
        dsimp [μ_p]
        linear_combination F₁ * hbez - bv * hF_rel
      have hμ_v : μ_p * v₀ = F₂ := by
        dsimp [μ_p]
        linear_combination F₂ * hbez + au * hF_rel
      have hlin_F : Polynomial.C α₁ * F₁ + Polynomial.C β₁ * F₂ = Polynomial.C Δ := by
        dsimp [F₁, F₂, Δ]
        simp only [Polynomial.C_sub, Polynomial.C_mul]
        ring
      let Z_vel : Polynomial L := Polynomial.C α₁ * u₀ + Polynomial.C β₁ * v₀
      have hprod_Δ : μ_p * Z_vel = Polynomial.C Δ := by
        dsimp [Z_vel]
        linear_combination Polynomial.C α₁ * hμ_u + Polynomial.C β₁ * hμ_v + hlin_F
      have hμ_ne : μ_p ≠ 0 := left_ne_zero_of_mul (hprod_Δ ▸ hCΔ_ne)
      have hZ_ne : Z_vel ≠ 0 := right_ne_zero_of_mul (hprod_Δ ▸ hCΔ_ne)
      have hdeg_Z := Polynomial.natDegree_mul hμ_ne hZ_ne
      rw [hprod_Δ, Polynomial.natDegree_C] at hdeg_Z
      let zc : L := Z_vel.coeff 0
      have hZC : Z_vel = Polynomial.C zc :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hZc0_ne : zc ≠ 0 := fun h0 => hZ_ne (by rw [hZC, h0, Polynomial.C_0])
      have hh_Z : h = Polynomial.C c₀ * Z_vel ^ 2 := by
        rw [hh_eq, hfac u₀ v₀, hα₂_eq, hβ₂_eq]
        dsimp [Z_vel]
        simp only [Polynomial.C_mul]
        ring
      refine ⟨c₀ * zc ^ 2, mul_ne_zero hc₀_ne (pow_ne_zero 2 hZc0_ne), ?_⟩
      change h = _
      rw [hh_Z, hZC, ← Polynomial.C_pow, ← Polynomial.C_mul]

/-- **Classification of Irreducible Divisors Pulling Back to Ruling-Supported Divisors**:
over an algebraically closed characteristic-zero field `L`, if `(p, q)` is a non-collinear curve
with primitive tangent-parallel velocity `(u₀, v₀)` (`au * u₀ + bv * v₀ = 1`) and
`Q₀ ∈ MvPolynomial (Fin 2) L` is **irreducible** such that
`Q₀(sweepT₁ p u₀, sweepT₂ q v₀) ∣ (X 0) ^ k * Polynomial.aeval (X 1) g` (`g ≠ 0`), then
`Q₀(sweepT₁ p u₀, sweepT₂ q v₀) = C c * (X 0) ^ 2` for a nonzero constant `c ∈ L`
(which occurs if and only if `(p, q)` is a parabola and `Q₀` is an associate of its quadratic
implicit equation!). -/
theorem eq_C_mul_gamma_sq_of_irreducible_aeval_dvd {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {Q₀ : MvPolynomial (Fin 2) L} (hQ₀ : Irreducible Q₀)
    {k : ℕ} {g : Polynomial L} (hg : g ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
      (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g) :
    ∃ c : L, c ≠ 0 ∧
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ =
        MvPolynomial.C c * (X (0 : Fin 2)) ^ 2 := by
  classical
  have hp' : p.derivative ≠ 0 := fun h0 => hwr (by simp [h0])
  let e := bivToPolyPoly L
  have hdvd_e : e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) ∣
      Polynomial.X ^ k * Polynomial.C g := by
    rcases hdvd with ⟨S, hS⟩
    refine ⟨e S, ?_⟩
    have h1 := congrArg e hS
    dsimp only [e] at h1 ⊢
    simpa only [map_mul, map_pow, bivToPolyPoly_X_zero, bivToPolyPoly_aeval_X_one] using h1
  obtain ⟨heq_deg, hcoeff_ne, hmon_e⟩ := eq_X_pow_mul_C_of_dvd_X_pow_mul_C hg hdvd_e
  obtain ⟨H_curve, hH_irr, hH_ker⟩ := exists_irreducible_curve_relation (q := q) hp'
  let L_line : L → MvPolynomial (Fin 2) L := fun w₁ =>
    MvPolynomial.C (Polynomial.eval w₁ v₀) *
        (X (0 : Fin 2) - MvPolynomial.C (Polynomial.eval w₁ p)) -
      MvPolynomial.C (Polynomial.eval w₁ u₀) *
        (X (1 : Fin 2) - MvPolynomial.C (Polynomial.eval w₁ q))
  let M_big : MvPolynomial (Fin 2) L :=
    H_curve * ∏ w₁ ∈ g.roots.toFinset, L_line w₁
  have hzero_imp : ∀ α β : L, MvPolynomial.aeval ![α, β] Q₀ = 0 →
      MvPolynomial.aeval ![α, β] M_big = 0 := by
    intro α β hQ_ab
    obtain ⟨γ₀, w₀, hα, hβ⟩ := primitive_sweep_surjective hwr hpar₀ hu₀ hbez α β
    have haev_comp : ∀ P : MvPolynomial (Fin 2) L,
        MvPolynomial.aeval ![γ₀, w₀]
            (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) =
          MvPolynomial.aeval ![α, β] P := by
      let hom1 : MvPolynomial (Fin 2) L →ₐ[L] L :=
        (MvPolynomial.aeval ![γ₀, w₀]).comp (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀])
      have heq_hom : hom1 = MvPolynomial.aeval ![α, β] := by
        apply MvPolynomial.algHom_ext; intro i
        have hX1_ev : ∀ f : Polynomial L,
            MvPolynomial.aeval ![γ₀, w₀]
                (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) f) =
              Polynomial.eval w₀ f := by
          intro f
          let h_f : Polynomial L →ₐ[L] L :=
            (MvPolynomial.aeval (R := L) ![γ₀, w₀]).comp
              (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
          have hf_eq : h_f = Polynomial.aeval w₀ := by
            apply Polynomial.algHom_ext; simp [h_f]
          exact congrArg (fun φ => φ f) hf_eq
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [hom1, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
            sweepT₁, map_add, map_mul, hX1_ev, hα]
        · simp only [hom1, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_one,
            Matrix.cons_val_zero, sweepT₂, map_add, map_mul, hX1_ev, hβ]
      exact fun P => congrArg (fun φ => φ P) heq_hom
    rcases hdvd with ⟨S_quot, hS_quot⟩
    have hev_rhs := congrArg (MvPolynomial.aeval ![γ₀, w₀]) hS_quot
    rw [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      map_mul, haev_comp Q₀, hQ_ab, zero_mul] at hev_rhs
    have hg_ev : MvPolynomial.aeval ![γ₀, w₀]
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) g) =
        Polynomial.eval w₀ g := by
      let h_f : Polynomial L →ₐ[L] L :=
        (MvPolynomial.aeval (R := L) ![γ₀, w₀]).comp
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
      have hf_eq : h_f = Polynomial.aeval w₀ := by
        apply Polynomial.algHom_ext; simp [h_f]
      exact congrArg (fun φ => φ g) hf_eq
    rw [hg_ev] at hev_rhs
    by_cases hγ0 : γ₀ = 0
    · rw [hγ0, zero_mul, add_zero] at hα hβ
      have hH_pq : MvPolynomial.aeval ![p, q] H_curve = 0 := (hH_ker H_curve).mpr dvd_rfl
      have hH_ev0 : MvPolynomial.aeval ![α, β] H_curve = 0 := by
        let hom_w : MvPolynomial (Fin 2) L →ₐ[L] L :=
          (Polynomial.aeval w₀).comp (MvPolynomial.aeval ![p, q])
        have hhom_w : hom_w = MvPolynomial.aeval ![α, β] := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i
          · simp [hom_w, hα]
          · simp [hom_w, hβ]
        rw [← hhom_w]
        change Polynomial.aeval w₀ (MvPolynomial.aeval ![p, q] H_curve) = 0
        rw [hH_pq, map_zero]
      dsimp only [M_big]
      rw [map_mul, hH_ev0, zero_mul]
    · have hgw0 : Polynomial.eval w₀ g = 0 :=
        (mul_eq_zero.mp hev_rhs).resolve_left (pow_ne_zero k hγ0)
      have hw₀_mem : w₀ ∈ g.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hgw0)
      have hL_ev0 : MvPolynomial.aeval ![α, β] (L_line w₀) = 0 := by
        dsimp only [L_line]
        simp only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          ← hα, ← hβ]
        ring
      dsimp only [M_big]
      rw [map_mul, map_prod, Finset.prod_eq_zero hw₀_mem hL_ev0, mul_zero]
  have hnot_rel := not_isRelPrime_of_forall_aeval_eq_zero hQ₀.not_isUnit hzero_imp
  have hQ_dvd_M : Q₀ ∣ M_big := by
    by_contra hndvd
    apply hnot_rel
    intro d hdQ hdM
    rcases hdQ with ⟨q_d, hqd⟩
    rcases hQ₀.isUnit_or_isUnit hqd with hud | huq
    · exact hud
    · rcases huq with ⟨u, rfl⟩
      have hQd : Q₀ ∣ d := ⟨↑u⁻¹, by rw [hqd, mul_assoc, Units.mul_inv, mul_one]⟩
      exact absurd (dvd_trans hQd hdM) hndvd
  have hQ₀_prime : Prime Q₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ₀
  have hprime_prod : ∀ (S : Finset L), Q₀ ∣ ∏ w₁ ∈ S, L_line w₁ →
      ∃ w₁ ∈ S, Q₀ ∣ L_line w₁ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      intro hd1
      exact absurd (isUnit_of_dvd_one hd1) hQ₀.not_isUnit
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro hd_ins
      rcases hQ₀_prime.dvd_or_dvd hd_ins with hda | hds
      · exact ⟨a, Finset.mem_insert_self a s, hda⟩
      · rcases ih hds with ⟨w₁, hw₁, hdw₁⟩
        exact ⟨w₁, Finset.mem_insert_of_mem hw₁, hdw₁⟩
  rcases hQ₀_prime.dvd_or_dvd hQ_dvd_M with hdH | hdProd
  · rcases hdH with ⟨U_h, hHU⟩
    rcases hH_irr.isUnit_or_isUnit hHU with huQ | huU
    · exact absurd huQ hQ₀.not_isUnit
    · obtain ⟨cu, hcu_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly huU
      have hQ_eq_H : Q₀ = MvPolynomial.C cu⁻¹ * H_curve := by
        rw [hHU, mul_comm Q₀, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcu_ne, map_one, one_mul]
      have hQ_ker : ∀ P : MvPolynomial (Fin 2) L, MvPolynomial.aeval ![p, q] P = 0 ↔ Q₀ ∣ P := by
        intro P
        rw [hH_ker P]
        constructor
        · rintro ⟨R, rfl⟩
          exact ⟨MvPolynomial.C cu * R, by rw [hHU]; ring⟩
        · rintro ⟨R, rfl⟩
          exact ⟨MvPolynomial.C cu⁻¹ * R, by rw [hQ_eq_H]; ring⟩
      have htrail2 : (e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).natTrailingDegree =
          2 := natTrailingDegree_sweep_curve_relation hwr hpar₀ hu₀ hQ₀ hQ_ker
      let h_poly := (e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff 2
      have heQ_eq : e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
          Polynomial.X ^ 2 * Polynomial.C h_poly := by
        simpa [htrail2, h_poly] using hmon_e
      obtain ⟨_, hcd_ne⟩ := coeff_totalDegree_sweep_ne_zero hwr hpar₀ hu₀ hQ₀.ne_zero
      change (e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff Q₀.totalDegree ≠ 0
        at hcd_ne
      have hdeg_Q2 : Q₀.totalDegree = 2 := by
        rw [heQ_eq, mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          at hcd_ne
        by_cases h2 : 2 = Q₀.totalDegree
        · exact h2.symm
        · have h0 : (if 2 = Q₀.totalDegree then h_poly else 0) = 0 :=
            ite_eq_right_iff.mpr (fun h => absurd h h2)
          exact absurd h0 hcd_ne
      have hQ_curve0 : MvPolynomial.aeval ![p, q] Q₀ = 0 := (hQ_ker Q₀).mpr dvd_rfl
      obtain ⟨c, hc_ne, hh_C⟩ :=
        exists_eq_C_of_quadratic_curve_sweep hwr hpar₀ hu₀ hbez hdeg_Q2 hQ_curve0
      change h_poly = Polynomial.C c at hh_C
      refine ⟨c, hc_ne, ?_⟩
      apply e.injective
      dsimp only [e]
      rw [show bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
          Polynomial.X ^ 2 * Polynomial.C h_poly from heQ_eq,
        hh_C, map_mul, map_pow, bivToPolyPoly_X_zero, bivToPolyPoly_C_const, mul_comm]
  · exfalso
    obtain ⟨w₁, _, hdL⟩ := hprime_prod _ hdProd
    have hbez_w₁ : Polynomial.eval w₁ au * Polynomial.eval w₁ u₀ +
        Polynomial.eval w₁ bv * Polynomial.eval w₁ v₀ = 1 := by
      have := congrArg (Polynomial.eval w₁) hbez
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using this
    have huv_ne : Polynomial.eval w₁ v₀ ≠ 0 ∨ - Polynomial.eval w₁ u₀ ≠ 0 := by
      by_contra h0
      rcases not_or.mp h0 with ⟨hv0, hu0⟩
      have hv0' : Polynomial.eval w₁ v₀ = 0 := Classical.not_not.mp hv0
      have hu0' : Polynomial.eval w₁ u₀ = 0 := neg_eq_zero.mp (Classical.not_not.mp hu0)
      rw [hv0', hu0'] at hbez_w₁
      simp at hbez_w₁
    let δ_w₁ : L := Polynomial.eval w₁ u₀ * Polynomial.eval w₁ q -
      Polynomial.eval w₁ v₀ * Polynomial.eval w₁ p
    have hL_lin : L_line w₁ =
        MvPolynomial.C (Polynomial.eval w₁ v₀) * X 0 +
          MvPolynomial.C (- Polynomial.eval w₁ u₀) * X 1 + MvPolynomial.C δ_w₁ := by
      dsimp [L_line, δ_w₁]
      simp only [MvPolynomial.C_neg, MvPolynomial.C_sub, MvPolynomial.C_mul]
      ring
    have hL_irr : Irreducible (L_line w₁) := by
      rw [hL_lin]
      exact irreducible_linear_mvPoly huv_ne
    rcases hdL with ⟨U_l, hLU⟩
    rcases hL_irr.isUnit_or_isUnit hLU with huQ | huU
    · exact hQ₀.not_isUnit huQ
    · obtain ⟨cu, hcu_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly huU
      have hQ_eq_L : Q₀ = MvPolynomial.C cu⁻¹ * L_line w₁ := by
        rw [hLU, mul_comm Q₀, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcu_ne, map_one, one_mul]
      let c₀ : Polynomial L :=
        Polynomial.C (Polynomial.eval w₁ v₀) * (p - Polynomial.C (Polynomial.eval w₁ p)) -
          Polynomial.C (Polynomial.eval w₁ u₀) * (q - Polynomial.C (Polynomial.eval w₁ q))
      let c₁ : Polynomial L :=
        Polynomial.C (Polynomial.eval w₁ v₀) * u₀ -
          Polynomial.C (Polynomial.eval w₁ u₀) * v₀
      have heQ_L : e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
          Polynomial.C (Polynomial.C cu⁻¹ * c₀) +
            Polynomial.X * Polynomial.C (Polynomial.C cu⁻¹ * c₁) := by
        dsimp only [e]
        rw [hQ_eq_L, hL_lin]
        simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          bivToPolyPoly_sweepT₁, bivToPolyPoly_sweepT₂, bivToPolyPoly_C_const]
        dsimp [c₀, c₁, δ_w₁]
        simp only [Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_mul]
        ring
      have hc₀_ne : c₀ ≠ 0 := by
        intro hc00
        have hd := congrArg Polynomial.derivative hc00
        simp only [c₀, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, sub_zero, Polynomial.derivative_zero] at hd
        have hd' : Polynomial.C (Polynomial.eval w₁ v₀) * p.derivative +
            Polynomial.C (- Polynomial.eval w₁ u₀) * q.derivative = 0 := by
          rw [Polynomial.C_neg]
          linear_combination hd
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero huv_ne hd')
      have hc₁_ne : c₁ ≠ 0 := by
        intro hc10
        have hmul_p' : u₀ * (Polynomial.C (Polynomial.eval w₁ v₀) * p.derivative -
            Polynomial.C (Polynomial.eval w₁ u₀) * q.derivative) = 0 := by
          calc u₀ * (Polynomial.C (Polynomial.eval w₁ v₀) * p.derivative -
                Polynomial.C (Polynomial.eval w₁ u₀) * q.derivative)
              = p.derivative * (Polynomial.C (Polynomial.eval w₁ v₀) * u₀) -
                Polynomial.C (Polynomial.eval w₁ u₀) * (q.derivative * u₀) := by ring
            _ = p.derivative * (Polynomial.C (Polynomial.eval w₁ v₀) * u₀ -
                Polynomial.C (Polynomial.eval w₁ u₀) * v₀) := by rw [← hpar₀]; ring
            _ = p.derivative * c₁ := rfl
            _ = 0 := by rw [hc10, mul_zero]
        have hd : Polynomial.C (Polynomial.eval w₁ v₀) * p.derivative +
            Polynomial.C (- Polynomial.eval w₁ u₀) * q.derivative = 0 := by
          have := (mul_eq_zero.mp hmul_p').resolve_left hu₀
          rw [Polynomial.C_neg]
          linear_combination this
        exact hwr (wronskian_zero_of_linear_deriv_eq_zero huv_ne hd)
      have hcu_C_ne : Polynomial.C cu⁻¹ ≠ (0 : Polynomial L) :=
        Polynomial.C_ne_zero.mpr (inv_ne_zero hcu_ne)
      let F_Q := e (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)
      have hF0 : F_Q.coeff 0 ≠ 0 := by
        dsimp [F_Q]; rw [heQ_L]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero]
        exact mul_ne_zero hcu_C_ne hc₀_ne
      have hF1 : F_Q.coeff 1 ≠ 0 := by
        dsimp [F_Q]; rw [heQ_L]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_zero, zero_add]
        exact mul_ne_zero hcu_C_ne hc₁_ne
      have htr0 : F_Q.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0)
      have hdeg_ge1 : 1 ≤ F_Q.natDegree := Polynomial.le_natDegree_of_ne_zero hF1
      change F_Q.natTrailingDegree = F_Q.natDegree at heq_deg
      omega

end FiberedDivisorClassification


/-! ### 5. Double-Infinity Exclusion for Fibered / Ruling-Supported Pre-Cremona × Arbitrary `Cr₂(K)` -/

section FiberedDoubleInfinityExclusion

/-- Every element of `FractionRing (MvPolynomial (Fin 2) L)` over a field `L` admits a lowest-terms
representation `am P / am Q` with `Q ≠ 0` and `IsRelPrime P Q`. -/
theorem exists_relPrime_div_rep {L : Type*} [Field L]
    (z : FractionRing (MvPolynomial (Fin 2) L)) :
    ∃ P Q : MvPolynomial (Fin 2) L, Q ≠ 0 ∧ IsRelPrime P Q ∧
      z = algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) P /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Q := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let e := bivToPolyPoly L
  let degSum : MvPolynomial (Fin 2) L → ℕ :=
    fun B => (e B).natDegree + (e B).leadingCoeff.natDegree
  obtain ⟨A₀, B₀, hB₀_mem, hAB₀⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) L) z
  have hB₀_ne : (B₀ : MvPolynomial (Fin 2) L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB₀_mem
  have hrec : ∀ (n : ℕ), ∀ (A B : MvPolynomial (Fin 2) L),
      degSum B = n → B ≠ 0 → z = am A / am B →
      ∃ P Q : MvPolynomial (Fin 2) L, Q ≠ 0 ∧ IsRelPrime P Q ∧ z = am P / am Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A₁ B₁ hdeg B₁_ne hz₁
      by_cases hRel : IsRelPrime A₁ B₁
      · exact ⟨A₁, B₁, B₁_ne, hRel, hz₁⟩
      · have hex : ∃ d : MvPolynomial (Fin 2) L, d ∣ A₁ ∧ d ∣ B₁ ∧ ¬ IsUnit d := by
          by_contra hno
          apply hRel
          intro d hdA hdB
          by_contra hnu
          exact hno ⟨d, hdA, hdB, hnu⟩
        rcases hex with ⟨d, ⟨A', hA'⟩, ⟨B', hB'⟩, hd_nu⟩
        have hd_ne : d ≠ 0 := left_ne_zero_of_mul (hB' ▸ B₁_ne)
        have hB'_ne : B' ≠ 0 := right_ne_zero_of_mul (hB' ▸ B₁_ne)
        have hed_ne : e d ≠ 0 := fun h0 => hd_ne (e.injective (h0.trans (map_zero e).symm))
        have heB'_ne : e B' ≠ 0 := fun h0 => hB'_ne (e.injective (h0.trans (map_zero e).symm))
        have hlc_d : (e d).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hed_ne
        have hlc_B' : (e B').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heB'_ne
        have hdeg_add : degSum B₁ = degSum d + degSum B' := by
          dsimp only [degSum]
          have he_mul : e B₁ = e d * e B' := by rw [hB', map_mul]
          rw [he_mul, Polynomial.natDegree_mul hed_ne heB'_ne,
            Polynomial.leadingCoeff_mul, Polynomial.natDegree_mul hlc_d hlc_B']
          omega
        have hdeg_d_pos : 1 ≤ degSum d := by
          by_contra h0
          have hd0 : (e d).natDegree = 0 := by dsimp only [degSum] at h0; omega
          have hlc0 : (e d).leadingCoeff.natDegree = 0 := by dsimp only [degSum] at h0; omega
          have hed_C : e d = Polynomial.C ((e d).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hlc_eq : (e d).leadingCoeff = (e d).coeff 0 := by
            rw [Polynomial.leadingCoeff, hd0]
          rw [hlc_eq] at hlc0 hlc_d
          let cd : L := ((e d).coeff 0).coeff 0
          have hf_C : (e d).coeff 0 = Polynomial.C cd :=
            Polynomial.eq_C_of_natDegree_eq_zero hlc0
          have hcd_ne : cd ≠ 0 := fun hc0 => hlc_d (by rw [hf_C, hc0, Polynomial.C_0])
          have hd_C : d = MvPolynomial.C cd := by
            apply e.injective
            change e d = bivToPolyPoly L (MvPolynomial.C cd)
            rw [hed_C, hf_C, bivToPolyPoly_C_const]
          exact hd_nu (hd_C ▸ (IsUnit.mk0 cd hcd_ne).map MvPolynomial.C)
        have hlt : degSum B' < n := by omega
        have hdf : am d ≠ 0 := fun h0 => hd_ne (hinj (h0.trans (map_zero am).symm))
        have hz' : z = am A' / am B' := by
          rw [hz₁, hA', hB', map_mul, map_mul, mul_div_mul_left _ _ hdf]
        exact ih (degSum B') hlt A' B' rfl hB'_ne hz'
  exact hrec (degSum B₀) A₀ B₀ rfl hB₀_ne hAB₀.symm

/-- Transfer of a fibered divisibility relation from a general velocity `(u, v) = (d * u₀, d * v₀)`
to the primitive velocity `(u₀, v₀)` via the rational shear `(γ, w) ↦ (γ / d(w), w)`. -/
theorem exists_primitive_sweep_rel_of_sweep_rel {L : Type*} [Field L]
    {p q u v d u₀ v₀ : Polynomial L} (hd : d ≠ 0) (hu_eq : u = d * u₀) (hv_eq : v = d * v₀)
    {S R B : MvPolynomial (Fin 2) L} {k : ℕ} {f : Polynomial L} (hf : f ≠ 0)
    (hrel : S * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] R =
      ((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) f) *
        MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] B) :
    ∃ (S' : MvPolynomial (Fin 2) L) (f' : Polynomial L),
      f' ≠ 0 ∧
      S' * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R =
        ((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) f') *
          MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B := by
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  let d_mv : MvPolynomial (Fin 2) L :=
    Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) d
  have hd_mv : d_mv ≠ 0 := fun h0 =>
    hd (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hdf : am d_mv ≠ 0 := fun h0 => hd_mv (hinj (h0.trans (map_zero am).symm))
  let τ : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
    MvPolynomial.aeval ![am (X 0) / am d_mv, am (X 1 * d_mv) / am d_mv]
  have hX1_div : am (X 1 * d_mv) / am d_mv = am (X 1) := by
    rw [map_mul, mul_div_cancel_right₀ _ hdf]
  have hτ_X1 : ∀ g : Polynomial L,
      τ (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) g) =
        am (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) g) := by
    intro g
    let hom1 : Polynomial L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      τ.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
    let hom2 : Polynomial L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))).comp
          (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
    have heq : hom1 = hom2 := by
      apply Polynomial.algHom_ext
      dsimp only [hom1, hom2, τ]
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, IsScalarTower.toAlgHom_apply,
        MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact hX1_div
    exact congrArg (fun φ => φ g) heq
  have hτ_T₁ : τ (sweepT₁ p u) = am (sweepT₁ p u₀) := by
    unfold sweepT₁
    rw [hu_eq, Polynomial.aeval_mul, map_add, map_mul, map_mul, hτ_X1, hτ_X1, hτ_X1]
    simp only [τ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    change am (Polynomial.aeval (X 1) p) + am (X 0) / am d_mv * (am d_mv * am (Polynomial.aeval (X 1) u₀)) =
      am (Polynomial.aeval (X 1) p + X 0 * Polynomial.aeval (X 1) u₀)
    rw [← mul_assoc, div_mul_cancel₀ _ hdf, map_add, map_mul]
  have hτ_T₂ : τ (sweepT₂ q v) = am (sweepT₂ q v₀) := by
    unfold sweepT₂
    rw [hv_eq, Polynomial.aeval_mul, map_add, map_mul, map_mul, hτ_X1, hτ_X1, hτ_X1]
    simp only [τ, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    change am (Polynomial.aeval (X 1) q) + am (X 0) / am d_mv * (am d_mv * am (Polynomial.aeval (X 1) v₀)) =
      am (Polynomial.aeval (X 1) q + X 0 * Polynomial.aeval (X 1) v₀)
    rw [← mul_assoc, div_mul_cancel₀ _ hdf, map_add, map_mul]
  have hτ_sweep : ∀ Q : MvPolynomial (Fin 2) L,
      τ (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) =
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      τ.comp (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v])
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))).comp
          (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hτ_T₁
      · simpa [hom1, hom2, am] using hτ_T₂
    exact fun Q => congrArg (fun φ => φ Q) heq
  obtain ⟨m, M, hτ_S, _⟩ :=
    exists_cleared_pderiv_aeval_div (Ax := X 0) (Ay := X 1 * d_mv) (D := d_mv) hd_mv S
  change τ S = am M / (am d_mv) ^ m at hτ_S
  have heq_τ := congrArg τ hrel
  rw [map_mul, map_mul, map_mul, map_pow, hτ_S, hτ_sweep R, hτ_sweep B, hτ_X1 f] at heq_τ
  have hτ_X0 : τ (X 0) = am (X 0) / am d_mv := by simp [τ]
  rw [hτ_X0, div_pow] at heq_τ
  have hdm_ne : (am d_mv) ^ m ≠ 0 := pow_ne_zero m hdf
  have hdk_ne : (am d_mv) ^ k ≠ 0 := pow_ne_zero k hdf
  have hmul_eq : am ((M * d_mv ^ k) * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R) =
      am (((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) (f * d ^ m)) *
        MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B) := by
    have h1 := congrArg (fun z => z * ((am d_mv) ^ m * (am d_mv) ^ k)) heq_τ
    have hlhs : am M / (am d_mv) ^ m * am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R) *
        ((am d_mv) ^ m * (am d_mv) ^ k) =
        am ((M * d_mv ^ k) * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R) := by
      have : am M / (am d_mv) ^ m * am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R) *
          ((am d_mv) ^ m * (am d_mv) ^ k) =
          (am M / (am d_mv) ^ m * (am d_mv) ^ m) * (am d_mv) ^ k *
            am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R) := by ring
      rw [this, div_mul_cancel₀ _ hdm_ne]
      simp only [map_mul, map_pow]
    have hrhs : am (X 0) ^ k / (am d_mv) ^ k * am (Polynomial.aeval (X 1) f) *
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B) *
        ((am d_mv) ^ m * (am d_mv) ^ k) =
        am (((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) (f * d ^ m)) *
          MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B) := by
      have : am (X 0) ^ k / (am d_mv) ^ k * am (Polynomial.aeval (X 1) f) *
          am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B) *
          ((am d_mv) ^ m * (am d_mv) ^ k) =
          (am (X 0) ^ k / (am d_mv) ^ k * (am d_mv) ^ k) *
            (am (Polynomial.aeval (X 1) f) * (am d_mv) ^ m) *
            am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B) := by ring
      rw [this, div_mul_cancel₀ _ hdk_ne]
      dsimp only [d_mv]
      simp only [map_mul, map_pow]
    rwa [hlhs, hrhs] at h1
  exact ⟨M * d_mv ^ k, f * d ^ m, mul_ne_zero hf (pow_ne_zero m hd), hinj hmul_eq⟩

/-- **Wang–Valuation Obstruction to Ruling-Supported Divisors Under a Planar Keller Pair**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, if `(F₁, F₂)` is a planar Keller pair with
`kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom` (`φ ∈ Cr₂(L)`), then
every nonzero polynomial `Q ∈ MvPolynomial (Fin 2) L` whose primitive-sweep pullback divides
`(X 0) ^ k * Polynomial.aeval (X 1) g` (`g ≠ 0`) must be a **unit** in `MvPolynomial (Fin 2) L`
(even when `(p, q)` is a conic!). -/
theorem isUnit_of_aeval_primitive_dvd_under_keller {L : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] {p q u v d u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (hd : d ≠ 0) (hu₀ : u₀ ≠ 0) (hu_eq : u = d * u₀) (hv_eq : v = d * v₀)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L} (hK : IsPlanarKellerPair F₁ F₂)
    (hsub : kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u v).map φ.toRingHom)
    {Q : MvPolynomial (Fin 2) L} (hQ_ne : Q ≠ 0)
    {k : ℕ} {g : Polynomial L} (hg : g ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
      (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g) :
    IsUnit Q := by
  by_contra hQ_nu
  obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQ_nu hQ_ne
  have hQ₀_sweep_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
      (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g := by
    refine dvd_trans ?_ hdvd
    rcases hQ₀_dvd with ⟨R, rfl⟩
    exact ⟨MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R, map_mul _ _ _⟩
  obtain ⟨c, hc_ne, hQ₀_eq⟩ :=
    eq_C_mul_gamma_sq_of_irreducible_aeval_dvd hwr hpar₀ hu₀ hbez hQ₀_irr hg hQ₀_sweep_dvd
  let d_mv : MvPolynomial (Fin 2) L :=
    Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) d
  let σ_poly : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![X 0 * d_mv, X 1]
  have hσ_X1 : ∀ r : Polynomial L,
      σ_poly (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) r) =
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) r := by
    intro r
    let hom1 : Polynomial L →ₐ[L] MvPolynomial (Fin 2) L :=
      σ_poly.comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
    have heq : hom1 = Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) := by
      apply Polynomial.algHom_ext; simp [hom1, σ_poly]
    exact congrArg (fun ψ => ψ r) heq
  have hσ_T₁ : σ_poly (sweepT₁ p u₀) = sweepT₁ p u := by
    unfold sweepT₁
    rw [hu_eq, map_add, map_mul, map_mul, hσ_X1, hσ_X1]
    simp only [σ_poly, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    dsimp only [d_mv]
    ring
  have hσ_T₂ : σ_poly (sweepT₂ q v₀) = sweepT₂ q v := by
    unfold sweepT₂
    rw [hv_eq, map_add, map_mul, map_mul, hσ_X1, hσ_X1]
    simp only [σ_poly, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    dsimp only [d_mv]
    ring
  have hσ_sweep : σ_poly (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
      MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q₀ := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      σ_poly.comp (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀])
    have heq : hom1 = MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1] using hσ_T₁
      · simpa [hom1] using hσ_T₂
    exact congrArg (fun ψ => ψ Q₀) heq
  have hQ₀_uv : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q₀ =
      MvPolynomial.C c * (X 0 * d_mv) ^ 2 := by
    rw [← hσ_sweep, hQ₀_eq, map_mul, map_pow]
    simp [σ_poly, MvPolynomial.algebraMap_eq]
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let z₀ := φ (am (X 0 * d_mv))
  have hz₀_sq : z₀ ^ 2 ∈ kellerSubfield F₁ F₂ := by
    have h1 : z₀ ^ 2 = φ (am (MvPolynomial.C c⁻¹ *
        MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q₀)) := by
      rw [hQ₀_uv, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul,
        map_pow, map_pow]
    rw [h1, hsub]
    refine ⟨am (MvPolynomial.C c⁻¹ * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q₀), ?_, rfl⟩
    have haev_mul : MvPolynomial.C c⁻¹ * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q₀ =
        MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (MvPolynomial.C c⁻¹ * Q₀) := by
      rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [haev_mul]
    exact Subfield.subset_closure ⟨MvPolynomial.C c⁻¹ * Q₀, rfl⟩
  have hz₀_mem : z₀ ∈ kellerSubfield F₁ F₂ := sq_mem_kellerSubfield_imp_mem hK hz₀_sq
  rw [hsub] at hz₀_mem
  rcases hz₀_mem with ⟨w, hw_mem, hw_eq⟩
  have hw_eq' : w = am (X 0 * d_mv) := φ.injective hw_eq
  rw [hw_eq'] at hw_mem
  have hd_mv_ne : d_mv ≠ 0 := fun h0 =>
    hd (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) L) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hprod_ne : X 0 * d_mv ≠ 0 := mul_ne_zero hX0_ne hd_mv_ne
  have hprod_am_ne : am (X 0 * d_mv) ≠ 0 := fun h0 =>
    hprod_ne (IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) (h0.trans (map_zero am).symm))
  have heven := even_gammaValuation_of_mem_sweepSubfield hwr hpar hu hw_mem hprod_am_ne
  have hval_one : gammaValuation (am (X 0 * d_mv)) = 1 := by
    rw [gammaValuation_algebraMap hprod_ne, gammaOrdPoly_mul hX0_ne hd_mv_ne, gammaOrdPoly_X_zero]
    have hord_d : gammaOrdPoly d_mv = 0 := by
      unfold gammaOrdPoly
      dsimp only [d_mv]
      rw [bivToPolyPoly_aeval_X_one, Polynomial.natTrailingDegree_C]
    rw [hord_d]
    norm_num
  rw [hval_one] at heven
  rcases heven with ⟨m, hm⟩
  omega

/-- **Algebraically Closed Fibered Double-Infinity Exclusion**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, for **every** non-collinear curve `(p, q)`,
**every** tangent-parallel velocity `(u, v)`, **every** fibered pre-Cremona `φ ∈ Cr₂(L)` whose
inverse `(Ax / D, Ay / D)` has `D = (X 0) ^ N * Polynomial.aeval (X 1) f` (`f ≠ 0`) and
`numJac D Ax Ay = (X 0) ^ k * Polynomial.aeval (X 1) g` (`g ≠ 0`), and **every** arbitrary-depth
post-Cremona `Ψ ∈ Cr₂(L)`, `F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_fibered_arbitrary_twoSided_cremona_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u v : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Ax Ay D : MvPolynomial (Fin 2) L} {N k : ℕ} {f g : Polynomial L}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hD_eq : D = (X (0 : Fin 2)) ^ N * Polynomial.aeval (X (1 : Fin 2)) f)
    (hJ_eq : numJac D Ax Ay = (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Ax /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) Ay /
        algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) D)
    {F₁ F₂ : MvPolynomial (Fin 2) L}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hf_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) f ≠ 0 :=
    fun h0 => hf (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hg_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) g ≠ 0 :=
    fun h0 => hg (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hD_ne : D ≠ 0 := by
    rw [hD_eq]
    exact mul_ne_zero (pow_ne_zero N (MvPolynomial.X_ne_zero 0)) hf_mv
  have hDF : am D ≠ 0 := fun h0 => hD_ne (hinj (h0.trans (map_zero am).symm))
  have hsub := kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar hu φ Ψ hF₁ hF₂
  obtain ⟨d, u₀, v₀, au, bv, hd, hu₀, hu_eq, hv_eq, hpar₀, hbez⟩ :=
    exists_primitive_velocity hpar hu
  have hφ_symm_am : ∀ P : MvPolynomial (Fin 2) L,
      φ.symm (am P) = MvPolynomial.aeval ![am Ax / am D, am Ay / am D] P := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)))
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hφ0
      · simpa [hom1, hom2, am] using hφ1
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hpoly_Ψ : ∀ i : Fin 2, ∃ P' : MvPolynomial (Fin 2) L,
      Ψ (am (X i)) = am P' ∧
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (![F₁, F₂] i) =
        am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P') := by
    intro i
    obtain ⟨P, Q, hQ_ne, hRel, hΨ_eq⟩ := exists_relPrime_div_rep (Ψ (am (X i)))
    have hF_i : am (![F₁, F₂] i) = φ (sweepFieldEmbedding hwr hpar hu (Ψ (am (X i)))) := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hF₁
      · exact hF₂
    have hsymm_i : φ.symm (am (![F₁, F₂] i)) =
        am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P) /
          am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) := by
      rw [hF_i, AlgEquiv.symm_apply_apply, hΨ_eq, map_div₀,
        sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
    rw [hφ_symm_am] at hsymm_i
    obtain ⟨ki, Ni, hev_i, _⟩ := exists_cleared_pderiv_aeval_div hD_ne (![F₁, F₂] i)
    have heq_div : am Ni / (am D) ^ ki =
        am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P) /
          am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) :=
      hev_i.symm.trans hsymm_i
    have hQ_sweep_ne : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q ≠ 0 :=
      fun h0 => hQ_ne (aeval_sweep_injective hwr hpar hu (h0.trans (map_zero _).symm))
    have hQ_sweep_F : am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ≠ 0 :=
      fun h0 => hQ_sweep_ne (hinj (h0.trans (map_zero am).symm))
    have hDki_F : (am D) ^ ki ≠ 0 := pow_ne_zero ki hDF
    rw [div_eq_div_iff hDki_F hQ_sweep_F] at heq_div
    have hpoly_eq : Ni * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q =
        D ^ ki * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P := by
      apply hinj
      rw [mul_comm _ ((am D) ^ ki)] at heq_div
      dsimp only [am] at heq_div
      simpa only [map_mul, map_pow] using heq_div
    have hDki_eq : D ^ ki = (X (0 : Fin 2)) ^ (N * ki) *
        Polynomial.aeval (X (1 : Fin 2)) (f ^ ki) := by
      rw [hD_eq, mul_pow, ← pow_mul, map_pow]
    rw [hDki_eq] at hpoly_eq
    obtain ⟨S', f', hf'_ne, hprim_eq⟩ :=
      exists_primitive_sweep_rel_of_sweep_rel hd hu_eq hv_eq (pow_ne_zero ki hf) hpoly_eq
    have hRel_prim : IsRelPrime
        (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q)
        (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) :=
      (isRelPrime_aeval_primitive_sweep hwr hpar₀ hu₀ hbez hRel).symm
    have hQ_dvd_prod : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
        ((X (0 : Fin 2)) ^ (N * ki) * Polynomial.aeval (X (1 : Fin 2)) f') *
          MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P :=
      ⟨S', by rw [← hprim_eq, mul_comm]⟩
    have hQ_dvd_fib : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
        (X (0 : Fin 2)) ^ (N * ki) * Polynomial.aeval (X (1 : Fin 2)) f' :=
      hRel_prim.dvd_of_dvd_mul_right hQ_dvd_prod
    have hQ_unit : IsUnit Q :=
      isUnit_of_aeval_primitive_dvd_under_keller hwr hpar hu hd hu₀ hu_eq hv_eq hpar₀ hbez
        φ hK hsub hQ_ne hf'_ne hQ_dvd_fib
    obtain ⟨cq, hcq_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly hQ_unit
    let P' : MvPolynomial (Fin 2) L := MvPolynomial.C cq⁻¹ * P
    have hΨ_P' : Ψ (am (X i)) = am P' := by
      rw [hΨ_eq]
      change am P / am (MvPolynomial.C cq) = am P'
      have hcq_F : am (MvPolynomial.C cq) ≠ 0 :=
        fun h0 => hcq_ne (by
          have := congrArg (fun R => R.coeff 0) (hinj (h0.trans (map_zero am).symm))
          simpa using this)
      rw [div_eq_iff hcq_F]
      dsimp only [P']
      rw [← map_mul, mul_comm, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hcq_ne, map_one, one_mul]
    refine ⟨P', hΨ_P', ?_⟩
    rw [← hφ_symm_am, hF_i, AlgEquiv.symm_apply_apply, hΨ_P', sweepFieldEmbedding_algebraMap]
  obtain ⟨P₁', hΨ0, hevF₁⟩ := hpoly_Ψ 0
  obtain ⟨P₂', hΨ1, hevF₂⟩ := hpoly_Ψ 1
  simp only [Matrix.cons_val_zero] at hevF₁
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hevF₂
  have hcl := cleared_jacobianBracket_aeval_div hD_ne hevF₁ hevF₂
  dsimp only at hcl
  obtain ⟨uK, huK⟩ := id hK
  let κ : L := uK
  have hκ_ne : κ ≠ 0 := Units.ne_zero uK
  have hjb_F : jacobianBracket F₁ F₂ = MvPolynomial.C κ := huK
  rw [hjb_F, MvPolynomial.aeval_C] at hcl
  have hcl_poly : D ^ 3 * jacobianBracket
      (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁')
      (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₂') =
      MvPolynomial.C κ * numJac D Ax Ay := by
    apply hinj
    have hκ_am : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) κ =
        am (MvPolynomial.C κ) := rfl
    rw [hκ_am, ← map_mul] at hcl
    exact hcl
  rw [jacobianBracket_aeval, jacobianBracket_sweep hpar, hJ_eq] at hcl_poly
  have hnumJ_ne : (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (MvPolynomial.X_ne_zero 0)) hg_mv
  have hrhs_ne : MvPolynomial.C κ *
      ((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g) ≠ 0 :=
    mul_ne_zero (fun h0 => hκ_ne (by
      have := congrArg (fun R => R.coeff 0) h0
      simpa using this)) hnumJ_ne
  have hjb_P_ne : jacobianBracket P₁' P₂' ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hcl_poly, h0, map_zero, zero_mul, mul_zero]
  have hjb_rel : (D ^ 3 * (X 0 * Polynomial.aeval (X 1) (u * v.derivative - v * u.derivative))) *
      MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (jacobianBracket P₁' P₂') =
      ((X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) (Polynomial.C κ * g)) *
        MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (1 : MvPolynomial (Fin 2) L) := by
    rw [map_one, mul_one, Polynomial.aeval_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
    linear_combination hcl_poly
  have hκg_ne : Polynomial.C κ * g ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hκ_ne) hg
  obtain ⟨S_jb, g_jb, hg_jb_ne, hjb_prim_eq⟩ :=
    exists_primitive_sweep_rel_of_sweep_rel hd hu_eq hv_eq hκg_ne hjb_rel
  rw [map_one, mul_one] at hjb_prim_eq
  have hjb_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] (jacobianBracket P₁' P₂') ∣
      (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g_jb :=
    ⟨S_jb, by rw [← hjb_prim_eq, mul_comm]⟩
  have hjb_P_unit : IsUnit (jacobianBracket P₁' P₂') :=
    isUnit_of_aeval_primitive_dvd_under_keller hwr hpar hu hd hu₀ hu_eq hv_eq hpar₀ hbez
      φ hK hsub hjb_P_ne hg_jb_ne hjb_dvd
  obtain ⟨cP, hcP_ne, hcP_eq⟩ := exists_eq_C_of_isUnit_mvPoly hjb_P_unit
  have hK_P : IsPlanarKellerPair P₁' P₂' := ⟨Units.mk0 cP hcP_ne, hcP_eq⟩
  have hΨ_am : ∀ R : MvPolynomial (Fin 2) L,
      Ψ (am R) = am (MvPolynomial.aeval ![P₁', P₂'] R) := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      Ψ.toAlgHom.comp (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L)))
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] FractionRing (MvPolynomial (Fin 2) L) :=
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin 2) L)
        (FractionRing (MvPolynomial (Fin 2) L))).comp (MvPolynomial.aeval ![P₁', P₂'])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hΨ0
      · simpa [hom1, hom2, am] using hΨ1
    exact fun R => congrArg (fun ψ => ψ R) heq
  have hbirat_coord : ∀ i : Fin 2, ∃ P₀ Q₀ : MvPolynomial (Fin 2) L,
      Q₀ ≠ 0 ∧ MvPolynomial.aeval ![P₁', P₂'] Q₀ * X i = MvPolynomial.aeval ![P₁', P₂'] P₀ := by
    intro i
    obtain ⟨A, B, hB_mem, hAB⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) L) (Ψ.symm (am (X i)))
    have hB_ne : (B : MvPolynomial (Fin 2) L) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hB_mem
    have hXi : am (X i) = Ψ (am A) / Ψ (am B) := by
      rw [← map_div₀, hAB, AlgEquiv.apply_symm_apply]
    rw [hΨ_am A, hΨ_am B] at hXi
    have hQB_ne : MvPolynomial.aeval ![P₁', P₂'] (B : MvPolynomial (Fin 2) L) ≠ 0 :=
      fun h0 => hB_ne (aeval_injective_of_isPlanarKellerPair hK_P (h0.trans (map_zero _).symm))
    have hQB_F : am (MvPolynomial.aeval ![P₁', P₂'] (B : MvPolynomial (Fin 2) L)) ≠ 0 :=
      fun h0 => hQB_ne (hinj (h0.trans (map_zero am).symm))
    rw [eq_div_iff hQB_F, mul_comm, ← map_mul] at hXi
    exact ⟨A, B, hB_ne, hinj hXi⟩
  have hadj_P : Algebra.adjoin L ({P₁', P₂'} : Set (MvPolynomial (Fin 2) L)) = ⊤ :=
    keller_birational_theorem_1939 hK_P (hbirat_coord 0) (hbirat_coord 1)
  have hsurj_P : Function.Surjective (MvPolynomial.aeval (R := L) ![P₁', P₂']) := by
    intro R
    have hmem : R ∈ Algebra.adjoin L ({P₁', P₂'} : Set (MvPolynomial (Fin 2) L)) := by
      rw [hadj_P]; trivial
    exact (mem_adjoin_pair_iff_exists_aeval P₁' P₂' R).mp hmem
  let Ψ_aut : MvPolynomial (Fin 2) L ≃ₐ[L] MvPolynomial (Fin 2) L :=
    AlgEquiv.ofBijective (MvPolynomial.aeval (R := L) ![P₁', P₂'])
      ⟨aeval_injective_of_isPlanarKellerPair hK_P, hsurj_P⟩
  have hF₁' : am F₁ =
      φ (am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (Ψ_aut (X 0)))) := by
    have hX0_aut : Ψ_aut (X 0) = P₁' := by
      change MvPolynomial.aeval ![P₁', P₂'] (X 0) = P₁'; simp
    rw [hF₁, hΨ0, sweepFieldEmbedding_algebraMap, hX0_aut]
  have hF₂' : am F₂ =
      φ (am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (Ψ_aut (X 1)))) := by
    have hX1_aut : Ψ_aut (X 1) = P₂' := by
      change MvPolynomial.aeval ![P₁', P₂'] (X 1) = P₂'; simp
    rw [hF₂, hΨ1, sweepFieldEmbedding_algebraMap, hX1_aut]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism
    hwr hpar hu φ Ψ_aut hF₁' hF₂' hK

private theorem pderiv_map_mvPoly {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (i : Fin 2) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv i (MvPolynomial.map iKL P) = MvPolynomial.map iKL (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, pderiv_C, pderiv_C, map_zero]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, map_add]
  | mul_X P₁ j ih =>
    rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz,
      map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, MvPolynomial.map_X, ih, pderiv_X, pderiv_X]
    by_cases hij : j = i
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]

private theorem map_aeval_X_one_poly {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **General Field Fibered Double-Infinity Exclusion (`F = Ψ ∘ T ∘ Φ`, Arbitrary `[Field K] [CharZero K]`)**:
over **any** characteristic-zero field `K`, for **every** non-collinear curve `(p, q)` of **any**
degree (smooth or singular), **every** tangent-parallel velocity `(u, v)`, **every** fibered /
ruling-supported pre-Cremona `φ ∈ Cr₂(K)` (whose inverse `(Ax / D, Ay / D)` has poles and
Jacobian divisor supported on `{γ = 0} ∪ ⋃ {w = α_j}`), **every** polynomial automorphism
`Θ ∈ Aut(𝔸²_K)` on the `(x, y)` plane, and **every** arbitrary-depth post-Cremona `Ψ ∈ Cr₂(K)`,
`F = Ψ ∘ T ∘ (φ ∘ Θ)^*` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {Ax Ay D : MvPolynomial (Fin 2) K} {N k : ℕ} {f g : Polynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hD_eq : D = (X (0 : Fin 2)) ^ N * Polynomial.aeval (X (1 : Fin 2)) f)
    (hJ_eq : numJac D Ax Ay = (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      cremonaOfPolyAut Θ (φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      cremonaOfPolyAut Θ (φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let amK := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  let F₁' : MvPolynomial (Fin 2) K := Θ.symm F₁
  let F₂' : MvPolynomial (Fin 2) K := Θ.symm F₂
  have hΘ_aeval : ∀ P : MvPolynomial (Fin 2) K,
      Θ.symm P = MvPolynomial.aeval ![Θ.symm (X 0), Θ.symm (X 1)] P := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := Θ.symm.toAlgHom
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval ![Θ.symm (X 0), Θ.symm (X 1)]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hom1, hom2]
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hΘ_unit : IsUnit (jacobianBracket (Θ.symm (X 0)) (Θ.symm (X 1))) := by
    have hcomp_id : ∀ i : Fin 2,
        MvPolynomial.aeval ![Θ.symm (X 0), Θ.symm (X 1)] (Θ (X i)) = X i := fun i => by
      rw [← hΘ_aeval, AlgEquiv.symm_apply_apply]
    have hjb_id : jacobianBracket
        (MvPolynomial.aeval ![Θ.symm (X 0), Θ.symm (X 1)] (Θ (X 0)))
        (MvPolynomial.aeval ![Θ.symm (X 0), Θ.symm (X 1)] (Θ (X 1))) = 1 := by
      rw [hcomp_id 0, hcomp_id 1]
      unfold jacobianBracket; simp [pderiv_X]
    rw [jacobianBracket_aeval] at hjb_id
    exact isUnit_of_dvd_one ⟨_, by rw [← hjb_id, mul_comm]⟩
  have hK' : IsPlanarKellerPair F₁' F₂' := by
    obtain ⟨cθ, hcθ_ne, hcθ_eq⟩ := exists_eq_C_of_isUnit_mvPoly hΘ_unit
    rcases hK with ⟨uK, huK⟩
    refine ⟨uK * Units.mk0 cθ hcθ_ne, ?_⟩
    dsimp only [F₁', F₂']
    rw [hΘ_aeval F₁, hΘ_aeval F₂, jacobianBracket_aeval, huK, hcθ_eq,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
    rfl
  have hF₁'_eq : amK F₁' = φ (sweepFieldEmbedding hwr hpar hu (Ψ (amK (X 0)))) := by
    dsimp only [F₁', amK]
    rw [← cremonaOfPolyAut_symm_algebraMap, hF₁, AlgEquiv.symm_apply_apply]
  have hF₂'_eq : amK F₂' = φ (sweepFieldEmbedding hwr hpar hu (Ψ (amK (X 1)))) := by
    dsimp only [F₂', amK]
    rw [← cremonaOfPolyAut_symm_algebraMap, hF₂, AlgEquiv.symm_apply_apply]
  let L := AlgebraicClosure K
  let iKL : K →+* L := algebraMap K L
  let amL := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let pL := p.map iKL
  let qL := q.map iKL
  let uL := u.map iKL
  let vL := v.map iKL
  have hwrL : pL.derivative * qL.derivative.derivative ≠
      qL.derivative * pL.derivative.derivative := by
    intro h0
    apply hwr
    apply Polynomial.map_injective iKL iKL.injective
    simpa only [pL, qL, Polynomial.derivative_map, Polynomial.map_mul] using h0
  have hparL : pL.derivative * vL = qL.derivative * uL := by
    dsimp only [pL, qL, uL, vL]
    rw [Polynomial.derivative_map, Polynomial.derivative_map,
      ← Polynomial.map_mul, ← Polynomial.map_mul, hpar]
  have huL : uL ≠ 0 := fun h0 =>
    hu (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hfL : f.map iKL ≠ 0 := fun h0 =>
    hf (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hgL : g.map iKL ≠ 0 := fun h0 =>
    hg (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  let AxL := MvPolynomial.map iKL Ax
  let AyL := MvPolynomial.map iKL Ay
  let DL := MvPolynomial.map iKL D
  have hDL_eq : DL = (X (0 : Fin 2)) ^ N * Polynomial.aeval (X (1 : Fin 2)) (f.map iKL) := by
    dsimp only [DL]
    rw [hD_eq, map_mul, map_pow, MvPolynomial.map_X, map_aeval_X_one_poly]
  have hmap_jb : ∀ A B : MvPolynomial (Fin 2) K,
      jacobianBracket (MvPolynomial.map iKL A) (MvPolynomial.map iKL B) =
        MvPolynomial.map iKL (jacobianBracket A B) := fun A B => by
    unfold jacobianBracket
    rw [pderiv_map_mvPoly, pderiv_map_mvPoly, pderiv_map_mvPoly, pderiv_map_mvPoly,
      map_sub, map_mul, map_mul]
  have hJL_eq : numJac DL AxL AyL =
      (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) (g.map iKL) := by
    dsimp only [numJac, DL, AxL, AyL]
    rw [hmap_jb, hmap_jb, hmap_jb, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
    change MvPolynomial.map iKL (numJac D Ax Ay) = _
    rw [hJ_eq, map_mul, map_pow, MvPolynomial.map_X, map_aeval_X_one_poly]
  have hφL0 : φL.symm (amL (X 0)) = amL AxL / amL DL := by
    have hX0 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX0, baseChangeCremona_symm_fracHom, hφ0, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hφL1 : φL.symm (amL (X 1)) = amL AyL / amL DL := by
    have hX1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX1, baseChangeCremona_symm_fracHom, hφ1, map_div₀,
      baseChangeFracHom_algebraMap, baseChangeFracHom_algebraMap]
  have hsweep_comm : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL z) =
        baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu z) := by
    let hom1 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (sweepFieldEmbedding hwrL hparL huL).toRingHom.comp (baseChangeFracHom iKL)
    let hom2 : FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) L) :=
      (baseChangeFracHom iKL).comp (sweepFieldEmbedding hwr hpar hu).toRingHom
    have heq : hom1 = hom2 := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply MvPolynomial.ringHom_ext
      · intro c
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (MvPolynomial.C c))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (MvPolynomial.C c)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_C,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
          baseChangeFracHom_algebraMap, MvPolynomial.map_C]
      · intro i
        change sweepFieldEmbedding hwrL hparL huL (baseChangeFracHom iKL (amK (X i))) =
          baseChangeFracHom iKL (sweepFieldEmbedding hwr hpar hu (amK (X i)))
        rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X,
          sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap,
          baseChangeFracHom_algebraMap]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, sweepT₁,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_one_poly]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_one_poly]; rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  have hFL₁ : amL (MvPolynomial.map iKL F₁') =
      φL (sweepFieldEmbedding hwrL hparL huL (ΨL (amL (X 0)))) := by
    have hX0 : amL (X 0) = baseChangeFracHom iKL (amK (X 0)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX0, show ΨL (baseChangeFracHom iKL (amK (X 0))) =
        baseChangeFracHom iKL (Ψ (amK (X 0))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm, show φL (baseChangeFracHom iKL _) =
        baseChangeFracHom iKL (φ _) from baseChangeCremona_fracHom iKL φ _,
      ← hF₁'_eq, baseChangeFracHom_algebraMap]
  have hFL₂ : amL (MvPolynomial.map iKL F₂') =
      φL (sweepFieldEmbedding hwrL hparL huL (ΨL (amL (X 1)))) := by
    have hX1 : amL (X 1) = baseChangeFracHom iKL (amK (X 1)) := by
      rw [baseChangeFracHom_algebraMap, MvPolynomial.map_X]
    rw [hX1, show ΨL (baseChangeFracHom iKL (amK (X 1))) =
        baseChangeFracHom iKL (Ψ (amK (X 1))) from baseChangeCremona_fracHom iKL Ψ _,
      hsweep_comm, show φL (baseChangeFracHom iKL _) =
        baseChangeFracHom iKL (φ _) from baseChangeCremona_fracHom iKL φ _,
      ← hF₂'_eq, baseChangeFracHom_algebraMap]
  have hKL' : IsPlanarKellerPair (MvPolynomial.map iKL F₁') (MvPolynomial.map iKL F₂') := by
    rcases hK' with ⟨uK', huK'⟩
    refine ⟨Units.map iKL.toMonoidHom uK', ?_⟩
    rw [hmap_jb, huK', MvPolynomial.map_C]
    rfl
  exact not_isPlanarKellerPair_of_fibered_arbitrary_twoSided_cremona_algClosed
    hwrL hparL huL φL ΨL hfL hgL hDL_eq hJL_eq hφL0 hφL1 hFL₁ hFL₂ hKL'

/-- Direct specialization of `not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona`
with `Θ = AlgEquiv.refl`. -/
theorem not_isPlanarKellerPair_of_fibered_arbitrary_twoSided_cremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D : MvPolynomial (Fin 2) K} {N k : ℕ} {f g : Polynomial K}
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hD_eq : D = (X (0 : Fin 2)) ^ N * Polynomial.aeval (X (1 : Fin 2)) f)
    (hJ_eq : numJac D Ax Ay = (X (0 : Fin 2)) ^ k * Polynomial.aeval (X (1 : Fin 2)) g)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hrefl : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      cremonaOfPolyAut (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) z =
        z := by
    let hom1 := (cremonaOfPolyAut
      (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)).toRingHom
    have heq : hom1 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply RingHom.ext
      intro P
      change cremonaOfPolyAut AlgEquiv.refl (algebraMap _ _ P) = algebraMap _ _ P
      rw [cremonaOfPolyAut_algebraMap]
      rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  exact not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona
    hwr hpar hu φ Ψ AlgEquiv.refl hf hg hD_eq hJ_eq hφ0 hφ1
    (hF₁.trans (hrefl _).symm) (hF₂.trans (hrefl _).symm)

end FiberedDoubleInfinityExclusion


/-! ### 6. Unconditional Invertible Laurent Monomial (`GL₂(ℤ)`) × Arbitrary `Cr₂(K)` Exclusion -/

section LaurentMonomialTwoSidedExclusion

/-- Polynomial-to-fraction-field `K`-algebra homomorphism sending
`(X 0, X 1) ↦ (X 0 ^ a * X 1 ^ b, X 0 ^ c * X 1 ^ d)`. -/
noncomputable def laurentMonomPolyHom (K : Type*) [Field K] (a b c d : ℤ) :
    MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  MvPolynomial.aeval ![am (X 0) ^ a * am (X 1) ^ b, am (X 0) ^ c * am (X 1) ^ d]

/-- For every `GL₂(ℤ)` matrix `[[a, b], [c, d]]` (`a * d - b * c = ±1`), `laurentMonomPolyHom`
maps nonzero polynomials to nonzero rational functions. -/
theorem laurentMonomPolyHom_ne_zero {K : Type*} [Field K] {a b c d : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) :
    laurentMonomPolyHom K a b c d P ≠ 0 := by
  classical
  intro h0
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let x := am (X 0)
  let y := am (X 1)
  have hx : x ≠ 0 := fun h => MvPolynomial.X_ne_zero (0 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  have hy : y ≠ 0 := fun h => MvPolynomial.X_ne_zero (1 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  let ex : (Fin 2 →₀ ℕ) → ℤ := fun m => a * (m 0 : ℤ) + c * (m 1 : ℤ)
  let ey : (Fin 2 →₀ ℕ) → ℤ := fun m => b * (m 0 : ℤ) + d * (m 1 : ℤ)
  let S : ℕ := ∑ m ∈ P.support, ((ex m).natAbs + (ey m).natAbs)
  have hS_nonneg : ∀ m ∈ P.support, 0 ≤ (S : ℤ) + ex m ∧ 0 ≤ (S : ℤ) + ey m := by
    intro m hm
    have hle : (ex m).natAbs + (ey m).natAbs ≤ S :=
      Finset.single_le_sum (f := fun μ => (ex μ).natAbs + (ey μ).natAbs)
        (fun _ _ => Nat.zero_le _) hm
    omega
  let shiftExp : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun m =>
    Finsupp.single 0 ((S : ℤ) + ex m).toNat + Finsupp.single 1 ((S : ℤ) + ey m).toNat
  have hshift_inj : ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support,
      shiftExp m₁ = shiftExp m₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ h12
    have h0_eq : ((S : ℤ) + ex m₁).toNat = ((S : ℤ) + ex m₂).toNat := by
      have := congrArg (fun μ => μ 0) h12
      simpa [shiftExp] using this
    have h1_eq : ((S : ℤ) + ey m₁).toNat = ((S : ℤ) + ey m₂).toNat := by
      have := congrArg (fun μ => μ 1) h12
      simpa [shiftExp] using this
    obtain ⟨hx1, hy1⟩ := hS_nonneg m₁ hm₁
    obtain ⟨hx2, hy2⟩ := hS_nonneg m₂ hm₂
    have hex_eq : ex m₁ = ex m₂ := by omega
    have hey_eq : ey m₁ = ey m₂ := by omega
    have hdet0 : (a * d - b * c) * ((m₁ 0 : ℤ) - (m₂ 0 : ℤ)) = 0 := by
      calc (a * d - b * c) * ((m₁ 0 : ℤ) - (m₂ 0 : ℤ))
          = d * (ex m₁ - ex m₂) - c * (ey m₁ - ey m₂) := by dsimp only [ex, ey]; ring
        _ = 0 := by rw [hex_eq, hey_eq]; ring
    have hdet1 : (a * d - b * c) * ((m₁ 1 : ℤ) - (m₂ 1 : ℤ)) = 0 := by
      calc (a * d - b * c) * ((m₁ 1 : ℤ) - (m₂ 1 : ℤ))
          = a * (ey m₁ - ey m₂) - b * (ex m₁ - ex m₂) := by dsimp only [ex, ey]; ring
        _ = 0 := by rw [hex_eq, hey_eq]; ring
    have hm0_eq : m₁ 0 = m₂ 0 := by rcases hdet with h | h <;> (rw [h] at hdet0; omega)
    have hm1_eq : m₁ 1 = m₂ 1 := by rcases hdet with h | h <;> (rw [h] at hdet1; omega)
    ext k; fin_cases k
    · exact hm0_eq
    · exact hm1_eq
  have hterm : ∀ m ∈ P.support,
      laurentMonomPolyHom K a b c d (MvPolynomial.monomial m (P.coeff m)) *
        (x ^ (S : ℤ) * y ^ (S : ℤ)) =
      am (MvPolynomial.monomial (shiftExp m) (P.coeff m)) := by
    intro m hm
    obtain ⟨hSx, hSy⟩ := hS_nonneg m hm
    dsimp only [laurentMonomPolyHom]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) (P.coeff m) *
        ((x ^ a * y ^ b) ^ m 0 * (x ^ c * y ^ d) ^ m 1) * (x ^ (S : ℤ) * y ^ (S : ℤ)) =
      am (MvPolynomial.monomial (shiftExp m) (P.coeff m))
    have hc_eq : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) (P.coeff m) =
        am (MvPolynomial.C (P.coeff m)) := rfl
    rw [hc_eq, mul_pow, mul_pow, ← zpow_natCast (x ^ a), ← zpow_natCast (y ^ b),
      ← zpow_natCast (x ^ c), ← zpow_natCast (y ^ d),
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    have hrearr : am (MvPolynomial.C (P.coeff m)) *
          ((x ^ (a * (m 0 : ℤ)) * y ^ (b * (m 0 : ℤ))) *
            (x ^ (c * (m 1 : ℤ)) * y ^ (d * (m 1 : ℤ)))) *
          (x ^ (S : ℤ) * y ^ (S : ℤ)) =
        am (MvPolynomial.C (P.coeff m)) *
          ((x ^ (S : ℤ) * (x ^ (a * (m 0 : ℤ)) * x ^ (c * (m 1 : ℤ)))) *
            (y ^ (S : ℤ) * (y ^ (b * (m 0 : ℤ)) * y ^ (d * (m 1 : ℤ))))) := by ring
    rw [hrearr, ← zpow_add₀ hx, ← zpow_add₀ hx, ← zpow_add₀ hy, ← zpow_add₀ hy]
    change am (MvPolynomial.C (P.coeff m)) * (x ^ ((S : ℤ) + ex m) * y ^ ((S : ℤ) + ey m)) = _
    have hx_nat : (S : ℤ) + ex m = (((S : ℤ) + ex m).toNat : ℤ) := by omega
    have hy_nat : (S : ℤ) + ey m = (((S : ℤ) + ey m).toNat : ℤ) := by omega
    rw [hx_nat, hy_nat, zpow_natCast, zpow_natCast]
    dsimp only [x, y]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    have hX0_pow : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ ((S : ℤ) + ex m).toNat =
        MvPolynomial.monomial (Finsupp.single 0 ((S : ℤ) + ex m).toNat) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    have hX1_pow : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ ((S : ℤ) + ey m).toNat =
        MvPolynomial.monomial (Finsupp.single 1 ((S : ℤ) + ey m).toNat) 1 := by
      rw [MvPolynomial.X_pow_eq_monomial]
    rw [hX0_pow, hX1_pow, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.C_mul_monomial, mul_one]
  have hsum_zero : am (∑ m ∈ P.support, MvPolynomial.monomial (shiftExp m) (P.coeff m)) = 0 := by
    rw [map_sum]
    have h1 : ∑ m ∈ P.support, am (MvPolynomial.monomial (shiftExp m) (P.coeff m)) =
        laurentMonomPolyHom K a b c d P * (x ^ (S : ℤ) * y ^ (S : ℤ)) := by
      conv_rhs => rw [P.as_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm => (hterm m hm).symm
    rw [h1, h0, zero_mul]
  have hpoly_zero : ∑ m ∈ P.support, MvPolynomial.monomial (shiftExp m) (P.coeff m) = 0 :=
    hinj (hsum_zero.trans (map_zero am).symm)
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hP
  have hc0 := congrArg (fun R => R.coeff (shiftExp m₀)) hpoly_zero
  have hzero_c : (0 : MvPolynomial (Fin 2) K).coeff (shiftExp m₀) = 0 := by simp
  rw [MvPolynomial.coeff_sum, hzero_c] at hc0
  rw [Finset.sum_eq_single m₀] at hc0
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hc0
    exact (MvPolynomial.mem_support_iff.mp hm₀) hc0
  · intro m hm hne
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    exact absurd (hshift_inj m hm m₀ hm₀ heq) hne
  · intro hnot; exact absurd hm₀ hnot

private noncomputable def laurentMonomFracHom (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    FractionRing (MvPolynomial (Fin 2) K) →+* FractionRing (MvPolynomial (Fin 2) K) :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 2) K))
    (g := (laurentMonomPolyHom K a b c d).toRingHom)
    (fun y => isUnit_iff_ne_zero.mpr
      (laurentMonomPolyHom_ne_zero hdet (mem_nonZeroDivisors_iff_ne_zero.mp y.2)))

private theorem laurentMonomFracHom_comp (K : Type*) [Field K]
    {a b c d a' b' c' d' : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (hdet' : a' * d' - b' * c' = 1 ∨ a' * d' - b' * c' = -1)
    (h00 : a * a' + b * c' = 1) (h01 : a * b' + b * d' = 0)
    (h10 : c * a' + d * c' = 0) (h11 : c * b' + d * d' = 1) :
    (laurentMonomFracHom K a' b' c' d' hdet').comp (laurentMonomFracHom K a b c d hdet) =
      RingHom.id _ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let x := am (X 0)
  let y := am (X 1)
  have hx : x ≠ 0 := fun h => MvPolynomial.X_ne_zero (0 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  have hy : y ≠ 0 := fun h => MvPolynomial.X_ne_zero (1 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  let L₁ := laurentMonomFracHom K a b c d hdet
  let L₂ := laurentMonomFracHom K a' b' c' d' hdet'
  have hL₂_x : L₂ x = x ^ a' * y ^ b' := by
    dsimp only [L₂, x, y, am, laurentMonomFracHom]
    rw [IsLocalization.lift_eq]
    simp [laurentMonomPolyHom]
  have hL₂_y : L₂ y = x ^ c' * y ^ d' := by
    dsimp only [L₂, x, y, am, laurentMonomFracHom]
    rw [IsLocalization.lift_eq]
    simp [laurentMonomPolyHom]
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
  apply MvPolynomial.ringHom_ext
  · intro r
    change L₂ (L₁ (am (MvPolynomial.C r))) = am (MvPolynomial.C r)
    have hL₁_C : L₁ (am (MvPolynomial.C r)) = am (MvPolynomial.C r) := by
      dsimp only [L₁, am, laurentMonomFracHom]
      rw [IsLocalization.lift_eq]
      change laurentMonomPolyHom K a b c d (MvPolynomial.C r) = _
      dsimp only [laurentMonomPolyHom]
      rw [MvPolynomial.aeval_C]
      rfl
    have hL₂_C : L₂ (am (MvPolynomial.C r)) = am (MvPolynomial.C r) := by
      dsimp only [L₂, am, laurentMonomFracHom]
      rw [IsLocalization.lift_eq]
      change laurentMonomPolyHom K a' b' c' d' (MvPolynomial.C r) = _
      dsimp only [laurentMonomPolyHom]
      rw [MvPolynomial.aeval_C]
      rfl
    rw [hL₁_C, hL₂_C]
  · intro i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change L₂ (L₁ x) = x
      have hL₁_x : L₁ x = x ^ a * y ^ b := by
        dsimp only [L₁, x, y, am, laurentMonomFracHom]
        rw [IsLocalization.lift_eq]
        simp [laurentMonomPolyHom]
      rw [hL₁_x, map_mul, map_zpow₀, map_zpow₀, hL₂_x, hL₂_y,
        mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      have hrearr : (x ^ (a' * a) * y ^ (b' * a)) * (x ^ (c' * b) * y ^ (d' * b)) =
          (x ^ (a' * a) * x ^ (c' * b)) * (y ^ (b' * a) * y ^ (d' * b)) := by ring
      rw [hrearr, ← zpow_add₀ hx, ← zpow_add₀ hy,
        show a' * a + c' * b = a * a' + b * c' by ring,
        show b' * a + d' * b = a * b' + b * d' by ring,
        h00, h01, zpow_one, zpow_zero, mul_one]
    · change L₂ (L₁ y) = y
      have hL₁_y : L₁ y = x ^ c * y ^ d := by
        dsimp only [L₁, x, y, am, laurentMonomFracHom]
        rw [IsLocalization.lift_eq]
        simp [laurentMonomPolyHom]
      rw [hL₁_y, map_mul, map_zpow₀, map_zpow₀, hL₂_x, hL₂_y,
        mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
      have hrearr : (x ^ (a' * c) * y ^ (b' * c)) * (x ^ (c' * d) * y ^ (d' * d)) =
          (x ^ (a' * c) * x ^ (c' * d)) * (y ^ (b' * c) * y ^ (d' * d)) := by ring
      rw [hrearr, ← zpow_add₀ hx, ← zpow_add₀ hy,
        show a' * c + c' * d = c * a' + d * c' by ring,
        show b' * c + d' * d = c * b' + d * d' by ring,
        h10, h11, zpow_zero, zpow_one, one_mul]

private theorem laurentMonomInv_det {a b c d : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let ε := a * d - b * c
    (ε * d) * (ε * a) - (- ε * b) * (- ε * c) = 1 ∨
      (ε * d) * (ε * a) - (- ε * b) * (- ε * c) = -1 := by
  intro ε
  have hε2 : ε * ε = 1 := by
    rcases hdet with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
  have heq : (ε * d) * (ε * a) - (- ε * b) * (- ε * c) = a * d - b * c := by
    calc (ε * d) * (ε * a) - (- ε * b) * (- ε * c)
        = (ε * ε) * (a * d - b * c) := by ring
      _ = 1 * (a * d - b * c) := by rw [hε2]
      _ = a * d - b * c := one_mul _
  rw [heq]
  exact hdet

/-- **Invertible 2D Laurent Monomial Cremona Transformation (`GL₂(ℤ) ↪ Cr₂(K)`)**:
sends `(X 0, X 1) ↦ (X 0 ^ a * X 1 ^ b, X 0 ^ c * X 1 ^ d)` for any integer matrix with
`a * d - b * c = ±1`. -/
noncomputable def laurentMonomialCremona (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let ε : ℤ := a * d - b * c
  let L₁ := laurentMonomFracHom K a b c d hdet
  let L₂ := laurentMonomFracHom K (ε * d) (- ε * b) (- ε * c) (ε * a) (laurentMonomInv_det hdet)
  AlgEquiv.ofRingEquiv
    (f :=
      { toFun := L₁
        invFun := L₂
        left_inv := fun z => by
          have hε2 : ε * ε = 1 := by
            rcases hdet with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
          have hcomp := laurentMonomFracHom_comp K hdet (laurentMonomInv_det hdet)
            (by calc a * (ε * d) + b * (- ε * c) = ε * ε := by dsimp only [ε]; ring
                  _ = 1 := hε2)
            (by ring) (by ring)
            (by calc c * (- ε * b) + d * (ε * a) = ε * ε := by dsimp only [ε]; ring
                  _ = 1 := hε2)
          exact congrArg (fun f => f z) hcomp
        right_inv := fun z => by
          have hε2 : ε * ε = 1 := by
            rcases hdet with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
          have hcomp := laurentMonomFracHom_comp K (laurentMonomInv_det hdet) hdet
            (by calc (ε * d) * a + (- ε * b) * c = ε * ε := by dsimp only [ε]; ring
                  _ = 1 := hε2)
            (by ring) (by ring)
            (by calc (- ε * c) * b + (ε * a) * d = ε * ε := by dsimp only [ε]; ring
                  _ = 1 := hε2)
          exact congrArg (fun f => f z) hcomp
        map_mul' := L₁.map_mul
        map_add' := L₁.map_add })
    (fun r => by
      change L₁ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (MvPolynomial.C r)) = _
      dsimp only [L₁, laurentMonomFracHom]
      rw [IsLocalization.lift_eq]
      change laurentMonomPolyHom K a b c d (MvPolynomial.C r) = _
      dsimp only [laurentMonomPolyHom]
      rw [MvPolynomial.aeval_C])

theorem laurentMonomialCremona_X_zero (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    laurentMonomialCremona K a b c d hdet (am (X 0)) = am (X 0) ^ a * am (X 1) ^ b := by
  intro am
  change laurentMonomFracHom K a b c d hdet (am (X 0)) = _
  dsimp only [am, laurentMonomFracHom]
  rw [IsLocalization.lift_eq]
  simp [laurentMonomPolyHom]

theorem laurentMonomialCremona_X_one (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    laurentMonomialCremona K a b c d hdet (am (X 1)) = am (X 0) ^ c * am (X 1) ^ d := by
  intro am
  change laurentMonomFracHom K a b c d hdet (am (X 1)) = _
  dsimp only [am, laurentMonomFracHom]
  rw [IsLocalization.lift_eq]
  simp [laurentMonomPolyHom]

theorem laurentMonomialCremona_symm_X_zero (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let ε := a * d - b * c
    (laurentMonomialCremona K a b c d hdet).symm (am (X 0)) =
      am (X 0) ^ (ε * d) * am (X 1) ^ (- ε * b) := by
  intro am ε
  change laurentMonomFracHom K (ε * d) (- ε * b) (- ε * c) (ε * a)
    (laurentMonomInv_det hdet) (am (X 0)) = _
  dsimp only [am, laurentMonomFracHom]
  rw [IsLocalization.lift_eq]
  simp [laurentMonomPolyHom]

theorem laurentMonomialCremona_symm_X_one (K : Type*) [Field K] (a b c d : ℤ)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let ε := a * d - b * c
    (laurentMonomialCremona K a b c d hdet).symm (am (X 1)) =
      am (X 0) ^ (- ε * c) * am (X 1) ^ (ε * a) := by
  intro am ε
  change laurentMonomFracHom K (ε * d) (- ε * b) (- ε * c) (ε * a)
    (laurentMonomInv_det hdet) (am (X 1)) = _
  dsimp only [am, laurentMonomFracHom]
  rw [IsLocalization.lift_eq]
  simp [laurentMonomPolyHom]

private theorem jacobianBracket_monomial_pair {K : Type*} [CommRing K]
    {m n m' n' : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hm' : 1 ≤ m') (hn' : 1 ≤ n') :
    jacobianBracket ((X 0 : MvPolynomial (Fin 2) K) ^ m * (X 1) ^ n)
      ((X 0) ^ m' * (X 1) ^ n') =
    MvPolynomial.C (((m : ℤ) * (n' : ℤ) - (n : ℤ) * (m' : ℤ) : ℤ) : K) *
      (X 0) ^ (m + m' - 1) * (X 1) ^ (n + n' - 1) := by
  have hd0 : ∀ (a b : ℕ), 1 ≤ a →
      pderiv (0 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ a * (X 1) ^ b) =
        MvPolynomial.C (a : K) * (X 0) ^ (a - 1) * (X 1) ^ b := by
    intro a b ha
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_pow_mvPoly (X 0) 0 a, pderiv_pow_mvPoly (X 1) 0 b, pderiv_X_self]
    have h01 : pderiv (0 : Fin 2) (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      rw [pderiv_X]; simp
    rw [h01, mul_zero, mul_zero, zero_add, mul_one, ← MvPolynomial.C_eq_coe_nat]
    ring
  have hd1 : ∀ (a b : ℕ), 1 ≤ b →
      pderiv (1 : Fin 2) ((X 0 : MvPolynomial (Fin 2) K) ^ a * (X 1) ^ b) =
        MvPolynomial.C (b : K) * (X 0) ^ a * (X 1) ^ (b - 1) := by
    intro a b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      pderiv_pow_mvPoly (X 0) 1 a, pderiv_pow_mvPoly (X 1) 1 b, pderiv_X_self]
    have h10 : pderiv (1 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      rw [pderiv_X]; simp
    rw [h10, mul_zero, mul_zero, add_zero, mul_one, ← MvPolynomial.C_eq_coe_nat]
    ring
  unfold jacobianBracket
  rw [hd0 m n hm, hd1 m n hn, hd0 m' n' hm', hd1 m' n' hn']
  have hpow0_1 : (X 0 : MvPolynomial (Fin 2) K) ^ (m - 1) * (X 0) ^ m' =
      (X 0) ^ (m + m' - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow0_2 : (X 0 : MvPolynomial (Fin 2) K) ^ m * (X 0) ^ (m' - 1) =
      (X 0) ^ (m + m' - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow1_1 : (X 1 : MvPolynomial (Fin 2) K) ^ n * (X 1) ^ (n' - 1) =
      (X 1) ^ (n + n' - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow1_2 : (X 1 : MvPolynomial (Fin 2) K) ^ (n - 1) * (X 1) ^ n' =
      (X 1) ^ (n + n' - 1) := by
    rw [← pow_add]; congr 1; omega
  have hre1 : MvPolynomial.C (m : K) * (X 0 : MvPolynomial (Fin 2) K) ^ (m - 1) * (X 1) ^ n *
        (MvPolynomial.C (n' : K) * (X 0) ^ m' * (X 1) ^ (n' - 1)) =
      (MvPolynomial.C (m : K) * MvPolynomial.C (n' : K)) *
        ((X 0) ^ (m - 1) * (X 0) ^ m') * ((X 1) ^ n * (X 1) ^ (n' - 1)) := by ring
  have hre2 : MvPolynomial.C (n : K) * (X 0 : MvPolynomial (Fin 2) K) ^ m * (X 1) ^ (n - 1) *
        (MvPolynomial.C (m' : K) * (X 0) ^ (m' - 1) * (X 1) ^ n') =
      (MvPolynomial.C (n : K) * MvPolynomial.C (m' : K)) *
        ((X 0) ^ m * (X 0) ^ (m' - 1)) * ((X 1) ^ (n - 1) * (X 1) ^ n') := by ring
  rw [hre1, hre2, hpow0_1, hpow0_2, hpow1_1, hpow1_2,
    ← MvPolynomial.C_mul, ← MvPolynomial.C_mul]
  have hcast : (((m : ℤ) * (n' : ℤ) - (n : ℤ) * (m' : ℤ) : ℤ) : K) =
      (m : K) * (n' : K) - (n : K) * (m' : K) := by
    simp
  rw [hcast, MvPolynomial.C_sub]
  ring

private theorem numJac_monomial_triple {K : Type*} [CommRing K] [IsDomain K]
    {N m₀ n₀ m₁ n₁ : ℕ} (hN : 1 ≤ N) (hm₀ : 1 ≤ m₀) (hn₀ : 1 ≤ n₀)
    (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) :
    numJac ((X 0 : MvPolynomial (Fin 2) K) ^ N * (X 1) ^ N)
      ((X 0) ^ m₀ * (X 1) ^ n₀) ((X 0) ^ m₁ * (X 1) ^ n₁) =
    (X (0 : Fin 2)) ^ (N + m₀ + m₁ - 1) *
      Polynomial.aeval (X (1 : Fin 2))
        (Polynomial.C ((((m₀ : ℤ) - (N : ℤ)) * ((n₁ : ℤ) - (N : ℤ)) -
            ((n₀ : ℤ) - (N : ℤ)) * ((m₁ : ℤ) - (N : ℤ)) : ℤ) : K) *
          Polynomial.X ^ (N + n₀ + n₁ - 1)) := by
  unfold numJac
  rw [jacobianBracket_monomial_pair hm₀ hn₀ hm₁ hn₁,
    jacobianBracket_monomial_pair hN hN hm₁ hn₁,
    jacobianBracket_monomial_pair hm₀ hn₀ hN hN]
  have hx1 : (X 0 : MvPolynomial (Fin 2) K) ^ N * (X 0) ^ (m₀ + m₁ - 1) =
      (X 0) ^ (N + m₀ + m₁ - 1) := by rw [← pow_add]; congr 1; omega
  have hx2 : (X 0 : MvPolynomial (Fin 2) K) ^ m₀ * (X 0) ^ (N + m₁ - 1) =
      (X 0) ^ (N + m₀ + m₁ - 1) := by rw [← pow_add]; congr 1; omega
  have hx3 : (X 0 : MvPolynomial (Fin 2) K) ^ m₁ * (X 0) ^ (m₀ + N - 1) =
      (X 0) ^ (N + m₀ + m₁ - 1) := by rw [← pow_add]; congr 1; omega
  have hy1 : (X 1 : MvPolynomial (Fin 2) K) ^ N * (X 1) ^ (n₀ + n₁ - 1) =
      (X 1) ^ (N + n₀ + n₁ - 1) := by rw [← pow_add]; congr 1; omega
  have hy2 : (X 1 : MvPolynomial (Fin 2) K) ^ n₀ * (X 1) ^ (N + n₁ - 1) =
      (X 1) ^ (N + n₀ + n₁ - 1) := by rw [← pow_add]; congr 1; omega
  have hy3 : (X 1 : MvPolynomial (Fin 2) K) ^ n₁ * (X 1) ^ (n₀ + N - 1) =
      (X 1) ^ (N + n₀ + n₁ - 1) := by rw [← pow_add]; congr 1; omega
  let c1 : K := (((m₀ : ℤ) * (n₁ : ℤ) - (n₀ : ℤ) * (m₁ : ℤ) : ℤ) : K)
  let c2 : K := (((N : ℤ) * (n₁ : ℤ) - (N : ℤ) * (m₁ : ℤ) : ℤ) : K)
  let c3 : K := (((m₀ : ℤ) * (N : ℤ) - (n₀ : ℤ) * (N : ℤ) : ℤ) : K)
  have ht1 : (X 0 : MvPolynomial (Fin 2) K) ^ N * (X 1) ^ N *
      (MvPolynomial.C c1 * (X 0) ^ (m₀ + m₁ - 1) * (X 1) ^ (n₀ + n₁ - 1)) =
      MvPolynomial.C c1 * ((X 0) ^ N * (X 0) ^ (m₀ + m₁ - 1)) *
        ((X 1) ^ N * (X 1) ^ (n₀ + n₁ - 1)) := by ring
  have ht2 : (X 0 : MvPolynomial (Fin 2) K) ^ m₀ * (X 1) ^ n₀ *
      (MvPolynomial.C c2 * (X 0) ^ (N + m₁ - 1) * (X 1) ^ (N + n₁ - 1)) =
      MvPolynomial.C c2 * ((X 0) ^ m₀ * (X 0) ^ (N + m₁ - 1)) *
        ((X 1) ^ n₀ * (X 1) ^ (N + n₁ - 1)) := by ring
  have ht3 : (X 0 : MvPolynomial (Fin 2) K) ^ m₁ * (X 1) ^ n₁ *
      (MvPolynomial.C c3 * (X 0) ^ (m₀ + N - 1) * (X 1) ^ (n₀ + N - 1)) =
      MvPolynomial.C c3 * ((X 0) ^ m₁ * (X 0) ^ (m₀ + N - 1)) *
        ((X 1) ^ n₁ * (X 1) ^ (n₀ + N - 1)) := by ring
  change (X 0) ^ N * (X 1) ^ N * (MvPolynomial.C c1 * (X 0) ^ (m₀ + m₁ - 1) * (X 1) ^ (n₀ + n₁ - 1)) -
      (X 0) ^ m₀ * (X 1) ^ n₀ * (MvPolynomial.C c2 * (X 0) ^ (N + m₁ - 1) * (X 1) ^ (N + n₁ - 1)) -
      (X 0) ^ m₁ * (X 1) ^ n₁ * (MvPolynomial.C c3 * (X 0) ^ (m₀ + N - 1) * (X 1) ^ (n₀ + N - 1)) = _
  rw [ht1, ht2, ht3, hx1, hx2, hx3, hy1, hy2, hy3,
    Polynomial.aeval_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_pow, Polynomial.aeval_X]
  have hc_comb : (MvPolynomial.C ((((m₀ : ℤ) - (N : ℤ)) * ((n₁ : ℤ) - (N : ℤ)) -
        ((n₀ : ℤ) - (N : ℤ)) * ((m₁ : ℤ) - (N : ℤ)) : ℤ) : K) : MvPolynomial (Fin 2) K) =
      MvPolynomial.C c1 - MvPolynomial.C c2 - MvPolynomial.C c3 := by
    rw [← MvPolynomial.C_sub, ← MvPolynomial.C_sub]
    congr 1
    dsimp only [c1, c2, c3]
    push_cast
    ring
  rw [hc_comb]
  ring

/-- **Unconditional Invertible Laurent Monomial (`GL₂(ℤ)`) with Pre-Automorphism × Arbitrary `Cr₂(K)` Exclusion**:
for **every** non-collinear curve `(p, q)` of **any** degree, **every** tangent-parallel velocity
`(u, v)`, **every** invertible 2D Laurent monomial Cremona map `(x^a y^b, x^c y^d)` (`ad - bc = ±1`,
including all positive-discrepancy Case B2 infinite-center blow-ups), **every** polynomial
automorphism `Θ ∈ Aut(𝔸²_K)`, and **every** arbitrary-depth post-Cremona `Ψ ∈ Cr₂(K)`,
`F = Ψ ∘ T ∘ Φ` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_laurentMonomialWithAut_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      cremonaOfPolyAut Θ (laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      cremonaOfPolyAut Θ (laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  let ε : ℤ := a * d - b * c
  have hε2 : ε * ε = 1 := by
    rcases hdet with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
  let a' : ℤ := ε * d
  let b' : ℤ := - ε * b
  let c' : ℤ := - ε * c
  let d' : ℤ := ε * a
  let N : ℕ := a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let m₀ : ℕ := ((N : ℤ) + a').toNat
  let n₀ : ℕ := ((N : ℤ) + b').toNat
  let m₁ : ℕ := ((N : ℤ) + c').toNat
  let n₁ : ℕ := ((N : ℤ) + d').toNat
  have hm₀_1 : 1 ≤ m₀ := by dsimp only [m₀, N]; omega
  have hn₀_1 : 1 ≤ n₀ := by dsimp only [n₀, N]; omega
  have hm₁_1 : 1 ≤ m₁ := by dsimp only [m₁, N]; omega
  have hn₁_1 : 1 ≤ n₁ := by dsimp only [n₁, N]; omega
  have hm₀_eq : (m₀ : ℤ) = (N : ℤ) + a' := by dsimp only [m₀, N]; omega
  have hn₀_eq : (n₀ : ℤ) = (N : ℤ) + b' := by dsimp only [n₀, N]; omega
  have hm₁_eq : (m₁ : ℤ) = (N : ℤ) + c' := by dsimp only [m₁, N]; omega
  have hn₁_eq : (n₁ : ℤ) = (N : ℤ) + d' := by dsimp only [n₁, N]; omega
  let D : MvPolynomial (Fin 2) K := (X 0) ^ N * (X 1) ^ N
  let Ax : MvPolynomial (Fin 2) K := (X 0) ^ m₀ * (X 1) ^ n₀
  let Ay : MvPolynomial (Fin 2) K := (X 0) ^ m₁ * (X 1) ^ n₁
  let f : Polynomial K := Polynomial.X ^ N
  have hf_ne : f ≠ 0 := pow_ne_zero N Polynomial.X_ne_zero
  have hD_eq : D = (X (0 : Fin 2)) ^ N * Polynomial.aeval (X (1 : Fin 2)) f := by
    dsimp only [D, f]
    rw [map_pow, Polynomial.aeval_X]
  let det_inv : ℤ := ((m₀ : ℤ) - (N : ℤ)) * ((n₁ : ℤ) - (N : ℤ)) -
    ((n₀ : ℤ) - (N : ℤ)) * ((m₁ : ℤ) - (N : ℤ))
  have hdet_inv_eq : det_inv = ε := by
    calc det_inv = a' * d' - b' * c' := by
          dsimp only [det_inv]
          rw [hm₀_eq, hn₀_eq, hm₁_eq, hn₁_eq]; ring
      _ = (ε * ε) * ε := by dsimp only [a', b', c', d', ε]; ring
      _ = ε := by rw [hε2, one_mul]
  let g : Polynomial K := Polynomial.C (det_inv : K) * Polynomial.X ^ (N + n₀ + n₁ - 1)
  have hg_ne : g ≠ 0 := by
    have hdet_K_ne : (det_inv : K) ≠ 0 := by
      rw [hdet_inv_eq]
      rcases hdet with h | h <;> (dsimp only [ε]; rw [h]; norm_num)
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hdet_K_ne)
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hJ_eq : numJac D Ax Ay =
      (X (0 : Fin 2)) ^ (N + m₀ + m₁ - 1) * Polynomial.aeval (X (1 : Fin 2)) g :=
    numJac_monomial_triple hN1 hm₀_1 hn₀_1 hm₁_1 hn₁_1
  let x := am (X 0)
  let y := am (X 1)
  have hx : x ≠ 0 := fun h => MvPolynomial.X_ne_zero (0 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  have hy : y ≠ 0 := fun h => MvPolynomial.X_ne_zero (1 : Fin 2)
    (hinj (h.trans (map_zero am).symm))
  have hdiv_zpow : ∀ (mx ny : ℕ) (ex ey : ℤ),
      (mx : ℤ) = (N : ℤ) + ex → (ny : ℤ) = (N : ℤ) + ey →
      x ^ ex * y ^ ey = am ((X 0) ^ mx * (X 1) ^ ny) / am D := by
    intro mx ny ex ey hmx hny
    dsimp only [D]
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    change x ^ ex * y ^ ey = (x ^ mx * y ^ ny) / (x ^ N * y ^ N)
    have hDN : x ^ N * y ^ N ≠ 0 := mul_ne_zero (pow_ne_zero N hx) (pow_ne_zero N hy)
    rw [eq_div_iff hDN, ← zpow_natCast x mx, ← zpow_natCast y ny,
      ← zpow_natCast x N, ← zpow_natCast y N, hmx, hny, zpow_add₀ hx, zpow_add₀ hy]
    ring
  have hφ0 : (laurentMonomialCremona K a b c d hdet).symm (am (X 0)) = am Ax / am D := by
    have h1 := laurentMonomialCremona_symm_X_zero K a b c d hdet
    dsimp only at h1
    exact h1.trans (hdiv_zpow m₀ n₀ a' b' hm₀_eq hn₀_eq)
  have hφ1 : (laurentMonomialCremona K a b c d hdet).symm (am (X 1)) = am Ay / am D := by
    have h1 := laurentMonomialCremona_symm_X_one K a b c d hdet
    dsimp only at h1
    exact h1.trans (hdiv_zpow m₁ n₁ c' d' hm₁_eq hn₁_eq)
  exact not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona
    hwr hpar hu (laurentMonomialCremona K a b c d hdet) Ψ Θ
    hf_ne hg_ne hD_eq hJ_eq hφ0 hφ1 hF₁ hF₂

/-- **Unconditional Invertible Laurent Monomial (`GL₂(ℤ)`) × Arbitrary `Cr₂(K)` Exclusion**:
specialization with `Θ = AlgEquiv.refl`. -/
theorem not_isPlanarKellerPair_of_laurentMonomial_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr hpar hu
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hrefl : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      cremonaOfPolyAut (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) z =
        z := by
    let hom1 := (cremonaOfPolyAut
      (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)).toRingHom
    have heq : hom1 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply RingHom.ext
      intro P
      change cremonaOfPolyAut AlgEquiv.refl (algebraMap _ _ P) = algebraMap _ _ P
      rw [cremonaOfPolyAut_algebraMap]
      rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  exact not_isPlanarKellerPair_of_laurentMonomialWithAut_arbitrary_postCremona
    hwr hpar hu a b c d hdet AlgEquiv.refl Ψ
    (hF₁.trans (hrefl _).symm) (hF₂.trans (hrefl _).symm)

/-- **Speyer's Canonical Planar Tangent Sweep Exclusion under Any Invertible Laurent Monomial
Pre-Cremona (`GL₂(ℤ)`) and Arbitrary-Depth Post-Cremona (`Ψ ∈ Cr₂(K)`)**. -/
theorem speyer_canonical_laurentMonomial_arbitrary_postCremona_exclusion
    {K : Type*} [Field K] [CharZero K]
    {p q : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (a b c d : ℤ) (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    (Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      cremonaOfPolyAut Θ (laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
          (fun h0 => hwr (by simp [h0]))
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      cremonaOfPolyAut Θ (laurentMonomialCremona K a b c d hdet
        (sweepFieldEmbedding hwr (mul_comm p.derivative q.derivative)
          (fun h0 => hwr (by simp [h0]))
          (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))) :
    ¬ IsPlanarKellerPair F₁ F₂ :=
  not_isPlanarKellerPair_of_laurentMonomialWithAut_arbitrary_postCremona
    hwr (mul_comm p.derivative q.derivative) (fun h0 => hwr (by simp [h0]))
    a b c d hdet Θ Ψ hF₁ hF₂

/-- **Positive-Discrepancy Case B2 Infinite-Center Laurent Monomial Witness (`(x, y) ↦ (1/x, x³ y)`)**:
exhibits an explicit invertible Laurent monomial Cremona map in `GL₂(ℤ) ⊂ Cr₂(K)` whose
transported `γ`-valuation satisfies `ν_φ(x) = -1 < 0` and `ν_φ(y) = 3` (net discrepancy `+2 > 0`),
demonstrating non-vacuity of the positive-discrepancy infinite-center double-infinity regime
resolved by `not_isPlanarKellerPair_of_laurentMonomial_arbitrary_postCremona`. -/
noncomputable def positiveDiscrepancyB2Cremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  laurentMonomialCremona K (-1) 0 3 1 (Or.inr (by norm_num))

theorem positiveDiscrepancyB2Cremona_caseB2_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := positiveDiscrepancyB2Cremona K
    transportedValuation φ (am (X 0)) = -1 ∧
      transportedValuation φ (am (X 1)) = 3 ∧
      transportedValuation φ (am (X 0)) < 0 ∧
      0 < transportedValuation φ (am (X 0)) + transportedValuation φ (am (X 1)) := by
  intro am φ
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hx_ne : am (X 0) ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2)
    (hinj (h0.trans (map_zero am).symm))
  have hy_ne : am (X 1) ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (1 : Fin 2)
    (hinj (h0.trans (map_zero am).symm))
  have hsymm0 : φ.symm (am (X 0)) = (am (X 0))⁻¹ := by
    have h1 := laurentMonomialCremona_symm_X_zero K (-1) 0 3 1 (Or.inr (by norm_num))
    dsimp only at h1
    change φ.symm (am (X 0)) = am (X 0) ^ ((-1 * 1 - 0 * 3 : ℤ) * 1) *
      am (X 1) ^ (- (-1 * 1 - 0 * 3 : ℤ) * 0) at h1
    rw [show (-1 * 1 - 0 * 3 : ℤ) * 1 = -1 by norm_num,
      show - (-1 * 1 - 0 * 3 : ℤ) * 0 = 0 by norm_num,
      zpow_neg_one, zpow_zero, mul_one] at h1
    exact h1
  have hsymm1 : φ.symm (am (X 1)) = am ((X 0) ^ 3 * X 1) := by
    have h1 := laurentMonomialCremona_symm_X_one K (-1) 0 3 1 (Or.inr (by norm_num))
    dsimp only at h1
    change φ.symm (am (X 1)) = am (X 0) ^ (- (-1 * 1 - 0 * 3 : ℤ) * 3) *
      am (X 1) ^ ((-1 * 1 - 0 * 3 : ℤ) * (-1)) at h1
    rw [show - (-1 * 1 - 0 * 3 : ℤ) * 3 = (3 : ℕ) by norm_num,
      show (-1 * 1 - 0 * 3 : ℤ) * (-1) = (1 : ℕ) by norm_num,
      zpow_natCast, zpow_natCast, pow_one, ← map_pow, ← map_mul] at h1
    exact h1
  have hv0 : transportedValuation φ (am (X 0)) = -1 := by
    unfold transportedValuation
    rw [hsymm0]
    have hmul1 : (am (X 0))⁻¹ * am (X 0) = am 1 := by
      rw [inv_mul_cancel₀ hx_ne, map_one]
    have hv_sum := gammaValuation_mul (inv_ne_zero hx_ne) hx_ne
    rw [hmul1, gammaValuation_algebraMap (one_ne_zero : (1 : MvPolynomial (Fin 2) K) ≠ 0),
      gammaValuation_X_zero] at hv_sum
    have hord1 : gammaOrdPoly (1 : MvPolynomial (Fin 2) K) = 0 := by
      unfold gammaOrdPoly; rw [map_one, Polynomial.natTrailingDegree_one]
    rw [hord1] at hv_sum
    omega
  have hv1 : transportedValuation φ (am (X 1)) = 3 := by
    unfold transportedValuation
    rw [hsymm1]
    have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
    have hX1_ne : (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 1
    have hp_ne : (X 0 : MvPolynomial (Fin 2) K) ^ 3 * X 1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hX0_ne) hX1_ne
    rw [gammaValuation_algebraMap hp_ne, gammaOrdPoly_mul (pow_ne_zero 3 hX0_ne) hX1_ne]
    have hord_x3 : gammaOrdPoly ((X 0 : MvPolynomial (Fin 2) K) ^ 3) = 3 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
        gammaOrdPoly_mul (mul_ne_zero hX0_ne hX0_ne) hX0_ne,
        gammaOrdPoly_mul hX0_ne hX0_ne, gammaOrdPoly_X_zero]
    have hord_y : gammaOrdPoly (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
      unfold gammaOrdPoly
      rw [bivToPolyPoly_X_one, Polynomial.natTrailingDegree_C]
    rw [hord_x3, hord_y]
    norm_num
  exact ⟨hv0, hv1, by omega, by omega⟩

end LaurentMonomialTwoSidedExclusion


/-! ### 7. Unconditional Ruling-Preserving de Jonquières (`Jonq_w(K)`) × Arbitrary `Cr₂(K)` Exclusion -/

section DeJonquieresTwoSidedExclusion

private theorem evalGammaZero_aeval_X_one {K : Type*} [Field K] (P : Polynomial K) :
    evalGammaZero (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) P) = P := by
  let hom : Polynomial K →ₐ[K] Polynomial K :=
    (evalGammaZero (K := K)).comp (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K))
  have heq : hom = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [hom, evalGammaZero]
  exact congrArg (fun ψ => ψ P) heq

/-- **Unconditional Ruling-Preserving de Jonquières (`Jonq_w(K)`) with Arbitrary Pre-Automorphism
(`Θ ∈ Aut(𝔸²_K)`) × Arbitrary-Depth Post-Cremona (`Ψ ∈ Cr₂(K)`) Exclusion**:
for **every** non-collinear polynomial curve `(p, q)` of **any** degree, **every** nonzero
tangent-parallel velocity `(u, v)`, **every** ruling-preserving de Jonquières Cremona
transformation `φ ∈ Cr₂(K)` whose inverse sends
`(x, y) ↦ ((a(w) γ + b(w)) / (c(w) γ + d(w)), r₁(w) / r₂(w))` (`a d - b c ≠ 0`,
`r₁ r₂' - r₁' r₂ ≠ 0`), **every** polynomial automorphism `Θ ∈ Aut(𝔸²_K)`, and **every**
arbitrary-depth post-Cremona `Ψ ∈ Cr₂(K)`, the two-sided composition is **never** a planar Keller
pair:
- when `d ≠ 0`, both de Jonquières coordinates lie in `O_γ`, so `φ.trans (cremonaOfPolyAut Θ)` has
  finite center (`0 ≤ ν(x)` and `0 ≤ ν(y)`) and is eliminated by
  `not_isPlanarKellerPair_of_finiteCenter_arbitrary_twoSided_cremona`;
- when `d = 0`, `b ≠ 0` and `c ≠ 0` force `D = γ · (c(w) r₂(w))` and
  `numJac D Ax Ay = γ · (b(w) c(w)² r₂(w) (r₁(w) r₂'(w) - r₁'(w) r₂(w)))`, which is eliminated by
  `not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona`. -/
theorem not_isPlanarKellerPair_of_deJonquieresWithAut_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {a b c d r₁ r₂ : Polynomial K}
    (had_bc : a * d - b * c ≠ 0)
    (hr_wr : r₁ * r₂.derivative - r₁.derivative * r₂ ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) c * X 0 + Polynomial.aeval (X 1) d))
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) r₁) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) r₂))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      cremonaOfPolyAut Θ (φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0))))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      cremonaOfPolyAut Θ (φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hr₂ : r₂ ≠ 0 := fun h0 => hr_wr (by simp [h0])
  by_cases hd0 : d = 0
  · -- Infinite-center de Jonquières branch (`d = 0`): fibered double-infinity theorem (`N = 1, k = 1`)
    subst hd0
    have hb : b ≠ 0 := fun h0 => had_bc (by simp [h0])
    have hc : c ≠ 0 := fun h0 => had_bc (by simp [h0])
    let f : Polynomial K := c * r₂
    have hf : f ≠ 0 := mul_ne_zero hc hr₂
    let D : MvPolynomial (Fin 2) K :=
      (X (0 : Fin 2)) ^ 1 * Polynomial.aeval (X (1 : Fin 2)) f
    let Ax : MvPolynomial (Fin 2) K :=
      (Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b) * Polynomial.aeval (X 1) r₂
    let Ay : MvPolynomial (Fin 2) K :=
      X 0 * Polynomial.aeval (X 1) (c * r₁)
    let g : Polynomial K := b * c ^ 2 * r₂ * (r₁ * r₂.derivative - r₁.derivative * r₂)
    have hg : g ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 2 hc)) hr₂) hr_wr
    have hr₂_mv_ne : (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) r₂) ≠ 0 :=
      fun h0 => hr₂ (aeval_X_one_injective (h0.trans (map_zero _).symm))
    have hc_mv_ne : (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) c) ≠ 0 :=
      fun h0 => hc (aeval_X_one_injective (h0.trans (map_zero _).symm))
    have hr₂_am_ne : am (Polynomial.aeval (X 1) r₂) ≠ 0 :=
      fun h0 => hr₂_mv_ne (hinj (h0.trans (map_zero am).symm))
    have hX0c_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * Polynomial.aeval (X 1) c ≠ 0 :=
      mul_ne_zero (MvPolynomial.X_ne_zero 0) hc_mv_ne
    have hX0c_am_ne : am (X 0 * Polynomial.aeval (X 1) c) ≠ 0 :=
      fun h0 => hX0c_ne (hinj (h0.trans (map_zero am).symm))
    have hφ0_D : φ.symm (am (X 0)) = am Ax / am D := by
      rw [hφ0]
      change am (Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b) /
          am (Polynomial.aeval (X 1) c * X 0 + Polynomial.aeval (X 1) 0) = am Ax / am D
      rw [map_zero, add_zero]
      have hAx_am : am Ax =
          am (Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b) *
            am (Polynomial.aeval (X 1) r₂) := by
        dsimp only [Ax]; rw [map_mul]
      have hD_am : am D =
          am (Polynomial.aeval (X 1) c * X 0) * am (Polynomial.aeval (X 1) r₂) := by
        dsimp only [D, f]
        rw [pow_one, Polynomial.aeval_mul, ← mul_assoc, mul_comm (X 0), map_mul]
      rw [hAx_am, hD_am, mul_div_mul_right _ _ hr₂_am_ne]
    have hφ1_D : φ.symm (am (X 1)) = am Ay / am D := by
      rw [hφ1]
      change am (Polynomial.aeval (X 1) r₁) / am (Polynomial.aeval (X 1) r₂) = am Ay / am D
      have hAy_am : am Ay =
          am (X 0 * Polynomial.aeval (X 1) c) * am (Polynomial.aeval (X 1) r₁) := by
        dsimp only [Ay]; rw [Polynomial.aeval_mul, ← mul_assoc, map_mul]
      have hD_am : am D =
          am (X 0 * Polynomial.aeval (X 1) c) * am (Polynomial.aeval (X 1) r₂) := by
        dsimp only [D, f]; rw [pow_one, Polynomial.aeval_mul, ← mul_assoc, map_mul]
      rw [hAy_am, hD_am, mul_div_mul_left _ _ hX0c_am_ne]
    have hJ_eq : numJac D Ax Ay =
        (X (0 : Fin 2)) ^ 1 * Polynomial.aeval (X (1 : Fin 2)) g := by
      dsimp only [D, Ax, Ay, f, g]
      unfold numJac jacobianBracket
      simp only [pow_one, Polynomial.aeval_mul, map_pow, Polynomial.aeval_sub,
        Derivation.leibniz, map_add, pderiv_X, Pi.single_eq_same,
        pderiv_zero_aeval_X_one, pderiv_one_aeval_X_one, smul_eq_mul]
      ring
    exact not_isPlanarKellerPair_of_fiberedWithAut_arbitrary_twoSided_cremona
      hwr hpar hu φ Ψ Θ hf hg rfl hJ_eq hφ0_D hφ1_D hF₁ hF₂
  · -- Finite-center de Jonquières branch (`d ≠ 0`): both coordinates lie in `gammaValSubalgebra K`
    let Den0 : MvPolynomial (Fin 2) K :=
      Polynomial.aeval (X 1) c * X 0 + Polynomial.aeval (X 1) d
    have hDen0_ev : evalGammaZero Den0 ≠ 0 := by
      dsimp only [Den0]
      rw [map_add, map_mul, evalGammaZero_aeval_X_one, evalGammaZero_aeval_X_one]
      have hX0_ev : evalGammaZero (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
        simp [evalGammaZero]
      rw [hX0_ev, mul_zero, zero_add]
      exact hd0
    obtain ⟨hDen0_ne, hDen0_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hDen0_ev
    let Den1 : MvPolynomial (Fin 2) K := Polynomial.aeval (X 1) r₂
    have hDen1_ev : evalGammaZero Den1 ≠ 0 := by
      dsimp only [Den1]; rw [evalGammaZero_aeval_X_one]; exact hr₂
    obtain ⟨hDen1_ne, hDen1_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hDen1_ev
    have hx0_mem : φ.symm (am (X 0)) ∈ gammaValSubalgebra K := by
      let Num0 : MvPolynomial (Fin 2) K :=
        Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b
      by_cases hNum0 : Num0 = 0
      · left
        rw [hφ0]
        change am Num0 / am Den0 = 0
        rw [hNum0, map_zero, zero_div]
      · right
        rw [gammaValuation_eq_sub hNum0 hDen0_ne hφ0, hDen0_ord]
        omega
    have hy0_mem : φ.symm (am (X 1)) ∈ gammaValSubalgebra K := by
      let Num1 : MvPolynomial (Fin 2) K := Polynomial.aeval (X 1) r₁
      by_cases hNum1 : Num1 = 0
      · left
        rw [hφ1]
        change am Num1 / am Den1 = 0
        rw [hNum1, map_zero, zero_div]
      · right
        rw [gammaValuation_eq_sub hNum1 hDen1_ne hφ1, hDen1_ord]
        omega
    let z₀ : gammaValSubalgebra K := ⟨φ.symm (am (X 0)), hx0_mem⟩
    let z₁ : gammaValSubalgebra K := ⟨φ.symm (am (X 1)), hy0_mem⟩
    have hpoly_mem : ∀ P : MvPolynomial (Fin 2) K, φ.symm (am P) ∈ gammaValSubalgebra K := by
      let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
        φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
          (FractionRing (MvPolynomial (Fin 2) K)))
      let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
        (gammaValSubalgebra K).val.comp (MvPolynomial.aeval ![z₀, z₁])
      have heq : hom1 = hom2 := by
        apply MvPolynomial.algHom_ext; intro i
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
        · simp [hom1, hom2, z₀, am]
        · simp [hom1, hom2, z₁, am]
      intro P
      have hP : φ.symm (am P) = ((MvPolynomial.aeval ![z₀, z₁] P : gammaValSubalgebra K) :
          FractionRing (MvPolynomial (Fin 2) K)) := congrArg (fun ψ => ψ P) heq
      rw [hP]
      exact (MvPolynomial.aeval ![z₀, z₁] P).2
    let φ' : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.trans (cremonaOfPolyAut Θ)
    have hnonneg : ∀ i : Fin 2, 0 ≤ transportedValuation φ' (am (X i)) := by
      intro i
      have hΘ_symm : (cremonaOfPolyAut Θ).symm (am (X i)) = am (Θ.symm (X i)) := by
        apply (cremonaOfPolyAut Θ).injective
        rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap, AlgEquiv.apply_symm_apply]
      have hφ'_symm : φ'.symm (am (X i)) = φ.symm (am (Θ.symm (X i))) := by
        change φ.symm ((cremonaOfPolyAut Θ).symm (am (X i))) = _
        rw [hΘ_symm]
      have hmem := hpoly_mem (Θ.symm (X i))
      rw [← hφ'_symm] at hmem
      have hXi_ne : am (X i) ≠ 0 :=
        fun h0 => MvPolynomial.X_ne_zero i (hinj (h0.trans (map_zero am).symm))
      have hsymm_ne : φ'.symm (am (X i)) ≠ 0 :=
        fun h0 => hXi_ne (φ'.symm.injective (h0.trans (map_zero φ'.symm).symm))
      rcases hmem with h0 | hge
      · exact False.elim (hsymm_ne h0)
      · exact hge
    exact not_isPlanarKellerPair_of_finiteCenter_arbitrary_twoSided_cremona
      hwr hpar hu φ' Ψ (hnonneg 0) (hnonneg 1) hF₁ hF₂

/-- Direct specialization of `not_isPlanarKellerPair_of_deJonquieresWithAut_arbitrary_postCremona`
with `Θ = AlgEquiv.refl`. -/
theorem not_isPlanarKellerPair_of_deJonquieres_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {a b c d r₁ r₂ : Polynomial K}
    (had_bc : a * d - b * c ≠ 0)
    (hr_wr : r₁ * r₂.derivative - r₁.derivative * r₂ ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) a * X 0 + Polynomial.aeval (X 1) b) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) c * X 0 + Polynomial.aeval (X 1) d))
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) r₁) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X 1) r₂))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  have hrefl : ∀ z : FractionRing (MvPolynomial (Fin 2) K),
      cremonaOfPolyAut (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) z =
        z := by
    let hom1 := (cremonaOfPolyAut
      (AlgEquiv.refl : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)).toRingHom
    have heq : hom1 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) K))
      apply RingHom.ext
      intro P
      change cremonaOfPolyAut AlgEquiv.refl (algebraMap _ _ P) = algebraMap _ _ P
      rw [cremonaOfPolyAut_algebraMap]
      rfl
    exact fun z => congrArg (fun ψ => ψ z) heq
  exact not_isPlanarKellerPair_of_deJonquieresWithAut_arbitrary_postCremona
    hwr hpar hu φ Ψ AlgEquiv.refl had_bc hr_wr hφ0 hφ1
    (hF₁.trans (hrefl _).symm) (hF₂.trans (hrefl _).symm)

/-- Elementary quadratic shear `(x, y) ↦ (x - y², y)` in `Aut(𝔸²_K)`. -/
noncomputable def elementaryQuadraticShearAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 - (X 1) ^ 2, X 1])
    (MvPolynomial.aeval ![X 0 + (X 1) ^ 2, X 1])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)

/-- **Explicit Non-Monomial Case B2 Infinite-Center de Jonquières Witness**:
the birational map `φ ∈ Jonq_w(K) ⊂ Cr₂(K)` whose inverse sends
`(x, y) ↦ ((w² γ + 1) / γ, w) = (w² + 1/γ, w)` (`a(w) = w²`, `b(w) = 1`, `c(w) = 1`, `d(w) = 0`),
demonstrating non-vacuity of the genuinely non-monomial Case B2 de Jonquières double-infinity
regime (`ν_φ(x) = -1 < 0`, `ν_φ(y) = 0`) resolved by
`not_isPlanarKellerPair_of_deJonquieres_arbitrary_postCremona`. -/
noncomputable def nonMonomialDeJonquieresB2Cremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (laurentMonomialCremona K (-1) 0 0 1 (Or.inr (by norm_num))).trans
    (cremonaOfPolyAut (elementaryQuadraticShearAut K))

theorem nonMonomialDeJonquieresB2Cremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := nonMonomialDeJonquieresB2Cremona K
    φ.symm (am (X 0)) =
        am (Polynomial.aeval (X 1) (Polynomial.X ^ 2 : Polynomial K) * X 0 +
            Polynomial.aeval (X 1) (1 : Polynomial K)) /
          am (Polynomial.aeval (X 1) (1 : Polynomial K) * X 0 +
            Polynomial.aeval (X 1) (0 : Polynomial K)) ∧
      φ.symm (am (X 1)) =
        am (Polynomial.aeval (X 1) (Polynomial.X : Polynomial K)) /
          am (Polynomial.aeval (X 1) (1 : Polynomial K)) ∧
      transportedValuation φ (am (X 0)) = -1 ∧
      transportedValuation φ (am (X 1)) = 0 := by
  intro am φ
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hx_ne : am (X 0) ≠ 0 :=
    fun h0 => MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (h0.trans (map_zero am).symm))
  let LM := laurentMonomialCremona K (-1) 0 0 1 (Or.inr (by norm_num))
  let SH := elementaryQuadraticShearAut K
  have hLM_symm0 : LM.symm (am (X 0)) = (am (X 0))⁻¹ := by
    have h1 := laurentMonomialCremona_symm_X_zero K (-1) 0 0 1 (Or.inr (by norm_num))
    dsimp only at h1
    change LM.symm (am (X 0)) = am (X 0) ^ ((-1 * 1 - 0 * 0 : ℤ) * 1) *
      am (X 1) ^ (- (-1 * 1 - 0 * 0 : ℤ) * 0) at h1
    rw [show (-1 * 1 - 0 * 0 : ℤ) * 1 = -1 by norm_num,
      show - (-1 * 1 - 0 * 0 : ℤ) * 0 = 0 by norm_num,
      zpow_neg_one, zpow_zero, mul_one] at h1
    exact h1
  have hLM_symm1 : LM.symm (am (X 1)) = am (X 1) := by
    have h1 := laurentMonomialCremona_symm_X_one K (-1) 0 0 1 (Or.inr (by norm_num))
    dsimp only at h1
    change LM.symm (am (X 1)) = am (X 0) ^ (- (-1 * 1 - 0 * 0 : ℤ) * 0) *
      am (X 1) ^ ((-1 * 1 - 0 * 0 : ℤ) * (-1)) at h1
    rw [show - (-1 * 1 - 0 * 0 : ℤ) * 0 = 0 by norm_num,
      show (-1 * 1 - 0 * 0 : ℤ) * (-1) = (1 : ℕ) by norm_num,
      zpow_zero, one_mul, zpow_natCast, pow_one] at h1
    exact h1
  have hSH_symm : ∀ i : Fin 2,
      (cremonaOfPolyAut SH).symm (am (X i)) = am (SH.symm (X i)) := by
    intro i
    apply (cremonaOfPolyAut SH).injective
    rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap, AlgEquiv.apply_symm_apply]
  have hsymm0 : φ.symm (am (X 0)) =
      am (Polynomial.aeval (X 1) (Polynomial.X ^ 2 : Polynomial K) * X 0 +
          Polynomial.aeval (X 1) (1 : Polynomial K)) /
        am (Polynomial.aeval (X 1) (1 : Polynomial K) * X 0 +
          Polynomial.aeval (X 1) (0 : Polynomial K)) := by
    change LM.symm ((cremonaOfPolyAut SH).symm (am (X 0))) = _
    rw [hSH_symm 0]
    have hSH0 : SH.symm (X 0) = X 0 + (X 1) ^ 2 := by
      dsimp only [SH, elementaryQuadraticShearAut]
      simp
    rw [hSH0, map_add, map_pow, map_add, map_pow, hLM_symm0, hLM_symm1]
    simp only [map_pow, Polynomial.aeval_X, map_one, one_mul, map_zero, add_zero]
    rw [eq_div_iff hx_ne]
    calc ((am (X 0))⁻¹ + am (X 1) ^ 2) * am (X 0)
        = (am (X 0))⁻¹ * am (X 0) + am (X 1) ^ 2 * am (X 0) := by ring
      _ = 1 + am (X 1) ^ 2 * am (X 0) := by rw [inv_mul_cancel₀ hx_ne]
      _ = am ((X 1) ^ 2 * X 0 + 1) := by simp [add_comm]
  have hsymm1 : φ.symm (am (X 1)) =
      am (Polynomial.aeval (X 1) (Polynomial.X : Polynomial K)) /
        am (Polynomial.aeval (X 1) (1 : Polynomial K)) := by
    change LM.symm ((cremonaOfPolyAut SH).symm (am (X 1))) = _
    rw [hSH_symm 1]
    have hSH1 : SH.symm (X 1) = X 1 := by
      dsimp only [SH, elementaryQuadraticShearAut]
      simp
    rw [hSH1, hLM_symm1]
    simp
  have hv0 : transportedValuation φ (am (X 0)) = -1 := by
    let Num0 : MvPolynomial (Fin 2) K :=
      Polynomial.aeval (X 1) (Polynomial.X ^ 2 : Polynomial K) * X 0 +
        Polynomial.aeval (X 1) (1 : Polynomial K)
    let Den0 : MvPolynomial (Fin 2) K :=
      Polynomial.aeval (X 1) (1 : Polynomial K) * X 0 +
        Polynomial.aeval (X 1) (0 : Polynomial K)
    have hNum0_ev : evalGammaZero Num0 ≠ 0 := by
      dsimp only [Num0]
      rw [map_add, map_mul, evalGammaZero_aeval_X_one, evalGammaZero_aeval_X_one]
      have hX0_ev : evalGammaZero (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
        simp [evalGammaZero]
      rw [hX0_ev, mul_zero, zero_add]
      exact one_ne_zero
    obtain ⟨hNum0_ne, hNum0_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hNum0_ev
    have hDen0_eq : Den0 = X 0 := by dsimp only [Den0]; simp
    have hDen0_ne : Den0 ≠ 0 := by rw [hDen0_eq]; exact MvPolynomial.X_ne_zero 0
    have hDen0_ord : gammaOrdPoly Den0 = 1 := by rw [hDen0_eq]; exact gammaOrdPoly_X_zero
    unfold transportedValuation
    rw [gammaValuation_eq_sub hNum0_ne hDen0_ne hsymm0, hNum0_ord, hDen0_ord]
    norm_num
  have hv1 : transportedValuation φ (am (X 1)) = 0 := by
    have hX1_ev : evalGammaZero (X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := by
      have h : evalGammaZero (X (1 : Fin 2) : MvPolynomial (Fin 2) K) = Polynomial.X := by
        simp [evalGammaZero]
      rw [h]
      exact Polynomial.X_ne_zero
    obtain ⟨hX1_ne, hX1_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hX1_ev
    have hsymm1_X1 : φ.symm (am (X 1)) = am (X 1) := by
      rw [hsymm1]; simp
    unfold transportedValuation
    rw [hsymm1_X1, gammaValuation_algebraMap hX1_ne, hX1_ord]
    rfl
  exact ⟨hsymm0, hsymm1, hv0, hv1⟩

end DeJonquieresTwoSidedExclusion

end TruthMines.PlanarJacobianCremona
