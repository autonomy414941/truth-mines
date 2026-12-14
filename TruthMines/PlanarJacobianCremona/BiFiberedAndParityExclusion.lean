import TruthMines.PlanarJacobianCremona.DoubleInfinityExclusion

/-!
# Universal Two-Sided Cremona Jacobian Parity and Bi-Fibered Shifted-Pole Exclusions

Building on `DoubleInfinityExclusion.lean`, we establish two further double-infinity exclusions
for two-sided arbitrary-depth Cremona tangent sweeps `F = Ψ ∘ T ∘ Φ` (`Φ, Ψ ∈ Cr₂(K)`) over any
characteristic-zero field `K`:

1. **Universal Two-Sided Cremona Master Jacobian Identity & Jacobian Parity Exclusion**:
   for **every** non-collinear curve `(p, q)` of **any** degree, **every** velocity `(u, v)`, and
   **every** pair `φ, Ψ ∈ Cr₂(K)` (**with zero center or fiberedness assumptions**), writing
   `φ⁻¹ = (Ax / D, Ay / D)` and `Ψ = (P₁ / Q, P₂ / Q)` yields the exact cleared polynomial identity
   `D³ · (numJac Q P₁ P₂)(T₁, T₂) · γ (u v' - v u')(w) = ([F₁, F₂])(Ax/D, Ay/D)_cleared · Q(T₁, T₂)³ · numJac(D, Ax, Ay)`,
   with `numJac Q P₁ P₂ ≠ 0` and `numJac D Ax Ay ≠ 0`. Since `(numJac Q P₁ P₂)(T₁, T₂) / Q(T₁, T₂)³`
   lies in `K(T₁, T₂)` and therefore has **even** `γ`-adic valuation while `ν_γ(γ (u v' - v u')) = 1`,
   any `Φ ∈ Cr₂(K)` (including genuinely **non-fibered transverse infinite-center Case B2** maps
   such as `(γ, w) ↦ ((w + 1 + γ) / γ, γ² / (w + 1 + γ)³)`) whose rational Jacobian order
   `ν_γ(numJac D Ax Ay) - 3 ν_γ(D)` along `{γ = 0}` is **even** is unconditionally excluded against
   **all** `Ψ ∈ Cr₂(K)`.
2. **Bi-Fibered / Grid-Supported Shifted-Pole & Affine `γ`-De Jonquières Two-Sided Exclusions**:
   classifies all irreducible `Q₀ ∈ L[U, V]` whose primitive-sweep pullback divides
   `f₁(γ) · f₂(w)` for arbitrary nonzero univariate polynomials `f₁, f₂` (allowing arbitrary
   shifted horizontal poles `{γ = β_i}` with `β_i ≠ 0` as well as `{w = α_j}`), proving that any
   such divisor forces `γ² ∈ L[T₁, T₂]` and is therefore impossible under any planar Keller pair.
   This eliminates **all** bi-fibered `Φ ∈ Cr₂(K)` (`D = f₁(γ) f₂(w)`, `numJac = g₁(γ) g₂(w)`) and
   **all** affine `γ`-ruling de Jonquières pre-Cremona maps `(r₁(γ)/r₂(γ), (a(γ) w + b(γ))/d(γ))`
   (including Speyer's 3-stage `monomial ∘ affine ∘ monomial` shifted-pole map
   `(x, y) ↦ (x + 1, (x + 1)(x y + 1))` with `D = γ (γ - 1)`) pre-composed with any
   `Θ ∈ Aut(𝔸²_K)` and post-composed with **any** `Ψ ∈ Cr₂(K)`.
-/

set_option autoImplicit false

namespace TruthMines.PlanarJacobianCremona

open MvPolynomial TruthMines.JacobianConjecture

/-! ### 1. Universal Two-Sided Cremona Master Jacobian Identity & Parity Exclusion -/

section UniversalTwoSidedCremonaMasterJacobian

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Quotient-rule chain rule when `F(Ax / D, Ay / D) = S / S_Q` is a rational function in `(γ, w)`. -/
theorem pderiv_of_aeval_div_eq_div {Ax Ay D F S S_Q : MvPolynomial (Fin 2) R}
    (hD : D ≠ 0) (hSQ : S_Q ≠ 0)
    (hFG : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S /
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S_Q)
    (j : Fin 2) :
    let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    let ev := MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    am (S_Q * pderiv j S - S * pderiv j S_Q) / (am S_Q) ^ 2 =
      ev (pderiv 0 F) * ((am D * am (pderiv j Ax) - am Ax * am (pderiv j D)) / (am D) ^ 2) +
      ev (pderiv 1 F) * ((am D * am (pderiv j Ay) - am Ay * am (pderiv j D)) / (am D) ^ 2) := by
  intro am ev
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  have hSQF : am S_Q ≠ 0 := fun h0 => hSQ (hinj (h0.trans (map_zero am).symm))
  obtain ⟨k, N, hev, hdj⟩ := exists_cleared_pderiv_aeval_div hD F
  have hNS_eq : N * S_Q = S * D ^ k := by
    apply hinj
    have hDk : (am D) ^ k ≠ 0 := pow_ne_zero k hDF
    have h1 : am S / am S_Q = am N / (am D) ^ k := hFG.symm.trans hev
    rw [div_eq_div_iff hSQF hDk] at h1
    rw [map_mul, map_mul, map_pow, ← h1]
  have hpderiv_NS := congrArg (pderiv j) hNS_eq
  rw [Derivation.leibniz, Derivation.leibniz, pderiv_pow_mvPoly D j k] at hpderiv_NS
  simp only [smul_eq_mul] at hpderiv_NS
  rw [← hdj j]
  dsimp only [am] at *
  have hDk1 : (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D) ^
      (k + 1) ≠ 0 := pow_ne_zero (k + 1) hDF
  have hSQ2 : (algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S_Q) ^
      2 ≠ 0 := pow_ne_zero 2 hSQF
  rw [div_eq_div_iff hSQ2 hDk1]
  have hpoly_rel : (S_Q * pderiv j S - S * pderiv j S_Q) * D ^ (k + 1) =
      (D * pderiv j N - (k : MvPolynomial (Fin 2) R) * N * pderiv j D) * S_Q ^ 2 := by
    cases k with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one] at hpderiv_NS ⊢
      have hNS0 : N * S_Q = S := by simpa using hNS_eq
      calc (S_Q * pderiv j S - S * pderiv j S_Q) * D
          = (S_Q * (pderiv j S * 1) - N * (S_Q * pderiv j S_Q)) * D := by rw [← hNS0]; ring
        _ = (S_Q * (N * pderiv j S_Q + S_Q * pderiv j N - S * 0) - N * (S_Q * pderiv j S_Q)) * D := by
            have h2 : pderiv j S * 1 = N * pderiv j S_Q + S_Q * pderiv j N - S * 0 := by
              linear_combination hpderiv_NS.symm
            rw [h2]
        _ = D * pderiv j N * S_Q ^ 2 := by ring
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hpderiv_NS ⊢
      have e1 : D ^ (m + 1 + 1) = D ^ m * D ^ 2 := by rw [← pow_add]
      have e2 : D ^ (m + 1) = D ^ m * D := pow_succ _ _
      rw [e1]
      rw [e2] at hNS_eq hpderiv_NS
      calc (S_Q * pderiv j S - S * pderiv j S_Q) * (D ^ m * D ^ 2)
          = S_Q * (D ^ m * D * pderiv j S) * D - (S * (D ^ m * D)) * pderiv j S_Q * D := by ring
        _ = S_Q * (N * pderiv j S_Q + S_Q * pderiv j N -
              S * ((m + 1 : MvPolynomial (Fin 2) R) * D ^ m * pderiv j D)) * D -
            (N * S_Q) * pderiv j S_Q * D := by
            have hsub1 : D ^ m * D * pderiv j S =
                N * pderiv j S_Q + S_Q * pderiv j N -
                  S * ((m + 1 : MvPolynomial (Fin 2) R) * D ^ m * pderiv j D) := by
              linear_combination hpderiv_NS.symm
            rw [hsub1, hNS_eq]
        _ = D * pderiv j N * S_Q ^ 2 -
            (m + 1 : MvPolynomial (Fin 2) R) * (S * (D ^ m * D)) * pderiv j D * S_Q := by ring
        _ = (D * pderiv j N - (m + 1 : MvPolynomial (Fin 2) R) * N * pderiv j D) * S_Q ^ 2 := by
            rw [← hNS_eq]; ring
  have ham_rel := congrArg (algebraMap (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))) hpoly_rel
  simpa only [map_mul, map_sub, map_pow, map_natCast] using ham_rel

/-- **Cleared Rational-Output Substitution `numJac` Chain Rule**:
if `F₁(Ax / D, Ay / D) = S₁ / S_Q` and `F₂(Ax / D, Ay / D) = S₂ / S_Q` (`D ≠ 0, S_Q ≠ 0`), then
`am (D³ · numJac(S_Q, S₁, S₂)) = ([F₁, F₂])(Ax / D, Ay / D) · am (S_Q³ · numJac(D, Ax, Ay))`. -/
theorem cleared_numJac_aeval_div_eq_div {Ax Ay D F₁ F₂ S₁ S₂ S_Q : MvPolynomial (Fin 2) R}
    (hD : D ≠ 0) (hSQ : S_Q ≠ 0)
    (hF₁ : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F₁ =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S₁ /
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S_Q)
    (hF₂ : MvPolynomial.aeval
      ![algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ax /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D,
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) Ay /
          algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) D] F₂ =
      algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S₂ /
        algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R)) S_Q) :
    let am := algebraMap (MvPolynomial (Fin 2) R) (FractionRing (MvPolynomial (Fin 2) R))
    am (D ^ 3 * numJac S_Q S₁ S₂) =
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
        am (S_Q ^ 3 * numJac D Ax Ay) := by
  intro am
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) R)
    (FractionRing (MvPolynomial (Fin 2) R))
  have hDF : am D ≠ 0 := fun h0 => hD (hinj (h0.trans (map_zero am).symm))
  have hSQF : am S_Q ≠ 0 := fun h0 => hSQ (hinj (h0.trans (map_zero am).symm))
  have hd10 := pderiv_of_aeval_div_eq_div hD hSQ hF₁ 0
  have hd11 := pderiv_of_aeval_div_eq_div hD hSQ hF₁ 1
  have hd20 := pderiv_of_aeval_div_eq_div hD hSQ hF₂ 0
  have hd21 := pderiv_of_aeval_div_eq_div hD hSQ hF₂ 1
  dsimp only at hd10 hd11 hd20 hd21
  have hdetD := congrArg am (numJac_eq_det D Ax Ay)
  have hdetSQ := congrArg am (numJac_eq_det S_Q S₁ S₂)
  simp only [map_mul, map_sub] at hdetD hdetSQ
  apply mul_left_cancel₀ (mul_ne_zero hDF hSQF)
  have hSQ4 : (am S_Q) ^ 4 ≠ 0 := pow_ne_zero 4 hSQF
  have hD4 : (am D) ^ 4 ≠ 0 := pow_ne_zero 4 hDF
  have hdet_div :
      (am (S_Q * pderiv 0 S₁ - S₁ * pderiv 0 S_Q) / (am S_Q) ^ 2) *
        (am (S_Q * pderiv 1 S₂ - S₂ * pderiv 1 S_Q) / (am S_Q) ^ 2) -
      (am (S_Q * pderiv 1 S₁ - S₁ * pderiv 1 S_Q) / (am S_Q) ^ 2) *
        (am (S_Q * pderiv 0 S₂ - S₂ * pderiv 0 S_Q) / (am S_Q) ^ 2) =
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
        ((am D * am (numJac D Ax Ay)) / (am D) ^ 4) := by
    rw [hd10, hd11, hd20, hd21]
    unfold jacobianBracket
    rw [map_sub, map_mul, map_mul, hdetD]
    have hpow22 : (am D) ^ 2 * (am D) ^ 2 = (am D) ^ 4 := by ring
    calc ((MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₁) *
            ((am D * am (pderiv 0 Ax) - am Ax * am (pderiv 0 D)) / (am D) ^ 2) +
          MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₁) *
            ((am D * am (pderiv 0 Ay) - am Ay * am (pderiv 0 D)) / (am D) ^ 2)) *
        (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₂) *
            ((am D * am (pderiv 1 Ax) - am Ax * am (pderiv 1 D)) / (am D) ^ 2) +
          MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₂) *
            ((am D * am (pderiv 1 Ay) - am Ay * am (pderiv 1 D)) / (am D) ^ 2)) -
        (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₁) *
            ((am D * am (pderiv 1 Ax) - am Ax * am (pderiv 1 D)) / (am D) ^ 2) +
          MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₁) *
            ((am D * am (pderiv 1 Ay) - am Ay * am (pderiv 1 D)) / (am D) ^ 2)) *
        (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₂) *
            ((am D * am (pderiv 0 Ax) - am Ax * am (pderiv 0 D)) / (am D) ^ 2) +
          MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₂) *
            ((am D * am (pderiv 0 Ay) - am Ay * am (pderiv 0 D)) / (am D) ^ 2)))
        = (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₁) *
            MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₂) -
          MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 1 F₁) *
            MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (pderiv 0 F₂)) *
          (((am D * am (pderiv 0 Ax) - am Ax * am (pderiv 0 D)) *
              (am D * am (pderiv 1 Ay) - am Ay * am (pderiv 1 D)) -
            (am D * am (pderiv 1 Ax) - am Ax * am (pderiv 1 D)) *
              (am D * am (pderiv 0 Ay) - am Ay * am (pderiv 0 D))) /
            ((am D) ^ 2 * (am D) ^ 2)) := by
          ring
      _ = _ := by rw [hpow22]
  have hlhs_simp :
      (am (S_Q * pderiv 0 S₁ - S₁ * pderiv 0 S_Q) / (am S_Q) ^ 2) *
        (am (S_Q * pderiv 1 S₂ - S₂ * pderiv 1 S_Q) / (am S_Q) ^ 2) -
      (am (S_Q * pderiv 1 S₁ - S₁ * pderiv 1 S_Q) / (am S_Q) ^ 2) *
        (am (S_Q * pderiv 0 S₂ - S₂ * pderiv 0 S_Q) / (am S_Q) ^ 2) =
      (am S_Q * am (numJac S_Q S₁ S₂)) / (am S_Q) ^ 4 := by
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div,
      show (am S_Q) ^ 2 * (am S_Q) ^ 2 = (am S_Q) ^ 4 by ring]
    congr 1
    simpa only [map_mul, map_sub] using hdetSQ.symm
  rw [hlhs_simp] at hdet_div
  have h1 := congrArg (fun z => z * ((am D) ^ 4 * (am S_Q) ^ 4)) hdet_div
  have hlhs2 : (am S_Q * am (numJac S_Q S₁ S₂)) / (am S_Q) ^ 4 * ((am D) ^ 4 * (am S_Q) ^ 4) =
      (am D * am S_Q) * am (D ^ 3 * numJac S_Q S₁ S₂) := by
    have : (am S_Q * am (numJac S_Q S₁ S₂)) / (am S_Q) ^ 4 * ((am D) ^ 4 * (am S_Q) ^ 4) =
        ((am S_Q * am (numJac S_Q S₁ S₂)) / (am S_Q) ^ 4 * (am S_Q) ^ 4) * (am D) ^ 4 := by ring
    rw [this, div_mul_cancel₀ _ hSQ4, map_mul, map_pow]
    ring
  have hrhs2 : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
      ((am D * am (numJac D Ax Ay)) / (am D) ^ 4) * ((am D) ^ 4 * (am S_Q) ^ 4) =
      (am D * am S_Q) * (MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
        am (S_Q ^ 3 * numJac D Ax Ay)) := by
    have : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
        ((am D * am (numJac D Ax Ay)) / (am D) ^ 4) * ((am D) ^ 4 * (am S_Q) ^ 4) =
        MvPolynomial.aeval ![am Ax / am D, am Ay / am D] (jacobianBracket F₁ F₂) *
          (((am D * am (numJac D Ax Ay)) / (am D) ^ 4) * (am D) ^ 4) * (am S_Q) ^ 4 := by ring
    rw [this, div_mul_cancel₀ _ hD4, map_mul, map_pow]
    ring
  rwa [hlhs2, hrhs2] at h1

omit [IsDomain R] in
/-- Polynomial pullback chain rule for `numJac`:
`numJac (Q(T₁, T₂)) (P₁(T₁, T₂)) (P₂(T₁, T₂)) = (numJac Q P₁ P₂)(T₁, T₂) * [T₁, T₂]`. -/
theorem numJac_aeval (T₁ T₂ Q P₁ P₂ : MvPolynomial (Fin 2) R) :
    numJac (MvPolynomial.aeval ![T₁, T₂] Q)
      (MvPolynomial.aeval ![T₁, T₂] P₁) (MvPolynomial.aeval ![T₁, T₂] P₂) =
    MvPolynomial.aeval ![T₁, T₂] (numJac Q P₁ P₂) * jacobianBracket T₁ T₂ := by
  unfold numJac
  rw [jacobianBracket_aeval, jacobianBracket_aeval, jacobianBracket_aeval]
  simp only [map_sub, map_mul]
  ring

/-- Non-vanishing of `numJac D Ax Ay` for **every** 2D Cremona transformation `φ ∈ Cr₂(K)` whose
inverse sends `(X 0, X 1) ↦ (Ax / D, Ay / D)`. -/
theorem numJac_ne_zero_of_cremona {K : Type*} [Field K]
    (φ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D) :
    numJac D Ax Ay ≠ 0 := by
  intro hJ0
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨a₀, b₀, hb₀_mem, h0_rep⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (φ (am (X 0)))
  obtain ⟨a₁, b₁, hb₁_mem, h1_rep⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (φ (am (X 1)))
  have hb₀ : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀_mem
  have hb₁ : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁_mem
  let E : MvPolynomial (Fin 2) K := b₀ * b₁
  have hE : E ≠ 0 := mul_ne_zero hb₀ hb₁
  let Bx : MvPolynomial (Fin 2) K := a₀ * b₁
  let By : MvPolynomial (Fin 2) K := a₁ * b₀
  have hEF : am E ≠ 0 := fun h0 => hE (hinj (h0.trans (map_zero am).symm))
  have hb₀F : am b₀ ≠ 0 := fun h0 => hb₀ (hinj (h0.trans (map_zero am).symm))
  have hb₁F : am b₁ ≠ 0 := fun h0 => hb₁ (hinj (h0.trans (map_zero am).symm))
  have hφ_X0 : φ (am (X 0)) = am Bx / am E := by
    rw [← h0_rep]; dsimp only [Bx, E]; rw [map_mul, map_mul, mul_div_mul_right _ _ hb₁F]
  have hφ_X1 : φ (am (X 1)) = am By / am E := by
    rw [← h1_rep]; dsimp only [By, E]
    rw [map_mul, map_mul, mul_comm (am b₀) (am b₁), mul_div_mul_right _ _ hb₀F]
  have hφ_symm_am : ∀ P : MvPolynomial (Fin 2) K,
      φ.symm (am P) = MvPolynomial.aeval ![am Ax / am D, am Ay / am D] P := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K)))
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hφ0
      · simpa [hom1, hom2, am] using hφ1
    exact fun P => congrArg (fun ψ => ψ P) heq
  obtain ⟨r, R_E, hev_E, _⟩ := exists_cleared_pderiv_aeval_div hD E
  have hRE_eq : φ.symm (am E) = am R_E / (am D) ^ r := (hφ_symm_am E).trans hev_E
  have hRE_ne : R_E ≠ 0 := by
    intro h0
    have hsymm0 : φ.symm (am E) = 0 := by rw [hRE_eq, h0, map_zero, zero_div]
    exact hEF (φ.symm.injective (hsymm0.trans (map_zero φ.symm).symm))
  have hDr : D ^ r ≠ 0 := pow_ne_zero r hD
  have hev_Bx : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] Bx =
      am (X 0 * R_E) / am (D ^ r) := by
    rw [← hφ_symm_am Bx]
    have h1 := congrArg φ.symm hφ_X0
    rw [AlgEquiv.symm_apply_apply, map_div₀] at h1
    have hsymmE_ne : φ.symm (am E) ≠ 0 :=
      fun h0 => hEF (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
    rw [eq_div_iff hsymmE_ne, hRE_eq] at h1
    rw [← h1, mul_div_assoc', ← map_mul, map_pow]
  have hev_By : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] By =
      am (X 1 * R_E) / am (D ^ r) := by
    rw [← hφ_symm_am By]
    have h1 := congrArg φ.symm hφ_X1
    rw [AlgEquiv.symm_apply_apply, map_div₀] at h1
    have hsymmE_ne : φ.symm (am E) ≠ 0 :=
      fun h0 => hEF (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
    rw [eq_div_iff hsymmE_ne, hRE_eq] at h1
    rw [← h1, mul_div_assoc', ← map_mul, map_pow]
  have hev_E' : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] E =
      am R_E / am (D ^ r) := by
    rwa [map_pow]
  have hJ_BxBy := cleared_numJac_aeval_div_eq_div hD hDr hev_Bx hev_By
  have hJ_EBx  := cleared_numJac_aeval_div_eq_div hD hDr hev_E' hev_Bx
  have hJ_EBy  := cleared_numJac_aeval_div_eq_div hD hDr hev_E' hev_By
  dsimp only at hJ_BxBy hJ_EBx hJ_EBy
  rw [hJ0, mul_zero, map_zero, mul_zero] at hJ_BxBy hJ_EBx hJ_EBy
  have h0_BxBy : numJac (D ^ r) (X 0 * R_E) (X 1 * R_E) = 0 := by
    have := hinj (hJ_BxBy.trans (map_zero am).symm)
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hD)
  have h0_EBx : numJac (D ^ r) R_E (X 0 * R_E) = 0 := by
    have := hinj (hJ_EBx.trans (map_zero am).symm)
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hD)
  have h0_EBy : numJac (D ^ r) R_E (X 1 * R_E) = 0 := by
    have := hinj (hJ_EBy.trans (map_zero am).symm)
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hD)
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have halg : R_E * numJac (D ^ r) (X 0 * R_E) (X 1 * R_E) -
      (X 0 * R_E) * numJac (D ^ r) R_E (X 1 * R_E) +
      (X 1 * R_E) * numJac (D ^ r) R_E (X 0 * R_E) =
      R_E ^ 3 * D ^ r := by
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, hp00, hp11, hp01, hp10, smul_eq_mul]
    ring
  rw [h0_BxBy, h0_EBx, h0_EBy, mul_zero, mul_zero, mul_zero, sub_zero, add_zero] at halg
  exact mul_ne_zero (pow_ne_zero 3 hRE_ne) hDr halg.symm

/-- **Universal Two-Sided Cremona Master Jacobian Identity**:
for **every** non-collinear curve `(p, q)`, **every** velocity `(u, v)`, **every** `φ, Ψ ∈ Cr₂(K)`
(**with zero center or fiberedness assumptions**), and **every** `F₁, F₂ ∈ K[x, y]` with
`[F₁, F₂] = C κ`, writing `φ⁻¹ = (Ax / D, Ay / D)` (`D ≠ 0`) and `Ψ = (P₁ / Q, P₂ / Q)` (`Q ≠ 0`)
yields the exact cleared polynomial identity in `K[γ, w]`:
`D³ · (numJac Q P₁ P₂)(T₁, T₂) · (γ (u v' - v u')(w)) = C κ · Q(T₁, T₂)³ · numJac(D, Ax, Ay)`. -/
theorem universal_twoSided_cremona_master_jacobian_identity
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D P₁ P₂ Q F₁ F₂ : MvPolynomial (Fin 2) K}
    (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hΨ0 : Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P₁ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    (hΨ1 : Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) P₂ /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Q)
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1)))))
    {κ : K} (hjb : jacobianBracket F₁ F₂ = MvPolynomial.C κ) :
    D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂) *
        (X 0 * Polynomial.aeval (X 1) (u * v.derivative - v * u.derivative)) =
      MvPolynomial.C κ * (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 *
        numJac D Ax Ay := by
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hφ_symm_am : ∀ P : MvPolynomial (Fin 2) K,
      φ.symm (am P) = MvPolynomial.aeval ![am Ax / am D, am Ay / am D] P := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K)))
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      MvPolynomial.aeval ![am Ax / am D, am Ay / am D]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hφ0
      · simpa [hom1, hom2, am] using hφ1
    exact fun P => congrArg (fun ψ => ψ P) heq
  let S₁ := MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₁
  let S₂ := MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] P₂
  let S_Q := MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q
  have hSQ : S_Q ≠ 0 :=
    fun h0 => hQ (aeval_sweep_injective hwr hpar hu (h0.trans (map_zero _).symm))
  have hev₁ : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] F₁ = am S₁ / am S_Q := by
    rw [← hφ_symm_am F₁, hF₁, AlgEquiv.symm_apply_apply, hΨ0, map_div₀,
      sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
  have hev₂ : MvPolynomial.aeval ![am Ax / am D, am Ay / am D] F₂ = am S₂ / am S_Q := by
    rw [← hφ_symm_am F₂, hF₂, AlgEquiv.symm_apply_apply, hΨ1, map_div₀,
      sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
  have hcl := cleared_numJac_aeval_div_eq_div hD hSQ hev₁ hev₂
  dsimp only at hcl
  rw [hjb, MvPolynomial.aeval_C] at hcl
  have hκ_am : algebraMap K (FractionRing (MvPolynomial (Fin 2) K)) κ =
      am (MvPolynomial.C κ) := rfl
  rw [hκ_am, ← map_mul] at hcl
  have hpoly := hinj hcl
  dsimp only [S₁, S₂, S_Q] at hpoly
  rw [numJac_aeval, jacobianBracket_sweep hpar] at hpoly
  linear_combination hpoly

/-- **Universal Two-Sided Arbitrary-Depth Cremona Jacobian Parity Exclusion**:
for **every** non-collinear curve `(p, q)` of **any** degree, **every** nonzero tangent-parallel
velocity `(u, v)`, **every** `φ ∈ Cr₂(K)` (**with zero center or fiberedness assumptions — covering
non-fibered transverse infinite-center Case B2 maps!**) whose inverse `(Ax / D, Ay / D)` has
**even** rational Jacobian order `(gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)`
along `{γ = 0}`, and **every** arbitrary-depth `Ψ ∈ Cr₂(K)`, `(F₁, F₂)` is **never** a planar
Keller pair. -/
theorem not_isPlanarKellerPair_of_even_jacobianValuation_arbitrary_twoSided_cremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D : MvPolynomial (Fin 2) K} (hD : D ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ax /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) Ay /
        algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) D)
    (heven_J : Even ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)))
    {F₁ F₂ : MvPolynomial (Fin 2) K}
    (hF₁ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₁ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) F₂ =
      φ (sweepFieldEmbedding hwr hpar hu
        (Ψ (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  obtain ⟨uK, huK⟩ := id hK
  let κ : K := uK
  have hκ_ne : κ ≠ 0 := Units.ne_zero uK
  obtain ⟨a₀, b₀, hb₀_mem, h0_rep⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (Ψ (am (X 0)))
  obtain ⟨a₁, b₁, hb₁_mem, h1_rep⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) K) (Ψ (am (X 1)))
  have hb₀ : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀_mem
  have hb₁ : b₁ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₁_mem
  let Q : MvPolynomial (Fin 2) K := b₀ * b₁
  have hQ : Q ≠ 0 := mul_ne_zero hb₀ hb₁
  let P₁ : MvPolynomial (Fin 2) K := a₀ * b₁
  let P₂ : MvPolynomial (Fin 2) K := a₁ * b₀
  have hb₀F : am b₀ ≠ 0 := fun h0 => hb₀ (hinj (h0.trans (map_zero am).symm))
  have hb₁F : am b₁ ≠ 0 := fun h0 => hb₁ (hinj (h0.trans (map_zero am).symm))
  have hΨ0 : Ψ (am (X 0)) = am P₁ / am Q := by
    rw [← h0_rep]; dsimp only [P₁, Q]; rw [map_mul, map_mul, mul_div_mul_right _ _ hb₁F]
  have hΨ1 : Ψ (am (X 1)) = am P₂ / am Q := by
    rw [← h1_rep]; dsimp only [P₂, Q]
    rw [map_mul, map_mul, mul_comm (am b₀) (am b₁), mul_div_mul_right _ _ hb₀F]
  have hmaster := universal_twoSided_cremona_master_jacobian_identity
    hwr hpar hu φ Ψ hD hQ hφ0 hφ1 hΨ0 hΨ1 hF₁ hF₂ huK
  have hJD_ne : numJac D Ax Ay ≠ 0 := numJac_ne_zero_of_cremona φ hD hφ0 hφ1
  have hSQ_ne : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q ≠ 0 :=
    fun h0 => hQ (aeval_sweep_injective hwr hpar hu (h0.trans (map_zero _).symm))
  have hCκ_ne : (MvPolynomial.C κ : MvPolynomial (Fin 2) K) ≠ 0 :=
    fun h0 => hκ_ne (by simpa using congrArg (fun R => R.coeff 0) h0)
  have hrhs_ne : MvPolynomial.C κ *
      (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 * numJac D Ax Ay ≠ 0 :=
    mul_ne_zero (mul_ne_zero hCκ_ne (pow_ne_zero 3 hSQ_ne)) hJD_ne
  have hlhs_ne : D ^ 3 * MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂) *
      (X 0 * Polynomial.aeval (X 1) (u * v.derivative - v * u.derivative)) ≠ 0 := by
    rw [hmaster]; exact hrhs_ne
  have hS_JP_ne : MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂) ≠ 0 :=
    fun h0 => hlhs_ne (by rw [h0, mul_zero, zero_mul])
  have hW_ne : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
      (u * v.derivative - v * u.derivative) ≠ 0 :=
    fun h0 => hlhs_ne (by rw [h0, mul_zero, mul_zero])
  -- Compare `gammaOrdPoly` of both sides of `hmaster`:
  have hord_eq := congrArg gammaOrdPoly hmaster
  have hD3_ne : D ^ 3 ≠ 0 := pow_ne_zero 3 hD
  have hSQ3_ne : (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3 ≠ 0 :=
    pow_ne_zero 3 hSQ_ne
  have hord_pow3 : ∀ A : MvPolynomial (Fin 2) K, A ≠ 0 → gammaOrdPoly (A ^ 3) = 3 * gammaOrdPoly A := by
    intro A hA
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two,
      gammaOrdPoly_mul (mul_ne_zero hA hA) hA, gammaOrdPoly_mul hA hA]
    omega
  rw [gammaOrdPoly_mul (mul_ne_zero hD3_ne hS_JP_ne) (mul_ne_zero (MvPolynomial.X_ne_zero 0) hW_ne),
    gammaOrdPoly_mul hD3_ne hS_JP_ne,
    gammaOrdPoly_mul (MvPolynomial.X_ne_zero 0) hW_ne,
    gammaOrdPoly_X_zero, hord_pow3 D hD,
    gammaOrdPoly_mul (mul_ne_zero hCκ_ne hSQ3_ne) hJD_ne,
    gammaOrdPoly_mul hCκ_ne hSQ3_ne, hord_pow3 _ hSQ_ne] at hord_eq
  have hord_W : gammaOrdPoly (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K)
      (u * v.derivative - v * u.derivative)) = 0 := by
    unfold gammaOrdPoly
    rw [bivToPolyPoly_aeval_X_one, Polynomial.natTrailingDegree_C]
  have hord_Cκ : gammaOrdPoly (MvPolynomial.C κ : MvPolynomial (Fin 2) K) = 0 := by
    have hC : (MvPolynomial.C κ : MvPolynomial (Fin 2) K) =
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) K) (Polynomial.C κ) := by
      simp [MvPolynomial.algebraMap_eq]
    unfold gammaOrdPoly
    rw [hC, bivToPolyPoly_aeval_X_one, Polynomial.natTrailingDegree_C]
  rw [hord_W, hord_Cκ] at hord_eq
  -- And `am (aeval ![T₁, T₂] (numJac Q P₁ P₂)) / am ((aeval ![T₁, T₂] Q) ^ 3)` lies in `tangentSweepSubfield`!
  let z_Ψ : FractionRing (MvPolynomial (Fin 2) K) :=
    am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂)) /
      am ((MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3)
  have hz_mem : z_Ψ ∈ tangentSweepSubfield p q u v := by
    refine div_mem (Subfield.subset_closure ⟨numJac Q P₁ P₂, rfl⟩) ?_
    rw [← map_pow]
    exact Subfield.subset_closure ⟨Q ^ 3, rfl⟩
  have hSQ3_F : am ((MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] Q) ^ 3) ≠ 0 :=
    fun h0 => hSQ3_ne (hinj (h0.trans (map_zero am).symm))
  have hSJP_F : am (MvPolynomial.aeval ![sweepT₁ p u, sweepT₂ q v] (numJac Q P₁ P₂)) ≠ 0 :=
    fun h0 => hS_JP_ne (hinj (h0.trans (map_zero am).symm))
  have hz_ne : z_Ψ ≠ 0 := div_ne_zero hSJP_F hSQ3_F
  have heven_Ψ := even_gammaValuation_of_mem_sweepSubfield hwr hpar hu hz_mem hz_ne
  rw [gammaValuation_eq_sub hS_JP_ne hSQ3_ne rfl, hord_pow3 _ hSQ_ne] at heven_Ψ
  rcases heven_Ψ with ⟨m₁, hm₁⟩
  rcases heven_J with ⟨m₂, hm₂⟩
  omega

/-- Affine shear `(x, y) ↦ (x, y - x - 1)` in `Aut(𝔸²_K)`, whose inverse sends
`(γ, w) ↦ (γ, w + γ + 1)`. -/
noncomputable def transverseRulingAffineShearAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0, X 1 - X 0 - 1])
    (MvPolynomial.aeval ![X 0, X 1 + X 0 + 1])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp
      · simp; ring)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp
      · simp; ring)

/-- **Explicit Non-Fibered Transverse Infinite-Center Case B2 Witness**:
`φ ∈ Cr₂(K)` whose inverse sends `(x, y) ↦ ((w + γ + 1) / γ, γ² / (w + γ + 1)³)`:
- **Case B2 infinite center**: `ν_φ(x) = -1 < 0`;
- **Non-fibered transverse denominator**: common denominator `D = γ · (w + γ + 1)³` contains the
  transverse line `w + γ + 1 = 0` (`= T₁(γ, w)` for `(p, q) = (w + 1, (w + 1)³)`);
- **Even rational Jacobian order**: `(gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * gammaOrdPoly D = 0`,
  confirming non-vacuity of the genuinely non-fibered transverse Case B2 regime resolved by
  `not_isPlanarKellerPair_of_even_jacobianValuation_arbitrary_twoSided_cremona`. -/
noncomputable def nonFiberedTransverseB2Cremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  (cremonaOfPolyAut (transverseRulingAffineShearAut K)).trans
    (laurentMonomialCremona K (-1) 1 2 (-3) (Or.inl (by norm_num))).symm

theorem nonFiberedTransverseB2Cremona_witness {K : Type*} [Field K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := nonFiberedTransverseB2Cremona K
    let L : MvPolynomial (Fin 2) K := X 1 + X 0 + 1
    let D : MvPolynomial (Fin 2) K := X 0 * L ^ 3
    let Ax : MvPolynomial (Fin 2) K := L ^ 4
    let Ay : MvPolynomial (Fin 2) K := (X 0) ^ 3
    D ≠ 0 ∧
      φ.symm (am (X 0)) = am Ax / am D ∧
      φ.symm (am (X 1)) = am Ay / am D ∧
      transportedValuation φ (am (X 0)) = -1 ∧
      Even ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) := by
  intro am φ L D Ax Ay
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hL_ev : evalGammaZero L ≠ 0 := by
    dsimp only [L]
    have h : evalGammaZero (X 1 + X 0 + 1 : MvPolynomial (Fin 2) K) = Polynomial.X + 1 := by
      simp [evalGammaZero]
    rw [h]
    intro h0
    have := congrArg (fun P => P.coeff 0) h0
    simp at this
  obtain ⟨hL_ne, hL_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hL_ev
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hD_ne : D ≠ 0 := mul_ne_zero hX0_ne (pow_ne_zero 3 hL_ne)
  have hxF_ne : am (X 0) ≠ 0 := fun h0 => hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hLF_ne : am L ≠ 0 := fun h0 => hL_ne (hinj (h0.trans (map_zero am).symm))
  let SH := transverseRulingAffineShearAut K
  let LM := laurentMonomialCremona K (-1) 1 2 (-3) (Or.inl (by norm_num))
  have hSH_symm : ∀ P : MvPolynomial (Fin 2) K,
      (cremonaOfPolyAut SH).symm (am P) = am (SH.symm P) := by
    intro P
    apply (cremonaOfPolyAut SH).injective
    rw [AlgEquiv.apply_symm_apply, cremonaOfPolyAut_algebraMap, AlgEquiv.apply_symm_apply]
  have hSH0 : (cremonaOfPolyAut SH).symm (am (X 0)) = am (X 0) := by
    rw [hSH_symm]; dsimp only [SH, transverseRulingAffineShearAut]; simp
  have hSH1 : (cremonaOfPolyAut SH).symm (am (X 1)) = am L := by
    rw [hSH_symm]; dsimp only [SH, transverseRulingAffineShearAut, L]; simp
  have hsymm0 : φ.symm (am (X 0)) = am Ax / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 0))) = _
    rw [laurentMonomialCremona_X_zero]
    rw [zpow_neg_one, zpow_one, map_mul, map_inv₀, hSH0, hSH1]
    dsimp only [Ax, D]
    rw [map_mul, map_pow, map_pow]
    have hDF : am (X 0) * (am L) ^ 3 ≠ 0 := mul_ne_zero hxF_ne (pow_ne_zero 3 hLF_ne)
    rw [eq_div_iff hDF]
    calc (am (X 0))⁻¹ * am L * (am (X 0) * am L ^ 3)
        = ((am (X 0))⁻¹ * am (X 0)) * (am L * am L ^ 3) := by ring
      _ = 1 * am L ^ 4 := by rw [inv_mul_cancel₀ hxF_ne]; ring
      _ = am L ^ 4 := one_mul _
  have hsymm1 : φ.symm (am (X 1)) = am Ay / am D := by
    change (cremonaOfPolyAut SH).symm (LM (am (X 1))) = _
    rw [laurentMonomialCremona_X_one]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      map_mul, map_pow, map_inv₀, map_pow, hSH0, hSH1]
    dsimp only [Ay, D]
    rw [map_mul, map_pow, map_pow]
    have hDF : am (X 0) * (am L) ^ 3 ≠ 0 := mul_ne_zero hxF_ne (pow_ne_zero 3 hLF_ne)
    have hL3F : (am L) ^ 3 ≠ 0 := pow_ne_zero 3 hLF_ne
    rw [eq_div_iff hDF]
    calc am (X 0) ^ 2 * ((am L) ^ 3)⁻¹ * (am (X 0) * am L ^ 3)
        = am (X 0) ^ 3 * (((am L) ^ 3)⁻¹ * (am L) ^ 3) := by ring
      _ = am (X 0) ^ 3 * 1 := by rw [inv_mul_cancel₀ hL3F]
      _ = am (X 0) ^ 3 := mul_one _
  have hord_Lpow : ∀ n : ℕ, gammaOrdPoly (L ^ n) = 0 := by
    intro n
    induction n with
    | zero =>
      unfold gammaOrdPoly; rw [pow_zero, map_one, Polynomial.natTrailingDegree_one]
    | succ m ih =>
      rw [pow_succ, gammaOrdPoly_mul (pow_ne_zero m hL_ne) hL_ne, ih, hL_ord]
  have hord_Xpow : ∀ n : ℕ, gammaOrdPoly ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ n) = n := by
    intro n
    induction n with
    | zero =>
      unfold gammaOrdPoly; rw [pow_zero, map_one, Polynomial.natTrailingDegree_one]
    | succ m ih =>
      rw [pow_succ, gammaOrdPoly_mul (pow_ne_zero m hX0_ne) hX0_ne, ih, gammaOrdPoly_X_zero]
  have hord_D : gammaOrdPoly D = 1 := by
    dsimp only [D]
    rw [gammaOrdPoly_mul hX0_ne (pow_ne_zero 3 hL_ne), gammaOrdPoly_X_zero, hord_Lpow 3]
  have hv0 : transportedValuation φ (am (X 0)) = -1 := by
    unfold transportedValuation
    rw [gammaValuation_eq_sub (pow_ne_zero 4 hL_ne) hD_ne hsymm0, hord_Lpow 4, hord_D]
    norm_num
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hpL0 : pderiv (0 : Fin 2) L = 1 := by
    dsimp only [L]
    rw [map_add, map_add, Derivation.map_one_eq_zero, hp01, hp00]
    ring
  have hpL1 : pderiv (1 : Fin 2) L = 1 := by
    dsimp only [L]
    rw [map_add, map_add, Derivation.map_one_eq_zero, hp11, hp10]
    ring
  have hJ_eq : numJac D Ax Ay = (X 0) ^ 3 * L ^ 6 := by
    dsimp only [D, Ax, Ay]
    unfold numJac jacobianBracket
    simp only [Derivation.leibniz, pderiv_pow_mvPoly, hp00, hp10, hpL0, hpL1, smul_eq_mul]
    ring
  have hord_J : gammaOrdPoly (numJac D Ax Ay) = 3 := by
    rw [hJ_eq, gammaOrdPoly_mul (pow_ne_zero 3 hX0_ne) (pow_ne_zero 6 hL_ne),
      hord_Xpow 3, hord_Lpow 6]
  refine ⟨hD_ne, hsymm0, hsymm1, hv0, ?_⟩
  rw [hord_J, hord_D]
  exact ⟨0, by norm_num⟩

end UniversalTwoSidedCremonaMasterJacobian


/-! ### 2. Bi-Fibered / Grid-Supported Divisor Classification Over `IsAlgClosed` -/

section BiFiberedDivisorClassification

theorem bivToPolyPoly_aeval_X_zero {L : Type*} [Field L] (h : Polynomial L) :
    bivToPolyPoly L (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) h) =
      h.map Polynomial.C := by
  induction h using Polynomial.induction_on' with
  | add h₁ h₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, bivToPolyPoly_X_zero,
      MvPolynomial.algebraMap_eq, Polynomial.map_monomial]
    have hC : bivToPolyPoly L (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
      rw [show (MvPolynomial.C c : MvPolynomial (Fin 2) L) =
        Polynomial.aeval (X (1 : Fin 2)) (Polynomial.C c) by simp [MvPolynomial.algebraMap_eq],
        bivToPolyPoly_aeval_X_one]
    rw [hC, Polynomial.C_mul_X_pow_eq_monomial]

theorem coeff_bivToPolyPoly_biFibered {L : Type*} [Field L]
    (h₁ h₂ : Polynomial L) (k : ℕ) :
    (bivToPolyPoly L (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) h₁ *
      Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) h₂)).coeff k =
      Polynomial.C (h₁.coeff k) * h₂ := by
  rw [map_mul, bivToPolyPoly_aeval_X_zero, bivToPolyPoly_aeval_X_one,
    mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm]

theorem aeval_X_zero_injective {L : Type*} [Field L] :
    Function.Injective
      (Polynomial.aeval (R := L) (X (0 : Fin 2) : MvPolynomial (Fin 2) L)) := by
  intro f g hfg
  ext k
  have h1 := congrArg (fun P => ((bivToPolyPoly L P).coeff k).coeff 0) hfg
  simpa only [bivToPolyPoly_aeval_X_zero, Polynomial.coeff_map, Polynomial.coeff_C_zero] using h1

/-- Over an algebraically closed field `L`, every divisor `S ∈ MvPolynomial (Fin 2) L` of a
bi-fibered product `f₁(X 0) * f₂(X 1)` (`f₁ ≠ 0, f₂ ≠ 0`) is itself a bi-fibered product
`h₁(X 0) * h₂(X 1)` with `h₁ ≠ 0` and `h₂ ≠ 0`. -/
theorem exists_eq_aeval_X0_mul_aeval_X1_of_dvd_biFibered
    {L : Type*} [Field L] [IsAlgClosed L]
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    {S : MvPolynomial (Fin 2) L}
    (hdvd : S ∣ Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) :
    ∃ h₁ h₂ : Polynomial L, h₁ ≠ 0 ∧ h₂ ≠ 0 ∧
      S = Polynomial.aeval (X (0 : Fin 2)) h₁ * Polynomial.aeval (X (1 : Fin 2)) h₂ := by
  have hrec : ∀ (n : ℕ), ∀ (g₁ g₂ : Polynomial L) (T : MvPolynomial (Fin 2) L),
      g₁.natDegree + g₂.natDegree = n → g₁ ≠ 0 → g₂ ≠ 0 →
      T ∣ Polynomial.aeval (X (0 : Fin 2)) g₁ * Polynomial.aeval (X (1 : Fin 2)) g₂ →
      ∃ h₁ h₂ : Polynomial L, h₁ ≠ 0 ∧ h₂ ≠ 0 ∧
        T = Polynomial.aeval (X (0 : Fin 2)) h₁ * Polynomial.aeval (X (1 : Fin 2)) h₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro g₁ g₂ T hdeg hg₁ hg₂ hTdvd
      by_cases hd₁ : 0 < g₁.natDegree
      · have hdeg₁ : g₁.degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree hg₁]
          exact_mod_cast (show g₁.natDegree ≠ 0 by omega)
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root g₁ hdeg₁
        obtain ⟨g₁', hg₁'⟩ := Polynomial.dvd_iff_isRoot.mpr hβ
        have hg₁'_ne : g₁' ≠ 0 := fun h0 => hg₁ (by rw [hg₁', h0, mul_zero])
        have hXβ_ne : (Polynomial.X - Polynomial.C β : Polynomial L) ≠ 0 :=
          Polynomial.X_sub_C_ne_zero β
        have hnd₁ : g₁.natDegree = 1 + g₁'.natDegree := by
          rw [hg₁', Polynomial.natDegree_mul hXβ_ne hg₁'_ne, Polynomial.natDegree_X_sub_C]
        let π : MvPolynomial (Fin 2) L := X 0 - MvPolynomial.C β
        have hπ_irr : Irreducible π := by
          have heq : π = MvPolynomial.C 1 * X (0 : Fin 2) + MvPolynomial.C 0 * X (1 : Fin 2) +
              MvPolynomial.C (-β) := by
            dsimp only [π]; simp [sub_eq_add_neg]
          rw [heq]
          exact irreducible_linear_mvPoly (Or.inl one_ne_zero)
        have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
        have hprod_eq : Polynomial.aeval (X (0 : Fin 2)) g₁ *
            Polynomial.aeval (X (1 : Fin 2)) g₂ =
            π * (Polynomial.aeval (X (0 : Fin 2)) g₁' *
              Polynomial.aeval (X (1 : Fin 2)) g₂) := by
          rw [hg₁', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            MvPolynomial.algebraMap_eq, mul_assoc]
        rw [hprod_eq] at hTdvd
        by_cases hπT : π ∣ T
        · rcases hπT with ⟨T', rfl⟩
          have hT' : T' ∣ Polynomial.aeval (X (0 : Fin 2)) g₁' *
              Polynomial.aeval (X (1 : Fin 2)) g₂ :=
            (mul_dvd_mul_iff_left hπ_ne).mp hTdvd
          obtain ⟨h₁', h₂, hh₁', hh₂, hT'_eq⟩ :=
            ih (g₁'.natDegree + g₂.natDegree) (by omega) g₁' g₂ T' rfl hg₁'_ne hg₂ hT'
          refine ⟨(Polynomial.X - Polynomial.C β) * h₁', h₂,
            mul_ne_zero hXβ_ne hh₁', hh₂, ?_⟩
          rw [hT'_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
            MvPolynomial.algebraMap_eq, mul_assoc]
        · have hRel : IsRelPrime T π := by
            intro d hdT hdπ
            rcases hdπ with ⟨c, hc⟩
            rcases hπ_irr.isUnit_or_isUnit hc with hdu | hcu
            · exact hdu
            · rcases hcu with ⟨u, rfl⟩
              exact absurd (dvd_trans ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩ hdT) hπT
          have hTdvd' : T ∣ (Polynomial.aeval (X (0 : Fin 2)) g₁' *
              Polynomial.aeval (X (1 : Fin 2)) g₂) * π := by
            rwa [mul_comm] at hTdvd
          exact ih (g₁'.natDegree + g₂.natDegree) (by omega) g₁' g₂ T rfl hg₁'_ne hg₂
            (hRel.dvd_of_dvd_mul_right hTdvd')
      · by_cases hd₂ : 0 < g₂.natDegree
        · have hdeg₂ : g₂.degree ≠ 0 := by
            rw [Polynomial.degree_eq_natDegree hg₂]
            exact_mod_cast (show g₂.natDegree ≠ 0 by omega)
          obtain ⟨α, hα⟩ := IsAlgClosed.exists_root g₂ hdeg₂
          obtain ⟨g₂', hg₂'⟩ := Polynomial.dvd_iff_isRoot.mpr hα
          have hg₂'_ne : g₂' ≠ 0 := fun h0 => hg₂ (by rw [hg₂', h0, mul_zero])
          have hXα_ne : (Polynomial.X - Polynomial.C α : Polynomial L) ≠ 0 :=
            Polynomial.X_sub_C_ne_zero α
          have hnd₂ : g₂.natDegree = 1 + g₂'.natDegree := by
            rw [hg₂', Polynomial.natDegree_mul hXα_ne hg₂'_ne, Polynomial.natDegree_X_sub_C]
          let π : MvPolynomial (Fin 2) L := X 1 - MvPolynomial.C α
          have hπ_irr : Irreducible π := by
            have heq : π = MvPolynomial.C 0 * X (0 : Fin 2) + MvPolynomial.C 1 * X (1 : Fin 2) +
                MvPolynomial.C (-α) := by
              dsimp only [π]; simp [sub_eq_add_neg]
            rw [heq]
            exact irreducible_linear_mvPoly (Or.inr one_ne_zero)
          have hπ_ne : π ≠ 0 := hπ_irr.ne_zero
          have hprod_eq : Polynomial.aeval (X (0 : Fin 2)) g₁ *
              Polynomial.aeval (X (1 : Fin 2)) g₂ =
              π * (Polynomial.aeval (X (0 : Fin 2)) g₁ *
                Polynomial.aeval (X (1 : Fin 2)) g₂') := by
            rw [hg₂', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
              MvPolynomial.algebraMap_eq]
            ring
          rw [hprod_eq] at hTdvd
          by_cases hπT : π ∣ T
          · rcases hπT with ⟨T', rfl⟩
            have hT' : T' ∣ Polynomial.aeval (X (0 : Fin 2)) g₁ *
                Polynomial.aeval (X (1 : Fin 2)) g₂' :=
              (mul_dvd_mul_iff_left hπ_ne).mp hTdvd
            obtain ⟨h₁, h₂', hh₁, hh₂', hT'_eq⟩ :=
              ih (g₁.natDegree + g₂'.natDegree) (by omega) g₁ g₂' T' rfl hg₁ hg₂'_ne hT'
            refine ⟨h₁, (Polynomial.X - Polynomial.C α) * h₂',
              hh₁, mul_ne_zero hXα_ne hh₂', ?_⟩
            rw [hT'_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
              MvPolynomial.algebraMap_eq]
            ring
          · have hRel : IsRelPrime T π := by
              intro d hdT hdπ
              rcases hdπ with ⟨c, hc⟩
              rcases hπ_irr.isUnit_or_isUnit hc with hdu | hcu
              · exact hdu
              · rcases hcu with ⟨u, rfl⟩
                exact absurd (dvd_trans ⟨↑u⁻¹, by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩ hdT) hπT
            have hTdvd' : T ∣ (Polynomial.aeval (X (0 : Fin 2)) g₁ *
                Polynomial.aeval (X (1 : Fin 2)) g₂') * π := by
              rwa [mul_comm] at hTdvd
            exact ih (g₁.natDegree + g₂'.natDegree) (by omega) g₁ g₂' T rfl hg₁ hg₂'_ne
              (hRel.dvd_of_dvd_mul_right hTdvd')
        · have hg₁0 : g₁.natDegree = 0 := by omega
          have hg₂0 : g₂.natDegree = 0 := by omega
          have hg₁C : g₁ = Polynomial.C (g₁.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg₁0
          have hg₂C : g₂ = Polynomial.C (g₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg₂0
          have hc₁ : g₁.coeff 0 ≠ 0 := fun h0 => hg₁ (by rw [hg₁C, h0, Polynomial.C_0])
          have hc₂ : g₂.coeff 0 ≠ 0 := fun h0 => hg₂ (by rw [hg₂C, h0, Polynomial.C_0])
          have hprodC : Polynomial.aeval (X (0 : Fin 2)) g₁ *
              Polynomial.aeval (X (1 : Fin 2)) g₂ =
              MvPolynomial.C (g₁.coeff 0 * g₂.coeff 0) := by
            conv_lhs => rw [hg₁C, hg₂C]
            rw [Polynomial.aeval_C, Polynomial.aeval_C,
              MvPolynomial.algebraMap_eq, ← MvPolynomial.C_mul]
          rw [hprodC] at hTdvd
          have hu_prod : IsUnit (MvPolynomial.C (g₁.coeff 0 * g₂.coeff 0) : MvPolynomial (Fin 2) L) :=
            (IsUnit.mk0 (g₁.coeff 0 * g₂.coeff 0) (mul_ne_zero hc₁ hc₂)).map MvPolynomial.C
          obtain ⟨ct, hct_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly (isUnit_of_dvd_unit hTdvd hu_prod)
          refine ⟨Polynomial.C ct, 1, Polynomial.C_ne_zero.mpr hct_ne, one_ne_zero, ?_⟩
          simp [MvPolynomial.algebraMap_eq]
  exact hrec (f₁.natDegree + f₂.natDegree) f₁ f₂ S rfl hf₁ hf₂ hdvd

/-- For an irreducible `Q₀ ∈ MvPolynomial (Fin 2) L` whose primitive-sweep pullback divides a
bi-fibered product `f₁(X 0) * f₂(X 1)`, the `X 1`-factor is forced to be constant:
`Q₀(sweepT₁ p u₀, sweepT₂ q v₀) = h₁(X 0)` for a nonzero univariate polynomial `h₁ ∈ L[t]`. -/
theorem aeval_primitive_eq_aeval_X0_of_irreducible_dvd_biFibered
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀)
    (hbez : au * u₀ + bv * v₀ = 1)
    {Q₀ : MvPolynomial (Fin 2) L} (hQ₀ : Irreducible Q₀)
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
      Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) :
    ∃ h₁ : Polynomial L, h₁ ≠ 0 ∧
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ =
        Polynomial.aeval (X (0 : Fin 2)) h₁ := by
  obtain ⟨h₁, h₂, hh₁, hh₂, hQ_eq⟩ :=
    exists_eq_aeval_X0_mul_aeval_X1_of_dvd_biFibered hf₁ hf₂ hdvd
  by_cases hd₂ : 0 < h₂.natDegree
  · exfalso
    have hdeg₂ : h₂.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hh₂]
      exact_mod_cast (show h₂.natDegree ≠ 0 by omega)
    obtain ⟨w₀, hw₀⟩ := IsAlgClosed.exists_root h₂ hdeg₂
    let v_w : L := Polynomial.eval w₀ v₀
    let u_w : L := Polynomial.eval w₀ u₀
    let p_w : L := Polynomial.eval w₀ p
    let q_w : L := Polynomial.eval w₀ q
    have hbez_ev : Polynomial.eval w₀ au * u_w + Polynomial.eval w₀ bv * v_w = 1 := by
      have := congrArg (Polynomial.eval w₀) hbez
      simpa only [u_w, v_w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] using this
    have hvu_ne : v_w ≠ 0 ∨ -u_w ≠ 0 := by
      by_contra hboth
      rcases not_or.mp hboth with ⟨hv0, hnu0⟩
      have hu0 : u_w = 0 := neg_eq_zero.mp (not_not.mp hnu0)
      rw [not_not.mp hv0, hu0, mul_zero, mul_zero, add_zero] at hbez_ev
      exact zero_ne_one hbez_ev
    let L₀ : MvPolynomial (Fin 2) L :=
      MvPolynomial.C v_w * X (0 : Fin 2) + MvPolynomial.C (-u_w) * X (1 : Fin 2) +
        MvPolynomial.C (u_w * q_w - v_w * p_w)
    have hL₀_irr : Irreducible L₀ := irreducible_linear_mvPoly hvu_ne
    have hzero_imp : ∀ α β : L, MvPolynomial.aeval ![α, β] L₀ = 0 →
        MvPolynomial.aeval ![α, β] Q₀ = 0 := by
      intro α β hL_ab
      have hrel_ab : v_w * (α - p_w) = u_w * (β - q_w) := by
        dsimp only [L₀] at hL_ab
        simp only [map_add, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
          at hL_ab
        linear_combination hL_ab
      let γ₀ : L := Polynomial.eval w₀ au * (α - p_w) + Polynomial.eval w₀ bv * (β - q_w)
      have hα_eq : p_w + γ₀ * u_w = α := by
        dsimp only [γ₀]
        linear_combination (α - p_w) * hbez_ev - Polynomial.eval w₀ bv * hrel_ab
      have hβ_eq : q_w + γ₀ * v_w = β := by
        dsimp only [γ₀]
        linear_combination (β - q_w) * hbez_ev + Polynomial.eval w₀ au * hrel_ab
      have hX1_ev : ∀ r : Polynomial L,
          MvPolynomial.aeval ![γ₀, w₀]
              (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) r) =
            Polynomial.eval w₀ r := by
        intro r
        let hom_r : Polynomial L →ₐ[L] L :=
          (MvPolynomial.aeval (R := L) ![γ₀, w₀]).comp
            (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L))
        have hr_eq : hom_r = Polynomial.aeval w₀ := by
          apply Polynomial.algHom_ext; simp [hom_r]
        exact congrArg (fun ψ => ψ r) hr_eq
      have hX0_ev : ∀ r : Polynomial L,
          MvPolynomial.aeval ![γ₀, w₀]
              (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) r) =
            Polynomial.eval γ₀ r := by
        intro r
        let hom_r : Polynomial L →ₐ[L] L :=
          (MvPolynomial.aeval (R := L) ![γ₀, w₀]).comp
            (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L))
        have hr_eq : hom_r = Polynomial.aeval γ₀ := by
          apply Polynomial.algHom_ext; simp [hom_r]
        exact congrArg (fun ψ => ψ r) hr_eq
      have haev_comp :
          MvPolynomial.aeval ![γ₀, w₀]
              (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
            MvPolynomial.aeval ![α, β] Q₀ := by
        let hom1 : MvPolynomial (Fin 2) L →ₐ[L] L :=
          (MvPolynomial.aeval ![γ₀, w₀]).comp (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀])
        have heq_hom : hom1 = MvPolynomial.aeval ![α, β] := by
          apply MvPolynomial.algHom_ext; intro i
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
          · simp only [hom1, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
              sweepT₁, map_add, map_mul, hX1_ev]
            exact hα_eq
          · simp only [hom1, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_one,
              Matrix.cons_val_zero, sweepT₂, map_add, map_mul, hX1_ev]
            exact hβ_eq
        exact congrArg (fun ψ => ψ Q₀) heq_hom
      rw [← haev_comp, hQ_eq, map_mul, hX0_ev, hX1_ev]
      have hw₀0 : Polynomial.eval w₀ h₂ = 0 := hw₀
      rw [hw₀0, mul_zero]
    have hnot_rel := not_isRelPrime_of_forall_aeval_eq_zero hL₀_irr.not_isUnit hzero_imp
    have hL_dvd_Q : L₀ ∣ Q₀ := by
      by_contra hndvd
      apply hnot_rel
      intro d hdL hdQ
      rcases hdL with ⟨q_d, hqd⟩
      rcases hL₀_irr.isUnit_or_isUnit hqd with hud | huq
      · exact hud
      · rcases huq with ⟨u, rfl⟩
        have hLd : L₀ ∣ d := ⟨↑u⁻¹, by rw [hqd, mul_assoc, Units.mul_inv, mul_one]⟩
        exact absurd (dvd_trans hLd hdQ) hndvd
    rcases hL_dvd_Q with ⟨U_q, hUq⟩
    have hUq_unit : IsUnit U_q :=
      (hQ₀.isUnit_or_isUnit hUq).resolve_left hL₀_irr.not_isUnit
    obtain ⟨c_Q, hcQ_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly hUq_unit
    let a : L := c_Q * v_w
    let b : L := -(c_Q * u_w)
    let c : L := c_Q * (u_w * q_w - v_w * p_w)
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      rcases hvu_ne with hv_ne | hu_ne
      · exact Or.inl (mul_ne_zero hcQ_ne hv_ne)
      · refine Or.inr (fun hb0 => ?_)
        have hu0 : u_w = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hb0)).resolve_left hcQ_ne
        exact hu_ne (by simp [hu0])
    have hQ₀_lin : Q₀ = MvPolynomial.C a * X (0 : Fin 2) + MvPolynomial.C b * X (1 : Fin 2) +
        MvPolynomial.C c := by
      rw [hUq]
      dsimp only [L₀, a, b, c]
      simp only [MvPolynomial.C_mul, MvPolynomial.C_neg, MvPolynomial.C_sub]
      ring
    let A_coeff : Polynomial L := Polynomial.C a * p + Polynomial.C b * q + Polynomial.C c
    let B_coeff : Polynomial L := Polynomial.C a * u₀ + Polynomial.C b * v₀
    have he_Q₀ : bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀) =
        Polynomial.C A_coeff + Polynomial.X * Polynomial.C B_coeff := by
      rw [hQ₀_lin]
      simp only [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        bivToPolyPoly_sweepT₁, bivToPolyPoly_sweepT₂]
      have hCa : bivToPolyPoly L (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
        rw [show (MvPolynomial.C a : MvPolynomial (Fin 2) L) =
          Polynomial.aeval (X 1) (Polynomial.C a) by simp [MvPolynomial.algebraMap_eq],
          bivToPolyPoly_aeval_X_one]
      have hCb : bivToPolyPoly L (MvPolynomial.C b) = Polynomial.C (Polynomial.C b) := by
        rw [show (MvPolynomial.C b : MvPolynomial (Fin 2) L) =
          Polynomial.aeval (X 1) (Polynomial.C b) by simp [MvPolynomial.algebraMap_eq],
          bivToPolyPoly_aeval_X_one]
      have hCc : bivToPolyPoly L (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
        rw [show (MvPolynomial.C c : MvPolynomial (Fin 2) L) =
          Polynomial.aeval (X 1) (Polynomial.C c) by simp [MvPolynomial.algebraMap_eq],
          bivToPolyPoly_aeval_X_one]
      rw [hCa, hCb, hCc]
      dsimp only [A_coeff, B_coeff]
      simp only [map_add, map_mul]
      ring
    have he_rhs := congrArg (bivToPolyPoly L) hQ_eq
    rw [he_Q₀] at he_rhs
    have hA_eq : A_coeff = Polynomial.C (h₁.coeff 0) * h₂ := by
      have h0 := congrArg (fun P => P.coeff 0) he_rhs
      rw [coeff_bivToPolyPoly_biFibered] at h0
      simpa using h0
    have hB_eq : B_coeff = Polynomial.C (h₁.coeff 1) * h₂ := by
      have h1 := congrArg (fun P => P.coeff 1) he_rhs
      rw [coeff_bivToPolyPoly_biFibered] at h1
      simpa using h1
    let g₀ : Polynomial L := au * p.derivative + bv * q.derivative
    have hp'_eq : p.derivative = g₀ * u₀ := by
      calc p.derivative = p.derivative * (au * u₀ + bv * v₀) := by rw [hbez, mul_one]
        _ = g₀ * u₀ := by dsimp only [g₀]; linear_combination bv * hpar₀
    have hq'_eq : q.derivative = g₀ * v₀ := by
      calc q.derivative = q.derivative * (au * u₀ + bv * v₀) := by rw [hbez, mul_one]
        _ = g₀ * v₀ := by dsimp only [g₀]; linear_combination -au * hpar₀
    have hg₀_ne : g₀ ≠ 0 := by
      intro hg0
      have hp'0 : p.derivative = 0 := by rw [hp'_eq, hg0, zero_mul]
      exact hwr (by simp [hp'0])
    have hA_deriv : A_coeff.derivative = g₀ * B_coeff := by
      dsimp only [A_coeff, B_coeff]
      rw [Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.derivative_C,
        add_zero, hp'_eq, hq'_eq]
      ring
    have hB_ne : B_coeff ≠ 0 := by
      intro hB0
      have hlin : Polynomial.C a * p.derivative + Polynomial.C b * q.derivative = 0 := by
        have : A_coeff.derivative = 0 := by rw [hA_deriv, hB0, mul_zero]
        dsimp only [A_coeff] at this
        simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_C, add_zero] using this
      have hlin' : Polynomial.C a * p.derivative.derivative +
          Polynomial.C b * q.derivative.derivative = 0 := by
        have := congrArg Polynomial.derivative hlin
        simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
          Polynomial.derivative_zero] using this
      apply hwr
      rcases hab_ne with ha | hb
      · apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr ha)
        linear_combination q.derivative.derivative * hlin - q.derivative * hlin'
      · apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hb)
        linear_combination p.derivative * hlin' - p.derivative.derivative * hlin
    have hh₁1_ne : h₁.coeff 1 ≠ 0 := fun h0 => hB_ne (by rw [hB_eq, h0, Polynomial.C_0, zero_mul])
    have hB_deg : B_coeff.natDegree = h₂.natDegree := by
      rw [hB_eq, Polynomial.natDegree_C_mul hh₁1_ne]
    have hA'_ne : A_coeff.derivative ≠ 0 := by
      rw [hA_deriv]; exact mul_ne_zero hg₀_ne hB_ne
    obtain ⟨hA_pos, hA'_deg, _⟩ := natDegree_and_leadingCoeff_derivative_of_ne_zero hA'_ne
    have hA'_deg2 : A_coeff.derivative.natDegree = g₀.natDegree + h₂.natDegree := by
      rw [hA_deriv, Polynomial.natDegree_mul hg₀_ne hB_ne, hB_deg]
    have hA_le : A_coeff.natDegree ≤ h₂.natDegree := by
      rw [hA_eq]; exact Polynomial.natDegree_C_mul_le _ _
    omega
  · have hd₂0 : h₂.natDegree = 0 := by omega
    have hh₂C : h₂ = Polynomial.C (h₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd₂0
    have hc₂ : h₂.coeff 0 ≠ 0 := fun h0 => hh₂ (by rw [hh₂C, h0, Polynomial.C_0])
    refine ⟨h₁ * Polynomial.C (h₂.coeff 0), mul_ne_zero hh₁ (Polynomial.C_ne_zero.mpr hc₂), ?_⟩
    conv_lhs => rw [hQ_eq, hh₂C]
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_C]

/-- Extension of `aeval_primitive_eq_aeval_X0_of_irreducible_dvd_biFibered` to **arbitrary nonzero**
`P ∈ MvPolynomial (Fin 2) L`: any nonzero bivariate polynomial whose primitive-sweep pullback
divides `f₁(X 0) * f₂(X 1)` evaluates on `(sweepT₁ p u₀, sweepT₂ q v₀)` to a nonzero univariate
polynomial `h₁(X 0)` depending solely on `γ = X 0`. -/
theorem exists_aeval_primitive_eq_aeval_X0_of_dvd_biFibered
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀)
    (hbez : au * u₀ + bv * v₀ = 1)
    {P : MvPolynomial (Fin 2) L} (hP : P ≠ 0)
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P ∣
      Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) :
    ∃ h₁ : Polynomial L, h₁ ≠ 0 ∧
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P =
        Polynomial.aeval (X (0 : Fin 2)) h₁ := by
  let e := bivToPolyPoly L
  let degSum : MvPolynomial (Fin 2) L → ℕ :=
    fun B => (e B).natDegree + (e B).leadingCoeff.natDegree
  have hrec : ∀ (n : ℕ), ∀ (B : MvPolynomial (Fin 2) L),
      degSum B = n → B ≠ 0 →
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B ∣
        Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ →
      ∃ h₁ : Polynomial L, h₁ ≠ 0 ∧
        MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B =
          Polynomial.aeval (X (0 : Fin 2)) h₁ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B hdeg hB_ne hBdvd
      by_cases hBu : IsUnit B
      · obtain ⟨cb, hcb_ne, rfl⟩ := exists_eq_C_of_isUnit_mvPoly hBu
        refine ⟨Polynomial.C cb, Polynomial.C_ne_zero.mpr hcb_ne, ?_⟩
        simp [MvPolynomial.algebraMap_eq]
      · obtain ⟨Q₀, hQ₀_irr, ⟨B', hB'⟩⟩ := WfDvdMonoid.exists_irreducible_factor hBu hB_ne
        have hQ₀_ne : Q₀ ≠ 0 := hQ₀_irr.ne_zero
        have hB'_ne : B' ≠ 0 := right_ne_zero_of_mul (hB' ▸ hB_ne)
        have hQ₀_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
            Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ :=
          dvd_trans ⟨MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B',
            by rw [hB', map_mul]⟩ hBdvd
        have hB'_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] B' ∣
            Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ :=
          dvd_trans ⟨MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀,
            by rw [hB', map_mul, mul_comm]⟩ hBdvd
        obtain ⟨hQ, hhQ_ne, hQ_eq⟩ :=
          aeval_primitive_eq_aeval_X0_of_irreducible_dvd_biFibered hwr hpar₀ hbez hQ₀_irr
            hf₁ hf₂ hQ₀_dvd
        have heQ_ne : e Q₀ ≠ 0 := fun h0 => hQ₀_ne (e.injective (h0.trans (map_zero e).symm))
        have heB'_ne : e B' ≠ 0 := fun h0 => hB'_ne (e.injective (h0.trans (map_zero e).symm))
        have hlc_Q : (e Q₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heQ_ne
        have hlc_B' : (e B').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr heB'_ne
        have hdeg_add : degSum B = degSum Q₀ + degSum B' := by
          dsimp only [degSum]
          have he_mul : e B = e Q₀ * e B' := by rw [hB', map_mul]
          rw [he_mul, Polynomial.natDegree_mul heQ_ne heB'_ne,
            Polynomial.leadingCoeff_mul, Polynomial.natDegree_mul hlc_Q hlc_B']
          omega
        have hdeg_Q_pos : 1 ≤ degSum Q₀ := by
          by_contra h0
          have hd0 : (e Q₀).natDegree = 0 := by dsimp only [degSum] at h0; omega
          have hlc0 : (e Q₀).leadingCoeff.natDegree = 0 := by dsimp only [degSum] at h0; omega
          have heQ_C : e Q₀ = Polynomial.C ((e Q₀).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hd0
          have hlc_eq : (e Q₀).leadingCoeff = (e Q₀).coeff 0 := by
            rw [Polynomial.leadingCoeff, hd0]
          rw [hlc_eq] at hlc0 hlc_Q
          let cq : L := ((e Q₀).coeff 0).coeff 0
          have hf_C : (e Q₀).coeff 0 = Polynomial.C cq :=
            Polynomial.eq_C_of_natDegree_eq_zero hlc0
          have hcq_ne : cq ≠ 0 := fun hc0 => hlc_Q (by rw [hf_C, hc0, Polynomial.C_0])
          have hQ_C : Q₀ = MvPolynomial.C cq := by
            apply e.injective
            rw [heQ_C, hf_C]
            rw [show (MvPolynomial.C cq : MvPolynomial (Fin 2) L) =
              Polynomial.aeval (X 1) (Polynomial.C cq) by simp [MvPolynomial.algebraMap_eq],
              bivToPolyPoly_aeval_X_one]
          exact hQ₀_irr.not_isUnit (hQ_C ▸ (IsUnit.mk0 cq hcq_ne).map MvPolynomial.C)
        obtain ⟨hB₁, hhB₁_ne, hB'_eq⟩ :=
          ih (degSum B') (by omega) B' rfl hB'_ne hB'_dvd
        refine ⟨hQ * hB₁, mul_ne_zero hhQ_ne hhB₁_ne, ?_⟩
        rw [hB', map_mul, hQ_eq, hB'_eq, map_mul]
  exact hrec (degSum P) P rfl hP hdvd

private theorem pderiv_zero_aeval_X_zero {L : Type*} [CommRing L] (f : Polynomial L) :
    pderiv (0 : Fin 2) (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) f) =
      Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) f.derivative := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.derivative_add, map_add]
  | monomial n c =>
    cases n with
    | zero =>
      simp [Polynomial.monomial_zero_left, MvPolynomial.algebraMap_eq]
    | succ k =>
      rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        pderiv_pow_mvPoly]
      have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
      rw [hp00, mul_one, Nat.add_sub_cancel, map_mul, map_natCast]
      ring

private theorem pderiv_one_aeval_X_zero {L : Type*} [CommRing L] (f : Polynomial L) :
    pderiv (1 : Fin 2) (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, add_zero]
  | monomial n c =>
    cases n with
    | zero =>
      simp [Polynomial.monomial_zero_left, MvPolynomial.algebraMap_eq]
    | succ k =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
        pderiv_pow_mvPoly]
      have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X]
      rw [hp10, mul_zero, mul_zero]

/-- Invertible linear change of coordinates `(X 0, X 1) ↦ (a X 0 + b X 1, c₂ X 0 + d₂ X 1)`
on `MvPolynomial (Fin 2) R` over `[CommRing R]` whenever `(a * d₂ - b * c₂) * δ_inv = 1`. -/
private noncomputable def linearChangeMvPoly {R : Type*} [CommRing R]
    (a b c₂ d₂ δ_inv : R) (hΔ : (a * d₂ - b * c₂) * δ_inv = 1) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  have hΔC :
      (MvPolynomial.C a * MvPolynomial.C d₂ - MvPolynomial.C b * MvPolynomial.C c₂) *
        MvPolynomial.C δ_inv = (1 : MvPolynomial (Fin 2) R) := by
    simpa only [map_mul, map_sub, map_one] using
      congrArg (MvPolynomial.C (R := R) (σ := Fin 2)) hΔ
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval
      ![MvPolynomial.C a * X (0 : Fin 2) + MvPolynomial.C b * X (1 : Fin 2),
        MvPolynomial.C c₂ * X (0 : Fin 2) + MvPolynomial.C d₂ * X (1 : Fin 2)])
    (MvPolynomial.aeval
      ![MvPolynomial.C (d₂ * δ_inv) * X (0 : Fin 2) + MvPolynomial.C (-b * δ_inv) * X (1 : Fin 2),
        MvPolynomial.C (-c₂ * δ_inv) * X (0 : Fin 2) + MvPolynomial.C (a * δ_inv) * X (1 : Fin 2)])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        linear_combination (X (0 : Fin 2) : MvPolynomial (Fin 2) R) * hΔC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        linear_combination (X (1 : Fin 2) : MvPolynomial (Fin 2) R) * hΔC)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        linear_combination (X (0 : Fin 2) : MvPolynomial (Fin 2) R) * hΔC
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_neg,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        linear_combination (X (1 : Fin 2) : MvPolynomial (Fin 2) R) * hΔC)

private theorem linearChangeMvPoly_X_zero {R : Type*} [CommRing R]
    (a b c₂ d₂ δ_inv : R) (hΔ : (a * d₂ - b * c₂) * δ_inv = 1) :
    linearChangeMvPoly a b c₂ d₂ δ_inv hΔ (X 0) =
      MvPolynomial.C a * X (0 : Fin 2) + MvPolynomial.C b * X (1 : Fin 2) := by
  simp [linearChangeMvPoly]

private theorem linearChangeMvPoly_X_one {R : Type*} [CommRing R]
    (a b c₂ d₂ δ_inv : R) (hΔ : (a * d₂ - b * c₂) * δ_inv = 1) :
    linearChangeMvPoly a b c₂ d₂ δ_inv hΔ (X 1) =
      MvPolynomial.C c₂ * X (0 : Fin 2) + MvPolynomial.C d₂ * X (1 : Fin 2) := by
  simp [linearChangeMvPoly]

/-- **Bi-Fibered / Shifted-Pole Divisor Forces Parabola (`γ² ∈ L[T₁, T₂]`)**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, if an irreducible polynomial
`Q₀ ∈ MvPolynomial (Fin 2) L` has primitive-sweep pullback dividing a bi-fibered product
`f₁(X 0) * f₂(X 1)` (`f₁ ≠ 0, f₂ ≠ 0`, allowing arbitrary nonzero roots `γ = β_i ≠ 0` as well as
`w = α_j`), then `(p, q)` is an affine parabola and **there exists a polynomial
`P ∈ MvPolynomial (Fin 2) L` such that `P(sweepT₁ p u₀, sweepT₂ q v₀) = (X 0) ^ 2`**. -/
theorem exists_aeval_primitive_eq_gamma_sq_of_irreducible_dvd_biFibered
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    {Q₀ : MvPolynomial (Fin 2) L} (hQ₀ : Irreducible Q₀)
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
      Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) :
    ∃ P : MvPolynomial (Fin 2) L,
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P = (X (0 : Fin 2)) ^ 2 := by
  classical
  obtain ⟨h₁, hh₁_ne, hQ_eq⟩ :=
    aeval_primitive_eq_aeval_X0_of_irreducible_dvd_biFibered hwr hpar₀ hbez hQ₀ hf₁ hf₂ hdvd
  let m : ℕ := Q₀.totalDegree
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hμ_zero : ∀ μ ∈ Q₀.support, μ = 0 := by
      intro μ hμ
      have hle : (μ.sum fun _ e => e) ≤ m :=
        Finset.le_sup (f := fun ν : Fin 2 →₀ ℕ => ν.sum fun _ e => e) hμ
      rw [hm_zero, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      ext i; fin_cases i <;> simp <;> omega
    have hQ_C : Q₀ = MvPolynomial.C (Q₀.coeff 0) := by
      conv_lhs => rw [Q₀.as_sum]
      by_cases h0_mem : (0 : Fin 2 →₀ ℕ) ∈ Q₀.support
      · rw [Finset.sum_eq_single 0]
        · rfl
        · intro μ hμ hne; exact absurd (hμ_zero μ hμ) hne
        · intro hnot; exact absurd h0_mem hnot
      · have hsupp_empty : Q₀.support = ∅ := by
          ext μ; simp only [Finset.notMem_empty, iff_false]
          intro hμ; exact h0_mem (hμ_zero μ hμ ▸ hμ)
        have hc0 : Q₀.coeff 0 = 0 := MvPolynomial.notMem_support_iff.mp h0_mem
        rw [hsupp_empty, Finset.sum_empty, hc0, map_zero]
    have hc0_ne : Q₀.coeff 0 ≠ 0 :=
      fun h0 => hQ₀.ne_zero (by rw [hQ_C, h0, map_zero])
    exact hQ₀.not_isUnit (hQ_C ▸ (IsUnit.mk0 (Q₀.coeff 0) hc0_ne).map MvPolynomial.C)
  obtain ⟨hcoeff_m, hcoeff_m_ne⟩ :=
    coeff_totalDegree_sweep_ne_zero hwr hpar₀ hu₀ hQ₀.ne_zero
  change (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff m = _
    at hcoeff_m
  change (bivToPolyPoly L (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀)).coeff m ≠ 0
    at hcoeff_m_ne
  rw [hQ_eq, bivToPolyPoly_aeval_X_zero, Polynomial.coeff_map] at hcoeff_m hcoeff_m_ne
  have hh₁m_ne : h₁.coeff m ≠ 0 := fun h0 => hcoeff_m_ne (by rw [h0, Polynomial.C_0])
  let mkExp : ℕ → ℕ → (Fin 2 →₀ ℕ) := fun i j => Finsupp.single 0 i + Finsupp.single 1 j
  have hmk0 : ∀ i j, mkExp i j 0 = i := fun i j => by simp [mkExp]
  have hmk1 : ∀ i j, mkExp i j 1 = j := fun i j => by simp [mkExp]
  have hmk_eq : ∀ μ : Fin 2 →₀ ℕ, mkExp (μ 0) (μ 1) = μ := by
    intro μ; ext k; fin_cases k <;> simp [mkExp]
  have hsum_top :
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (Q₀.coeff (mkExp i (m - i))) * u₀ ^ i * v₀ ^ (m - i) =
      Polynomial.C (h₁.coeff m) := by
    rw [hcoeff_m, ← Finset.sum_filter]
    let S_m : Finset (Fin 2 →₀ ℕ) := (Finset.range (m + 1)).image (fun i => mkExp i (m - i))
    have himg : ∑ μ ∈ S_m, Polynomial.C (Q₀.coeff μ) * u₀ ^ (μ 0) * v₀ ^ (μ 1) =
        ∑ i ∈ Finset.range (m + 1),
          Polynomial.C (Q₀.coeff (mkExp i (m - i))) * u₀ ^ i * v₀ ^ (m - i) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hmk0, hmk1]
      · intro i₁ _ i₂ _ h12
        have := congrArg (fun μ => μ 0) h12
        simpa [hmk0] using this
    rw [← himg]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      refine Finset.mem_image.mpr ⟨μ 0, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show m - μ 0 = μ 1 by omega, hmk_eq]
    · intro μ hμS hnot
      rw [Finset.mem_image] at hμS
      rcases hμS with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hmd : mkExp i (m - i) 0 + mkExp i (m - i) 1 = m := by
        rw [hmk0, hmk1]; omega
      have hnsupp : mkExp i (m - i) ∉ Q₀.support :=
        fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hmd⟩)
      have hc0 : Q₀.coeff (mkExp i (m - i)) = 0 := MvPolynomial.notMem_support_iff.mp hnsupp
      simp [hc0]
  -- Extract a non-vanishing constant linear combination `C a₁ * u₀ + C b₁ * v₀ = C κ₀` (`κ₀ ≠ 0`)
  have hex_lin : ∃ a₁ b₁ κ₀ : L, κ₀ ≠ 0 ∧
      Polynomial.C a₁ * u₀ + Polynomial.C b₁ * v₀ = Polynomial.C κ₀ := by
    let S_top : Polynomial L :=
      ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (Q₀.coeff (mkExp i (m - i)))
    have hS_coeff : ∀ i ∈ Finset.range (m + 1),
        S_top.coeff i = Q₀.coeff (mkExp i (m - i)) := by
      intro i hi
      simp only [S_top, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hi hnot
    by_cases hdS : 0 < S_top.natDegree
    · have hS_ne : S_top ≠ 0 := fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hdS; omega
      have hdegS : S_top.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hS_ne]
        exact_mod_cast (show S_top.natDegree ≠ 0 by omega)
      obtain ⟨rt₀, hrt₀⟩ := IsAlgClosed.exists_root S_top hdegS
      have hev_rt₀ : ∑ i ∈ Finset.range (m + 1),
          Q₀.coeff (mkExp i (m - i)) * rt₀ ^ i = 0 := by
        have h1 : Polynomial.eval rt₀ S_top = 0 := hrt₀
        dsimp only [S_top] at h1
        rw [Polynomial.eval_finsetSum] at h1
        simpa only [Polynomial.eval_monomial] using h1
      let L_uv : Polynomial L := u₀ - Polynomial.C rt₀ * v₀
      have hdvd_C : L_uv ∣ Polynomial.C (h₁.coeff m) := by
        have hdvd_sum : L_uv ∣ ∑ i ∈ Finset.range (m + 1),
            Polynomial.C (Q₀.coeff (mkExp i (m - i))) *
              (u₀ ^ i - (Polynomial.C rt₀ * v₀) ^ i) * v₀ ^ (m - i) := by
          refine Finset.dvd_sum fun i _ => ?_
          rcases sub_dvd_pow_sub_pow u₀ (Polynomial.C rt₀ * v₀) i with ⟨W_i, hW_i⟩
          exact ⟨Polynomial.C (Q₀.coeff (mkExp i (m - i))) * W_i * v₀ ^ (m - i),
            by rw [hW_i]; ring⟩
        have hsum_diff : ∑ i ∈ Finset.range (m + 1),
            Polynomial.C (Q₀.coeff (mkExp i (m - i))) *
              (u₀ ^ i - (Polynomial.C rt₀ * v₀) ^ i) * v₀ ^ (m - i) =
            Polynomial.C (h₁.coeff m) := by
          have hsplit : ∀ i ∈ Finset.range (m + 1),
              Polynomial.C (Q₀.coeff (mkExp i (m - i))) *
                (u₀ ^ i - (Polynomial.C rt₀ * v₀) ^ i) * v₀ ^ (m - i) =
              Polynomial.C (Q₀.coeff (mkExp i (m - i))) * u₀ ^ i * v₀ ^ (m - i) -
                Polynomial.C (Q₀.coeff (mkExp i (m - i)) * rt₀ ^ i) * v₀ ^ m := by
            intro i hi
            rw [Finset.mem_range] at hi
            have hexp : v₀ ^ i * v₀ ^ (m - i) = v₀ ^ m := by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [mul_pow, ← Polynomial.C_pow, Polynomial.C_mul]
            calc Polynomial.C (Q₀.coeff (mkExp i (m - i))) *
                  (u₀ ^ i - Polynomial.C (rt₀ ^ i) * v₀ ^ i) * v₀ ^ (m - i)
                = Polynomial.C (Q₀.coeff (mkExp i (m - i))) * u₀ ^ i * v₀ ^ (m - i) -
                  Polynomial.C (Q₀.coeff (mkExp i (m - i))) * Polynomial.C (rt₀ ^ i) *
                    (v₀ ^ i * v₀ ^ (m - i)) := by ring
              _ = _ := by rw [hexp]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, hsum_top,
            ← Finset.sum_mul, ← map_sum, hev_rt₀, Polynomial.C_0, zero_mul, sub_zero]
        rwa [hsum_diff] at hdvd_sum
      have hu_C : IsUnit (Polynomial.C (h₁.coeff m)) :=
        (IsUnit.mk0 (h₁.coeff m) hh₁m_ne).map Polynomial.C
      have hu_L : IsUnit L_uv := isUnit_of_dvd_unit hdvd_C hu_C
      have hdeg_L : L_uv.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_L
      have hL_C : L_uv = Polynomial.C (L_uv.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg_L
      have hcL_ne : L_uv.coeff 0 ≠ 0 :=
        fun h0 => hu_L.ne_zero (by rw [hL_C, h0, Polynomial.C_0])
      refine ⟨1, -rt₀, L_uv.coeff 0, hcL_ne, ?_⟩
      rw [← hL_C]
      dsimp only [L_uv]
      simp [sub_eq_add_neg]
    · have hdS0 : S_top.natDegree = 0 := by omega
      have honly0 : ∑ i ∈ Finset.range (m + 1),
          Polynomial.C (Q₀.coeff (mkExp i (m - i))) * u₀ ^ i * v₀ ^ (m - i) =
          Polynomial.C (Q₀.coeff (mkExp 0 m)) * v₀ ^ m := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i hi hne
          have hpos : 0 < i := Nat.pos_of_ne_zero hne
          have hc0 : S_top.coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hS_coeff i hi] at hc0
          simp [hc0]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [honly0] at hsum_top
      have hvm_ne : Polynomial.C (Q₀.coeff (mkExp 0 m)) * v₀ ^ m ≠ 0 := by
        rw [hsum_top]; exact Polynomial.C_ne_zero.mpr hh₁m_ne
      have hc0m_ne : Q₀.coeff (mkExp 0 m) ≠ 0 :=
        fun h0 => hvm_ne (by rw [h0, Polynomial.C_0, zero_mul])
      have hv₀_ne : v₀ ≠ 0 :=
        fun h0 => hvm_ne (by rw [h0, zero_pow (by omega), mul_zero])
      have hdeg_vm := congrArg Polynomial.natDegree hsum_top
      rw [Polynomial.natDegree_C_mul hc0m_ne, Polynomial.natDegree_pow,
        Polynomial.natDegree_C] at hdeg_vm
      have hv₀_deg0 : v₀.natDegree = 0 :=
        (mul_eq_zero.mp hdeg_vm).resolve_left (by omega)
      have hv₀_C : v₀ = Polynomial.C (v₀.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hv₀_deg0
      have hcv_ne : v₀.coeff 0 ≠ 0 :=
        fun h0 => hv₀_ne (by rw [hv₀_C, h0, Polynomial.C_0])
      refine ⟨0, 1, v₀.coeff 0, hcv_ne, ?_⟩
      rw [Polynomial.C_0, zero_mul, zero_add, Polynomial.C_1, one_mul, ← hv₀_C]
  obtain ⟨a₁, b₁, κ₀, hκ₀_ne, hlin_uv⟩ := hex_lin
  let a : L := a₁ / κ₀
  let b : L := b₁ / κ₀
  have hlin_one : Polynomial.C a * u₀ + Polynomial.C b * v₀ = 1 := by
    dsimp only [a, b]
    have h1 := congrArg (fun R => Polynomial.C κ₀⁻¹ * R) hlin_uv
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hκ₀_ne, Polynomial.C_1] at h1
    calc Polynomial.C (a₁ / κ₀) * u₀ + Polynomial.C (b₁ / κ₀) * v₀
        = Polynomial.C κ₀⁻¹ * (Polynomial.C a₁ * u₀ + Polynomial.C b₁ * v₀) := by
          simp only [div_eq_inv_mul, Polynomial.C_mul]; ring
      _ = 1 := h1
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hboth
    rcases not_or.mp hboth with ⟨ha0, hb0⟩
    rw [not_not.mp ha0, not_not.mp hb0, Polynomial.C_0, zero_mul, zero_mul, add_zero] at hlin_one
    exact zero_ne_one hlin_one
  let c₂ : L := if a ≠ 0 then 0 else 1
  let d₂ : L := if a ≠ 0 then 1 else 0
  let Δ : L := a * d₂ - b * c₂
  have hΔ_ne : a * d₂ - b * c₂ ≠ 0 := by
    dsimp only [c₂, d₂]
    by_cases ha : a ≠ 0
    · simp [ha]
    · have ha0 : a = 0 := not_not.mp ha
      have hb : b ≠ 0 := hab_ne.resolve_left ha
      simp [ha0, hb]
  let r : Polynomial L := Polynomial.C a * p + Polynomial.C b * q
  let s : Polynomial L := Polynomial.C c₂ * p + Polynomial.C d₂ * q
  let v_t : Polynomial L := Polynomial.C c₂ * u₀ + Polynomial.C d₂ * v₀
  have hpar_rs : r.derivative * v_t = s.derivative * 1 := by
    rw [mul_one, ← mul_one (s.derivative), ← hlin_one]
    dsimp only [r, s, v_t]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul]
    linear_combination (Polynomial.C a * Polynomial.C d₂ - Polynomial.C b * Polynomial.C c₂) * hpar₀
  have hwr_rs : r.derivative * s.derivative.derivative ≠
      s.derivative * r.derivative.derivative := by
    intro h0
    have hdiff : r.derivative * s.derivative.derivative -
        s.derivative * r.derivative.derivative =
        Polynomial.C Δ * (p.derivative * q.derivative.derivative -
          q.derivative * p.derivative.derivative) := by
      dsimp only [r, s, Δ]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.C_sub, Polynomial.C_mul]
      ring
    rw [sub_eq_zero.mpr h0] at hdiff
    have hwr0 := (mul_eq_zero.mp hdiff.symm).resolve_left (Polynomial.C_ne_zero.mpr hΔ_ne)
    exact hwr (sub_eq_zero.mp hwr0)
  have hr'_ne : r.derivative ≠ 0 := fun h0 => hwr_rs (by simp [h0])
  have hs'_eq : s.derivative = r.derivative * v_t := by simpa using hpar_rs.symm
  have hv_t'_ne : v_t.derivative ≠ 0 := by
    intro hv0
    apply hwr_rs
    have hs'' : s.derivative.derivative = r.derivative.derivative * v_t := by
      rw [hs'_eq, Polynomial.derivative_mul, hv0, mul_zero, add_zero]
    rw [hs'', hs'_eq]
    ring
  have hh₁'_ne : h₁.derivative ≠ 0 := by
    intro hh0
    have h1 := congrArg (fun R => R.coeff (m - 1)) hh0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show m - 1 + 1 = m by omega] at h1
    have hmL_ne : ((m - 1 : ℕ) : L) + 1 ≠ 0 := by
      have : ((m - 1 : ℕ) : L) + 1 = (m : L) := by exact_mod_cast (show m - 1 + 1 = m by omega)
      rw [this]
      exact_mod_cast (show m ≠ 0 by omega)
    exact hh₁m_ne ((mul_eq_zero.mp h1).resolve_right hmL_ne)
  have hΔ_inv : (a * d₂ - b * c₂) * (a * d₂ - b * c₂)⁻¹ = 1 := mul_inv_cancel₀ hΔ_ne
  let Q_t : MvPolynomial (Fin 2) L :=
    (linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv).symm Q₀
  have hΛ_sweep : ∀ P : MvPolynomial (Fin 2) L,
      MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀]
          (linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv P) =
        MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] P := by
    let hom1 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀]).comp
        (linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv).toAlgHom
    let hom2 : MvPolynomial (Fin 2) L →ₐ[L] MvPolynomial (Fin 2) L :=
      MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t]
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀]
            (linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv (X 0)) =
          MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] (X 0)
        rw [linearChangeMvPoly_X_zero]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          sweepT₁, sweepT₂]
        have h1_u : MvPolynomial.C a *
            Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) u₀ +
            MvPolynomial.C b *
              Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) v₀ = 1 := by
          have := congrArg (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L)) hlin_one
          simpa only [map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
            map_one] using this
        have h1_r : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) r =
            MvPolynomial.C a * Polynomial.aeval (X (1 : Fin 2)) p +
              MvPolynomial.C b * Polynomial.aeval (X (1 : Fin 2)) q := by
          dsimp only [r]
          simp [map_add, map_mul, MvPolynomial.algebraMap_eq]
        rw [h1_r, map_one, mul_one]
        linear_combination (X (0 : Fin 2) : MvPolynomial (Fin 2) L) * h1_u
      · change MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀]
            (linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv (X 1)) =
          MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] (X 1)
        rw [linearChangeMvPoly_X_one]
        simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          sweepT₁, sweepT₂]
        dsimp only [s, v_t]
        simp only [map_add, map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
        ring
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hQt_eq : MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] Q_t =
      Polynomial.aeval (X (0 : Fin 2)) h₁ := by
    rw [← hΛ_sweep, AlgEquiv.apply_symm_apply, hQ_eq]
  -- Differentiate `hQt_eq` wrt `X 0` and `X 1`:
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X]
  have hdT1_0 : pderiv (0 : Fin 2) (sweepT₁ r 1) = 1 := by
    unfold sweepT₁
    rw [map_one, mul_one, map_add, pderiv_zero_aeval_X_one, hp00, zero_add]
  have hdT1_1 : pderiv (1 : Fin 2) (sweepT₁ r 1) =
      Polynomial.aeval (X (1 : Fin 2)) r.derivative := by
    unfold sweepT₁
    rw [map_one, mul_one, map_add, pderiv_one_aeval_X_one, hp10, add_zero]
  have hdT2_0 : pderiv (0 : Fin 2) (sweepT₂ s v_t) =
      Polynomial.aeval (X (1 : Fin 2)) v_t := by
    unfold sweepT₂
    rw [map_add, pderiv_zero_aeval_X_one, zero_add, Derivation.leibniz,
      pderiv_zero_aeval_X_one, smul_eq_mul, smul_eq_mul, mul_zero, hp00, mul_one, zero_add]
  have hdT2_1 : pderiv (1 : Fin 2) (sweepT₂ s v_t) =
      Polynomial.aeval (X (1 : Fin 2)) r.derivative * Polynomial.aeval (X (1 : Fin 2)) v_t +
        X 0 * Polynomial.aeval (X (1 : Fin 2)) v_t.derivative := by
    unfold sweepT₂
    rw [map_add, pderiv_one_aeval_X_one, Derivation.leibniz, pderiv_one_aeval_X_one,
      smul_eq_mul, smul_eq_mul, hp10, mul_zero, add_zero, hs'_eq, map_mul]
  have hd0 := congrArg (pderiv (0 : Fin 2)) hQt_eq
  have hd1 := congrArg (pderiv (1 : Fin 2)) hQt_eq
  rw [pderiv_aeval_fin2, pderiv_zero_aeval_X_zero] at hd0
  rw [pderiv_aeval_fin2, pderiv_one_aeval_X_zero] at hd1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdT1_0, hdT1_1, hdT2_0, hdT2_1]
    at hd0 hd1
  have hdiff_id :
      X 0 * Polynomial.aeval (X (1 : Fin 2)) v_t.derivative *
        MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] (pderiv 1 Q_t) =
      Polynomial.aeval (X (0 : Fin 2)) (-h₁.derivative) *
        Polynomial.aeval (X (1 : Fin 2)) r.derivative := by
    rw [map_neg]
    linear_combination hd1 - Polynomial.aeval (X (1 : Fin 2)) r.derivative * hd0
  have hnh₁'_ne : -h₁.derivative ≠ 0 := neg_ne_zero.mpr hh₁'_ne
  have hrhs_ne : Polynomial.aeval (X (0 : Fin 2)) (-h₁.derivative) *
      Polynomial.aeval (X (1 : Fin 2)) r.derivative ≠ 0 :=
    mul_ne_zero
      (fun h0 => hnh₁'_ne (aeval_X_zero_injective (h0.trans (map_zero _).symm)))
      (fun h0 => hr'_ne (aeval_X_one_injective (h0.trans (map_zero _).symm)))
  have hQt1_ne : pderiv (1 : Fin 2) Q_t ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hdiff_id, h0, map_zero, mul_zero]
  have hQt1_dvd : MvPolynomial.aeval ![sweepT₁ r 1, sweepT₂ s v_t] (pderiv 1 Q_t) ∣
      Polynomial.aeval (X (0 : Fin 2)) (-h₁.derivative) *
        Polynomial.aeval (X (1 : Fin 2)) r.derivative :=
    ⟨X 0 * Polynomial.aeval (X (1 : Fin 2)) v_t.derivative,
      by rw [← hdiff_id, mul_comm]⟩
  have hbez_rs : (1 : Polynomial L) * 1 + 0 * v_t = 1 := by ring
  obtain ⟨k₁, hk₁_ne, hQt1_eq⟩ :=
    exists_aeval_primitive_eq_aeval_X0_of_dvd_biFibered hwr_rs hpar_rs hbez_rs
      hQt1_ne hnh₁'_ne hr'_ne hQt1_dvd
  rw [hQt1_eq] at hdiff_id
  have hsep_id :
      Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) (Polynomial.X * k₁) *
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) v_t.derivative =
      Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) (-h₁.derivative) *
        Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) r.derivative := by
    rw [map_mul, Polynomial.aeval_X]
    linear_combination hdiff_id
  have hXk₁_ne : Polynomial.X * k₁ ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hk₁_ne
  let d_k := (Polynomial.X * k₁).natDegree
  have hcoeff_dk := congrArg (fun P => (bivToPolyPoly L P).coeff d_k) hsep_id
  rw [coeff_bivToPolyPoly_biFibered, coeff_bivToPolyPoly_biFibered] at hcoeff_dk
  have hlc_ne : (Polynomial.X * k₁).coeff d_k ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hXk₁_ne
  let c_par : L := ((-h₁.derivative).coeff d_k) / ((Polynomial.X * k₁).coeff d_k)
  have hvt'_eq : v_t.derivative = Polynomial.C c_par * r.derivative := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hlc_ne)
    rw [hcoeff_dk, ← mul_assoc, ← Polynomial.C_mul]
    dsimp only [c_par]
    rw [mul_div_cancel₀ _ hlc_ne]
  have hc_par_ne : c_par ≠ 0 :=
    fun h0 => hv_t'_ne (by rw [hvt'_eq, h0, Polynomial.C_0, zero_mul])
  let c₀ : L := (v_t - Polynomial.C c_par * r).coeff 0
  have hc₀ : v_t - Polynomial.C c_par * r = Polynomial.C c₀ :=
    eq_C_of_derivative_eq_zero (by
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, hvt'_eq, sub_self])
  have hvt_eq : v_t = Polynomial.C c_par * r + Polynomial.C c₀ := by
    linear_combination hc₀
  have htwo_ne : (2 : L) ≠ 0 := two_ne_zero
  let c₁ : L := (s - (Polynomial.C (c_par / 2) * r ^ 2 + Polynomial.C c₀ * r)).coeff 0
  have hc₁ : s - (Polynomial.C (c_par / 2) * r ^ 2 + Polynomial.C c₀ * r) = Polynomial.C c₁ :=
    eq_C_of_derivative_eq_zero (by
      have hq_deriv : (Polynomial.C (c_par / 2) * r ^ 2 + Polynomial.C c₀ * r).derivative =
          Polynomial.C c_par * r * r.derivative + Polynomial.C c₀ * r.derivative := by
        rw [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
          pow_two, Polynomial.derivative_mul]
        have hc2 : Polynomial.C (c_par / 2) * Polynomial.C 2 = Polynomial.C c_par := by
          rw [← Polynomial.C_mul, div_mul_cancel₀ _ htwo_ne]
        have h2 : Polynomial.C (c_par / 2) * (r.derivative * r + r * r.derivative) =
            Polynomial.C c_par * r * r.derivative := by
          calc Polynomial.C (c_par / 2) * (r.derivative * r + r * r.derivative)
              = (Polynomial.C (c_par / 2) * Polynomial.C 2) * r * r.derivative := by
                rw [show (Polynomial.C 2 : Polynomial L) = 1 + 1 by
                  rw [← Polynomial.C_1, ← Polynomial.C_add]; norm_num]
                ring
            _ = Polynomial.C c_par * r * r.derivative := by rw [hc2]
        rw [h2]
      rw [Polynomial.derivative_sub, hs'_eq, hq_deriv, hvt_eq]
      ring)
  have hs_eq : s = Polynomial.C (c_par / 2) * r ^ 2 + Polynomial.C c₀ * r + Polynomial.C c₁ := by
    linear_combination hc₁
  let P_t : MvPolynomial (Fin 2) L :=
    MvPolynomial.C (2 / c_par) *
      (MvPolynomial.C (c_par / 2) * (X 0) ^ 2 + MvPolynomial.C c₀ * X 0 +
        MvPolynomial.C c₁ - X 1)
  refine ⟨linearChangeMvPoly a b c₂ d₂ (a * d₂ - b * c₂)⁻¹ hΔ_inv P_t, ?_⟩
  rw [hΛ_sweep]
  dsimp only [P_t]
  simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, sweepT₁, sweepT₂, map_one, mul_one]
  have hs_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) s =
      MvPolynomial.C (c_par / 2) * (Polynomial.aeval (X 1) r) ^ 2 +
        MvPolynomial.C c₀ * Polynomial.aeval (X 1) r + MvPolynomial.C c₁ := by
    rw [hs_eq]
    simp [map_add, map_mul, map_pow, MvPolynomial.algebraMap_eq]
  have hvt_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) v_t =
      MvPolynomial.C c_par * Polynomial.aeval (X 1) r + MvPolynomial.C c₀ := by
    rw [hvt_eq]
    simp [map_add, map_mul, MvPolynomial.algebraMap_eq]
  rw [hs_mv, hvt_mv]
  have h2c : MvPolynomial.C (2 / c_par) * MvPolynomial.C (c_par / 2) =
      (1 : MvPolynomial (Fin 2) L) := by
    rw [← MvPolynomial.C_mul, show (2 / c_par) * (c_par / 2) = 1 by field_simp [hc_par_ne],
      map_one]
  have hc_half : (MvPolynomial.C c_par : MvPolynomial (Fin 2) L) =
      (2 : MvPolynomial (Fin 2) L) * MvPolynomial.C (c_par / 2) := by
    have : (2 : MvPolynomial (Fin 2) L) = MvPolynomial.C 2 := by
      rw [show (2 : MvPolynomial (Fin 2) L) = 1 + 1 by norm_num,
        show (2 : L) = 1 + 1 by norm_num, map_add, map_one]
    rw [this, ← MvPolynomial.C_mul, mul_div_cancel₀ _ htwo_ne]
  rw [hc_half]
  trans ((MvPolynomial.C (2 / c_par) * MvPolynomial.C (c_par / 2)) *
    (X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ 2)
  · ring
  · rw [h2c, one_mul]

end BiFiberedDivisorClassification


/-! ### 3. Bi-Fibered Shifted-Pole & Affine `γ`-De Jonquières Two-Sided Cremona Exclusions -/

section BiFiberedAndGammaDeJonquieresTwoSidedExclusion

/-- **Wang–Valuation Obstruction to Bi-Fibered / Shifted-Pole Divisors Under a Planar Keller Pair**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, if `(F₁, F₂)` is a planar Keller pair with
`kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u₀ v₀).map φ.toRingHom` (`φ ∈ Cr₂(L)`) for a
primitive non-collinear sweep (`au * u₀ + bv * v₀ = 1`), then **every** nonzero polynomial
`Q ∈ MvPolynomial (Fin 2) L` whose sweep pullback divides `f₁(X 0) * f₂(X 1)` (`f₁ ≠ 0, f₂ ≠ 0`)
must be a **unit** in `MvPolynomial (Fin 2) L`. -/
theorem isUnit_of_aeval_primitive_dvd_biFibered_under_keller
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {F₁ F₂ : MvPolynomial (Fin 2) L} (hK : IsPlanarKellerPair F₁ F₂)
    (hsub : kellerSubfield F₁ F₂ = (tangentSweepSubfield p q u₀ v₀).map φ.toRingHom)
    {Q : MvPolynomial (Fin 2) L} (hQ_ne : Q ≠ 0)
    {f₁ f₂ : Polynomial L} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (hdvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
      Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂) :
    IsUnit Q := by
  by_contra hQ_nu
  obtain ⟨Q₀, hQ₀_irr, ⟨R, rfl⟩⟩ := WfDvdMonoid.exists_irreducible_factor hQ_nu hQ_ne
  have hQ₀_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q₀ ∣
      Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂ :=
    dvd_trans ⟨MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] R, map_mul _ _ _⟩ hdvd
  obtain ⟨P, hP_eq⟩ :=
    exists_aeval_primitive_eq_gamma_sq_of_irreducible_dvd_biFibered hwr hpar₀ hu₀ hbez
      hQ₀_irr hf₁ hf₂ hQ₀_dvd
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  let z₀ := φ (am (X 0))
  have hz₀_sq : z₀ ^ 2 ∈ kellerSubfield F₁ F₂ := by
    have h1 : z₀ ^ 2 = φ (am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P)) := by
      rw [hP_eq, map_pow, map_pow]
    rw [h1, hsub]
    exact ⟨am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P),
      Subfield.subset_closure ⟨P, rfl⟩, rfl⟩
  have hz₀_mem : z₀ ∈ kellerSubfield F₁ F₂ := sq_mem_kellerSubfield_imp_mem hK hz₀_sq
  rw [hsub] at hz₀_mem
  rcases hz₀_mem with ⟨w, hw_mem, hw_eq⟩
  rw [φ.injective hw_eq] at hw_mem
  have hX0_am_ne : am (X 0) ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero 0 (IsFractionRing.injective (MvPolynomial (Fin 2) L)
      (FractionRing (MvPolynomial (Fin 2) L)) (h0.trans (map_zero am).symm))
  have heven := even_gammaValuation_of_mem_sweepSubfield hwr hpar₀ hu₀ hw_mem hX0_am_ne
  rw [gammaValuation_X_zero] at heven
  rcases heven with ⟨k, hk⟩
  omega

/-- **Algebraically Closed Bi-Fibered / Shifted-Pole Two-Sided Cremona Exclusion**:
over `[Field L] [CharZero L] [IsAlgClosed L]`, for **every** non-collinear curve `(p, q)` of
**any** degree, **every** primitive tangent-parallel velocity `(u₀, v₀)` (`au * u₀ + bv * v₀ = 1`),
**every** bi-fibered pre-Cremona `φ ∈ Cr₂(L)` whose inverse `(Ax / D, Ay / D)` satisfies
`D = f₁(X 0) * f₂(X 1)` (`f₁ ≠ 0, f₂ ≠ 0`) and `numJac D Ax Ay = g₁(X 0) * g₂(X 1)`
(`g₁ ≠ 0, g₂ ≠ 0`), and **every** arbitrary-depth post-Cremona `Ψ ∈ Cr₂(L)`, `F = Ψ ∘ T ∘ Φ` is
**never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_biFibered_arbitrary_twoSided_cremona_algClosed
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    {p q u₀ v₀ au bv : Polynomial L}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar₀ : p.derivative * v₀ = q.derivative * u₀) (hu₀ : u₀ ≠ 0)
    (hbez : au * u₀ + bv * v₀ = 1)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) L) ≃ₐ[L] FractionRing (MvPolynomial (Fin 2) L))
    {Ax Ay D : MvPolynomial (Fin 2) L} {f₁ f₂ g₁ g₂ : Polynomial L}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hD_eq : D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂)
    (hJ_eq : numJac D Ax Ay =
      Polynomial.aeval (X (0 : Fin 2)) g₁ * Polynomial.aeval (X (1 : Fin 2)) g₂)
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
      φ (sweepFieldEmbedding hwr hpar₀ hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 0)))))
    (hF₂ : algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) F₂ =
      φ (sweepFieldEmbedding hwr hpar₀ hu₀
        (Ψ (algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L)) (X 1))))) :
    ¬ IsPlanarKellerPair F₁ F₂ := by
  intro hK
  let am := algebraMap (MvPolynomial (Fin 2) L) (FractionRing (MvPolynomial (Fin 2) L))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) L)
    (FractionRing (MvPolynomial (Fin 2) L))
  have hf₁_mv : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) f₁ ≠ 0 :=
    fun h0 => hf₁ (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  have hf₂_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) f₂ ≠ 0 :=
    fun h0 => hf₂ (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hg₁_mv : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) L) g₁ ≠ 0 :=
    fun h0 => hg₁ (aeval_X_zero_injective (h0.trans (map_zero _).symm))
  have hg₂_mv : Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) L) g₂ ≠ 0 :=
    fun h0 => hg₂ (aeval_X_one_injective (h0.trans (map_zero _).symm))
  have hD_ne : D ≠ 0 := by rw [hD_eq]; exact mul_ne_zero hf₁_mv hf₂_mv
  have hDF : am D ≠ 0 := fun h0 => hD_ne (hinj (h0.trans (map_zero am).symm))
  have hsub := kellerSubfield_eq_map_sweepSubfield_of_twoSided_cremona hwr hpar₀ hu₀ φ Ψ hF₁ hF₂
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
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P') := by
    intro i
    obtain ⟨P, Q, hQ_ne, hRel, hΨ_eq⟩ := exists_relPrime_div_rep (Ψ (am (X i)))
    have hF_i : am (![F₁, F₂] i) = φ (sweepFieldEmbedding hwr hpar₀ hu₀ (Ψ (am (X i)))) := by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact hF₁
      · exact hF₂
    have hsymm_i : φ.symm (am (![F₁, F₂] i)) =
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) /
          am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) := by
      rw [hF_i, AlgEquiv.symm_apply_apply, hΨ_eq, map_div₀,
        sweepFieldEmbedding_algebraMap, sweepFieldEmbedding_algebraMap]
    rw [hφ_symm_am] at hsymm_i
    obtain ⟨ki, Ni, hev_i, _⟩ := exists_cleared_pderiv_aeval_div hD_ne (![F₁, F₂] i)
    have heq_div : am Ni / (am D) ^ ki =
        am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) /
          am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) :=
      hev_i.symm.trans hsymm_i
    have hQ_sweep_ne : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ≠ 0 :=
      fun h0 => hQ_ne (aeval_sweep_injective hwr hpar₀ hu₀ (h0.trans (map_zero _).symm))
    have hQ_sweep_F : am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q) ≠ 0 :=
      fun h0 => hQ_sweep_ne (hinj (h0.trans (map_zero am).symm))
    have hDki_F : (am D) ^ ki ≠ 0 := pow_ne_zero ki hDF
    rw [div_eq_div_iff hDki_F hQ_sweep_F] at heq_div
    have hpoly_eq : Ni * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q =
        D ^ ki * MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P := by
      apply hinj
      rw [mul_comm _ ((am D) ^ ki)] at heq_div
      dsimp only [am] at heq_div
      simpa only [map_mul, map_pow] using heq_div
    have hDki_eq : D ^ ki = Polynomial.aeval (X (0 : Fin 2)) (f₁ ^ ki) *
        Polynomial.aeval (X (1 : Fin 2)) (f₂ ^ ki) := by
      rw [hD_eq, mul_pow, map_pow, map_pow]
    rw [hDki_eq] at hpoly_eq
    have hRel_prim : IsRelPrime
        (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q)
        (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P) :=
      (isRelPrime_aeval_primitive_sweep hwr hpar₀ hu₀ hbez hRel).symm
    have hQ_dvd_prod : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
        (Polynomial.aeval (X (0 : Fin 2)) (f₁ ^ ki) *
          Polynomial.aeval (X (1 : Fin 2)) (f₂ ^ ki)) *
          MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P :=
      ⟨Ni, by rw [← hpoly_eq, mul_comm]⟩
    have hQ_dvd_bi : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] Q ∣
        Polynomial.aeval (X (0 : Fin 2)) (f₁ ^ ki) *
          Polynomial.aeval (X (1 : Fin 2)) (f₂ ^ ki) :=
      hRel_prim.dvd_of_dvd_mul_right hQ_dvd_prod
    have hQ_unit : IsUnit Q :=
      isUnit_of_aeval_primitive_dvd_biFibered_under_keller hwr hpar₀ hu₀ hbez φ hK hsub hQ_ne
        (pow_ne_zero ki hf₁) (pow_ne_zero ki hf₂) hQ_dvd_bi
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
  rw [huK, MvPolynomial.aeval_C] at hcl
  have hcl_poly : D ^ 3 * jacobianBracket
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P₁')
      (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] P₂') =
      MvPolynomial.C κ * numJac D Ax Ay := by
    apply hinj
    have hκ_am : algebraMap L (FractionRing (MvPolynomial (Fin 2) L)) κ =
        am (MvPolynomial.C κ) := rfl
    rw [hκ_am, ← map_mul] at hcl
    exact hcl
  rw [jacobianBracket_aeval, jacobianBracket_sweep hpar₀, hJ_eq] at hcl_poly
  have hrhs_eq : MvPolynomial.C κ *
      (Polynomial.aeval (X (0 : Fin 2)) g₁ * Polynomial.aeval (X (1 : Fin 2)) g₂) =
      Polynomial.aeval (X (0 : Fin 2)) (Polynomial.C κ * g₁) *
        Polynomial.aeval (X (1 : Fin 2)) g₂ := by
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_assoc]
  rw [hrhs_eq] at hcl_poly
  have hκg₁_ne : Polynomial.C κ * g₁ ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hκ_ne) hg₁
  have hrhs_ne : Polynomial.aeval (X (0 : Fin 2)) (Polynomial.C κ * g₁) *
      Polynomial.aeval (X (1 : Fin 2)) g₂ ≠ 0 :=
    mul_ne_zero
      (fun h0 => hκg₁_ne (aeval_X_zero_injective (h0.trans (map_zero _).symm)))
      hg₂_mv
  have hjb_P_ne : jacobianBracket P₁' P₂' ≠ 0 := by
    intro h0
    apply hrhs_ne
    rw [← hcl_poly, h0, map_zero, zero_mul, mul_zero]
  have hjb_dvd : MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] (jacobianBracket P₁' P₂') ∣
      Polynomial.aeval (X (0 : Fin 2)) (Polynomial.C κ * g₁) *
        Polynomial.aeval (X (1 : Fin 2)) g₂ :=
    ⟨D ^ 3 * (X 0 * Polynomial.aeval (X 1) (u₀ * v₀.derivative - v₀ * u₀.derivative)),
      by rw [← hcl_poly]; ring⟩
  have hjb_P_unit : IsUnit (jacobianBracket P₁' P₂') :=
    isUnit_of_aeval_primitive_dvd_biFibered_under_keller hwr hpar₀ hu₀ hbez φ hK hsub
      hjb_P_ne hκg₁_ne hg₂ hjb_dvd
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
      φ (am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] (Ψ_aut (X 0)))) := by
    have hX0_aut : Ψ_aut (X 0) = P₁' := by
      change MvPolynomial.aeval ![P₁', P₂'] (X 0) = P₁'; simp
    rw [hF₁, hΨ0, sweepFieldEmbedding_algebraMap, hX0_aut]
  have hF₂' : am F₂ =
      φ (am (MvPolynomial.aeval ![sweepT₁ p u₀, sweepT₂ q v₀] (Ψ_aut (X 1)))) := by
    have hX1_aut : Ψ_aut (X 1) = P₂' := by
      change MvPolynomial.aeval ![P₁', P₂'] (X 1) = P₂'; simp
    rw [hF₂, hΨ1, sweepFieldEmbedding_algebraMap, hX1_aut]
  exact not_isPlanarKellerPair_of_arbitrary_preCremona_postAutomorphism
    hwr hpar₀ hu₀ φ Ψ_aut hF₁' hF₂' hK

private theorem pderiv_map_mvPoly' {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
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
      map_mul, map_mul, MvPolynomial.map_X, ih]
    by_cases hij : j = i
    · subst hij
      have hpK : pderiv j (X j : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hpL : pderiv j (X j : MvPolynomial (Fin 2) L) = 1 := by simp [pderiv_X]
      rw [hpK, hpL, map_one]
    · have hpK : pderiv i (X j : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X, hij]
      have hpL : pderiv i (X j : MvPolynomial (Fin 2) L) = 0 := by simp [pderiv_X, hij]
      rw [hpK, hpL, map_zero]

private theorem map_aeval_X_poly {K L : Type*} [CommRing K] [CommRing L] (iKL : K →+* L)
    (j : Fin 2) (f : Polynomial K) :
    MvPolynomial.map iKL (Polynomial.aeval (X j : MvPolynomial (Fin 2) K) f) =
      Polynomial.aeval (X j : MvPolynomial (Fin 2) L) (f.map iKL) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, Polynomial.map_add, map_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    simp [MvPolynomial.algebraMap_eq]

/-- **General Field Bi-Fibered / Shifted-Pole Two-Sided Cremona Exclusion
(`F = Ψ ∘ T ∘ (φ ∘ Θ)^*`, Arbitrary `[Field K] [CharZero K]`)**:
over **any** characteristic-zero field `K`, for **every** non-collinear curve `(p, q)` of **any**
degree, **every** primitive tangent-parallel velocity `(u, v)` (`IsRelPrime u v`), **every**
bi-fibered pre-Cremona `φ ∈ Cr₂(K)` (whose inverse `(Ax / D, Ay / D)` has
`D = f₁(X 0) * f₂(X 1)` and `numJac D Ax Ay = g₁(X 0) * g₂(X 1)`, allowing arbitrary nonzero
shifted horizontal poles `γ = β_i ≠ 0` as well as vertical poles `w = α_j`), **every**
`Θ ∈ Aut(𝔸²_K)`, and **every** arbitrary-depth `Ψ ∈ Cr₂(K)`, `F` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hprim : IsRelPrime u v)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {Ax Ay D : MvPolynomial (Fin 2) K} {f₁ f₂ g₁ g₂ : Polynomial K}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hD_eq : D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂)
    (hJ_eq : numJac D Ax Ay =
      Polynomial.aeval (X (0 : Fin 2)) g₁ * Polynomial.aeval (X (1 : Fin 2)) g₂)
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
  classical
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
      have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
      have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
      have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
      unfold jacobianBracket
      rw [hp00, hp11, hp01, hp10]
      ring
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
  -- Extract Bézout relation `au * u + bv * v = 1` over `K` from `hprim : IsRelPrime u v`
  let d_gcd := EuclideanDomain.gcd u v
  have hd_unit : IsUnit d_gcd :=
    hprim (EuclideanDomain.gcd_dvd_left u v) (EuclideanDomain.gcd_dvd_right u v)
  rcases hd_unit with ⟨du, hdu⟩
  let au : Polynomial K := ↑du⁻¹ * EuclideanDomain.gcdA u v
  let bv : Polynomial K := ↑du⁻¹ * EuclideanDomain.gcdB u v
  have hbezK : au * u + bv * v = 1 := by
    have hab : d_gcd = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v :=
      EuclideanDomain.gcd_eq_gcd_ab u v
    calc au * u + bv * v
        = ↑du⁻¹ * (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) := by
          dsimp only [au, bv]; ring
      _ = ↑du⁻¹ * ↑du := by rw [← hab, ← hdu]
      _ = 1 := Units.inv_mul du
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
  have hbezL : (au.map iKL) * uL + (bv.map iKL) * vL = 1 := by
    have := congrArg (Polynomial.map iKL) hbezK
    simpa only [uL, vL, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] using this
  have hf₁L : f₁.map iKL ≠ 0 := fun h0 =>
    hf₁ (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hf₂L : f₂.map iKL ≠ 0 := fun h0 =>
    hf₂ (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hg₁L : g₁.map iKL ≠ 0 := fun h0 =>
    hg₁ (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  have hg₂L : g₂.map iKL ≠ 0 := fun h0 =>
    hg₂ (Polynomial.map_injective iKL iKL.injective (h0.trans (Polynomial.map_zero iKL).symm))
  let φL := baseChangeCremona iKL φ
  let ΨL := baseChangeCremona iKL Ψ
  let AxL := MvPolynomial.map iKL Ax
  let AyL := MvPolynomial.map iKL Ay
  let DL := MvPolynomial.map iKL D
  have hDL_eq : DL = Polynomial.aeval (X (0 : Fin 2)) (f₁.map iKL) *
      Polynomial.aeval (X (1 : Fin 2)) (f₂.map iKL) := by
    dsimp only [DL]
    rw [hD_eq, map_mul, map_aeval_X_poly, map_aeval_X_poly]
  have hmap_jb : ∀ A B : MvPolynomial (Fin 2) K,
      jacobianBracket (MvPolynomial.map iKL A) (MvPolynomial.map iKL B) =
        MvPolynomial.map iKL (jacobianBracket A B) := fun A B => by
    unfold jacobianBracket
    rw [pderiv_map_mvPoly', pderiv_map_mvPoly', pderiv_map_mvPoly', pderiv_map_mvPoly',
      map_sub, map_mul, map_mul]
  have hJL_eq : numJac DL AxL AyL =
      Polynomial.aeval (X (0 : Fin 2)) (g₁.map iKL) *
        Polynomial.aeval (X (1 : Fin 2)) (g₂.map iKL) := by
    dsimp only [numJac, DL, AxL, AyL]
    rw [hmap_jb, hmap_jb, hmap_jb, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
    change MvPolynomial.map iKL (numJac D Ax Ay) = _
    rw [hJ_eq, map_mul, map_aeval_X_poly, map_aeval_X_poly]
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
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly]; rfl
        · simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, sweepT₂,
            map_add, map_mul, MvPolynomial.map_X, map_aeval_X_poly]; rfl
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
  exact not_isPlanarKellerPair_of_biFibered_arbitrary_twoSided_cremona_algClosed
    hwrL hparL huL hbezL φL ΨL hf₁L hf₂L hg₁L hg₂L hDL_eq hJL_eq hφL0 hφL1 hFL₁ hFL₂ hKL'

/-- Direct specialization of `not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona`
with `Θ = AlgEquiv.refl`. -/
theorem not_isPlanarKellerPair_of_biFibered_arbitrary_twoSided_cremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hprim : IsRelPrime u v)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    {Ax Ay D : MvPolynomial (Fin 2) K} {f₁ f₂ g₁ g₂ : Polynomial K}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (hD_eq : D = Polynomial.aeval (X (0 : Fin 2)) f₁ * Polynomial.aeval (X (1 : Fin 2)) f₂)
    (hJ_eq : numJac D Ax Ay =
      Polynomial.aeval (X (0 : Fin 2)) g₁ * Polynomial.aeval (X (1 : Fin 2)) g₂)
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
  exact not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona
    hwr hpar hu hprim φ Ψ AlgEquiv.refl hf₁ hf₂ hg₁ hg₂ hD_eq hJ_eq hφ0 hφ1
    (hF₁.trans (hrefl _).symm) (hF₂.trans (hrefl _).symm)

/-- **Unconditional Affine `γ`-Ruling De Jonquières (`Jonq_γ^aff(K)`) × `Aut(𝔸²_K)` × Arbitrary `Cr₂(K)` Exclusion**:
over **any** characteristic-zero field `K`, for **every** non-collinear curve `(p, q)` of **any**
degree, **every** primitive tangent-parallel velocity `(u, v)` (`IsRelPrime u v`), **every**
affine `γ`-ruling de Jonquières Cremona transformation `φ ∈ Cr₂(K)` whose inverse sends
`(x, y) ↦ (r₁(γ) / r₂(γ), (a(γ) w + b(γ)) / e(γ))` (`r₂ ≠ 0, e ≠ 0`, allowing arbitrary nonzero
shifted poles of `r₂` and `e` in `γ`), **every** `Θ ∈ Aut(𝔸²_K)`, and **every** arbitrary-depth
`Ψ ∈ Cr₂(K)`, `F` is **never** a planar Keller pair. -/
theorem not_isPlanarKellerPair_of_gammaDeJonquieresAffineWithAut_arbitrary_postCremona
    {K : Type*} [Field K] [CharZero K]
    {p q u v : Polynomial K}
    (hwr : p.derivative * q.derivative.derivative ≠ q.derivative * p.derivative.derivative)
    (hpar : p.derivative * v = q.derivative * u) (hu : u ≠ 0) (hprim : IsRelPrime u v)
    (φ Ψ : FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K))
    (Θ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K)
    {r₁ r₂ a b e : Polynomial K} (hr₂ : r₂ ≠ 0) (he : e ≠ 0)
    (hφ0 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 0)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X (0 : Fin 2)) r₁) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X (0 : Fin 2)) r₂))
    (hφ1 : φ.symm (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (X 1)) =
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X (0 : Fin 2)) a * X (1 : Fin 2) +
          Polynomial.aeval (X (0 : Fin 2)) b) /
      algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
        (Polynomial.aeval (X (0 : Fin 2)) e))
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
  let f₁ : Polynomial K := r₂ * e
  have hf₁ : f₁ ≠ 0 := mul_ne_zero hr₂ he
  let D : MvPolynomial (Fin 2) K := Polynomial.aeval (X (0 : Fin 2)) f₁
  let Ax : MvPolynomial (Fin 2) K := Polynomial.aeval (X (0 : Fin 2)) (r₁ * e)
  let Ay : MvPolynomial (Fin 2) K :=
    Polynomial.aeval (X (0 : Fin 2)) (r₂ * a) * X (1 : Fin 2) +
      Polynomial.aeval (X (0 : Fin 2)) (r₂ * b)
  have hD_ne : D ≠ 0 := fun h0 =>
    hf₁ (aeval_X_zero_injective (h0.trans
      (map_zero (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K))).symm))
  have hr₂_mv : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) r₂ ≠ 0 :=
    fun h0 => hr₂ (aeval_X_zero_injective (h0.trans
      (map_zero (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K))).symm))
  have he_mv : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) e ≠ 0 :=
    fun h0 => he (aeval_X_zero_injective (h0.trans
      (map_zero (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K))).symm))
  have hr₂F : am (Polynomial.aeval (X (0 : Fin 2)) r₂) ≠ 0 :=
    fun h0 => hr₂_mv (hinj (h0.trans (map_zero am).symm))
  have heF : am (Polynomial.aeval (X (0 : Fin 2)) e) ≠ 0 :=
    fun h0 => he_mv (hinj (h0.trans (map_zero am).symm))
  have hφ0' : φ.symm (am (X 0)) = am Ax / am D := by
    rw [hφ0]
    dsimp only [Ax, D, f₁]
    rw [map_mul, map_mul, map_mul, map_mul, mul_div_mul_right _ _ heF]
  have hφ1' : φ.symm (am (X 1)) = am Ay / am D := by
    rw [hφ1]
    dsimp only [Ay, D, f₁]
    have hnum : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (r₂ * a) *
        (X (1 : Fin 2) : MvPolynomial (Fin 2) K) +
        Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) (r₂ * b) =
        Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) r₂ *
          (Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) a *
            (X (1 : Fin 2) : MvPolynomial (Fin 2) K) +
            Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) b) := by
      simp only [map_mul]; ring
    rw [hnum, map_mul, map_mul, map_mul, mul_div_mul_left _ _ hr₂F]
  let g₁ : Polynomial K := (r₁.derivative * r₂ - r₁ * r₂.derivative) * r₂ * a * e ^ 2
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hJ_raw : numJac D Ax Ay = Polynomial.aeval (X (0 : Fin 2)) g₁ := by
    dsimp only [D, Ax, Ay, f₁, g₁]
    unfold numJac jacobianBracket
    simp only [map_add, Derivation.leibniz, pderiv_zero_aeval_X_zero, pderiv_one_aeval_X_zero,
      hp11, hp01, smul_eq_mul, mul_zero, zero_mul, add_zero, sub_zero, mul_one,
      pow_two, map_mul, map_sub]
    ring
  have hJD_ne : numJac D Ax Ay ≠ 0 := numJac_ne_zero_of_cremona φ hD_ne hφ0' hφ1'
  have hg₁ : g₁ ≠ 0 := fun h0 => hJD_ne (by
    rw [hJ_raw, h0, map_zero (Polynomial.aeval (R := K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K))])
  have hD_bi : D = Polynomial.aeval (X (0 : Fin 2)) f₁ *
      Polynomial.aeval (X (1 : Fin 2)) (1 : Polynomial K) := by
    rw [map_one, mul_one]
  have hJ_bi : numJac D Ax Ay =
      Polynomial.aeval (X (0 : Fin 2)) g₁ *
        Polynomial.aeval (X (1 : Fin 2)) (1 : Polynomial K) := by
    rw [hJ_raw, map_one, mul_one]
  exact not_isPlanarKellerPair_of_biFiberedWithAut_arbitrary_twoSided_cremona
    hwr hpar hu hprim φ Ψ Θ (f₂ := (1 : Polynomial K)) (g₂ := (1 : Polynomial K))
    hf₁ one_ne_zero hg₁ one_ne_zero hD_bi hJ_bi hφ0' hφ1' hF₁ hF₂

/-- Diagonal translation `(x, y) ↦ (x + 1, y + 1)` in `Aut(𝔸²_K)`. -/
noncomputable def speyerDiagonalTranslationAut (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![X 0 + 1, X 1 + 1])
    (MvPolynomial.aeval ![X 0 - 1, X 1 - 1])
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)
    (by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp)

/-- **Speyer 3-Stage Shifted-Pole `monomial ∘ translation ∘ monomial` Cremona Transformation**:
models the 2D analogue of Speyer's 5-step architecture
`(x, y) ↦ (x, x y) ↦ (x + 1, x y + 1) ↦ (γ, w) = (x + 1, (x + 1)(x y + 1))`, whose inverse sends
`(x, y) ↦ (γ - 1, (w - γ) / (γ (γ - 1)))` with common denominator `D = γ (γ - 1)`. -/
noncomputable def speyerThreeStageShiftedPoleCremona (K : Type*) [Field K] :
    FractionRing (MvPolynomial (Fin 2) K) ≃ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
  let M := laurentMonomialCremona K 1 0 1 1 (Or.inl (by norm_num))
  (M.trans (cremonaOfPolyAut (speyerDiagonalTranslationAut K))).trans M

/-- **Strict Separation Witness for `speyerThreeStageShiftedPoleCremona`**:
proves simultaneously that `φ = speyerThreeStageShiftedPoleCremona K`:
1. satisfies the exact affine `γ`-ruling de Jonquières hypotheses of
   `not_isPlanarKellerPair_of_gammaDeJonquieresAffineWithAut_arbitrary_postCremona` with
   shifted-pole denominator `e(γ) = γ (γ - 1)` (pole at `γ = 1 ≠ 0`, outside
   `DoubleInfinityExclusion.lean`);
2. has infinite center `ν_φ(y) = -1 < 0` (outside `ArbitraryCremonaExclusion.lean`);
3. has **odd** rational Jacobian order
   `(gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ) = -1` along `{γ = 0}`
   (strictly outside Section 1's parity exclusion!). -/
theorem speyerThreeStageShiftedPoleCremona_witness {K : Type*} [Field K] [CharZero K] :
    let am := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let φ := speyerThreeStageShiftedPoleCremona K
    let r₁ : Polynomial K := Polynomial.X - 1
    let r₂ : Polynomial K := 1
    let a : Polynomial K := 1
    let b : Polynomial K := -Polynomial.X
    let e : Polynomial K := Polynomial.X * (Polynomial.X - 1)
    let D : MvPolynomial (Fin 2) K := X 0 * (X 0 - 1)
    let Ax : MvPolynomial (Fin 2) K := X 0 * (X 0 - 1) ^ 2
    let Ay : MvPolynomial (Fin 2) K := X 1 - X 0
    r₂ ≠ 0 ∧ e ≠ 0 ∧ D ≠ 0 ∧
      φ.symm (am (X 0)) =
        am (Polynomial.aeval (X (0 : Fin 2)) r₁) /
          am (Polynomial.aeval (X (0 : Fin 2)) r₂) ∧
      φ.symm (am (X 1)) =
        am (Polynomial.aeval (X (0 : Fin 2)) a * X (1 : Fin 2) +
          Polynomial.aeval (X (0 : Fin 2)) b) /
          am (Polynomial.aeval (X (0 : Fin 2)) e) ∧
      transportedValuation φ (am (X 1)) = -1 ∧
      ¬ Even ((gammaOrdPoly (numJac D Ax Ay) : ℤ) - 3 * (gammaOrdPoly D : ℤ)) := by
  intro am φ r₁ r₂ a b e D Ax Ay
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) K)
    (FractionRing (MvPolynomial (Fin 2) K))
  have hr₂ : r₂ ≠ 0 := one_ne_zero
  have hXm1_ne : (Polynomial.X - 1 : Polynomial K) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : K)
  have he : e ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hXm1_ne
  have hX0_ne : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX0m1_ev : evalGammaZero (X 0 - 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    have h : evalGammaZero (X 0 - 1 : MvPolynomial (Fin 2) K) = -1 := by simp [evalGammaZero]
    rw [h]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨hX0m1_ne, hX0m1_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hX0m1_ev
  have hD_ne : D ≠ 0 := mul_ne_zero hX0_ne hX0m1_ne
  let M := laurentMonomialCremona K 1 0 1 1 (Or.inl (by norm_num))
  let TS := speyerDiagonalTranslationAut K
  have hM0 : M (am (X 0)) = am (X 0) := by
    rw [laurentMonomialCremona_X_zero, zpow_one, zpow_zero, mul_one]
  have hM1 : M (am (X 1)) = am (X 0 * X 1) := by
    rw [laurentMonomialCremona_X_one, zpow_one, zpow_one, map_mul]
  have hM_poly : ∀ P : MvPolynomial (Fin 2) K,
      M (am P) = am (MvPolynomial.aeval ![X 0, X 0 * X 1] P) := by
    let hom1 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      M.toAlgHom.comp (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K)))
    let hom2 : MvPolynomial (Fin 2) K →ₐ[K] FractionRing (MvPolynomial (Fin 2) K) :=
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K)
        (FractionRing (MvPolynomial (Fin 2) K))).comp
          (MvPolynomial.aeval ![X 0, X 0 * X 1])
    have heq : hom1 = hom2 := by
      apply MvPolynomial.algHom_ext; intro i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simpa [hom1, hom2, am] using hM0
      · simpa [hom1, hom2, am] using hM1
    exact fun P => congrArg (fun ψ => ψ P) heq
  have hφ_X0 : φ (am (X 0)) = am (X 0 + 1) := by
    change M (cremonaOfPolyAut TS (M (am (X 0)))) = _
    rw [hM0, cremonaOfPolyAut_algebraMap]
    have hTS0 : TS (X 0) = X 0 + 1 := by simp [TS, speyerDiagonalTranslationAut]
    rw [hTS0, hM_poly]; simp
  have hφ_X1 : φ (am (X 1)) = am ((X 0 + 1) * (X 0 * X 1 + 1)) := by
    change M (cremonaOfPolyAut TS (M (am (X 1)))) = _
    rw [hM1, cremonaOfPolyAut_algebraMap]
    have hTS_prod : TS (X 0 * X 1) = (X 0 + 1) * (X 1 + 1) := by
      simp [TS, speyerDiagonalTranslationAut]
    rw [hTS_prod, hM_poly]; simp
  have hsymm0 : φ.symm (am (X 0)) =
      am (Polynomial.aeval (X (0 : Fin 2)) r₁) / am (Polynomial.aeval (X (0 : Fin 2)) r₂) := by
    have hnum0 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) r₁ = X 0 - 1 := by
      dsimp only [r₁]; simp
    have hden0 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) r₂ = 1 := by
      dsimp only [r₂]; simp
    rw [hnum0, hden0, map_one, div_one]
    apply φ.injective
    rw [AlgEquiv.apply_symm_apply, map_sub, map_one, map_sub, map_one, hφ_X0, map_add, map_one]
    ring
  have hX0p1_ne : (X 0 + 1 : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h0
    have := congrArg evalGammaZero h0
    simp [evalGammaZero] at this
  have hprod_F_ne : am ((X 0 + 1) * X 0) ≠ 0 :=
    fun h0 => mul_ne_zero hX0p1_ne hX0_ne (hinj (h0.trans (map_zero am).symm))
  have hsymm1 : φ.symm (am (X 1)) =
      am (Polynomial.aeval (X (0 : Fin 2)) a * X (1 : Fin 2) +
        Polynomial.aeval (X (0 : Fin 2)) b) /
        am (Polynomial.aeval (X (0 : Fin 2)) e) := by
    have hnum1 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) a * X (1 : Fin 2) +
        Polynomial.aeval (X (0 : Fin 2)) b = X 1 - X 0 := by
      dsimp only [a, b]; simp [sub_eq_add_neg]
    have hden1 : Polynomial.aeval (X (0 : Fin 2) : MvPolynomial (Fin 2) K) e =
        X 0 * (X 0 - 1) := by
      dsimp only [e]; simp
    rw [hnum1, hden1]
    apply φ.injective
    rw [AlgEquiv.apply_symm_apply, map_div₀, map_sub, map_sub,
      map_mul, map_mul, map_sub, map_one, map_sub, map_one, hφ_X0, hφ_X1]
    have hden_eq : am (X 0 + 1) * (am (X 0 + 1) - 1) = am ((X 0 + 1) * X 0) := by
      rw [map_mul, map_add, map_one]; ring
    rw [hden_eq, eq_div_iff hprod_F_ne, ← map_mul, ← map_sub]
    congr 1
    ring
  have hsymm1_D : φ.symm (am (X 1)) = am Ay / am D := by
    rw [hsymm1]
    dsimp only [a, b, e, Ay, D]
    simp only [map_one, one_mul, map_neg, Polynomial.aeval_X, ← sub_eq_add_neg, map_mul, map_sub]
  have hAy_ev : evalGammaZero Ay ≠ 0 := by
    dsimp only [Ay]
    have h : evalGammaZero (X 1 - X 0 : MvPolynomial (Fin 2) K) = Polynomial.X := by
      simp [evalGammaZero]
    rw [h]; exact Polynomial.X_ne_zero
  obtain ⟨hAy_ne, hAy_ord⟩ := evalGammaZero_ne_zero_iff_gammaOrdPoly_eq_zero.mp hAy_ev
  have hord_D : gammaOrdPoly D = 1 := by
    dsimp only [D]
    rw [gammaOrdPoly_mul hX0_ne hX0m1_ne, gammaOrdPoly_X_zero, hX0m1_ord]
  have hv1 : transportedValuation φ (am (X 1)) = -1 := by
    unfold transportedValuation
    rw [gammaValuation_eq_sub hAy_ne hD_ne hsymm1_D, hAy_ord, hord_D]
    norm_num
  have hp00 : pderiv (0 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp11 : pderiv (1 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 1 := by simp [pderiv_X]
  have hp01 : pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hp10 : pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) K) = 0 := by simp [pderiv_X]
  have hJ_eq : numJac D Ax Ay = (X 0) ^ 2 * (X 0 - 1) ^ 2 := by
    dsimp only [D, Ax, Ay]
    unfold numJac jacobianBracket
    simp only [pow_two, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero,
      hp00, hp11, hp01, hp10, smul_eq_mul]
    ring
  have hord_J : gammaOrdPoly (numJac D Ax Ay) = 2 := by
    rw [hJ_eq, gammaOrdPoly_mul (pow_ne_zero 2 hX0_ne) (pow_ne_zero 2 hX0m1_ne),
      pow_two, gammaOrdPoly_mul hX0_ne hX0_ne, gammaOrdPoly_X_zero,
      pow_two, gammaOrdPoly_mul hX0m1_ne hX0m1_ne, hX0m1_ord]
  refine ⟨hr₂, he, hD_ne, hsymm0, hsymm1, hv1, ?_⟩
  rw [hord_J, hord_D]
  rintro ⟨k, hk⟩
  omega

end BiFiberedAndGammaDeJonquieresTwoSidedExclusion

end TruthMines.PlanarJacobianCremona
