/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 4D Bivector Conformal Cross-Ratio 4-Cycle Positivity, Reference-Followed Two-Frame Source-RG Coordinate Dichotomy, and Derivative-Free Josephson Stopping-Coupling Exclusion

This module establishes three foundational pillars across the continuum 4-point non-Gaussianity
front, the nonlinear two-frame source renormalization-group front, and the intermediate-coupling
finite-stopping-coupling exclusion front of four-dimensional pure Yang–Mills theory
(Osterwalder–Seiler, *Ann. Physics* **110** (1978), 440–471; Bałaban, *Commun. Math. Phys.*
**109** (1987), 249–301; Borgs–Seiler, *Commun. Math. Phys.* **91** (1983), 329–380;
Tomboulis–Yaffe, *Commun. Math. Phys.* **100** (1985), 313–341):

1. **Exact 4D Exterior-Bivector Conformal Cross-Ratio 4-Cycle Trace (`Lemma 1`), 4D Ptolemy Bound,
   Pythagorean Rational Sharpness Witness (`α / β = 5000000 / 1003251`), & All-Three-Cycle Wick
   Kernel Bound (`Lemma 5`)**:
   - Constructs the exact `4 × 4` Householder reflection `householder4 v = I₄ - 2 v vᵀ / ‖v‖²`
     and `6 × 6` exterior-square bivector propagator matrix `bivector6 M = Λ² M`, proves
     Cauchy–Binet multiplicativity `bivector6 (M N) = bivector6 M · bivector6 N`, orthogonality
     preservation, and `Tr₆(Λ² P) = ((Tr₄ P)² - Tr₄(P²)) / 2`, and proves **unconditionally for
     every quadruple `x₀, x₁, x₂, x₃ ∈ ℝ⁴` with nonzero cycle edges** via `3 × 3` Gram reduction:
     `Tr₆(Q_{x₁-x₀} Q_{x₂-x₁} Q_{x₃-x₂} Q_{x₀-x₃}) = 2 (B² - A² - C²)² / (A² C²) - 2 = 8 u² - 2`,
     where `A = ‖x₁ - x₀‖ ‖x₃ - x₂‖`, `B = ‖x₂ - x₀‖ ‖x₃ - x₁‖`, `C = ‖x₃ - x₀‖ ‖x₂ - x₁‖`,
     and `u = (B² - A² - C²) / (2 A C)`.
   - Deduces 4D Ptolemy's inequality `|B² - A² - C²| ≤ 2 A C` (`B ≤ A + C`) directly from
     `Tr₆(Q) ≤ 6` on `O(6)`, constructs an exact Pythagorean rational boundary counterexample in
     `ℚ⁴ ⊂ ℝ⁴` at `t = 1003251 / 5000000` (`α / β = 5000000 / 1003251 > 4.9837976`) with strictly
     negative 4-cycle trace `T_{0123} < 0`, and proves the all-three-cycle combined Wick kernel
     inequality `T_{0123}/(A⁴ C⁴) + T_{0132}/(A⁴ B⁴) + T_{0213}/(B⁴ C⁴) ≥ 8 / (3 (A C)³ B²)`
     across the entire cone `u ≥ 1 / 2` together with rational tree-cumulant lower bounds at
     `(α, β) = (5 / 3, 1 / 3)`.

2. **Two-Loop Nonlinear Marginal Source Response, Fixed-`b_m` vs. Reference-Followed Action-Shape
   Coordinate Dichotomy, & Closed-Form Two-Frame RG Recursion**:
   - Proves pairwise-disjoint support vanishing of all mixed off-diagonal derivatives of arbitrary
     local source counterterms `∑_x c_k(J(x))`, alongside the exact two-loop ODE quadratic marginal
     source response `∂_b² B_ℓ(b) = β₁ f(B_ℓ) (b - B_ℓ)(b + B_ℓ) / (f(b)² B_ℓ² b²) ≠ 0`.
   - Resolves the `O(b_m⁻² x_m)` structural coordinate requirement: proves that fixed-`b_m`
     coordinates suffer a classical `1`-homogeneous marginal-to-irrelevant leak
     `|Δw'| = (‖I'‖ / b_m) |Δv|` violating `O(b_m⁻² |Δv|)`, whereas reference-followed action-shape
     coordinates `A^{(r)} = v^{(r)} (S_{ref,m} + w^{(r)})` cancel the classical `Δv` leak
     identically by `1`-homogeneity while `0`-homogeneous `1`-loop action shifts produce
     `|Γ₁(S₁)/v₁ - Γ₁(S₂)/v₂| ≤ (2 L₁ / b_m) ‖w₁ - w₂‖ + (4 M₁ / b_m²) |v₁ - v₂|`.
   - Solves the coupled two-frame recursion `y_{m+1} ≤ (λ + C₁/b_m) y_m + (C₂/b_m²) x_m`,
     `x_m ≤ K b_m (y_m + μ^m)` in closed form for both `Λ ≠ μ` and resonant `Λ = μ`, establishing
     uniform `O(ν^M)` and `O(b_M ν^M)` decay for every `ν ∈ (max(Λ, μ), 1)`.

3. **Derivative-Free Convex Secant Josephson Speed-Limit Inequality, `1525 / 11993 > 0.12715`
   Simultaneous Endpoint Exclusion, Sharp `exp(-12 |t|)` Exponential-Tilt Variance Persistence,
   & Local-Certificate SDP Floor**:
   - Proves the Rényi-2 / doubling-defect speed-limit inequality
     `α(β₀) - (1 + 1/k) α(β₀ - δ) ≤ 2 L⁴ δ (F'_{L,+}(β₀) - F'_{L,-}(β₀ - (1 + k) δ))`
     purely from convex secant monotonicity without `C¹` differentiability or integration.
   - Certifies the simultaneous Case I + Case II stopping-coupling exclusion threshold
     `(0.121 - 0.060) / (2 · 0.23986) = 1525 / 11993 > 12715 / 100000 > 0.127`, the finite-box
     certificate step `Δb ≤ 29 / (24000 L⁴) > 0.00120 / L⁴`, the Josephson scaling law
     `d ν ≥ 2 - a`, the Case I kink variance lower bound `sup V_L ≥ κ² / (8 A_L)`, the sharp
     variational exponential-tilt variance persistence `Var_{p_t}(X) ≥ exp(-2 M |t|) Var_p(X)`
     (`exp(-12 |t|)` for `X ∈ [-6, 6]`), and the `2 |α'_L(β)| / L⁴` local-certificate SDP floor.
-/

public section

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld

/-! ## Section 1: 4D Bivector Conformal Cross-Ratio 4-Cycle Trace, Ptolemy Bound, & All-Three-Cycle Wick Bound -/

/-- Explicit 3-term sum on `Fin 3 → ℝ` for instantaneous polynomial normalization. -/
public def sumFin3 (f : Fin 3 → ℝ) : ℝ :=
  f 0 + f 1 + f 2

/-- Explicit 4-term sum on `Fin 4 → ℝ` for instantaneous polynomial normalization. -/
public def sumFin4 (f : Fin 4 → ℝ) : ℝ :=
  f 0 + f 1 + f 2 + f 3

/-- Explicit 6-term sum on `Fin 6 → ℝ` for instantaneous polynomial normalization. -/
public def sumFin6 (f : Fin 6 → ℝ) : ℝ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

/-- Euclidean inner product on `ℝ⁴` (`Fin 4 → ℝ`). -/
public def dot4 (u v : Fin 4 → ℝ) : ℝ :=
  sumFin4 fun i => u i * v i

/-- Squared Euclidean norm `‖v‖²` on `ℝ⁴`. -/
public def normSq4 (v : Fin 4 → ℝ) : ℝ :=
  dot4 v v

/-- Vector subtraction on `ℝ⁴`. -/
public def sub4 (u v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => u i - v i

/-- `4 × 4` matrix multiplication. -/
public def matMul4 (M N : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => sumFin4 fun k => M i k * N k j

/-- `4 × 4` matrix trace. -/
public def trace4 (M : Fin 4 → Fin 4 → ℝ) : ℝ :=
  sumFin4 fun i => M i i

/-- `4 × 4` Householder reflection `I₄ - 2 v vᵀ / ‖v‖²`. -/
public noncomputable def householder4 (v : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j => (if i.val = j.val then 1 else 0) - 2 * (v i * v j) / normSq4 v

/-- Enumeration of the `6` oriented coordinate-plane bivector basis pairs `(μ, ν)` (`0 ≤ μ < ν < 4`):
`0 ↦ (0,1)`, `1 ↦ (0,2)`, `2 ↦ (0,3)`, `3 ↦ (1,2)`, `4 ↦ (1,3)`, `5 ↦ (2,3)`. -/
public def bivectorPair (r : Fin 6) : Fin 4 × Fin 4 :=
  if r.val = 0 then (0, 1)
  else if r.val = 1 then (0, 2)
  else if r.val = 2 then (0, 3)
  else if r.val = 3 then (1, 2)
  else if r.val = 4 then (1, 3)
  else (2, 3)

/-- `6 × 6` exterior-square matrix `Λ² M` of a `4 × 4` linear operator `M`. For `M = householder4 v`,
`bivector6 (householder4 v)` is the tensor structure `Q_v` of the 4D free field-strength covariance. -/
public def bivector6 (M : Fin 4 → Fin 4 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  fun r s =>
    let p := bivectorPair r
    let q := bivectorPair s
    M p.1 q.1 * M p.2 q.2 - M p.1 q.2 * M p.2 q.1

/-- `6 × 6` matrix multiplication. -/
public def matMul6 (Q R : Fin 6 → Fin 6 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  fun r s => sumFin6 fun k => Q r k * R k s

/-- `6 × 6` matrix trace. -/
public def trace6 (Q : Fin 6 → Fin 6 → ℝ) : ℝ :=
  sumFin6 fun r => Q r r

/-- Cauchy–Binet functoriality `Λ²(M N) = (Λ² M)(Λ² N)` on `6 × 6` exterior-square matrices. -/
public theorem bivector6_mul (M N : Fin 4 → Fin 4 → ℝ) (r s : Fin 6) :
    matMul6 (bivector6 M) (bivector6 N) r s = bivector6 (matMul4 M N) r s := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
    rcases r with ⟨rv, hrv⟩
    have : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by
    rcases s with ⟨sv, hsv⟩
    have : sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 ∨ sv = 4 ∨ sv = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp [matMul6, bivector6, bivectorPair, matMul4, sumFin6, sumFin4]
      ring

/-- Exterior-square trace identity `Tr₆(Λ² P) = ((Tr₄ P)² - Tr₄(P²)) / 2`. -/
public theorem trace6_bivector6 (P : Fin 4 → Fin 4 → ℝ) :
    trace6 (bivector6 P) = ((trace4 P) ^ 2 - trace4 (matMul4 P P)) / 2 := by
  dsimp [trace6, bivector6, bivectorPair, trace4, matMul4, sumFin6, sumFin4]
  ring

/-- Orthogonality of `householder4 v` whenever `normSq4 v > 0`. -/
public theorem householder4_orthogonal {v : Fin 4 → ℝ} (hv : 0 < normSq4 v) (i j : Fin 4) :
    sumFin4 (fun k => householder4 v k i * householder4 v k j) = if i.val = j.val then 1 else 0 := by
  have hv_ne : normSq4 v ≠ 0 := ne_of_gt hv
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    rcases j with ⟨jv, hjv⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    · dsimp [householder4, sumFin4]
      field_simp [hv_ne]
      dsimp [normSq4, dot4, sumFin4]
      ring

/-- `4 × 4` matrix transpose and identity. -/
private def transpose4 (M : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ := fun i j => M j i
private def id4 : Fin 4 → Fin 4 → ℝ := fun i j => if i.val = j.val then 1 else 0

/-- Orthogonality is preserved under `matMul4`, and every orthogonal `4 × 4` matrix `P` has
`trace6 (bivector6 P) ≤ 6` (and `-6 ≤ trace6 (bivector6 P)`). -/
private theorem trace6_bivector6_le_six_of_orthogonal
    {P : Fin 4 → Fin 4 → ℝ}
    (horth : matMul4 (transpose4 P) P = id4) :
    trace6 (bivector6 P) ≤ 6 := by
  have htrans : ∀ r k : Fin 6, bivector6 (transpose4 P) r k = bivector6 P k r := by
    intro r k
    dsimp [bivector6, transpose4]
    ring
  have hdiag_le : ∀ r : Fin 6, bivector6 P r r ≤ 1 := by
    intro r
    have hcol : sumFin6 (fun k => (bivector6 P k r) ^ 2) = 1 := by
      have h1 : sumFin6 (fun k => (bivector6 P k r) ^ 2) =
          matMul6 (bivector6 (transpose4 P)) (bivector6 P) r r := by
        dsimp [matMul6, sumFin6]
        simp only [htrans]
        ring
      rw [h1, bivector6_mul, horth]
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        rcases r with ⟨rv, hrv⟩
        have : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp [bivector6, bivectorPair, id4]; norm_num
    have hsq_le : (bivector6 P r r) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (bivector6 P 0 r) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (bivector6 P 1 r) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (bivector6 P 2 r) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (bivector6 P 3 r) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (bivector6 P 4 r) ^ 2 := sq_nonneg _
      have h5 : 0 ≤ (bivector6 P 5 r) ^ 2 := sq_nonneg _
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by
        rcases r with ⟨rv, hrv⟩
        have : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3 ∨ rv = 4 ∨ rv = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      dsimp [sumFin6] at hcol
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
    nlinarith [sq_nonneg (bivector6 P r r - 1), sq_nonneg (bivector6 P r r + 1)]
  unfold trace6 sumFin6
  linarith [hdiag_le 0, hdiag_le 1, hdiag_le 2, hdiag_le 3, hdiag_le 4, hdiag_le 5]

private theorem matMul4_orthogonal
    {M N : Fin 4 → Fin 4 → ℝ}
    (hM : matMul4 (transpose4 M) M = id4)
    (hN : matMul4 (transpose4 N) N = id4) :
    matMul4 (transpose4 (matMul4 M N)) (matMul4 M N) = id4 := by
  have hassoc : ∀ A B C : Fin 4 → Fin 4 → ℝ,
      matMul4 (matMul4 A B) C = matMul4 A (matMul4 B C) := by
    intro A B C
    funext i j
    dsimp [matMul4, sumFin4]
    ring
  have htr_mul : transpose4 (matMul4 M N) = matMul4 (transpose4 N) (transpose4 M) := by
    funext i j
    dsimp [transpose4, matMul4, sumFin4]
    ring
  have hid_left : ∀ A : Fin 4 → Fin 4 → ℝ, matMul4 id4 A = A := by
    intro A
    funext i j
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      rcases i with ⟨iv, hiv⟩
      have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    rcases hi with rfl | rfl | rfl | rfl <;>
      · dsimp [matMul4, id4, sumFin4]; ring
  rw [htr_mul, hassoc, ← hassoc (transpose4 M) M N, hM, hid_left, hN]

/-! ### `3 × 3` Gram Subspace Reduction for Zero-Sum 4-Cycles -/

private def basisVec3 (a b c : Fin 4 → ℝ) (p : Fin 3) : Fin 4 → ℝ :=
  if p.val = 0 then a else if p.val = 1 then b else c

private def gram3 (a b c : Fin 4 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun p q => dot4 (basisVec3 a b c p) (basisVec3 a b c q)

private def matMul3 (A B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun p q => sumFin3 fun r => A p r * B r q

private def matAdd3 (A B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun p q => A p q + B p q

private def id3 : Fin 3 → Fin 3 → ℝ := fun p q => if p.val = q.val then 1 else 0

private def trace3 (A : Fin 3 → Fin 3 → ℝ) : ℝ := sumFin3 fun p => A p p

/-- `4 × 4` operator `I₄ + U H Uᵀ` supported on `span(a, b, c) ⊂ ℝ⁴`. -/
private def span3Op (a b c : Fin 4 → ℝ) (H : Fin 3 → Fin 3 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i j =>
    (if i.val = j.val then 1 else 0) +
      sumFin3 fun p => sumFin3 fun q => basisVec3 a b c p i * H p q * basisVec3 a b c q j

private def composeH3 (G H1 H2 : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  matAdd3 H1 (matAdd3 H2 (matMul3 H1 (matMul3 G H2)))

private theorem span3Op_mul (a b c : Fin 4 → ℝ) (H1 H2 : Fin 3 → Fin 3 → ℝ) :
    matMul4 (span3Op a b c H1) (span3Op a b c H2) =
      span3Op a b c (composeH3 (gram3 a b c) H1 H2) := by
  funext i j
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    rcases i with ⟨iv, hiv⟩
    have : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
    rcases j with ⟨jv, hjv⟩
    have : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    · dsimp [matMul4, span3Op, composeH3, matAdd3, matMul3, gram3, dot4, basisVec3, sumFin4, sumFin3]
      ring

private theorem trace4_span3Op (a b c : Fin 4 → ℝ) (H : Fin 3 → Fin 3 → ℝ) :
    trace4 (span3Op a b c H) = 1 + trace3 (matAdd3 id3 (matMul3 H (gram3 a b c))) := by
  dsimp [trace4, span3Op, trace3, matAdd3, id3, matMul3, gram3, dot4, basisVec3, sumFin4, sumFin3]
  ring

private theorem span3_factor_compose (G H1 H2 : Fin 3 → Fin 3 → ℝ) :
    matAdd3 id3 (matMul3 (composeH3 G H1 H2) G) =
      matMul3 (matAdd3 id3 (matMul3 H1 G)) (matAdd3 id3 (matMul3 H2 G)) := by
  funext p q
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
    rcases p with ⟨pv, hpv⟩
    have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
    rcases q with ⟨qv, hqv⟩
    have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
    · dsimp [composeH3, matAdd3, matMul3, id3, sumFin3]; ring

private def scaleId3 (s : ℝ) (p q : Fin 3) : ℝ :=
  if p.val = q.val then s else 0

private def det3 (A : Fin 3 → Fin 3 → ℝ) : ℝ :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

private def adj3 (A : Fin 3 → Fin 3 → ℝ) (p q : Fin 3) : ℝ :=
  if p.val = 0 then
    if q.val = 0 then A 1 1 * A 2 2 - A 1 2 * A 2 1
    else if q.val = 1 then -(A 0 1 * A 2 2 - A 0 2 * A 2 1)
    else A 0 1 * A 1 2 - A 0 2 * A 1 1
  else if p.val = 1 then
    if q.val = 0 then -(A 1 0 * A 2 2 - A 1 2 * A 2 0)
    else if q.val = 1 then A 0 0 * A 2 2 - A 0 2 * A 2 0
    else -(A 0 0 * A 1 2 - A 0 2 * A 1 0)
  else
    if q.val = 0 then A 1 0 * A 2 1 - A 1 1 * A 2 0
    else if q.val = 1 then -(A 0 0 * A 2 1 - A 0 1 * A 2 0)
    else A 0 0 * A 1 1 - A 0 1 * A 1 0

private theorem matMul3_assoc (A B C : Fin 3 → Fin 3 → ℝ) :
    matMul3 (matMul3 A B) C = matMul3 A (matMul3 B C) := by
  funext p q; dsimp [matMul3, sumFin3]; ring

private theorem matMul3_scaleId3_left (s : ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    matMul3 (scaleId3 s) A = fun p q => s * A p q := by
  funext p q
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
    rcases p with ⟨pv, hpv⟩
    have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hp with rfl | rfl | rfl <;> · dsimp [matMul3, scaleId3, sumFin3]; ring

private theorem matMul3_scaleId3_right (A : Fin 3 → Fin 3 → ℝ) (s : ℝ) :
    matMul3 A (scaleId3 s) = fun p q => A p q * s := by
  funext p q
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
    rcases q with ⟨qv, hqv⟩
    have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hq with rfl | rfl | rfl <;> · dsimp [matMul3, scaleId3, sumFin3]; ring

private theorem matMul3_smul_left (s : ℝ) (A B : Fin 3 → Fin 3 → ℝ) :
    matMul3 (fun p q => s * A p q) B = fun p q => s * matMul3 A B p q := by
  funext p q; dsimp [matMul3, sumFin3]; ring

private theorem det3_mul (A B : Fin 3 → Fin 3 → ℝ) :
    det3 (matMul3 A B) = det3 A * det3 B := by
  dsimp [det3, matMul3, sumFin3]; ring

private theorem matMul3_adj3_right (A : Fin 3 → Fin 3 → ℝ) :
    matMul3 A (adj3 A) = scaleId3 (det3 A) := by
  funext p q
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
    rcases p with ⟨pv, hpv⟩
    have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
    rcases q with ⟨qv, hqv⟩
    have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    · dsimp [matMul3, adj3, scaleId3, det3, sumFin3]; ring

private theorem trace3_sq_eq_sub_two_adj3 (A : Fin 3 → Fin 3 → ℝ) :
    trace3 (matMul3 A A) = (trace3 A) ^ 2 - 2 * trace3 (adj3 A) := by
  dsimp [trace3, matMul3, adj3, sumFin3]; ring

private def gramMat3 (aa bb cc ab ac bc : ℝ) (p q : Fin 3) : ℝ :=
  if p.val = 0 then (if q.val = 0 then aa else if q.val = 1 then ab else ac)
  else if p.val = 1 then (if q.val = 0 then ab else if q.val = 1 then bb else bc)
  else (if q.val = 0 then ac else if q.val = 1 then bc else cc)

private def reflMa (aa bb cc ab ac bc : ℝ) (p q : Fin 3) : ℝ :=
  (if p.val = q.val then aa else 0) -
    (if p.val = 0 then 2 * gramMat3 aa bb cc ab ac bc 0 q else 0)

private def reflMb (aa bb cc ab ac bc : ℝ) (p q : Fin 3) : ℝ :=
  (if p.val = q.val then bb else 0) -
    (if p.val = 1 then 2 * gramMat3 aa bb cc ab ac bc 1 q else 0)

private def reflMc (aa bb cc ab ac bc : ℝ) (p q : Fin 3) : ℝ :=
  (if p.val = q.val then cc else 0) -
    (if p.val = 2 then 2 * gramMat3 aa bb cc ab ac bc 2 q else 0)

private def reflMd (aa bb cc ab ac bc dd : ℝ) (p q : Fin 3) : ℝ :=
  (if p.val = q.val then dd else 0) -
    2 * (gramMat3 aa bb cc ab ac bc 0 q +
         gramMat3 aa bb cc ab ac bc 1 q +
         gramMat3 aa bb cc ab ac bc 2 q)

private theorem refl_four_cycle_trace_identities
    (aa bb cc ab ac bc dd : ℝ)
    (hdd : dd = aa + bb + cc + 2 * (ab + ac + bc))
    (hD_ne : aa * bb * cc * dd ≠ 0) :
    let Ma := reflMa aa bb cc ab ac bc
    let Mb := reflMb aa bb cc ab ac bc
    let Mc := reflMc aa bb cc ab ac bc
    let Md := reflMd aa bb cc ab ac bc dd
    let M := matMul3 (matMul3 (matMul3 Ma Mb) Mc) Md
    let D := aa * bb * cc * dd
    D + trace3 M = ((aa + 2 * ab + bb) * (bb + 2 * bc + cc) - aa * cc - dd * bb) ^ 2 ∧
    trace3 (matMul3 M M) = (trace3 M) ^ 2 - 2 * D * trace3 M := by
  intro Ma Mb Mc Md M D
  have hMa_sq : matMul3 Ma Ma = scaleId3 (aa ^ 2) := by
    funext p q
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
      rcases p with ⟨pv, hpv⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases q with ⟨qv, hqv⟩
      have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      · dsimp [Ma, reflMa, gramMat3, matMul3, scaleId3, sumFin3]; ring
  have hMb_sq : matMul3 Mb Mb = scaleId3 (bb ^ 2) := by
    funext p q
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
      rcases p with ⟨pv, hpv⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases q with ⟨qv, hqv⟩
      have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      · dsimp [Mb, reflMb, gramMat3, matMul3, scaleId3, sumFin3]; ring
  have hMc_sq : matMul3 Mc Mc = scaleId3 (cc ^ 2) := by
    funext p q
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
      rcases p with ⟨pv, hpv⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases q with ⟨qv, hqv⟩
      have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      · dsimp [Mc, reflMc, gramMat3, matMul3, scaleId3, sumFin3]; ring
  have hMd_sq : matMul3 Md Md = scaleId3 (dd ^ 2) := by
    funext p q
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
      rcases p with ⟨pv, hpv⟩
      have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
      rcases q with ⟨qv, hqv⟩
      have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      · dsimp [Md, reflMd, gramMat3, matMul3, scaleId3, sumFin3]; rw [hdd]; ring
  have hdetMa : det3 Ma = -(aa ^ 3) := by
    dsimp [Ma, reflMa, gramMat3, det3]; ring
  have hdetMb : det3 Mb = -(bb ^ 3) := by
    dsimp [Mb, reflMb, gramMat3, det3]; ring
  have hdetMc : det3 Mc = -(cc ^ 3) := by
    dsimp [Mc, reflMc, gramMat3, det3]; ring
  have hdetMd : det3 Md = -(dd ^ 3) := by
    dsimp [Md, reflMd, gramMat3, det3]; rw [hdd]; ring
  have hdetM : det3 M = D ^ 3 := by
    dsimp only [M, D]
    rw [det3_mul, det3_mul, det3_mul, hdetMa, hdetMb, hdetMc, hdetMd]
    ring
  let Mrev := matMul3 (matMul3 (matMul3 Md Mc) Mb) Ma
  have hMrevM : matMul3 Mrev M = scaleId3 (D ^ 2) := by
    have h1 : matMul3 Ma (matMul3 Ma (matMul3 Mb (matMul3 Mc Md))) =
        fun p q => aa ^ 2 * matMul3 Mb (matMul3 Mc Md) p q := by
      rw [← matMul3_assoc Ma Ma, hMa_sq, matMul3_scaleId3_left]
    have h2 : matMul3 Mb (fun p q => aa ^ 2 * matMul3 Mb (matMul3 Mc Md) p q) =
        fun p q => aa ^ 2 * (bb ^ 2 * matMul3 Mc Md p q) := by
      have hsm : matMul3 Mb (fun p q => aa ^ 2 * matMul3 Mb (matMul3 Mc Md) p q) =
          fun p q => aa ^ 2 * matMul3 Mb (matMul3 Mb (matMul3 Mc Md)) p q := by
        funext p q; dsimp [matMul3, sumFin3]; ring
      rw [hsm, ← matMul3_assoc Mb Mb, hMb_sq]
      funext p q; rw [congrFun (congrFun (matMul3_scaleId3_left (bb ^ 2) (matMul3 Mc Md)) p) q]
    have h3 : matMul3 Mc (fun p q => aa ^ 2 * (bb ^ 2 * matMul3 Mc Md p q)) =
        fun p q => aa ^ 2 * (bb ^ 2 * (cc ^ 2 * Md p q)) := by
      have hsm : matMul3 Mc (fun p q => aa ^ 2 * (bb ^ 2 * matMul3 Mc Md p q)) =
          fun p q => aa ^ 2 * (bb ^ 2 * matMul3 Mc (matMul3 Mc Md) p q) := by
        funext p q; dsimp [matMul3, sumFin3]; ring
      rw [hsm, ← matMul3_assoc Mc Mc, hMc_sq]
      funext p q; rw [congrFun (congrFun (matMul3_scaleId3_left (cc ^ 2) Md) p) q]
    have h4 : matMul3 Md (fun p q => aa ^ 2 * (bb ^ 2 * (cc ^ 2 * Md p q))) =
        scaleId3 (D ^ 2) := by
      have hsm : matMul3 Md (fun p q => aa ^ 2 * (bb ^ 2 * (cc ^ 2 * Md p q))) =
          fun p q => aa ^ 2 * (bb ^ 2 * (cc ^ 2 * matMul3 Md Md p q)) := by
        funext p q; dsimp [matMul3, sumFin3]; ring
      rw [hsm, hMd_sq]
      funext p q
      by_cases h : p.val = q.val
      · dsimp [scaleId3, D]; simp only [h, ↓reduceIte]; ring
      · dsimp [scaleId3, D]; simp only [h, ↓reduceIte, mul_zero]
    calc matMul3 Mrev M
        = matMul3 Md (matMul3 Mc (matMul3 Mb
            (matMul3 Ma (matMul3 Ma (matMul3 Mb (matMul3 Mc Md)))))) := by
          dsimp only [Mrev, M]
          simp only [matMul3_assoc]
      _ = scaleId3 (D ^ 2) := by rw [h1, h2, h3, h4]
  have hadj_eq : ∀ p q, D ^ 2 * adj3 M p q = Mrev p q * D ^ 3 := by
    intro p q
    have hL : matMul3 (matMul3 Mrev M) (adj3 M) p q = D ^ 2 * adj3 M p q := by
      rw [hMrevM, matMul3_scaleId3_left]
    have hR : matMul3 Mrev (matMul3 M (adj3 M)) p q = Mrev p q * D ^ 3 := by
      rw [matMul3_adj3_right, hdetM, matMul3_scaleId3_right]
    rw [← hL, matMul3_assoc, hR]
  have htr_adj : trace3 (adj3 M) = D * trace3 Mrev := by
    have hsum : D ^ 2 * trace3 (adj3 M) = D ^ 2 * (D * trace3 Mrev) := by
      dsimp [trace3, sumFin3]
      have h0 := hadj_eq 0 0
      have h1 := hadj_eq 1 1
      have h2 := hadj_eq 2 2
      linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hD_ne) hsum
  have htr_rev : trace3 Mrev = trace3 M := by
    dsimp [Mrev, M, Ma, Mb, Mc, Md, reflMa, reflMb, reflMc, reflMd, gramMat3,
      trace3, matMul3, sumFin3]
    ring
  have hpoly1 :
      D + trace3 M = ((aa + 2 * ab + bb) * (bb + 2 * bc + cc) - aa * cc - dd * bb) ^ 2 := by
    dsimp [D, M, Ma, Mb, Mc, Md, reflMa, reflMb, reflMc, reflMd, gramMat3,
      trace3, matMul3, sumFin3]
    rw [hdd]
    ring
  refine ⟨hpoly1, ?_⟩
  rw [trace3_sq_eq_sub_two_adj3, htr_adj, htr_rev]
  ring

private theorem normSq4_nonneg (v : Fin 4 → ℝ) : 0 ≤ normSq4 v := by
  dsimp [normSq4, dot4, sumFin4]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private theorem ptolemy_from_trace_le_six
    (A2 B2 C2 tQ : ℝ)
    (hA2 : 0 ≤ A2) (hB2 : 0 ≤ B2) (hC2 : 0 ≤ C2) (hAC : 0 < A2 * C2)
    (htr : tQ = 2 * (B2 - A2 - C2) ^ 2 / (A2 * C2) - 2)
    (hle6 : tQ ≤ 6) :
    (B2 - A2 - C2) ^ 2 ≤ 4 * A2 * C2 ∧
    Real.sqrt B2 ≤ Real.sqrt A2 + Real.sqrt C2 := by
  have h1 : 2 * (B2 - A2 - C2) ^ 2 / (A2 * C2) ≤ 8 := by linarith
  rw [div_le_iff₀ hAC] at h1
  have hptol_sq : (B2 - A2 - C2) ^ 2 ≤ 4 * A2 * C2 := by linarith
  refine ⟨hptol_sq, ?_⟩
  have hAC_sqrt : Real.sqrt A2 * Real.sqrt C2 = Real.sqrt (A2 * C2) :=
    (Real.sqrt_mul hA2 C2).symm
  have habs_le : B2 - A2 - C2 ≤ 2 * Real.sqrt (A2 * C2) := by
    have hsq : (2 * Real.sqrt (A2 * C2)) ^ 2 = 4 * A2 * C2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hAC)]; ring
    nlinarith [sq_nonneg (B2 - A2 - C2 - 2 * Real.sqrt (A2 * C2)),
      sq_nonneg (B2 - A2 - C2 + 2 * Real.sqrt (A2 * C2)),
      Real.sqrt_nonneg (A2 * C2)]
  have hrhs_sq : (Real.sqrt A2 + Real.sqrt C2) ^ 2 =
      A2 + C2 + 2 * Real.sqrt (A2 * C2) := by
    calc
      (Real.sqrt A2 + Real.sqrt C2) ^ 2 =
        (Real.sqrt A2) ^ 2 + (Real.sqrt C2) ^ 2 + 2 * (Real.sqrt A2 * Real.sqrt C2) := by ring
      _ = A2 + C2 + 2 * Real.sqrt (A2 * C2) := by
        rw [Real.sq_sqrt hA2, Real.sq_sqrt hC2, hAC_sqrt]
  have hB2_le : (Real.sqrt B2) ^ 2 ≤ (Real.sqrt A2 + Real.sqrt C2) ^ 2 := by
    rw [Real.sq_sqrt hB2, hrhs_sq]; linarith
  have hrhs_nn : 0 ≤ Real.sqrt A2 + Real.sqrt C2 :=
    add_nonneg (Real.sqrt_nonneg A2) (Real.sqrt_nonneg C2)
  nlinarith [Real.sqrt_nonneg B2]

/-- **Exact 4D Bivector Conformal Cross-Ratio 4-Cycle Trace Formula (`Lemma 1`)**:
For every four points `x0, x1, x2, x3 ∈ ℝ⁴` whose four cycle edge vectors
`a = x1 - x0`, `b = x2 - x1`, `c = x3 - x2`, `d = x0 - x3` are nonzero (`normSq4 > 0`), let
`A² = ‖x1 - x0‖² ‖x3 - x2‖²`, `B² = ‖x2 - x0‖² ‖x3 - x1‖²`, `C² = ‖x3 - x0‖² ‖x2 - x1‖²`,
and `Q_v = bivector6 (householder4 v)`. Then:
1. The four-cycle bivector product trace equals
   `trace6 (Q_a Q_b Q_c Q_d) = 2 * (B² - A² - C²)² / (A² * C²) - 2 = 8 * u² - 2`,
   where `u = (B² - A² - C²) / (2 * √(A² * C²))`.
2. **4D Ptolemy's Inequality**: `(B² - A² - C²)² ≤ 4 * A² * C²` (equivalently `|u| ≤ 1` and
   `√B² ≤ √A² + √C²`). -/
public theorem conformal_cross_ratio_bivector_four_cycle_trace
    (x0 x1 x2 x3 : Fin 4 → ℝ)
    (ha : 0 < normSq4 (sub4 x1 x0))
    (hb : 0 < normSq4 (sub4 x2 x1))
    (hc : 0 < normSq4 (sub4 x3 x2))
    (hd : 0 < normSq4 (sub4 x0 x3)) :
    let a := sub4 x1 x0
    let b := sub4 x2 x1
    let c := sub4 x3 x2
    let d := sub4 x0 x3
    let A2 := normSq4 a * normSq4 c
    let B2 := normSq4 (sub4 x2 x0) * normSq4 (sub4 x3 x1)
    let C2 := normSq4 (sub4 x3 x0) * normSq4 b
    let Qcyc := matMul6 (matMul6 (matMul6
      (bivector6 (householder4 a)) (bivector6 (householder4 b)))
      (bivector6 (householder4 c))) (bivector6 (householder4 d))
    trace6 Qcyc = 2 * (B2 - A2 - C2) ^ 2 / (A2 * C2) - 2 ∧
    (B2 - A2 - C2) ^ 2 ≤ 4 * A2 * C2 ∧
    Real.sqrt B2 ≤ Real.sqrt A2 + Real.sqrt C2 := by
  intro a b c d A2 B2 C2 Qcyc
  set P := matMul4 (matMul4 (matMul4
    (householder4 a) (householder4 b)) (householder4 c)) (householder4 d)
  have hbiv_eq : ∀ M N : Fin 4 → Fin 4 → ℝ,
      matMul6 (bivector6 M) (bivector6 N) = bivector6 (matMul4 M N) := by
    intro M N; funext r s; exact bivector6_mul M N r s
  have hQ_eq : Qcyc = bivector6 P := by
    dsimp [Qcyc, P]
    rw [hbiv_eq, hbiv_eq, hbiv_eq]
  have hd_eq : ∀ i : Fin 4, d i = -(a i + b i + c i) := by
    intro i; dsimp [a, b, c, d, sub4]; ring
  set aa := normSq4 a
  set bb := normSq4 b
  set cc := normSq4 c
  set dd := normSq4 d
  have haa_ne : aa ≠ 0 := ne_of_gt ha
  have hbb_ne : bb ≠ 0 := ne_of_gt hb
  have hcc_ne : cc ≠ 0 := ne_of_gt hc
  have hdd_ne : dd ≠ 0 := ne_of_gt hd
  set Ha : Fin 3 → Fin 3 → ℝ := fun p q => if p.val = 0 ∧ q.val = 0 then -2 / aa else 0
  set Hb : Fin 3 → Fin 3 → ℝ := fun p q => if p.val = 1 ∧ q.val = 1 then -2 / bb else 0
  set Hc : Fin 3 → Fin 3 → ℝ := fun p q => if p.val = 2 ∧ q.val = 2 then -2 / cc else 0
  set Hd : Fin 3 → Fin 3 → ℝ := fun _ _ => -2 / dd
  have hIa : householder4 a = span3Op a b c Ha := by
    funext i j; dsimp [householder4, span3Op, Ha, basisVec3, sumFin3, aa]; ring
  have hIb : householder4 b = span3Op a b c Hb := by
    funext i j; dsimp [householder4, span3Op, Hb, basisVec3, sumFin3, bb]; ring
  have hIc : householder4 c = span3Op a b c Hc := by
    funext i j; dsimp [householder4, span3Op, Hc, basisVec3, sumFin3, cc]; ring
  have hId : householder4 d = span3Op a b c Hd := by
    funext i j
    dsimp [householder4, span3Op, Hd, basisVec3, sumFin3, dd]
    rw [hd_eq i, hd_eq j]
    ring
  let G := gram3 a b c
  let Ka := matAdd3 id3 (matMul3 Ha G)
  let Kb := matAdd3 id3 (matMul3 Hb G)
  let Kc := matAdd3 id3 (matMul3 Hc G)
  let Kd := matAdd3 id3 (matMul3 Hd G)
  let Hab := composeH3 G Ha Hb
  let Habc := composeH3 G Hab Hc
  let Habcd := composeH3 G Habc Hd
  have hP_span : P = span3Op a b c Habcd := by
    dsimp only [P, Habcd, Habc, Hab, G]
    rw [hIa, hIb, hIc, hId, span3Op_mul, span3Op_mul, span3Op_mul]
  let K := matMul3 (matMul3 (matMul3 Ka Kb) Kc) Kd
  have hK_eq : matAdd3 id3 (matMul3 Habcd G) = K := by
    dsimp only [Habcd, Habc, Hab, K, Ka, Kb, Kc, Kd]
    rw [span3_factor_compose, span3_factor_compose, span3_factor_compose]
  have htrP : trace4 P = 1 + trace3 K := by
    rw [hP_span, trace4_span3Op]
    exact congrArg (1 + trace3 ·) hK_eq
  have htrP2 : trace4 (matMul4 P P) = 1 + trace3 (matMul3 K K) := by
    rw [hP_span, span3Op_mul, trace4_span3Op]
    change 1 + trace3 (matAdd3 id3 (matMul3 (composeH3 G Habcd Habcd) G)) = _
    rw [span3_factor_compose, hK_eq]
  set ab := dot4 a b
  set ac := dot4 a c
  set bc := dot4 b c
  have hdd_gram : dd = aa + bb + cc + 2 * (ab + ac + bc) := by
    dsimp [dd, aa, bb, cc, ab, ac, bc, normSq4, dot4, sumFin4]
    rw [hd_eq 0, hd_eq 1, hd_eq 2, hd_eq 3]
    ring
  have hA2 : A2 = aa * cc := rfl
  have hB2 : B2 = (aa + 2 * ab + bb) * (bb + 2 * bc + cc) := by
    dsimp [B2, aa, bb, cc, ab, bc, a, b, c, normSq4, dot4, sub4, sumFin4]
    ring
  have hC2 : C2 = dd * bb := by
    have h30 : normSq4 (sub4 x3 x0) = dd := by
      dsimp [dd, d, normSq4, dot4, sub4, sumFin4]; ring
    dsimp [C2, bb]; rw [h30]
  have hG00 : G 0 0 = aa := rfl
  have hG01 : G 0 1 = ab := rfl
  have hG02 : G 0 2 = ac := rfl
  have hG10 : G 1 0 = ab := by dsimp [G, gram3, basisVec3, ab, dot4, sumFin4]; ring
  have hG11 : G 1 1 = bb := rfl
  have hG12 : G 1 2 = bc := rfl
  have hG20 : G 2 0 = ac := by dsimp [G, gram3, basisVec3, ac, dot4, sumFin4]; ring
  have hG21 : G 2 1 = bc := by dsimp [G, gram3, basisVec3, bc, dot4, sumFin4]; ring
  have hG22 : G 2 2 = cc := rfl
  have halg :
      ((1 + trace3 K) ^ 2 - (1 + trace3 (matMul3 K K))) / 2 =
      2 * (B2 - A2 - C2) ^ 2 / (A2 * C2) - 2 := by
    let Gr := gramMat3 aa bb cc ab ac bc
    have hG_eq : G = Gr := by
      funext p q
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
        rcases p with ⟨pv, hpv⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases q with ⟨qv, hqv⟩
        have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact hG00
      · exact hG01
      · exact hG02
      · exact hG10
      · exact hG11
      · exact hG12
      · exact hG20
      · exact hG21
      · exact hG22
    let Ma := reflMa aa bb cc ab ac bc
    let Mb := reflMb aa bb cc ab ac bc
    let Mc := reflMc aa bb cc ab ac bc
    let Md := reflMd aa bb cc ab ac bc dd
    let M := matMul3 (matMul3 (matMul3 Ma Mb) Mc) Md
    let D := aa * bb * cc * dd
    have hD_ne : D ≠ 0 := by dsimp [D]; positivity
    have hKa : ∀ p q, Ka p q = Ma p q / aa := by
      intro p q
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
        rcases p with ⟨pv, hpv⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases q with ⟨qv, hqv⟩
        have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      dsimp [Ka, Ma, reflMa, Ha]
      rw [hG_eq]
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        · dsimp [matAdd3, matMul3, id3, sumFin3, Gr, gramMat3]; field_simp [haa_ne]; ring
    have hKb : ∀ p q, Kb p q = Mb p q / bb := by
      intro p q
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
        rcases p with ⟨pv, hpv⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases q with ⟨qv, hqv⟩
        have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      dsimp [Kb, Mb, reflMb, Hb]
      rw [hG_eq]
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        · dsimp [matAdd3, matMul3, id3, sumFin3, Gr, gramMat3]; field_simp [hbb_ne]; ring
    have hKc : ∀ p q, Kc p q = Mc p q / cc := by
      intro p q
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
        rcases p with ⟨pv, hpv⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases q with ⟨qv, hqv⟩
        have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      dsimp [Kc, Mc, reflMc, Hc]
      rw [hG_eq]
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        · dsimp [matAdd3, matMul3, id3, sumFin3, Gr, gramMat3]; field_simp [hcc_ne]; ring
    have hKd : ∀ p q, Kd p q = Md p q / dd := by
      intro p q
      have hp : p = 0 ∨ p = 1 ∨ p = 2 := by
        rcases p with ⟨pv, hpv⟩
        have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hq : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases q with ⟨qv, hqv⟩
        have : qv = 0 ∨ qv = 1 ∨ qv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      dsimp [Kd, Md, reflMd, Hd]
      rw [hG_eq]
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        · dsimp [matAdd3, matMul3, id3, sumFin3, Gr, gramMat3]; field_simp [hdd_ne]; ring
    have hdiv_mul : ∀ (A' B' M1 M2 : Fin 3 → Fin 3 → ℝ) (s1 s2 : ℝ),
        (∀ p q, A' p q = M1 p q / s1) → (∀ p q, B' p q = M2 p q / s2) →
        ∀ p q, matMul3 A' B' p q = matMul3 M1 M2 p q / (s1 * s2) := by
      intro A' B' M1 M2 s1 s2 h1 h2 p q
      dsimp [matMul3, sumFin3]
      simp only [h1, h2]
      ring
    have hKab := hdiv_mul Ka Kb Ma Mb aa bb hKa hKb
    have hKabc := hdiv_mul (matMul3 Ka Kb) Kc (matMul3 Ma Mb) Mc (aa * bb) cc hKab hKc
    have hK_M : ∀ p q, K p q = M p q / D :=
      hdiv_mul (matMul3 (matMul3 Ka Kb) Kc) Kd (matMul3 (matMul3 Ma Mb) Mc) Md
        (aa * bb * cc) dd hKabc hKd
    have hK2_M2 : ∀ p q, matMul3 K K p q = matMul3 M M p q / (D * D) :=
      hdiv_mul K K M M D D hK_M hK_M
    have htrK : trace3 K = trace3 M / D := by
      dsimp [trace3, sumFin3]; simp only [hK_M]; ring
    have htrK2 : trace3 (matMul3 K K) = trace3 (matMul3 M M) / (D * D) := by
      dsimp [trace3, sumFin3]; simp only [hK2_M2]; ring
    obtain ⟨hpoly1_raw, hpoly2⟩ :=
      refl_four_cycle_trace_identities aa bb cc ab ac bc dd hdd_gram hD_ne
    have hpoly1 : D + trace3 M = (B2 - A2 - C2) ^ 2 := by
      rw [hA2, hB2, hC2]; exact hpoly1_raw
    have hD_AC : A2 * C2 = D := by
      rw [hA2, hC2]; dsimp [D]; ring
    have hrat : ∀ (tM dVal bExpr acVal : ℝ), dVal ≠ 0 → acVal = dVal →
        bExpr = dVal + tM →
        ((1 + tM / dVal) ^ 2 - (1 + ((tM ^ 2 - 2 * dVal * tM) / (dVal * dVal)))) / 2 =
        2 * bExpr / acVal - 2 := by
      intro tM dVal bExpr acVal hd0 hac hb
      rw [hac, hb]
      field_simp [hd0]
      ring
    rw [htrK, htrK2, hpoly2]
    exact hrat (trace3 M) D ((B2 - A2 - C2) ^ 2) (A2 * C2) hD_ne hD_AC hpoly1.symm
  have htrace_main : trace6 Qcyc = 2 * (B2 - A2 - C2) ^ 2 / (A2 * C2) - 2 := by
    rw [hQ_eq, trace6_bivector6, htrP, htrP2, halg]
  have hP_orth : matMul4 (transpose4 P) P = id4 := by
    have hOa : matMul4 (transpose4 (householder4 a)) (householder4 a) = id4 := by
      funext i j; exact householder4_orthogonal ha i j
    have hOb : matMul4 (transpose4 (householder4 b)) (householder4 b) = id4 := by
      funext i j; exact householder4_orthogonal hb i j
    have hOc : matMul4 (transpose4 (householder4 c)) (householder4 c) = id4 := by
      funext i j; exact householder4_orthogonal hc i j
    have hOd : matMul4 (transpose4 (householder4 d)) (householder4 d) = id4 := by
      funext i j; exact householder4_orthogonal hd i j
    exact matMul4_orthogonal (matMul4_orthogonal (matMul4_orthogonal hOa hOb) hOc) hOd
  have hQ_le6 : trace6 Qcyc ≤ 6 := by
    rw [hQ_eq]; exact trace6_bivector6_le_six_of_orthogonal hP_orth
  have hA2_pos : 0 < A2 := by rw [hA2]; exact mul_pos ha hc
  have hC2_pos : 0 < C2 := by rw [hC2]; exact mul_pos hd hb
  have hB2_nn : 0 ≤ B2 := mul_nonneg (normSq4_nonneg _) (normSq4_nonneg _)
  obtain ⟨hptol_sq, hptol_sqrt⟩ :=
    ptolemy_from_trace_le_six A2 B2 C2 (trace6 Qcyc)
      (le_of_lt hA2_pos) hB2_nn (le_of_lt hC2_pos) (mul_pos hA2_pos hC2_pos)
      htrace_main hQ_le6
  exact ⟨htrace_main, hptol_sq, hptol_sqrt⟩

/-- Helper constructing an explicit 4D vector `(x, y, z, w) : Fin 4 → ℝ`. -/
public def vec4 (x y z w : ℝ) : Fin 4 → ℝ :=
  fun i => if i.val = 0 then x else if i.val = 1 then y else if i.val = 2 then z else w

/-- **Exact Pythagorean Rational Sharpness Counterexample (`α / β ≤ 5000000 / 1003251`)**:
Using the exact rational unit-circle pairs `(sa, ca) = (1428 / 2797, 2405 / 2797)` and
`(sb, cb) = (116 / 3365, 3363 / 3365)` at normalized radius `t = 1003251 / 5000000`
(`1 / t = 5000000 / 1003251 > 4.9837976`), all four rational points `x0, x1, x2, x3 ∈ ℝ⁴` lie
exactly on the sphere boundaries `‖x_j - j e₁‖² = t²` while the 4-cycle bivector trace is strictly
negative (`trace6 (Q_{01} Q_{12} Q_{23} Q_{30}) < 0`). Hence no support separation ratio
`α / β ≤ 5000000 / 1003251` can guarantee pointwise 4-cycle trace positivity. -/
public theorem sharp_collinear_separation_rational_counterexample :
    let t : ℝ := 1003251 / 5000000
    let sa : ℝ := 1428 / 2797
    let ca : ℝ := 2405 / 2797
    let sb : ℝ := 116 / 3365
    let cb : ℝ := 3363 / 3365
    let x0 := vec4 (t * sa) (-t * ca) 0 0
    let x1 := vec4 (1 - t * sb) (t * cb) 0 0
    let x2 := vec4 (2 + t * sb) (-t * cb) 0 0
    let x3 := vec4 (3 - t * sa) (t * ca) 0 0
    (49837976 : ℝ) / 10000000 < 1 / t ∧
    normSq4 (sub4 x0 (vec4 0 0 0 0)) = t ^ 2 ∧
    normSq4 (sub4 x1 (vec4 1 0 0 0)) = t ^ 2 ∧
    normSq4 (sub4 x2 (vec4 2 0 0 0)) = t ^ 2 ∧
    normSq4 (sub4 x3 (vec4 3 0 0 0)) = t ^ 2 ∧
    trace6 (matMul6 (matMul6 (matMul6
      (bivector6 (householder4 (sub4 x1 x0)))
      (bivector6 (householder4 (sub4 x2 x1))))
      (bivector6 (householder4 (sub4 x3 x2))))
      (bivector6 (householder4 (sub4 x0 x3)))) < 0 := by
  intro t sa ca sb cb x0 x1 x2 x3
  have h1 : (49837976 : ℝ) / 10000000 < 1 / t := by dsimp [t]; norm_num
  have hb0 : normSq4 (sub4 x0 (vec4 0 0 0 0)) = t ^ 2 := by
    dsimp [x0, t, sa, ca, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hb1 : normSq4 (sub4 x1 (vec4 1 0 0 0)) = t ^ 2 := by
    dsimp [x1, t, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hb2 : normSq4 (sub4 x2 (vec4 2 0 0 0)) = t ^ 2 := by
    dsimp [x2, t, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hb3 : normSq4 (sub4 x3 (vec4 3 0 0 0)) = t ^ 2 := by
    dsimp [x3, t, sa, ca, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have ha_pos : 0 < normSq4 (sub4 x1 x0) := by
    dsimp [x0, x1, t, sa, ca, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hb_pos : 0 < normSq4 (sub4 x2 x1) := by
    dsimp [x1, x2, t, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hc_pos : 0 < normSq4 (sub4 x3 x2) := by
    dsimp [x2, x3, t, sa, ca, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  have hd_pos : 0 < normSq4 (sub4 x0 x3) := by
    dsimp [x0, x3, t, sa, ca, vec4, sub4, normSq4, dot4, sumFin4]; norm_num
  obtain ⟨htrace, _, _⟩ :=
    conformal_cross_ratio_bivector_four_cycle_trace x0 x1 x2 x3 ha_pos hb_pos hc_pos hd_pos
  refine ⟨h1, hb0, hb1, hb2, hb3, ?_⟩
  rw [htrace]
  dsimp [x0, x1, x2, x3, t, sa, ca, sb, cb, vec4, sub4, normSq4, dot4, sumFin4]
  norm_num

/-- **All-Three-Cycle Combined Wick Kernel Lower Bound (`Lemma 5`)**:
For any positive distance products `A, B, C > 0` in the cross-ratio positivity cone
`u = (B² - A² - C²) / (2 A C) ≥ 1 / 2`, the three permuted 4-cycle conformal traces
`T_{0123} = 2 (B² - A² - C²)² / (A² C²) - 2`,
`T_{0132} = 2 (C² - A² - B²)² / (A² B²) - 2`, and
`T_{0213} = 2 (A² - B² - C²)² / (B² C²) - 2`
satisfy the sharp combined Wick-contraction lower bound
`T_{0123} / (A⁴ C⁴) + T_{0132} / (A⁴ B⁴) + T_{0213} / (B⁴ C⁴) ≥ 8 / (3 (A C)³ B²)`,
attained with equality at `u = 1 / 2` and `A = C` (`B² = 3 A²`), without wasting positivity as
`T_{0123} → 0⁺`. -/
public theorem three_cycle_combined_wick_kernel_lower_bound
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hu : (1 : ℝ) / 2 ≤ (B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)) :
    let T0123 := 2 * (B ^ 2 - A ^ 2 - C ^ 2) ^ 2 / (A ^ 2 * C ^ 2) - 2
    let T0132 := 2 * (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2) - 2
    let T0213 := 2 * (A ^ 2 - B ^ 2 - C ^ 2) ^ 2 / (B ^ 2 * C ^ 2) - 2
    8 / (3 * (A * C) ^ 3 * B ^ 2) ≤
      T0123 / (A ^ 4 * C ^ 4) + T0132 / (A ^ 4 * B ^ 4) + T0213 / (B ^ 4 * C ^ 4) := by
  intro T0123 T0132 T0213
  set u : ℝ := (B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)
  set v : ℝ := u - 1 / 2
  set y : ℝ := (A - C) ^ 2 / (A * C)
  have hv_nn : 0 ≤ v := by dsimp [v]; linarith
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hB2_eq : B ^ 2 = A ^ 2 + C ^ 2 + 2 * A * C * u := by
    dsimp [u]
    field_simp [hA_ne, hC_ne]
    ring
  have hu_eq : u = 1 / 2 + v := by dsimp [v]; ring
  have hA2C2_eq : A ^ 2 + C ^ 2 = A * C * (2 + y) := by
    dsimp [y]
    field_simp [hA_ne, hC_ne]
    ring
  have hB2_vy : B ^ 2 = A * C * (3 + y + 2 * v) := by
    rw [hB2_eq, hA2C2_eq, hu_eq]; ring
  have hdiff :
      T0123 / (A ^ 4 * C ^ 4) + T0132 / (A ^ 4 * B ^ 4) + T0213 / (B ^ 4 * C ^ 4) -
        8 / (3 * (A * C) ^ 3 * B ^ 2) =
      4 * (48 * v ^ 5 + 72 * v ^ 4 * y + 264 * v ^ 4 + 36 * v ^ 3 * y ^ 2 +
        288 * v ^ 3 * y + 540 * v ^ 3 + 12 * v ^ 2 * y ^ 3 + 126 * v ^ 2 * y ^ 2 +
        432 * v ^ 2 * y + 490 * v ^ 2 + 12 * v * y ^ 3 + 99 * v * y ^ 2 +
        244 * v * y + 168 * v + (5 / 2) * y ^ 2 + (21 / 2) * y) /
      (3 * (A * C) ^ 4 * (3 + y + 2 * v) ^ 3) := by
    have h3vy_ne : 3 + y + 2 * v ≠ 0 := by linarith
    dsimp [T0123, T0132, T0213]
    have hT1 : 2 * (B ^ 2 - A ^ 2 - C ^ 2) ^ 2 / (A ^ 2 * C ^ 2) - 2 =
        8 * (1 / 2 + v) ^ 2 - 2 := by
      have hsub : B ^ 2 - A ^ 2 - C ^ 2 = B ^ 2 - (A ^ 2 + C ^ 2) := by ring
      rw [hsub, hB2_vy, hA2C2_eq]
      field_simp [hA_ne, hC_ne]
      ring
    have hT23 :
        (2 * (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2) - 2) / (A ^ 4 * B ^ 4) +
        (2 * (A ^ 2 - B ^ 2 - C ^ 2) ^ 2 / (B ^ 2 * C ^ 2) - 2) / (B ^ 4 * C ^ 4) =
        (8 * (1 / 2 + v) ^ 2 * (2 + y) ^ 3 - 24 * (1 / 2 + v) ^ 2 * (2 + y) +
          12 * (1 / 2 + v) * (2 + y) ^ 2 - 24 * (1 / 2 + v) - 2 * (2 + y) ^ 3 + 12 * (2 + y)) /
        ((A * C) ^ 4 * (3 + y + 2 * v) ^ 3) := by
      have hB6 : B ^ 6 = (A * C) ^ 3 * (3 + y + 2 * v) ^ 3 := by
        have : B ^ 6 = (B ^ 2) ^ 3 := by ring
        rw [this, hB2_vy]; ring
      have hsum_num :
          C ^ 6 * (2 * (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 - 2 * A ^ 2 * B ^ 2) +
          A ^ 6 * (2 * (A ^ 2 - B ^ 2 - C ^ 2) ^ 2 - 2 * B ^ 2 * C ^ 2) =
          (A * C) ^ 5 *
            (8 * (1 / 2 + v) ^ 2 * (2 + y) ^ 3 - 24 * (1 / 2 + v) ^ 2 * (2 + y) +
              12 * (1 / 2 + v) * (2 + y) ^ 2 - 24 * (1 / 2 + v) -
              2 * (2 + y) ^ 3 + 12 * (2 + y)) := by
        rw [hB2_vy]
        dsimp [y]
        field_simp [hA_ne, hC_ne]
        ring
      have hlhs :
          (2 * (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 / (A ^ 2 * B ^ 2) - 2) / (A ^ 4 * B ^ 4) +
          (2 * (A ^ 2 - B ^ 2 - C ^ 2) ^ 2 / (B ^ 2 * C ^ 2) - 2) / (B ^ 4 * C ^ 4) =
          (C ^ 6 * (2 * (C ^ 2 - A ^ 2 - B ^ 2) ^ 2 - 2 * A ^ 2 * B ^ 2) +
           A ^ 6 * (2 * (A ^ 2 - B ^ 2 - C ^ 2) ^ 2 - 2 * B ^ 2 * C ^ 2)) /
          (A ^ 6 * C ^ 6 * B ^ 6) := by
        field_simp [hA_ne, hB_ne, hC_ne]
      rw [hlhs, hsum_num, hB6]
      field_simp [hA_ne, hC_ne, h3vy_ne]
    rw [add_assoc, hT1, hT23, hB2_vy]
    field_simp [hA_ne, hC_ne, h3vy_ne]
    ring
  have hnn :
      0 ≤ 4 * (48 * v ^ 5 + 72 * v ^ 4 * y + 264 * v ^ 4 + 36 * v ^ 3 * y ^ 2 +
        288 * v ^ 3 * y + 540 * v ^ 3 + 12 * v ^ 2 * y ^ 3 + 126 * v ^ 2 * y ^ 2 +
        432 * v ^ 2 * y + 490 * v ^ 2 + 12 * v * y ^ 3 + 99 * v * y ^ 2 +
        244 * v * y + 168 * v + (5 / 2) * y ^ 2 + (21 / 2) * y) /
      (3 * (A * C) ^ 4 * (3 + y + 2 * v) ^ 3) := by
    positivity
  linarith

/-- Certified rational tree-level 4-point cumulant prefactor bounds at the practical rational
spacing `(α, β) = (5 / 3, 1 / 3)` (`t = β / α = 1 / 5`) using `Real.pi < 355 / 113`. -/
public theorem tree_cumulant_rational_bounds_at_five_thirds
    (hpi : Real.pi < 355 / 113) :
    let α : ℝ := 5 / 3
    let t : ℝ := 1 / 5
    let Dt : ℝ := 3 * (1 + (2 / 3) * t + (14 / 9) * t ^ 2) ^ 4
    0 < Real.pi ∧
    (10378 : ℝ) / 10 ^ 15 < 8 / (3 * Real.pi ^ 8 * α ^ 16 * Dt ^ 3 * (2 + 2 * t) ^ 4) := by
  intro α t Dt
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨hpi_pos, ?_⟩
  have hpi2 : Real.pi ^ 2 < 9869607 / 1000000 :=
    lt_trans (pow_lt_pow_left₀ hpi (le_of_lt hpi_pos) (by decide)) (by norm_num)
  have hpi4 : Real.pi ^ 4 < 1948183 / 20000 := by
    have h1 : (Real.pi ^ 2) ^ 2 < (9869607 / 1000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hpi2 (by positivity) (by decide)
    linarith [show (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 by ring,
              show (9869607 / 1000000 : ℝ) ^ 2 < 1948183 / 20000 by norm_num]
  have hpi8 : Real.pi ^ 8 < 9488543 / 1000 := by
    have h1 : (Real.pi ^ 4) ^ 2 < (1948183 / 20000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hpi4 (by positivity) (by decide)
    linarith [show (Real.pi ^ 4) ^ 2 = Real.pi ^ 8 by ring,
              show (1948183 / 20000 : ℝ) ^ 2 < 9488543 / 1000 by norm_num]
  have ha16 : α ^ 16 < 708941 / 200 := by
    have ha8 : α ^ 8 < 2976871 / 50000 := by dsimp [α]; norm_num
    have h1 : (α ^ 8) ^ 2 < (2976871 / 50000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ ha8 (by dsimp [α]; positivity) (by decide)
    linarith [show (α ^ 8) ^ 2 = α ^ 16 by ring,
              show (2976871 / 50000 : ℝ) ^ 2 < 708941 / 200 by norm_num]
  have hDt3 : Dt ^ 3 < 1151259 / 5000 := by
    have hd1 : Dt < 153229 / 25000 := by dsimp [Dt, t]; norm_num
    have h1 : Dt ^ 3 < (153229 / 25000 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hd1 (by dsimp [Dt, t]; positivity) (by decide)
    linarith [show (153229 / 25000 : ℝ) ^ 3 < 1151259 / 5000 by norm_num]
  have h2t : (2 + 2 * t) ^ 4 = 20736 / 625 := by dsimp [t]; norm_num
  have hden_pos : 0 < 3 * Real.pi ^ 8 * α ^ 16 * Dt ^ 3 * (2 + 2 * t) ^ 4 := by
    dsimp [α, t, Dt]; positivity
  have hden_ub :
      3 * Real.pi ^ 8 * α ^ 16 * Dt ^ 3 * (2 + 2 * t) ^ 4 <
      3 * (9488543 / 1000) * (708941 / 200) * (1151259 / 5000) * (20736 / 625) := by
    rw [h2t]
    have hp1 : Real.pi ^ 8 * α ^ 16 < (9488543 / 1000) * (708941 / 200) :=
      mul_lt_mul'' hpi8 ha16 (by positivity) (by dsimp [α]; positivity)
    have hp2 : (Real.pi ^ 8 * α ^ 16) * Dt ^ 3 <
        ((9488543 / 1000) * (708941 / 200)) * (1151259 / 5000) :=
      mul_lt_mul'' hp1 hDt3 (by dsimp [α]; positivity) (by dsimp [Dt, t]; positivity)
    linarith
  have hrat :
      (10378 : ℝ) / 10 ^ 15 <
      8 / (3 * (9488543 / 1000) * (708941 / 200) * (1151259 / 5000) * (20736 / 625)) := by
    norm_num
  have hmono :
      8 / (3 * (9488543 / 1000) * (708941 / 200) * (1151259 / 5000) * (20736 / 625)) <
      8 / (3 * Real.pi ^ 8 * α ^ 16 * Dt ^ 3 * (2 + 2 * t) ^ 4) := by
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  exact lt_trans hrat hmono

/-! ## Section 2: Two-Loop Source Response, Reference-Followed Shape Coordinates, & Two-Frame RG Closure -/

/-- **Off-Diagonal Mixed-Difference Vanishing for Disjoint-Support Local Source Counterterms**:
Although the full smeared energy functional requires nonlinear source-dependent vacuum counterterms
`C_k[J] = ∑_{x ∈ Λ} c(x, J(x))` to cancel the `O(a_k⁻⁴ b_k⁻²)` coincident-source variance, whenever
two test profiles `ψ₁, ψ₂` have disjoint supports (`ψ₁ x = 0 ∨ ψ₂ x = 0` at every `x`), the mixed
second difference `C_k[z₁ ψ₁ + z₂ ψ₂] - C_k[z₁ ψ₁] - C_k[z₂ ψ₂] + C_k[0]` vanishes identically. -/
public theorem disjoint_support_local_counterterm_offdiag_vanishing
    {α : Type*} (Λ : Finset α) (c : α → ℝ → ℝ) (ψ1 ψ2 : α → ℝ) (z1 z2 : ℝ)
    (hdisj : ∀ x ∈ Λ, ψ1 x = 0 ∨ ψ2 x = 0) :
    (∑ x ∈ Λ, c x (z1 * ψ1 x + z2 * ψ2 x)) -
      (∑ x ∈ Λ, c x (z1 * ψ1 x)) -
      (∑ x ∈ Λ, c x (z2 * ψ2 x)) +
      (∑ x ∈ Λ, c x 0) = 0 := by
  have hpoint : ∀ x ∈ Λ,
      c x (z1 * ψ1 x + z2 * ψ2 x) - c x (z1 * ψ1 x) - c x (z2 * ψ2 x) + c x 0 = 0 := by
    intro x hx
    rcases hdisj x hx with h1 | h2
    · simp [h1]
    · simp [h2]
  have hsum :
      (∑ x ∈ Λ, c x (z1 * ψ1 x + z2 * ψ2 x)) -
        (∑ x ∈ Λ, c x (z1 * ψ1 x)) -
        (∑ x ∈ Λ, c x (z2 * ψ2 x)) +
        (∑ x ∈ Λ, c x 0) =
      ∑ x ∈ Λ, (c x (z1 * ψ1 x + z2 * ψ2 x) - c x (z1 * ψ1 x) - c x (z2 * ψ2 x) + c x 0) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, Finset.sum_eq_zero hpoint]

/-- **Exact Two-Loop Running-Coupling Quadratic Source Response**:
For the two-loop beta vector field `f(B) = -β₀ - β₁ / B` (`f'(B) = β₁ / B²`), the second
coupling derivative of the integrated flow `∂_b² B_ℓ(b) = (f(B_ℓ) / f(b)²) (f'(B_ℓ) - f'(b))`
equals `β₁ f(B_ℓ) (b - B_ℓ)(b + B_ℓ) / (f(b)² B_ℓ² b²)`, which is strictly negative whenever
`β₀, β₁ > 0` and `0 < B_ℓ < b`. Hence nonlinear source-dependent marginal coordinates `v_m(z)`
are mandatory beyond 1-loop. -/
public theorem twoLoop_nonlinear_marginal_source_response
    {β₀ β₁ Bℓ b : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁)
    (hBℓ : 0 < Bℓ) (hlt : Bℓ < b) :
    let f := fun x : ℝ => -β₀ - β₁ / x
    let df := fun x : ℝ => β₁ / x ^ 2
    (f Bℓ / (f b) ^ 2) * (df Bℓ - df b) =
      β₁ * f Bℓ * (b - Bℓ) * (b + Bℓ) / ((f b) ^ 2 * Bℓ ^ 2 * b ^ 2) ∧
    (f Bℓ / (f b) ^ 2) * (df Bℓ - df b) < 0 := by
  intro f df
  have hb : 0 < b := lt_trans hBℓ hlt
  have hBℓ_ne : Bℓ ≠ 0 := ne_of_gt hBℓ
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hfBℓ_neg : f Bℓ < 0 := by
    dsimp [f]
    have hdiv : 0 < β₁ / Bℓ := div_pos hβ₁ hBℓ
    linarith
  have hfb_neg : f b < 0 := by
    dsimp [f]
    have hdiv : 0 < β₁ / b := div_pos hβ₁ hb
    linarith
  have hfb_ne : f b ≠ 0 := ne_of_lt hfb_neg
  have hid :
      (f Bℓ / (f b) ^ 2) * (df Bℓ - df b) =
      β₁ * f Bℓ * (b - Bℓ) * (b + Bℓ) / ((f b) ^ 2 * Bℓ ^ 2 * b ^ 2) := by
    dsimp [df]
    field_simp [hfb_ne, hBℓ_ne, hb_ne]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hnum_neg : β₁ * f Bℓ * (b - Bℓ) * (b + Bℓ) < 0 := by
    have h1 : β₁ * f Bℓ < 0 := mul_neg_of_pos_of_neg hβ₁ hfBℓ_neg
    have h2 : 0 < (b - Bℓ) * (b + Bℓ) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hden_pos : 0 < (f b) ^ 2 * Bℓ ^ 2 * b ^ 2 := by
    have hfb_sq : 0 < (f b) ^ 2 := sq_pos_of_ne_zero hfb_ne
    positivity
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- **Fixed-`b_m` Coordinate `O(b_m⁻¹)` Obstruction vs. Reference-Followed Shape-Coordinate
`O(b_m⁻²)` Cancellation (`§6.2` Resolved)**:
1. *Fixed-`b_m` obstruction*: If one holds the reference multiplier `b_m` fixed while varying two
   marginal inputs `v₁, v₂` through a `1`-homogeneous classical blocking map
   `R_cl(v E) = v (E' + I')` with nonzero irrelevant component norm `normI' > 0`, the relative
   irrelevant leak `normI' * |v₁ - v₂| / b_m` strictly exceeds `(C₂ / b_m²) |v₁ - v₂|` whenever
   `v₁ ≠ v₂` and `b_m > C₂ / normI'`.
2. *Reference-followed action-shape repair*: In action-shape coordinates
   `A^{(r)} = v_r (S_ref + w_r)` with `v₁, v₂ ≥ b_m / 2 > 0`, `1`-homogeneity
   `R_cl(v S_ref) = v S_ref'` cancels the tree-level `v₁ - v₂` leak identically (`v₁ S_ref' / v₁ -
   v₂ S_ref' / v₂ = 0`), while any `0`-homogeneous `1`-loop action shift `Γ₁(S_ref + w_r)` satisfying
   `|Γ₁(S₂)| ≤ M₁` and `|Γ₁(S₁) - Γ₁(S₂)| ≤ L₁ d_w` obeys
   `|Γ₁(S₁) / v₁ - Γ₁(S₂) / v₂| ≤ (2 L₁ / b_m) d_w + (4 M₁ / b_m²) |v₁ - v₂|`. -/
public theorem fixedCoupling_vs_referenceFollowed_shape_coordinate_dichotomy :
    (∀ {bm normI' C2 v1 v2 : ℝ},
      0 < bm → 0 < normI' → v1 ≠ v2 → C2 / normI' < bm →
      (C2 / bm ^ 2) * |v1 - v2| < (normI' / bm) * |v1 - v2|) ∧
    (∀ {bm v1 v2 Sref' Γ1 Γ2 L1 M1 dw : ℝ},
      0 < bm → bm / 2 ≤ v1 → bm / 2 ≤ v2 →
      0 ≤ L1 → 0 ≤ M1 → 0 ≤ dw →
      |Γ1 - Γ2| ≤ L1 * dw → |Γ2| ≤ M1 →
      (v1 * Sref') / v1 - (v2 * Sref') / v2 = 0 ∧
      |Γ1 / v1 - Γ2 / v2| ≤ (2 * L1 / bm) * dw + (4 * M1 / bm ^ 2) * |v1 - v2|) := by
  refine ⟨?_, ?_⟩
  · intro bm normI' C2 v1 v2 hbm hI hne hlarge
    have habs_pos : 0 < |v1 - v2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcoeff : C2 / bm ^ 2 < normI' / bm := by
      have h1 : C2 < bm * normI' := (div_lt_iff₀ hI).mp hlarge
      rw [div_lt_div_iff₀ (sq_pos_of_pos hbm) hbm]
      nlinarith
    exact mul_lt_mul_of_pos_right hcoeff habs_pos
  · intro bm v1 v2 Sref' Γ1 Γ2 L1 M1 dw hbm hv1 hv2 _hL1 _hM1 hdw hlip hbound
    have hv1_pos : 0 < v1 := by linarith
    have hv2_pos : 0 < v2 := by linarith
    have hv1_ne : v1 ≠ 0 := ne_of_gt hv1_pos
    have hv2_ne : v2 ≠ 0 := ne_of_gt hv2_pos
    have htree : (v1 * Sref') / v1 - (v2 * Sref') / v2 = 0 := by
      field_simp [hv1_ne, hv2_ne]; ring
    refine ⟨htree, ?_⟩
    have hsplit : Γ1 / v1 - Γ2 / v2 = (Γ1 - Γ2) / v1 + Γ2 * (v2 - v1) / (v1 * v2) := by
      field_simp [hv1_ne, hv2_ne]; ring
    rw [hsplit]
    have hterm1 : |(Γ1 - Γ2) / v1| ≤ (2 * L1 / bm) * dw := by
      rw [abs_div, abs_of_pos hv1_pos]
      have hinv1 : 1 / v1 ≤ 2 / bm := by
        rw [div_le_div_iff₀ hv1_pos hbm]; linarith
      calc
        |Γ1 - Γ2| / v1 = |Γ1 - Γ2| * (1 / v1) := div_eq_mul_one_div _ _
        _ ≤ (L1 * dw) * (2 / bm) :=
          mul_le_mul hlip hinv1 (by positivity) (by positivity)
        _ = (2 * L1 / bm) * dw := by ring
    have hterm2 : |Γ2 * (v2 - v1) / (v1 * v2)| ≤ (4 * M1 / bm ^ 2) * |v1 - v2| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hv1_pos hv2_pos), abs_sub_comm]
      have hprod_lb : bm ^ 2 / 4 ≤ v1 * v2 := by nlinarith
      have hinv2 : 1 / (v1 * v2) ≤ 4 / bm ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos hv1_pos hv2_pos) (sq_pos_of_pos hbm)]
        linarith
      calc
        |Γ2| * |v1 - v2| / (v1 * v2) = (|Γ2| * |v1 - v2|) * (1 / (v1 * v2)) :=
          div_eq_mul_one_div _ _
        _ ≤ (M1 * |v1 - v2|) * (4 / bm ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hbound (abs_nonneg _)) hinv2
            (by positivity) (by nlinarith [abs_nonneg (v1 - v2), abs_nonneg Γ2])
        _ = (4 * M1 / bm ^ 2) * |v1 - v2| := by ring
    exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

/-- **Closed-Form Solution & Geometric Decay of the Coupled Two-Frame Source-RG Recursion (`§6.3`)**:
Suppose non-negative sequences `x, y, b : ℕ → ℝ` satisfy `b m ≥ b_* > 0`,
`y (m + 1) ≤ (λ + C₁ / b m) y m + (C₂ / (b m)²) x m`, and `x m ≤ K (b m) (y m + μ^m)` with
`C₁, C₂, K, μ ≥ 0`. Putting `Λ = λ + (C₁ + C₂ K) / b_*` and `D = C₂ K / b_*` (`Λ ≥ 0`):
1. One-step reduced inequality: `y (m + 1) ≤ Λ y m + D μ^m`.
2. Exact closed-form majorant at every step `M`:
   - For `Λ ≠ μ`: `y M ≤ Λ^M y 0 + D (Λ^M - μ^M) / (Λ - μ)`;
   - For `Λ = μ`: `y M ≤ Λ^M y 0 + D M Λ^(M - 1)` (i.e., `y (M + 1) ≤ Λ^(M + 1) y 0 + D (M + 1) Λ^M`).
3. Uniform geometric decay: for every `ν > max(Λ, μ)`,
   `y M ≤ (y 0 + D / (ν - max(Λ, μ))) ν^M` and
   `x M ≤ K (b M) (y 0 + 1 + D / (ν - max(Λ, μ))) ν^M`. -/
public theorem twoFrame_coupled_rg_closed_form_and_geometric_decay
    (x y b : ℕ → ℝ)
    {lam C1 C2 K μ bStar : ℝ}
    (hbStar : 0 < bStar)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hK : 0 ≤ K) (hμ : 0 ≤ μ)
    (hΛ_nn : 0 ≤ lam + (C1 + C2 * K) / bStar)
    (hy_nn : ∀ m : ℕ, 0 ≤ y m)
    (hb_lb : ∀ m : ℕ, bStar ≤ b m)
    (hy_step : ∀ m : ℕ, y (m + 1) ≤ (lam + C1 / b m) * y m + (C2 / (b m) ^ 2) * x m)
    (hx_step : ∀ m : ℕ, x m ≤ K * b m * (y m + μ ^ m)) :
    let Λ := lam + (C1 + C2 * K) / bStar
    let D := C2 * K / bStar
    (∀ m : ℕ, y (m + 1) ≤ Λ * y m + D * μ ^ m) ∧
    (Λ ≠ μ → ∀ M : ℕ, y M ≤ Λ ^ M * y 0 + D * (Λ ^ M - μ ^ M) / (Λ - μ)) ∧
    (Λ = μ → ∀ M : ℕ, y (M + 1) ≤ Λ ^ (M + 1) * y 0 + D * ((M : ℝ) + 1) * Λ ^ M) ∧
    (∀ {ν : ℝ}, max Λ μ < ν → ∀ M : ℕ,
      y M ≤ (y 0 + D / (ν - max Λ μ)) * ν ^ M ∧
      x M ≤ K * b M * (y 0 + 1 + D / (ν - max Λ μ)) * ν ^ M) := by
  intro Λ D
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hone_step : ∀ m : ℕ, y (m + 1) ≤ Λ * y m + D * μ ^ m := by
    intro m
    have hbm_pos : 0 < b m := lt_of_lt_of_le hbStar (hb_lb m)
    have hbm_ne : b m ≠ 0 := ne_of_gt hbm_pos
    have hinv_b : 1 / b m ≤ 1 / bStar := one_div_le_one_div_of_le hbStar (hb_lb m)
    have h1 : (C2 / (b m) ^ 2) * x m ≤ (C2 * K / b m) * (y m + μ ^ m) := by
      have hmul := mul_le_mul_of_nonneg_left (hx_step m) (show 0 ≤ C2 / (b m) ^ 2 by positivity)
      have hsimp : (C2 / (b m) ^ 2) * (K * b m * (y m + μ ^ m)) =
          (C2 * K / b m) * (y m + μ ^ m) := by
        field_simp [hbm_ne]
      rwa [hsimp] at hmul
    have h2 : y (m + 1) ≤ (lam + (C1 + C2 * K) / b m) * y m + (C2 * K / b m) * μ ^ m := by
      have hstep := hy_step m
      have hrew : (lam + C1 / b m) * y m + (C2 * K / b m) * (y m + μ ^ m) =
          (lam + (C1 + C2 * K) / b m) * y m + (C2 * K / b m) * μ ^ m := by
        field_simp [hbm_ne]; ring
      linarith
    have hc1 : (C1 + C2 * K) / b m ≤ (C1 + C2 * K) / bStar :=
      div_le_div_of_nonneg_left (by positivity) hbStar (hb_lb m)
    have hc2 : C2 * K / b m ≤ D :=
      div_le_div_of_nonneg_left (mul_nonneg hC2 hK) hbStar (hb_lb m)
    calc
      y (m + 1) ≤ (lam + (C1 + C2 * K) / b m) * y m + (C2 * K / b m) * μ ^ m := h2
      _ ≤ Λ * y m + D * μ ^ m :=
        add_le_add (mul_le_mul_of_nonneg_right (by dsimp [Λ]; linarith) (hy_nn m))
          (mul_le_mul_of_nonneg_right hc2 (pow_nonneg hμ m))
  refine ⟨hone_step, ?_, ?_, ?_⟩
  · intro hne M
    have hsub_ne : Λ - μ ≠ 0 := sub_ne_zero.mpr hne
    induction M with
    | zero => simp
    | succ m ih =>
      calc
        y (m + 1) ≤ Λ * y m + D * μ ^ m := hone_step m
        _ ≤ Λ * (Λ ^ m * y 0 + D * (Λ ^ m - μ ^ m) / (Λ - μ)) + D * μ ^ m :=
          add_le_add (mul_le_mul_of_nonneg_left ih hΛ_nn) le_rfl
        _ = Λ ^ (m + 1) * y 0 + D * (Λ ^ (m + 1) - μ ^ (m + 1)) / (Λ - μ) := by
          field_simp [hsub_ne]
          simp only [pow_succ]
          ring
  · intro heq M
    induction M with
    | zero =>
      have h0 := hone_step 0
      rw [← heq] at h0
      simpa [mul_comm] using h0
    | succ m ih =>
      calc
        y (m + 2) ≤ Λ * y (m + 1) + D * μ ^ (m + 1) := hone_step (m + 1)
        _ ≤ Λ * (Λ ^ (m + 1) * y 0 + D * ((m : ℝ) + 1) * Λ ^ m) + D * Λ ^ (m + 1) := by
          rw [← heq]
          exact add_le_add (mul_le_mul_of_nonneg_left ih hΛ_nn) le_rfl
        _ = Λ ^ (m + 2) * y 0 + D * (((m + 1 : ℕ) : ℝ) + 1) * Λ ^ (m + 1) := by
          push_cast
          simp only [pow_succ]
          ring
  · intro ν hν M
    set r := max Λ μ
    have hr_nn : 0 ≤ r := le_trans hΛ_nn (le_max_left _ _)
    have hν_pos : 0 < ν := lt_of_le_of_lt hr_nn hν
    have hgap_pos : 0 < ν - r := by linarith
    have hy_nu : ∀ m : ℕ, y m ≤ (y 0 + D / (ν - r)) * ν ^ m - (D / (ν - r)) * r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hstep_r : y (k + 1) ≤ r * y k + D * r ^ k := by
          calc
            y (k + 1) ≤ Λ * y k + D * μ ^ k := hone_step k
            _ ≤ r * y k + D * r ^ k :=
              add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (hy_nn k))
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ (le_max_right _ _) k) hD_nn)
        have h1 : r * ((y 0 + D / (ν - r)) * ν ^ k - (D / (ν - r)) * r ^ k) + D * r ^ k ≤
            (y 0 + D / (ν - r)) * ν ^ (k + 1) - (D / (ν - r)) * r ^ (k + 1) := by
          have hgap_ne : ν - r ≠ 0 := ne_of_gt hgap_pos
          have hdiff :
              ((y 0 + D / (ν - r)) * ν ^ (k + 1) - (D / (ν - r)) * r ^ (k + 1)) -
                (r * ((y 0 + D / (ν - r)) * ν ^ k - (D / (ν - r)) * r ^ k) + D * r ^ k) =
              (ν - r) * y 0 * ν ^ k + D * (ν ^ k - r ^ k) := by
            simp only [pow_succ]
            field_simp [hgap_ne]
            ring
          have htermA : 0 ≤ (ν - r) * y 0 * ν ^ k :=
            mul_nonneg (mul_nonneg (le_of_lt hgap_pos) (hy_nn 0))
              (pow_nonneg (le_of_lt hν_pos) k)
          have htermB : 0 ≤ D * (ν ^ k - r ^ k) := by
            have hpow : r ^ k ≤ ν ^ k := pow_le_pow_left₀ hr_nn (le_of_lt hν) k
            exact mul_nonneg hD_nn (by linarith)
          linarith
        exact le_trans (le_trans hstep_r (add_le_add (mul_le_mul_of_nonneg_left ih hr_nn) le_rfl)) h1
    have hyM : y M ≤ (y 0 + D / (ν - r)) * ν ^ M := by
      have h := hy_nu M
      have htail_nn : 0 ≤ (D / (ν - r)) * r ^ M :=
        mul_nonneg (div_nonneg hD_nn (le_of_lt hgap_pos)) (pow_nonneg hr_nn M)
      linarith
    refine ⟨hyM, ?_⟩
    have hbM_nn : 0 ≤ K * b M := mul_nonneg hK (le_trans (le_of_lt hbStar) (hb_lb M))
    have hmu_le_nu : μ ^ M ≤ ν ^ M :=
      pow_le_pow_left₀ hμ (le_trans (le_max_right _ _) (le_of_lt hν)) M
    calc
      x M ≤ K * b M * (y M + μ ^ M) := hx_step M
      _ ≤ K * b M * ((y 0 + D / (ν - r)) * ν ^ M + ν ^ M) :=
        mul_le_mul_of_nonneg_left (add_le_add hyM hmu_le_nu) hbM_nn
      _ = K * b M * (y 0 + 1 + D / (ν - r)) * ν ^ M := by ring

/-! ## Section 3: Derivative-Free Convex Secant Josephson Speed-Limit, `0.127` Simultaneous Endpoint Exclusion, & Sharp Exponential-Tilt Variance Persistence -/

/-- **Derivative-Free Convex Secant Speed-Limit Inequality (`Theorem 1`)**:
Let `A, B : ℝ → ℝ` be convex on `[x₀, x₂]` (`x₀ = β₀ - (1 + k) δ`, `x₁ = β₀ - δ`, `x₂ = β₀`
with `δ, k > 0`), let `α = A - B` satisfy `α x₀ ≥ 0`, and let `s_lo ≤ A'_{-}(x₀)` and
`A'_{+}(x₂) ≤ s_hi` be subgradient / supergradient slopes of `A = 2 L⁴ F_L` (`s_lo = 2 L⁴ F'_{L,-}(x₀)`,
`s_hi = 2 L⁴ F'_{L,+}(x₂)`), meaning `A x₁ - A x₀ ≥ k δ s_lo` and `A x₂ - A x₁ ≤ δ s_hi`.
Pure convex secant monotonicity of `B` at `x₁ = (1 / (1 + k)) x₀ + (k / (1 + k)) x₂` implies:
`α β₀ - (1 + 1 / k) α (β₀ - δ) ≤ δ (s_hi - s_lo)`,
requiring zero `C¹` smoothness or integration. -/
public theorem convex_secant_josephson_speed_limit
    (A B : ℝ → ℝ) {β₀ δ k sLo sHi : ℝ}
    (_hδ : 0 < δ) (hk : 0 < k)
    (hB_sec :
      B (β₀ - δ) ≤
        (1 / (1 + k)) * B (β₀ - (1 + k) * δ) + (k / (1 + k)) * B β₀)
    (hα0_nn : 0 ≤ A (β₀ - (1 + k) * δ) - B (β₀ - (1 + k) * δ))
    (hA_lo : k * δ * sLo ≤ A (β₀ - δ) - A (β₀ - (1 + k) * δ))
    (hA_hi : A β₀ - A (β₀ - δ) ≤ δ * sHi) :
    (A β₀ - B β₀) - (1 + 1 / k) * (A (β₀ - δ) - B (β₀ - δ)) ≤ δ * (sHi - sLo) := by
  have h1pk_pos : 0 < 1 + k := by linarith
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have hB_slope : (1 / k) * (B (β₀ - δ) - B (β₀ - (1 + k) * δ)) ≤ B β₀ - B (β₀ - δ) := by
    have hmul := (mul_le_mul_iff_of_pos_left h1pk_pos).mpr hB_sec
    have h1 : (1 + k) * ((1 / (1 + k)) * B (β₀ - (1 + k) * δ) + (k / (1 + k)) * B β₀) =
        B (β₀ - (1 + k) * δ) + k * B β₀ := by
      have h1pk_ne : 1 + k ≠ 0 := ne_of_gt h1pk_pos
      field_simp [h1pk_ne]
    rw [h1] at hmul
    have h2 : B (β₀ - δ) - B (β₀ - (1 + k) * δ) ≤ k * (B β₀ - B (β₀ - δ)) := by linarith
    rw [one_div_mul_eq_div, div_le_iff₀' hk]
    exact h2
  have hA_lo_div : δ * sLo ≤ (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) := by
    rw [one_div_mul_eq_div, le_div_iff₀' hk]
    linarith
  have hα0_div : 0 ≤ (1 / k) * (A (β₀ - (1 + k) * δ) - B (β₀ - (1 + k) * δ)) :=
    mul_nonneg (by positivity) hα0_nn
  have hid :
      (A β₀ - B β₀) - (1 + 1 / k) * (A (β₀ - δ) - B (β₀ - δ)) =
      (A β₀ - A (β₀ - δ)) - (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) +
        ((1 / k) * (B (β₀ - δ) - B (β₀ - (1 + k) * δ)) - (B β₀ - B (β₀ - δ))) -
        (1 / k) * (A (β₀ - (1 + k) * δ) - B (β₀ - (1 + k) * δ)) := by
    ring
  rw [hid]
  linarith

/-- **Simultaneous Case I + Case II Stopping-Coupling Exclusion Criterion (`Corollary 2.1`) &
Exact `1525 / 11993 > 0.12715` Threshold**:
1. Under the speed-limit bound at `δ = 4 (b₀ - b)` (`β = 4 b`) with `α_L(4 b₀) ≥ a₀`,
   `α_L(4 b) ≤ η`, and slope increment `F'_{L,+}(4 b₀) - F'_{L,-}(4 b₀ - 4 (1 + k)(b₀ - b)) ≤ κ + ε_k`
   (`κ = 𝔩₄(b₀) / 4 ≤ lBar / 4`), one has for every `k > 0`:
   `a₀ - (1 + 1 / k) η ≤ 2 L⁴ (b₀ - b) (lBar + 4 ε_k)`.
   In particular, no stopping coupling `b₀` of either Case I (`𝔩₄(b₀) > 0`) or Case II (`𝔩₄(b₀) = 0`)
   can exist if `L_η(b)⁴ (b₀ - b) ≤ c_* < (a₀ - η) / (2 lBar)` along a sequence `b ↑ b₀` where
   `k → ∞` and `ε_k → 0`.
2. At `a₀ = 121 / 1000`, `η = 60 / 1000`, and tilted-torus SDP upper bound `lBar = 23986 / 100000`,
   the exact rational threshold equals `1525 / 11993 > 12715 / 100000 > 127 / 1000`. -/
public theorem simultaneous_endpoint_exclusion_0127_criterion :
    ((121 / 1000 - 60 / 1000 : ℝ) / (2 * (23986 / 100000)) = 1525 / 11993 ∧
     (12715 : ℝ) / 100000 < 1525 / 11993) ∧
    (∀ {a0 η lBar L4 db k εk : ℝ},
      0 < k → 0 ≤ L4 → 0 ≤ db →
      a0 - (1 + 1 / k) * η ≤ 2 * L4 * (4 * db) * (lBar / 4 + εk) →
      a0 - (1 + 1 / k) * η ≤ 2 * L4 * db * (lBar + 4 * εk)) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro a0 η lBar L4 db k εk _hk _hL4 _hdb hspeed
  linarith

/-- **Finite-Box Certificate Coupling Step (`Corollary 2.2`) & Josephson Scaling Exponent (`Theorem 2(4)`)**:
1. Using `k = 20` and global plaquette slope bounds `0 ≤ F'_L ≤ 6`, any box size `L ≥ 1` certifying
   `α_L(4 b₁) ≤ 60 / 1000` guarantees `α_L(4 (b₁ + Δb)) ≤ 121 / 1000` for every coupling increment
   `0 ≤ Δb ≤ 29 / (24000 L⁴)` (`29 / 24000 > 120 / 100000 = 0.00120`).
2. Under uniform Hölder energy-slope decay `F'_L(β₀) - F'_L(β₀ - (1 + k) δ) ≤ C ((1 + k) δ)^(1 - a)`
   with `α_L(β₀) ≥ a₀`, `α_L(β₀ - δ) ≤ η`, and `(1 + 1 / k) η < a₀`, the box volume obeys the
   Josephson divergence lower bound `L⁴ ≥ ((a₀ - (1 + 1 / k) η) / (2 C (1 + k)^(1 - a))) * δ^(-(2 - a))`. -/
public theorem finite_box_certificate_and_josephson_exponent :
    ((120 : ℝ) / 100000 < 29 / 24000 ∧
     ∀ {L4 db α1 α2 sLo sHi : ℝ},
       0 < L4 → 0 ≤ db → db ≤ 29 / (24000 * L4) →
       α1 ≤ 60 / 1000 → 0 ≤ sLo → sHi ≤ 6 →
       α2 - (1 + 1 / (20 : ℝ)) * α1 ≤ (4 * db) * (2 * L4 * sHi - 2 * L4 * sLo) →
       α2 ≤ 121 / 1000) ∧
    (∀ {a0 η k L4 δ C a dSlope : ℝ},
      0 ≤ L4 → 0 < δ → 0 < k → 0 < C →
      (1 + 1 / k) * η < a0 →
      dSlope ≤ C * ((1 + k) * δ) ^ (1 - a) →
      a0 - (1 + 1 / k) * η ≤ 2 * L4 * δ * dSlope →
      ((a0 - (1 + 1 / k) * η) / (2 * C * (1 + k) ^ (1 - a))) * δ ^ (-(2 - a)) ≤ L4) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · intro L4 db α1 α2 sLo sHi hL4 hdb_nn hdb_ub hα1 hsLo hsHi hspeed
    have hL4_db : L4 * db ≤ 29 / 24000 := by
      have hmul := mul_le_mul_of_nonneg_left hdb_ub (le_of_lt hL4)
      have hL4_ne : L4 ≠ 0 := ne_of_gt hL4
      have hsimp : L4 * (29 / (24000 * L4)) = 29 / 24000 := by field_simp [hL4_ne]
      rwa [hsimp] at hmul
    have hsl : 2 * L4 * sHi - 2 * L4 * sLo ≤ 12 * L4 := by nlinarith
    have hrhs : (4 * db) * (2 * L4 * sHi - 2 * L4 * sLo) ≤ 48 * (L4 * db) := by nlinarith
    linarith
  · intro a0 η k L4 δ C a dSlope hL4 hδ hk hC _hgap hholder hspeed
    have h1pk_pos : 0 < 1 + k := by linarith
    have h1 : a0 - (1 + 1 / k) * η ≤ 2 * L4 * δ * (C * ((1 + k) * δ) ^ (1 - a)) :=
      le_trans hspeed (mul_le_mul_of_nonneg_left hholder (by positivity))
    have hrpow_mul : ((1 + k) * δ) ^ (1 - a) = (1 + k) ^ (1 - a) * δ ^ (1 - a) :=
      Real.mul_rpow (le_of_lt h1pk_pos) (le_of_lt hδ)
    have hδ_prod : δ * δ ^ (1 - a) = δ ^ (2 - a) := by
      have hadd := (Real.rpow_add hδ 1 (1 - a)).symm
      rw [Real.rpow_one] at hadd
      have hexp : (1 : ℝ) + (1 - a) = 2 - a := by ring
      rwa [hexp] at hadd
    have hrew : 2 * L4 * δ * (C * ((1 + k) * δ) ^ (1 - a)) =
        L4 * (2 * C * (1 + k) ^ (1 - a)) * δ ^ (2 - a) := by
      rw [hrpow_mul]
      calc
        2 * L4 * δ * (C * ((1 + k) ^ (1 - a) * δ ^ (1 - a))) =
          L4 * (2 * C * (1 + k) ^ (1 - a)) * (δ * δ ^ (1 - a)) := by ring
        _ = L4 * (2 * C * (1 + k) ^ (1 - a)) * δ ^ (2 - a) := by rw [hδ_prod]
    rw [hrew] at h1
    have hden_pos : 0 < 2 * C * (1 + k) ^ (1 - a) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos h1pk_pos _)
    have hδ_inv : δ ^ (2 - a) * δ ^ (-(2 - a)) = 1 := by
      rw [← Real.rpow_add hδ]; simp
    have hmul := mul_le_mul_of_nonneg_right h1
      (le_of_lt (Real.rpow_pos_of_pos hδ (-(2 - a))))
    have hmul' : (a0 - (1 + 1 / k) * η) * δ ^ (-(2 - a)) ≤
        L4 * (2 * C * (1 + k) ^ (1 - a)) := by
      calc
        (a0 - (1 + 1 / k) * η) * δ ^ (-(2 - a)) ≤
          (L4 * (2 * C * (1 + k) ^ (1 - a)) * δ ^ (2 - a)) * δ ^ (-(2 - a)) := hmul
        _ = L4 * (2 * C * (1 + k) ^ (1 - a)) * (δ ^ (2 - a) * δ ^ (-(2 - a))) := by ring
        _ = L4 * (2 * C * (1 + k) ^ (1 - a)) := by rw [hδ_inv]; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
    exact hmul'

/-- **Case I Kink-Excess Macroscopic Zero-Mode Variance Lower Bound (`Theorem 3(a)`)**:
Let `F_L ≥ F` with finite-size torus excess `F_L(β₀) - F(β₀) = A_L / L⁴` (`A_L, L⁴, κ > 0`),
where `F` has kink jump `κ = F'_+(β₀) - F'_-(β₀) > 0` (`F(β₀ + h) + F(β₀ - h) - 2 F(β₀) ≥ κ h`
for `h ≥ 0`). If `F_L(β₀ + h) + F_L(β₀ - h) - 2 F_L(β₀) ≤ h² L⁴ V_sup` at step
`h = 4 A_L / (κ L⁴)`, then the zero-mode action variance obeys `V_sup ≥ κ² / (8 A_L)`. -/
public theorem caseI_zero_mode_action_variance_kink_lower_bound
    {AL L4 κ F0 FL0 FLplus FLminus Fplus Fminus Vsup : ℝ}
    (hAL : 0 < AL) (hL4 : 0 < L4) (hκ : 0 < κ)
    (hexcess : FL0 - F0 = AL / L4)
    (hdom_plus : Fplus ≤ FLplus)
    (hdom_minus : Fminus ≤ FLminus)
    (hkink : F0 + F0 + κ * (4 * AL / (κ * L4)) ≤ Fplus + Fminus)
    (htaylor : FLplus + FLminus - 2 * FL0 ≤ (4 * AL / (κ * L4)) ^ 2 * L4 * Vsup) :
    κ ^ 2 / (8 * AL) ≤ Vsup := by
  have hAL_ne : AL ≠ 0 := ne_of_gt hAL
  have hL4_ne : L4 ≠ 0 := ne_of_gt hL4
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  have hstep1 : 2 * AL / L4 ≤ FLplus + FLminus - 2 * FL0 := by
    have hk2 : 2 * F0 + 4 * (AL / L4) ≤ Fplus + Fminus := by
      have hsimp : κ * (4 * AL / (κ * L4)) = 4 * (AL / L4) := by
        field_simp [hκ_ne, hL4_ne]
      linarith
    have h2 : 2 * AL / L4 = 2 * (AL / L4) := by ring
    linarith
  have hstep2 : 2 * AL / L4 ≤ (16 * AL ^ 2) / (κ ^ 2 * L4) * Vsup := by
    have hrhs : (4 * AL / (κ * L4)) ^ 2 * L4 * Vsup = (16 * AL ^ 2) / (κ ^ 2 * L4) * Vsup := by
      field_simp [hκ_ne, hL4_ne]; ring
    linarith
  have hpos_factor : 0 < (κ ^ 2 * L4) / (16 * AL ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hpos_factor)
  have hlhs_simp : ((κ ^ 2 * L4) / (16 * AL ^ 2)) * (2 * AL / L4) = κ ^ 2 / (8 * AL) := by
    field_simp [hAL_ne, hL4_ne]; ring
  have hrhs_simp :
      ((κ ^ 2 * L4) / (16 * AL ^ 2)) * ((16 * AL ^ 2) / (κ ^ 2 * L4) * Vsup) = Vsup := by
    field_simp [hAL_ne, hL4_ne, hκ_ne]
  rwa [hlhs_simp, hrhs_simp] at hmul

/-- **Sharp Variational Exponential-Tilt Variance Persistence (`Theorem 3(b)`)**:
For any finite probability distribution `p : α → ℝ` (`p i ≥ 0`, `∑_{i ∈ S} p i = 1`) and bounded
observable `X : α → ℝ` (`|X i| ≤ M` on `S`, e.g., `M = 6` for average plaquette action
`X = S_plaq / L⁴ ∈ [-6, 6]`), tilting by `exp(t X_i)` yields normalized weights
`p_t i = p i * exp(t X_i) / Z_t` whose variance satisfies the **sharp** lower bound
`Var_{p_t}(X) ≥ exp(-2 M |t|) * Var_p(X)` (`exp(-12 |t|) Var_p(X)` at `M = 6`). -/
public theorem sharp_exponential_tilt_variance_persistence
    {α : Type*} (S : Finset α) (p X : α → ℝ) {M t : ℝ}
    (hp_nn : ∀ i ∈ S, 0 ≤ p i)
    (hp_sum : ∑ i ∈ S, p i = 1)
    (_hM_nn : 0 ≤ M)
    (hX_bdd : ∀ i ∈ S, |X i| ≤ M) :
    let Zt := ∑ i ∈ S, p i * Real.exp (t * X i)
    let pt := fun i => p i * Real.exp (t * X i) / Zt
    let μ0 := ∑ i ∈ S, p i * X i
    let μt := ∑ i ∈ S, pt i * X i
    let var0 := ∑ i ∈ S, p i * (X i - μ0) ^ 2
    let vart := ∑ i ∈ S, pt i * (X i - μt) ^ 2
    0 < Zt ∧ Real.exp (-2 * M * |t|) * var0 ≤ vart := by
  intro Zt pt μ0 μt var0 vart
  have htx_bounds : ∀ i ∈ S, -M * |t| ≤ t * X i ∧ t * X i ≤ M * |t| := by
    intro i hi
    have habs : |t * X i| ≤ M * |t| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hX_bdd i hi) (abs_nonneg t)
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  have hZt_lb : Real.exp (-M * |t|) ≤ Zt := by
    calc
      Real.exp (-M * |t|) = (∑ i ∈ S, p i) * Real.exp (-M * |t|) := by rw [hp_sum, one_mul]
      _ = ∑ i ∈ S, p i * Real.exp (-M * |t|) := Finset.sum_mul _ _ _
      _ ≤ ∑ i ∈ S, p i * Real.exp (t * X i) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htx_bounds i hi).1) (hp_nn i hi)
  have hZt_ub : Zt ≤ Real.exp (M * |t|) := by
    calc
      Zt = ∑ i ∈ S, p i * Real.exp (t * X i) := rfl
      _ ≤ ∑ i ∈ S, p i * Real.exp (M * |t|) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (htx_bounds i hi).2) (hp_nn i hi)
      _ = (∑ i ∈ S, p i) * Real.exp (M * |t|) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (M * |t|) := by rw [hp_sum, one_mul]
  have hZt_pos : 0 < Zt := lt_of_lt_of_le (Real.exp_pos _) hZt_lb
  refine ⟨hZt_pos, ?_⟩
  have hpt_lb : ∀ i ∈ S, Real.exp (-2 * M * |t|) * p i ≤ pt i := by
    intro i hi
    dsimp [pt]
    rw [le_div_iff₀ hZt_pos]
    have hexp_i : Real.exp (-M * |t|) ≤ Real.exp (t * X i) :=
      Real.exp_le_exp.mpr (htx_bounds i hi).1
    have h1 : Real.exp (-2 * M * |t|) * Zt ≤ Real.exp (-M * |t|) := by
      have hmul := mul_le_mul_of_nonneg_left hZt_ub (le_of_lt (Real.exp_pos (-2 * M * |t|)))
      have hsimp : Real.exp (-2 * M * |t|) * Real.exp (M * |t|) = Real.exp (-M * |t|) := by
        rw [← Real.exp_add]; congr 1; ring
      rwa [hsimp] at hmul
    calc
      (Real.exp (-2 * M * |t|) * p i) * Zt = p i * (Real.exp (-2 * M * |t|) * Zt) := by ring
      _ ≤ p i * Real.exp (-M * |t|) := mul_le_mul_of_nonneg_left h1 (hp_nn i hi)
      _ ≤ p i * Real.exp (t * X i) := mul_le_mul_of_nonneg_left hexp_i (hp_nn i hi)
  have hvar_min : var0 ≤ ∑ i ∈ S, p i * (X i - μt) ^ 2 := by
    have hexp :
        ∑ i ∈ S, p i * (X i - μt) ^ 2 = var0 + (μ0 - μt) ^ 2 := by
      have hterm : ∀ i ∈ S,
          p i * (X i - μt) ^ 2 =
          p i * (X i - μ0) ^ 2 + 2 * (μ0 - μt) * (p i * X i) +
            ((μ0 - μt) ^ 2 - 2 * (μ0 - μt) * μ0) * p i := by
        intro i _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      change var0 + 2 * (μ0 - μt) * μ0 + ((μ0 - μt) ^ 2 - 2 * (μ0 - μt) * μ0) * ∑ i ∈ S, p i =
        var0 + (μ0 - μt) ^ 2
      rw [hp_sum]
      ring
    rw [hexp]
    linarith [sq_nonneg (μ0 - μt)]
  calc
    Real.exp (-2 * M * |t|) * var0 ≤
      Real.exp (-2 * M * |t|) * ∑ i ∈ S, p i * (X i - μt) ^ 2 :=
        mul_le_mul_of_nonneg_left hvar_min (le_of_lt (Real.exp_pos _))
    _ = ∑ i ∈ S, (Real.exp (-2 * M * |t|) * p i) * (X i - μt) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ S, pt i * (X i - μt) ^ 2 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (hpt_lb i hi) (sq_nonneg _)

/-- **Local Convex / SDP Certificate Floor (`Theorem 6`)**:
Suppose any local Dyson–Schwinger / reflection-positive SDP enclosure on `[-R, R]⁴` certifies that
every state satisfying the local constraints has average plaquette expectation `u ∈ [u_lo, u_hi]`.
Because both the `L⁴` torus state (`u = u_L`) and the orientation-averaged `L³ × 2L` torus state
(`u = u_{2L}`) satisfy all local constraints for `L ≥ 2 R + 2` and `α'_L(β) = 12 L⁴ (u_L - u_{2L})`,
the certified latent-heat width `24 (u_hi - u_lo)` cannot be smaller than `2 |α'_L(β)| / L⁴`. -/
public theorem local_certificate_sdp_floor
    {uLo uHi uL u2L L4 αPrime : ℝ}
    (hL4 : 0 < L4)
    (henc_L : uLo ≤ uL ∧ uL ≤ uHi)
    (henc_2L : uLo ≤ u2L ∧ u2L ≤ uHi)
    (hαPrime : αPrime = 12 * L4 * (uL - u2L)) :
    2 * |αPrime| / L4 ≤ 24 * (uHi - uLo) := by
  have hdiff : |uL - u2L| ≤ uHi - uLo := by
    rw [abs_le]
    constructor <;> linarith
  have habs_α : |αPrime| = 12 * L4 * |uL - u2L| := by
    rw [hαPrime, abs_mul, abs_of_pos (by positivity : 0 < 12 * L4)]
  rw [habs_α]
  have hL4_ne : L4 ≠ 0 := ne_of_gt hL4
  have hsimp : 2 * (12 * L4 * |uL - u2L|) / L4 = 24 * |uL - u2L| := by
    field_simp [hL4_ne]; ring
  rw [hsimp]
  linarith

end TruthMines.Results.YangMills4DMassGap.ResearchWeld

end
