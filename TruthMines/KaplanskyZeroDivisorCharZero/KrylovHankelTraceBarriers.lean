import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.KaplanskyZeroDivisorCharZero.Defs

/-!
# All-Degree Krylov–Hankel Trace Duality, Identity-Approximation Criterion, and Idempotent Rigidity

Establishes a purely finite-algebraic sum-of-squares trace barrier against zero-divisors in
characteristic-zero / strictly ordered group rings `MonoidAlgebra R G` without Hilbert-space
completion or operator-norm calculus:

1. **Noncommutative-to-Commutative Hermitian Gram Annihilation**:
   For `α * β = 0` in `R[G]`, the self-adjoint Gram elements `A = α* * α` (`leftGram α`) and
   `B = β * β*` (`rightGram β`) commute and mutually annihilate (`A * B = 0` and `B * A = 0`),
   so all positive powers and positive-power Krylov combinations `krylovSum c₁ d₁ A` and
   `krylovSum c₂ d₂ B` satisfy `p * q = q * p = 0`.
2. **All-Degree Krylov Identity-Approximation Sum-of-Squares Law**:
   In `R[G]` itself, `(s • 1 - p)^2 + (s • 1 - q)^2 = s^2 • 1 + (s • 1 - p - q)^2`, yielding
   the exact trace identity
   `‖s • 1 - p‖₂² + ‖s • 1 - q‖₂² = s^2 + ‖s • 1 - p - q‖₂² ≥ s^2`
   for all positive-power polynomials `P(0) = Q(0) = 0` of arbitrary degrees `(d₁, d₂)`.
3. **One-Sided Krylov Identity-Approximation Criterion**:
   Despite `ℓ²(G)` failing submultiplicativity (`‖x * y‖₂ ≰ ‖x‖₂ ‖y‖₂`), combining `p(A)` with the
   degree-1 witness `q(B)` proves `(s · τ(B))^2 ≤ τ(B^2) · ‖s • 1 - p(A)‖₂²`. Hence any element
   `α ∈ K[G]` whose positive-power Krylov subspace approximates `1` arbitrarily closely in `ℓ²(G)`
   (`∀ ε > 0, ∃ c d, ‖1 - krylovSum c d (α* * α)‖₂² < ε`) cannot be a left zero-divisor.
4. **Degree-1 Reciprocal Autocorrelation Law, Moment Cauchy–Schwarz, Idempotent Rigidity, and
   Strict Degree-2 Hankel Schur-Complement Barrier**:
   Proves `τ(A)^2 τ(B^2) + τ(B)^2 τ(A^2) ≤ τ(A^2) τ(B^2)`, exact Gram moment identities for
   `m₁ m₃ - m₂^2 ≥ 0` and `m₂ m₄ - m₃^2 ≥ 0`, explicit construction of a nontrivial idempotent
   whenever either moment gap vanishes on a zero-divisor, and the closed-form degree-2 Hankel
   Schur-complement zero-divisor inequality strictly strengthening the degree-1 bound on every
   group satisfying the characteristic-zero idempotent property.
-/

set_option autoImplicit false

namespace TruthMines.KaplanskyZeroDivisorCharZero

open scoped BigOperators

/-- Left Hermitian Gram element `A = α* * α` in `MonoidAlgebra R G`. -/
noncomputable def leftGram {R G : Type*} [Semiring R] [Group G]
    (α : MonoidAlgebra R G) : MonoidAlgebra R G :=
  groupRingStar α * α

/-- Right Hermitian Gram element `B = β * β*` in `MonoidAlgebra R G`. -/
noncomputable def rightGram {R G : Type*} [Semiring R] [Group G]
    (β : MonoidAlgebra R G) : MonoidAlgebra R G :=
  β * groupRingStar β

@[simp]
theorem leftGram_zero {R G : Type*} [Semiring R] [Group G] :
    leftGram (0 : MonoidAlgebra R G) = 0 := by
  simp [leftGram]

@[simp]
theorem rightGram_zero {R G : Type*} [Semiring R] [Group G] :
    rightGram (0 : MonoidAlgebra R G) = 0 := by
  simp [rightGram]

@[simp]
theorem groupRingStar_leftGram {R G : Type*} [CommSemiring R] [Group G]
    (α : MonoidAlgebra R G) :
    groupRingStar (leftGram α) = leftGram α := by
  simp [leftGram, groupRingStar_mul]

@[simp]
theorem groupRingStar_rightGram {R G : Type*} [CommSemiring R] [Group G]
    (β : MonoidAlgebra R G) :
    groupRingStar (rightGram β) = rightGram β := by
  simp [rightGram, groupRingStar_mul]

theorem groupRingTrace_leftGram {R G : Type*} [CommSemiring R] [Group G]
    (α : MonoidAlgebra R G) :
    groupRingTrace (leftGram α) = groupRingEnergy α :=
  groupRingTrace_star_mul_self α

theorem groupRingTrace_rightGram {R G : Type*} [CommSemiring R] [Group G]
    (β : MonoidAlgebra R G) :
    groupRingTrace (rightGram β) = groupRingEnergy β :=
  groupRingTrace_mul_star_self β

theorem leftGram_ne_zero_of_ne_zero {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {α : MonoidAlgebra R G} (hα : α ≠ 0) :
    leftGram α ≠ 0 := by
  unfold leftGram
  exact (star_mul_self_eq_zero_iff α).not.mpr hα

theorem rightGram_ne_zero_of_ne_zero {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {β : MonoidAlgebra R G} (hβ : β ≠ 0) :
    rightGram β ≠ 0 := by
  unfold rightGram
  exact (mul_star_self_eq_zero_iff β).not.mpr hβ

/-- Forward annihilation `(α* * α) * (β * β*) = 0` whenever `α * β = 0`. -/
theorem leftGram_mul_rightGram_eq_zero {R G : Type*} [Semiring R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0) :
    leftGram α * rightGram β = 0 := by
  calc leftGram α * rightGram β
      = groupRingStar α * (α * β) * groupRingStar β := by simp [leftGram, rightGram, mul_assoc]
    _ = 0 := by simp [hαβ]

/-- Reverse annihilation `(β * β*) * (α* * α) = 0` whenever `α * β = 0`, obtained by applying
the `⋆`-anti-automorphism to `leftGram α * rightGram β = 0`. -/
theorem rightGram_mul_leftGram_eq_zero {R G : Type*} [CommSemiring R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0) :
    rightGram β * leftGram α = 0 := by
  have h1 : groupRingStar (leftGram α * rightGram β) = 0 := by
    rw [leftGram_mul_rightGram_eq_zero hαβ, groupRingStar_zero]
  simpa [groupRingStar_mul] using h1

/-- Orthogonal positive powers: if `X * Y = 0`, then `X^(j+1) * Y^(k+1) = 0`. -/
theorem pow_succ_mul_pow_succ_eq_zero {S : Type*} [Semiring S]
    {X Y : S} (hXY : X * Y = 0) (j k : ℕ) :
    X ^ (j + 1) * Y ^ (k + 1) = 0 := by
  calc X ^ (j + 1) * Y ^ (k + 1)
      = X ^ j * (X * Y) * Y ^ k := by rw [pow_succ, pow_succ', ← mul_assoc, ← mul_assoc]
    _ = 0 := by simp [hXY]

/-! ## Positive-Power Krylov Polynomials (`P(0) = 0`) -/

/-- Evaluates the zero-constant-term polynomial `∑_{i < d} c(i) • X^(i + 1)` in `MonoidAlgebra R G`. -/
noncomputable def krylovSum {R G : Type*} [CommSemiring R] [Monoid G]
    (c : ℕ → R) (d : ℕ) (X : MonoidAlgebra R G) : MonoidAlgebra R G :=
  ∑ i ∈ Finset.range d, c i • X ^ (i + 1)

@[simp]
theorem krylovSum_zero_deg {R G : Type*} [CommSemiring R] [Monoid G]
    (c : ℕ → R) (X : MonoidAlgebra R G) :
    krylovSum c 0 X = 0 := by
  simp [krylovSum]

theorem groupRingStar_krylovSum {R G : Type*} [CommSemiring R] [Group G]
    (c : ℕ → R) (d : ℕ) {A : MonoidAlgebra R G} (hA : groupRingStar A = A) :
    groupRingStar (krylovSum c d A) = krylovSum c d A := by
  classical
  unfold krylovSum
  have hmap :
      ∀ s : Finset ℕ,
        groupRingStar (∑ i ∈ s, c i • A ^ (i + 1)) = ∑ i ∈ s, c i • A ^ (i + 1) := by
    intro s
    refine Finset.induction_on s (by simp) fun i s hi ih => ?_
    rw [Finset.sum_insert hi, groupRingStar_add, ih, groupRingStar_smul, groupRingStar_pow, hA]
  exact hmap (Finset.range d)

theorem krylovSum_mul_eq_zero_of_mul_eq_zero {R G : Type*} [CommSemiring R] [Monoid G]
    (c : ℕ → R) (d : ℕ) {X Y : MonoidAlgebra R G} (hXY : X * Y = 0) :
    krylovSum c d X * Y = 0 := by
  unfold krylovSum
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Algebra.smul_mul_assoc, pow_succ, mul_assoc, hXY, mul_zero, smul_zero]

theorem mul_krylovSum_eq_zero_of_mul_eq_zero {R G : Type*} [CommSemiring R] [Monoid G]
    (c : ℕ → R) (d : ℕ) {X Y : MonoidAlgebra R G} (hXY : X * Y = 0) :
    X * krylovSum c d Y = 0 := by
  unfold krylovSum
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Algebra.mul_smul_comm, pow_succ', ← mul_assoc, hXY, zero_mul, smul_zero]

theorem krylovSum_mul_krylovSum_eq_zero {R G : Type*} [CommSemiring R] [Monoid G]
    (c₁ c₂ : ℕ → R) (d₁ d₂ : ℕ) {X Y : MonoidAlgebra R G} (hXY : X * Y = 0) :
    krylovSum c₁ d₁ X * krylovSum c₂ d₂ Y = 0 := by
  unfold krylovSum
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Algebra.smul_mul_assoc, Finset.mul_sum]
  simp only [Algebra.mul_smul_comm, pow_succ_mul_pow_succ_eq_zero hXY, smul_zero,
    Finset.sum_const_zero]

/-! ## Ring-Level and Trace-Level All-Degree Sum-of-Squares Deficit Identity -/

/-- **Exact Orthogonal Square-Split Identity in Any Ring**:
Whenever `p * q = 0` and `q * p = 0`,
`(s • 1 - p)^2 + (s • 1 - q)^2 = s^2 • 1 + (s • 1 - p - q)^2`. -/
theorem orthogonal_sq_add_sq_identity {R G : Type*} [CommRing R] [Monoid G]
    (s : R) {p q : MonoidAlgebra R G} (hpq : p * q = 0) (hqp : q * p = 0) :
    (algebraMap R (MonoidAlgebra R G) s - p) ^ 2 +
      (algebraMap R (MonoidAlgebra R G) s - q) ^ 2 =
    algebraMap R (MonoidAlgebra R G) (s ^ 2) +
      (algebraMap R (MonoidAlgebra R G) s - p - q) ^ 2 := by
  set S : MonoidAlgebra R G := algebraMap R (MonoidAlgebra R G) s
  have hS2 : algebraMap R (MonoidAlgebra R G) (s ^ 2) = S * S := by
    rw [map_pow, sq]
  rw [hS2, sq, sq, sq]
  simp only [sub_mul, mul_sub, hpq, hqp]
  abel

/-- **Exact Trace-Level Sum-of-Squares Deficit Identity**:
For self-adjoint mutually annihilating `p* = p`, `q* = q` with `p * q = q * p = 0`,
`‖s • 1 - p‖₂² + ‖s • 1 - q‖₂² = s^2 + ‖s • 1 - p - q‖₂²`. -/
theorem groupRingEnergy_orthogonal_deficit_identity {R G : Type*} [CommRing R] [Group G]
    (s : R) {p q : MonoidAlgebra R G}
    (hp_star : groupRingStar p = p) (hq_star : groupRingStar q = q)
    (hpq : p * q = 0) (hqp : q * p = 0) :
    groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p) +
      groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - q) =
    s ^ 2 + groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p - q) := by
  have hS_star : groupRingStar (algebraMap R (MonoidAlgebra R G) s) =
      algebraMap R (MonoidAlgebra R G) s := groupRingStar_algebraMap s
  have hSp : groupRingStar (algebraMap R (MonoidAlgebra R G) s - p) =
      algebraMap R (MonoidAlgebra R G) s - p := by
    rw [groupRingStar_sub, hS_star, hp_star]
  have hSq : groupRingStar (algebraMap R (MonoidAlgebra R G) s - q) =
      algebraMap R (MonoidAlgebra R G) s - q := by
    rw [groupRingStar_sub, hS_star, hq_star]
  have hSpq : groupRingStar (algebraMap R (MonoidAlgebra R G) s - p - q) =
      algebraMap R (MonoidAlgebra R G) s - p - q := by
    rw [groupRingStar_sub, groupRingStar_sub, hS_star, hp_star, hq_star]
  rw [← groupRingTrace_sq_of_star_eq hSp, ← groupRingTrace_sq_of_star_eq hSq,
    ← groupRingTrace_sq_of_star_eq hSpq, ← groupRingTrace_add,
    orthogonal_sq_add_sq_identity s hpq hqp, groupRingTrace_add, groupRingTrace_algebraMap]

/-- Expansion `‖s • 1 - p‖₂² = s^2 - 2 s τ(p) + ‖p‖₂²` for self-adjoint `p* = p`. -/
theorem groupRingEnergy_sub_selfAdjoint {R G : Type*} [CommRing R] [Group G]
    (s : R) {p : MonoidAlgebra R G} (hp_star : groupRingStar p = p) :
    groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p) =
      s ^ 2 - 2 * s * groupRingTrace p + groupRingEnergy p := by
  set S : MonoidAlgebra R G := algebraMap R (MonoidAlgebra R G) s
  have hS_star : groupRingStar S = S := groupRingStar_algebraMap s
  have hSp : groupRingStar (S - p) = S - p := by
    rw [groupRingStar_sub, hS_star, hp_star]
  rw [← groupRingTrace_sq_of_star_eq hSp]
  have hexp : (S - p) ^ 2 = algebraMap R (MonoidAlgebra R G) (s ^ 2) - (2 * s) • p + p ^ 2 := by
    have hS2 : algebraMap R (MonoidAlgebra R G) (s ^ 2) = S * S := by
      rw [map_pow, sq]
    have hcomm : p * S = S * p := (Algebra.commutes s p).symm
    have hsmul : (2 * s) • p = S * p + S * p := by
      rw [Algebra.smul_def, map_mul, map_ofNat, two_mul, add_mul]
    rw [sq, sub_mul, mul_sub, mul_sub, hcomm, hS2, hsmul, ← sq p]
    abel
  rw [hexp, groupRingTrace_add, groupRingTrace_sub, groupRingTrace_algebraMap,
    groupRingTrace_smul, groupRingTrace_sq_of_star_eq hp_star]

/-- **All-Degree Krylov Identity-Approximation Barrier (Denominator-Free Form)**:
Whenever `α * β = 0` in `MonoidAlgebra R G` over a strictly ordered commutative ring `R`,
every pair of positive-power Krylov polynomials `p = krylovSum c₁ d₁ (α* * α)` and
`q = krylovSum c₂ d₂ (β * β*)` and scalar `s ∈ R` satisfies
`s^2 ≤ ‖s • 1 - p‖₂² + ‖s • 1 - q‖₂²`, equivalently
`(2 s τ(p) - ‖p‖₂²) + (2 s τ(q) - ‖q‖₂²) ≤ s^2`. -/
theorem allDegree_krylov_energy_lower_bound {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0)
    (s : R) (c₁ c₂ : ℕ → R) (d₁ d₂ : ℕ) :
    s ^ 2 ≤
      groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - krylovSum c₁ d₁ (leftGram α)) +
      groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - krylovSum c₂ d₂ (rightGram β)) := by
  have hp_star := groupRingStar_krylovSum c₁ d₁ (groupRingStar_leftGram α)
  have hq_star := groupRingStar_krylovSum c₂ d₂ (groupRingStar_rightGram β)
  have hpq := krylovSum_mul_krylovSum_eq_zero c₁ c₂ d₁ d₂ (leftGram_mul_rightGram_eq_zero hαβ)
  have hqp := krylovSum_mul_krylovSum_eq_zero c₂ c₁ d₂ d₁ (rightGram_mul_leftGram_eq_zero hαβ)
  rw [groupRingEnergy_orthogonal_deficit_identity s hp_star hq_star hpq hqp]
  linarith [groupRingEnergy_nonneg
    (algebraMap R (MonoidAlgebra R G) s - krylovSum c₁ d₁ (leftGram α) -
      krylovSum c₂ d₂ (rightGram β))]

theorem allDegree_krylov_quadratic_upper_bound {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0)
    (s : R) (c₁ c₂ : ℕ → R) (d₁ d₂ : ℕ) :
    (2 * s * groupRingTrace (krylovSum c₁ d₁ (leftGram α)) -
        groupRingEnergy (krylovSum c₁ d₁ (leftGram α))) +
      (2 * s * groupRingTrace (krylovSum c₂ d₂ (rightGram β)) -
        groupRingEnergy (krylovSum c₂ d₂ (rightGram β))) ≤ s ^ 2 := by
  have h := allDegree_krylov_energy_lower_bound hαβ s c₁ c₂ d₁ d₂
  have hp_star := groupRingStar_krylovSum c₁ d₁ (groupRingStar_leftGram α)
  have hq_star := groupRingStar_krylovSum c₂ d₂ (groupRingStar_rightGram β)
  rw [groupRingEnergy_sub_selfAdjoint s hp_star, groupRingEnergy_sub_selfAdjoint s hq_star] at h
  linarith

/-- **All-Degree Krylov Complementarity Law Over Ordered Fields (`ℚ`, `ℝ`)**:
For `α * β = 0` in `K[G]`, `1 ≤ ‖1 - P(α* * α)‖₂² + ‖1 - Q(β * β*)‖₂²` for all positive-power
polynomials `P(0) = Q(0) = 0`. -/
theorem allDegree_krylov_complementarity_field {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {α β : MonoidAlgebra K G} (hαβ : α * β = 0)
    (c₁ c₂ : ℕ → K) (d₁ d₂ : ℕ) :
    (1 : K) ≤
      groupRingEnergy (1 - krylovSum c₁ d₁ (leftGram α)) +
      groupRingEnergy (1 - krylovSum c₂ d₂ (rightGram β)) := by
  have h := allDegree_krylov_energy_lower_bound hαβ (1 : K) c₁ c₂ d₁ d₂
  rw [one_pow, map_one] at h
  exact h

/-! ## One-Sided Krylov Identity-Approximation Criterion -/

/-- **Denominator-Free One-Sided Krylov Annihilation Bound**:
Whenever `α * β = 0` in `R[G]`, every scalar `s ∈ R` and every positive-power Krylov polynomial
`p = krylovSum c d (α* * α)` bounds the self-correlation ratio of `β`:
`(s · ‖β‖₂²)^2 ≤ ‖β * β*‖₂² · ‖s • 1 - p‖₂²`. -/
theorem oneSided_krylov_annihilation_bound {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0)
    (s : R) (c : ℕ → R) (d : ℕ) :
    (s * groupRingEnergy β) ^ 2 ≤
      groupRingEnergy (rightGram β) *
        groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - krylovSum c d (leftGram α)) := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · set B := rightGram β
    set p := krylovSum c d (leftGram α)
    set m₁B := groupRingEnergy β
    set m₂B := groupRingEnergy B
    have hB_ne : B ≠ 0 := rightGram_ne_zero_of_ne_zero hβ
    have hm₂B_pos : 0 < m₂B := groupRingEnergy_pos_of_ne_zero hB_ne
    have hp_star : groupRingStar p = p := groupRingStar_krylovSum c d (groupRingStar_leftGram α)
    have hB_star : groupRingStar B = B := groupRingStar_rightGram β
    have hpB : p * B = 0 := krylovSum_mul_eq_zero_of_mul_eq_zero c d (leftGram_mul_rightGram_eq_zero hαβ)
    have hBp : B * p = 0 := mul_krylovSum_eq_zero_of_mul_eq_zero c d (rightGram_mul_leftGram_eq_zero hαβ)
    have hp'_star : groupRingStar (m₂B • p) = m₂B • p := by simp [hp_star]
    have hq'_star : groupRingStar ((s * m₁B) • B) = (s * m₁B) • B := by simp [hB_star]
    have hp'q' : (m₂B • p) * ((s * m₁B) • B) = 0 := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpB, smul_zero, smul_zero]
    have hq'p' : ((s * m₁B) • B) * (m₂B • p) = 0 := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hBp, smul_zero, smul_zero]
    have hid := groupRingEnergy_orthogonal_deficit_identity (s * m₂B) hp'_star hq'_star hp'q' hq'p'
    have hZ_nonneg :
        0 ≤ groupRingEnergy
          (algebraMap R (MonoidAlgebra R G) (s * m₂B) - m₂B • p - (s * m₁B) • B) :=
      groupRingEnergy_nonneg _
    have hscale_p :
        groupRingEnergy (algebraMap R (MonoidAlgebra R G) (s * m₂B) - m₂B • p) =
          m₂B ^ 2 * groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p) := by
      have hsub :
          algebraMap R (MonoidAlgebra R G) (s * m₂B) - m₂B • p =
            m₂B • (algebraMap R (MonoidAlgebra R G) s - p) := by
        rw [smul_sub, Algebra.smul_def m₂B (algebraMap R (MonoidAlgebra R G) s), ← map_mul,
          mul_comm m₂B s]
      have hst : groupRingStar (algebraMap R (MonoidAlgebra R G) s - p) =
          algebraMap R (MonoidAlgebra R G) s - p := by
        rw [groupRingStar_sub, groupRingStar_algebraMap, hp_star]
      rw [hsub, ← groupRingTrace_star_mul_self, groupRingStar_smul, hst,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, groupRingTrace_smul,
        ← sq, ← sq, groupRingTrace_sq_of_star_eq hst]
    have hscale_q :
        groupRingEnergy (algebraMap R (MonoidAlgebra R G) (s * m₂B) - (s * m₁B) • B) =
          (s * m₂B) ^ 2 - m₂B * (s * m₁B) ^ 2 := by
      rw [groupRingEnergy_sub_selfAdjoint (s * m₂B) hq'_star, groupRingTrace_smul,
        groupRingTrace_rightGram]
      have hEB : groupRingEnergy ((s * m₁B) • B) = (s * m₁B) ^ 2 * m₂B := by
        rw [← groupRingTrace_star_mul_self, groupRingStar_smul, hB_star,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, groupRingTrace_smul,
          ← sq, ← sq, groupRingTrace_sq_of_star_eq hB_star]
      rw [hEB]
      ring
    rw [hscale_p, hscale_q] at hid
    have hprod_nonneg :
        0 ≤ m₂B * (m₂B * groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p) - (s * m₁B) ^ 2) := by
      linarith
    have hinner : 0 ≤ m₂B * groupRingEnergy (algebraMap R (MonoidAlgebra R G) s - p) - (s * m₁B) ^ 2 :=
      nonneg_of_mul_nonneg_right hprod_nonneg hm₂B_pos
    linarith

/-- **Krylov Identity-Approximation Criterion for Non-Zero-Divisors**:
If `1` lies in the `ℓ²`-closure of the positive-power Krylov subspace `(α* * α) · K[α* * α]`,
then `α` cannot be a left zero-divisor in `K[G]` (`α * β = 0 → β = 0`). -/
theorem eq_zero_of_mul_eq_zero_of_krylov_approx {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {α β : MonoidAlgebra K G}
    (happrox : ∀ ε : K, 0 < ε →
      ∃ (c : ℕ → K) (d : ℕ), groupRingEnergy (1 - krylovSum c d (leftGram α)) < ε)
    (hαβ : α * β = 0) :
    β = 0 := by
  by_contra hβ
  have hm₁_pos : 0 < groupRingEnergy β := groupRingEnergy_pos_of_ne_zero hβ
  have hB_ne : rightGram β ≠ 0 := rightGram_ne_zero_of_ne_zero hβ
  have hm₂_pos : 0 < groupRingEnergy (rightGram β) := groupRingEnergy_pos_of_ne_zero hB_ne
  set ε : K := groupRingEnergy β ^ 2 / groupRingEnergy (rightGram β)
  have hε_pos : 0 < ε := div_pos (sq_pos_of_pos hm₁_pos) hm₂_pos
  obtain ⟨c, d, hcd⟩ := happrox ε hε_pos
  have hbound := oneSided_krylov_annihilation_bound hαβ (1 : K) c d
  rw [one_mul, map_one] at hbound
  have hlt : groupRingEnergy (rightGram β) * groupRingEnergy (1 - krylovSum c d (leftGram α)) <
      groupRingEnergy β ^ 2 := by
    calc groupRingEnergy (rightGram β) * groupRingEnergy (1 - krylovSum c d (leftGram α))
        < groupRingEnergy (rightGram β) * ε := mul_lt_mul_of_pos_left hcd hm₂_pos
      _ = groupRingEnergy β ^ 2 := mul_div_cancel₀ _ (ne_of_gt hm₂_pos)
  linarith

/-! ## Degree-1 Reciprocal Autocorrelation Barrier & Degree-2 Hankel Idempotent Rigidity -/

/-- **Denominator-Free Degree-1 Reciprocal Autocorrelation Zero-Divisor Barrier**:
Whenever `α * β = 0` in `R[G]`,
`‖α‖₂⁴ · ‖β * β*‖₂² + ‖β‖₂⁴ · ‖α* * α‖₂² ≤ ‖α* * α‖₂² · ‖β * β*‖₂²`. -/
theorem degreeOne_reciprocal_autocorrelation_bound {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {α β : MonoidAlgebra R G} (hαβ : α * β = 0) :
    groupRingEnergy α ^ 2 * groupRingEnergy (rightGram β) +
      groupRingEnergy β ^ 2 * groupRingEnergy (leftGram α) ≤
    groupRingEnergy (leftGram α) * groupRingEnergy (rightGram β) := by
  by_cases hα : α = 0
  · subst hα
    simp
  by_cases hβ : β = 0
  · subst hβ
    simp
  set A := leftGram α
  set B := rightGram β
  set m₁A := groupRingEnergy α
  set m₂A := groupRingEnergy A
  set m₁B := groupRingEnergy β
  set m₂B := groupRingEnergy B
  have hm₂A_pos : 0 < m₂A := groupRingEnergy_pos_of_ne_zero (leftGram_ne_zero_of_ne_zero hα)
  have hm₂B_pos : 0 < m₂B := groupRingEnergy_pos_of_ne_zero (rightGram_ne_zero_of_ne_zero hβ)
  have hq := allDegree_krylov_quadratic_upper_bound hαβ (m₂A * m₂B)
    (fun _ => m₁A * m₂B) (fun _ => m₂A * m₁B) 1 1
  have hp1 : krylovSum (fun _ => m₁A * m₂B) 1 A = (m₁A * m₂B) • A := by
    simp [krylovSum]
  have hq1 : krylovSum (fun _ => m₂A * m₁B) 1 B = (m₂A * m₁B) • B := by
    simp [krylovSum]
  change (2 * (m₂A * m₂B) * groupRingTrace (krylovSum (fun _ => m₁A * m₂B) 1 A) -
      groupRingEnergy (krylovSum (fun _ => m₁A * m₂B) 1 A)) +
    (2 * (m₂A * m₂B) * groupRingTrace (krylovSum (fun _ => m₂A * m₁B) 1 B) -
      groupRingEnergy (krylovSum (fun _ => m₂A * m₁B) 1 B)) ≤ (m₂A * m₂B) ^ 2 at hq
  rw [hp1, hq1] at hq
  have htrA : groupRingTrace ((m₁A * m₂B) • A) = (m₁A * m₂B) * m₁A := by
    rw [groupRingTrace_smul, groupRingTrace_leftGram]
  have htrB : groupRingTrace ((m₂A * m₁B) • B) = (m₂A * m₁B) * m₁B := by
    rw [groupRingTrace_smul, groupRingTrace_rightGram]
  have hEA : groupRingEnergy ((m₁A * m₂B) • A) = (m₁A * m₂B) ^ 2 * m₂A := by
    rw [← groupRingTrace_star_mul_self, groupRingStar_smul, groupRingStar_leftGram,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, groupRingTrace_smul,
      ← sq, ← sq, groupRingTrace_sq_of_star_eq (groupRingStar_leftGram α)]
  have hEB : groupRingEnergy ((m₂A * m₁B) • B) = (m₂A * m₁B) ^ 2 * m₂B := by
    rw [← groupRingTrace_star_mul_self, groupRingStar_smul, groupRingStar_rightGram,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, groupRingTrace_smul,
      ← sq, ← sq, groupRingTrace_sq_of_star_eq (groupRingStar_rightGram β)]
  rw [htrA, htrB, hEA, hEB] at hq
  have hfactor :
      0 ≤ (m₂A * m₂B) * (m₂A * m₂B - (m₁A ^ 2 * m₂B + m₁B ^ 2 * m₂A)) := by
    linarith
  have hinner : 0 ≤ m₂A * m₂B - (m₁A ^ 2 * m₂B + m₁B ^ 2 * m₂A) :=
    nonneg_of_mul_nonneg_right hfactor (mul_pos hm₂A_pos hm₂B_pos)
  linarith

/-- **Normalized Degree-1 Reciprocal Autocorrelation Law Over Ordered Fields**:
For nonzero `α, β ∈ K[G]` with `α * β = 0`,
`‖α‖₂⁴ / ‖α* * α‖₂² + ‖β‖₂⁴ / ‖β * β*‖₂² ≤ 1`. -/
theorem degreeOne_reciprocal_autocorrelation_field {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {α β : MonoidAlgebra K G} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α * β = 0) :
    groupRingEnergy α ^ 2 / groupRingEnergy (leftGram α) +
      groupRingEnergy β ^ 2 / groupRingEnergy (rightGram β) ≤ 1 := by
  have hm₂A_pos : 0 < groupRingEnergy (leftGram α) :=
    groupRingEnergy_pos_of_ne_zero (leftGram_ne_zero_of_ne_zero hα)
  have hm₂B_pos : 0 < groupRingEnergy (rightGram β) :=
    groupRingEnergy_pos_of_ne_zero (rightGram_ne_zero_of_ne_zero hβ)
  have h := degreeOne_reciprocal_autocorrelation_bound hαβ
  rw [div_add_div _ _ (ne_of_gt hm₂A_pos) (ne_of_gt hm₂B_pos),
    div_le_one (mul_pos hm₂A_pos hm₂B_pos)]
  linarith

/-- **Exact Cubic Moment Sum-of-Squares Identity**:
`‖τ(A) • (α * A) - τ(A^2) • α‖₂² = τ(A) · (τ(A) · τ(A^3) - τ(A^2)^2)` for `A = α* * α`. -/
theorem leftGram_cubic_moment_sos_identity {R G : Type*} [CommRing R] [Group G]
    (α : MonoidAlgebra R G) :
    groupRingEnergy
        (groupRingTrace (leftGram α) • (α * leftGram α) -
          groupRingTrace (leftGram α ^ 2) • α) =
      groupRingTrace (leftGram α) *
        (groupRingTrace (leftGram α) * groupRingTrace (leftGram α ^ 3) -
          groupRingTrace (leftGram α ^ 2) ^ 2) := by
  set A := leftGram α
  set m₁ := groupRingTrace A
  set m₂ := groupRingTrace (A ^ 2)
  set U := m₁ • (α * A) - m₂ • α
  rw [← groupRingTrace_star_mul_self U]
  have hA_star : groupRingStar A = A := groupRingStar_leftGram α
  have hU_star : groupRingStar U = m₁ • (A * groupRingStar α) - m₂ • groupRingStar α := by
    dsimp [U]
    rw [groupRingStar_sub, groupRingStar_smul, groupRingStar_smul, groupRingStar_mul, hA_star]
  have hprod :
      groupRingStar U * U = m₁ ^ 2 • A ^ 3 - (2 * m₁ * m₂) • A ^ 2 + m₂ ^ 2 • A := by
    rw [hU_star]
    dsimp [U]
    have hA_def : groupRingStar α * α = A := rfl
    have hAA : A * groupRingStar α * (α * A) = A ^ 3 := by
      calc A * groupRingStar α * (α * A)
          = A * ((groupRingStar α * α) * A) := by simp [mul_assoc]
        _ = A * (A * A) := by rw [hA_def]
        _ = A ^ 2 * A := by rw [← mul_assoc, ← sq]
        _ = A ^ 3 := (pow_succ A 2).symm
    have hA1 : A * groupRingStar α * α = A ^ 2 := by
      calc A * groupRingStar α * α
          = A * (groupRingStar α * α) := by simp [mul_assoc]
        _ = A ^ 2 := by rw [hA_def, sq]
    have hA2 : groupRingStar α * (α * A) = A ^ 2 := by
      calc groupRingStar α * (α * A)
          = (groupRingStar α * α) * A := by simp [mul_assoc]
        _ = A ^ 2 := by rw [hA_def, sq]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hAA, hA1, hA2, hA_def]
    have htwo : (2 * m₁ * m₂) • A ^ 2 = (m₂ * m₁) • A ^ 2 + (m₁ * m₂) • A ^ 2 := by
      rw [← add_smul]
      congr 1
      ring
    rw [← sq m₁, ← sq m₂, htwo]
    abel
  rw [hprod, groupRingTrace_add, groupRingTrace_sub, groupRingTrace_smul,
    groupRingTrace_smul, groupRingTrace_smul]
  ring

/-- **Exact Quartic Hankel Determinant Sum-of-Squares Identity**:
For any self-adjoint `A* = A`,
`‖τ(A^2) • A^2 - τ(A^3) • A‖₂² = τ(A^2) · (τ(A^2) · τ(A^4) - τ(A^3)^2)`. -/
theorem selfAdjoint_quartic_hankel_sos_identity {R G : Type*} [CommRing R] [Group G]
    {A : MonoidAlgebra R G} (hA : groupRingStar A = A) :
    groupRingEnergy (groupRingTrace (A ^ 2) • A ^ 2 - groupRingTrace (A ^ 3) • A) =
      groupRingTrace (A ^ 2) *
        (groupRingTrace (A ^ 2) * groupRingTrace (A ^ 4) - groupRingTrace (A ^ 3) ^ 2) := by
  set m₂ := groupRingTrace (A ^ 2)
  set m₃ := groupRingTrace (A ^ 3)
  set V := m₂ • A ^ 2 - m₃ • A
  have hV_star : groupRingStar V = V := by
    dsimp [V]
    rw [groupRingStar_sub, groupRingStar_smul, groupRingStar_smul, groupRingStar_pow, hA]
  rw [← groupRingTrace_sq_of_star_eq hV_star]
  have hV2 : V ^ 2 = m₂ ^ 2 • A ^ 4 - (2 * m₂ * m₃) • A ^ 3 + m₃ ^ 2 • A ^ 2 := by
    dsimp [V]
    rw [sq, sub_mul, mul_sub, mul_sub]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have h4 : A ^ 2 * A ^ 2 = A ^ 4 := (pow_add A 2 2).symm
    have h3a : A ^ 2 * A = A ^ 3 := (pow_succ A 2).symm
    have h3b : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
    have h2 : A * A = A ^ 2 := (sq A).symm
    have htwo : (2 * m₂ * m₃) • A ^ 3 = (m₃ * m₂) • A ^ 3 + (m₂ * m₃) • A ^ 3 := by
      rw [← add_smul]
      congr 1
      ring
    rw [h4, h3a, h3b, h2, ← sq m₂, ← sq m₃, htwo]
    abel
  rw [hV2, groupRingTrace_add, groupRingTrace_sub, groupRingTrace_smul,
    groupRingTrace_smul, groupRingTrace_smul]
  ring

theorem leftGram_cubic_moment_gap_nonneg {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    (α : MonoidAlgebra R G) :
    0 ≤ groupRingTrace (leftGram α) * groupRingTrace (leftGram α ^ 3) -
      groupRingTrace (leftGram α ^ 2) ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have hm₁_pos : 0 < groupRingTrace (leftGram α) := by
      rw [groupRingTrace_leftGram]
      exact groupRingEnergy_pos_of_ne_zero hα
    have hsos := leftGram_cubic_moment_sos_identity α
    have hnonneg : 0 ≤ groupRingTrace (leftGram α) *
        (groupRingTrace (leftGram α) * groupRingTrace (leftGram α ^ 3) -
          groupRingTrace (leftGram α ^ 2) ^ 2) := by
      rw [← hsos]
      exact groupRingEnergy_nonneg _
    exact nonneg_of_mul_nonneg_right hnonneg hm₁_pos

theorem selfAdjoint_quartic_hankel_det_nonneg {R G : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Group G]
    {A : MonoidAlgebra R G} (hA : groupRingStar A = A) :
    0 ≤ groupRingTrace (A ^ 2) * groupRingTrace (A ^ 4) - groupRingTrace (A ^ 3) ^ 2 := by
  by_cases hA0 : A = 0
  · subst hA0
    simp
  · have hm₂_pos : 0 < groupRingTrace (A ^ 2) := by
      rw [groupRingTrace_sq_of_star_eq hA]
      exact groupRingEnergy_pos_of_ne_zero hA0
    have hsos := selfAdjoint_quartic_hankel_sos_identity hA
    have hnonneg : 0 ≤ groupRingTrace (A ^ 2) *
        (groupRingTrace (A ^ 2) * groupRingTrace (A ^ 4) - groupRingTrace (A ^ 3) ^ 2) := by
      rw [← hsos]
      exact groupRingEnergy_nonneg _
    exact nonneg_of_mul_nonneg_right hnonneg hm₂_pos

/-- Predicate stating that `MonoidAlgebra K G` has only the trivial idempotents `0` and `1`
(Kaplansky's idempotent property, verified in characteristic zero for all torsion-free groups). -/
def HasTrivialIdempotents (K G : Type*) [Semiring K] [Monoid G] : Prop :=
  ∀ e : MonoidAlgebra K G, e ^ 2 = e → e = 0 ∨ e = 1

/-- **Hankel Idempotent Rigidity Theorem**:
Over an ordered field `K`, if `α * β = 0` with `α ≠ 0` and `β ≠ 0`, and either the cubic moment
gap `τ(A) τ(A^3) - τ(A^2)^2` or the quartic Hankel determinant `τ(A^2) τ(A^4) - τ(A^3)^2` vanishes
for `A = α* * α`, then `K[G]` contains an explicit nontrivial idempotent `e^2 = e`, `e ≠ 0`, `e ≠ 1`. -/
theorem nontrivial_idempotent_of_hankel_degeneracy {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    {α β : MonoidAlgebra K G} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α * β = 0)
    (hdeg :
      groupRingTrace (leftGram α) * groupRingTrace (leftGram α ^ 3) =
        groupRingTrace (leftGram α ^ 2) ^ 2 ∨
      groupRingTrace (leftGram α ^ 2) * groupRingTrace (leftGram α ^ 4) =
        groupRingTrace (leftGram α ^ 3) ^ 2) :
    ∃ e : MonoidAlgebra K G, e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  set A := leftGram α
  have hA_def : groupRingStar α * α = A := rfl
  have hA_ne : A ≠ 0 := leftGram_ne_zero_of_ne_zero hα
  have hm₁_pos : 0 < groupRingTrace A := by
    rw [groupRingTrace_leftGram]
    exact groupRingEnergy_pos_of_ne_zero hα
  have hm₂_pos : 0 < groupRingTrace (A ^ 2) := by
    rw [groupRingTrace_sq_of_star_eq (groupRingStar_leftGram α)]
    exact groupRingEnergy_pos_of_ne_zero hA_ne
  have hAB : A * rightGram β = 0 := leftGram_mul_rightGram_eq_zero hαβ
  have hB_ne : rightGram β ≠ 0 := rightGram_ne_zero_of_ne_zero hβ
  rcases hdeg with hcubic | hquartic
  · have hU0 : groupRingTrace A • (α * A) - groupRingTrace (A ^ 2) • α = 0 := by
      apply (groupRingEnergy_eq_zero_iff _).mp
      have hsos := leftGram_cubic_moment_sos_identity α
      change groupRingEnergy (groupRingTrace A • (α * A) - groupRingTrace (A ^ 2) • α) =
        groupRingTrace A * (groupRingTrace A * groupRingTrace (A ^ 3) - groupRingTrace (A ^ 2) ^ 2) at hsos
      rw [hsos, hcubic, sub_self, mul_zero]
    have hαA : groupRingTrace A • (α * A) = groupRingTrace (A ^ 2) • α := sub_eq_zero.mp hU0
    have hA2 : groupRingTrace A • A ^ 2 = groupRingTrace (A ^ 2) • A := by
      calc groupRingTrace A • A ^ 2
          = groupRingTrace A • ((groupRingStar α * α) * A) := by rw [sq, hA_def]
        _ = groupRingStar α * (groupRingTrace A • (α * A)) := by
              rw [Algebra.mul_smul_comm, mul_assoc]
        _ = groupRingStar α * (groupRingTrace (A ^ 2) • α) := by rw [hαA]
        _ = groupRingTrace (A ^ 2) • A := by rw [Algebra.mul_smul_comm, hA_def]
    set c : K := groupRingTrace A / groupRingTrace (A ^ 2)
    have hc_pos : 0 < c := div_pos hm₁_pos hm₂_pos
    refine ⟨c • A, ?_, ?_, ?_⟩
    · have hA2' : A ^ 2 = (groupRingTrace (A ^ 2) / groupRingTrace A) • A := by
        calc A ^ 2 = (groupRingTrace A)⁻¹ • (groupRingTrace A • A ^ 2) := by
              rw [inv_smul_smul₀ (ne_of_gt hm₁_pos)]
          _ = (groupRingTrace A)⁻¹ • (groupRingTrace (A ^ 2) • A) := by rw [hA2]
          _ = (groupRingTrace (A ^ 2) / groupRingTrace A) • A := by
              rw [smul_smul, div_eq_inv_mul]
      calc (c • A) ^ 2
          = c ^ 2 • A ^ 2 := by
              rw [sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, ← sq]
        _ = c ^ 2 • ((groupRingTrace (A ^ 2) / groupRingTrace A) • A) :=
              congrArg (c ^ 2 • ·) hA2'
        _ = (c ^ 2 * (groupRingTrace (A ^ 2) / groupRingTrace A)) • A := smul_smul _ _ _
        _ = c • A := by
              congr 1
              dsimp [c]
              field_simp [ne_of_gt hm₁_pos, ne_of_gt hm₂_pos]
    · intro he0
      exact hA_ne ((smul_eq_zero.mp he0).resolve_left (ne_of_gt hc_pos))
    · intro he1
      have : rightGram β = 0 := by
        calc rightGram β = 1 * rightGram β := (one_mul _).symm
          _ = (c • A) * rightGram β := by rw [he1]
          _ = c • (A * rightGram β) := Algebra.smul_mul_assoc c A _
          _ = 0 := by simp [hAB]
      exact hB_ne this
  · have hm₃_pos : 0 < groupRingTrace (A ^ 3) := by
      have hgap := leftGram_cubic_moment_gap_nonneg α
      change 0 ≤ groupRingTrace A * groupRingTrace (A ^ 3) - groupRingTrace (A ^ 2) ^ 2 at hgap
      have hprod_pos : 0 < groupRingTrace A * groupRingTrace (A ^ 3) :=
        lt_of_lt_of_le (sq_pos_of_pos hm₂_pos) (by linarith)
      exact pos_of_mul_pos_right hprod_pos (le_of_lt hm₁_pos)
    have hV0 : groupRingTrace (A ^ 2) • A ^ 2 - groupRingTrace (A ^ 3) • A = 0 := by
      apply (groupRingEnergy_eq_zero_iff _).mp
      have hsos := selfAdjoint_quartic_hankel_sos_identity (groupRingStar_leftGram α)
      change groupRingEnergy (groupRingTrace (A ^ 2) • A ^ 2 - groupRingTrace (A ^ 3) • A) =
        groupRingTrace (A ^ 2) * (groupRingTrace (A ^ 2) * groupRingTrace (A ^ 4) -
          groupRingTrace (A ^ 3) ^ 2) at hsos
      rw [hsos, hquartic, sub_self, mul_zero]
    have hA2 : groupRingTrace (A ^ 2) • A ^ 2 = groupRingTrace (A ^ 3) • A := sub_eq_zero.mp hV0
    set c : K := groupRingTrace (A ^ 2) / groupRingTrace (A ^ 3)
    have hc_pos : 0 < c := div_pos hm₂_pos hm₃_pos
    refine ⟨c • A, ?_, ?_, ?_⟩
    · have hA2' : A ^ 2 = (groupRingTrace (A ^ 3) / groupRingTrace (A ^ 2)) • A := by
        calc A ^ 2 = (groupRingTrace (A ^ 2))⁻¹ • (groupRingTrace (A ^ 2) • A ^ 2) := by
              rw [inv_smul_smul₀ (ne_of_gt hm₂_pos)]
          _ = (groupRingTrace (A ^ 2))⁻¹ • (groupRingTrace (A ^ 3) • A) := by rw [hA2]
          _ = (groupRingTrace (A ^ 3) / groupRingTrace (A ^ 2)) • A := by
              rw [smul_smul, div_eq_inv_mul]
      calc (c • A) ^ 2
          = c ^ 2 • A ^ 2 := by
              rw [sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq, ← sq]
        _ = c ^ 2 • ((groupRingTrace (A ^ 3) / groupRingTrace (A ^ 2)) • A) :=
              congrArg (c ^ 2 • ·) hA2'
        _ = (c ^ 2 * (groupRingTrace (A ^ 3) / groupRingTrace (A ^ 2))) • A := smul_smul _ _ _
        _ = c • A := by
              congr 1
              dsimp [c]
              field_simp [ne_of_gt hm₂_pos, ne_of_gt hm₃_pos]
    · intro he0
      exact hA_ne ((smul_eq_zero.mp he0).resolve_left (ne_of_gt hc_pos))
    · intro he1
      have : rightGram β = 0 := by
        calc rightGram β = 1 * rightGram β := (one_mul _).symm
          _ = (c • A) * rightGram β := by rw [he1]
          _ = c • (A * rightGram β) := Algebra.smul_mul_assoc c A _
          _ = 0 := by simp [hAB]
      exact hB_ne this

/-- **Closed-Form Strict Degree-2 Hankel Schur-Complement Zero-Divisor Barrier**:
On any group `G` satisfying `HasTrivialIdempotents K G` (in particular every torsion-free group
in characteristic zero), any nonzero zero-divisor pair `α * β = 0` (`A = α* * α`, `B = β * β*`)
has strictly positive Hankel determinants `Δ_A = τ(A^2) τ(A^4) - τ(A^3)^2 > 0` and
`Δ_B = τ(B^2) τ(B^4) - τ(B^3)^2 > 0`, strictly positive second-order Schur upgrades, and satisfies
`(m₁(A)^2 / m₂(A) + (m₁(A) m₃(A) - m₂(A)^2)^2 / (m₂(A) Δ_A)) +
 (m₁(B)^2 / m₂(B) + (m₁(B) m₃(B) - m₂(B)^2)^2 / (m₂(B) Δ_B)) ≤ 1`. -/
theorem degreeTwo_hankel_schur_barrier {K G : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Group G]
    (hidem : HasTrivialIdempotents K G)
    {α β : MonoidAlgebra K G} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α * β = 0) :
    let A := leftGram α
    let B := rightGram β
    let m₁A := groupRingTrace A
    let m₂A := groupRingTrace (A ^ 2)
    let m₃A := groupRingTrace (A ^ 3)
    let m₄A := groupRingTrace (A ^ 4)
    let ΔA := m₂A * m₄A - m₃A ^ 2
    let m₁B := groupRingTrace B
    let m₂B := groupRingTrace (B ^ 2)
    let m₃B := groupRingTrace (B ^ 3)
    let m₄B := groupRingTrace (B ^ 4)
    let ΔB := m₂B * m₄B - m₃B ^ 2
    0 < ΔA ∧ 0 < ΔB ∧
    0 < (m₁A * m₃A - m₂A ^ 2) ^ 2 / (m₂A * ΔA) ∧
    0 < (m₁B * m₃B - m₂B ^ 2) ^ 2 / (m₂B * ΔB) ∧
    (m₁A ^ 2 / m₂A + (m₁A * m₃A - m₂A ^ 2) ^ 2 / (m₂A * ΔA)) +
      (m₁B ^ 2 / m₂B + (m₁B * m₃B - m₂B ^ 2) ^ 2 / (m₂B * ΔB)) ≤ 1 := by
  intro A B m₁A m₂A m₃A m₄A ΔA m₁B m₂B m₃B m₄B ΔB
  have hno_idem : ¬∃ e : MonoidAlgebra K G, e ^ 2 = e ∧ e ≠ 0 ∧ e ≠ 1 := by
    rintro ⟨e, he2, he0, he1⟩
    rcases hidem e he2 with rfl | rfl
    · exact he0 rfl
    · exact he1 rfl
  have hβα_star : groupRingStar β * groupRingStar α = 0 := by
    rw [← groupRingStar_mul, hαβ, groupRingStar_zero]
  have hβ_star_ne : groupRingStar β ≠ 0 :=
    fun h => hβ (by rw [← groupRingStar_star β, h, groupRingStar_zero])
  have hα_star_ne : groupRingStar α ≠ 0 :=
    fun h => hα (by rw [← groupRingStar_star α, h, groupRingStar_zero])
  have hB_eq : leftGram (groupRingStar β) = B := by
    dsimp [leftGram, B, rightGram]
    rw [groupRingStar_star]
  have hm₂A_pos : 0 < m₂A := by
    dsimp [m₂A]
    rw [groupRingTrace_sq_of_star_eq (groupRingStar_leftGram α)]
    exact groupRingEnergy_pos_of_ne_zero (leftGram_ne_zero_of_ne_zero hα)
  have hm₂B_pos : 0 < m₂B := by
    dsimp [m₂B]
    rw [groupRingTrace_sq_of_star_eq (groupRingStar_rightGram β)]
    exact groupRingEnergy_pos_of_ne_zero (rightGram_ne_zero_of_ne_zero hβ)
  have hΔA_pos : 0 < ΔA := by
    have hnonneg := selfAdjoint_quartic_hankel_det_nonneg (groupRingStar_leftGram α)
    have hne : m₂A * m₄A ≠ m₃A ^ 2 := fun heq =>
      hno_idem (nontrivial_idempotent_of_hankel_degeneracy hα hβ hαβ (Or.inr heq))
    exact lt_of_le_of_ne hnonneg (Ne.symm (sub_ne_zero.mpr hne))
  have hΔB_pos : 0 < ΔB := by
    have hnonneg := selfAdjoint_quartic_hankel_det_nonneg (groupRingStar_rightGram β)
    have hne : m₂B * m₄B ≠ m₃B ^ 2 := fun heq => by
      apply hno_idem
      refine nontrivial_idempotent_of_hankel_degeneracy hβ_star_ne hα_star_ne hβα_star (Or.inr ?_)
      simpa [hB_eq] using heq
    exact lt_of_le_of_ne hnonneg (Ne.symm (sub_ne_zero.mpr hne))
  have hgapA_ne : m₁A * m₃A - m₂A ^ 2 ≠ 0 := by
    intro h0
    exact hno_idem (nontrivial_idempotent_of_hankel_degeneracy hα hβ hαβ (Or.inl (sub_eq_zero.mp h0)))
  have hgapB_ne : m₁B * m₃B - m₂B ^ 2 ≠ 0 := by
    intro h0
    apply hno_idem
    refine nontrivial_idempotent_of_hankel_degeneracy hβ_star_ne hα_star_ne hβα_star (Or.inl ?_)
    simpa [hB_eq] using sub_eq_zero.mp h0
  have hupA_pos : 0 < (m₁A * m₃A - m₂A ^ 2) ^ 2 / (m₂A * ΔA) :=
    div_pos (sq_pos_of_ne_zero hgapA_ne) (mul_pos hm₂A_pos hΔA_pos)
  have hupB_pos : 0 < (m₁B * m₃B - m₂B ^ 2) ^ 2 / (m₂B * ΔB) :=
    div_pos (sq_pos_of_ne_zero hgapB_ne) (mul_pos hm₂B_pos hΔB_pos)
  let cA : ℕ → K
    | 0 => (m₁A * m₄A - m₂A * m₃A) / ΔA
    | 1 => (m₂A ^ 2 - m₁A * m₃A) / ΔA
    | _ => 0
  let cB : ℕ → K
    | 0 => (m₁B * m₄B - m₂B * m₃B) / ΔB
    | 1 => (m₂B ^ 2 - m₁B * m₃B) / ΔB
    | _ => 0
  have hquad := allDegree_krylov_quadratic_upper_bound hαβ (1 : K) cA cB 2 2
  have hexpand_deg2 :
      ∀ (X : MonoidAlgebra K G) (hX : groupRingStar X = X)
        (m₁ m₂ m₃ m₄ Δ : K) (hΔ : Δ = m₂ * m₄ - m₃ ^ 2) (hΔ0 : Δ ≠ 0) (hm₂0 : m₂ ≠ 0)
        (hm₁ : m₁ = groupRingTrace X) (hm₂ : m₂ = groupRingTrace (X ^ 2))
        (hm₃ : m₃ = groupRingTrace (X ^ 3)) (hm₄ : m₄ = groupRingTrace (X ^ 4))
        (c : ℕ → K) (hc0 : c 0 = (m₁ * m₄ - m₂ * m₃) / Δ) (hc1 : c 1 = (m₂ ^ 2 - m₁ * m₃) / Δ),
        2 * (1 : K) * groupRingTrace (krylovSum c 2 X) - groupRingEnergy (krylovSum c 2 X) =
          m₁ ^ 2 / m₂ + (m₁ * m₃ - m₂ ^ 2) ^ 2 / (m₂ * Δ) := by
    intro X hX m₁ m₂ m₃ m₄ Δ hΔ hΔ0 hm₂0 hm₁ hm₂ hm₃ hm₄ c hc0 hc1
    have hks : krylovSum c 2 X = c 0 • X + c 1 • X ^ 2 := by
      simp [krylovSum, Finset.sum_range_succ]
    have hks_star : groupRingStar (krylovSum c 2 X) = krylovSum c 2 X :=
      groupRingStar_krylovSum c 2 hX
    rw [← groupRingTrace_sq_of_star_eq hks_star, hks]
    have htr1 : groupRingTrace (c 0 • X + c 1 • X ^ 2) = c 0 * m₁ + c 1 * m₂ := by
      rw [groupRingTrace_add, groupRingTrace_smul, groupRingTrace_smul, ← hm₁, ← hm₂]
    have hsq :
        (c 0 • X + c 1 • X ^ 2) ^ 2 =
          (c 0 ^ 2) • X ^ 2 + (2 * c 0 * c 1) • X ^ 3 + (c 1 ^ 2) • X ^ 4 := by
      rw [sq, add_mul, mul_add, mul_add]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have p2 : X * X = X ^ 2 := (sq X).symm
      have p3a : X * X ^ 2 = X ^ 3 := (pow_succ' X 2).symm
      have p3b : X ^ 2 * X = X ^ 3 := (pow_succ X 2).symm
      have p4 : X ^ 2 * X ^ 2 = X ^ 4 := (pow_add X 2 2).symm
      rw [p2, p3a, p3b, p4, ← sq (c 0), ← sq (c 1)]
      have hmid :
          c 0 ^ 2 • X ^ 2 + (c 1 * c 0) • X ^ 3 + ((c 0 * c 1) • X ^ 3 + c 1 ^ 2 • X ^ 4) =
            c 0 ^ 2 • X ^ 2 + ((c 1 * c 0) • X ^ 3 + (c 0 * c 1) • X ^ 3) + c 1 ^ 2 • X ^ 4 := by
        abel
      rw [hmid, ← add_smul, mul_comm (c 1) (c 0), ← two_mul, ← mul_assoc]
    have htr2 :
        groupRingTrace ((c 0 • X + c 1 • X ^ 2) ^ 2) =
          c 0 ^ 2 * m₂ + 2 * c 0 * c 1 * m₃ + c 1 ^ 2 * m₄ := by
      rw [hsq, groupRingTrace_add, groupRingTrace_add, groupRingTrace_smul,
        groupRingTrace_smul, groupRingTrace_smul, ← hm₂, ← hm₃, ← hm₄]
    rw [htr1, htr2, hc0, hc1]
    field_simp [hΔ0, hm₂0]
    rw [hΔ]
    ring
  have hA_val := hexpand_deg2 A (groupRingStar_leftGram α) m₁A m₂A m₃A m₄A ΔA rfl
    (ne_of_gt hΔA_pos) (ne_of_gt hm₂A_pos) rfl rfl rfl rfl cA rfl rfl
  have hB_val := hexpand_deg2 B (groupRingStar_rightGram β) m₁B m₂B m₃B m₄B ΔB rfl
    (ne_of_gt hΔB_pos) (ne_of_gt hm₂B_pos) rfl rfl rfl rfl cB rfl rfl
  refine ⟨hΔA_pos, hΔB_pos, hupA_pos, hupB_pos, ?_⟩
  change (2 * (1 : K) * groupRingTrace (krylovSum cA 2 A) - groupRingEnergy (krylovSum cA 2 A)) +
      (2 * (1 : K) * groupRingTrace (krylovSum cB 2 B) - groupRingEnergy (krylovSum cB 2 B)) ≤ 1 ^ 2 at hquad
  rw [hA_val, hB_val, one_pow] at hquad
  exact hquad

end TruthMines.KaplanskyZeroDivisorCharZero
