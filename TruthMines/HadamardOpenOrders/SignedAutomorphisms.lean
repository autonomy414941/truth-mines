module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Signed Automorphisms and Prime-Order Obstructions for Real Hadamard Matrices

This module develops the general theory of prime-order signed automorphisms of real Hadamard
matrices `H ∈ {±1}^{n × n}` (`H * Hᵀ = n I_n`) and derives three universal obstructions on an
odd prime `q` dividing `|Aut_{±}(H)|` with fixed-point count `f` and orbit count `k = (n - f) / q`:

1. **Odd-Prime Diagonal Sign Normalization and Equal Fixed-Point Law**: every signed automorphism
   `(R, C)` of odd prime order `q` normalizes via diagonal `{±1}` row/column conjugation to a pair
   of ordinary permutations `(σ_R, σ_C)` of order `q` with equal fixed-point count `f < n` and
   `q ∣ (n - f)`, satisfying `f * q ≤ n` (forcing `f = 0` and an all-odd `t × t` orbit-sum matrix
   `A` with `A * Aᵀ = (t * p) I_t` whenever `n = t * p` with `1 ≤ t < p`).
2. **Universal Orbit-Dominance and Mod-8 Difference Law**: summing column-orbit totals along any
   moving row `q`-orbit yields `k` odd integers `a₁, …, a_k` whose squares sum to `n - f * q`,
   proving universally (even without `f < q`) that `f ≤ k` (equivalently `f * (q + 1) ≤ n`) and
   `8 ∣ (q - 1) * (k - f)`.
3. **Split-Orthogonality Theorem (`f < q`)**: when `0 < f < q`, the inner product of any two
   distinct fixed rows splits as an integer of absolute value `≤ f < q` plus `q` times an integer,
   forcing both parts to vanish. Consequently the `f × f` fixed block is itself a Hadamard matrix
   (`f ∈ {1, 2}` or `4 ∣ f`) and the `f × k` cycle-sign matrix has pairwise orthogonal `{±1}` rows
   (`f ≤ k` for `f ≥ 2`, `2 ∣ k` for `f ≥ 2`, and `4 ∣ k` for `f ≥ 3`).

Applied to the smallest open order of the Hadamard conjecture as of December 2026,
`n = 2676 = 4 × 3 × 223`, these three theorems eliminate `367` of the `386` odd primes `q ≤ 2676`
(and every prime `q > 223`), leaving a `19`-prime candidate superset
`order2676CandidateOddPrimes` (an upper bound on possible odd prime automorphism orders, since
existence at order `2676` and realizability of individual primes remain open) and restricting
`q > 47` to `{83, 107, 167, 191, 223}` with unique fixed-point counts `f ∈ {20, 1, 4, 2, 0}`.

### Classical Context and References

Fixed-point parity/congruence obstructions and orbit-sum frame identities for prime-order
automorphisms of symmetric block designs and Hadamard matrices go back to:
* D. R. Hughes, *Collineations and generalized incidence matrices*, Trans. Amer. Math. Soc. **86**
  (1957), 284–296;
* M. Aschbacher, *On collineation groups of symmetric block designs*, J. Combin. Theory Ser. A **11**
  (1971), 272–281;
* V. D. Tonchev, *Hadamard matrices of order 28 with automorphisms of order 13*, J. Combin. Theory
  Ser. A **35** (1983), 43–57, and *Hadamard matrices of order 28 with automorphisms of order 7*,
  J. Combin. Theory Ser. A **40** (1985), 62–81.
For the December 2026 open-order frontier (`n = 2676`), see R. Egan, I. Kotsireas, S. London, and
P. Ó Catháin (`arXiv:2610.27175v2`) and R. Hanson (`doi:10.5281/zenodo.24761030`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadamardOpenOrders

open scoped Matrix

/-! ## Real Hadamard matrices and `{±1}` row-orthogonality divisibility -/

/-- A matrix over `ℤ` has entries in `{1, -1}`. -/
def IsPmOneMatrix {m n : Type*} (M : Matrix m n ℤ) : Prop :=
  ∀ i j, M i j = 1 ∨ M i j = -1

/-- A real Hadamard matrix of order `n` is a `{±1}`-matrix `H` satisfying `H * Hᵀ = n • I_n`. -/
def IsHadamardMatrix (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsPmOneMatrix H ∧ H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

lemma IsPmOneMatrix.sq_eq_one {m n : Type*} {M : Matrix m n ℤ} (hM : IsPmOneMatrix M)
    (i : m) (j : n) : M i j * M i j = 1 := by
  rcases hM i j with h | h <;> simp [h]

lemma IsPmOneMatrix.transpose {m n : Type*} {M : Matrix m n ℤ} (hM : IsPmOneMatrix M) :
    IsPmOneMatrix M.transpose :=
  fun i j => hM j i

lemma IsPmOneMatrix.odd_sum_of_odd_card {m n : Type*} {M : Matrix m n ℤ} (hM : IsPmOneMatrix M)
    (i : m) (S : Finset n) (hOdd : Odd S.card) :
    Odd (∑ j ∈ S, M i j) := by
  have hcong : ∀ j ∈ S, Even (M i j - 1) := by
    intro j _
    rcases hM i j with h | h
    · rw [h]; exact ⟨0, by norm_num⟩
    · rw [h]; exact ⟨-1, by norm_num⟩
  have hsum_even : Even (∑ j ∈ S, (M i j - 1)) := by
    have haux : ∀ (T : Finset n), (∀ j ∈ T, Even (M i j - 1)) → Even (∑ j ∈ T, (M i j - 1)) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _; simp
      | cons a s ha ih =>
        intro hT
        rw [Finset.sum_cons]
        exact (hT a (Finset.mem_cons_self a s)).add
          (ih (fun j hj => hT j (Finset.mem_cons_of_mem hj)))
    exact haux S hcong
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_even
  rcases hsum_even with ⟨u, hu⟩
  rcases hOdd with ⟨v, hv⟩
  refine ⟨u + v, ?_⟩
  have hcast : (S.card : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
  linarith

/-- Any Hadamard matrix also satisfies `Hᵀ * H = n • I_n`, so `Hᵀ` is Hadamard. -/
theorem IsHadamardMatrix.transpose_mul_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsHadamardMatrix n H) :
    H.transpose * H = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i j
    exact Fin.elim0 i
  · let HQ : Matrix (Fin n) (Fin n) ℚ := H.map (Int.castRingHom ℚ)
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hmul : HQ * ((n : ℚ)⁻¹ • HQ.transpose) = 1 := by
      rw [Matrix.mul_smul]
      have hcast : HQ * HQ.transpose = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
        ext i j
        have hij : ((H * H.transpose) i j : ℚ) = (((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j : ℚ) := by
          exact_mod_cast congr_fun (congr_fun hH.2 i) j
        simpa [HQ, Matrix.mul_apply, Matrix.one_apply] using hij
      rw [hcast, smul_smul, inv_mul_cancel₀ hnQ, one_smul]
    have hcomm : ((n : ℚ)⁻¹ • HQ.transpose) * HQ = 1 := mul_eq_one_comm.mp hmul
    rw [Matrix.smul_mul] at hcomm
    have hHQ : HQ.transpose * HQ = (n : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      calc
        HQ.transpose * HQ = (n : ℚ) • ((n : ℚ)⁻¹ • (HQ.transpose * HQ)) := by
          rw [smul_smul, mul_inv_cancel₀ hnQ, one_smul]
        _ = (n : ℚ) • 1 := by rw [hcomm]
    ext i j
    have hij := congr_fun (congr_fun hHQ i) j
    have hij' : (((H.transpose * H) i j : ℤ) : ℚ) = (((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i j : ℚ) := by
      simpa [HQ, Matrix.mul_apply, Matrix.one_apply] using hij
    exact_mod_cast hij'

theorem IsHadamardMatrix.transpose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsHadamardMatrix n H) : IsHadamardMatrix n H.transpose :=
  ⟨hH.1.transpose, by simpa using hH.transpose_mul_self⟩

/-- Pairwise orthogonal `{±1}` rows of length `k > 0` enforce `f ≤ k`, `2 ∣ k` when `f ≥ 2`, and
`4 ∣ k` when `f ≥ 3`. -/
theorem orthogonal_pmOne_rows_constraints {f k : ℕ} (hk : 0 < k)
    {E : Matrix (Fin f) (Fin k) ℤ} (hpm : IsPmOneMatrix E)
    (horth : E * E.transpose = (k : ℤ) • (1 : Matrix (Fin f) (Fin f) ℤ)) :
    f ≤ k ∧ (2 ≤ f → 2 ∣ k) ∧ (3 ≤ f → 4 ∣ k) := by
  have hrow : ∀ a b : Fin f, a ≠ b → ∑ j : Fin k, E a j * E b j = 0 := by
    intro a b hab
    have h := congr_fun (congr_fun horth a) b
    simpa [Matrix.mul_apply, Matrix.one_apply, hab] using h
  refine ⟨?_, ?_, ?_⟩
  · let EQ : Matrix (Fin f) (Fin k) ℚ := E.map (Int.castRingHom ℚ)
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    have hcast : EQ * EQ.transpose = (k : ℚ) • (1 : Matrix (Fin f) (Fin f) ℚ) := by
      ext i j
      have hij : ((E * E.transpose) i j : ℚ) = (((k : ℤ) • (1 : Matrix (Fin f) (Fin f) ℤ)) i j : ℚ) := by
        exact_mod_cast congr_fun (congr_fun horth i) j
      simpa [EQ, Matrix.mul_apply, Matrix.one_apply] using hij
    let φ : (Fin f → ℚ) →ₗ[ℚ] (Fin k → ℚ) := Matrix.vecMulLinear EQ
    have hinj : Function.Injective φ := by
      intro u v huv
      have hmul : (u ᵥ* EQ) ᵥ* EQ.transpose = (v ᵥ* EQ) ᵥ* EQ.transpose :=
        congr_arg (· ᵥ* EQ.transpose) huv
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hcast] at hmul
      funext i
      have hi := congr_fun hmul i
      simp only [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ hkQ hi
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hrank
  · intro hf2
    let i0 : Fin f := ⟨0, by omega⟩
    let i1 : Fin f := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congr_arg Fin.val h
    have hsum : ∑ j : Fin k, E i0 j * (E i0 j + E i1 j) = (k : ℤ) := by
      have hpoint : ∀ j : Fin k, E i0 j * (E i0 j + E i1 j) = 1 + E i0 j * E i1 j := by
        intro j
        have hsq := hpm.sq_eq_one i0 j
        linarith
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hrow i0 i1 h01, add_zero]
    have hdvd : (2 : ℤ) ∣ ∑ j : Fin k, E i0 j * (E i0 j + E i1 j) := by
      refine Finset.dvd_sum fun j _ => ?_
      rcases hpm i0 j with h0 | h0 <;> rcases hpm i1 j with h1 | h1 <;>
        · rw [h0, h1]; norm_num
    rw [hsum] at hdvd
    exact Int.ofNat_dvd.mp hdvd
  · intro hf3
    let i0 : Fin f := ⟨0, by omega⟩
    let i1 : Fin f := ⟨1, by omega⟩
    let i2 : Fin f := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congr_arg Fin.val h
    have h02 : i0 ≠ i2 := fun h => by simpa [i0, i2] using congr_arg Fin.val h
    have h12 : i1 ≠ i2 := fun h => by simpa [i1, i2] using congr_arg Fin.val h
    have hsum : ∑ j : Fin k, (E i0 j + E i1 j) * (E i0 j + E i2 j) = (k : ℤ) := by
      have hpoint : ∀ j : Fin k,
          (E i0 j + E i1 j) * (E i0 j + E i2 j) =
            1 + E i0 j * E i1 j + E i0 j * E i2 j + E i1 j * E i2 j := by
        intro j
        have hsq := hpm.sq_eq_one i0 j
        linarith
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hrow i0 i1 h01, hrow i0 i2 h02, hrow i1 i2 h12]
      ring
    have hdvd : (4 : ℤ) ∣ ∑ j : Fin k, (E i0 j + E i1 j) * (E i0 j + E i2 j) := by
      refine Finset.dvd_sum fun j _ => ?_
      rcases hpm i0 j with h0 | h0 <;> rcases hpm i1 j with h1 | h1 <;>
        rcases hpm i2 j with h2 | h2 <;>
        · rw [h0, h1, h2]; norm_num
    rw [hsum] at hdvd
    exact Int.ofNat_dvd.mp hdvd

/-- Classical Hadamard order theorem: any positive Hadamard order is `1`, `2`, or divisible by `4`. -/
theorem hadamard_order_one_or_two_or_four_dvd {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHadamardMatrix n H) :
    n = 1 ∨ n = 2 ∨ 4 ∣ n := by
  by_cases h1 : n = 1
  · exact Or.inl h1
  by_cases h2 : n = 2
  · exact Or.inr (Or.inl h2)
  have h3 : 3 ≤ n := by omega
  exact Or.inr (Or.inr ((orthogonal_pmOne_rows_constraints hn hH.1 hH.2).2.2 h3))

/-! ## Signed permutations and odd-prime diagonal sign normalization -/

/-- A signed permutation of `Fin n`, acting as a monomial `{0, ±1}` matrix. -/
@[ext]
structure SignedPerm (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  sign : Fin n → ℤ
  sign_pm : ∀ i, sign i = 1 ∨ sign i = -1

namespace SignedPerm

lemma sign_sq {n : ℕ} (g : SignedPerm n) (i : Fin n) : g.sign i * g.sign i = 1 := by
  rcases g.sign_pm i with h | h <;> simp [h]

lemma pm_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

instance {n : ℕ} : One (SignedPerm n) where
  one := ⟨1, fun _ => 1, fun _ => Or.inl rfl⟩

instance {n : ℕ} : Mul (SignedPerm n) where
  mul g₁ g₂ :=
    ⟨g₁.perm * g₂.perm, fun i => g₁.sign i * g₂.sign (g₁.perm.symm i),
      fun i => pm_mul (g₁.sign_pm i) (g₂.sign_pm _)⟩

instance {n : ℕ} : Inv (SignedPerm n) where
  inv g := ⟨g.perm⁻¹, fun i => g.sign (g.perm i), fun _ => g.sign_pm _⟩

@[simp] lemma one_perm {n : ℕ} : (1 : SignedPerm n).perm = 1 := rfl
@[simp] lemma one_sign {n : ℕ} : (1 : SignedPerm n).sign = fun _ => 1 := rfl
@[simp] lemma mul_perm {n : ℕ} (g₁ g₂ : SignedPerm n) : (g₁ * g₂).perm = g₁.perm * g₂.perm := rfl
@[simp] lemma mul_sign {n : ℕ} (g₁ g₂ : SignedPerm n) (i : Fin n) :
    (g₁ * g₂).sign i = g₁.sign i * g₂.sign (g₁.perm.symm i) := rfl
@[simp] lemma inv_perm {n : ℕ} (g : SignedPerm n) : (g⁻¹).perm = g.perm⁻¹ := rfl
@[simp] lemma inv_sign {n : ℕ} (g : SignedPerm n) (i : Fin n) :
    (g⁻¹).sign i = g.sign (g.perm i) := rfl

instance {n : ℕ} : Group (SignedPerm n) where
  mul_assoc a b c := by
    ext i
    · simp [mul_assoc]
    · simp [Equiv.Perm.mul_def, mul_assoc]
  one_mul a := by
    ext i <;> simp [Equiv.Perm.one_def]
  mul_one a := by
    ext i <;> simp
  inv_mul_cancel a := by
    ext i
    · simp
    · simp only [mul_sign, inv_perm, inv_sign, one_sign, Equiv.Perm.inv_def, Equiv.symm_symm]
      exact a.sign_sq (a.perm i)

@[simp] lemma pow_perm {n : ℕ} (g : SignedPerm n) (m : ℕ) : (g ^ m).perm = g.perm ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pow_succ, ih]

/-- Diagonal signed permutation (`perm = 1`). -/
def diag {n : ℕ} (s : Fin n → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) : SignedPerm n :=
  ⟨1, s, hs⟩

@[simp] lemma diag_inv {n : ℕ} (s : Fin n → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (diag s hs)⁻¹ = diag s hs := by
  ext i <;> simp [diag, Equiv.Perm.one_def]

/-- Monomial `{0, ±1}` matrix representation of a signed permutation. -/
def toMatrix {n : ℕ} (g : SignedPerm n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j = g.perm.symm i then g.sign i else 0

lemma toMatrix_one {n : ℕ} : (1 : SignedPerm n).toMatrix = 1 := by
  ext i j
  simp [toMatrix, Matrix.one_apply, Equiv.Perm.one_def, eq_comm]

lemma toMatrix_mul {n : ℕ} (g₁ g₂ : SignedPerm n) :
    (g₁ * g₂).toMatrix = g₁.toMatrix * g₂.toMatrix := by
  ext i k
  simp only [toMatrix, Matrix.mul_apply, mul_perm, mul_sign, Equiv.Perm.mul_def,
    Equiv.symm_trans_apply]
  rw [Finset.sum_eq_single (g₁.perm.symm i)]
  · split_ifs with h <;> simp [h]
  · intro j _ hj
    simp [hj]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

lemma toMatrix_inv {n : ℕ} (g : SignedPerm n) :
    (g⁻¹).toMatrix = g.toMatrix.transpose := by
  ext i j
  simp only [toMatrix, Matrix.transpose_apply, inv_perm, inv_sign, Equiv.Perm.inv_def,
    Equiv.symm_symm]
  by_cases h : j = g.perm i
  · subst h
    simp
  · have h' : i ≠ g.perm.symm j := fun hij => h (by rw [hij, Equiv.apply_symm_apply])
    simp [h, h']

lemma toMatrix_mul_transpose {n : ℕ} (g : SignedPerm n) :
    g.toMatrix * g.toMatrix.transpose = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, mul_inv_cancel, toMatrix_one]

lemma transpose_mul_toMatrix {n : ℕ} (g : SignedPerm n) :
    g.toMatrix.transpose * g.toMatrix = 1 := by
  rw [← toMatrix_inv, ← toMatrix_mul, inv_mul_cancel, toMatrix_one]

/-- Unsigned signed permutation induced by an ordinary permutation. -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : SignedPerm n :=
  ⟨σ, fun _ => 1, fun _ => Or.inl rfl⟩

@[simp] lemma ofPerm_one {n : ℕ} : ofPerm (1 : Equiv.Perm (Fin n)) = 1 := rfl

lemma ofPerm_injective {n : ℕ} : Function.Injective (@ofPerm n) := by
  intro σ₁ σ₂ h
  exact congr_arg SignedPerm.perm h

lemma pow_sign_apply {n : ℕ} (g : SignedPerm n) (m : ℕ) (x : Fin n) :
    (g ^ m).sign ((g.perm ^ m) x) =
      ∏ t ∈ Finset.range m, g.sign ((g.perm ^ (t + 1)) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_sign, Finset.prod_range_succ]
    have hsymm : g.perm.symm ((g.perm ^ (m + 1)) x) = (g.perm ^ m) x := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    rw [hsymm, ih, mul_comm]

/-- Prime-order orbit injectivity: if `σ ^ q = 1` with `q` prime and `σ x ≠ x`, then the powers
`0, 1, …, q - 1` map `x` to `q` distinct points. -/
lemma prime_orbit_injective {n q : ℕ} (hq : Nat.Prime q) {σ : Equiv.Perm (Fin n)}
    (hσq : σ ^ q = 1) {x : Fin n} (hx : σ x ≠ x) :
    ∀ a < q, ∀ b < q, (σ ^ a) x = (σ ^ b) x → a = b := by
  have hstep : ∀ {a b : ℕ}, a < b → b < q → (σ ^ a) x = (σ ^ b) x → False := by
    intro a b hab hbq heq
    let d := b - a
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
    have hd_lt : d < q := by omega
    have hfix_d : (σ ^ d) x = x := by
      have hba : b = a + d := (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
      have heq' : (σ ^ a) x = (σ ^ a) ((σ ^ d) x) := by
        rw [heq, hba, pow_add, Equiv.Perm.mul_apply]
      exact ((σ ^ a).injective heq').symm
    have hcop : Nat.Coprime d q :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
    have hbez : (d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q = 1 := by
      have h := Nat.gcd_eq_gcd_ab d q
      rw [hcop.gcd_eq_one] at h
      exact_mod_cast h.symm
    have hzpow_fix : ∀ (k : ℕ) (hk : (σ ^ k) x = x) (z : ℤ), ((σ ^ k) ^ z) x = x := by
      intro k hk z
      induction z using Int.induction_on with
      | zero => simp
      | succ m ihm =>
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hk, ihm]
      | pred m ihm =>
        have hkinv : (σ ^ k)⁻¹ x = x := by
          apply (σ ^ k).injective
          simp [hk]
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hkinv, ihm]
    have hfix1 : (σ ^ (1 : ℤ)) x = x := by
      rw [← hbez, zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      have hqfix : (σ ^ q) x = x := by rw [hσq]; rfl
      rw [hzpow_fix q hqfix (Nat.gcdB d q), hzpow_fix d hfix_d (Nat.gcdA d q)]
    rw [zpow_one] at hfix1
    exact hx hfix1
  intro a ha b hb heq
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (hstep hab hb heq)
  · rfl
  · exact False.elim (hstep hba ha heq.symm)

/-- Orbit `Finset` of `x` under `σ` of exponent `q > 0`. -/
def orbitFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : ℕ) (x : Fin n) : Finset (Fin n) :=
  (Finset.range q).image (fun t => (σ ^ t) x)

lemma mem_orbitFinset_self {n q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitFinset σ q x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hq, by simp⟩

lemma orbitFinset_apply_eq {n q : ℕ} (hq : 0 < q) {σ : Equiv.Perm (Fin n)} (hσq : σ ^ q = 1)
    (x : Fin n) : orbitFinset σ q (σ x) = orbitFinset σ q x := by
  ext y
  simp only [orbitFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hlast : t + 1 < q
    · refine ⟨t + 1, hlast, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
    · have htq : t + 1 = q := by omega
      refine ⟨0, hq, ?_⟩
      have h1 : (σ ^ t) (σ x) = (σ ^ (t + 1)) x := by rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1, htq, hσq]
      simp
  · rintro ⟨t, ht, rfl⟩
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · refine ⟨q - 1, by omega, ?_⟩
      have h1 : (σ ^ (q - 1)) (σ x) = (σ ^ (q - 1 + 1)) x := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1, Nat.sub_add_cancel hq, hσq]
      simp
    · refine ⟨t - 1, by omega, ?_⟩
      have h1 : (σ ^ (t - 1)) (σ x) = (σ ^ (t - 1 + 1)) x := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1, Nat.sub_add_cancel htp]

lemma card_orbitFinset_of_ne {n q : ℕ} (hq : Nat.Prime q) {σ : Equiv.Perm (Fin n)}
    (hσq : σ ^ q = 1) {x : Fin n} (hx : σ x ≠ x) :
    (orbitFinset σ q x).card = q := by
  unfold orbitFinset
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range q
  · intro a ha b hb heq
    exact prime_orbit_injective hq hσq hx a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) heq

/-- Every signed permutation `g` of odd prime exponent `q` (`g ^ q = 1`) is conjugate by an
involutive diagonal signed permutation `d` (`d⁻¹ = d`, `d.perm = 1`) to the unsigned permutation
`ofPerm g.perm`. -/
theorem exists_diag_conj_ofPerm_of_prime_pow_eq_one {n q : ℕ} (hq : Nat.Prime q) (hqOdd : Odd q)
    (g : SignedPerm n) (hgq : g ^ q = 1) :
    ∃ s : Fin n → ℤ, ∃ hs : (∀ i, s i = 1 ∨ s i = -1),
      diag s hs * g * diag s hs = ofPerm g.perm := by
  let σ := g.perm
  have hσq : σ ^ q = 1 := by
    have h := congr_arg SignedPerm.perm hgq
    simpa [σ] using h
  have hprod_one : ∀ x : Fin n, ∏ t ∈ Finset.range q, g.sign ((σ ^ (t + 1)) x) = 1 := by
    intro x
    have h := g.pow_sign_apply q x
    rw [hgq, hσq] at h
    simpa using h.symm
  have hfix_sign : ∀ x : Fin n, σ x = x → g.sign x = 1 := by
    intro x hx
    have hpow : ∀ m : ℕ, (σ ^ m) x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
    have hp := hprod_one x
    simp_rw [hpow] at hp
    rw [Finset.prod_const, Finset.card_range] at hp
    rcases g.sign_pm x with hs1 | hsm1
    · exact hs1
    · rw [hsm1, hqOdd.neg_one_pow] at hp
      norm_num at hp
  have hqpos : 0 < q := hq.pos
  let rep : Fin n → Fin n := fun x =>
    (orbitFinset σ q x).min' ⟨x, mem_orbitFinset_self hqpos σ x⟩
  have hrep_apply : ∀ x : Fin n, rep (σ x) = rep x := by
    intro x
    simp only [rep, orbitFinset_apply_eq hqpos hσq x]
  have hmem_rep : ∀ x : Fin n, x ∈ orbitFinset σ q (rep x) := by
    intro x
    have hr : rep x ∈ orbitFinset σ q x := Finset.min'_mem _ _
    rcases Finset.mem_image.mp hr with ⟨a, ha, hax⟩
    have ha_lt : a < q := Finset.mem_range.mp ha
    by_cases ha0 : a = 0
    · subst ha0
      simp only [pow_zero, Equiv.Perm.one_apply] at hax
      rw [← hax]
      exact mem_orbitFinset_self hqpos σ _
    · refine Finset.mem_image.mpr ⟨q - a, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← hax, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ha_lt), hσq]
      rfl
  have hex_idx : ∀ x : Fin n, ∃ t : ℕ, t < q ∧ (σ ^ t) (rep x) = x := by
    intro x
    rcases Finset.mem_image.mp (hmem_rep x) with ⟨t, ht, htx⟩
    exact ⟨t, Finset.mem_range.mp ht, htx⟩
  classical
  let idx : Fin n → ℕ := fun x => Nat.find (hex_idx x)
  have hidx_lt : ∀ x : Fin n, idx x < q := fun x => (Nat.find_spec (hex_idx x)).1
  have hidx_eq : ∀ x : Fin n, (σ ^ (idx x)) (rep x) = x := fun x => (Nat.find_spec (hex_idx x)).2
  let s : Fin n → ℤ := fun x =>
    ∏ t ∈ Finset.range (idx x), g.sign ((σ ^ (t + 1)) (rep x))
  have hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 := by
    intro i
    dsimp [s]
    induction (idx i) with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact pm_mul ih (g.sign_pm _)
  have hs_step : ∀ x : Fin n, s (σ x) = g.sign (σ x) * s x := by
    intro x
    by_cases hfx : σ x = x
    · rw [hfx, hfix_sign x hfx, one_mul]
    · have hrep_ne : σ (rep x) ≠ rep x := by
        intro hrf
        have hpow : ∀ m : ℕ, (σ ^ m) (rep x) = rep x := by
          intro m
          induction m with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hrf]
        have hxrep : x = rep x := by
          have := hidx_eq x
          rw [hpow (idx x)] at this
          exact this.symm
        rw [hxrep] at hfx
        exact hfx hrf
      by_cases hlast : idx x + 1 < q
      · have hidx_succ : idx (σ x) = idx x + 1 := by
          have hspec := hidx_eq (σ x)
          rw [hrep_apply x] at hspec
          have htarget : (σ ^ (idx x + 1)) (rep x) = σ x := by
            rw [pow_succ', Equiv.Perm.mul_apply, hidx_eq x]
          exact prime_orbit_injective hq hσq hrep_ne
            (idx (σ x)) (hidx_lt (σ x)) (idx x + 1) hlast (hspec.trans htarget.symm)
        dsimp [s]
        rw [hrep_apply x, hidx_succ, Finset.prod_range_succ, pow_succ', Equiv.Perm.mul_apply,
          hidx_eq x, mul_comm]
      · have hq_eq : idx x + 1 = q := by
          have := hidx_lt x
          omega
        have hσx_rep : σ x = rep x := by
          calc
            σ x = σ ((σ ^ (idx x)) (rep x)) := by rw [hidx_eq x]
            _ = (σ ^ (idx x + 1)) (rep x) := by rw [pow_succ', Equiv.Perm.mul_apply]
            _ = (σ ^ q) (rep x) := by rw [hq_eq]
            _ = rep x := by rw [hσq]; rfl
        have hidx_zero : idx (σ x) = 0 := by
          have hspec := hidx_eq (σ x)
          rw [hrep_apply x] at hspec
          have h0 : (σ ^ 0) (rep x) = σ x := by simp [hσx_rep]
          exact prime_orbit_injective hq hσq hrep_ne
            (idx (σ x)) (hidx_lt (σ x)) 0 hqpos (hspec.trans h0.symm)
        dsimp [s]
        rw [hrep_apply x, hidx_zero, Finset.prod_range_zero]
        have hfull := hprod_one (rep x)
        rw [← hq_eq, Finset.prod_range_succ, pow_succ', Equiv.Perm.mul_apply, hidx_eq x] at hfull
        rw [mul_comm] at hfull
        exact hfull.symm
  refine ⟨s, hs, ?_⟩
  ext y
  · simp [diag, ofPerm]
  · simp only [diag, ofPerm, mul_sign, mul_perm, Equiv.Perm.one_def, Equiv.refl_symm]
    let x := σ.symm y
    have hy : y = σ x := (Equiv.apply_symm_apply σ y).symm
    change s y * g.sign y * s (σ.symm y) = 1
    rw [hy, Equiv.symm_apply_apply, hs_step x]
    have hg2 : g.sign (σ x) * g.sign (σ x) = 1 := g.sign_sq (σ x)
    have hs2 : s x * s x = 1 := by rcases hs x with h | h <;> simp [h]
    calc
      g.sign (σ x) * s x * g.sign (σ x) * s x
          = (g.sign (σ x) * g.sign (σ x)) * (s x * s x) := by ring
      _ = 1 := by rw [hg2, hs2, mul_one]

end SignedPerm

/-! ## Signed automorphisms, equal fixed-point law, and prime-orbit decompositions -/

/-- `(R, C)` is a signed automorphism of `H` when `R.toMatrix * H = H * C.toMatrix`. -/
def IsSignedAutomorphism {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ)
    (R C : SignedPerm n) : Prop :=
  R.toMatrix * H = H * C.toMatrix

lemma IsHadamardMatrix.mul_signedPerm_left {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsHadamardMatrix n H) (R : SignedPerm n) :
    IsHadamardMatrix n (R.toMatrix * H) := by
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [SignedPerm.toMatrix, Matrix.mul_apply]
    rw [Finset.sum_eq_single (R.perm.symm i)]
    · simp only [ ↓reduceIte]
      exact SignedPerm.pm_mul (R.sign_pm i) (hH.1 _ j)
    · intro k _ hk
      simp [hk]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc R.toMatrix H H.transpose,
      hH.2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, R.toMatrix_mul_transpose]

lemma IsHadamardMatrix.mul_signedPerm_right {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsHadamardMatrix n H) (C : SignedPerm n) :
    IsHadamardMatrix n (H * C.toMatrix) := by
  have h := hH.transpose.mul_signedPerm_left C⁻¹
  rw [SignedPerm.toMatrix_inv] at h
  simpa [Matrix.transpose_mul] using h.transpose

lemma SignedPerm.toMatrix_injective {n : ℕ} :
    Function.Injective (@SignedPerm.toMatrix n) := by
  intro g₁ g₂ h
  have hperm : g₁.perm = g₂.perm := by
    apply Equiv.ext
    intro i
    have hi := congr_fun (congr_fun h (g₁.perm i)) i
    simp only [SignedPerm.toMatrix, Equiv.symm_apply_apply, ↓reduceIte] at hi
    by_contra hne
    have hne' : i ≠ g₂.perm.symm (g₁.perm i) := by
      intro heq
      apply hne
      have := congr_arg g₂.perm heq
      simpa using this.symm
    simp only [hne', ↓reduceIte] at hi
    rcases g₁.sign_pm (g₁.perm i) with hs | hs <;> omega
  ext i
  · rw [hperm]
  · have hi := congr_fun (congr_fun h i) (g₁.perm.symm i)
    simp only [SignedPerm.toMatrix, ↓reduceIte] at hi
    rw [hperm] at hi
    simpa using hi

/-- Fixed-point `Finset` of a permutation on `Fin n`. -/
def fixedPointFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => σ x = x)

/-- Fixed-point count of a permutation on `Fin n`. -/
def fixedPointCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (fixedPointFinset σ).card

lemma trace_ofPerm_toMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (SignedPerm.ofPerm σ).toMatrix.trace = (fixedPointCount σ : ℤ) := by
  simp only [Matrix.trace, Matrix.diag, SignedPerm.toMatrix, SignedPerm.ofPerm, fixedPointCount,
    fixedPointFinset]
  have hcond : ∀ i : Fin n, (i = σ.symm i) ↔ (σ i = i) := by
    intro i
    constructor
    · intro h
      have := congr_arg σ h
      simpa using this
    · intro h
      have := congr_arg σ.symm h
      simpa using this
  simp_rw [hcond]
  rw [Finset.sum_boole]

/-- Unsigned prime-order automorphism data extracted from any nontrivial odd-prime-order signed
automorphism via diagonal `{±1}` normalization. -/
structure UnsignedPrimeAutData (n q : ℕ) where
  H : Matrix (Fin n) (Fin n) ℤ
  hH : IsHadamardMatrix n H
  σR : Equiv.Perm (Fin n)
  σC : Equiv.Perm (Fin n)
  hσR_pow : σR ^ q = 1
  hσC_pow : σC ^ q = 1
  hσR_ne : σR ≠ 1
  hσC_ne : σC ≠ 1
  hinv : ∀ i j : Fin n, H (σR i) (σC j) = H i j
  hfix_eq : fixedPointCount σR = fixedPointCount σC

/-- Diagonal sign normalization theorem for odd-prime-order signed automorphisms of Hadamard
matrices, including equality of row and column fixed-point counts. -/
theorem exists_unsignedPrimeAutData {n q : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hqOdd : Odd q)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHadamardMatrix n H)
    {R C : SignedPerm n} (haut : IsSignedAutomorphism H R C)
    (hRq : R ^ q = 1) (hCq : C ^ q = 1) (hne : R ≠ 1 ∨ C ≠ 1) :
    ∃ D : UnsignedPrimeAutData n q, D.σR = R.perm ∧ D.σC = C.perm := by
  have hR_ne : R ≠ 1 := by
    rcases hne with hR | hC
    · exact hR
    · intro hR1
      subst hR1
      rw [IsSignedAutomorphism, SignedPerm.toMatrix_one, Matrix.one_mul] at haut
      have hmul : H.transpose * H = (H.transpose * H) * C.toMatrix := by
        calc
          H.transpose * H = H.transpose * (H * C.toMatrix) := by rw [← haut]
          _ = (H.transpose * H) * C.toMatrix := by rw [Matrix.mul_assoc]
      rw [hH.transpose_mul_self, Matrix.smul_mul, Matrix.one_mul] at hmul
      have hCmat : C.toMatrix = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hij
        have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        exact mul_left_cancel₀ hnZ hij.symm
      exact hC (SignedPerm.toMatrix_injective (hCmat.trans SignedPerm.toMatrix_one.symm))
  have hC_ne : C ≠ 1 := by
    intro hC1
    subst hC1
    rw [IsSignedAutomorphism, SignedPerm.toMatrix_one, Matrix.mul_one] at haut
    have hmul : H * H.transpose = R.toMatrix * (H * H.transpose) := by
      calc
        H * H.transpose = (R.toMatrix * H) * H.transpose := by rw [haut]
        _ = R.toMatrix * (H * H.transpose) := by rw [Matrix.mul_assoc]
    rw [hH.2, Matrix.mul_smul, Matrix.mul_one] at hmul
    have hRmat : R.toMatrix = 1 := by
      ext i j
      have hij := congr_fun (congr_fun hmul i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      exact mul_left_cancel₀ hnZ hij.symm
    exact hR_ne (SignedPerm.toMatrix_injective (hRmat.trans SignedPerm.toMatrix_one.symm))
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hq hqOdd R hRq with ⟨sR, hsR, hRconj⟩
  rcases SignedPerm.exists_diag_conj_ofPerm_of_prime_pow_eq_one hq hqOdd C hCq with ⟨sC, hsC, hCconj⟩
  let dR := SignedPerm.diag sR hsR
  let dC := SignedPerm.diag sC hsC
  let H' := dR.toMatrix * H * dC.toMatrix
  have hH' : IsHadamardMatrix n H' := (hH.mul_signedPerm_left dR).mul_signedPerm_right dC
  have hdR_sq : dR * dR = 1 := by
    have := mul_inv_cancel dR
    rwa [SignedPerm.diag_inv] at this
  have hdC_sq : dC * dC = 1 := by
    have := mul_inv_cancel dC
    rwa [SignedPerm.diag_inv] at this
  have haut' : (SignedPerm.ofPerm R.perm).toMatrix * H' =
      H' * (SignedPerm.ofPerm C.perm).toMatrix := by
    rw [← hRconj, ← hCconj]
    simp only [H', dR, dC, SignedPerm.toMatrix_mul]
    have hdR_mat : (SignedPerm.diag sR hsR).toMatrix * (SignedPerm.diag sR hsR).toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdR_sq, SignedPerm.toMatrix_one]
    have hdC_mat : (SignedPerm.diag sC hsC).toMatrix * (SignedPerm.diag sC hsC).toMatrix = 1 := by
      rw [← SignedPerm.toMatrix_mul, hdC_sq, SignedPerm.toMatrix_one]
    calc
      (SignedPerm.diag sR hsR).toMatrix * R.toMatrix * (SignedPerm.diag sR hsR).toMatrix *
          ((SignedPerm.diag sR hsR).toMatrix * H * (SignedPerm.diag sC hsC).toMatrix)
          = (SignedPerm.diag sR hsR).toMatrix * R.toMatrix *
              ((SignedPerm.diag sR hsR).toMatrix * (SignedPerm.diag sR hsR).toMatrix) *
              H * (SignedPerm.diag sC hsC).toMatrix := by simp only [Matrix.mul_assoc]
      _ = (SignedPerm.diag sR hsR).toMatrix * (R.toMatrix * H) *
            (SignedPerm.diag sC hsC).toMatrix := by
          rw [hdR_mat, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (SignedPerm.diag sR hsR).toMatrix * (H * C.toMatrix) *
            (SignedPerm.diag sC hsC).toMatrix := by rw [haut]
      _ = (SignedPerm.diag sR hsR).toMatrix * H *
            ((SignedPerm.diag sC hsC).toMatrix * (SignedPerm.diag sC hsC).toMatrix) *
            C.toMatrix * (SignedPerm.diag sC hsC).toMatrix := by
          rw [hdC_mat, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((SignedPerm.diag sR hsR).toMatrix * H * (SignedPerm.diag sC hsC).toMatrix) *
            ((SignedPerm.diag sC hsC).toMatrix * C.toMatrix * (SignedPerm.diag sC hsC).toMatrix) := by
          simp only [Matrix.mul_assoc]
  have hσR_ne : R.perm ≠ 1 := by
    intro hp1
    rw [hp1, SignedPerm.ofPerm_one] at hRconj
    have hR1 : R = 1 := by
      calc
        R = (dR * dR) * R * (dR * dR) := by rw [hdR_sq, one_mul, mul_one]
        _ = dR * (dR * R * dR) * dR := by simp only [mul_assoc]
        _ = dR * 1 * dR := by rw [hRconj]
        _ = 1 := by rw [mul_one, hdR_sq]
    exact hR_ne hR1
  have hσC_ne : C.perm ≠ 1 := by
    intro hp1
    rw [hp1, SignedPerm.ofPerm_one] at hCconj
    have hC1 : C = 1 := by
      calc
        C = (dC * dC) * C * (dC * dC) := by rw [hdC_sq, one_mul, mul_one]
        _ = dC * (dC * C * dC) * dC := by simp only [mul_assoc]
        _ = dC * 1 * dC := by rw [hCconj]
        _ = 1 := by rw [mul_one, hdC_sq]
    exact hC_ne hC1
  have hinv : ∀ i j : Fin n, H' (R.perm i) (C.perm j) = H' i j := by
    intro i j
    have hij := congr_fun (congr_fun haut' (R.perm i)) j
    have hL : ((SignedPerm.ofPerm R.perm).toMatrix * H') (R.perm i) j = H' i j := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hR : (H' * (SignedPerm.ofPerm C.perm).toMatrix) (R.perm i) j = H' (R.perm i) (C.perm j) := by
      simp only [SignedPerm.toMatrix, SignedPerm.ofPerm, Matrix.mul_apply]
      rw [Finset.sum_eq_single (C.perm j)]
      · simp
      · intro k _ hk
        have hk' : j ≠ C.perm.symm k := fun h => hk (by rw [h, Equiv.apply_symm_apply])
        simp [hk']
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hL, hR] at hij
    exact hij.symm
  have hfix_eq : fixedPointCount R.perm = fixedPointCount C.perm := by
    let PR := (SignedPerm.ofPerm R.perm).toMatrix
    let PC := (SignedPerm.ofPerm C.perm).toMatrix
    have htr : (n : ℤ) * PR.trace = (n : ℤ) * PC.trace := by
      calc
        (n : ℤ) * PR.trace = ((n : ℤ) • PR).trace := by rw [Matrix.trace_smul, smul_eq_mul]
        _ = (PR * ((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))).trace := by
            rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (PR * (H' * H'.transpose)).trace := by rw [hH'.2]
        _ = ((PR * H') * H'.transpose).trace := by rw [← Matrix.mul_assoc]
        _ = ((H' * PC) * H'.transpose).trace := by rw [haut']
        _ = (H'.transpose * H' * PC).trace := by
            rw [Matrix.trace_mul_cycle H' PC H'.transpose]
        _ = (((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) * PC).trace := by
            rw [hH'.transpose_mul_self]
        _ = ((n : ℤ) • PC).trace := by rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (n : ℤ) * PC.trace := by rw [Matrix.trace_smul, smul_eq_mul]
    have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have htr_eq : PR.trace = PC.trace := mul_left_cancel₀ hnZ htr
    rw [trace_ofPerm_toMatrix, trace_ofPerm_toMatrix] at htr_eq
    exact_mod_cast htr_eq
  exact ⟨{
    H := H'
    hH := hH'
    σR := R.perm
    σC := C.perm
    hσR_pow := by simpa using congr_arg SignedPerm.perm hRq
    hσC_pow := by simpa using congr_arg SignedPerm.perm hCq
    hσR_ne := hσR_ne
    hσC_ne := hσC_ne
    hinv := hinv
    hfix_eq := hfix_eq
  }, rfl, rfl⟩

/-! ## Prime-orbit partition, moving-cycle norm bound, mod-8 law, and split orthogonality -/

/-- Set of non-fixed points of `σ`. -/
def movingFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun x => σ x ≠ x)

lemma fixedPointFinset_disjoint_movingFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Disjoint (fixedPointFinset σ) (movingFinset σ) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2

lemma fixedPointFinset_union_movingFinset {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fixedPointFinset σ ∪ movingFinset σ = Finset.univ := by
  ext x
  simp only [Finset.mem_union, fixedPointFinset, movingFinset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun _ => trivial, fun _ => em (σ x = x)⟩

lemma fixedPointCount_add_moving_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fixedPointCount σ + (movingFinset σ).card = n := by
  unfold fixedPointCount
  rw [← Finset.card_union_of_disjoint (fixedPointFinset_disjoint_movingFinset σ),
    fixedPointFinset_union_movingFinset σ, Finset.card_univ, Fintype.card_fin]

lemma movingFinset_nonempty_of_ne_one {n : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    (movingFinset σ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hσ
  apply Equiv.ext
  intro x
  by_contra hx
  have hmem : x ∈ movingFinset σ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty x hmem

lemma orbitFinset_pow_eq {n q : ℕ} (hq : 0 < q) {σ : Equiv.Perm (Fin n)} (hσq : σ ^ q = 1)
    (x : Fin n) (t : ℕ) :
    SignedPerm.orbitFinset σ q ((σ ^ t) x) = SignedPerm.orbitFinset σ q x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, SignedPerm.orbitFinset_apply_eq hq hσq, ih]

lemma mem_orbitFinset_iff_orbitFinset_eq {n q : ℕ} (hq : 0 < q) {σ : Equiv.Perm (Fin n)}
    (hσq : σ ^ q = 1) (x y : Fin n) :
    y ∈ SignedPerm.orbitFinset σ q x ↔
      SignedPerm.orbitFinset σ q y = SignedPerm.orbitFinset σ q x := by
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact orbitFinset_pow_eq hq hσq x t
  · intro heq
    rw [← heq]
    exact SignedPerm.mem_orbitFinset_self hq σ y

/-- Canonical minimum representative of each `q`-orbit of `σ`. -/
def orbitRep {n q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin n)) (x : Fin n) : Fin n :=
  (SignedPerm.orbitFinset σ q x).min' ⟨x, SignedPerm.mem_orbitFinset_self hq σ x⟩

/-- `Finset` of canonical representatives of the moving `q`-orbits of `σ`. -/
def movingOrbitReps {n q : ℕ} (hq : 0 < q) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (movingFinset σ).image (orbitRep hq σ)

lemma movingOrbitReps_partition {n q : ℕ} (hq : Nat.Prime q) {σ : Equiv.Perm (Fin n)}
    (hσq : σ ^ q = 1) :
    (∀ r ∈ movingOrbitReps hq.pos σ, r ∈ movingFinset σ ∧
      (SignedPerm.orbitFinset σ q r).card = q ∧
      SignedPerm.orbitFinset σ q r ⊆ movingFinset σ) ∧
    (Set.PairwiseDisjoint (↑(movingOrbitReps hq.pos σ) : Set (Fin n))
      (SignedPerm.orbitFinset σ q)) ∧
    movingFinset σ = (movingOrbitReps hq.pos σ).biUnion (SignedPerm.orbitFinset σ q) ∧
    (movingFinset σ).card = (movingOrbitReps hq.pos σ).card * q := by
  have hrep_orb : ∀ x : Fin n,
      SignedPerm.orbitFinset σ q (orbitRep hq.pos σ x) = SignedPerm.orbitFinset σ q x := by
    intro x
    exact (mem_orbitFinset_iff_orbitFinset_eq hq.pos hσq x _).mp (Finset.min'_mem _ _)
  have hsub_mov : ∀ x ∈ movingFinset σ, SignedPerm.orbitFinset σ q x ⊆ movingFinset σ := by
    intro x hx y hy
    have hx_ne : σ x ≠ x := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hfix
    have hcomm : (σ ^ t) (σ x) = (σ ^ t) x := by
      have : σ ((σ ^ t) x) = (σ ^ (t + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      have : (σ ^ t) (σ x) = σ ((σ ^ t) x) := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
      rw [this, hfix]
    exact hx_ne ((σ ^ t).injective hcomm)
  have h1 : ∀ r ∈ movingOrbitReps hq.pos σ, r ∈ movingFinset σ ∧
      (SignedPerm.orbitFinset σ q r).card = q ∧
      SignedPerm.orbitFinset σ q r ⊆ movingFinset σ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    have hr_mem : orbitRep hq.pos σ x ∈ movingFinset σ :=
      hsub_mov x hx (Finset.min'_mem _ _)
    refine ⟨hr_mem, ?_, ?_⟩
    · exact SignedPerm.card_orbitFinset_of_ne hq hσq (Finset.mem_filter.mp hr_mem).2
    · rw [hrep_orb x]
      exact hsub_mov x hx
  have hdisj : Set.PairwiseDisjoint (↑(movingOrbitReps hq.pos σ) : Set (Fin n))
      (SignedPerm.orbitFinset σ q) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (SignedPerm.orbitFinset σ q r₁) (SignedPerm.orbitFinset σ q r₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have heq₁ := (mem_orbitFinset_iff_orbitFinset_eq hq.pos hσq r₁ z).mp hz₁
    have heq₂ := (mem_orbitFinset_iff_orbitFinset_eq hq.pos hσq r₂ z).mp hz₂
    have horb : SignedPerm.orbitFinset σ q r₁ = SignedPerm.orbitFinset σ q r₂ :=
      heq₁.symm.trans heq₂
    have hmin_eq : ∀ {s t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty),
        s = t → s.min' hs = t.min' ht := by
      intro s t hs ht hst
      subst hst
      rfl
    rcases Finset.mem_image.mp hr₁ with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp hr₂ with ⟨x₂, _, hx₂⟩
    have hmin₁ : r₁ = (SignedPerm.orbitFinset σ q r₁).min'
        ⟨r₁, SignedPerm.mem_orbitFinset_self hq.pos σ r₁⟩ := by
      subst hx₁
      exact hmin_eq _ _ (hrep_orb x₁).symm
    have hmin₂ : r₂ = (SignedPerm.orbitFinset σ q r₂).min'
        ⟨r₂, SignedPerm.mem_orbitFinset_self hq.pos σ r₂⟩ := by
      subst hx₂
      exact hmin_eq _ _ (hrep_orb x₂).symm
    rw [hmin₁, hmin₂]
    exact hmin_eq _ _ horb
  have hbi : movingFinset σ = (movingOrbitReps hq.pos σ).biUnion (SignedPerm.orbitFinset σ q) := by
    ext z
    simp only [Finset.mem_biUnion]
    constructor
    · intro hz
      refine ⟨orbitRep hq.pos σ z, Finset.mem_image_of_mem _ hz, ?_⟩
      rw [hrep_orb z]
      exact SignedPerm.mem_orbitFinset_self hq.pos σ z
    · rintro ⟨r, hr, hzr⟩
      exact (h1 r hr).2.2 hzr
  have hcard : (movingFinset σ).card = (movingOrbitReps hq.pos σ).card * q := by
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion hdisj]
    have hconst : ∀ r ∈ movingOrbitReps hq.pos σ, (SignedPerm.orbitFinset σ q r).card = q :=
      fun r hr => (h1 r hr).2.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  exact ⟨h1, hdisj, hbi, hcard⟩

lemma const_on_orbitFinset {n q : ℕ} {σ : Equiv.Perm (Fin n)} {α : Type*}
    (f : Fin n → α) (hf : ∀ y, f (σ y) = f y) (x : Fin n) :
    ∀ y ∈ SignedPerm.orbitFinset σ q x, f y = f x := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
  clear hy ht
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]

lemma sum_sq_subset_columns_hadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : IsHadamardMatrix n H) (S : Finset (Fin n)) :
    ∑ r : Fin n, (∑ c ∈ S, H r c) ^ 2 = (n : ℤ) * (S.card : ℤ) := by
  have hexp : ∀ r : Fin n, (∑ c ∈ S, H r c) ^ 2 =
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, H r c₁ * H r c₂ := by
    intro r
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∑ c₁ ∈ S, ∑ r : Fin n, ∑ c₂ ∈ S, H r c₁ * H r c₂ =
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, ∑ r : Fin n, H r c₁ * H r c₂ := by
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
  rw [hswap]
  have hcol := hH.transpose_mul_self
  have hinner : ∀ c₁ ∈ S, ∑ c₂ ∈ S, ∑ r : Fin n, H r c₁ * H r c₂ = (n : ℤ) := by
    intro c₁ hc₁
    rw [Finset.sum_eq_single c₁]
    · have h := congr_fun (congr_fun hcol c₁) c₁
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    · intro c₂ _ hc₂
      have h := congr_fun (congr_fun hcol c₁) c₂
      have hc12 : c₁ ≠ c₂ := hc₂.symm
      simpa [Matrix.mul_apply, Matrix.one_apply, hc12] using h
    · intro hnot
      exact False.elim (hnot hc₁)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Moving-Cycle Fixed-Point Bound**: for any unsigned prime-order automorphism data of order `q`
on a Hadamard matrix of order `n`, the fixed-point count `f` satisfies `f < n`, `q ∣ (n - f)`,
and `f * q ≤ n`. -/
theorem UnsignedPrimeAutData.fixedPoints_bounds {n q : ℕ} (hq : Nat.Prime q)
    (D : UnsignedPrimeAutData n q) :
    let f := fixedPointCount D.σR
    f < n ∧ q ∣ (n - f) ∧ f * q ≤ n := by
  intro f
  have hpartR := movingOrbitReps_partition hq D.hσR_pow
  have hmovR_ne : (movingFinset D.σR).Nonempty := movingFinset_nonempty_of_ne_one D.hσR_ne
  have hmovC_ne : (movingFinset D.σC).Nonempty := movingFinset_nonempty_of_ne_one D.hσC_ne
  have hsumR : f + (movingFinset D.σR).card = n := fixedPointCount_add_moving_card D.σR
  have hf_lt : f < n := by
    have : 0 < (movingFinset D.σR).card := Finset.Nonempty.card_pos hmovR_ne
    omega
  have hdvd : q ∣ (n - f) := by
    refine ⟨(movingOrbitReps hq.pos D.σR).card, ?_⟩
    rw [mul_comm, ← hpartR.2.2.2]
    omega
  rcases hmovC_ne with ⟨c₀, hc₀⟩
  let O := SignedPerm.orbitFinset D.σC q c₀
  have hO_card : O.card = q :=
    SignedPerm.card_orbitFinset_of_ne hq D.hσC_pow (Finset.mem_filter.mp hc₀).2
  have htotal : ∑ r : Fin n, (∑ c ∈ O, D.H r c) ^ 2 = (n : ℤ) * (q : ℤ) := by
    simpa [hO_card] using sum_sq_subset_columns_hadamard D.hH O
  have hfix_sub : ∑ r ∈ fixedPointFinset D.σR, (∑ c ∈ O, D.H r c) ^ 2 ≤
      ∑ r : Fin n, (∑ c ∈ O, D.H r c) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro r _ _
    exact sq_nonneg _
  have hfix_val : ∀ r ∈ fixedPointFinset D.σR, (∑ c ∈ O, D.H r c) ^ 2 = (q : ℤ) ^ 2 := by
    intro r hr
    have hr_fix : D.σR r = r := (Finset.mem_filter.mp hr).2
    have hconst : ∀ c ∈ O, D.H r c = D.H r c₀ := by
      refine const_on_orbitFinset (fun c => D.H r c) (fun y => ?_) c₀
      calc
        D.H r (D.σC y) = D.H (D.σR r) (D.σC y) := by rw [hr_fix]
        _ = D.H r y := D.hinv r y
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hO_card, nsmul_eq_mul]
    have hpm : D.H r c₀ * D.H r c₀ = 1 := D.hH.1.sq_eq_one r c₀
    calc
      ((q : ℤ) * D.H r c₀) ^ 2 = (q : ℤ) ^ 2 * (D.H r c₀ * D.H r c₀) := by ring
      _ = (q : ℤ) ^ 2 := by rw [hpm, mul_one]
  rw [Finset.sum_congr rfl hfix_val, Finset.sum_const, nsmul_eq_mul, htotal] at hfix_sub
  change (f : ℤ) * (q : ℤ) ^ 2 ≤ (n : ℤ) * (q : ℤ) at hfix_sub
  have hqZ : 0 < (q : ℤ) := by exact_mod_cast hq.pos
  have hfqZ : (f : ℤ) * (q : ℤ) ≤ (n : ℤ) := by nlinarith
  exact ⟨hf_lt, hdvd, by exact_mod_cast hfqZ⟩

/-- **Free Action and All-Odd Orbit-Sum Matrix Theorem (`n = t * p`, `1 ≤ t < p`)**:
whenever `p` is an odd prime with `1 ≤ t < p` and `H` is a Hadamard matrix of order `t * p`
admitting a nontrivial order-`p` signed automorphism, the row and column actions are
fixed-point-free (`f = 0`) and induce an all-odd `t × t` integer orbit-sum matrix `A` satisfying
`A * Aᵀ = (t * p) • I_t`. -/
theorem free_prime_automorphism_orbit_matrix {t p : ℕ} (hp : Nat.Prime p) (hpOdd : Odd p)
    (ht_pos : 1 ≤ t) (ht_lt : t < p)
    {H : Matrix (Fin (t * p)) (Fin (t * p)) ℤ} (hH : IsHadamardMatrix (t * p) H)
    {R C : SignedPerm (t * p)} (haut : IsSignedAutomorphism H R C)
    (hRp : R ^ p = 1) (hCp : C ^ p = 1) (hne : R ≠ 1 ∨ C ≠ 1) :
    ∃ A : Matrix (Fin t) (Fin t) ℤ,
      (∀ i j : Fin t, Odd (A i j)) ∧
      A * A.transpose = ((t * p : ℕ) : ℤ) • (1 : Matrix (Fin t) (Fin t) ℤ) := by
  have hn : 0 < t * p := Nat.mul_pos ht_pos hp.pos
  rcases exists_unsignedPrimeAutData hn hp hpOdd hH haut hRp hCp hne with ⟨D, _, _⟩
  have hb := D.fixedPoints_bounds hp
  dsimp only at hb
  rcases hb with ⟨_, hdvd, hfp_le⟩
  have hf_le_t : fixedPointCount D.σR ≤ t := Nat.le_of_mul_le_mul_right hfp_le hp.pos
  have hf_lt_p : fixedPointCount D.σR < p := lt_of_le_of_lt hf_le_t ht_lt
  have hf_zero : fixedPointCount D.σR = 0 := by
    by_contra hf_ne
    have hf_pos : 0 < fixedPointCount D.σR := Nat.pos_of_ne_zero hf_ne
    have hdvd_tp : p ∣ t * p := dvd_mul_left p t
    have hsub_le : fixedPointCount D.σR ≤ t * p := by
      have : fixedPointCount D.σR * 1 ≤ fixedPointCount D.σR * p :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hp.pos)
      omega
    have hdvd_f : p ∣ fixedPointCount D.σR := by
      have hadd : t * p = (t * p - fixedPointCount D.σR) + fixedPointCount D.σR :=
        (Nat.sub_add_cancel hsub_le).symm
      exact (Nat.dvd_add_right hdvd).mp (hadd ▸ hdvd_tp)
    exact Nat.not_dvd_of_pos_of_lt hf_pos hf_lt_p hdvd_f
  have hfC_zero : fixedPointCount D.σC = 0 := D.hfix_eq.symm.trans hf_zero
  have hpartR := movingOrbitReps_partition hp D.hσR_pow
  have hpartC := movingOrbitReps_partition hp D.hσC_pow
  have hmovR_card : (movingFinset D.σR).card = t * p := by
    have := fixedPointCount_add_moving_card D.σR
    omega
  have hmovC_card : (movingFinset D.σC).card = t * p := by
    have := fixedPointCount_add_moving_card D.σC
    omega
  have hmovC_univ : movingFinset D.σC = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hmovC_card, Fintype.card_fin]
  have hrepsR_card : (movingOrbitReps hp.pos D.σR).card = t := by
    have := hpartR.2.2.2
    rw [hmovR_card] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this.symm
  have hrepsC_card : (movingOrbitReps hp.pos D.σC).card = t := by
    have := hpartC.2.2.2
    rw [hmovC_card] at this
    exact Nat.eq_of_mul_eq_mul_right hp.pos this.symm
  let eR : Fin t ≃ ↥(movingOrbitReps hp.pos D.σR) :=
    Fintype.equivOfCardEq (by simp [hrepsR_card])
  let eC : Fin t ≃ ↥(movingOrbitReps hp.pos D.σC) :=
    Fintype.equivOfCardEq (by simp [hrepsC_card])
  let colOrb : Fin t → Finset (Fin (t * p)) :=
    fun j => SignedPerm.orbitFinset D.σC p (eC j).1
  let A : Matrix (Fin t) (Fin t) ℤ :=
    fun i j => ∑ c ∈ colOrb j, D.H (eR i).1 c
  have hcolOrb_card : ∀ j : Fin t, (colOrb j).card = p :=
    fun j => (hpartC.1 (eC j).1 (eC j).2).2.1
  have hOddA : ∀ i j : Fin t, Odd (A i j) := by
    intro i j
    refine D.hH.1.odd_sum_of_odd_card (eR i).1 (colOrb j) ?_
    rw [hcolOrb_card j]
    exact hpOdd
  have hmem_perm : ∀ {σ : Equiv.Perm (Fin (t * p))} (hσp : σ ^ p = 1) (r c : Fin (t * p)),
      σ c ∈ SignedPerm.orbitFinset σ p r ↔ c ∈ SignedPerm.orbitFinset σ p r := by
    intro σ hσp r c
    rw [mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp,
      mem_orbitFinset_iff_orbitFinset_eq hp.pos hσp,
      SignedPerm.orbitFinset_apply_eq hp.pos hσp]
  have hrow_const : ∀ (i j : Fin t),
      ∀ u ∈ SignedPerm.orbitFinset D.σR p (eR i).1,
        ∑ c ∈ colOrb j, D.H u c = A i j := by
    intro i j
    refine const_on_orbitFinset (fun u => ∑ c ∈ colOrb j, D.H u c) (fun y => ?_) (eR i).1
    calc
      ∑ c ∈ colOrb j, D.H (D.σR y) c = ∑ c ∈ colOrb j, D.H (D.σR y) (D.σC c) := by
        symm
        refine Finset.sum_equiv D.σC (fun c => ?_) (fun _ _ => rfl)
        exact (hmem_perm D.hσC_pow (eC j).1 c).symm
      _ = ∑ c ∈ colOrb j, D.H y c := by
        refine Finset.sum_congr rfl fun c _ => D.hinv y c
  have hcol_const : ∀ (i j : Fin t),
      ∀ c ∈ colOrb j,
        ∑ u ∈ SignedPerm.orbitFinset D.σR p (eR i).1, D.H u c = A i j := by
    intro i j c hc
    let R₁ := SignedPerm.orbitFinset D.σR p (eR i).1
    have hR₁_card : R₁.card = p := (hpartR.1 (eR i).1 (eR i).2).2.1
    have hc_const : ∀ c' ∈ colOrb j, ∑ u ∈ R₁, D.H u c' = ∑ u ∈ R₁, D.H u (eC j).1 := by
      refine const_on_orbitFinset (fun c' => ∑ u ∈ R₁, D.H u c') (fun y => ?_) (eC j).1
      calc
        ∑ u ∈ R₁, D.H u (D.σC y) = ∑ u ∈ R₁, D.H (D.σR u) (D.σC y) := by
          symm
          refine Finset.sum_equiv D.σR (fun u => ?_) (fun _ _ => rfl)
          exact (hmem_perm D.hσR_pow (eR i).1 u).symm
        _ = ∑ u ∈ R₁, D.H u y := by
          refine Finset.sum_congr rfl fun u _ => D.hinv u y
    have hdouble : ∑ c' ∈ colOrb j, ∑ u ∈ R₁, D.H u c' = (p : ℤ) * A i j := by
      rw [Finset.sum_comm, Finset.sum_congr rfl (hrow_const i j), Finset.sum_const,
        hR₁_card, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hc_const, Finset.sum_const, hcolOrb_card j, nsmul_eq_mul] at hdouble
    have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp.pos)
    rw [hc_const c hc]
    exact mul_left_cancel₀ hpZ hdouble
  have hcol_disj : Pairwise (fun j₁ j₂ : Fin t => Disjoint (colOrb j₁) (colOrb j₂)) := by
    intro j₁ j₂ hne
    exact hpartC.2.1 (eC j₁).2 (eC j₂).2 (fun h => hne (eC.injective (Subtype.ext h)))
  have hcol_univ : (Finset.univ : Finset (Fin t)).biUnion colOrb = Finset.univ := by
    rw [← hmovC_univ, hpartC.2.2.1]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, colOrb]
    constructor
    · rintro ⟨j, hzj⟩
      exact ⟨(eC j).1, (eC j).2, hzj⟩
    · rintro ⟨r, hr, hzr⟩
      exact ⟨eC.symm ⟨r, hr⟩, by simpa using hzr⟩
  refine ⟨A, hOddA, ?_⟩
  ext i₁ i₂
  let R₁ := SignedPerm.orbitFinset D.σR p (eR i₁).1
  let R₂ := SignedPerm.orbitFinset D.σR p (eR i₂).1
  have hS_right : ∑ u ∈ R₁, ∑ c : Fin (t * p), D.H u c * D.H (eR i₂).1 c =
      (A * A.transpose) i₁ i₂ := by
    rw [Finset.sum_comm, ← hcol_univ, Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hcol_disj hne)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ c ∈ colOrb j, ∑ u ∈ R₁, D.H u c * D.H (eR i₂).1 c
          = ∑ c ∈ colOrb j, (∑ u ∈ R₁, D.H u c) * D.H (eR i₂).1 c := by
            refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ c ∈ colOrb j, A i₁ j * D.H (eR i₂).1 c := by
            refine Finset.sum_congr rfl fun c hc => by rw [hcol_const i₁ j c hc]
      _ = A i₁ j * A i₂ j := by
            rw [← Finset.mul_sum]
  rw [← hS_right]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Finset.sum_eq_single (eR i₁).1]
    · have h := congr_fun (congr_fun D.hH.2 (eR i₁).1) (eR i₁).1
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    · intro u _ hu
      have h := congr_fun (congr_fun D.hH.2 u) (eR i₁).1
      simpa [Matrix.mul_apply, Matrix.one_apply, hu] using h
    · intro hnot
      exact False.elim (hnot (SignedPerm.mem_orbitFinset_self hp.pos D.σR (eR i₁).1))
  · have hdisjR : Disjoint R₁ R₂ :=
      hpartR.2.1 (eR i₁).2 (eR i₂).2 (fun h => hi (eR.injective (Subtype.ext h)))
    have hnot_mem : (eR i₂).1 ∉ R₁ :=
      Finset.disjoint_right.mp hdisjR (SignedPerm.mem_orbitFinset_self hp.pos D.σR (eR i₂).1)
    have hzero : ∀ u ∈ R₁, ∑ c : Fin (t * p), D.H u c * D.H (eR i₂).1 c = 0 := by
      intro u hu
      have hne_u : u ≠ (eR i₂).1 := fun heq => hnot_mem (heq ▸ hu)
      have h := congr_fun (congr_fun D.hH.2 u) (eR i₂).1
      simpa [Matrix.mul_apply, Matrix.one_apply, hne_u] using h
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    simp [hi]

lemma eight_dvd_odd_sq_sub_one {a : ℤ} (ha : Odd a) : (8 : ℤ) ∣ (a ^ 2 - 1) := by
  rcases ha with ⟨m, rfl⟩
  have hmul : Even (m * (m + 1)) := Int.even_mul_succ_self m
  rcases hmul with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  calc
    (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by ring
    _ = 4 * (u + u) := by rw [hu]
    _ = 8 * u := by ring

/-- **Universal Orbit-Dominance and Mod-8 Difference Law**: for any unsigned prime-order
automorphism data of odd prime order `q` on a Hadamard matrix of order `n`, with fixed-point count
`f = fixedPointCount D.σR` and moving orbit count `k = (n - f) / q`, we have `f ≤ k`
(equivalently `f * (q + 1) ≤ n`) and `8 ∣ (q - 1) * (k - f)`. -/
theorem UnsignedPrimeAutData.orbitCount_dominance_and_mod_eight {n q : ℕ}
    (hq : Nat.Prime q) (hqOdd : Odd q) (D : UnsignedPrimeAutData n q) :
    let f := fixedPointCount D.σR
    let k := (n - f) / q
    f ≤ k ∧ f * (q + 1) ≤ n ∧ 8 ∣ (q - 1) * (k - f) := by
  intro f k
  have hpartC := movingOrbitReps_partition hq D.hσC_pow
  let repsC := movingOrbitReps hq.pos D.σC
  have hsumC : fixedPointCount D.σC + (movingFinset D.σC).card = n :=
    fixedPointCount_add_moving_card D.σC
  have hk_eq : k = repsC.card := by
    have hfC : fixedPointCount D.σC = f := D.hfix_eq.symm
    have hcardC : (movingFinset D.σC).card = repsC.card * q := hpartC.2.2.2
    have hsub : n - f = repsC.card * q := by omega
    dsimp [k]
    rw [hsub]
    exact Nat.mul_div_left repsC.card hq.pos
  have hf_add_kq : f + k * q = n := by
    have hfC : fixedPointCount D.σC = f := D.hfix_eq.symm
    have hcardC : (movingFinset D.σC).card = repsC.card * q := hpartC.2.2.2
    rw [hk_eq]
    omega
  have hmovR_ne : (movingFinset D.σR).Nonempty := movingFinset_nonempty_of_ne_one D.hσR_ne
  rcases hmovR_ne with ⟨r₀, hr₀⟩
  let R₀ := SignedPerm.orbitFinset D.σR q r₀
  have hR₀_card : R₀.card = q :=
    SignedPerm.card_orbitFinset_of_ne hq D.hσR_pow (Finset.mem_filter.mp hr₀).2
  have htotal : ∑ c : Fin n, (∑ r ∈ R₀, D.H r c) ^ 2 = (n : ℤ) * (q : ℤ) := by
    have hT := sum_sq_subset_columns_hadamard D.hH.transpose R₀
    simpa [Matrix.transpose_apply, hR₀_card] using hT
  have hdisj_FM : Disjoint (fixedPointFinset D.σC) (movingFinset D.σC) :=
    fixedPointFinset_disjoint_movingFinset D.σC
  have hunion_FM : fixedPointFinset D.σC ∪ movingFinset D.σC = Finset.univ :=
    fixedPointFinset_union_movingFinset D.σC
  rw [← hunion_FM, Finset.sum_union hdisj_FM] at htotal
  have hmem_permR : ∀ u : Fin n, D.σR u ∈ R₀ ↔ u ∈ R₀ := by
    intro u
    rw [mem_orbitFinset_iff_orbitFinset_eq hq.pos D.hσR_pow,
      mem_orbitFinset_iff_orbitFinset_eq hq.pos D.hσR_pow,
      SignedPerm.orbitFinset_apply_eq hq.pos D.hσR_pow]
  have hfixC_val : ∀ c ∈ fixedPointFinset D.σC, (∑ r ∈ R₀, D.H r c) ^ 2 = (q : ℤ) ^ 2 := by
    intro c hc
    have hc_fix : D.σC c = c := (Finset.mem_filter.mp hc).2
    have hconst : ∀ r ∈ R₀, D.H r c = D.H r₀ c := by
      refine const_on_orbitFinset (fun r => D.H r c) (fun y => ?_) r₀
      calc
        D.H (D.σR y) c = D.H (D.σR y) (D.σC c) := by rw [hc_fix]
        _ = D.H y c := D.hinv y c
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hR₀_card, nsmul_eq_mul]
    have hpm : D.H r₀ c * D.H r₀ c = 1 := D.hH.1.sq_eq_one r₀ c
    calc
      ((q : ℤ) * D.H r₀ c) ^ 2 = (q : ℤ) ^ 2 * (D.H r₀ c * D.H r₀ c) := by ring
      _ = (q : ℤ) ^ 2 := by rw [hpm, mul_one]
  have hfixC_sum : ∑ c ∈ fixedPointFinset D.σC, (∑ r ∈ R₀, D.H r c) ^ 2 =
      (f : ℤ) * (q : ℤ) ^ 2 := by
    rw [Finset.sum_congr rfl hfixC_val, Finset.sum_const, nsmul_eq_mul]
    have hfC : (fixedPointFinset D.σC).card = f := D.hfix_eq.symm
    rw [hfC]
  have hmovC_sum : ∑ c ∈ movingFinset D.σC, (∑ r ∈ R₀, D.H r c) ^ 2 =
      (q : ℤ) * ∑ rep ∈ repsC, (∑ r ∈ R₀, D.H r rep) ^ 2 := by
    rw [hpartC.2.2.1, Finset.sum_biUnion hpartC.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rep hrep => ?_
    have hc_const : ∀ c ∈ SignedPerm.orbitFinset D.σC q rep,
        (∑ r ∈ R₀, D.H r c) ^ 2 = (∑ r ∈ R₀, D.H r rep) ^ 2 := by
      intro c hc
      congr 1
      refine const_on_orbitFinset (fun c' => ∑ r ∈ R₀, D.H r c') (fun y => ?_) rep c hc
      calc
        ∑ r ∈ R₀, D.H r (D.σC y) = ∑ r ∈ R₀, D.H (D.σR r) (D.σC y) := by
          symm
          refine Finset.sum_equiv D.σR (fun r => (hmem_permR r).symm) (fun _ _ => rfl)
        _ = ∑ r ∈ R₀, D.H r y := Finset.sum_congr rfl fun r _ => D.hinv r y
    rw [Finset.sum_congr rfl hc_const, Finset.sum_const, (hpartC.1 rep hrep).2.1, nsmul_eq_mul]
  rw [hfixC_sum, hmovC_sum] at htotal
  have hnZ : (n : ℤ) = (f : ℤ) + (k : ℤ) * (q : ℤ) := by exact_mod_cast hf_add_kq.symm
  have hqZ_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq.pos)
  have hsq_sum : ∑ rep ∈ repsC, (∑ r ∈ R₀, D.H r rep) ^ 2 = (n : ℤ) - (f : ℤ) * (q : ℤ) := by
    apply mul_left_cancel₀ hqZ_ne
    calc
      (q : ℤ) * ∑ rep ∈ repsC, (∑ r ∈ R₀, D.H r rep) ^ 2
          = (n : ℤ) * (q : ℤ) - (f : ℤ) * (q : ℤ) ^ 2 := by linarith
      _ = (q : ℤ) * ((n : ℤ) - (f : ℤ) * (q : ℤ)) := by ring
  have hOdd_term : ∀ rep ∈ repsC, Odd (∑ r ∈ R₀, D.H r rep) := by
    intro rep _
    have hOdd_col := D.hH.1.transpose.odd_sum_of_odd_card rep R₀ (by rw [hR₀_card]; exact hqOdd)
    simpa [Matrix.transpose_apply] using hOdd_col
  have hdvd8 : (8 : ℤ) ∣ ∑ rep ∈ repsC, ((∑ r ∈ R₀, D.H r rep) ^ 2 - 1) :=
    Finset.dvd_sum fun rep hrep => eight_dvd_odd_sq_sub_one (hOdd_term rep hrep)
  have hnonneg : (0 : ℤ) ≤ ∑ rep ∈ repsC, ((∑ r ∈ R₀, D.H r rep) ^ 2 - 1) := by
    refine Finset.sum_nonneg fun rep hrep => ?_
    rcases hOdd_term rep hrep with ⟨m, hm⟩
    rw [hm]
    have : (0 : ℤ) ≤ 4 * m ^ 2 + 4 * m := by
      rcases le_or_gt 0 m with hm0 | hm0
      · nlinarith
      · have : m ≤ -1 := by omega
        nlinarith
    linarith
  rw [Finset.sum_sub_distrib, hsq_sum, Finset.sum_const, ← hk_eq, nsmul_eq_mul, mul_one]
    at hdvd8 hnonneg
  have hq2 : 2 ≤ q := hq.two_le
  have hdiff_Z : (n : ℤ) - (f : ℤ) * (q : ℤ) - (k : ℤ) = ((q : ℤ) - 1) * ((k : ℤ) - (f : ℤ)) := by
    rw [hnZ]
    ring
  rw [hdiff_Z] at hdvd8 hnonneg
  have hf_le_k : f ≤ k := by
    have hq1_pos : (0 : ℤ) < (q : ℤ) - 1 := by
      have : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
      linarith
    have hkf_nonneg : (0 : ℤ) ≤ (k : ℤ) - (f : ℤ) := by nlinarith
    have hfkZ : (f : ℤ) ≤ (k : ℤ) := by linarith
    exact_mod_cast hfkZ
  have hfq1 : f * (q + 1) ≤ n := by
    calc
      f * (q + 1) = f + f * q := by ring
      _ ≤ f + k * q := Nat.add_le_add_left (Nat.mul_le_mul_right q hf_le_k) f
      _ = n := hf_add_kq
  have htarget : ((q : ℤ) - 1) * ((k : ℤ) - (f : ℤ)) = (((q - 1) * (k - f) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hf_le_k]
    simp
  rw [htarget] at hdvd8
  exact ⟨hf_le_k, hfq1, Int.ofNat_dvd.mp hdvd8⟩

/-- **Split-Orthogonality Theorem (`0 < f < q`)**: whenever `0 < f < q`, the `f × f` fixed block
is itself a Hadamard matrix of order `f` and the `f × k` cycle-sign matrix has pairwise orthogonal
`{±1}` rows of length `k = (n - f) / q`. -/
theorem UnsignedPrimeAutData.split_orthogonality_of_fixedPoints_lt_prime {n q : ℕ}
    (hq : Nat.Prime q) (D : UnsignedPrimeAutData n q)
    (hf_pos : 0 < fixedPointCount D.σR) (hf_lt_q : fixedPointCount D.σR < q) :
    let f := fixedPointCount D.σR
    let k := (n - f) / q
    (f = 1 ∨ f = 2 ∨ 4 ∣ f) ∧
    (2 ≤ f → f ≤ k ∧ 2 ∣ k) ∧
    (3 ≤ f → 4 ∣ k) := by
  intro f k
  have hpartC := movingOrbitReps_partition hq D.hσC_pow
  let repsC := movingOrbitReps hq.pos D.σC
  have hsumC : fixedPointCount D.σC + (movingFinset D.σC).card = n :=
    fixedPointCount_add_moving_card D.σC
  have hk_eq : k = repsC.card := by
    have hfC : fixedPointCount D.σC = f := D.hfix_eq.symm
    have hcardC : (movingFinset D.σC).card = repsC.card * q := hpartC.2.2.2
    have hsub : n - f = repsC.card * q := by omega
    dsimp [k]
    rw [hsub]
    exact Nat.mul_div_left repsC.card hq.pos
  have hk_pos : 0 < k := by
    rw [hk_eq]
    have hmovC_ne : (movingFinset D.σC).Nonempty := movingFinset_nonempty_of_ne_one D.hσC_ne
    have hpos : 0 < (movingFinset D.σC).card := Finset.Nonempty.card_pos hmovC_ne
    rw [hpartC.2.2.2] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  have hfC_card : (fixedPointFinset D.σC).card = f := D.hfix_eq.symm
  let eFR : Fin f ≃ ↥(fixedPointFinset D.σR) := Fintype.equivOfCardEq (by simp [f, fixedPointCount])
  let eFC : Fin f ≃ ↥(fixedPointFinset D.σC) := Fintype.equivOfCardEq (by simp [hfC_card])
  let eKC : Fin k ≃ ↥repsC := Fintype.equivOfCardEq (by simp [hk_eq])
  let Hfix : Matrix (Fin f) (Fin f) ℤ := fun a u => D.H (eFR a).1 (eFC u).1
  let E : Matrix (Fin f) (Fin k) ℤ := fun a j => D.H (eFR a).1 (eKC j).1
  have hHfix_pm : IsPmOneMatrix Hfix := fun a u => D.hH.1 _ _
  have hE_pm : IsPmOneMatrix E := fun a j => D.hH.1 _ _
  have hdisj_FM : Disjoint (fixedPointFinset D.σC) (movingFinset D.σC) :=
    fixedPointFinset_disjoint_movingFinset D.σC
  have hunion_FM : fixedPointFinset D.σC ∪ movingFinset D.σC = Finset.univ :=
    fixedPointFinset_union_movingFinset D.σC
  have hsplit : ∀ a b : Fin f, a ≠ b →
      (∑ u : Fin f, Hfix a u * Hfix b u) + (q : ℤ) * (∑ j : Fin k, E a j * E b j) = 0 := by
    intro a b hab
    have hrow_ne : (eFR a).1 ≠ (eFR b).1 :=
      fun h => hab (eFR.injective (Subtype.ext h))
    have horth : ∑ c : Fin n, D.H (eFR a).1 c * D.H (eFR b).1 c = 0 := by
      have h := congr_fun (congr_fun D.hH.2 (eFR a).1) (eFR b).1
      simpa [Matrix.mul_apply, Matrix.one_apply, hrow_ne] using h
    rw [← hunion_FM, Finset.sum_union hdisj_FM] at horth
    have hfix_part : ∑ c ∈ fixedPointFinset D.σC, D.H (eFR a).1 c * D.H (eFR b).1 c =
        ∑ u : Fin f, Hfix a u * Hfix b u := by
      rw [← Finset.sum_coe_sort (fixedPointFinset D.σC)]
      symm
      exact Fintype.sum_equiv eFC _ _ (fun _ => rfl)
    have hmov_part : ∑ c ∈ movingFinset D.σC, D.H (eFR a).1 c * D.H (eFR b).1 c =
        (q : ℤ) * ∑ j : Fin k, E a j * E b j := by
      rw [hpartC.2.2.1, Finset.sum_biUnion hpartC.2.1]
      have horb_val : ∀ rep ∈ repsC,
          ∑ c ∈ SignedPerm.orbitFinset D.σC q rep, D.H (eFR a).1 c * D.H (eFR b).1 c =
            (q : ℤ) * (D.H (eFR a).1 rep * D.H (eFR b).1 rep) := by
        intro rep hrep
        have ha_fix : D.σR (eFR a).1 = (eFR a).1 := (Finset.mem_filter.mp (eFR a).2).2
        have hb_fix : D.σR (eFR b).1 = (eFR b).1 := (Finset.mem_filter.mp (eFR b).2).2
        have hc_const : ∀ c ∈ SignedPerm.orbitFinset D.σC q rep,
            D.H (eFR a).1 c * D.H (eFR b).1 c = D.H (eFR a).1 rep * D.H (eFR b).1 rep := by
          refine const_on_orbitFinset (fun c => D.H (eFR a).1 c * D.H (eFR b).1 c)
            (fun y => ?_) rep
          have h1 : D.H (eFR a).1 (D.σC y) = D.H (eFR a).1 y := by
            calc
              D.H (eFR a).1 (D.σC y) = D.H (D.σR (eFR a).1) (D.σC y) := by rw [ha_fix]
              _ = D.H (eFR a).1 y := D.hinv _ y
          have h2 : D.H (eFR b).1 (D.σC y) = D.H (eFR b).1 y := by
            calc
              D.H (eFR b).1 (D.σC y) = D.H (D.σR (eFR b).1) (D.σC y) := by rw [hb_fix]
              _ = D.H (eFR b).1 y := D.hinv _ y
          rw [h1, h2]
        rw [Finset.sum_congr rfl hc_const, Finset.sum_const, (hpartC.1 rep hrep).2.1, nsmul_eq_mul]
      rw [Finset.sum_congr rfl horb_val, ← Finset.mul_sum, ← Finset.sum_coe_sort repsC]
      congr 1
      symm
      exact Fintype.sum_equiv eKC _ _ (fun _ => rfl)
    rw [hfix_part, hmov_part] at horth
    exact horth
  have hboth_zero : ∀ a b : Fin f, a ≠ b →
      (∑ u : Fin f, Hfix a u * Hfix b u = 0) ∧ (∑ j : Fin k, E a j * E b j = 0) := by
    intro a b hab
    have hsp := hsplit a b hab
    have hupper : ∑ u : Fin f, Hfix a u * Hfix b u ≤ (f : ℤ) := by
      calc
        ∑ u : Fin f, Hfix a u * Hfix b u ≤ ∑ _u : Fin f, (1 : ℤ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          rcases hHfix_pm a u with h1 | h1 <;> rcases hHfix_pm b u with h2 | h2 <;>
            · rw [h1, h2]; norm_num
        _ = (f : ℤ) := by simp
    have hlower : -(f : ℤ) ≤ ∑ u : Fin f, Hfix a u * Hfix b u := by
      calc
        -(f : ℤ) = ∑ _u : Fin f, (-1 : ℤ) := by simp
        _ ≤ ∑ u : Fin f, Hfix a u * Hfix b u := by
          refine Finset.sum_le_sum fun u _ => ?_
          rcases hHfix_pm a u with h1 | h1 <;> rcases hHfix_pm b u with h2 | h2 <;>
            · rw [h1, h2]; norm_num
    have hfqZ : (f : ℤ) < (q : ℤ) := by exact_mod_cast hf_lt_q
    have hE0 : ∑ j : Fin k, E a j * E b j = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ∑ j : Fin k, E a j * E b j ≤ -1 := by omega
        nlinarith
      · have hge : 1 ≤ ∑ j : Fin k, E a j * E b j := by omega
        nlinarith
    refine ⟨?_, hE0⟩
    rw [hE0, mul_zero, add_zero] at hsp
    exact hsp
  have hHfix_had : IsHadamardMatrix f Hfix := by
    refine ⟨hHfix_pm, ?_⟩
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      have hsq : ∀ u : Fin f, Hfix a u * Hfix a u = 1 := fun u => hHfix_pm.sq_eq_one a u
      simp_rw [hsq]
      simp
    · simp only [hab, ↓reduceIte, mul_zero]
      exact (hboth_zero a b hab).1
  have hE_orth : E * E.transpose = (k : ℤ) • (1 : Matrix (Fin f) (Fin f) ℤ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      have hsq : ∀ j : Fin k, E a j * E a j = 1 := fun j => hE_pm.sq_eq_one a j
      simp_rw [hsq]
      simp
    · simp only [hab, ↓reduceIte, mul_zero]
      exact (hboth_zero a b hab).2
  have hE_cons := orthogonal_pmOne_rows_constraints hk_pos hE_pm hE_orth
  exact ⟨hadamard_order_one_or_two_or_four_dvd hf_pos hHfix_had,
    fun hf2 => ⟨hE_cons.1, hE_cons.2.1 hf2⟩,
    fun hf3 => hE_cons.2.2 hf3⟩

/-! ## Unified admissibility predicate and prime automorphism spectrum at order `2676` -/

/-- Combined arithmetic obstructions satisfied by the fixed-point count `f` of any nontrivial
odd-prime-order-`q` signed automorphism of a real Hadamard matrix of order `n`. -/
def AdmissiblePrimeAutPair (n q f : ℕ) : Prop :=
  f < n ∧
  f ≤ (n - f) / q ∧
  f * (q + 1) ≤ n ∧
  q ∣ (n - f) ∧
  8 ∣ (q - 1) * ((n - f) / q - f) ∧
  (0 < f → f < q →
    (f = 1 ∨ f = 2 ∨ 4 ∣ f) ∧
    (2 ≤ f → 2 ∣ ((n - f) / q)) ∧
    (3 ≤ f → 4 ∣ ((n - f) / q)))

instance instDecidableAdmissiblePrimeAutPair (n q f : ℕ) :
    Decidable (AdmissiblePrimeAutPair n q f) := by
  unfold AdmissiblePrimeAutPair
  infer_instance

/-- Master Prime-Automorphism Obstruction Theorem: any nontrivial signed automorphism of odd prime
order `q` of a Hadamard matrix of order `n > 0` admits a fixed-point count `f` satisfying
`AdmissiblePrimeAutPair n q f`. -/
theorem admissiblePrimeAutPair_fixedPointCount {n q : ℕ} (hn : 0 < n) (hq : Nat.Prime q) (hqOdd : Odd q)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHadamardMatrix n H)
    {R C : SignedPerm n} (haut : IsSignedAutomorphism H R C)
    (hRq : R ^ q = 1) (hCq : C ^ q = 1) (hne : R ≠ 1 ∨ C ≠ 1) :
    AdmissiblePrimeAutPair n q (fixedPointCount R.perm) := by
  rcases exists_unsignedPrimeAutData hn hq hqOdd hH haut hRq hCq hne with ⟨D, hR, _⟩
  rw [← hR]
  rcases D.fixedPoints_bounds hq with ⟨hf_lt, hdvd, _⟩
  rcases D.orbitCount_dominance_and_mod_eight hq hqOdd with ⟨hf_le_k, hfq1, hmod8⟩
  refine ⟨hf_lt, hf_le_k, hfq1, hdvd, hmod8, ?_⟩
  intro hf_pos hf_lt_q
  rcases D.split_orthogonality_of_fixedPoints_lt_prime hq hf_pos hf_lt_q with ⟨h1, h2, h3⟩
  exact ⟨h1, fun hf2 => (h2 hf2).2, h3⟩

/-- The `19` odd primes surviving the prime-automorphism obstructions at the smallest open Hadamard
order `2676 = 4 × 3 × 223` (out of `386` odd primes `≤ 2676`, and out of all odd primes). -/
def order2676CandidateOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 83, 107, 167, 191, 223}

lemma not_admissiblePrimeAutPair_2676_of_gt_223 {q f : ℕ} (hq : Nat.Prime q) (hgt : 223 < q) :
    ¬ AdmissiblePrimeAutPair 2676 q f := by
  rintro ⟨_, hf_le_k, hfq1, hdvd, _, hsplit⟩
  have hf_le11 : f ≤ 11 := by
    by_contra h12
    have : 12 * 225 ≤ f * (q + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hf_lt_q : f < q := by omega
  rcases hdvd with ⟨k, hqk⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, mul_zero] at hqk
    omega
  have hk_le11 : k ≤ 11 := by
    by_contra hk12
    have : 224 * 12 ≤ q * k := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hk_div_eq : (2676 - f) / q = k := by
    rw [hqk]
    exact Nat.mul_div_right k hq.pos
  rw [hk_div_eq] at hf_le_k hsplit
  have hnot_prime_of_dvd : ∀ p : ℕ, 1 < p → p < q → p ∣ q → False := by
    intro p hp1 hpq hp_dvd
    rcases (Nat.dvd_prime hq).mp hp_dvd with h | h <;> omega
  have hk11 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
      k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
  rcases Nat.eq_zero_or_pos f with rfl | hf_pos
  · rcases hk11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
    · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
    · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
    · exact hnot_prime_of_dvd 3 (by omega) (by omega) (by omega)
    · omega
    · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hsplit hf_pos hf_lt_q with ⟨hf_shape, hf2_k, hf3_k⟩
    have hf_cases : f = 1 ∨ f = 2 ∨ f = 4 ∨ f = 8 := by
      rcases hf_shape with rfl | rfl | ⟨m, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · omega
    rcases hf_cases with rfl | rfl | rfl | rfl
    · rcases hk11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot_prime_of_dvd 5 (by omega) (by omega) (by omega)
      · omega
      · omega
      · omega
      · exact hnot_prime_of_dvd 5 (by omega) (by omega) (by omega)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · have hk_even : 2 ∣ k := hf2_k (by omega)
      rcases hk11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · exact hnot_prime_of_dvd 7 (by omega) (by omega) (by omega)
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    · have hk_div4 : 4 ∣ k := hf3_k (by omega)
      rcases hk11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
      · omega
      · omega
      · omega
      · exact hnot_prime_of_dvd 2 (by omega) (by omega) (by omega)
      · omega
      · omega
      · omega
    · have hk_div4 : 4 ∣ k := hf3_k (by omega)
      rcases hk11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

lemma odd_primes_lt_53_in_candidates :
    ∀ q ∈ Finset.Ico 2 53, Nat.Prime q → q % 2 = 1 → q ∈ order2676CandidateOddPrimes := by
  decide

def Rough13 (q : ℕ) : Prop :=
  q % 2 = 1 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧ q % 7 ≠ 0 ∧ q % 11 ≠ 0 ∧ q % 13 ≠ 0

instance instDecidableRough13 (q : ℕ) : Decidable (Rough13 q) := by
  unfold Rough13; infer_instance

lemma rough13_of_prime_ge_53 {q : ℕ} (hq : Nat.Prime q) (h53 : 53 ≤ q) : Rough13 q := by
  have hnd : ∀ p : ℕ, 1 < p → p < q → q % p ≠ 0 := by
    intro p hp1 hpq hmod
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  have h2 := hnd 2 (by omega) (by omega)
  exact ⟨by omega, hnd 3 (by omega) (by omega), hnd 5 (by omega) (by omega),
    hnd 7 (by omega) (by omega), hnd 11 (by omega) (by omega), hnd 13 (by omega) (by omega)⟩

lemma not_admissiblePrimeAutPair_2676_Ico_53_95 :
    ∀ q ∈ Finset.Ico 53 95,
      q ∉ order2676CandidateOddPrimes → Rough13 q →
      ∀ f ∈ Finset.range (2676 / (q + 1) + 1), ¬ AdmissiblePrimeAutPair 2676 q f := by decide

lemma not_admissiblePrimeAutPair_2676_Ico_95_140 :
    ∀ q ∈ Finset.Ico 95 140,
      q ∉ order2676CandidateOddPrimes → Rough13 q →
      ∀ f ∈ Finset.range (2676 / (q + 1) + 1), ¬ AdmissiblePrimeAutPair 2676 q f := by decide

lemma not_admissiblePrimeAutPair_2676_Ico_140_185 :
    ∀ q ∈ Finset.Ico 140 185,
      q ∉ order2676CandidateOddPrimes → Rough13 q →
      ∀ f ∈ Finset.range (2676 / (q + 1) + 1), ¬ AdmissiblePrimeAutPair 2676 q f := by decide

lemma not_admissiblePrimeAutPair_2676_Ico_185_224 :
    ∀ q ∈ Finset.Ico 185 224,
      q ∉ order2676CandidateOddPrimes → Rough13 q →
      ∀ f ∈ Finset.range (2676 / (q + 1) + 1), ¬ AdmissiblePrimeAutPair 2676 q f := by decide

lemma admissiblePrimeAutPair_2676_gt_47_unique_dec :
    ∀ q ∈ order2676CandidateOddPrimes, 47 < q →
      (q = 83 ∧ ∀ f ∈ Finset.range (2676 / (q + 1) + 1),
        AdmissiblePrimeAutPair 2676 q f ↔ f = 20) ∨
      (q = 107 ∧ ∀ f ∈ Finset.range (2676 / (q + 1) + 1),
        AdmissiblePrimeAutPair 2676 q f ↔ f = 1) ∨
      (q = 167 ∧ ∀ f ∈ Finset.range (2676 / (q + 1) + 1),
        AdmissiblePrimeAutPair 2676 q f ↔ f = 4) ∨
      (q = 191 ∧ ∀ f ∈ Finset.range (2676 / (q + 1) + 1),
        AdmissiblePrimeAutPair 2676 q f ↔ f = 2) ∨
      (q = 223 ∧ ∀ f ∈ Finset.range (2676 / (q + 1) + 1),
        AdmissiblePrimeAutPair 2676 q f ↔ f = 0) := by
  decide

/-- **Prime Automorphism Candidate-Superset Theorem at Smallest Open Order `2676`**:
for any real Hadamard matrix `H` of order `2676` and any odd prime `q` admitting a nontrivial
order-`q` signed automorphism of `H`, `q` belongs to the `19`-prime candidate superset
`order2676CandidateOddPrimes` (in particular `q ≤ 223`, and if `q > 47` then
`q ∈ {83, 107, 167, 191, 223}` with uniquely determined fixed-point counts `20, 1, 4, 2, 0`). -/
theorem order2676_prime_automorphism_spectrum {q : ℕ} (hq : Nat.Prime q) (hqOdd : Odd q)
    {H : Matrix (Fin 2676) (Fin 2676) ℤ} (hH : IsHadamardMatrix 2676 H)
    {R C : SignedPerm 2676} (haut : IsSignedAutomorphism H R C)
    (hRq : R ^ q = 1) (hCq : C ^ q = 1) (hne : R ≠ 1 ∨ C ≠ 1) :
    q ∈ order2676CandidateOddPrimes ∧
    q ≤ 223 ∧
    (47 < q → (q, fixedPointCount R.perm) ∈
      ({(83, 20), (107, 1), (167, 4), (191, 2), (223, 0)} : Finset (ℕ × ℕ))) := by
  let f := fixedPointCount R.perm
  have hf : AdmissiblePrimeAutPair 2676 q f :=
    admissiblePrimeAutPair_fixedPointCount (by decide) hq hqOdd hH haut hRq hCq hne
  have hle : q ≤ 223 := by
    by_contra hgt
    exact not_admissiblePrimeAutPair_2676_of_gt_223 hq (by omega) hf
  have hmem : q ∈ order2676CandidateOddPrimes := by
    have hq2 : 2 ≤ q := hq.two_le
    have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hqOdd
    by_cases h53 : q < 53
    · exact odd_primes_lt_53_in_candidates q (Finset.mem_Ico.mpr ⟨hq2, h53⟩) hq hq_mod
    by_contra hnot
    have hrough : Rough13 q := rough13_of_prime_ge_53 hq (by omega)
    have hf_le : f ≤ 2676 / (q + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hf.2.2.1
    have hf_mem : f ∈ Finset.range (2676 / (q + 1) + 1) := Finset.mem_range.mpr (by omega)
    by_cases h95 : q < 95
    · exact not_admissiblePrimeAutPair_2676_Ico_53_95 q (Finset.mem_Ico.mpr ⟨by omega, h95⟩)
        hnot hrough f hf_mem hf
    by_cases h140 : q < 140
    · exact not_admissiblePrimeAutPair_2676_Ico_95_140 q (Finset.mem_Ico.mpr ⟨by omega, h140⟩)
        hnot hrough f hf_mem hf
    by_cases h185 : q < 185
    · exact not_admissiblePrimeAutPair_2676_Ico_140_185 q (Finset.mem_Ico.mpr ⟨by omega, h185⟩)
        hnot hrough f hf_mem hf
    · exact not_admissiblePrimeAutPair_2676_Ico_185_224 q (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        hnot hrough f hf_mem hf
  refine ⟨hmem, hle, ?_⟩
  intro h47
  have hf_le : f ≤ 2676 / (q + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hf.2.2.1
  have hf_mem : f ∈ Finset.range (2676 / (q + 1) + 1) := Finset.mem_range.mpr (by omega)
  change (q, f) ∈ _
  rcases admissiblePrimeAutPair_2676_gt_47_unique_dec q hmem h47 with
    ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    rw [(h f hf_mem).mp hf] <;> decide

end TruthMines.HadamardOpenOrders
