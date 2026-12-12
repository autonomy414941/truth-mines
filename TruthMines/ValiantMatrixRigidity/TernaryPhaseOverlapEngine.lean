import TruthMines.ValiantMatrixRigidity.WalshHadamardPolynomialNonRigidity
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Hermitian Even-Moment `TT*` Engine and Boolean Grassmannian Overlap Bounds

This module builds the self-contained analytic and combinatorial core for superlogarithmic-rank
Walsh–Hadamard matrix rigidity over `𝔽₃` (refining J. Alman, *Superlogarithmic-Rank Matrix
Rigidity for the Walsh–Hadamard Transform*, `arXiv:2608.06592`, August 2026):

1. **Square-Root-Free Even-Moment Hermitian `TT*` Organizing Inequality**
   (`fewOutputs_even_moment_bound`): proves Lemma 2 of Alman (2026) at all even moments `s = 2 * m`
   directly over `ℂ` without polar phase decompositions or square roots by pairing each vector
   with its conjugate `u ⋈ u(x, y) = u(x) * conj(u(y))` before taking `m`-th tensor powers, combined
   with elementary Chebyshev power-mean inequalities (`signed_sq_mean_le`, `nonneg_pow_mean_le`,
   `even_pow_mean_le`).
2. **Three-XOR Affine Flats, Power-of-Two Cardinality, and `Bernoulli(3 / 4)` Subspace Weight**
   (`exists_card_eq_two_pow_of_threeXorClosed`, `threeXorClosed_bernoulliWeight_le`): proves via
   last-coordinate XOR-involution slicing that every nonempty subset `D ⊆ {false, true} ^ k` closed
   under `x ^^ y ^^ z ∈ D` has cardinality `2 ^ t` for some `t ≤ k` and total `Bernoulli(3 / 4) ^ k`
   mass at most `(3 / 4) ^ (k - t)`.
3. **Boolean Linear Independence, Master Extension Counting, and Grassmannian Intersection Tail**
   (`card_indepExtensions_in_subspace`, `card_indepCubeTuples`, `nonIndep_tuples_card_le`,
   `grassmann_intersection_tail_le`): proves exact sequential basis-extension counts inside any
   XOR-subspace of `{false, true} ^ n`, the non-independence bound `(2 ^ n) ^ k - |Indep_k| ≤
   2 ^ k * (2 ^ n) ^ (k - 1)`, and the Grassmannian tail bound
   `|{zs ∈ Indep_k : 2 ^ t ≤ |U ∩ span(zs)|}| * 2 ^ ((n - 2 * k) * t) ≤ |Indep_k|`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ValiantMatrixRigidity

section HermitianMomentEngine

@[local ext]
private theorem complex_ext_local {z w : ℂ} (hre : z.re = w.re) (him : z.im = w.im) : z = w :=
  Complex.ext hre him

private theorem complex_sum_re {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ S, f i).re = ∑ i ∈ S, (f i).re := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private theorem complex_sum_im {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ S, f i).im = ∑ i ∈ S, (f i).im := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

/-- Explicit complex conjugation `(x, y) ↦ (x, -y)`. -/
def cConj (z : ℂ) : ℂ :=
  ⟨z.re, -z.im⟩

/-- Squared Euclidean modulus `|z| ^ 2 = z.re ^ 2 + z.im ^ 2`. -/
def cSq (z : ℂ) : ℝ :=
  z.re * z.re + z.im * z.im

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ x, conj(u x) * v x` on a finite domain `D`. -/
def cInner {D : Type*} [Fintype D] (u v : D → ℂ) : ℂ :=
  ∑ x : D, cConj (u x) * v x

/-- Squared `ℓ₂` norm `‖u‖₂² = ∑ x, |u x|²` on a finite domain `D`. -/
def cNormSqVec {D : Type*} [Fintype D] (u : D → ℂ) : ℝ :=
  ∑ x : D, cSq (u x)

theorem cSq_nonneg (z : ℂ) : 0 ≤ cSq z := by
  unfold cSq
  nlinarith only []

theorem re_sq_le_cSq (z : ℂ) : z.re ^ (2 : ℕ) ≤ cSq z := by
  unfold cSq
  nlinarith only []

theorem cSq_conj (z : ℂ) : cSq (cConj z) = cSq z := by
  unfold cSq cConj
  ring

theorem cSq_mul (z w : ℂ) : cSq (z * w) = cSq z * cSq w := by
  unfold cSq
  simp only [Complex.mul_re, Complex.mul_im]
  ring

theorem cSq_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    cSq (∏ i ∈ S, f i) = ∏ i ∈ S, cSq (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      unfold cSq
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, cSq_mul, ih]

theorem cConj_add (z w : ℂ) : cConj (z + w) = cConj z + cConj w := by
  ext
  · simp [cConj]
  · simp [cConj]; ring

theorem cConj_mul (z w : ℂ) : cConj (z * w) = cConj z * cConj w := by
  ext
  · simp [cConj]
  · simp [cConj]; ring

theorem cConj_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    cConj (∏ i ∈ S, f i) = ∏ i ∈ S, cConj (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      ext <;> simp [cConj]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, cConj_mul, ih]

theorem cConj_mul_self (z : ℂ) : cConj z * z = ⟨cSq z, 0⟩ := by
  ext
  · simp [cConj, cSq]
  · simp [cConj]; ring

theorem mul_cConj_self (z : ℂ) : z * cConj z = ⟨cSq z, 0⟩ := by
  ext
  · simp [cConj, cSq]
  · simp [cConj]; ring

theorem cNormSqVec_nonneg {D : Type*} [Fintype D] (u : D → ℂ) : 0 ≤ cNormSqVec u :=
  Finset.sum_nonneg (fun x _ => cSq_nonneg (u x))

theorem cInner_self {D : Type*} [Fintype D] (u : D → ℂ) :
    cInner u u = ⟨cNormSqVec u, 0⟩ := by
  unfold cInner cNormSqVec
  ext
  · rw [complex_sum_re]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [cConj_mul_self]
  · rw [complex_sum_im]
    refine Finset.sum_eq_zero ?_
    intro x _
    rw [cConj_mul_self]

theorem cInner_conj_symm {D : Type*} [Fintype D] (u v : D → ℂ) :
    cConj (cInner u v) = cInner v u := by
  unfold cInner
  ext
  · simp only [cConj, complex_sum_re, Complex.mul_re]
    refine Finset.sum_congr rfl ?_
    intro x _
    ring
  · simp only [cConj, complex_sum_im, Complex.mul_im, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    ring

/-- Complex Cauchy–Schwarz inequality proved algebraically via Lagrange's identity
`2 * (‖u‖² ‖v‖² - |⟨u, v⟩|²) = ∑_{x, y} |u_x v_y - u_y v_x|² ≥ 0`. -/
theorem cInner_cauchy_schwarz {D : Type*} [Fintype D] (u v : D → ℂ) :
    cSq (cInner u v) ≤ cNormSqVec u * cNormSqVec v := by
  have hlagrange :
      2 * (cNormSqVec u * cNormSqVec v - cSq (cInner u v)) =
        ∑ x : D, ∑ y : D, cSq (u x * v y - u y * v x) := by
    have hpoint : ∀ x y : D,
        cSq (u x * v y - u y * v x) =
          cSq (u x) * cSq (v y) + cSq (u y) * cSq (v x) -
            2 * (((cConj (u x) * v x).re) * ((cConj (u y) * v y).re) +
              ((cConj (u x) * v x).im) * ((cConj (u y) * v y).im)) := by
      intro x y
      unfold cSq cConj
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      ring
    simp_rw [hpoint]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← complex_sum_re, ← complex_sum_im]
    unfold cNormSqVec cSq cInner
    ring
  have hnn : 0 ≤ ∑ x : D, ∑ y : D, cSq (u x * v y - u y * v x) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => cSq_nonneg _))
  linarith only [hlagrange, hnn]

theorem cInner_re_sq_le {D : Type*} [Fintype D] (u v : D → ℂ) :
    ((cInner u v).re) ^ (2 : ℕ) ≤ cNormSqVec u * cNormSqVec v :=
  le_trans (re_sq_le_cSq (cInner u v)) (cInner_cauchy_schwarz u v)

/-- Hermitian self-pairing `(u ⋈ u)(x, y) = u x * conj(u y)`, whose inner product equals
`⟨cSq ⟨u, v⟩, 0⟩` with zero phase ambiguity. -/
def hermitianSelfPair {D : Type*} (u : D → ℂ) : (D × D) → ℂ :=
  fun p => u p.1 * cConj (u p.2)

/-- `m`-fold tensor power `w ^ {⊗ m}` indexed by `Fin m → E`. -/
def tensorPowVec {E : Type*} (m : ℕ) (w : E → ℂ) : (Fin m → E) → ℂ :=
  fun f => ∏ j : Fin m, w (f j)

theorem cInner_hermitianSelfPair {D : Type*} [Fintype D] (u v : D → ℂ) :
    cInner (hermitianSelfPair u) (hermitianSelfPair v) = ⟨cSq (cInner u v), 0⟩ := by
  unfold cInner hermitianSelfPair
  rw [Fintype.sum_prod_type]
  have hrow : ∀ x : D,
      ∑ y : D, cConj (u x * cConj (u y)) * (v x * cConj (v y)) =
        (cConj (u x) * v x) * (∑ y : D, u y * cConj (v y)) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro y _
    ext <;> simp [cConj] <;> ring
  simp_rw [hrow, ← Finset.sum_mul]
  have hconj_sum : (∑ y : D, u y * cConj (v y)) = cConj (∑ x : D, cConj (u x) * v x) := by
    ext
    · simp only [cConj, complex_sum_re, Complex.mul_re]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
    · simp only [cConj, complex_sum_im, Complex.mul_im, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hconj_sum, mul_cConj_self]

theorem cInner_tensorPowVec {E : Type*} [Fintype E] (m : ℕ) (u v : E → ℂ) :
    cInner (tensorPowVec m u) (tensorPowVec m v) = (cInner u v) ^ m := by
  unfold cInner tensorPowVec
  have hterm : ∀ f : Fin m → E,
      cConj (∏ j : Fin m, u (f j)) * (∏ j : Fin m, v (f j)) =
        ∏ j : Fin m, (cConj (u (f j)) * v (f j)) := by
    intro f
    rw [cConj_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (_ : Fin m) (x : E) => cConj (u x) * v x)).symm
  rw [hps]
  simp

theorem cNormSqVec_hermitianSelfPair {D : Type*} [Fintype D] (u : D → ℂ) :
    cNormSqVec (hermitianSelfPair u) = (cNormSqVec u) ^ (2 : ℕ) := by
  have hself := congrArg Complex.re (cInner_hermitianSelfPair u u)
  rw [cInner_self, cInner_self] at hself
  simpa [cSq, sq] using hself

theorem cNormSqVec_tensorPowVec {E : Type*} [Fintype E] (m : ℕ) (w : E → ℂ) :
    cNormSqVec (tensorPowVec m w) = (cNormSqVec w) ^ m := by
  have hself := congrArg Complex.re (cInner_tensorPowVec m w w)
  rw [cInner_self, cInner_self] at hself
  have hpow : ∀ t : ℕ, ∀ r : ℝ, (⟨r, 0⟩ : ℂ) ^ t = ⟨r ^ t, 0⟩ := by
    intro t r
    induction t with
    | zero => ext <;> simp
    | succ t' ih =>
        rw [pow_succ, ih, pow_succ]
        ext <;> simp
  rw [hpow] at hself
  exact hself

/-- Finite real Cauchy–Schwarz / quadratic mean inequality:
`(∑ a ∈ S, f a) ^ 2 ≤ S.card * ∑ a ∈ S, (f a) ^ 2` for arbitrary signed `f : α → ℝ`. -/
theorem signed_sq_mean_le {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ a ∈ S, f a) ^ (2 : ℕ) ≤ (S.card : ℝ) * ∑ a ∈ S, (f a) ^ (2 : ℕ) := by
  have hid :
      2 * ((S.card : ℝ) * (∑ a ∈ S, (f a) ^ (2 : ℕ)) - (∑ a ∈ S, f a) ^ (2 : ℕ)) =
        ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ (2 : ℕ) := by
    have hpt : ∀ a b : α, (f a - f b) ^ (2 : ℕ) =
        (f a) ^ (2 : ℕ) + (f b) ^ (2 : ℕ) - 2 * (f a * f b) := fun _ _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a ∈ S, ∑ _b ∈ S, (f a) ^ (2 : ℕ) = (S.card : ℝ) * ∑ a ∈ S, (f a) ^ (2 : ℕ) := by
      simp [Finset.mul_sum]
    have h2 : ∑ _a ∈ S, ∑ b ∈ S, (f b) ^ (2 : ℕ) = (S.card : ℝ) * ∑ b ∈ S, (f b) ^ (2 : ℕ) := by
      simp
    have h3 : ∑ a ∈ S, ∑ b ∈ S, 2 * (f a * f b) = 2 * (∑ a ∈ S, f a) ^ (2 : ℕ) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [h1, h2, h3]
    ring
  have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (f a - f b) ^ (2 : ℕ) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  linarith only [hid, hnn]

/-- Elementary Chebyshev power-mean inequality for non-negative terms:
`((∑ a ∈ S, g a) / S.card) ^ m ≤ (∑ a ∈ S, (g a) ^ m) / S.card`. -/
theorem nonneg_pow_mean_le {α : Type*} {S : Finset α} (hne : S.Nonempty)
    {g : α → ℝ} (hg : ∀ a ∈ S, 0 ≤ g a) :
    ∀ m : ℕ, ((∑ a ∈ S, g a) / (S.card : ℝ)) ^ m ≤ (∑ a ∈ S, (g a) ^ m) / (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  intro m
  induction m with
  | zero =>
      simp [div_self (ne_of_gt hcard_pos)]
  | succ m ih =>
      -- Chebyshev sum inequality: `(∑ g) * (∑ g ^ m) ≤ S.card * ∑ g ^ (m + 1)`:
      have hcheb :
          (∑ a ∈ S, g a) * (∑ b ∈ S, (g b) ^ m) ≤ (S.card : ℝ) * ∑ a ∈ S, (g a) ^ (m + 1) := by
        have hid :
            2 * ((S.card : ℝ) * (∑ a ∈ S, (g a) ^ (m + 1)) -
                (∑ a ∈ S, g a) * (∑ b ∈ S, (g b) ^ m)) =
              ∑ a ∈ S, ∑ b ∈ S, (g a - g b) * ((g a) ^ m - (g b) ^ m) := by
          have hpt : ∀ a b : α,
              (g a - g b) * ((g a) ^ m - (g b) ^ m) =
                (g a) ^ (m + 1) + (g b) ^ (m + 1) - (g a * (g b) ^ m + g b * (g a) ^ m) := by
            intro a b
            rw [pow_succ', pow_succ']
            ring
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have h1 : ∑ a ∈ S, ∑ _b ∈ S, (g a) ^ (m + 1) =
              (S.card : ℝ) * ∑ a ∈ S, (g a) ^ (m + 1) := by
            simp [Finset.mul_sum]
          have h2 : ∑ _a ∈ S, ∑ b ∈ S, (g b) ^ (m + 1) =
              (S.card : ℝ) * ∑ b ∈ S, (g b) ^ (m + 1) := by simp
          have h3 : ∑ a ∈ S, ∑ b ∈ S, g a * (g b) ^ m =
              (∑ a ∈ S, g a) * (∑ b ∈ S, (g b) ^ m) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have h4 : ∑ a ∈ S, ∑ b ∈ S, g b * (g a) ^ m =
              (∑ a ∈ S, g a) * (∑ b ∈ S, (g b) ^ m) := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [h1, h2, h3, h4]
          ring
        have hnn : 0 ≤ ∑ a ∈ S, ∑ b ∈ S, (g a - g b) * ((g a) ^ m - (g b) ^ m) := by
          refine Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb => ?_))
          rcases le_total (g a) (g b) with hab | hba
          · have hpow : (g a) ^ m ≤ (g b) ^ m := pow_le_pow_left₀ (hg a ha) hab m
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab) (sub_nonpos.mpr hpow)
          · have hpow : (g b) ^ m ≤ (g a) ^ m := pow_le_pow_left₀ (hg b hb) hba m
            exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hpow)
        linarith only [hid, hnn]
      have hsum_nn : 0 ≤ (∑ a ∈ S, g a) / (S.card : ℝ) :=
        div_nonneg (Finset.sum_nonneg hg) hcard_pos.le
      calc
        ((∑ a ∈ S, g a) / (S.card : ℝ)) ^ (m + 1)
          = ((∑ a ∈ S, g a) / (S.card : ℝ)) * ((∑ a ∈ S, g a) / (S.card : ℝ)) ^ m := by
            rw [pow_succ']
        _ ≤ ((∑ a ∈ S, g a) / (S.card : ℝ)) * ((∑ a ∈ S, (g a) ^ m) / (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hsum_nn
        _ = ((∑ a ∈ S, g a) * (∑ b ∈ S, (g b) ^ m)) / ((S.card : ℝ) * (S.card : ℝ)) :=
            div_mul_div_comm _ _ _ _
        _ ≤ ((S.card : ℝ) * ∑ a ∈ S, (g a) ^ (m + 1)) / ((S.card : ℝ) * (S.card : ℝ)) :=
            div_le_div_of_nonneg_right hcheb (mul_nonneg hcard_pos.le hcard_pos.le)
        _ = (∑ a ∈ S, (g a) ^ (m + 1)) / (S.card : ℝ) := by
            field_simp [ne_of_gt hcard_pos]

/-- Even-exponent Jensen inequality `((∑ a ∈ S, f a) / S.card) ^ (2 * h) ≤
(∑ a ∈ S, (f a) ^ (2 * h)) / S.card` for arbitrary signed `f : α → ℝ`. -/
theorem even_pow_mean_le {α : Type*} {S : Finset α} (hne : S.Nonempty)
    (f : α → ℝ) (h : ℕ) :
    ((∑ a ∈ S, f a) / (S.card : ℝ)) ^ (2 * h) ≤
      (∑ a ∈ S, (f a) ^ (2 * h)) / (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hsq : ((∑ a ∈ S, f a) / (S.card : ℝ)) ^ (2 : ℕ) ≤ (∑ a ∈ S, (f a) ^ (2 : ℕ)) / (S.card : ℝ) := by
    rw [div_pow]
    have hcs := signed_sq_mean_le S f
    calc
      (∑ a ∈ S, f a) ^ (2 : ℕ) / (S.card : ℝ) ^ (2 : ℕ)
        ≤ ((S.card : ℝ) * ∑ a ∈ S, (f a) ^ (2 : ℕ)) / (S.card : ℝ) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hcs (by positivity)
      _ = (∑ a ∈ S, (f a) ^ (2 : ℕ)) / (S.card : ℝ) := by
          field_simp [ne_of_gt hcard_pos]
  calc
    ((∑ a ∈ S, f a) / (S.card : ℝ)) ^ (2 * h)
      = (((∑ a ∈ S, f a) / (S.card : ℝ)) ^ (2 : ℕ)) ^ h := by rw [pow_mul]
    _ ≤ ((∑ a ∈ S, (f a) ^ (2 : ℕ)) / (S.card : ℝ)) ^ h :=
        pow_le_pow_left₀ (sq_nonneg _) hsq h
    _ ≤ (∑ a ∈ S, ((f a) ^ (2 : ℕ)) ^ h) / (S.card : ℝ) :=
        nonneg_pow_mean_le hne (fun a _ => sq_nonneg (f a)) h
    _ = (∑ a ∈ S, (f a) ^ (2 * h)) / (S.card : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl (fun a _ => by rw [← pow_mul])

/-- **Square-Root-Free Even-Moment `TT*` Organizing Inequality** (refining Alman, `arXiv:2608.06592`,
Lemma 2 at all even moments `s = 2 * m`):
for any finite nonempty `Ω`, unit vectors `q α` taking at most `M` distinct values on `Ω`,
arbitrary vectors `p α : D → ℂ`, any `m : ℕ`, and any `0 ≤ sig ≤ 𝔼_{α ∈ Ω} Re ⟨q_α, p_α⟩`,
`sig ^ (4 * m) ≤ M * 𝔼_{α, β ∈ Ω} [(cSq ⟨p_α, p_β⟩) ^ m]`. -/
theorem fewOutputs_even_moment_bound {γ D : Type*} [Fintype D] [DecidableEq γ]
    (Ω : Finset γ) (hΩ : Ω.Nonempty)
    (p q : γ → (D → ℂ))
    (hq_unit : ∀ α ∈ Ω, cNormSqVec (q α) = 1)
    {M : ℕ} (hM : ∀ [DecidableEq (D → ℂ)], (Ω.image q).card ≤ M)
    (m : ℕ) {sig : ℝ} (hsig_nn : 0 ≤ sig)
    (hsig : sig ≤ (∑ α ∈ Ω, (cInner (q α) (p α)).re) / (Ω.card : ℝ)) :
    sig ^ (4 * m) ≤
      (M : ℝ) * ((∑ α ∈ Ω, ∑ β ∈ Ω, (cSq (cInner (p α) (p β))) ^ m) /
        ((Ω.card : ℝ) ^ (2 : ℕ))) := by
  classical
  have hΩ_pos : (0 : ℝ) < Ω.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
  let P : γ → ((Fin m → D × D) → ℂ) := fun α => tensorPowVec m (hermitianSelfPair (p α))
  let Q : (D → ℂ) → ((Fin m → D × D) → ℂ) := fun c => tensorPowVec m (hermitianSelfPair c)
  let Cset : Finset (D → ℂ) := Ω.image q
  have hC_le : Cset.card ≤ M := hM
  -- Fiber sum `S c` of `P α` over `{α ∈ Ω | q α = c}`:
  let S : (D → ℂ) → ((Fin m → D × D) → ℂ) :=
    fun c I => ∑ α ∈ Ω.filter (fun α => q α = c), P α I
  -- Step 1: `sig ^ (2 * m) ≤ (∑ α ∈ Ω, (cSq ⟨q α, p α⟩) ^ m) / Ω.card`:
  have hleft :
      sig ^ (2 * m) ≤ (∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m) / (Ω.card : ℝ) := by
    calc
      sig ^ (2 * m) ≤ ((∑ α ∈ Ω, (cInner (q α) (p α)).re) / (Ω.card : ℝ)) ^ (2 * m) :=
        pow_le_pow_left₀ hsig_nn hsig (2 * m)
      _ ≤ (∑ α ∈ Ω, ((cInner (q α) (p α)).re) ^ (2 * m)) / (Ω.card : ℝ) :=
        even_pow_mean_le hΩ (fun α => (cInner (q α) (p α)).re) m
      _ ≤ (∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m) / (Ω.card : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
        refine Finset.sum_le_sum ?_
        intro α _
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) (re_sq_le_cSq _) m
  -- Step 2: Partition `Ω` by `c ∈ Cset`:
  have hpart :
      ∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m =
        ∑ c ∈ Cset, (cInner (Q c) (S c)).re := by
    have hbi : Ω = Cset.biUnion (fun c => Ω.filter (fun α => q α = c)) := by
      ext α
      simp only [Cset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hα
        exact ⟨q α, ⟨α, hα, rfl⟩, hα, rfl⟩
      · rintro ⟨_, _, hα, _⟩
        exact hα
    conv_lhs => rw [hbi]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro c _
      -- Expand `(cInner (Q c) (S c)).re`:
      have hlin : (cInner (Q c) (S c)).re =
          ∑ α ∈ Ω.filter (fun α => q α = c), (cInner (Q c) (P α)).re := by
        unfold cInner S
        simp only [Finset.mul_sum, complex_sum_re]
        rw [Finset.sum_comm]
      rw [hlin]
      refine Finset.sum_congr rfl ?_
      intro α hα
      have hqc : q α = c := (Finset.mem_filter.mp hα).2
      dsimp [Q, P]
      rw [← hqc, cInner_tensorPowVec, cInner_hermitianSelfPair]
      have hpow : ∀ t : ℕ, ∀ r : ℝ, ((⟨r, 0⟩ : ℂ) ^ t).re = r ^ t := by
        intro t r
        induction t with
        | zero => simp
        | succ t' ih =>
            rw [pow_succ, pow_succ]
            simp [ih]
      rw [hpow]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  -- Step 3: For each `c ∈ Cset`, `((cInner (Q c) (S c)).re) ^ 2 ≤ cNormSqVec (S c)`:
  have hQ_unit : ∀ c ∈ Cset, cNormSqVec (Q c) = 1 := by
    intro c hc
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hc
    dsimp [Q]
    rw [cNormSqVec_tensorPowVec, cNormSqVec_hermitianSelfPair, hq_unit α hα]
    simp
  have hcs_C :
      (∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m) ^ (2 : ℕ) ≤
        (M : ℝ) * ∑ c ∈ Cset, cNormSqVec (S c) := by
    rw [hpart]
    calc
      (∑ c ∈ Cset, (cInner (Q c) (S c)).re) ^ (2 : ℕ)
        ≤ (Cset.card : ℝ) * ∑ c ∈ Cset, ((cInner (Q c) (S c)).re) ^ (2 : ℕ) :=
          signed_sq_mean_le Cset (fun c => (cInner (Q c) (S c)).re)
      _ ≤ (Cset.card : ℝ) * ∑ c ∈ Cset, cNormSqVec (S c) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
          intro c hc
          have hcs := cInner_re_sq_le (Q c) (S c)
          rw [hQ_unit c hc, one_mul] at hcs
          exact hcs
      _ ≤ (M : ℝ) * ∑ c ∈ Cset, cNormSqVec (S c) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hC_le)
            (Finset.sum_nonneg (fun c _ => cNormSqVec_nonneg (S c)))
  -- Step 4: Expand `∑ c ∈ Cset, cNormSqVec (S c)` and bound by `∑ α ∈ Ω, ∑ β ∈ Ω, (cSq ⟨p_α, p_β⟩) ^ m`:
  have hSc_expand :
      ∑ c ∈ Cset, cNormSqVec (S c) ≤
        ∑ α ∈ Ω, ∑ β ∈ Ω, (cSq (cInner (p α) (p β))) ^ m := by
    have hSc_eq : ∀ c ∈ Cset,
        cNormSqVec (S c) =
          ∑ α ∈ Ω.filter (fun α => q α = c),
            ∑ β ∈ Ω.filter (fun β => q β = c), (cSq (cInner (p α) (p β))) ^ m := by
      intro c _
      have h1 : cNormSqVec (S c) = (cInner (S c) (S c)).re := by
        rw [cInner_self]
      rw [h1]
      change (∑ I : Fin m → D × D, cConj (S c I) * S c I).re = _
      dsimp only [S]
      have hexp : ∀ I : Fin m → D × D,
          (cConj (∑ α ∈ Ω.filter (fun α => q α = c), P α I) *
            ∑ β ∈ Ω.filter (fun β => q β = c), P β I).re =
          ∑ α ∈ Ω.filter (fun α => q α = c),
            ∑ β ∈ Ω.filter (fun β => q β = c), (cConj (P α I) * P β I).re := by
        intro I
        have hc_sum : ∀ (A : Finset γ) (g : γ → ℂ),
            cConj (∑ a ∈ A, g a) = ∑ a ∈ A, cConj (g a) := by
          intro A g
          induction A using Finset.induction_on with
          | empty => ext <;> simp [cConj]
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cConj_add, ih]
        rw [hc_sum, Finset.sum_mul]
        simp only [Finset.mul_sum, complex_sum_re]
      simp only [complex_sum_re, hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro α _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro β _
      have hIP : ∑ I : Fin m → D × D, (cConj (P α I) * P β I).re = (cInner (P α) (P β)).re := by
        unfold cInner
        rw [complex_sum_re]
      rw [hIP]
      dsimp [P]
      rw [cInner_tensorPowVec, cInner_hermitianSelfPair]
      have hpow : ∀ t : ℕ, ∀ r : ℝ, ((⟨r, 0⟩ : ℂ) ^ t).re = r ^ t := by
        intro t r
        induction t with
        | zero => simp
        | succ t' ih => rw [pow_succ, pow_succ]; simp [ih]
      rw [hpow]
    rw [Finset.sum_congr rfl hSc_eq]
    -- Disjoint union of diagonal fiber squares `(Ω_c ×ˢ Ω_c)` inside `Ω ×ˢ Ω`:
    have hprod_sub :
        Cset.biUnion (fun c => (Ω.filter (fun α => q α = c)) ×ˢ (Ω.filter (fun β => q β = c))) ⊆
          Ω ×ˢ Ω := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      rcases hx with ⟨c, _, hx_prod⟩
      rw [Finset.mem_product] at hx_prod ⊢
      exact ⟨(Finset.mem_filter.mp hx_prod.1).1, (Finset.mem_filter.mp hx_prod.2).1⟩
    have hdisj :
        (Cset : Set (D → ℂ)).PairwiseDisjoint
          (fun c => (Ω.filter (fun α => q α = c)) ×ˢ (Ω.filter (fun β => q β = c))) := by
      intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_product] at hx₁ hx₂
      exact hne ((Finset.mem_filter.mp hx₁.1).2.symm.trans (Finset.mem_filter.mp hx₂.1).2)
    have hrew :
        ∑ c ∈ Cset, ∑ α ∈ Ω.filter (fun α => q α = c),
            ∑ β ∈ Ω.filter (fun β => q β = c), (cSq (cInner (p α) (p β))) ^ m =
          ∑ x ∈ Cset.biUnion (fun c =>
              (Ω.filter (fun α => q α = c)) ×ˢ (Ω.filter (fun β => q β = c))),
            (cSq (cInner (p x.1) (p x.2))) ^ m := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl ?_
      intro c _
      rw [Finset.sum_product]
    rw [hrew, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hprod_sub
      (fun x _ _ => pow_nonneg (cSq_nonneg _) m)
  -- Step 5: Square `hleft` and combine with `hcs_C` and `hSc_expand`:
  have h4m : 4 * m = (2 * m) * 2 := by ring
  rw [h4m, pow_mul]
  calc
    (sig ^ (2 * m)) ^ (2 : ℕ)
      ≤ ((∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m) / (Ω.card : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (pow_nonneg hsig_nn _) hleft 2
    _ = ((∑ α ∈ Ω, (cSq (cInner (q α) (p α))) ^ m) ^ (2 : ℕ)) / ((Ω.card : ℝ) ^ (2 : ℕ)) :=
        div_pow _ _ 2
    _ ≤ ((M : ℝ) * ∑ c ∈ Cset, cNormSqVec (S c)) / ((Ω.card : ℝ) ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_right hcs_C (by positivity)
    _ ≤ ((M : ℝ) * ∑ α ∈ Ω, ∑ β ∈ Ω, (cSq (cInner (p α) (p β))) ^ m) /
          ((Ω.card : ℝ) ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSc_expand (Nat.cast_nonneg M)) (by positivity)
    _ = (M : ℝ) * ((∑ α ∈ Ω, ∑ β ∈ Ω, (cSq (cInner (p α) (p β))) ^ m) /
          ((Ω.card : ℝ) ^ (2 : ℕ))) := mul_div_assoc _ _ _

end HermitianMomentEngine

section BooleanFlatsAndGrassmannian

/-- Zero vector in `BoolCube n`. -/
def cubeZero (n : ℕ) : BoolCube n :=
  fun _ => false

/-- Coordinate-wise XOR (`𝔽₂`-vector addition) on `BoolCube n`. -/
def cubeXor {n : ℕ} (x y : BoolCube n) : BoolCube n :=
  fun i => xor (x i) (y i)

theorem cubeXor_self {n : ℕ} (x : BoolCube n) : cubeXor x x = cubeZero n := by
  funext i
  unfold cubeXor cubeZero
  cases x i <;> rfl

theorem cubeXor_zero {n : ℕ} (x : BoolCube n) : cubeXor x (cubeZero n) = x := by
  funext i
  unfold cubeXor cubeZero
  cases x i <;> rfl

theorem zero_cubeXor {n : ℕ} (x : BoolCube n) : cubeXor (cubeZero n) x = x := by
  funext i
  unfold cubeXor cubeZero
  cases x i <;> rfl

theorem cubeXor_comm {n : ℕ} (x y : BoolCube n) : cubeXor x y = cubeXor y x := by
  funext i
  unfold cubeXor
  cases x i <;> cases y i <;> rfl

theorem cubeXor_assoc {n : ℕ} (x y z : BoolCube n) :
    cubeXor (cubeXor x y) z = cubeXor x (cubeXor y z) := by
  funext i
  unfold cubeXor
  cases x i <;> cases y i <;> cases z i <;> rfl

theorem cubeXor_cancel_right {n : ℕ} (x y : BoolCube n) :
    cubeXor (cubeXor x y) y = x := by
  rw [cubeXor_assoc, cubeXor_self, cubeXor_zero]

/-- Three-term XOR closure (`x ⊕ y ⊕ z ∈ D`), the characteristic-two characterization of affine
subspaces of `𝔽₂ ^ n`. -/
def IsThreeXorClosed {n : ℕ} (D : Finset (BoolCube n)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, cubeXor (cubeXor x y) z ∈ D

/-- Subspace closure (`0 ∈ V` and `x ⊕ y ∈ V`) on `BoolCube n`. -/
def IsXorSubspace {n : ℕ} (V : Finset (BoolCube n)) : Prop :=
  cubeZero n ∈ V ∧ ∀ x ∈ V, ∀ y ∈ V, cubeXor x y ∈ V

theorem isThreeXorClosed_of_isXorSubspace {n : ℕ} {V : Finset (BoolCube n)}
    (hV : IsXorSubspace V) : IsThreeXorClosed V :=
  fun _ hx _ hy _ hz => hV.2 _ (hV.2 _ hx _ hy) _ hz

theorem isXorSubspace_inter {n : ℕ} {U V : Finset (BoolCube n)}
    (hU : IsXorSubspace U) (hV : IsXorSubspace V) : IsXorSubspace (U ∩ V) := by
  refine ⟨Finset.mem_inter.mpr ⟨hU.1, hV.1⟩, ?_⟩
  intro x hx y hy
  rw [Finset.mem_inter] at hx hy ⊢
  exact ⟨hU.2 x hx.1 y hy.1, hV.2 x hx.2 y hy.2⟩

/-- Product probability mass function of `Bernoulli(3 / 4) ^ k` on `BoolCube k`. -/
noncomputable def bernoulliThreeQuartersPMF {k : ℕ} (u : BoolCube k) : ℝ :=
  ∏ j : Fin k, (if u j then (3 : ℝ) / 4 else (1 : ℝ) / 4)

theorem bernoulliThreeQuartersPMF_nonneg {k : ℕ} (u : BoolCube k) :
    0 ≤ bernoulliThreeQuartersPMF u := by
  unfold bernoulliThreeQuartersPMF
  refine Finset.prod_nonneg ?_
  intro j _
  cases u j <;> norm_num

theorem sum_univ_bernoulliThreeQuartersPMF (k : ℕ) :
    ∑ u : BoolCube k, bernoulliThreeQuartersPMF u = 1 := by
  unfold bernoulliThreeQuartersPMF
  have hps := (Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
    if b then (3 : ℝ) / 4 else (1 : ℝ) / 4)).symm
  rw [hps]
  have h1 : ∀ _ : Fin k, (∑ b : Bool, if b then (3 : ℝ) / 4 else (1 : ℝ) / 4) = 1 := by
    intro _
    rw [Fintype.sum_bool]
    norm_num
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_const_one]

/-- Slice `D ⊆ BoolCube (k + 1)` where the last coordinate `Fin.last k` equals `b`. -/
def sliceLastBit {k : ℕ} (D : Finset (BoolCube (k + 1))) (b : Bool) : Finset (BoolCube k) :=
  (Finset.univ : Finset (BoolCube k)).filter (fun u => Fin.snoc u b ∈ D)

theorem sliceLastBit_threeXorClosed {k : ℕ} {D : Finset (BoolCube (k + 1))}
    (hD : IsThreeXorClosed D) (b : Bool) : IsThreeXorClosed (sliceLastBit D b) := by
  intro x hx y hy z hz
  simp only [sliceLastBit, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz ⊢
  have hsnoc : Fin.snoc (cubeXor (cubeXor x y) z) b =
      cubeXor (cubeXor (Fin.snoc x b) (Fin.snoc y b)) (Fin.snoc z b) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · cases b <;> simp [cubeXor]
    · intro j
      simp [cubeXor]
  rw [hsnoc]
  exact hD _ hx _ hy _ hz

theorem card_eq_add_sliceLastBit {k : ℕ} (D : Finset (BoolCube (k + 1))) :
    D.card = (sliceLastBit D false).card + (sliceLastBit D true).card := by
  let Dfalse := D.filter (fun w => w (Fin.last k) = false)
  let Dtrue := D.filter (fun w => w (Fin.last k) = true)
  have hpart : D = Dfalse ∪ Dtrue := by
    ext w
    simp only [Dfalse, Dtrue, Finset.mem_union, Finset.mem_filter]
    cases w (Fin.last k) <;> simp
  have hdisj : Disjoint Dfalse Dtrue := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hf := (Finset.mem_filter.mp h1).2
    have ht := (Finset.mem_filter.mp h2).2
    rw [hf] at ht
    cases ht
  have hbij : ∀ b : Bool,
      (D.filter (fun w => w (Fin.last k) = b)).card = (sliceLastBit D b).card := by
    intro b
    refine Finset.card_bij (fun w _ => Fin.init w) ?hmem ?hinj ?hsurj
    · intro w hw
      obtain ⟨hwD, hwb⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsn : Fin.snoc (Fin.init w) b = w := by
        rw [← hwb]
        exact Fin.snoc_init_self w
      rwa [hsn]
    · intro w₁ hw₁ w₂ hw₂ hinit
      have hb₁ := (Finset.mem_filter.mp hw₁).2
      have hb₂ := (Finset.mem_filter.mp hw₂).2
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, hb₁, hb₂]
    · intro u hu
      have huD : Fin.snoc u b ∈ D := (Finset.mem_filter.mp hu).2
      exact ⟨Fin.snoc u b,
        Finset.mem_filter.mpr ⟨huD, by simp⟩,
        by simp⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj, hbij false, hbij true]

theorem card_sliceLastBit_eq_of_both_nonempty {k : ℕ} {D : Finset (BoolCube (k + 1))}
    (hD : IsThreeXorClosed D)
    (hf : (sliceLastBit D false).Nonempty) (ht : (sliceLastBit D true).Nonempty) :
    (sliceLastBit D false).card = (sliceLastBit D true).card := by
  obtain ⟨a₀, ha₀⟩ := hf
  obtain ⟨a₁, ha₁⟩ := ht
  have ha₀D : Fin.snoc a₀ false ∈ D := (Finset.mem_filter.mp ha₀).2
  have ha₁D : Fin.snoc a₁ true ∈ D := (Finset.mem_filter.mp ha₁).2
  let shift : BoolCube k → BoolCube k := fun u => cubeXor (cubeXor u a₀) a₁
  have hshift_inv : ∀ u : BoolCube k, shift (shift u) = u := by
    intro u
    funext i
    dsimp [shift]
    unfold cubeXor
    cases u i <;> cases a₀ i <;> cases a₁ i <;> rfl
  refine Finset.card_bij (fun u _ => shift u) ?hmem ?hinj ?hsurj
  · intro u hu
    have huD : Fin.snoc u false ∈ D := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsnoc : Fin.snoc (shift u) true =
        cubeXor (cubeXor (Fin.snoc u false) (Fin.snoc a₀ false)) (Fin.snoc a₁ true) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [cubeXor]
      · intro j
        simp [shift, cubeXor]
    rw [hsnoc]
    exact hD _ huD _ ha₀D _ ha₁D
  · intro u₁ _ u₂ _ hEq
    have := congrArg shift hEq
    rwa [hshift_inv, hshift_inv] at this
  · intro v hv
    have hvD : Fin.snoc v true ∈ D := (Finset.mem_filter.mp hv).2
    refine ⟨shift v, ?_, hshift_inv v⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsnoc : Fin.snoc (shift v) false =
        cubeXor (cubeXor (Fin.snoc v true) (Fin.snoc a₁ true)) (Fin.snoc a₀ false) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [cubeXor]
      · intro j
        simp only [Fin.snoc_castSucc, shift, cubeXor]
        cases v j <;> cases a₀ j <;> cases a₁ j <;> rfl
    rw [hsnoc]
    exact hD _ hvD _ ha₁D _ ha₀D

/-- Every nonempty affine flat (`IsThreeXorClosed D`) in `BoolCube k` has exact power-of-two
cardinality `D.card = 2 ^ t` for some `t ≤ k`. -/
theorem exists_card_eq_two_pow_of_threeXorClosed :
    ∀ {k : ℕ} {D : Finset (BoolCube k)}, D.Nonempty → IsThreeXorClosed D →
      ∃ t : ℕ, t ≤ k ∧ D.card = 2 ^ t
  | 0, D, hne, _ => by
      have hle : D.card ≤ 1 := le_trans (Finset.card_le_univ D) (by simp)
      have hge : 1 ≤ D.card := Finset.card_pos.mpr hne
      exact ⟨0, le_refl 0, by omega⟩
  | k + 1, D, hne, hD => by
      have hsum := card_eq_add_sliceLastBit D
      by_cases hf : (sliceLastBit D false).Nonempty
      · by_cases ht : (sliceLastBit D true).Nonempty
        · have heq := card_sliceLastBit_eq_of_both_nonempty hD hf ht
          obtain ⟨t, htk, hcard⟩ :=
            exists_card_eq_two_pow_of_threeXorClosed hf (sliceLastBit_threeXorClosed hD false)
          refine ⟨t + 1, Nat.add_le_add_right htk 1, ?_⟩
          rw [hsum, ← heq, hcard, pow_succ']
          ring
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          obtain ⟨t, htk, hcard⟩ :=
            exists_card_eq_two_pow_of_threeXorClosed hf (sliceLastBit_threeXorClosed hD false)
          refine ⟨t, le_trans htk (Nat.le_succ k), ?_⟩
          rw [hsum, ht, Finset.card_empty, add_zero, hcard]
      · rw [Finset.not_nonempty_iff_eq_empty] at hf
        have ht : (sliceLastBit D true).Nonempty := by
          apply Finset.card_pos.mp
          have hpos : 0 < D.card := Finset.card_pos.mpr hne
          rw [hsum, hf, Finset.card_empty, zero_add] at hpos
          exact hpos
        obtain ⟨t, htk, hcard⟩ :=
          exists_card_eq_two_pow_of_threeXorClosed ht (sliceLastBit_threeXorClosed hD true)
        refine ⟨t, le_trans htk (Nat.le_succ k), ?_⟩
        rw [hsum, hf, Finset.card_empty, zero_add, hcard]

theorem sum_sliceLastBit_bernoulliPMF {k : ℕ} (D : Finset (BoolCube (k + 1))) :
    ∑ w ∈ D, bernoulliThreeQuartersPMF w =
      ((1 : ℝ) / 4) * (∑ u ∈ sliceLastBit D false, bernoulliThreeQuartersPMF u) +
        ((3 : ℝ) / 4) * (∑ u ∈ sliceLastBit D true, bernoulliThreeQuartersPMF u) := by
  let Dfalse := D.filter (fun w => w (Fin.last k) = false)
  let Dtrue := D.filter (fun w => w (Fin.last k) = true)
  have hpart : D = Dfalse ∪ Dtrue := by
    ext w
    simp only [Dfalse, Dtrue, Finset.mem_union, Finset.mem_filter]
    cases w (Fin.last k) <;> simp
  have hdisj : Disjoint Dfalse Dtrue := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    have hf := (Finset.mem_filter.mp h1).2
    have ht := (Finset.mem_filter.mp h2).2
    rw [hf] at ht
    cases ht
  have hslice : ∀ b : Bool,
      ∑ w ∈ D.filter (fun w => w (Fin.last k) = b), bernoulliThreeQuartersPMF w =
        (if b then (3 : ℝ) / 4 else (1 : ℝ) / 4) *
          ∑ u ∈ sliceLastBit D b, bernoulliThreeQuartersPMF u := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun w _ => Fin.init w) ?hmem ?hinj ?hsurj ?hval
    · intro w hw
      obtain ⟨hwD, hwb⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hsn : Fin.snoc (Fin.init w) b = w := by rw [← hwb]; exact Fin.snoc_init_self w
      rwa [hsn]
    · intro w₁ hw₁ w₂ hw₂ hinit
      have hb₁ := (Finset.mem_filter.mp hw₁).2
      have hb₂ := (Finset.mem_filter.mp hw₂).2
      rw [← Fin.snoc_init_self w₁, ← Fin.snoc_init_self w₂, hinit, hb₁, hb₂]
    · intro u hu
      have huD : Fin.snoc u b ∈ D := (Finset.mem_filter.mp hu).2
      exact ⟨Fin.snoc u b, Finset.mem_filter.mpr ⟨huD, by simp⟩, by simp⟩
    · intro w hw
      have hwb : w (Fin.last k) = b := (Finset.mem_filter.mp hw).2
      unfold bernoulliThreeQuartersPMF
      rw [Fin.prod_univ_castSucc, hwb, mul_comm]
      rfl
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, hslice false, hslice true]
  simp

/-- **Alman Lemma 4 (Coordinate-Induction Form)**: for every three-XOR-closed subset
`D ⊆ BoolCube k` of cardinality `D.card ≤ 2 ^ t`, its `Bernoulli(3 / 4) ^ k` mass satisfies
`∑ u ∈ D, bernoulliThreeQuartersPMF u ≤ (3 / 4) ^ (k - t)`. -/
theorem threeXorClosed_bernoulliWeight_le :
    ∀ (k t : ℕ) (D : Finset (BoolCube k)),
      IsThreeXorClosed D → D.card ≤ 2 ^ t →
      ∑ u ∈ D, bernoulliThreeQuartersPMF u ≤ ((3 : ℝ) / 4) ^ (k - t)
  | 0, t, D, _, _ => by
      simp only [Nat.zero_sub, pow_zero]
      calc
        ∑ u ∈ D, bernoulliThreeQuartersPMF u
          ≤ ∑ u : BoolCube 0, bernoulliThreeQuartersPMF u :=
            Finset.sum_le_univ_sum_of_nonneg bernoulliThreeQuartersPMF_nonneg
        _ = 1 := sum_univ_bernoulliThreeQuartersPMF 0
  | k + 1, t, D, hD, hcard => by
      by_cases htk : k + 1 ≤ t
      · rw [Nat.sub_eq_zero_of_le htk, pow_zero]
        calc
          ∑ u ∈ D, bernoulliThreeQuartersPMF u
            ≤ ∑ u : BoolCube (k + 1), bernoulliThreeQuartersPMF u :=
              Finset.sum_le_univ_sum_of_nonneg bernoulliThreeQuartersPMF_nonneg
          _ = 1 := sum_univ_bernoulliThreeQuartersPMF (k + 1)
      · have htle : t ≤ k := by omega
        have hexp : k + 1 - t = (k - t) + 1 := by omega
        rw [sum_sliceLastBit_bernoulliPMF D]
        have hsum_card := card_eq_add_sliceLastBit D
        by_cases hf : (sliceLastBit D false).Nonempty
        · by_cases ht : (sliceLastBit D true).Nonempty
          · have heq := card_sliceLastBit_eq_of_both_nonempty hD hf ht
            have hpos_f : 1 ≤ (sliceLastBit D false).card := Finset.card_pos.mpr hf
            have h2pow : 2 ≤ 2 ^ t := by omega
            have ht_pos : 1 ≤ t := by
              cases t with
              | zero => norm_num at h2pow
              | succ _ => omega
            have hhalf_f : (sliceLastBit D false).card ≤ 2 ^ (t - 1) := by
              have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ']
              omega
            have hhalf_t : (sliceLastBit D true).card ≤ 2 ^ (t - 1) := heq ▸ hhalf_f
            have ih_f := threeXorClosed_bernoulliWeight_le k (t - 1) (sliceLastBit D false)
              (sliceLastBit_threeXorClosed hD false) hhalf_f
            have ih_t := threeXorClosed_bernoulliWeight_le k (t - 1) (sliceLastBit D true)
              (sliceLastBit_threeXorClosed hD true) hhalf_t
            have hsub_eq : k - (t - 1) = k + 1 - t := by omega
            rw [hsub_eq] at ih_f ih_t
            linarith only [ih_f, ih_t]
          · rw [Finset.not_nonempty_iff_eq_empty] at ht
            have hcf : (sliceLastBit D false).card ≤ 2 ^ t := by
              rw [ht, Finset.card_empty, add_zero] at hsum_card
              omega
            have ih_f := threeXorClosed_bernoulliWeight_le k t (sliceLastBit D false)
              (sliceLastBit_threeXorClosed hD false) hcf
            rw [ht, Finset.sum_empty, mul_zero, add_zero, hexp, pow_succ']
            have hnn : 0 ≤ ∑ u ∈ sliceLastBit D false, bernoulliThreeQuartersPMF u :=
              Finset.sum_nonneg (fun u _ => bernoulliThreeQuartersPMF_nonneg u)
            linarith only [ih_f, hnn]
        · rw [Finset.not_nonempty_iff_eq_empty] at hf
          have hct : (sliceLastBit D true).card ≤ 2 ^ t := by
            rw [hf, Finset.card_empty, zero_add] at hsum_card
            omega
          have ih_t := threeXorClosed_bernoulliWeight_le k t (sliceLastBit D true)
            (sliceLastBit_threeXorClosed hD true) hct
          rw [hf, Finset.sum_empty, mul_zero, zero_add, hexp, pow_succ']
          linarith only [ih_t]

/-! ### `𝔽₂`-Linear Span, Independent `k`-Tuples, and Grassmannian Tail Bound -/

/-- `𝔽₂`-linear combination `∑_{j : u j = true} ys j` of a `k`-tuple `ys : Fin k → BoolCube n`. -/
def tupleSpanVec {n k : ℕ} (ys : Fin k → BoolCube n) (u : BoolCube k) : BoolCube n :=
  fun i => decide (((Finset.univ : Finset (Fin k)).filter (fun j => u j && ys j i)).card % 2 = 1)

/-- `𝔽₂`-linear span of `ys : Fin k → BoolCube n` inside `BoolCube n`. -/
def tupleSpanFinset {n k : ℕ} (ys : Fin k → BoolCube n) : Finset (BoolCube n) :=
  (Finset.univ : Finset (BoolCube k)).image (tupleSpanVec ys)

/-- Ordered `𝔽₂`-linearly independent `k`-tuples in `BoolCube n` (characterized decidably by
`(tupleSpanFinset ys).card = 2 ^ k`). -/
def indepCubeTuples (n k : ℕ) : Finset (Fin k → BoolCube n) :=
  (Finset.univ : Finset (Fin k → BoolCube n)).filter
    (fun ys => (tupleSpanFinset ys).card = 2 ^ k)

theorem tupleSpanVec_zero {n k : ℕ} (ys : Fin k → BoolCube n) :
    tupleSpanVec ys (cubeZero k) = cubeZero n := by
  funext i
  simp [tupleSpanVec, cubeZero]

theorem tupleSpanVec_single {n k : ℕ} (ys : Fin k → BoolCube n) (j₀ : Fin k) :
    tupleSpanVec ys (fun j => decide (j = j₀)) = ys j₀ := by
  funext i
  unfold tupleSpanVec
  by_cases hy : ys j₀ i = true
  · have hflt : (Finset.univ : Finset (Fin k)).filter
        (fun j => (decide (j = j₀) && ys j i) = true) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, hy⟩
    rw [hflt, Finset.card_singleton, hy]
    rfl
  · have hflt : (Finset.univ : Finset (Fin k)).filter
        (fun j => (decide (j = j₀) && ys j i) = true) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hy
    rw [hflt, Finset.card_empty]
    cases h : ys j₀ i
    · rfl
    · exact False.elim (hy h)

theorem tupleSpanVec_xor {n k : ℕ} (ys : Fin k → BoolCube n) (u v : BoolCube k) :
    tupleSpanVec ys (cubeXor u v) = cubeXor (tupleSpanVec ys u) (tupleSpanVec ys v) := by
  funext i
  unfold tupleSpanVec cubeXor
  let A : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun j => (u j && ys j i) = true)
  let B : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun j => (v j && ys j i) = true)
  let C : Finset (Fin k) :=
    (Finset.univ : Finset (Fin k)).filter (fun j => (xor (u j) (v j) && ys j i) = true)
  change decide (C.card % 2 = 1) = xor (decide (A.card % 2 = 1)) (decide (B.card % 2 = 1))
  -- `C = (A \ B) ∪ (B \ A)` and `A.card + B.card = C.card + 2 * (A ∩ B).card`:
  have hC_eq : C = (A \ B) ∪ (B \ A) := by
    ext j
    simp only [A, B, C, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    cases u j <;> cases v j <;> cases ys j i <;> simp
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcardA := Finset.card_sdiff_add_card_inter A B
  have hcardB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hcardB
  have hcardC : C.card = (A \ B).card + (B \ A).card := by
    rw [hC_eq, Finset.card_union_of_disjoint hdisj]
  have hmod : C.card % 2 = (A.card + B.card) % 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one A.card with hA | hA <;>
    rcases Nat.mod_two_eq_zero_or_one B.card with hB | hB
  · have hC0 : C.card % 2 = 0 := by omega
    simp [hA, hB, hC0]
  · have hC1 : C.card % 2 = 1 := by omega
    simp [hA, hB, hC1]
  · have hC1 : C.card % 2 = 1 := by omega
    simp [hA, hB, hC1]
  · have hC0 : C.card % 2 = 0 := by omega
    simp [hA, hB, hC0]

theorem tupleSpanVec_snoc {n k : ℕ} (ys : Fin k → BoolCube n) (y : BoolCube n)
    (u : BoolCube k) (b : Bool) :
    tupleSpanVec (Fin.snoc ys y) (Fin.snoc u b) =
      if b then cubeXor (tupleSpanVec ys u) y else tupleSpanVec ys u := by
  have hsplit : Fin.snoc u b =
      cubeXor (Fin.snoc u false) (if b then (fun j => decide (j = Fin.last k)) else cubeZero (k + 1)) := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · cases b <;> simp [cubeXor, cubeZero]
    · intro r
      cases b <;> cases u r <;> simp [cubeXor, cubeZero, Fin.castSucc_ne_last]
  have hfalse : tupleSpanVec (Fin.snoc ys y) (Fin.snoc u false) = tupleSpanVec ys u := by
    funext i
    unfold tupleSpanVec
    have hcard_eq :
        ((Finset.univ : Finset (Fin (k + 1))).filter
          (fun j => (Fin.snoc (α := fun _ => Bool) u false j &&
            (Fin.snoc (α := fun _ => BoolCube n) ys y j) i) = true)).card =
        ((Finset.univ : Finset (Fin k)).filter
          (fun j => (u j && ys j i) = true)).card := by
      symm
      refine Finset.card_bij (fun (j : Fin k) _ => j.castSucc) ?hmem ?hinj ?hsurj
      · intro j hj
        have hju := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hju⟩
      · intro j₁ _ j₂ _ hEq
        exact Fin.castSucc_inj.mp hEq
      · intro j'
        refine Fin.lastCases ?_ ?_ j'
        · intro hj'
          have hj'u := (Finset.mem_filter.mp hj').2
          simp at hj'u
        · intro r hj'
          have hj'u := (Finset.mem_filter.mp hj').2
          simp only [Fin.snoc_castSucc] at hj'u
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by simpa using hj'u⟩, rfl⟩
    rw [hcard_eq]
  rw [hsplit, tupleSpanVec_xor, hfalse]
  cases b
  · simp [tupleSpanVec_zero, cubeXor_zero]
  · simp [tupleSpanVec_single]

theorem isXorSubspace_tupleSpanFinset {n k : ℕ} (ys : Fin k → BoolCube n) :
    IsXorSubspace (tupleSpanFinset ys) := by
  refine ⟨Finset.mem_image.mpr ⟨cubeZero k, Finset.mem_univ _, tupleSpanVec_zero ys⟩, ?_⟩
  intro x hx y hy
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨cubeXor u v, Finset.mem_univ _, tupleSpanVec_xor ys u v⟩

theorem mem_tupleSpanFinset_self {n k : ℕ} (ys : Fin k → BoolCube n) (j : Fin k) :
    ys j ∈ tupleSpanFinset ys :=
  Finset.mem_image.mpr ⟨fun r => decide (r = j), Finset.mem_univ _, tupleSpanVec_single ys j⟩

theorem tupleSpanFinset_subset_of_mem {n k : ℕ} {ys : Fin k → BoolCube n}
    {V : Finset (BoolCube n)} (hV : IsXorSubspace V) (hys : ∀ j : Fin k, ys j ∈ V) :
    tupleSpanFinset ys ⊆ V := by
  induction k with
  | zero =>
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hu : u = cubeZero 0 := funext (fun j => Fin.elim0 j)
      rw [hu, tupleSpanVec_zero]
      exact hV.1
  | succ k ih =>
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hys_eq : ys = Fin.snoc (Fin.init ys) (ys (Fin.last k)) := (Fin.snoc_init_self ys).symm
      have hu_eq : u = Fin.snoc (Fin.init u) (u (Fin.last k)) := (Fin.snoc_init_self u).symm
      rw [hys_eq, hu_eq, tupleSpanVec_snoc]
      have hprev : tupleSpanVec (Fin.init ys) (Fin.init u) ∈ V :=
        ih (fun j => hys j.castSucc) (Finset.mem_image.mpr ⟨Fin.init u, Finset.mem_univ _, rfl⟩)
      cases u (Fin.last k)
      · exact hprev
      · exact hV.2 _ hprev _ (hys (Fin.last k))

theorem mem_indepCubeTuples_iff_injective {n k : ℕ} (ys : Fin k → BoolCube n) :
    ys ∈ indepCubeTuples n k ↔ Function.Injective (tupleSpanVec ys) := by
  unfold indepCubeTuples
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  unfold tupleSpanFinset
  rw [← card_boolCube k, ← Finset.card_univ, Finset.card_image_iff]
  simp [Set.InjOn, Function.Injective]

theorem mem_indepCubeTuples_snoc_iff {n k : ℕ} (ys : Fin k → BoolCube n) (y : BoolCube n) :
    Fin.snoc ys y ∈ indepCubeTuples n (k + 1) ↔
      ys ∈ indepCubeTuples n k ∧ y ∉ tupleSpanFinset ys := by
  rw [mem_indepCubeTuples_iff_injective, mem_indepCubeTuples_iff_injective]
  constructor
  · intro hinj
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ hEq
      have hsn : tupleSpanVec (Fin.snoc ys y) (Fin.snoc u₁ false) =
          tupleSpanVec (Fin.snoc ys y) (Fin.snoc u₂ false) := by
        simp [tupleSpanVec_snoc, hEq]
      have := congrArg Fin.init (hinj hsn)
      simpa using this
    · intro hmem
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hmem
      have hsn : tupleSpanVec (Fin.snoc ys y) (Fin.snoc u true) =
          tupleSpanVec (Fin.snoc ys y) (Fin.snoc (cubeZero k) false) := by
        simp [tupleSpanVec_snoc, ← hu_eq, cubeXor_self, tupleSpanVec_zero]
      have := congrArg (fun w => w (Fin.last k)) (hinj hsn)
      simp at this
  · rintro ⟨hinj, hnot⟩ u₁ u₂ hEq
    have hu₁ := (Fin.snoc_init_self u₁).symm
    have hu₂ := (Fin.snoc_init_self u₂).symm
    have hEq' :
        (if u₁ (Fin.last k) then cubeXor (tupleSpanVec ys (Fin.init u₁)) y
          else tupleSpanVec ys (Fin.init u₁)) =
        (if u₂ (Fin.last k) then cubeXor (tupleSpanVec ys (Fin.init u₂)) y
          else tupleSpanVec ys (Fin.init u₂)) := by
      have h1 := tupleSpanVec_snoc ys y (Fin.init u₁) (u₁ (Fin.last k))
      have h2 := tupleSpanVec_snoc ys y (Fin.init u₂) (u₂ (Fin.last k))
      rw [← hu₁] at h1
      rw [← hu₂] at h2
      rw [← h1, ← h2, hEq]
    rw [hu₁, hu₂]
    cases hb₁ : u₁ (Fin.last k) <;> cases hb₂ : u₂ (Fin.last k)
    · rw [hb₁, hb₂] at hEq'
      dsimp at hEq'
      rw [hinj hEq']
    · rw [hb₁, hb₂] at hEq'
      dsimp at hEq'
      exfalso
      apply hnot
      have hy : y = cubeXor (tupleSpanVec ys (Fin.init u₂)) (tupleSpanVec ys (Fin.init u₁)) := by
        have := congrArg (cubeXor (tupleSpanVec ys (Fin.init u₂))) hEq'.symm
        rwa [← cubeXor_assoc, cubeXor_self, zero_cubeXor] at this
      rw [hy, ← tupleSpanVec_xor]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [hb₁, hb₂] at hEq'
      dsimp at hEq'
      exfalso
      apply hnot
      have hy : y = cubeXor (tupleSpanVec ys (Fin.init u₁)) (tupleSpanVec ys (Fin.init u₂)) := by
        have := congrArg (cubeXor (tupleSpanVec ys (Fin.init u₁))) hEq'
        rwa [← cubeXor_assoc, cubeXor_self, zero_cubeXor] at this
      rw [hy, ← tupleSpanVec_xor]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [hb₁, hb₂] at hEq'
      dsimp at hEq'
      have hcancel := congrArg (fun w => cubeXor w y) hEq'
      rw [cubeXor_cancel_right, cubeXor_cancel_right] at hcancel
      rw [hinj hcancel]

/-- **Master Sequential Basis-Extension Counting Theorem**:
given any XOR-subspace `V ⊆ BoolCube n` and any `ws ∈ indepCubeTuples n r` (`∀ i, ws i ∈ V`),
for every `m ≥ r`, the number of `zs ∈ indepCubeTuples n m` extending `ws` with `∀ j, zs j ∈ V`
equals `∏ j ∈ Finset.Ico r m, (V.card - 2 ^ j)`. -/
theorem card_indepExtensions_in_subspace {n r : ℕ} {V : Finset (BoolCube n)}
    (hV : IsXorSubspace V) {ws : Fin r → BoolCube n}
    (hws_ind : ws ∈ indepCubeTuples n r) (hws_mem : ∀ i : Fin r, ws i ∈ V) :
    ∀ (m : ℕ) (hrm : r ≤ m),
      ((indepCubeTuples n m).filter (fun zs =>
        (∀ i : Fin r, zs (Fin.castLE hrm i) = ws i) ∧ (∀ j : Fin m, zs j ∈ V))).card =
        ∏ j ∈ Finset.Ico r m, (V.card - 2 ^ j) := by
  intro m hrm
  induction hrm with
  | refl =>
      rw [Finset.Ico_self, Finset.prod_empty]
      have hset :
          (indepCubeTuples n r).filter
            (fun zs => (∀ i : Fin r, zs (Fin.castLE (le_refl r) i) = ws i) ∧
              (∀ j : Fin r, zs j ∈ V)) = {ws} := by
        ext zs
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hpre, _⟩
          funext i
          simpa using hpre i
        · rintro rfl
          exact ⟨hws_ind, fun _ => rfl, hws_mem⟩
      rw [hset, Finset.card_singleton]
  | @step m' hrm' ih =>
      have hprod_step :
          ∏ j ∈ Finset.Ico r (m' + 1), (V.card - 2 ^ j) =
            (∏ j ∈ Finset.Ico r m', (V.card - 2 ^ j)) * (V.card - 2 ^ m') :=
        Finset.prod_Ico_succ_top hrm' (fun j => V.card - 2 ^ j)
      rw [hprod_step, ← ih]
      let Prev := (indepCubeTuples n m').filter
        (fun ys => (∀ i : Fin r, ys (Fin.castLE hrm' i) = ws i) ∧ (∀ j : Fin m', ys j ∈ V))
      let Next := (indepCubeTuples n (m' + 1)).filter
        (fun zs => (∀ i : Fin r, zs (Fin.castLE (Nat.le_succ_of_le hrm') i) = ws i) ∧
          (∀ j : Fin (m' + 1), zs j ∈ V))
      -- Fiber over `Fin.init zs ∈ Prev` and `zs (Fin.last m') ∈ V \ tupleSpanFinset (Fin.init zs)`:
      let SigmaSet : Finset ((Fin m' → BoolCube n) × BoolCube n) :=
        Prev.biUnion (fun ys => (V \ tupleSpanFinset ys).image (fun y => (ys, y)))
      have hbij : Next.card = SigmaSet.card := by
        refine Finset.card_bij (fun zs _ => (Fin.init zs, zs (Fin.last m'))) ?hmem ?hinj ?hsurj
        · intro zs hzs
          obtain ⟨hzs_ind, hzs_pre, hzs_V⟩ := Finset.mem_filter.mp hzs
          have hsn_eq : Fin.snoc (Fin.init zs) (zs (Fin.last m')) = zs := Fin.snoc_init_self zs
          rw [← hsn_eq, mem_indepCubeTuples_snoc_iff] at hzs_ind
          refine Finset.mem_biUnion.mpr ⟨Fin.init zs, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨hzs_ind.1, ?_, fun j => hzs_V j.castSucc⟩
            intro i
            simpa [Fin.init] using hzs_pre i
          · exact Finset.mem_image.mpr
              ⟨zs (Fin.last m'), Finset.mem_sdiff.mpr ⟨hzs_V (Fin.last m'), hzs_ind.2⟩, rfl⟩
        · intro z₁ _ z₂ _ hpair
          have hinit := congrArg Prod.fst hpair
          have hlast := congrArg Prod.snd hpair
          dsimp at hinit hlast
          rw [← Fin.snoc_init_self z₁, ← Fin.snoc_init_self z₂, hinit, hlast]
        · intro p hp
          obtain ⟨ys, hys, hy_img⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨y, hy_sd, rfl⟩ := Finset.mem_image.mp hy_img
          obtain ⟨hys_ind, hys_pre, hys_V⟩ := Finset.mem_filter.mp hys
          obtain ⟨hy_V, hy_not⟩ := Finset.mem_sdiff.mp hy_sd
          refine ⟨Fin.snoc ys y, ?_, Prod.ext (by simp) (by simp)⟩
          refine Finset.mem_filter.mpr
            ⟨(mem_indepCubeTuples_snoc_iff ys y).mpr ⟨hys_ind, hy_not⟩, ?_, ?_⟩
          · intro i
            have hcast : Fin.castLE (Nat.le_succ_of_le hrm') i = (Fin.castLE hrm' i).castSucc := rfl
            rw [hcast, Fin.snoc_castSucc, hys_pre i]
          · intro j
            refine Fin.lastCases (by simpa using hy_V) (fun s => ?_) j
            rw [Fin.snoc_castSucc]
            exact hys_V s
      change Next.card = Prev.card * (V.card - 2 ^ m')
      rw [hbij]
      dsimp [SigmaSet]
      rw [Finset.card_biUnion]
      · have hfiber : ∀ ys ∈ Prev,
            ((V \ tupleSpanFinset ys).image (fun y => (ys, y))).card = V.card - 2 ^ m' := by
          intro ys hys
          obtain ⟨hys_ind, _, hys_V⟩ := Finset.mem_filter.mp hys
          have hinj_pair : Function.Injective (fun y : BoolCube n => (ys, y)) :=
            fun _ _ h => congrArg Prod.snd h
          rw [Finset.card_image_of_injective _ hinj_pair]
          have hsub : tupleSpanFinset ys ⊆ V := tupleSpanFinset_subset_of_mem hV hys_V
          have hcard_sp : (tupleSpanFinset ys).card = 2 ^ m' :=
            (Finset.mem_filter.mp hys_ind).2
          rw [Finset.card_sdiff_of_subset hsub, hcard_sp]
        rw [Finset.sum_congr rfl hfiber]
        simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        obtain ⟨_, _, h₁⟩ := Finset.mem_image.mp hp₁
        obtain ⟨_, _, h₂⟩ := Finset.mem_image.mp hp₂
        exact hne ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)

/-- Exact cardinality of `indepCubeTuples n k`: `∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j)`. -/
theorem card_indepCubeTuples (n k : ℕ) :
    (indepCubeTuples n k).card = ∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) := by
  let V : Finset (BoolCube n) := Finset.univ
  have hV : IsXorSubspace V := ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩
  let ws0 : Fin 0 → BoolCube n := Fin.elim0
  have hws0_ind : ws0 ∈ indepCubeTuples n 0 := by
    rw [mem_indepCubeTuples_iff_injective]
    intro u₁ u₂ _
    funext j
    exact Fin.elim0 j
  have hm := card_indepExtensions_in_subspace hV hws0_ind (fun i => Fin.elim0 i) k (Nat.zero_le k)
  have hflt :
      (indepCubeTuples n k).filter
        (fun zs => (∀ i : Fin 0, zs (Fin.castLE (Nat.zero_le k) i) = ws0 i) ∧
          (∀ j : Fin k, zs j ∈ V)) = indepCubeTuples n k := by
    ext zs
    simp [V]
  rw [hflt] at hm
  have hVcard : V.card = 2 ^ n := by simp [V]
  rw [hm, hVcard, Nat.Ico_zero_eq_range]

/-- Union-bound inequality on non-independent `k`-tuples in `BoolCube n`:
`((2 : ℝ) ^ n) ^ k - (indepCubeTuples n k).card ≤ ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ k`. -/
theorem nonIndep_tuples_card_le (n k : ℕ) :
    ((2 : ℝ) ^ n) ^ k - ((indepCubeTuples n k).card : ℝ) ≤
      ((2 : ℝ) ^ k / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ k := by
  rw [card_indepCubeTuples]
  induction k with
  | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.prod_empty, Nat.cast_one, sub_self]
      positivity
  | succ k ih =>
      by_cases hkn : k < n
      · have hle_2n : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn.le
        rw [Finset.prod_range_succ, Nat.cast_mul, Nat.cast_sub hle_2n, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_ofNat]
        let N : ℝ := (2 : ℝ) ^ n
        let P : ℝ := ((∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) : ℕ) : ℝ)
        have hP_nn : 0 ≤ P := Nat.cast_nonneg _
        have hP_le : P ≤ N ^ k := by
          have hnat : ∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) ≤ ∏ _j ∈ Finset.range k, 2 ^ n :=
            Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
          simp only [Finset.prod_const, Finset.card_range] at hnat
          dsimp [P, N]
          exact_mod_cast hnat
        have hN_pos : 0 < N := by dsimp [N]; positivity
        have ih' : N ^ k - P ≤ ((2 : ℝ) ^ k / N) * N ^ k := ih
        have hsimp_rhs : ((2 : ℝ) ^ (k + 1) / N) * N ^ (k + 1) = (2 : ℝ) ^ (k + 1) * N ^ k := by
          rw [pow_succ' N k]
          field_simp [ne_of_gt hN_pos]
        have hsimp_ih : ((2 : ℝ) ^ k / N) * N ^ k * N = (2 : ℝ) ^ k * N ^ k := by
          field_simp [ne_of_gt hN_pos]
        calc
          N ^ (k + 1) - P * (N - (2 : ℝ) ^ k)
            = (N ^ k - P) * N + P * (2 : ℝ) ^ k := by rw [pow_succ]; ring
          _ ≤ (((2 : ℝ) ^ k / N) * N ^ k) * N + N ^ k * (2 : ℝ) ^ k :=
              add_le_add (mul_le_mul_of_nonneg_right ih' hN_pos.le)
                (mul_le_mul_of_nonneg_right hP_le (by positivity))
          _ = ((2 : ℝ) ^ (k + 1) / N) * N ^ (k + 1) := by
              rw [hsimp_ih, hsimp_rhs, pow_succ']
              ring
      · have hge : n ≤ k := Nat.not_lt.mp hkn
        have h2ge : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hratio : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ n :=
          (one_le_div (by positivity)).mpr h2ge
        have hnn : (0 : ℝ) ≤ ((∏ j ∈ Finset.range (k + 1), (2 ^ n - 2 ^ j) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        have hpow_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (k + 1) := by positivity
        calc
          ((2 : ℝ) ^ n) ^ (k + 1) - ((∏ j ∈ Finset.range (k + 1), (2 ^ n - 2 ^ j) : ℕ) : ℝ)
            ≤ 1 * ((2 : ℝ) ^ n) ^ (k + 1) := by linarith only [hnn]
          _ ≤ ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hratio hpow_nn

/-- Greedy extraction of an ordered linearly independent `t`-tuple inside any subset `W` of
cardinality `2 ^ t ≤ W.card`. -/
theorem exists_indepTuple_in_finset {n : ℕ} (W : Finset (BoolCube n)) :
    ∀ t : ℕ, 2 ^ t ≤ W.card →
      ∃ ws ∈ indepCubeTuples n t, ∀ i : Fin t, ws i ∈ W
  | 0, _ => by
      refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
      rw [mem_indepCubeTuples_iff_injective]
      intro u₁ u₂ _
      funext j
      exact Fin.elim0 j
  | t + 1, hcard => by
      have hprev : 2 ^ t ≤ W.card :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)) hcard
      obtain ⟨ws, hws_ind, hws_W⟩ := exists_indepTuple_in_finset W t hprev
      have hsp_card : (tupleSpanFinset ws).card = 2 ^ t := (Finset.mem_filter.mp hws_ind).2
      have hlt : (tupleSpanFinset ws).card < W.card := by
        rw [hsp_card]
        have : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self t)
        omega
      have hne : (W \ tupleSpanFinset ws).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter W (tupleSpanFinset ws)
        have hinter : (W ∩ tupleSpanFinset ws).card ≤ (tupleSpanFinset ws).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨w_new, hw_mem⟩ := hne
      obtain ⟨hw_W, hw_not⟩ := Finset.mem_sdiff.mp hw_mem
      refine ⟨Fin.snoc ws w_new,
        (mem_indepCubeTuples_snoc_iff ws w_new).mpr ⟨hws_ind, hw_not⟩, ?_⟩
      intro i
      refine Fin.lastCases (by simpa using hw_W) (fun j => by simpa using hws_W j) i

/-- Exact cardinality of `{zs ∈ indepCubeTuples n k | ∀ i : Fin t, ws i ∈ tupleSpanFinset zs}`
for any fixed `ws ∈ indepCubeTuples n t` (`t ≤ k ≤ n`), proved by double counting basis pairs
`(ext, zs)` without `GL(n, 𝔽₂)` group actions. -/
theorem card_indepCubeTuples_containing_subtuple {n k t : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n)
    {ws : Fin t → BoolCube n} (hws : ws ∈ indepCubeTuples n t) :
    ((indepCubeTuples n k).filter (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)).card =
      (∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) * (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j)) := by
  let Target := (indepCubeTuples n k).filter (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)
  let ExtAll := (indepCubeTuples n k).filter
    (fun ext => (∀ i : Fin t, ext (Fin.castLE htk i) = ws i) ∧
      (∀ j : Fin k, ext j ∈ (Finset.univ : Finset (BoolCube n))))
  have hExtAll_card : ExtAll.card = ∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j) := by
    have hm := card_indepExtensions_in_subspace
      (V := Finset.univ) ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _⟩
      hws (fun _ => Finset.mem_univ _) k htk
    have huc : (Finset.univ : Finset (BoolCube n)).card = 2 ^ n := by simp
    simpa [ExtAll, huc] using hm
  -- Notice `tupleSpanFinset ext = tupleSpanFinset zs` for `ext, zs ∈ indepCubeTuples n k`
  -- iff `∀ j, zs j ∈ tupleSpanFinset ext` (and symmetrically `∀ j, ext j ∈ tupleSpanFinset zs`):
  have hspan_eq_iff : ∀ {a b : Fin k → BoolCube n},
      a ∈ indepCubeTuples n k → b ∈ indepCubeTuples n k →
      (tupleSpanFinset a = tupleSpanFinset b ↔ ∀ j : Fin k, b j ∈ tupleSpanFinset a) := by
    intro a b ha hb
    constructor
    · intro hEq j
      rw [hEq]
      exact mem_tupleSpanFinset_self b j
    · intro hmem
      have hsub : tupleSpanFinset b ⊆ tupleSpanFinset a :=
        tupleSpanFinset_subset_of_mem (isXorSubspace_tupleSpanFinset a) hmem
      have hca : (tupleSpanFinset a).card = 2 ^ k := (Finset.mem_filter.mp ha).2
      have hcb : (tupleSpanFinset b).card = 2 ^ k := (Finset.mem_filter.mp hb).2
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Double count `Pairs := {(ext, zs) ∈ ExtAll ×ˢ Target | tupleSpanFinset ext = tupleSpanFinset zs}`:
  let Pairs := (ExtAll ×ˢ Target).filter
    (fun p => tupleSpanFinset p.1 = tupleSpanFinset p.2)
  have hcount_left :
      Pairs.card = (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j)) *
        (∏ j ∈ Finset.range k, (2 ^ k - 2 ^ j)) := by
    have hbi : Pairs = ExtAll.biUnion (fun ext =>
        ((indepCubeTuples n k).filter
          (fun zs => (∀ i : Fin 0, zs (Fin.castLE (Nat.zero_le k) i) = (Fin.elim0 : Fin 0 → BoolCube n) i) ∧
            (∀ j : Fin k, zs j ∈ tupleSpanFinset ext))).image (fun zs => (ext, zs))) := by
      ext p
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hext, hzs⟩, hEq⟩
        have hext_ind := (Finset.mem_filter.mp hext).1
        have hzs_ind := (Finset.mem_filter.mp hzs).1
        refine ⟨p.1, hext, Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr
          ⟨hzs_ind, fun i => Fin.elim0 i, (hspan_eq_iff hext_ind hzs_ind).mp hEq⟩, Prod.eta p⟩⟩
      · rintro ⟨ext, hext, hp_img⟩
        obtain ⟨zs, hzs, rfl⟩ := Finset.mem_image.mp hp_img
        obtain ⟨hext_ind, hext_pre, _⟩ := Finset.mem_filter.mp hext
        obtain ⟨hzs_ind, _, hzs_mem⟩ := Finset.mem_filter.mp hzs
        have hEq := (hspan_eq_iff hext_ind hzs_ind).mpr hzs_mem
        refine ⟨⟨hext, Finset.mem_filter.mpr ⟨hzs_ind, ?_⟩⟩, hEq⟩
        intro i
        rw [← hEq, ← hext_pre i]
        exact mem_tupleSpanFinset_self ext (Fin.castLE htk i)
    rw [hbi, Finset.card_biUnion]
    · have hfib : ∀ ext ∈ ExtAll,
          (((indepCubeTuples n k).filter
            (fun zs => (∀ i : Fin 0, zs (Fin.castLE (Nat.zero_le k) i) = (Fin.elim0 : Fin 0 → BoolCube n) i) ∧
              (∀ j : Fin k, zs j ∈ tupleSpanFinset ext))).image (fun zs => (ext, zs))).card =
            ∏ j ∈ Finset.range k, (2 ^ k - 2 ^ j) := by
        intro ext hext
        have hext_ind := (Finset.mem_filter.mp hext).1
        have hVcard : (tupleSpanFinset ext).card = 2 ^ k := (Finset.mem_filter.mp hext_ind).2
        have hinj_p : Function.Injective (fun zs : Fin k → BoolCube n => (ext, zs)) :=
          fun _ _ h => congrArg Prod.snd h
        rw [Finset.card_image_of_injective _ hinj_p]
        have hws0 : (Fin.elim0 : Fin 0 → BoolCube n) ∈ indepCubeTuples n 0 := by
          rw [mem_indepCubeTuples_iff_injective]
          intro u₁ u₂ _; funext j; exact Fin.elim0 j
        have hm := card_indepExtensions_in_subspace (isXorSubspace_tupleSpanFinset ext)
          hws0 (fun i => Fin.elim0 i) k (Nat.zero_le k)
        rw [hm, hVcard, Nat.Ico_zero_eq_range]
      rw [Finset.sum_congr rfl hfib]
      simp [hExtAll_card]
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, h₁⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h₂⟩ := Finset.mem_image.mp hp₂
      exact hne ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)
  have hcount_right :
      Pairs.card = Target.card * (∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j)) := by
    have hbi : Pairs = Target.biUnion (fun zs =>
        ((indepCubeTuples n k).filter
          (fun ext => (∀ i : Fin t, ext (Fin.castLE htk i) = ws i) ∧
            (∀ j : Fin k, ext j ∈ tupleSpanFinset zs))).image (fun ext => (ext, zs))) := by
      ext p
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hext, hzs⟩, hEq⟩
        obtain ⟨hext_ind, hext_pre, _⟩ := Finset.mem_filter.mp hext
        have hzs_ind := (Finset.mem_filter.mp hzs).1
        refine ⟨p.2, hzs, Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr
          ⟨hext_ind, hext_pre, (hspan_eq_iff hzs_ind hext_ind).mp hEq.symm⟩, Prod.eta p⟩⟩
      · rintro ⟨zs, hzs, hp_img⟩
        obtain ⟨ext, hext, rfl⟩ := Finset.mem_image.mp hp_img
        obtain ⟨hext_ind, hext_pre, hext_mem⟩ := Finset.mem_filter.mp hext
        have hzs_ind := (Finset.mem_filter.mp hzs).1
        have hEq := ((hspan_eq_iff hzs_ind hext_ind).mpr hext_mem).symm
        exact ⟨⟨Finset.mem_filter.mpr ⟨hext_ind, hext_pre, fun _ => Finset.mem_univ _⟩, hzs⟩, hEq⟩
    rw [hbi, Finset.card_biUnion]
    · have hfib : ∀ zs ∈ Target,
          (((indepCubeTuples n k).filter
            (fun ext => (∀ i : Fin t, ext (Fin.castLE htk i) = ws i) ∧
              (∀ j : Fin k, ext j ∈ tupleSpanFinset zs))).image (fun ext => (ext, zs))).card =
            ∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j) := by
        intro zs hzs
        obtain ⟨hzs_ind, hws_in⟩ := Finset.mem_filter.mp hzs
        have hVcard : (tupleSpanFinset zs).card = 2 ^ k := (Finset.mem_filter.mp hzs_ind).2
        have hinj_p : Function.Injective (fun ext : Fin k → BoolCube n => (ext, zs)) :=
          fun _ _ h => congrArg Prod.fst h
        rw [Finset.card_image_of_injective _ hinj_p]
        have hm := card_indepExtensions_in_subspace (isXorSubspace_tupleSpanFinset zs)
          hws hws_in k htk
        rw [hm, hVcard]
      rw [Finset.sum_congr rfl hfib]
      simp
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, h₁⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, h₂⟩ := Finset.mem_image.mp hp₂
      exact hne ((congrArg Prod.snd h₁).trans (congrArg Prod.snd h₂).symm)
  -- Cancel `∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j) > 0`:
  have htail_pos : 0 < ∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j) := by
    refine Finset.prod_pos ?_
    intro j hj
    have hjk : j < k := (Finset.mem_Ico.mp hj).2
    have : 2 ^ j < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hjk
    omega
  have hprod_split :
      ∏ j ∈ Finset.range k, (2 ^ k - 2 ^ j) =
        (∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) * (∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j)) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      Finset.prod_Ico_consecutive _ (Nat.zero_le t) htk]
  have _ := hkn
  have hmul_eq :
      Target.card * (∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j)) =
        ((∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) *
          (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j))) *
          (∏ j ∈ Finset.Ico t k, (2 ^ k - 2 ^ j)) := by
    rw [← hcount_right, hcount_left, hprod_split]
    ring
  exact Nat.eq_of_mul_eq_mul_right htail_pos hmul_eq

/-- **Alman Lemma 5 (Grassmannian Subspace Intersection Tail Bound)**:
for `2 * k ≤ n`, any `ys ∈ indepCubeTuples n k`, and any `t ≤ k`,
`(|{zs ∈ indepCubeTuples n k : 2 ^ t ≤ |span(ys) ∩ span(zs)|}| : ℝ) ≤
((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * |indepCubeTuples n k|`. -/
theorem grassmann_intersection_tail_le {n k t : ℕ}
    (htk : t ≤ k) (h2kn : 2 * k ≤ n)
    {ys : Fin k → BoolCube n} (hys : ys ∈ indepCubeTuples n k) :
    (((indepCubeTuples n k).filter
      (fun zs => 2 ^ t ≤ (tupleSpanFinset ys ∩ tupleSpanFinset zs).card)).card : ℝ) ≤
      ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * ((indepCubeTuples n k).card : ℝ) := by
  have hkn : k ≤ n := by omega
  let U := tupleSpanFinset ys
  have hU_card : U.card = 2 ^ k := (Finset.mem_filter.mp hys).2
  let SubTuples : Finset (Fin t → BoolCube n) :=
    (indepCubeTuples n t).filter (fun ws => ∀ i : Fin t, ws i ∈ U)
  -- Cover `{zs : 2 ^ t ≤ |U ∩ span(zs)|}` by `ws ∈ SubTuples`:
  have hcover :
      (indepCubeTuples n k).filter (fun zs => 2 ^ t ≤ (U ∩ tupleSpanFinset zs).card) ⊆
        SubTuples.biUnion (fun ws =>
          (indepCubeTuples n k).filter (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)) := by
    intro zs hzs
    obtain ⟨hzs_ind, hcard_inter⟩ := Finset.mem_filter.mp hzs
    obtain ⟨ws, hws_ind, hws_mem⟩ := exists_indepTuple_in_finset (U ∩ tupleSpanFinset zs) t hcard_inter
    refine Finset.mem_biUnion.mpr ⟨ws, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hws_ind, fun i => (Finset.mem_inter.mp (hws_mem i)).1⟩
    · exact Finset.mem_filter.mpr ⟨hzs_ind, fun i => (Finset.mem_inter.mp (hws_mem i)).2⟩
  -- Bound `SubTuples.card ≤ (2 ^ k) ^ t = 2 ^ (k * t)`:
  have hSub_card : SubTuples.card ≤ 2 ^ (k * t) := by
    let AllU : Finset (Fin t → BoolCube n) := Fintype.piFinset (fun _ : Fin t => U)
    have hsub : SubTuples ⊆ AllU := by
      intro ws hws
      exact Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hws).2
    calc
      SubTuples.card ≤ AllU.card := Finset.card_le_card hsub
      _ = ∏ _i : Fin t, U.card := Fintype.card_piFinset _
      _ = (2 ^ k) ^ t := by simp [hU_card]
      _ = 2 ^ (k * t) := (pow_mul 2 k t).symm
  -- For each `ws ∈ SubTuples`, `(2 ^ n) ^ t * card_ws ≤ (2 ^ k) ^ t * |indepCubeTuples n k|`:
  have hfiber_nat : ∀ ws ∈ SubTuples,
      ((indepCubeTuples n k).filter (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)).card *
        (2 ^ (n * t)) ≤
      (2 ^ (k * t)) * (indepCubeTuples n k).card := by
    intro ws hws
    have hws_ind := (Finset.mem_filter.mp hws).1
    rw [card_indepCubeTuples_containing_subtuple htk hkn hws_ind, card_indepCubeTuples]
    have hsplit :
        ∏ j ∈ Finset.range k, (2 ^ n - 2 ^ j) =
          (∏ j ∈ Finset.range t, (2 ^ n - 2 ^ j)) * (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j)) := by
      rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.prod_Ico_consecutive _ (Nat.zero_le t) htk]
    rw [hsplit]
    -- Key factor-wise bound: `(2 ^ k - 2 ^ j) * 2 ^ n ≤ 2 ^ k * (2 ^ n - 2 ^ j)`:
    have hprod_le :
        (∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) * (2 ^ n) ^ t ≤
          (2 ^ k) ^ t * (∏ j ∈ Finset.range t, (2 ^ n - 2 ^ j)) := by
      have h1 : (2 ^ n) ^ t = ∏ _j ∈ Finset.range t, 2 ^ n := by simp
      have h2 : (2 ^ k) ^ t = ∏ _j ∈ Finset.range t, 2 ^ k := by simp
      rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod ?_
      intro j hj
      have hjt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) htk
      have hjn : j < n := lt_of_lt_of_le hjt hkn
      have hpow_jk : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hjt.le
      have hpow_kn : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hkn
      have hpow_jn : 2 ^ j ≤ 2 ^ n := le_trans hpow_jk hpow_kn
      -- `(2^k - 2^j) * 2^n + 2^k * 2^j = 2^k * 2^n ≤ 2^k * (2^n - 2^j) + 2^j * 2^n`:
      zify [hpow_jk, hpow_jn]
      have hkn_z : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ n := by exact_mod_cast hpow_kn
      have hj_nn : (0 : ℤ) ≤ (2 : ℤ) ^ j := by positivity
      nlinarith only [hkn_z, hj_nn]
    rw [← pow_mul 2 n t, ← pow_mul 2 k t] at hprod_le
    calc
      ((∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) * (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j))) *
          2 ^ (n * t)
        = ((∏ j ∈ Finset.range t, (2 ^ k - 2 ^ j)) * 2 ^ (n * t)) *
            (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j)) := by ring
      _ ≤ (2 ^ (k * t) * (∏ j ∈ Finset.range t, (2 ^ n - 2 ^ j))) *
            (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j)) :=
          Nat.mul_le_mul_right _ hprod_le
      _ = 2 ^ (k * t) * ((∏ j ∈ Finset.range t, (2 ^ n - 2 ^ j)) *
            (∏ j ∈ Finset.Ico t k, (2 ^ n - 2 ^ j))) := by ring
  -- Sum over `ws ∈ SubTuples` and cancel `2 ^ (2 * k * t)` from `2 ^ (n * t)`:
  have htotal_nat :
      ((indepCubeTuples n k).filter (fun zs => 2 ^ t ≤ (U ∩ tupleSpanFinset zs).card)).card *
        2 ^ (n * t) ≤
      2 ^ (2 * k * t) * (indepCubeTuples n k).card := by
    calc
      ((indepCubeTuples n k).filter (fun zs => 2 ^ t ≤ (U ∩ tupleSpanFinset zs).card)).card *
          2 ^ (n * t)
        ≤ (SubTuples.biUnion (fun ws =>
            (indepCubeTuples n k).filter
              (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs))).card * 2 ^ (n * t) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
      _ ≤ (∑ ws ∈ SubTuples,
            ((indepCubeTuples n k).filter
              (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)).card) * 2 ^ (n * t) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ ws ∈ SubTuples,
            ((indepCubeTuples n k).filter
              (fun zs => ∀ i : Fin t, ws i ∈ tupleSpanFinset zs)).card * 2 ^ (n * t) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _ws ∈ SubTuples, 2 ^ (k * t) * (indepCubeTuples n k).card :=
          Finset.sum_le_sum hfiber_nat
      _ = SubTuples.card * (2 ^ (k * t) * (indepCubeTuples n k).card) := by simp
      _ ≤ 2 ^ (k * t) * (2 ^ (k * t) * (indepCubeTuples n k).card) :=
          Nat.mul_le_mul_right _ hSub_card
      _ = 2 ^ (2 * k * t) * (indepCubeTuples n k).card := by
          have : 2 * k * t = k * t + k * t := by ring
          rw [this, pow_add, mul_assoc]
  have hreal :
      (((indepCubeTuples n k).filter
        (fun zs => 2 ^ t ≤ (U ∩ tupleSpanFinset zs).card)).card : ℝ) * (2 : ℝ) ^ (n * t) ≤
      (2 : ℝ) ^ (2 * k * t) * ((indepCubeTuples n k).card : ℝ) := by
    exact_mod_cast htotal_nat
  have hexp_split : n * t = (n - 2 * k) * t + 2 * k * t := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h2kn]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n * t) := by positivity
  calc
    (((indepCubeTuples n k).filter
      (fun zs => 2 ^ t ≤ (U ∩ tupleSpanFinset zs).card)).card : ℝ)
      ≤ ((2 : ℝ) ^ (2 * k * t) * ((indepCubeTuples n k).card : ℝ)) / (2 : ℝ) ^ (n * t) :=
        (le_div_iff₀ h2pos).mpr hreal
    _ = ((1 / 2 : ℝ) ^ ((n - 2 * k) * t)) * ((indepCubeTuples n k).card : ℝ) := by
        rw [hexp_split, pow_add, one_div, inv_pow]
        field_simp

end BooleanFlatsAndGrassmannian

end TruthMines.ValiantMatrixRigidity
