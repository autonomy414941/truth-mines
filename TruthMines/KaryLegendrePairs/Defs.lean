import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `k`-ary Legendre Pairs and Butson Hadamard Matrices

This module formalizes the definitions and elementary balance identities of `k`-ary Legendre pairs
and Butson Hadamard matrices following Kotsireas, Liu, and Winterhof, *"$k$-ary Legendre pairs"*
(`arXiv:2611.31067v1`, November 2026):

- `IsKary k A`: every entry of `A : ZMod ℓ → ℂ` is a `k`-th root of unity (`A j ^ k = 1`).
- `paf A s`: the periodic autocorrelation `∑ j : ZMod ℓ, A j * star (A (j + s))`.
- `IsKaryLegendrePair k A B`: both sequences are `k`-ary and `paf A s + paf B s = -2` for all
  `s ≠ 0`.
- `IsButsonHadamard m n H`: an `n × n` matrix with `m`-th root-of-unity entries satisfying
  `H * Hᴴ = n • 1`.
- `borderOddZ`, `borderOddW`, `borderEvenX`, `borderEvenY`: the bordering coordinates (7)–(8) of
  Theorem 5 in `arXiv:2611.31067v1`, together with identities (9)–(10) and Lemma 2
  (`seqSum A * star (seqSum A) + seqSum B * star (seqSum B) = 2`).
-/

set_option autoImplicit false

namespace TruthMines.KaryLegendrePairs

open scoped BigOperators Matrix ComplexConjugate

/-- Canonical primitive `m`-th root of unity `exp(2πi / m)` in `ℂ`. -/
noncomputable def primRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- A sequence `A : ZMod ℓ → ℂ` is `k`-ary if every entry satisfies `a ^ k = 1`. -/
def IsKary (k : ℕ) {ℓ : ℕ} (A : ZMod ℓ → ℂ) : Prop :=
  ∀ j : ZMod ℓ, A j ^ k = 1

/-- Periodic autocorrelation function `PAF(A, s) = ∑ j, A j * star (A (j + s))`. -/
def paf {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℂ :=
  ∑ j : ZMod ℓ, A j * star (A (j + s))

/-- Sequence sum `∑ j, A j`. -/
def seqSum {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) : ℂ :=
  ∑ j : ZMod ℓ, A j

/-- Two sequences `A, B : ZMod ℓ → ℂ` form a `k`-ary Legendre pair if both are `k`-ary and
`PAF(A, s) + PAF(B, s) = -2` for every nonzero lag `s`. -/
def IsKaryLegendrePair (k : ℕ) {ℓ : ℕ} [NeZero ℓ] (A B : ZMod ℓ → ℂ) : Prop :=
  IsKary k A ∧ IsKary k B ∧ ∀ s : ZMod ℓ, s ≠ 0 → paf A s + paf B s = -2

/-- A Butson Hadamard matrix `H(m, n)` is an `n × n` matrix with `m`-th root-of-unity entries
satisfying `H * Hᴴ = n • 1`. -/
def IsButsonHadamard (m n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, H i j ^ m = 1) ∧
    H * Hᴴ = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Border coordinate `z = (α - β - star α - star β) / 2` in equation (7) of Theorem 5 (I). -/
noncomputable def borderOddZ (α β : ℂ) : ℂ :=
  (α - β - star α - star β) / 2

/-- Border coordinate `w = star ζ * (β - α - star α - star β) / 2` in equation (7) of
Theorem 5 (I). -/
noncomputable def borderOddW (ζ α β : ℂ) : ℂ :=
  star ζ * (β - α - star α - star β) / 2

/-- Border coordinate `x = (α - β - star α - star β) / 2` in equation (8) of Theorem 5 (II). -/
noncomputable def borderEvenX (α β : ℂ) : ℂ :=
  (α - β - star α - star β) / 2

/-- Border coordinate `y = (β - α - star α - star β) / 2` in equation (8) of Theorem 5 (II). -/
noncomputable def borderEvenY (α β : ℂ) : ℂ :=
  (β - α - star α - star β) / 2

/-! ## Basic root-of-unity lemmas -/

lemma norm_eq_one_of_pow_eq_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) : ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ k = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · have : ‖z‖ ^ k < 1 ^ k := pow_lt_pow_left₀ hlt hnn hk.ne'
    simp [hpow] at this
  · exact heq
  · have : 1 ^ k < ‖z‖ ^ k := pow_lt_pow_left₀ hgt zero_le_one hk.ne'
    simp [hpow] at this

lemma mul_star_eq_one_of_pow_eq_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    z * star z = 1 := by
  have hn : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hk hz
  have h := Complex.mul_conj z
  simp only [Complex.star_def]
  rw [h, Complex.normSq_eq_norm_sq, hn]
  norm_num

lemma star_mul_eq_one_of_pow_eq_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    star z * z = 1 := by
  rw [mul_comm]
  exact mul_star_eq_one_of_pow_eq_one hk hz

lemma star_pow_eq_one {k : ℕ} {z : ℂ} (hz : z ^ k = 1) : star z ^ k = 1 := by
  rw [← star_pow, hz, star_one]

lemma primRoot_isPrimitiveRoot {m : ℕ} (hm : m ≠ 0) : IsPrimitiveRoot (primRoot m) m := by
  unfold primRoot
  simpa [mul_div_assoc] using Complex.isPrimitiveRoot_exp m hm

lemma primRoot_pow {m : ℕ} (hm : m ≠ 0) : primRoot m ^ m = 1 :=
  (primRoot_isPrimitiveRoot hm).pow_eq_one

lemma primRoot_mul_star {m : ℕ} (hm : 0 < m) : primRoot m * star (primRoot m) = 1 :=
  mul_star_eq_one_of_pow_eq_one hm (primRoot_pow hm.ne')

lemma pow_eq_one_iff_exists_primRoot_pow {m : ℕ} (hm : 0 < m) (z : ℂ) :
    z ^ m = 1 ↔ ∃ r : ℕ, r < m ∧ z = primRoot m ^ r := by
  have : NeZero m := ⟨hm.ne'⟩
  have hprim := primRoot_isPrimitiveRoot hm.ne'
  constructor
  · intro hz
    rcases hprim.eq_pow_of_pow_eq_one hz with ⟨r, hr, hzr⟩
    exact ⟨r, hr, hzr.symm⟩
  · rintro ⟨r, _, rfl⟩
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]

/-! ## Elementary PAF and sequence-sum properties -/

lemma paf_zero {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A : ZMod ℓ → ℂ} (hA : IsKary k A) :
    paf A 0 = (ℓ : ℂ) := by
  unfold paf
  have hterm : ∀ j : ZMod ℓ, A j * star (A (j + 0)) = 1 := fun j => by
    rw [add_zero]
    exact mul_star_eq_one_of_pow_eq_one hk (hA j)
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  simp [ZMod.card]

lemma paf_neg {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    paf A (-s) = star (paf A s) := by
  unfold paf
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-s)) _ _ ?_
  intro j
  change A j * star (A (j + -s)) = star (A (j + -s) * star (A (j + -s + s)))
  rw [star_mul, star_star, neg_add_cancel_right, mul_comm]

lemma paf_scale {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ℂ) (hu : u * star u = 1) (s : ZMod ℓ) :
    paf (fun j => u * A j) s = paf A s := by
  unfold paf
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul]
  calc
    u * A j * (star (A (j + s)) * star u)
        = (u * star u) * (A j * star (A (j + s))) := by ring
    _ = A j * star (A (j + s)) := by rw [hu, one_mul]

lemma seqSum_scale {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) (u : ℂ) :
    seqSum (fun j => u * A j) = u * seqSum A := by
  unfold seqSum
  rw [Finset.mul_sum]

lemma sum_paf {ℓ : ℕ} [NeZero ℓ] (A : ZMod ℓ → ℂ) :
    ∑ s : ZMod ℓ, paf A s = seqSum A * star (seqSum A) := by
  unfold paf seqSum
  rw [Finset.sum_comm, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft j) _ _ fun s => rfl

/-! ## Symmetries and Lemma 2 (balance identity) -/

lemma IsKary.scale {k ℓ : ℕ} {A : ZMod ℓ → ℂ} (hA : IsKary k A) {u : ℂ} (hu : u ^ k = 1) :
    IsKary k (fun j => u * A j) := by
  intro j
  rw [mul_pow, hu, hA j, one_mul]

lemma IsKaryLegendrePair.swap {k ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (h : IsKaryLegendrePair k A B) : IsKaryLegendrePair k B A :=
  ⟨h.2.1, h.1, fun s hs => by rw [add_comm]; exact h.2.2 s hs⟩

lemma IsKaryLegendrePair.scale {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k) {A B : ZMod ℓ → ℂ}
    (h : IsKaryLegendrePair k A B) {u v : ℂ} (hu : u ^ k = 1) (hv : v ^ k = 1) :
    IsKaryLegendrePair k (fun j => u * A j) (fun j => v * B j) := by
  refine ⟨h.1.scale hu, h.2.1.scale hv, fun s hs => ?_⟩
  rw [paf_scale A u (mul_star_eq_one_of_pow_eq_one hk hu),
      paf_scale B v (mul_star_eq_one_of_pow_eq_one hk hv)]
  exact h.2.2 s hs

/-- **Lemma 2** of Kotsireas–Liu–Winterhof (`arXiv:2611.31067v1`):
for any `k`-ary Legendre pair `(A, B)`, `|α|² + |β|² = 2`. -/
theorem IsKaryLegendrePair.sum_normSq_eq_two {k ℓ : ℕ} [NeZero ℓ] (hk : 0 < k)
    {A B : ZMod ℓ → ℂ} (h : IsKaryLegendrePair k A B) :
    seqSum A * star (seqSum A) + seqSum B * star (seqSum B) = 2 := by
  rw [← sum_paf A, ← sum_paf B, ← Finset.sum_add_distrib]
  have hsplit :
      ∑ s : ZMod ℓ, (paf A s + paf B s) =
        (paf A 0 + paf B 0) + ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A s + paf B s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod ℓ))]
  rw [hsplit, paf_zero hk h.1, paf_zero hk h.2.1]
  have herase :
      ∑ s ∈ Finset.univ.erase (0 : ZMod ℓ), (paf A s + paf B s) =
        ∑ _s ∈ Finset.univ.erase (0 : ZMod ℓ), (-2 : ℂ) := by
    refine Finset.sum_congr rfl fun s hs => h.2.2 s (Finset.mem_erase.mp hs).1
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod ℓ)),
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hpos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)
  rw [Nat.cast_sub hpos]
  push_cast
  ring

/-! ## Border coordinate algebraic identities (equations (9) and (10)) -/

lemma borderOdd_sub (ζ α β : ℂ) (hζ : star ζ * ζ = 1) :
    borderOddZ α β - borderOddW ζ α β * ζ = α - β := by
  unfold borderOddZ borderOddW
  calc
    (α - β - star α - star β) / 2 - star ζ * (β - α - star α - star β) / 2 * ζ
        = (α - β - star α - star β) / 2 - (star ζ * ζ) * (β - α - star α - star β) / 2 := by ring
    _ = (α - β - star α - star β) / 2 - 1 * (β - α - star α - star β) / 2 := by rw [hζ]
    _ = α - β := by ring

lemma borderOdd_add (ζ α β : ℂ) (hζ : star ζ * ζ = 1) :
    borderOddZ α β + borderOddW ζ α β * ζ = -star α - star β := by
  unfold borderOddZ borderOddW
  calc
    (α - β - star α - star β) / 2 + star ζ * (β - α - star α - star β) / 2 * ζ
        = (α - β - star α - star β) / 2 + (star ζ * ζ) * (β - α - star α - star β) / 2 := by ring
    _ = (α - β - star α - star β) / 2 + 1 * (β - α - star α - star β) / 2 := by rw [hζ]
    _ = -star α - star β := by ring

lemma borderOdd_normSq (ζ α β : ℂ) (hζ : star ζ * ζ = 1) :
    borderOddZ α β * star (borderOddZ α β) + borderOddW ζ α β * star (borderOddW ζ α β) =
      α * star α + β * star β := by
  unfold borderOddZ borderOddW
  rw [star_div₀, star_div₀, star_mul, star_sub, star_sub, star_sub,
      star_sub, star_sub, star_sub, star_star, star_star, star_star, star_ofNat]
  calc
    (α - β - star α - star β) / 2 * ((star α - star β - α - β) / 2) +
        star ζ * (β - α - star α - star β) / 2 * ((star β - star α - α - β) * ζ / 2)
        = (α - β - star α - star β) * (star α - star β - α - β) / 4 +
          (star ζ * ζ) * ((β - α - star α - star β) * (star β - star α - α - β)) / 4 := by ring
    _ = (α - β - star α - star β) * (star α - star β - α - β) / 4 +
          1 * ((β - α - star α - star β) * (star β - star α - α - β)) / 4 := by rw [hζ]
    _ = α * star α + β * star β := by ring

lemma borderEven_sub (α β : ℂ) : borderEvenX α β - borderEvenY α β = α - β := by
  unfold borderEvenX borderEvenY
  ring

lemma borderEven_add (α β : ℂ) : borderEvenX α β + borderEvenY α β = -star α - star β := by
  unfold borderEvenX borderEvenY
  ring

lemma borderEven_normSq (α β : ℂ) :
    borderEvenX α β * star (borderEvenX α β) + borderEvenY α β * star (borderEvenY α β) =
      α * star α + β * star β := by
  have h := borderOdd_normSq 1 α β (by simp)
  simpa [borderEvenX, borderEvenY, borderOddZ, borderOddW] using h

end TruthMines.KaryLegendrePairs
