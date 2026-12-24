/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Adapted from cslib-community/cslib-frontier, revision
7c25159ebb6c524deab1ccb0128ec99b9b4c1baf.
Released under the Apache License 2.0; see TruthMines/Core/LICENSE-APACHE.
This port retains only the constructions needed for rational cyclic norm descent,
with imports, namespace, and compatibility changes for the current Core.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Module.PID

/-!
# Ordered Smith normal form over principal ideal domains

Full two-sided matrix equivalence with divisibility-ordered nonzero factors.
The native submodule Smith basis does not include an ordered factor sequence.
Used by Frobenius rational canonical descent.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.LinearAlgebra.MatrixNormalForm

open scoped Matrix

universe u

/-! ### Elementary unimodular matrix units over arbitrary `[CommRing R]` -/

section SquareUnits

variable {R : Type u} [CommRing R] {m : ℕ}

private def swapMat (i j : Fin m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c => if r = Equiv.swap i j c then 1 else 0

private theorem swapMat_mul_self (i j : Fin m) :
    swapMat (R := R) i j * swapMat (R := R) i j = 1 := by
  ext r c
  simp only [Matrix.mul_apply, swapMat, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hc
    exact (hc (Finset.mem_univ _)).elim

private def swapUnit (i j : Fin m) : (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨swapMat i j, swapMat i j, swapMat_mul_self i j, swapMat_mul_self i j⟩

private def shearMat (i j : Fin m) (q : R) : Matrix (Fin m) (Fin m) R :=
  1 + q • Matrix.single i j (1 : R)

private theorem shearMat_mul_neg {i j : Fin m} (hij : i ≠ j) (q : R) :
    shearMat i j q * shearMat i j (-q) = 1 := by
  have hsq : Matrix.single i j (1 : R) * Matrix.single i j (1 : R) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : j = k
    · subst hk
      have hne : ¬ (i = j ∧ j = b) := fun h => hij h.left
      simp [hne]
    · simp [hk]
  rw [shearMat, shearMat, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hsq]
  simp

private def shearUnit {i j : Fin m} (hij : i ≠ j) (q : R) : (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨shearMat i j q, shearMat i j (-q), shearMat_mul_neg hij q,
    by simpa only [neg_neg] using shearMat_mul_neg hij (-q)⟩

private def bezoutMat (i j : Fin m) (a b c d : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r s =>
    if r = i then (if s = i then a else if s = j then b else 0)
    else if r = j then (if s = i then c else if s = j then d else 0)
    else if r = s then 1 else 0

private theorem sum_ite_two_mul {i j : Fin m} (hij : i ≠ j) (a b : R) (f : Fin m → R) :
    ∑ k : Fin m, (if k = i then a else if k = j then b else 0) * f k = a * f i + b * f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [Finset.sum_eq_zero, add_zero]
  · simp [hij.symm]
  · intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).left
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).right).left
    simp [hki, hkj]

private theorem bezoutMat_mul_inv {i j : Fin m} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) :
    bezoutMat i j a b c d * bezoutMat i j d (-b) (-c) a = 1 := by
  ext r s
  simp only [Matrix.mul_apply, bezoutMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hri : r = i
  · subst hri
    simp only [↓reduceIte, sum_ite_two_mul hij a b]
    by_cases hsr : s = r
    · subst hsr
      simp only [↓reduceIte, hij.symm]
      linear_combination hdet
    · by_cases hsj : s = j
      · subst hsj
        simp only [hsr, ↓reduceIte, Ne.symm hsr]
        ring
      · simp [hsr, hsj, Ne.symm hsr, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      simp only [hri, ↓reduceIte, sum_ite_two_mul hij c d]
      by_cases hsi : s = i
      · subst hsi
        simp only [↓reduceIte, hij.symm]
        ring
      · by_cases hsr : s = r
        · subst hsr
          simp only [hsi, ↓reduceIte]
          linear_combination hdet
        · simp [hsi, hsr, Ne.symm hsr]
    · simp only [hri, hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [hri, hrj]
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro h
        exact (h (Finset.mem_univ _)).elim

private def bezoutUnit {i j : Fin m} (hij : i ≠ j) (a b c d : R) (hdet : a * d - b * c = 1) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  ⟨bezoutMat i j a b c d, bezoutMat i j d (-b) (-c) a,
    bezoutMat_mul_inv hij a b c d hdet,
    by
      have hdet' : d * a - (-b) * (-c) = 1 := by linear_combination hdet
      simpa only [neg_neg] using bezoutMat_mul_inv hij d (-b) (-c) a hdet'⟩

private def blockExtendMat (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

private theorem blockExtendMat_mul (M N : Matrix (Fin m) (Fin m) R) :
    blockExtendMat M * blockExtendMat N = blockExtendMat (M * N) := by
  ext i j
  simp only [Matrix.mul_apply, blockExtendMat, Matrix.of_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp
  · simp
  · simp

private theorem blockExtendMat_one :
    blockExtendMat (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  simp only [blockExtendMat, Matrix.of_apply, Matrix.one_apply]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp [(Fin.succ_ne_zero _).symm]
  · simp [Fin.succ_ne_zero]
  · simp [Fin.succ_inj]

private def blockExtendUnit (U : (Matrix (Fin m) (Fin m) R)ˣ) :
    (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ where
  val := blockExtendMat U.val
  inv := blockExtendMat U⁻¹.val
  val_inv := by rw [blockExtendMat_mul, Units.mul_inv, blockExtendMat_one]
  inv_val := by rw [blockExtendMat_mul, Units.inv_mul, blockExtendMat_one]

end SquareUnits

section RectangularUnits

variable {R : Type u} [CommRing R] {m n : ℕ}

private theorem swapUnit_mul_apply (i j : Fin m) (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    ((swapUnit (R := R) i j).val * A) r c = A (Equiv.swap i j r) c := by
  change (swapMat (R := R) i j * A) r c = A (Equiv.swap i j r) c
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Equiv.swap i j r)]
  · simp
  · intro b _ hb
    have hne : r ≠ Equiv.swap i j b := fun h => hb (by rw [h, Equiv.swap_apply_self])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem mul_swapUnit_apply (i j : Fin n) (A : Matrix (Fin m) (Fin n) R)
    (r : Fin m) (c : Fin n) :
    (A * (swapUnit (R := R) i j).val) r c = A r (Equiv.swap i j c) := by
  change (A * swapMat (R := R) i j) r c = A r (Equiv.swap i j c)
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Equiv.swap i j c)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem shearUnit_mul_apply {i j : Fin m} (hij : i ≠ j) (q : R)
    (A : Matrix (Fin m) (Fin n) R) (r : Fin m) (c : Fin n) :
    ((shearUnit hij q).val * A) r c = if r = i then A i c + q * A j c else A r c := by
  change (((1 : Matrix (Fin m) (Fin m) R) + q • Matrix.single i j (1 : R)) * A) r c = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hri : r = i
  · subst hri
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hri]
    · intro k _
      have hne : ¬ (i = r ∧ j = k) := fun h => hri h.left.symm
      simp [hne]

private theorem bezoutUnit_mul_apply_left {i j : Fin m} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin n) R) (s : Fin n) :
    ((bezoutUnit hij a b c d hdet).val * A) i s = a * A i s + b * A j s := by
  change (bezoutMat i j a b c d * A) i s = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte, sum_ite_two_mul hij a b]

private theorem mul_bezoutUnit_transpose_apply {i j : Fin n} (hij : i ≠ j) (a b c d : R)
    (hdet : a * d - b * c = 1) (A : Matrix (Fin m) (Fin n) R) (r : Fin m) :
    (A * (bezoutUnit hij a c b d (by linear_combination hdet)).val) r i =
      a * A r i + b * A r j := by
  change (A * bezoutMat i j a c b d) r i = _
  simp only [bezoutMat, Matrix.mul_apply, Matrix.of_apply, ↓reduceIte]
  have hsum :
      (∑ k : Fin n, A r k *
          (if k = i then a else if k = j then b else if k = i then 1 else 0)) =
        ∑ k : Fin n, (if k = i then a else if k = j then b else 0) * A r k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k = i
    · simp [h1, mul_comm]
    · by_cases h2 : k = j
      · simp [h2, mul_comm]
      · simp [h1, h2]
  rw [hsum, sum_ite_two_mul hij a b]

private theorem blockExtendUnit_mul_apply (U : (Matrix (Fin m) (Fin m) R)ˣ)
    (A : Matrix (Fin (m + 1)) (Fin n) R) :
    (∀ j : Fin n, ((blockExtendUnit U).val * A) 0 j = A 0 j) ∧
    (∀ (i : Fin m) (j : Fin n),
      ((blockExtendUnit U).val * A) i.succ j =
        (U.val * Matrix.of (fun (a : Fin m) (b : Fin n) => A a.succ b)) i j) := by
  constructor
  · intro j
    change (blockExtendMat U.val * A) 0 j = A 0 j
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j
    change (blockExtendMat U.val * A) i.succ j = _
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem mul_blockExtendUnit_apply (V : (Matrix (Fin n) (Fin n) R)ˣ)
    (A : Matrix (Fin m) (Fin (n + 1)) R) :
    (∀ i : Fin m, (A * (blockExtendUnit V).val) i 0 = A i 0) ∧
    (∀ (i : Fin m) (j : Fin n),
      (A * (blockExtendUnit V).val) i j.succ =
        (Matrix.of (fun (a : Fin m) (b : Fin n) => A a b.succ) * V.val) i j) := by
  constructor
  · intro i
    change (A * blockExtendMat V.val) i 0 = A i 0
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j
    change (A * blockExtendMat V.val) i j.succ = _
    simp [blockExtendMat, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem clear_col0_below (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R)
    (hdvd : ∀ i : Fin m, A 0 0 ∣ A i.succ 0) :
    ∃ U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ,
      (∀ j : Fin (n + 1), (U.val * A) 0 j = A 0 j) ∧
      ∀ i : Fin m, (U.val * A) i.succ 0 = 0 := by
  choose q hq using hdvd
  let mkL (c : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of fun r s =>
      Fin.cases (Fin.cases 1 (fun _ => 0) s)
        (fun r' => Fin.cases (c r') (fun s' => if r' = s' then 1 else 0) s) r
  have hmul : ∀ c d : Fin m → R, mkL c * mkL d = mkL (c + d) := by
    intro c d
    ext r s
    simp only [Matrix.mul_apply, mkL, Matrix.of_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s <;> simp
  have hzero : mkL (0 : Fin m → R) = 1 := by
    ext r s
    simp only [mkL, Matrix.of_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun s' => ?_) s
    · simp
    · simp [(Fin.succ_ne_zero _).symm]
    · simp [Fin.succ_ne_zero]
    · simp [Fin.succ_inj]
  let U : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ :=
    ⟨mkL (-q), mkL q,
      by rw [hmul, neg_add_cancel, hzero],
      by rw [hmul, add_neg_cancel, hzero]⟩
  refine ⟨U, ?_, ?_⟩
  · intro j
    change (mkL (-q) * A) 0 j = A 0 j
    simp [mkL, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i
    change (mkL (-q) * A) i.succ 0 = 0
    have hmul' : (mkL (-q) * A) i.succ 0 = -q i * A 0 0 + A i.succ 0 := by
      simp [mkL, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hmul', hq i]
    ring

end RectangularUnits

section SmithNormalForm

/-- Rectangular Smith diagonal matrix of shape `m × n`, rank `r`, and diagonal `d : Fin r → R`. -/
def smithDiagMatrix {R : Type u} [Zero R] (m n r : ℕ) (d : Fin r → R) :
    Matrix (Fin m) (Fin n) R :=
  fun i j => if h : i.val = j.val ∧ i.val < r then d ⟨i.val, h.right⟩ else 0

/-- Valid Smith invariant-factor sequence (`r ≤ min m n`, nonzero, `d_0 ∣ ⋯ ∣ d_{r-1}`). -/
structure IsSmithFactorSeq {R : Type u} [CommRing R] (m n r : ℕ) (d : Fin r → R) : Prop where
  /-- The rank does not exceed either matrix dimension. -/
  rank_le : r ≤ min m n
  /-- Every diagonal Smith factor is nonzero. -/
  ne_zero : ∀ i : Fin r, d i ≠ 0
  /-- Each Smith factor divides all subsequent factors. -/
  dvd_of_le : ∀ (i j : Fin r), i ≤ j → d i ∣ d j

/-- Unimodular two-sided `GL` equivalence over `R`. -/
def IsUnimodularEquiv {R : Type u} [CommRing R] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ (U : (Matrix (Fin m) (Fin m) R)ˣ) (V : (Matrix (Fin n) (Fin n) R)ˣ),
    U.val * A * V.val = B

variable {R : Type u} [CommRing R]

private theorem isUnimodularEquiv_refl {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    IsUnimodularEquiv A A :=
  ⟨1, 1, by simp⟩

private theorem isUnimodularEquiv_trans {m n : ℕ} {A B C : Matrix (Fin m) (Fin n) R}
    (h₁ : IsUnimodularEquiv A B) (h₂ : IsUnimodularEquiv B C) :
    IsUnimodularEquiv A C := by
  rcases h₁ with ⟨U₁, V₁, h₁⟩
  rcases h₂ with ⟨U₂, V₂, h₂⟩
  refine ⟨U₂ * U₁, V₁ * V₂, ?_⟩
  simp only [Units.val_mul]
  calc U₂.val * U₁.val * A * (V₁.val * V₂.val)
      = U₂.val * (U₁.val * A * V₁.val) * V₂.val := by simp only [Matrix.mul_assoc]
    _ = U₂.val * B * V₂.val := by rw [h₁]
    _ = C := h₂

section PID

variable [IsDomain R] [IsPrincipalIdealRing R]

private theorem pid_bezout_pair {a b : R} (ha : a ≠ 0) :
    ∃ (g u v a' b' : R), g ≠ 0 ∧ u * a + v * b = g ∧ a = a' * g ∧ b = b' * g ∧
      u * a' + v * b' = 1 ∧ Ideal.span {a} ≤ Ideal.span {g} ∧ g ∣ b := by
  let I : Ideal R := Ideal.span ({a, b} : Set R)
  let g : R := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  have haI : a ∈ Ideal.span {g} := by
    rw [← hI]
    exact Ideal.subset_span (Set.mem_insert a _)
  have hbI : b ∈ Ideal.span {g} := by
    rw [← hI]
    exact Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hg_dvd_a : g ∣ a := Ideal.mem_span_singleton.mp haI
  have hg_dvd_b : g ∣ b := Ideal.mem_span_singleton.mp hbI
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_dvd_iff] at hg_dvd_a
    exact ha hg_dvd_a
  rcases hg_dvd_a with ⟨a', ha'⟩
  rcases hg_dvd_b with ⟨b', hb'⟩
  have hgI : g ∈ Ideal.span ({a, b} : Set R) := by
    change g ∈ I
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton g)
  rw [Ideal.mem_span_pair] at hgI
  rcases hgI with ⟨u, v, huv⟩
  have hdet : u * a' + v * b' = 1 := by
    apply mul_right_cancel₀ hg_ne
    calc (u * a' + v * b') * g = u * (g * a') + v * (g * b') := by ring
      _ = u * a + v * b := by rw [← ha', ← hb']
      _ = g := huv
      _ = 1 * g := (one_mul g).symm
  refine ⟨g, u, v, a', b', hg_ne, huv, by rw [ha', mul_comm], by rw [hb', mul_comm], hdet,
    Ideal.span_singleton_le_span_singleton.mpr ⟨a', ha'⟩, ⟨b', hb'⟩⟩

/-- Given a nonzero `(m' + 1) × (n' + 1)` matrix `A` over a PID, produces a unimodularly equivalent
matrix `S₂` with nonzero top-left entry `S₂ 0 0` that clears the rest of row `0` and column `0`
and divides every entry of the lower-right `m' × n'` block. -/
private theorem smith_isolate_top_left {m' n' : ℕ}
    (A : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R) (hA0 : A ≠ 0) :
    ∃ S₂ : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R,
      IsUnimodularEquiv A S₂ ∧
      S₂ 0 0 ≠ 0 ∧
      (∀ i : Fin m', S₂ i.succ 0 = 0) ∧
      (∀ j : Fin n', S₂ 0 j.succ = 0) ∧
      ∀ (i : Fin m') (j : Fin n'), S₂ 0 0 ∣ S₂ i.succ j.succ := by
  classical
  -- Step 1: Choose a unimodularly equivalent matrix achieving a maximal principal entry ideal.
  have hnz : ∃ (i : Fin (m' + 1)) (j : Fin (n' + 1)), A i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA0 (Matrix.ext hall)
  let ℐ : Set (Ideal R) := {I | ∃ (T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R)
      (i : Fin (m' + 1)) (j : Fin (n' + 1)),
    IsUnimodularEquiv A T ∧ T i j ≠ 0 ∧ I = Ideal.span {T i j}}
  have hℐ_ne : ℐ.Nonempty := by
    rcases hnz with ⟨i, j, hij⟩
    exact ⟨Ideal.span {A i j}, A, i, j, isUnimodularEquiv_refl A, hij, rfl⟩
  rcases set_has_maximal_iff_noetherian.mpr inferInstance ℐ hℐ_ne with
    ⟨I₀, ⟨T₀, i₀, j₀, hAT₀, hT₀nz, rfl⟩, hI₀max⟩
  let S := (swapUnit (R := R) 0 i₀).val * T₀ * (swapUnit (R := R) 0 j₀).val
  have hAS : IsUnimodularEquiv A S :=
    isUnimodularEquiv_trans hAT₀ ⟨swapUnit 0 i₀, swapUnit 0 j₀, rfl⟩
  have hS00_eq : S 0 0 = T₀ i₀ j₀ := by
    dsimp only [S]
    rw [mul_swapUnit_apply (R := R), swapUnit_mul_apply (R := R), Equiv.swap_apply_left,
      Equiv.swap_apply_left]
  have hS00_nz : S 0 0 ≠ 0 := by
    rw [hS00_eq]
    exact hT₀nz
  have hSmax : ∀ {T : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R}
      (i : Fin (m' + 1)) (j : Fin (n' + 1)),
      IsUnimodularEquiv A T → T i j ≠ 0 →
      Ideal.span {S 0 0} ≤ Ideal.span {T i j} →
      Ideal.span {S 0 0} = Ideal.span {T i j} := by
    intro T i j hAT hTnz hle
    rw [hS00_eq] at hle ⊢
    by_contra hne
    exact hI₀max (Ideal.span {T i j}) ⟨T, i, j, hAT, hTnz, rfl⟩ (lt_of_le_of_ne hle hne)
  -- Step 2: Maximality via `SL_2(R)` Bézout rotations gives divisibility across column `0` and
  -- clears column `0` below `(0, 0)`.
  have hrow_dvd : ∀ i : Fin (m' + 1), S 0 0 ∣ S i 0 := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact dvd_refl _
    · rcases pid_bezout_pair (a := S 0 0) (b := S i 0) hS00_nz with
        ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
      have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
      let B := bezoutUnit (R := R) (Ne.symm hi) u v (-b') a' hdet'
      let T := B.val * S
      have hAT : IsUnimodularEquiv A T :=
        isUnimodularEquiv_trans hAS ⟨B, 1, by simp [T]⟩
      have hT00 : T 0 0 = g := by
        simp only [T, B, bezoutUnit_mul_apply_left]
        exact hlin
      have heq := hSmax 0 0 hAT (hT00.symm ▸ hgnz) (hT00.symm ▸ hle)
      rw [hT00] at heq
      exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)) hgdvd
  rcases clear_col0_below S (fun i => hrow_dvd i.succ) with ⟨U₁, hS₁row0_eq, hS₁col0⟩
  let S₁ := U₁.val * S
  have hS₁00 : S₁ 0 0 = S 0 0 := hS₁row0_eq 0
  have hAS₁ : IsUnimodularEquiv A S₁ :=
    isUnimodularEquiv_trans hAS ⟨U₁, 1, by simp [S₁]⟩
  -- Step 3: Symmetrically, any equivalent matrix sharing `(0, 0) = S 0 0` has `S 0 0` dividing
  -- its entire first row; use this to clear row `0` and check divisibility of the submatrix.
  have hcol_dvd_of_equiv : ∀ {M : Matrix (Fin (m' + 1)) (Fin (n' + 1)) R},
      IsUnimodularEquiv A M → M 0 0 = S 0 0 →
      ∀ j : Fin (n' + 1), S 0 0 ∣ M 0 j := by
    intro M hAM hM00 j
    by_cases hj : j = 0
    · subst hj
      rw [hM00]
    · rcases pid_bezout_pair (a := S 0 0) (b := M 0 j) hS00_nz with
        ⟨g, u, v, a', b', hgnz, hlin, _, _, hdet, hle, hgdvd⟩
      have hdet' : u * a' - v * (-b') = 1 := by linear_combination hdet
      let V := bezoutUnit (R := R) (Ne.symm hj) u (-b') v a' (by linear_combination hdet')
      let T := M * V.val
      have hAT : IsUnimodularEquiv A T :=
        isUnimodularEquiv_trans hAM ⟨1, V, by simp [T]⟩
      have hT00 : T 0 0 = g := by
        have hmul := mul_bezoutUnit_transpose_apply (R := R) (Ne.symm hj) u v (-b') a' hdet' M 0
        simpa only [T, V, hM00, hlin] using hmul
      have heq := hSmax 0 0 hAT (hT00.symm ▸ hgnz) (hT00.symm ▸ hle)
      rw [hT00] at heq
      exact dvd_trans (Ideal.span_singleton_le_span_singleton.mp (le_of_eq heq.symm)) hgdvd
  have hS₁row0_dvd : ∀ j : Fin (n' + 1), S 0 0 ∣ S₁ 0 j := hcol_dvd_of_equiv hAS₁ hS₁00
  rcases clear_col0_below S₁ᵀ (fun j => by
      change S₁ 0 0 ∣ S₁ 0 j.succ
      rw [hS₁00]
      exact hS₁row0_dvd j.succ) with ⟨U_row, hU_row0, hU_col0⟩
  let V₁ : (Matrix (Fin (n' + 1)) (Fin (n' + 1)) R)ˣ :=
    ⟨U_row.valᵀ, U_row⁻¹.valᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hSV_apply : ∀ i j, (S₁ * V₁.val) i j = (U_row.val * S₁ᵀ) j i := fun i j => by
    change (S₁ * U_row.valᵀ) i j = _
    rw [← Matrix.transpose_apply (U_row.val * S₁ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose]
  let S₂ := S₁ * V₁.val
  have hS₂00 : S₂ 0 0 = S 0 0 := (hSV_apply 0 0).trans ((hU_row0 0).trans hS₁00)
  have hS₂col0 : ∀ i : Fin m', S₂ i.succ 0 = 0 := fun i =>
    (hSV_apply i.succ 0).trans ((hU_row0 i.succ).trans (hS₁col0 i))
  have hS₂row0 : ∀ j : Fin n', S₂ 0 j.succ = 0 := fun j =>
    (hSV_apply 0 j.succ).trans (hU_col0 j)
  have hAS₂ : IsUnimodularEquiv A S₂ :=
    isUnimodularEquiv_trans hAS₁ ⟨1, V₁, by simp [S₂]⟩
  refine ⟨S₂, hAS₂, hS₂00.symm ▸ hS00_nz, hS₂col0, hS₂row0, ?_⟩
  intro i j
  rw [hS₂00]
  let Uadd := shearUnit (R := R) (Fin.succ_ne_zero i).symm 1
  let M := Uadd.val * S₂
  have hAM : IsUnimodularEquiv A M :=
    isUnimodularEquiv_trans hAS₂ ⟨Uadd, 1, by simp [M]⟩
  have hM00 : M 0 0 = S 0 0 := by
    simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte]
    rw [hS₂00, hS₂col0 i, mul_zero, add_zero]
  have hM0j : M 0 j.succ = S₂ i.succ j.succ := by
    simp only [M, Uadd, shearUnit_mul_apply, ↓reduceIte, one_mul]
    rw [hS₂row0 j, zero_add]
  rw [← hM0j]
  exact hcol_dvd_of_equiv hAM hM00 j.succ

/-- Smith normal form over arbitrary (not necessarily Euclidean) principal ideal domains, via
Noetherian ascending-chain stabilization and `SL_2(R)` Bézout rotations. -/
theorem smith_normal_form_pid {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ (r : ℕ) (d : Fin r → R),
      IsSmithFactorSeq m n r d ∧ IsUnimodularEquiv A (smithDiagMatrix m n r d) := by
  induction m generalizing n with
  | zero =>
    refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
      1, 1, ?_⟩
    ext i
    exact Fin.elim0 i
  | succ m' ih =>
    cases n with
    | zero =>
      refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        1, 1, ?_⟩
      ext _ j
      exact Fin.elim0 j
    | succ n' =>
      by_cases hA0 : A = 0
      · subst hA0
        refine ⟨0, Fin.elim0, ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
          1, 1, ?_⟩
        ext i j
        simp [smithDiagMatrix]
      · -- Isolate a maximal-ideal pivot at `(0, 0)` dividing the entire lower-right submatrix.
        rcases smith_isolate_top_left A hA0 with
          ⟨S₂, hAS₂, hS₂00_nz, hS₂col0, hS₂row0, hsub_dvd⟩
        let B : Matrix (Fin m') (Fin n') R := fun i j => S₂ i.succ j.succ
        rcases ih B with ⟨r', d', hd', ⟨Usub, Vsub, hUVB⟩⟩
        let d : Fin (r' + 1) → R := Fin.cases (S₂ 0 0) d'
        have hd_dvd_B : ∀ (i : Fin m') (j : Fin n'),
            S₂ 0 0 ∣ (Usub.val * B * Vsub.val) i j := by
          intro i j
          simp only [Matrix.mul_apply]
          refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
          refine Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (hsub_dvd l k) _
        have hS00_dvd_d' : ∀ k : Fin r', S₂ 0 0 ∣ d' k := by
          intro k
          have hk1 : k.val < m' := lt_of_lt_of_le k.isLt (le_trans hd'.rank_le (min_le_left _ _))
          have hk2 : k.val < n' := lt_of_lt_of_le k.isLt (le_trans hd'.rank_le (min_le_right _ _))
          have hentry := congrFun (congrFun hUVB ⟨k.val, hk1⟩) ⟨k.val, hk2⟩
          have hd_eq : smithDiagMatrix m' n' r' d' ⟨k.val, hk1⟩ ⟨k.val, hk2⟩ = d' k := by
            simp [smithDiagMatrix]
          rw [← hd_eq, ← hentry]
          exact hd_dvd_B ⟨k.val, hk1⟩ ⟨k.val, hk2⟩
        -- Assemble the `(r' + 1)`-rank Smith diagonal matrix via `blockExtendUnit`.
        refine ⟨r' + 1, d, ⟨?_, ?_, ?_⟩, ?_⟩
        · exact le_min
            (Nat.succ_le_succ (le_trans hd'.rank_le (min_le_left _ _)))
            (Nat.succ_le_succ (le_trans hd'.rank_le (min_le_right _ _)))
        · intro k
          exact Fin.cases hS₂00_nz hd'.ne_zero k
        · intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact dvd_refl _
            | succ j' => exact hS00_dvd_d' j'
          | succ i' =>
            induction j using Fin.cases with
            | zero => exact (Nat.not_lt_zero i'.val hij).elim
            | succ j' => exact hd'.dvd_of_le i' j' (Fin.succ_le_succ_iff.mp hij)
        · refine isUnimodularEquiv_trans hAS₂ ⟨blockExtendUnit Usub, blockExtendUnit Vsub, ?_⟩
          ext i j
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left 0,
                (blockExtendUnit_mul_apply Usub S₂).left 0]
              simp [smithDiagMatrix, d]
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right 0 j', Matrix.mul_apply]
              have hzero_row : ∀ k : Fin n', ((blockExtendUnit Usub).val * S₂) 0 k.succ = 0 :=
                fun k => by
                  rw [(blockExtendUnit_mul_apply Usub S₂).left k.succ]
                  exact hS₂row0 k
              simp [hzero_row, smithDiagMatrix]
          | succ i' =>
            induction j using Fin.cases with
            | zero =>
              rw [(mul_blockExtendUnit_apply Vsub _).left i'.succ,
                (blockExtendUnit_mul_apply Usub S₂).right i' 0]
              have hzero_col : ∀ k : Fin m', S₂ k.succ 0 = 0 := fun k => hS₂col0 k
              simp [Matrix.mul_apply, hzero_col, smithDiagMatrix]
            | succ j' =>
              rw [(mul_blockExtendUnit_apply Vsub _).right i'.succ j']
              have hmul : (Matrix.of (fun (a : Fin (m' + 1)) (b : Fin n') =>
                  ((blockExtendUnit Usub).val * S₂) a b.succ) *
                  Vsub.val) i'.succ j' = (Usub.val * B * Vsub.val) i' j' := by
                rw [Matrix.mul_apply, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Matrix.of_apply]
                rw [(blockExtendUnit_mul_apply Usub S₂).right i' k.succ]
                rfl
              rw [hmul, hUVB]
              simp only [smithDiagMatrix, Fin.val_succ, Nat.add_right_cancel_iff,
                Nat.add_lt_add_iff_right]
              by_cases h : i'.val = j'.val ∧ i'.val < r'
              · simp only [h]
                rfl
              · simp only [h]
                rfl

end PID

end SmithNormalForm

end TruthMines.Core.LinearAlgebra.MatrixNormalForm
