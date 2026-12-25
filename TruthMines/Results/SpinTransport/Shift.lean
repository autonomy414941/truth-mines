module

public import TruthMines.Results.SpinTransport.Boundary

/-!
# Independent translations of the two factors

Shifting either coordinate of the ordered triangle costs only the Hilbert
norm of two strips. Each strip has an injective placement into the Pauli
words, even if some of the positions in the two coordinates coincide.
-/

open Matrix Finset
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport
open Axis

theorem swap_triangle {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → ℕ → A) :
    ∑ j ∈ range m, ∑ i ∈ range j, f i j =
      ∑ i ∈ range m, ∑ j ∈ Ico (i+1) m, f i j := by
  apply Finset.sum_comm'
  intro j i
  simp only [mem_range, mem_Ico]
  omega

theorem shift_prefix {A : Type*} [AddCommGroup A] (f : ℕ → A) (m u : ℕ) :
    (∑ i ∈ range m, f (i+u)) - ∑ i ∈ range m, f i =
    (∑ i ∈ range u, f (m+i)) - ∑ i ∈ range u, f i := by
  have he := sum_range_add f u m
  rw [Nat.add_comm u m, sum_range_add f m u] at he
  simp_rw [Nat.add_comm _ u]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (∑ i ∈ range u, f i),
    ← he, add_comm])

theorem shift_suffix {A : Type*} [AddCommGroup A] (f : ℕ → A) {m k : ℕ} (h : k ≤ m)
    (u : ℕ) :
    (∑ i ∈ Ico k m, f (i+u)) - ∑ i ∈ Ico k m, f i =
    (∑ i ∈ range u, f (m+i)) - ∑ i ∈ range u, f (k+i) := by
  rw [sum_Ico_eq_sub _ h, sum_Ico_eq_sub _ h, sub_sub_sub_comm,
    shift_prefix f, shift_prefix f]
  abel

def sheet (n p m u v : ℕ) :=
  ∑ j ∈ range m, ∑ i ∈ range j, spin n x (p+(i+u)+1) * spin n y (p+(j+v)+1)

variable {n p m l u v : ℕ}

private lemma strip {k : ℕ} (hk : k ≤ l) (f g : ℕ → ℕ → ℕ)
    (hs : ∀ i < m, ∀ j < k, f i j < n ∧ g i j < n)
    (hi : ∀ i j a b, f i j = f a b → g i j = g a b → i = a ∧ j = b) :
    size (∑ i ∈ range m, ∑ j ∈ range k, spin n x (f i j) * spin n y (g i j))
      ≤ Real.sqrt ((m:ℝ)*l) := by
  rw [← Finset.sum_product']
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_orth_unit _ _ (by intro a _; exact two_size ..) (by
    rintro ⟨i,j⟩ hij ⟨a,b⟩ _ hn
    simp only [mem_product, mem_range] at hij
    obtain ⟨hf,hg⟩ := hs i hij.1 j hij.2
    rw [pair_two x y (by decide) hf hg, ite_eq_right]
    rintro ⟨e₁,e₂⟩
    exact hn (Prod.ext (hi i j a b e₁ e₂).1 (hi i j a b e₁ e₂).2)),
    card_product, card_range, card_range, Nat.cast_mul, Real.sq_sqrt (by positivity)]
  gcongr

private lemma shift_x (hu : u ≤ l) (hv : v ≤ l) (h : p+m+l < n) :
    size (sheet n p m u v - sheet n p m 0 v) ≤ 2 * Real.sqrt ((m:ℝ)*l) := by
  let f (i j : ℕ) := spin n x (p+i+1) * spin n y (p+(j+v)+1)
  have he (j : ℕ) :
      (∑ i ∈ range j, f (i+u) j) - ∑ i ∈ range j, f i j =
      (∑ i ∈ range u, f (j+i) j) - ∑ i ∈ range u, f i j :=
    shift_prefix (fun i => f i j) j u
  unfold sheet
  simp only [Nat.add_zero]
  rw [← sum_sub_distrib, sum_congr rfl (fun j _ => he j), sum_sub_distrib, two_mul]
  apply (size_sub _ _).trans
  unfold f
  apply add_le_add
  · apply strip hu <;> intros <;> omega
  · apply strip hu <;> intros <;> omega

private lemma shift_y (hv : v ≤ l) (h : p+m+l < n) :
    size (sheet n p m 0 v - area n p m) ≤ 2 * Real.sqrt ((m:ℝ)*l) := by
  let f (i j : ℕ) := spin n x (p+i+1) * spin n y (p+j+1)
  have he (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ Ico (i+1) m, f i (j+v)) - ∑ j ∈ Ico (i+1) m, f i j =
      (∑ j ∈ range v, f i (m+j)) - ∑ j ∈ range v, f i (i+1+j) :=
    shift_suffix (f i) (mem_range.mp hi) v
  unfold sheet area block
  simp only [Nat.add_zero, sum_mul]
  rw [swap_triangle, swap_triangle (f := f), ← sum_sub_distrib,
    sum_congr rfl he, sum_sub_distrib, two_mul]
  apply (size_sub _ _).trans
  unfold f
  apply add_le_add
  · apply strip hv <;> intros <;> omega
  · apply strip hv <;> intros <;> omega

theorem sheet_error (hu : u ≤ l) (hv : v ≤ l) (h : p+m+l < n) :
    size (area n p m - sheet n p m u v) ≤ 4 * Real.sqrt ((m:ℝ)*l) := by
  rw [← size_neg, neg_sub, ← sub_add_sub_cancel _ (sheet n p m 0 v)]
  exact (size_add _ _).trans ((add_le_add (shift_x hu hv h) (shift_y hv h)).trans_eq (by ring))

end TruthMines.Results.SpinTransport
