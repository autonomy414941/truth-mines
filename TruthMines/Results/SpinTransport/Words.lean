module

public import TruthMines.Results.SpinTransport.Local

/-!
# Orthogonality of Pauli words

A missing site in a word forces a trace factor to vanish. For ordered pairs of
different colors we also need the diagonal and the reversed order.
-/

open Matrix Finset Complex
@[expose] public noncomputable section
namespace TruthMines.Results.SpinTransport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem size_orth_unit {α : Type*} (s : Finset α) (f : α → Op ι)
    (hu : ∀ i ∈ s, size (f i) = 1)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → pair (f i) (f j) = 0) :
    size (∑ i ∈ s, f i) ^ 2 = s.card := by
  rw [size_orthogonal _ _ ho]
  have he : (∑ i ∈ s, size (f i)^2) = ∑ _ ∈ s, (1:ℝ) :=
    sum_congr rfl fun i hi => by rw [hu i hi, one_pow]
  simpa using he

theorem size_avg {m : ℕ} (hm : 0 < m) (f : ℕ → Op ι) {c : ℝ}
    (h : ∀ i < m, size (f i) ≤ c) :
    size ((m:ℝ)⁻¹ • ∑ i ∈ range m, f i) ≤ c := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [size_smul, abs_of_pos (by positivity)]
  have he := size_sum_le (range m) f (fun i hi => h i (mem_range.mp hi))
  rw [card_range] at he
  exact (inv_mul_le_iff₀ hm').mpr he

variable {n i j k l : ℕ}

private lemma trace_mixed (a b : Axis) (h : a ≠ b) : (pauli a * pauli b).trace = 0 := by
  cases a <;> cases b <;> first | exact (h rfl).elim |
    simp [pauli, Core.LinearAlgebra.pauliMatrix_trace_mul]

theorem two_size (n : ℕ) (a b : Axis) (i j : ℕ) :
    size (spin n a i * spin n b j) = 1 := by
  rw [size_unit_left (spin_unit n a i), spin_size]

theorem pair_two (a b : Axis) (hab : a ≠ b) (hi : i < n) (hj : j < n) (k l : ℕ) :
    pair (spin n a i * spin n b j) (spin n a k * spin n b l) =
      if i = k ∧ j = l then 1 else 0 := by
  by_cases hik : i = k
  · subst k
    rw [pair_left, ← Matrix.mul_assoc, spin_unit, Matrix.one_mul]
    by_cases hjl : j = l
    · subst l
      rw [← size_sq, spin_size]
      simp
    · simp [hjl, spin_orth b hj hjl]
  · rw [ite_eq_right (by simp [hik])]
    unfold spin
    rw [word_mul, word_mul]
    apply word_orth hi
    unfold letter
    rw [ite_eq_left rfl, ite_eq_right hik, one_mul]
    split <;> split <;> simp only [conjTranspose_mul, pauli_adj,
      mul_one]
    · rw [trace_mul_cycle, pauli_sq, Matrix.one_mul, pauli_tr]
    · exact trace_mixed b a (Ne.symm hab)
    · exact trace_mixed a b hab
    · exact pauli_tr a

theorem three_size (n : ℕ) (a b c : Axis) (i j k : ℕ) :
    size (spin n a i * spin n b j * spin n c k) = 1 := by
  rw [Matrix.mul_assoc, size_unit_left (spin_unit n a i), two_size]

theorem pair_three_left (a b c : Axis) {u v w : ℕ}
    (hi : i < n) (hij : i < j) (hik : i < k) (hu : i < u) (hv : i < v) (hw : i < w) :
    pair (spin n a i * spin n b j * spin n c k) (spin n a u * spin n b v * spin n c w) = 0 := by
  unfold spin
  simp only [word_mul]
  apply word_orth hi
  simp [letter, hij.ne, hik.ne, hu.ne, hv.ne, hw.ne, pauli_adj, pauli_tr]

theorem pair_three_right (a b c : Axis) {u v w : ℕ}
    (hk : k < n) (hi : i < k) (hj : j < k) (hu : u < k) (hv : v < k) (hw : w < k) :
    pair (spin n a i * spin n b j * spin n c k) (spin n a u * spin n b v * spin n c w) = 0 := by
  unfold spin
  simp only [word_mul]
  apply word_orth hk
  simp [letter, hi.ne', hj.ne', hu.ne', hv.ne', hw.ne', pauli_adj, pauli_tr]

theorem pair_three_last (n : ℕ) (a b c : Axis) (i j k l : ℕ) :
    pair (spin n a i * spin n b j * spin n c k) (spin n a i * spin n b j * spin n c l) =
      pair (spin n c k) (spin n c l) := by
  simp only [Matrix.mul_assoc, pair_left (spin _ _ _), ← Matrix.mul_assoc (spin _ _ _)ᴴ,
    spin_unit, one_mul]

theorem pair_three_first (n : ℕ) (a b c : Axis) (i j k l : ℕ) :
    pair (spin n a i * spin n b j * spin n c k) (spin n a l * spin n b j * spin n c k) =
      pair (spin n a i) (spin n a l) := by
  rw [pair_right, Matrix.mul_assoc _ (spin n c k), spin_adj, spin_sq, mul_one,
    pair_right, Matrix.mul_assoc, spin_adj, spin_sq, mul_one]

end TruthMines.Results.SpinTransport
