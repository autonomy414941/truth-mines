module

public import TruthMines.Results.MahlerCount.Disk

/-!
# Discrete Parseval on a sampling circle
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def unity (N : ℕ) := Complex.exp (2*Real.pi*Complex.I/N)

variable {N : ℕ}

theorem primitive (hN : 0 < N) : IsPrimitiveRoot (unity N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

private theorem unity_cancel (hN : 0 < N) (j : ℕ) :
    unity N ^ j * conj (unity N ^ j) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
    (primitive hN).norm'_eq_one hN.ne', one_pow, one_pow, Complex.ofReal_one]

private theorem ortho (hN : 0 < N) {i j : ℕ} (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, (unity N ^ i * conj (unity N ^ j)) ^ k =
      if i = j then (N:ℂ) else 0 := by
  have hp := primitive hN
  split_ifs with h
  · rw [h, unity_cancel hN]
    simp
  have hne : unity N ^ i * conj (unity N ^ j) ≠ 1 := by
    intro he
    apply h
    apply hp.pow_inj hi hj
    calc
      _ = unity N ^ i * (unity N ^ j * conj (unity N ^ j)) := by rw [unity_cancel hN, mul_one]
      _ = (unity N ^ i * conj (unity N ^ j)) * unity N ^ j := by ring
      _ = _ := by rw [he, one_mul]
  rw [geom_sum_eq hne, mul_pow, ← map_pow, pow_right_comm _ i N, pow_right_comm _ j N,
    hp.pow_eq_one]
  simp

private theorem parseval_aux (hN : 0 < N) (a : ℕ → ℂ) {i : ℕ} (hi : i < N) :
    ∑ k ∈ range N, a i * (unity N ^ i)^k *
      conj (∑ j ∈ range N, a j * (unity N ^ j)^k) = N * (a i * conj (a i)) := by
  simp only [map_sum, map_mul, map_pow, mul_sum]
  rw [sum_comm]
  have h : ∀ j ∈ range N,
      ∑ k ∈ range N, a i * (unity N ^ i)^k * (conj (a j) * (conj (unity N) ^ j)^k) =
        if i = j then N * (a i * conj (a i)) else 0 := by
    intro j hj
    calc
      _ = (a i * conj (a j)) * ∑ k ∈ range N, (unity N ^ i * conj (unity N ^ j)) ^ k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [mul_pow, map_pow]
        ring
      _ = _ := by
        rw [ortho hN hi (mem_range.mp hj)]
        split_ifs with he
        · rw [he]; ring
        · ring
  rw [sum_congr rfl h]
  simp [hi]

theorem parseval (hN : 0 < N) (a : ℕ → ℂ) :
    ∑ k ∈ range N, ‖∑ j ∈ range N, a j * (unity N ^ j)^k‖^2 =
      (N:ℝ) * ∑ i ∈ range N, ‖a i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sq_norm,
    ← Complex.mul_conj]
  simp only [sum_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun i hi => parseval_aux hN a (mem_range.mp hi)

def node (N : ℕ) (r : ℝ) (j : ℕ) : ℂ := r * unity N ^ j

theorem node_norm (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    ‖node N r j‖ = r := by
  rw [node, norm_mul, norm_pow, (primitive hN).norm'_eq_one hN.ne',
    one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

def reading (N : ℕ) (r : ℝ) (u : Series) (j : ℕ) :=
  ∑ k ∈ range N, coeff k u * node N r j ^ k

theorem reading_bound {r E : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (u : Series)
    (h : ∀ j < N, ‖reading N r u j‖ ≤ E) :
    ∑ k ∈ range N, ‖coeff k u‖^2 * (r^k)^2 ≤ E^2 := by
  have he := parseval hN (fun k => coeff k u * (r:ℂ)^k)
  have he' : ∀ j, (∑ k ∈ range N, coeff k u * (r:ℂ)^k * (unity N ^ k)^j) =
      reading N r u j := by
    intro j
    apply sum_congr rfl
    intro k _
    rw [node, mul_pow, pow_right_comm _ j k, mul_assoc]
  simp only [he', norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr, mul_pow] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hN)
  rw [← he]
  simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul (range N)
    (fun j => ‖reading N r u j‖^2) (E^2)
      (fun j hj => by
        have h1 := h j (mem_range.mp hj)
        exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h1)).mpr h1)

end TruthMines.Results.MahlerCount
