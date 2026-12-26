module

public import TruthMines.Results.EFunctions.ZeroEstimate

/-!
# An optimal weighted family of tests

Cramer's rule transfers vanishing to the other tests with a fixed loss,
independent of the degree and the scale.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset PowerSeries

variable {I J L : Type} [Fintype I] [DecidableEq I] {f : L → Test I} {w : L → ℕ} {u : I → L}

structure Optimal (f : L → Test I) (w : L → ℕ) (u : I → L) : Prop where
  ne : testDet f unitFrame u ≠ 0
  max : ∀ v : I → L, testDet f unitFrame v ≠ 0 → ∑ i, w (v i) ≤ ∑ i, w (u i)

lemma exists_optimal [Fintype L] (w : L → ℕ) (h : ∃ v, testDet f unitFrame v ≠ 0) :
    ∃ u, Optimal f w u := by
  classical
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image (univ.filter fun v => testDet f unitFrame v ≠ 0)
    (fun v => ∑ i, w (v i)) (by simpa [Finset.Nonempty] using h)
  simp only [mem_filter, mem_univ, true_and] at hu hm
  exact ⟨u,hu,hm⟩

omit [Fintype I] [DecidableEq I] in
lemma weight_le [Fintype J] [DecidableEq J] [Fintype L] (w : L → ℕ)
    {b : J → I → Poly} {u : J → L} (h : testDet f b u ≠ 0) :
    ∑ j, w (u j) ≤ ∑ l, w l := by
  classical
  have hi : Function.Injective u := by
    intro i j e
    by_contra hn
    exact h (Matrix.det_zero_of_column_eq hn (by intro k; simp [testMat,e]))
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

private def weights (f : L → Test I) (u : I → L) (l : L) :=
  (testMat f unitFrame u).cramer (fun i => f l (unitFrame i))

private lemma cramer_expand (f : L → Test I) (u : I → L) (l : L) (x : I → Poly) :
    testDet f unitFrame u * f l x = ∑ i, f (u i) x * weights f u l i := by
  have h (j : I) : testDet f unitFrame u * f l (unitFrame j) =
      ∑ i, f (u i) (unitFrame j) * weights f u l i :=
    (congrFun (Matrix.mulVec_cramer (testMat f unitFrame u) (fun i => f l (unitFrame i))) j).symm
  rw [← combine_unit x, combine_apply, map_sum, mul_sum]
  simp only [map_sum, map_smul, mul_smul_comm, h, Finset.smul_sum, sum_mul, smul_mul_assoc]
  rw [sum_comm]

private lemma Optimal.swap (h : Optimal f w u) (i : I) (l : L) (hl : weights f u l i ≠ 0) :
    w l ≤ w (u i) := by
  have he : weights f u l i = testDet f unitFrame (Function.update u i l) := by
    rw [weights, Matrix.cramer_apply, testDet]
    congr 1
    ext j k : 1
    by_cases hk : k = i <;> simp [hk,testMat]
  rw [he] at hl
  have hm := h.max _ hl
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => w (u j)) (mem_univ i),
    Function.update_self] at hm
  have hsum : ∑ j ∈ univ.erase i, w (Function.update u i l j) = ∑ j ∈ univ.erase i, w (u j) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [hsum] at hm
  exact Nat.le_of_add_le_add_left hm

theorem Optimal.transfer (h : Optimal f w u) {s : ℕ} {x : I → Poly}
    (hx : ∀ i, X ^ (s*w (u i)) ∣ f (u i) x) :
    Vanishes f w s (ord (testDet f unitFrame u)) x := by
  intro l
  by_cases hz : f l x = 0
  · simp [hz]
  have hm : X ^ (s*w l) ∣ testDet f unitFrame u * f l x := by
    rw [cramer_expand]
    apply dvd_sum
    intro i _
    by_cases hw : weights f u l i = 0
    · simp [hw]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.mul_le_mul_left s (h.swap i l hw))).trans
      (hx i)) _
  rw [← le_ord (mul_ne_zero h.ne hz), ord_mul h.ne hz] at hm
  rw [← le_ord hz]
  omega

end TruthMines.EFunctions
