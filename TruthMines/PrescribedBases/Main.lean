module

public import TruthMines.PrescribedBases.Counting
public import TruthMines.PrescribedBases.Directions
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Green's Problem 33 for every sufficiently large modulus -/

@[expose] public section

open scoped Pointwise

namespace TruthMines.PrescribedBases

private lemma ratio {n a : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε)
    (hl : 2 * n ≤ a ^ 2) (hu : (a : ℝ) ^ 2 ≤ (2 + ε^2/2) * n) :
    |(a : ℝ) / Real.sqrt n - Real.sqrt 2| < ε := by
  let x := (a : ℝ) / Real.sqrt n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x ^ 2 = (a : ℝ) ^ 2 / n := by
    rw [show x = _ from rfl, div_pow, Real.sq_sqrt hn'.le]
  have hl' : 2 ≤ x ^ 2 := by rw [he, le_div_iff₀ hn']; exact_mod_cast hl
  have hu' : x ^ 2 ≤ 2 + ε^2/2 := by rwa [he, div_le_iff₀ hn']
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc : Real.sqrt 2 ≤ x := le_of_sq_le_sq (hs.le.trans hl') hx
  rw [abs_of_nonneg (sub_nonneg.mpr hc)]
  change x - Real.sqrt 2 < ε
  by_contra! h
  have hi : (ε + Real.sqrt 2) ^ 2 ≤ x ^ 2 := by gcongr; linarith
  nlinarith [mul_nonneg hε.le (Real.sqrt_nonneg 2), sq_pos_of_pos hε]

/-- The counting ratio in Green 33 holds for every sufficiently large modulus,
in particular for every sufficiently large prime. -/
theorem green_33_strong (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∃ A : Finset (ZMod n), A + A = Finset.univ ∧
      |(A.card : ℝ) / Real.sqrt n - Real.sqrt 2| < ε := by
  obtain ⟨N,hN⟩ := sharp_prescribed 2 le_rfl (ε^2/2) (by positivity)
  refine ⟨N+1, fun n hn => ?_⟩
  obtain ⟨A,hA,hsize⟩ := hN n (by omega)
  refine ⟨A, Finset.eq_univ_of_forall (fun x => ?_), ratio n.prop hε ?_ ?_⟩
  · obtain ⟨w, hw, he⟩ := hA x
    rw [Fin.sum_univ_two] at he
    exact Finset.mem_add.mpr ⟨_,hw 0,_,hw 1,he⟩
  · exact hA.lower
  · norm_num [Nat.factorial] at hsize
    exact hsize

end TruthMines.PrescribedBases
