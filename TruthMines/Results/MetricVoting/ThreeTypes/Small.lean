module

public import TruthMines.Results.MetricVoting.ThreeTypes.Favorites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two favorites, allowing a zero frequency or repeated orders -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {P : I → C → ℕ} {a : Vec} {L : ℝ} {X : I → C}
  {i j k : I}

theorem minima [Nonempty C] (P : I → C → ℕ) : ∃ X : I → C, ∀ v j, P v (X v) ≤ P v j := by
  have he (v : I) : ∃ i, ∀ j, P v i ≤ P v j := by
    obtain ⟨i,_,h⟩ := univ.exists_min_image (P v) univ_nonempty
    exact ⟨i,fun j => h j (mem_univ _)⟩
  exact Classical.axiomOfChoice he

private theorem quadratic {u s q : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s)
    (le : s ≤ q) (hl : 1/2 ≤ L) :
    2*u*s * (1-q) ≤ L*u := by
  linarith only [mul_le_mul_of_nonneg_left le (mul_nonneg hu hs),
    mul_nonneg hu (sq_nonneg (2*s-1)),mul_le_mul_of_nonneg_right hl hu]

theorem two (top : ∀ v j, P v (X v) ≤ P v j)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : 1/2 ≤ L)
    (tr : Three i j k) (h : X i = X j ∨ a i = 0) : ∃ p, Good P a L p := by
  let s := a i + a j
  let q (v : I) := 2*a v*(if v = k then a k else s)
  have sn : 0 ≤ s := add_nonneg (ha i) (ha j)
  have nn (v : I) : 0 ≤ q v := by
    refine mul_nonneg (mul_nonneg (by norm_num) (ha _)) ?_
    split <;> first | exact ha _ | exact sn
  have mass : 1 ≤ ∑ v, q v := by
    have H : s+a k = 1 := (tr.sum a).symm.trans hs
    rw [tr.sum]
    simp only [q,tr.ik,tr.jk,ite_false,ite_true]
    unfold s at *
    linarith only [sq_nonneg (a i+a j-a k),congrArg (fun t : ℝ => t^2) H]
  have at_j : s ≤ share X a j := by
    rcases h with he|he
    · unfold share
      rw [tr.sum]
      simpa [s,mark,he] using mul_nonneg (ha k) (mark_nonneg (X k = X j))
    simpa [s,he] using share_ge X ha j
  apply favorites top ha hs (by linarith) q nn mass
  intro v
  rcases tr.cases v with hv|hv|hv
  · rw [hv]
    simp only [q,tr.ik,ite_false]
    rcases h with he|he
    · have eq : share X a i = share X a j := by simp [share,he]
      exact quadratic (ha i) sn (at_j.trans_eq eq.symm) hl
    simp [he]
  · simpa only [hv,q,tr.jk,ite_false] using quadratic (ha j) sn at_j hl
  simpa only [hv,q,ite_true] using quadratic (ha k) (ha k) (share_ge X ha k) hl

end TruthMines.MetricVoting.ThreeTypes
