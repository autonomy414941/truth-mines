module

public import TruthMines.Results.UniformSquarefree.Sparse

/-! # Counting also the exceptional inputs of the projection -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma bad_inputs {τ : Type} {p : Poly τ} {t : τ → ℕ} {H ε C : ℝ} {D : ℤ}
    {f : ℤ[X]} {N r : ℕ}
    (hc : ShortClassBound p t H ε C) (hD : Resultant (fibre p t) D) (hne : D ≠ 0)
    (hq : rat f ∣ rat (fibre p t)) (hr : 0 < r) (hN : 0 < N) (hH : 2 * (N : ℝ) ≤ H)
    (hH' : 1 ≤ H) (hε : 0 < ε) :
    (#(many f (r+1) N (f.content * D).natAbs) : ℝ) ≤
      (2*C + (p.natDegree + 1)) * window (r+1) N * H ^ ε := by
  let s := many f (r+1) N (f.content * D).natAbs
  let q := fibre p t
  have hn : q ≠ 0 := by
    intro he
    obtain ⟨a,b,hab⟩ := hD 0
    exact hne (by simpa [show fibre p t = 0 from he] using hab.symm)
  let a := s.filter (fun n : ℕ => 0 < n ∧ q.eval (n : ℤ) ≠ 0)
  let b := s.filter (fun n : ℕ => q.eval (n : ℤ) = 0)
  have ha := sparse hc hD hq hr hN hH a (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  have hb : #b ≤ p.natDegree :=
    (count_roots hn b (fun _ hi => (mem_filter.mp hi).2)).trans natDegree_map_le
  have hs : s ⊆ insert 0 (a ∪ b) := by
    intro n hi
    by_cases hn' : n = 0
    · simp [hn']
    by_cases he : q.eval (n : ℤ) = 0
    · exact mem_insert_of_mem (mem_union_right a (mem_filter.mpr ⟨hi,he⟩))
    exact mem_insert_of_mem (mem_union_left b (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero hn',he⟩))
  have hs' : #s ≤ #a + p.natDegree + 1 := by
    exact (card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left hb _)) _))
  have hsc : (#s : ℝ) ≤ #a + (p.natDegree : ℝ) + 1 := by exact_mod_cast hs'
  have hu := one_le_mul_of_one_le_of_one_le (window_ge hN (r+1)) (one_le_rpow hH' hε.le)
  change (#s : ℝ) ≤ _
  linarith [le_mul_of_one_le_right (show (0 : ℝ) ≤ p.natDegree + 1 by positivity) hu]

end UniformSquarefree
