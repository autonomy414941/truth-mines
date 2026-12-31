module

public import TruthMines.Results.MixedTensor.CompactMoments
import TruthMines.Results.MixedTensor.ExactFour
import TruthMines.Results.MixedTensor.ExactTripleCubic
import TruthMines.Results.MixedTensor.ExactTripleQuartic
import Mathlib.Tactic

/-! # Recovering a forbidden exact distribution from a limiting list of atoms -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor.CompactTrace

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace Finset

/-- Discarding the boundary cannot violate any one-sided pole bound,
including the upper bound on a possibly negative target trace. -/
theorem interior_le_sum {k : MixedKind} {e : Flags k.arity} {A : Type} [Fintype A]
    (P : A → Point k.arity) (hP : ∀ j, Admissible k e (P j)) (c : Column k.arity) :
    (∑ j : {j : A // 0 < (P j).1}, moment k c (P j)) ≤ ∑ j : A, moment k c (P j) := by
  classical
  have H := Fintype.sum_subtype_add_sum_subtype (fun j : A => 0 < (P j).1)
    (fun j : A => moment k c (P j))
  rw [← H, le_add_iff_nonneg_right]
  apply sum_nonneg
  intro j _
  have hs : (P j).1 = 0 := le_antisymm (not_lt.mp j.property) (hP j).hs
  simpa only [moment, hs] using boundary_nonnegative k c (P j).2.1 (P j).2.2

theorem impossible {k : MixedKind} (hk : k ≠ .twoQuarticCoincident)
    {e : Flags k.arity} {A : Type} [Fintype A]
    (P : A → Point k.arity) (hP : ∀ j, Admissible k e (P j))
    (hm : ∀ c, active e c → (∑ j, moment k c (P j)) ≤ ceiling c) : False := by
  classical
  let J := {j : A // 0 < (P j).1}
  let s (j : J) := (P j).1
  let w (j : J) := s j ^ 8
  let x (i : Fin k.arity) (j : J) := (P j).2.1 i / s j ^ 2
  let t (j : J) := (P j).2.2 / s j ^ weight k
  have hs (j : J) : 0 < s j := j.property
  have hx (j : J) : (fun i => s j ^ 2 * x i j) = (P j).2.1 := by
    funext i; dsimp [x]; field_simp [(hs j).ne']
  have ht (j : J) : s j ^ weight k * t j = (P j).2.2 := by
    dsimp [t]; field_simp [(hs j).ne']
  have H (c : Column k.arity) (hc : active e c) :
      (∑ j : J, w j * values k 1 (fun i => x i j) (t j) c) ≤ ceiling c := by
    calc _ = ∑ j : J, moment k c (P j) := by
            apply sum_congr rfl; intro j _
            rw [← values_scale k c (s j) (fun i => x i j) (t j), hx, ht]
            rfl
         _ ≤ _ := (interior_le_sum P hP c).trans (hm c hc)
  have hbound (j : J) : t j ^ 2 ≤ k.boundTrace x j := by
    have hsq := (hP j).ht
    rw [← hx j, squareBound_scale k, ← ht j, mul_pow,
      squareBound_original k x j] at hsq
    exact le_of_mul_le_mul_left hsq (sq_pos_of_pos (pow_pos (hs j) _))
  have common (i q : Fin k.arity) (hi : i < q) (he : e i q = true) :
      CoincidentPair (x i) (x q) := by
    constructor
    · funext j
      obtain ⟨h₁,h₂⟩ := (hP j).heq i q hi he
      simpa [b, x, s, fourth] using (raw_coincidence (hs j) h₁ h₂).1
    · funext j
      obtain ⟨h₁,h₂⟩ := (hP j).heq i q hi he
      simpa [b, d, x, s, fourth, doubled] using (raw_coincidence (hs j) h₁ h₂).2
  have ex : ExactAvg k J := {
    eq4 := e, w := w, x := x, t := t, hw := fun j => pow_pos (hs j) _,
    hx := fun i j => div_nonneg ((hP j).hy i) (sq_nonneg _),
    ht := hbound,
    h1 := by simpa [values, ceiling] using H .mass trivial,
    hadj := fun i => by simpa [values, ceiling, a, adj] using H (.adj i) trivial,
    hfourth := fun i => by simpa [values, ceiling, b, fourth] using H (.fourth i) trivial,
    hfourthSq := fun i => by
      simpa [values, ceiling, b, fourth] using H (.fourthFourth i i) (Or.inl rfl),
    hquot := fun i => by simpa [values, ceiling, a, b, adj, fourth] using H (.quot i) trivial,
    hadjFourth := fun i q => by
      simpa [values, ceiling, a, b, adj, fourth] using H (.adjFourth i q) trivial,
    hadjAdj := fun i q hi => by simpa [values, ceiling, a, adj] using H (.adjAdj i q) hi,
    hfourthPair := fun i q hi he => by
      simpa [values, ceiling, b, fourth, hi.ne] using H (.fourthFourth i q) (Or.inr ⟨hi,he⟩),
    hcoinc := common,
    hextra := by
      have he₁ := H .extra₁ trivial
      have he₂ := H .extra₂ trivial
      cases k with
      | twoQuarticCoincident => exact False.elim (hk rfl)
      | tripleCubic r => simpa [values, ceiling] using he₁
      | tripleQuartic r =>
        exact ⟨by simpa [values, ceiling] using he₁,
          by simpa [values, ceiling, a, adj] using he₂⟩
      | fourMixed r => trivial,
    htarget := by simpa [values_target_original k x t, ceiling] using H .target trivial }
  cases k with
  | twoQuarticCoincident => exact hk rfl
  | tripleCubic _ => exact ex.not_tripleCubic
  | tripleQuartic _ => exact ex.not_tripleQuartic
  | fourMixed _ => exact ex.not_fourMixed

end TruthMines.Results.MixedTensor.CompactTrace
