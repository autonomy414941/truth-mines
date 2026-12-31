module

public import TruthMines.Results.HadamardCeiling.Comparison
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
Average over an elementary abelian 2-group by successively pairing
entries across each group element. The same averaging map allows
every translation coupling of the two lists.
-/

variable {X B : Type} [MetricSpace X] (hX : CN X)
  [AddCommGroup B] [Fintype B] (hB : ∀ z : B, z + z = 0)

private def coupled (T : (B → X) → B → X) : Prop :=
  ∀ (f g : B → X) (t : B), (𝔼 z, dist (T f z) (T g (z+t))) ≤ 𝔼 z, dist (f z) (g (z+t))

include hX hB in
private theorem fold_shifts (S : Finset B) :
    ∃ T : (B → X) → B → X, coupled T ∧ (∀ x z, T (fun _ => x) z = x) ∧
      ∀ a ∈ S, ∀ f z, T f (z+a) = T f z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id, fun _ _ _ => le_rfl, fun _ _ => rfl, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, he, heq, hi⟩ := ih
    let L := fun f z => hX.mid (T f z) (T f (z+i))
    refine ⟨L, ?_, fun x z => by simp only [L, heq, CN.idem], ?_⟩
    · intro f g t
      have d (z : B) : dist (L f z) (L g (z+t)) ≤
          (1/2 : ℝ) * (dist (T f z) (T g (z+t)) + dist (T f (z+i)) (T g (z+i+t))) := by
        dsimp only [L]
        rw [add_right_comm z i t, one_div, inv_mul_eq_div]
        exact hX.contract _ _ _ _
      have h := mean_le d
      rw [← mul_expect, expect_add_distrib,
          shift_right i (fun z => dist (T f z) (T g (z+t)))] at h
      linarith [he f g t]
    · intro a ha f z
      rcases mem_insert.mp ha with rfl | ha
      · dsimp only [L]
        rw [add_assoc, hB, add_zero, CN.symm]
      · dsimp only [L]
        rw [hi a ha, add_right_comm z a i, hi a ha]

/-- A mean with a simultaneous contractive coupling for each shift. -/
def Means (M : (B → X) → X) : Prop :=
  (∀ x, M (fun _ => x) = x) ∧
  ∀ (f g : B → X) (t : B), dist (M f) (M g) ≤ 𝔼 z, dist (f z) (g (z+t))

include hX hB in
theorem means_exist : ∃ M : (B → X) → X, Means M := by
  obtain ⟨T, he, hc, hi⟩ := fold_shifts hX hB univ
  have h (f : B → X) (a : B) : T f a = T f 0 := by
    simpa using hi a (mem_univ _) f 0
  refine ⟨fun f => T f 0, fun x => hc x 0, fun f g t => ?_⟩
  have ht := he f g t
  rw [mean_eq _ (fun _ => dist (T f 0) (T g 0)) (fun z => by rw [h f z, h g (z+t)]),
    Fintype.expect_const] at ht
  exact ht

theorem Means.zero {M : (B → X) → X} (hM : Means M) (f g : B → X) :
    dist (M f) (M g) ≤ 𝔼 z, dist (f z) (g z) := by simpa using hM.2 f g 0

end TruthMines.Results.HadamardCeiling
