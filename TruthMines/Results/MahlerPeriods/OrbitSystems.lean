module

public import TruthMines.Results.MahlerPeriods.RowHeight

/-!
# Systems of identities on the orbit of an algebraic argument

Only the identities at the orbit points are needed. The transition
matrices can depend on the iteration number, provided their heights
and coefficient field are controlled.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Filter

variable {I : Type} [Fintype I] {q : ℕ} {a : qbar}
  {A : ℕ → I → I → qbar} {f : I → ℂ → ℂ}

private theorem propagate (v : ℕ → I → ℂ)
    (he : ∀ k i, v k i = ∑ j, (A k i j : ℂ) * v (k + 1) j) (i : I) :
    ∃ u : ℕ → I → qbar, (∀ k j, u (k + 1) j = ∑ l, u k l * A k l j) ∧
      ∀ k, v 0 i = ∑ j, (u k j : ℂ) * v k j := by
  classical
  let u := Nat.rec (motive := fun _ => I → qbar)
    (fun j => if i = j then 1 else 0) (fun k w j => ∑ l, w l * A k l j)
  refine ⟨u, fun _ _ => rfl, fun k => ?_⟩
  induction k with
  | zero => simp [u, apply_ite Subtype.val, ite_mul]
  | succ k ih =>
    rw [ih]
    conv_lhs =>
      arg 2
      ext l
      rw [he k l, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ((∑ l, u k l * A k l j : qbar) : ℂ) * _
    rw [IntermediateField.coe_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [IntermediateField.coe_mul, mul_assoc]

theorem representable_of_orbit_over [Sampling] {F : IntermediateField ℚ ℂ}
    (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1)
    (hf : ∀ i, AlgebraicTaylor (f i) F) (hA : ∀ i j, OrbitBound q (fun k => A k i j))
    (he : ∀ k i, f i ((a : ℂ) ^ (q ^ k)) =
      ∑ j, (A k i j : ℂ) * f j ((a : ℂ) ^ (q ^ (k + 1)))) (i : I) :
    ∃ G : IntermediateField ℚ ℂ, Module.Finite ℚ G ∧ Representable (f i a) (F ⊔ G) := by
  obtain ⟨u, hu, h⟩ := propagate (A := A) (fun k i => f i ((a : ℂ) ^ (q ^ k))) he i
  obtain ⟨s, L, hL, hs, ht⟩ := exists_stages hq ha
  have gt := (OrbitBound.orbit q a).generated hL hs
  simp only [IntermediateField.coe_pow] at gt
  apply representable_of_expansion_over (u := fun j n => (u (s n) j : ℂ))
    (fun j => (OrbitBound.row hq hA hu j).generated hL hs) gt ht hf
  exact Eventually.of_forall fun n => by simpa only [pow_zero, pow_one] using h (s n)

theorem representable_of_orbit [Sampling] (hq : 1 < q) (ha : ‖(a : ℂ)‖ < 1)
    (hf : ∀ i, AlgebraicTaylor (f i)) (hA : ∀ i j, OrbitBound q (fun k => A k i j))
    (he : ∀ k i, f i ((a : ℂ) ^ (q ^ k)) =
      ∑ j, (A k i j : ℂ) * f j ((a : ℂ) ^ (q ^ (k + 1)))) (i : I) :
    Representable (f i a) := by
  obtain ⟨G, hg, hr⟩ := representable_of_orbit_over (A := A) hq ha hf hA he i
  exact hr.mono (sup_le le_rfl (le_algebraicClosure ℚ ℂ G))

end TruthMines.MahlerPeriods
