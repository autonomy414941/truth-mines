module

public import TruthMines.Results.SphericalPoints.Solutions

/-!
# Exact conversion from solutions to points in the representative charts
-/

@[expose] public section

noncomputable section

open Finset

namespace SphericalPoints

variable {s : Signature} {e : Equation} {x : Slot → ℤ} {X : ℝ}

lemma Small.fiber_sum (f : Small s e) (hX : 0 < X) :
    #(f.points X) = ∑ x ∈ solutions s e (X^s.m), #(f.fiber X x) := by
  classical
  have he : f.points X = (solutions s e (X^s.m)).biUnion (f.fiber X) := by
    ext u
    rw [f.mem_points hX, mem_biUnion]
    exact exists_congr fun x => and_congr_right (fun hx => (f.mem_fiber hX hx).symm)
  rw [he]
  refine card_biUnion ?_
  intro x hx y hy hxy
  exact disjoint_left.mpr fun _ hu hv => hxy
    (((f.mem_fiber hX hx).mp hu).unique ((f.mem_fiber hX hy).mp hv))

namespace Orbit

def weight (a : Orbit s e) := ((max 1 a.rep.val.mult : ℕ) : ℝ)⁻¹

lemma weight_pos (a : Orbit s e) : 0 < a.weight := by unfold weight; positivity

lemma weight_le (a : Orbit s e) : a.weight ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast le_max_left 1 a.rep.val.mult)

lemma contribution (a : Orbit s e) (hX : 0 < X) (hx : x ∈ solutions s e (X^s.m))
    (ha : a.Represents x) : a.weight * #(a.rep.fiber X x) = 1 := by
  obtain ⟨u,hu⟩ := ha
  have hp := mem_solutions.mp hx
  have he := hu.multiplicity hp.primitive (hp.pos .a).ne' (a.rep.fiber X x)
    (fun _ => a.rep.mem_fiber hX hx)
  have hc : 0 < #(a.rep.fiber X x) := card_pos.mpr ⟨u,(a.rep.mem_fiber hX hx).mpr hu⟩
  rw [weight, ← he, max_eq_right hc, inv_mul_cancel₀ (Nat.cast_pos.mpr hc).ne']

lemma partition (hX : 0 < X) (hx : x ∈ solutions s e (X^s.m)) :
    ∑ a : Orbit s e, a.weight * #(a.rep.fiber X x) = 1 := by
  have hp := mem_solutions.mp hx
  obtain ⟨a,ha⟩ := exists_rep hp.primitive (fun i => (hp.pos i).ne') hp.relation
  rw [sum_eq_single a]
  · exact a.contribution hX hx ha
  · intro b _ hba
    have hz : b.rep.fiber X x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact hba (unique ⟨v,(b.rep.mem_fiber hX hx).mp hv⟩ ha hp.primitive (hp.pos .a).ne')
    rw [hz, card_empty, Nat.cast_zero, mul_zero]
  · simp

theorem count (s : Signature) (e : Equation) (hX : 0 < X) :
    (#(solutions s e (X^s.m)) : ℝ) = ∑ a : Orbit s e, a.weight * #(a.rep.points X) := by
  simp only [Small.fiber_sum _ hX, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  symm
  exact (sum_congr rfl fun _ hx => partition hX hx).trans (by simp)

end Orbit

end SphericalPoints
