module

public import TruthMines.Results.SphericalPoints.Resultant

/-!
# A nonzero integer separating the first two coordinates
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints.Chart

variable {s : Signature} {e : Equation} (f : Chart s e)

def res : ℤ := resultant (f.G .a) (f.G .b) (s.n .a) (s.n .b)

lemma model_disjoint {K : Type*} [Field K] [CharZero K] [Infinite K] {u : K × K} (hu : u ≠ 0)
    (hx : hom (s.n .a) ((f.G .a).map (Int.castRingHom K)) u = 0)
    (hy : hom (s.n .b) ((f.G .b).map (Int.castRingHom K)) u = 0) : False := by
  obtain ⟨v,hv⟩ := complete_field hu
  rw [over_model, hom_C] at hx hy
  exact (f.identities K).disjoint (fun i => Int.cast_ne_zero.mpr (e.nz i))
    (f.nonzero K) hv ((mul_eq_zero.mp hx).resolve_left (denom_ne s K))
    ((mul_eq_zero.mp hy).resolve_left (denom_ne s K))

theorem res_ne : f.res ≠ 0 := by
  let K := AlgebraicClosure ℚ
  let : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let g (i : Slot) := (f.G i).map (Int.castRingHom K)
  have hd (i : Slot) : (g i).natDegree ≤ s.n i :=
    natDegree_map_le.trans (f.degree i)
  have he : resultant (g .a) (g .b) (s.n .a) (s.n .b) = (f.res : K) :=
    resultant_map_map _ _ _ _ (Int.castRingHom K)
  apply Int.cast_ne_zero (α := K) |>.mp
  rw [← he]
  apply homogeneous_resultant (hd .a) (hd .b)
  · intro hx hy
    refine f.model_disjoint (u := ((0,1) : K × K)) (by simp) ?_ ?_
    · rwa [hom_right]
    · rwa [hom_right]
  · intro t hx hy
    refine f.model_disjoint (u := (1,t)) (by simp) ?_ ?_
    · rwa [hom_eval (hd .a)]
    · rwa [hom_eval (hd .b)]

end SphericalPoints.Chart
