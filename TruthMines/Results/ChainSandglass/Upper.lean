module

public import TruthMines.Results.ChainSandglass.Balance
public import TruthMines.Results.ChainSandglass.Fiber

/-!
# Product bound for cancellative pairs on products of chains

Induct on the set of coordinates with unit weights. In each
step the one-coordinate estimate costs ((d+2)/2)² for a chain
of d+1 elements. The base case uses product probabilities on
the joins and meets.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {I : Type*} [Fintype I] {d : I → ℕ} {F G : Finset (Box d)}

private def left (u : Finset I) (T : ∀ i, Test (d i)) : Weights d :=
  fun i x ↦ if i ∈ u then 1 else (T i).r x

private def right (u : Finset I) (T : ∀ i, Test (d i)) : Weights d :=
  fun i x ↦ if i ∈ u then 1 else (T i).s x

private theorem mixed (h : Cancels F G) (u : Finset I) (T : ∀ i, Test (d i)) :
    mass F (left u T) * mass G (right u T) ≤ ∏ i ∈ u, (((d i:ℝ)+2)/2)^2 := by
  induction u using Finset.induction_on generalizing T with
  | empty => simpa [mass,left,right] using tests h T
  | @insert i u hi ih =>
    rw [prod_insert hi,mul_comm ((((d i:ℝ)+2)/2)^2)]
    let r := left (insert i u) T
    let s := right (insert i u) T
    have hr : ∀ j x, 0 ≤ r j x := by
      intro j x
      unfold r left
      split
      · norm_num
      exact ((T j).r_bounds x).1
    have hs : ∀ j x, 0 ≤ s j x := by
      intro j x
      unfold s right
      split
      · norm_num
      exact ((T j).s_bounds x).1
    rw [← fiber_total (w := r) (i := i) (fun _ ↦ by simp [r,left]),
      ← fiber_total (w := s) (i := i) (fun _ ↦ by simp [s,right])]
    refine interpolate (fiber_nonneg hr) (fiber_nonneg hs)
      (prod_nonneg fun _ _ ↦ sq_nonneg _) ?_
    intro t
    let T' := Function.update T i t
    have h₁ : ∀ j, j ≠ i → left u T' j = r j := by
      intro j hj
      funext x
      simp only [r,left,mem_insert,hj,false_or,T',Function.update_of_ne hj]
    have h₂ : ∀ j, j ≠ i → right u T' j = s j := by
      intro j hj
      funext x
      simp only [s,right,mem_insert,hj,false_or,T',Function.update_of_ne hj]
    have he := ih T'
    rw [← fiber_eq (left u T') h₁,← fiber_eq (right u T') h₂] at he
    have hx : left u T' i = t.r := by funext x; simp [left,T',hi]
    have hy : right u T' i = t.s := by funext x; simp [right,T',hi]
    rwa [hx,hy] at he

/-- Each chain with m elements costs at most ((m+1)/2)².
The fixed-opposite-message condition suffices. -/
theorem cancels_bound (h : Cancels F G) :
    (F.card:ℝ)*G.card ≤ ∏ i, (((d i:ℝ)+2)/2)^2 := by
  simpa [mass,left,right] using mixed h univ (fun _ ↦ single 0 0)


end TruthMines.ChainSandglass
