module

public import TruthMines.Results.FiniteSums.Fair

/-!
# Selecting a mask for a pair of independent fair sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

variable (q : Law G)

/-- Average over two independent draws. -/
def D (h : G → G → ℝ) : ℝ := q.E fun x ↦ q.E (h x)

private theorem expandD (b : G) (h : G → G → ℝ) :
    ((coin b).plus q).D h =
      (q.D (fun x y ↦ (h x y + h (b+x) (b+y))/2) +
       q.D (fun x y ↦ (h (b+x) y + h x (b+y))/2))/2 := by
  simp only [D, E_step, split]
  ring

/-- A fair pair splits, after fixing a mask, into sums and differences of
two independent fair subsums. Selecting one mask suffices for a linear test. -/
theorem Fair.select {q : Law G} (hq : q.Fair) (h : G → G → ℝ) :
    ∃ (u v : Law G) (c : G), u.Fair ∧ v.Fair ∧ q = u.plus v ∧
      q.D h ≤ u.E fun x ↦ v.E fun y ↦ h (x+y) (c+x-y) := by
  induction hq generalizing h with
  | start =>
    refine ⟨unit,unit,0,.start,.start,by simp,?_⟩
    simp [D]
  | @step q b _ ih =>
    rw [expandD]
    by_cases hle : q.D (fun x y ↦ (h (b+x) y + h x (b+y))/2) ≤
        q.D (fun x y ↦ (h x y + h (b+x) (b+y))/2)
    · obtain ⟨u,v,c,hu,hv,he,hb⟩ := ih (fun x y ↦ (h x y + h (b+x) (b+y))/2)
      refine ⟨(coin b).plus u, v, c, .step b hu, hv, by rw [he,assoc], ?_⟩
      refine le_trans (show _ ≤ q.D (fun x y ↦ (h x y + h (b+x) (b+y))/2) by linarith)
        (hb.trans_eq ?_)
      rw [E_step]
      have h1 (x y : G) : b + (c+x-y) = c+(b+x)-y := by abel
      simp only [split, h1, add_assoc]
    · obtain ⟨u,v,c,hu,hv,he,hb⟩ := ih (fun x y ↦ (h (b+x) y + h x (b+y))/2)
      refine ⟨u,(coin b).plus v,c+b,hu,.step b hv,by rw [he,plus_left],?_⟩
      refine le_trans (show _ ≤ q.D (fun x y ↦ (h (b+x) y + h x (b+y))/2) by linarith)
        (hb.trans_eq ?_)
      apply u.congr
      intro x _
      rw [E_step,split]
      have h1 (y : G) : c+b+x-y = b+(c+x-y) := by abel
      have h2 (y : G) : c+b+x-(b+y) = c+x-y := by abel
      have h3 (y : G) : x+(b+y) = b+(x+y) := by abel
      simp only [h2, h1, h3]
      ring

end Law

end TruthMines.Results.FiniteSums
