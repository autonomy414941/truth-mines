module

public import TruthMines.Results.MetricVoting.Four.Rows
import TruthMines.Results.MetricVoting.Four.Certificates

/-! # Transporting the certified lotteries back to the original labels -/

@[expose] public section

namespace TruthMines.MetricVoting.Four

open Finset

theorem mixed_of_lower {L : ℝ} (hL : (52478:ℝ)/100000 ≤ L) : MixedBound L := by
  intro f hf w hw
  obtain ⟨e,g,hg,he⟩ := Packed.classify f hf
  obtain ⟨t,ht⟩ := Packed.certificates g hg
  obtain ⟨p,hp⟩ := Packed.defense hL t ht (fun i => w (e i)) (fun _ => hw _)
  let q : Lottery C := ⟨fun j => p.prob (e.symm j), fun j => p.nonneg _,
    (Equiv.sum_comp e.symm p.prob).trans p.total⟩
  have hq (j : C) : q.prob (e j) = p.prob j := by simp [q]
  refine ⟨q, fun r hr => ?_⟩
  have ho : Ordered (r ∘ e) := ⟨hr.1.comp e.injective, fun _ => hr.2 _⟩
  have H := hp (r ∘ e) (Packed.mem_orders ho)
  have hentry (i j : C) :
      entry L r (e i) (f (e i)) (e j) = entry L (r ∘ e) i (g i) j := by
    rw [he i]
    simp [entry,gain,drop,Function.comp_apply]
  rw [← Equiv.sum_comp e]
  apply le_trans _ H
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [← Equiv.sum_comp e]
  simp only [hq,hentry]

end TruthMines.MetricVoting.Four
