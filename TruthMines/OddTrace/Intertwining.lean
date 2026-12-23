module

public import TruthMines.OddTrace.Multiplicity

/-!
# Intertwining and the two quotient relations

The opposite-quotient correspondence commutes with the hyperelliptic
involutions and with adjacency. On full five-point fibers it produces
the full ten-point fiber, independent of the choice of sheet.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g σ τ ζ : k}
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

theorem pentagon_formula (x : Cycles g σ) :
    pentagon h g hs x = adjacent h g hs (adjacent h g hs x) + adjacent h g hs x - x := by
  rw [adjacency_sq]
  simp only [pentagon,LinearMap.add_apply,LinearMap.id_apply]
  abel

theorem pentagon_adjacent (x : Cycles g σ) :
    adjacent h g hs (pentagon h g hs x) = 2 • pentagon h g hs x := by
  simp only [pentagon,LinearMap.add_apply,LinearMap.id_apply,map_add,
    adjacency_sq,adjacency_product]
  abel

theorem pentagon_sq (x : Cycles g σ) :
    pentagon h g hs (pentagon h g hs x) = 5 • pentagon h g hs x := by
  rw [pentagon_formula h hs (pentagon h g hs x),pentagon_adjacent,map_nsmul,
    pentagon_adjacent]
  abel

theorem pentagon_flip (x : Cycles g σ) :
    pentagon h g hs (flipCycle g σ x) = flipCycle g σ (pentagon h g hs x) := by
  simp only [pentagon,LinearMap.add_apply,LinearMap.id_apply,adjacent,distant,
    flip_link,map_add]

theorem link_adjacent (he : σ = -τ) (i : ℤ) (x : Cycles g σ) :
    link h g hs ht i (adjacent h g hs x) = adjacent h g ht (link h g hs ht i x) := by
  have e : (link h g hs ht i).comp (adjacent h g hs) =
      (adjacent h g ht).comp (link h g hs ht i) := by
    apply cycle_ext
    intro u
    obtain ⟨a,rfl⟩ := project_surjective hs u
    simp only [LinearMap.comp_apply,adjacent,link_self,map_add,
      link_cross h hs ht he,← project_reverse,step_step,step_reverse]
    rw [add_comm i 1, add_comm i (-1), add_comm (-i) 1, add_comm (-i) (-1)]
    abel
  exact LinearMap.congr_fun e x

theorem link_pentagon (he : σ = -τ) (i : ℤ) (x : Cycles g σ) :
    link h g hs ht i (pentagon h g hs x) = pentagon h g ht (link h g hs ht i x) := by
  rw [pentagon_formula,pentagon_formula,map_sub,map_add,link_adjacent h hs ht he,
    link_adjacent h hs ht he]

theorem pentagon_turn (hg : g ≠ 2*σ) (a : Cover g) (i : ℤ) :
    pentagon h g hs (pt (project hs (step h i a))) =
      pentagon h g hs (pt (project hs a)) := by
  ext y
  rw [pentagon_coeff h hs hg,pentagon_coeff h hs hg,step,plane_turn]

theorem link_total (he : σ = -τ) (hg : g ≠ 2*τ) (a : Cover g) (i : ℤ) :
    link h g hs ht i (pentagon h g hs (pt (project hs a))) =
      pentagon h g ht (pt (project ht a)) + pentagon h g ht (pt (project ht a.reverse)) := by
  rw [link_pentagon h hs ht he,link_cross h hs ht he,map_add,← project_reverse,
    ← step_reverse,pentagon_turn h ht hg,pentagon_turn h ht hg]

theorem link_kills (he : σ = -τ) (hg : g ≠ 2*τ) (x : Surface g σ) (i : ℤ) :
    link h g hs ht i (pentagon h g hs (pt x - pt x.reverse)) = 0 := by
  obtain ⟨a,rfl⟩ := project_surjective hs x
  rw [map_sub,map_sub,← project_reverse,link_total h hs ht he hg,link_total h hs ht he hg,
    Cover.reverse_twice]
  abel

end Twist

end

end TruthMines.OddTrace
