module

public import TruthMines.OddTrace.Cycles
public import Mathlib.Tactic.Abel

/-!
# Integral identities for the opposite quotient correspondences

In the product of a correspondence with its transpose, the two
error terms come from the entire fibers of the rational quotients.
No equivalence of cycles is taken.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ : k}

open Cover

theorem step_neg_three (h : IsPrimitiveRoot ζ 5) (a : Cover g) :
    step h (-3) a = step h 2 a := (step_five h (-3) a).symm

theorem step_three (h : IsPrimitiveRoot ζ 5) (a : Cover g) :
    step h 3 a = step h (-2) a := by
  have e := step_five h (-2) a
  norm_num at e
  exact e

def flipCycle (g σ : k) : Correspondence g σ σ := byPoints fun x => pt x.reverse

omit [CharZero k] in
@[simp] theorem flip_pt (x : Surface g σ) : flipCycle g σ (pt x) = pt x.reverse :=
  byPoints_pt _ _

omit [CharZero k] in
theorem flip_twice (x : Cycles g σ) : flipCycle g σ (flipCycle g σ x) = x := by
  have e : (flipCycle g σ).comp (flipCycle g σ) = LinearMap.id := by
    apply cycle_ext
    intro t
    simp
  exact LinearMap.congr_fun e x

def hyper (g σ : k) : Correspondence g σ σ := LinearMap.id + flipCycle g σ

variable [IsAlgClosed k] (h : IsPrimitiveRoot ζ 5)

abbrev adjacent (g : k) (hs : σ^2 = 1) := link h g hs hs 1
abbrev distant (g : k) (hs : σ^2 = 1) := link h g hs hs 2

def pentagon (g : k) (hs : σ^2 = 1) : Correspondence g σ σ :=
  LinearMap.id + adjacent h g hs + distant h g hs

theorem flip_link (hs : σ^2 = 1) (ht : τ^2 = 1) (i : ℤ) (x : Cycles g σ) :
    link h g hs ht i (flipCycle g σ x) = flipCycle g τ (link h g hs ht i x) := by
  have e : (link h g hs ht i).comp (flipCycle g σ) =
      (flipCycle g τ).comp (link h g hs ht i) := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp only [LinearMap.comp_apply, flip_pt, ← project_reverse, link_at, entry,
      deck_reverse, step_reverse, map_add]
  exact LinearMap.congr_fun e x

theorem adjacency_sq (hs : σ^2 = 1) (x : Cycles g σ) :
    adjacent h g hs (adjacent h g hs x) = x+x+distant h g hs x := by
  have e : (adjacent h g hs).comp (adjacent h g hs) =
      LinearMap.id + LinearMap.id + distant h g hs := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, adjacent,
      distant, link_self, map_add, step_step]
    norm_num
    abel
  exact LinearMap.congr_fun e x

theorem adjacency_product (hs : σ^2 = 1) (x : Cycles g σ) :
    adjacent h g hs (distant h g hs x) = adjacent h g hs x + distant h g hs x := by
  have e : (adjacent h g hs).comp (distant h g hs) =
      adjacent h g hs + distant h g hs := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp only [LinearMap.comp_apply, LinearMap.add_apply, adjacent, distant, link_self,
      map_add, step_step]
    norm_num
    rw [step_three, step_neg_three]
    abel
  exact LinearMap.congr_fun e x

theorem cross_return (hs : σ^2 = 1) (ht : τ^2 = 1) (he : σ = -τ) (x : Cycles g σ) :
    link h g ht hs (-1) (link h g hs ht 1 x) =
      x+x+flipCycle g σ (distant h g hs x) := by
  have he' : τ = -σ := by rw [he, neg_neg]
  have e : (link h g ht hs (-1)).comp (link h g hs ht 1) =
      LinearMap.id + LinearMap.id + (flipCycle g σ).comp (distant h g hs) := by
    apply cycle_ext
    intro t
    obtain ⟨a,rfl⟩ := project_surjective hs t
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      link_cross h hs ht he, ← project_reverse, map_add, link_cross h ht hs he',
      step_reverse, step_step, Cover.reverse_twice, distant, link_self, flip_pt]
    norm_num
    abel
  exact LinearMap.congr_fun e x

theorem gram (hs : σ^2 = 1) (ht : τ^2 = 1) (he : σ = -τ) (x : Cycles g σ) :
    link h g ht hs (-1) (link h g hs ht 1 x) =
      3 • x + adjacent h g hs x + hyper g σ (distant h g hs x) - pentagon h g hs x := by
  rw [cross_return h hs ht he]
  simp only [hyper,pentagon,LinearMap.add_apply,LinearMap.id_apply]
  abel

theorem inverse_identity (hs : σ^2 = 1) (ht : τ^2 = 1) (he : σ = -τ) (x : Cycles g σ) :
    let y := link h g ht hs (-1) (link h g hs ht 1 x)
    2 • y - adjacent h g hs y =
      5 • x - pentagon h g hs x + hyper g σ (distant h g hs x - adjacent h g hs x) := by
  dsimp only
  rw [cross_return h hs ht he, map_add, map_add, flip_link, adjacency_product]
  simp only [hyper,pentagon,LinearMap.add_apply,LinearMap.id_apply,map_add,map_sub]
  abel

end Twist

end

end TruthMines.OddTrace
