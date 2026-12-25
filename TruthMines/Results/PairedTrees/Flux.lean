module

public import TruthMines.Results.PairedTrees.Profiles
public import TruthMines.Results.PairedTrees.Simultaneous

/-! What a bounded tree exposure forces on arbitrary flows.
The flow itself can depend on the entire matching. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

namespace Population
variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}
variable [Fintype T] [Fintype X] [Fintype Y]

variable (d : Population a b X Y)

/-- An edge flow with divergence minus the product of the two weights. -/
structure Flux (ω : d.Config) (α : A → ℂ) (β : B → ℂ)
    (F : X × Y → Letter T → ℂ) : Prop where
  inactive (x : X × Y) (s : Letter T) : ¬d.live x s → F x s = 0
  opposite (x : X × Y) (s : Letter T) : d.live x s →
    F x s + F (d.query ω (x, s)) (rev s) = 0
  total (x : X × Y) : α (d.left x.1) * β (d.right x.2) + ∑ s, F x s = 0

def Forces (h : Log T X Y) (x : X × Y) (s : Letter T) (N : Profile A B) : Prop :=
  ∀ ω ∈ pool d.query h, ∀ α β F, d.Flux ω α β F → F x s = test α β N

def Detects (h : Log T X Y) (N : Profile A B) : Prop :=
  ∀ ω ∈ pool d.query h, ∀ α β F, d.Flux ω α β F → test α β N = 0

variable {d} {h l : Log T X Y} {x y : X × Y} {s : Letter T} {N : Profile A B}

theorem Forces.mono (hf : d.Forces h x s N) (hs : pool d.query l ⊆ pool d.query h) :
    d.Forces l x s N := fun ω hw => hf ω (hs hw)

theorem Forces.vacant (d : Population a b X Y) (h : Log T X Y) (hn : ¬d.live x s) :
    d.Forces h x s 0 := by
  intro ω _ α β F hf
  rw [map_zero, hf.inactive x s hn]

theorem Forces.parent (hs : d.live x s) (hstep : ∀ ω ∈ pool d.query h, d.query ω (x, s) = y)
    (W : Letter T → Profile A B)
    (hw : ∀ u ∈ univ.erase (rev s), d.Forces h y u (W u)) :
    d.Forces h x s (atom (d.left y.1) (d.right y.2) + ∑ u ∈ univ.erase (rev s), W u) := by
  intro ω hω α β F hf
  have he := hf.opposite x s hs
  rw [hstep ω hω] at he
  have hg := hf.total y
  rw [← Finset.sum_erase_add _ _ (mem_univ (rev s)), ← add_assoc] at hg
  rw [map_add, test_atom, map_sum]
  have hc : ∑ u ∈ univ.erase (rev s), F y u = ∑ u ∈ univ.erase (rev s), test α β (W u) :=
    sum_congr rfl fun u hu => hw u hu ω hω α β F hf
  rw [← hc]
  exact add_right_cancel (he.trans hg.symm)

theorem Forces.root (x : X × Y) (W : Letter T → Profile A B)
    (hw : ∀ u ∈ univ, d.Forces h x u (W u)) :
    d.Detects h (atom (d.left x.1) (d.right x.2) + ∑ u, W u) := by
  intro ω hω α β F hf
  rw [map_add, test_atom, map_sum, ← show ∑ u, F x u = ∑ u, test α β (W u) from
    sum_congr rfl fun u hu => hw u hu ω hω α β F hf]
  exact hf.total x

end Population

end TruthMines.Results.PairedTrees
