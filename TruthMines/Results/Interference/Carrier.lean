module

public import TruthMines.Results.Interference.Piece
public import TruthMines.Results.Interference.Augment

/-!
# Moving the input boxes to terminal chains

Choose a correction on each box in increasing dimension. At each
stage we move the initial cell plus the corrections on its faces
relative to the terminal subcomplex.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind pt_bind add_bind sum_bind sum_eval bind_bind)

open TruthMines.Core.Distributed.ExecutionCells (Box)

variable {P D S U V : Type} [Fintype P] [DecidableEq P] [DecidableEq U] [Nonempty D]
  {M : Protocol P D S U V} {R : Plan M}
  {l w : Log P D (P × U)} {c f : Cell P D (P × U)} {s a b : Finset (P × U)}
  {d : D} {B : Box P D} {e : P × U} {i : P}

variable [DecidableEq D]

open TruthMines.Core.Distributed.ExecutionCells.Space (Move)
open Cell

variable {k n : ℕ}

namespace Carrier

abbrev Map (P D U : Type) := Box P D → Ch (Cell P D (P × U))

def rim (H : Map P D U) (B : Box P D) :=
  pt (start B) + ∑ a ∈ B.cuts, H (B.cut a)

noncomputable def result (R : Plan M) (H : Map P D U) (B : Box P D) :=
  rim H B + bind (H B) (bd R.prior)

def Good (R : Plan M) (B : Box P D) (z w : Ch (Cell P D (P × U))) :=
  On (Level M R B (B.dim+1)) w ∧ On (Terminal M R) (z + bind w (bd R.prior))

noncomputable def primitive (R : Plan M) (B : Box P D) (z : Ch (Cell P D (P × U))) :
    Ch (Cell P D (P × U)) := by
  classical
  exact if h : ∃ w, Good R B z w then h.choose else 0

noncomputable def run (R : Plan M) : ℕ → Map P D U :=
  Nat.rec (fun _ => 0) fun _ H B => primitive R B (rim H B)

noncomputable def route (R : Plan M) (B : Box P D) := run R (B.dim+1) B

theorem route_eq (R : Plan M) (B : Box P D) :
    route R B = primitive R B (rim (route R) B) := by
  change primitive R B (rim (run R B.dim) B) = _
  apply congrArg (primitive R B)
  unfold rim route
  refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
  rw [Box.dim_cut ha]

omit [Nonempty D] in
theorem rim_bd (R : Plan M) (H : Map P D U) (B : Box P D) :
    bind (rim H B) (bd R.prior) = ∑ a ∈ B.cuts, result R H (B.cut a) := by
  have he : (∑ a ∈ B.cuts, ∑ b ∈ (B.cut a).cuts, H ((B.cut a).cut b)) = 0 := by
    funext g
    simp only [sum_eval,Pi.zero_apply]
    exact Box.cuts_twice B (fun C => H C g)
  unfold result rim
  rw [sum_add_distrib,sum_add_distrib,he,add_zero,add_bind,pt_bind,start_bd,sum_bind]

def CanMove (R : Plan M) (k : ℕ) :=
  ∀ (B : Box P D), B.dim ≤ k →
    Move (bd R.prior) (Level M R B B.dim) (Level M R B (B.dim+1)) (Terminal M R)

theorem rim_level {H : Map P D U} (hb : B.full)
    (ih : ∀ a ∈ B.cuts, Good R (B.cut a) (rim H (B.cut a)) (H (B.cut a))) :
    On (Level M R B B.dim) (rim H B) := by
  refine .add (.atom (initial M R hb)) (.sum fun a ha => ?_)
  apply (ih a ha).1.mono
  exact fun _ he => ⟨he.1.mono (TruthMines.Core.Distributed.ExecutionCells.Space.box_sub B a),he.2.trans (Box.dim_cut ha)⟩

theorem good {B : Box P D} (g : CanMove R k) (hb : B.full) (hk : B.dim ≤ k) :
    Good R B (rim (route R) B) (route R B) := by
  classical
  have ih : ∀ a ∈ B.cuts, Good R (B.cut a) (rim (route R) (B.cut a)) (route R (B.cut a)) :=
    fun a ha => good g (hb.cut ha) (by have := Box.dim_cut ha; omega)
  have he : ∃ w, Good R B (rim (route R) B) w := by
    apply g B hk _ (rim_level hb ih)
    rw [rim_bd]
    exact .sum fun a ha => (ih a ha).2
  rw [route_eq R B,primitive,dite_eq_left he]
  exact he.choose_spec
termination_by B.dim
decreasing_by have := Box.dim_cut ha; omega

theorem output (g : CanMove R k) (hb : B.full) (hk : B.dim ≤ k) :
    On (fun x => x.Valid M R B ∧ x.Terminal M R) (result R (route R) B) ∧
    bind (result R (route R) B) (bd R.prior) =
      (∑ a ∈ B.cuts, result R (route R) (B.cut a)) ∧
    result R (route R) B (fun y => aug y.dim) = aug B.dim := by
  obtain ⟨h,hh⟩ := good g hb hk
  have ih a (ha : a ∈ B.cuts) := good g (hb.cut ha) (by have := Box.dim_cut ha; omega)
  refine ⟨?_,?_,?_⟩
  · have j := (rim_level hb ih).add (h.subst fun _ q => q.faces)
    exact (j.mono fun _ e => e.1).both hh
  · rw [result,add_bind,bind_bind,h.vanish (fun x _ => square R.prior x),add_zero,rim_bd]
  have sides : (∑ a ∈ B.cuts, route R (B.cut a)) (fun y => aug y.dim) = 0 := by
    rw [sum_eval]
    refine sum_eq_zero fun a ha => On.eval_zero (ih a ha).1 _ ?_
    intro x hx
    simp [aug,hx.2]
  have zero : bind (route R B) (bd R.prior) (fun y => aug y.dim) = 0 := by
    exact On.eval_zero h _ (fun x _ => augmented R.prior x)
  rw [result,Pi.add_apply,zero,add_zero,rim,Pi.add_apply,sides,add_zero]
  rfl

end Carrier

end TruthMines.Results.Interference
