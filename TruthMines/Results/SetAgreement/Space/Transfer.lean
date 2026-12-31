module

public import TruthMines.Results.SetAgreement.Space.LocalFaces

/-!
# Transporting a local chain homotopy

The primitive is chosen using only the restricted cell. Restoring
exterior factors produces the same primitive on either side of an
exterior cut. Those extra boundary terms therefore cancel.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

theorem On.over_sum {X Y I : Type} {P : X → Prop} {z : Ch X}
    (h : On P z) (s : Finset I) (f : I → X → Ch Y) :
    bind z (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, bind z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact h.vanish fun _ _ => rfl
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [h.distrib (f a),ih]

namespace Marked

variable {P A V S D : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W B : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {p i : P} {a : Disk.Place P S} {R T : Finset P}

abbrev Family (P A V S : Type) := Marked P A V S → Ch (Disk P A V S)

def extend (x : Marked P A V S) (z : Disk P A V S) := pt (Disk.graft x.crew x.disk z)

def pad (H : Family P A V S) (x : Marked P A V S) := bind (H x.core) (extend x)

def rim (H : Family P A V S) (x : Marked P A V S) :=
  pt x.disk + bind (bd x.crew x) (pad H)

structure Law (W : Scene P A V S) (M : Protocol P A V S D) (H : Family P A V S)
    (x : Marked P A V S) : Prop where
  level : On ((localScene W M x).Level M (x.degree+1)) (H x)
  relative : On ((localScene W M x).Dead M)
    (rim H x + bind (H x) (Disk.bd x.crew))
  terminal : (localScene W M x).Dead M x.disk → H x = 0

variable {H : Family P A V S}

omit [Fintype P] in
theorem bd_union (h : Disjoint T R) (x : Marked P A V S) :
    bd (T ∪ R) x = bd T x + bd R x := by
  have e : x.disk.cuts (T ∪ R) = x.disk.cuts T ∪ x.disk.cuts R := by
    ext a
    simp only [Disk.mem_cuts, mem_union, or_and_right]
  unfold bd
  rw [e, sum_union]
  exact disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp h (Disk.mem_cuts.mp ha).1 (Disk.mem_cuts.mp hb).1

theorem Context.rim (h : Context W B M x) (g : B.Good M) (H : Family P A V S) :
    bind (Marked.rim H x.core) (extend x) = Marked.rim H x := by
  unfold Marked.rim
  rw [add_bind,pt_bind,show extend x x.core.disk = pt x.disk from congrArg pt
    (Disk.graft_restrict _ _)]
  congr 1
  unfold bd
  rw [core_crew,core_cuts,sum_bind,sum_bind,sum_bind]
  refine sum_congr rfl fun a ha => ?_
  rw [pt_bind,pt_bind]
  unfold pad
  rw [core_cut (Disk.mem_cuts.mp ha).1,bind_bind]
  congr 1
  funext z
  exact congrArg pt (h.restore g ha z)

theorem Law.pad_level (l : Law W M H x.core) (h : Context W B M x) (g : B.Good M) :
    On (B.Level M (x.disk.dim B.team+1)) (pad H x) :=
  l.level.subst fun _ hz => .atom (h.level g hz)

theorem Law.pad_terminal (l : Law W M H x.core) (h : Context W B M x)
    (hd : Terminal B M x) : On (B.Dead M) (pad H x) := by
  rcases h.dead_out hd with he | he
  · rw [pad,l.terminal he,zero_bind]; exact .zero
  exact l.level.subst fun z _ => .atom (he z)

theorem Law.pad_boundary (l : Law W M H x.core) (h : Context W B M x) (g : B.Good M) :
    bind (pad H x) (Disk.bd B.team) =
      bind (bind (H x.core) (Disk.bd x.crew)) (extend x) +
        bind (bd (B.team \ x.crew) x) (pad H) := by
  let U := B.team \ x.crew
  let G (a : Disk.Place P S) (z : Disk P A V S) := extend (x.cut a) z
  have hh (z) (hz : (localScene W M x.core).Level M (x.core.degree+1) z) :
      bind (extend x z) (Disk.bd B.team) =
        bind (Disk.bd x.crew z) (extend x) + ∑ a ∈ x.disk.cuts U, G a z := by
    unfold extend
    rw [pt_bind,RegisterDisk.bd_graft g (h.graft g hz.1) h.sub h.idle]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have hn := (mem_sdiff.mp (Disk.mem_cuts.mp ha).1).2
    unfold G extend
    rw [crew_same _ hn,cut_disk]
  unfold pad
  rw [bind_bind,l.level.cong hh,l.level.distrib (fun z => bind (Disk.bd x.crew z) (extend x)),
    l.level.over_sum _ G,← bind_bind]
  congr 1
  unfold bd
  rw [sum_bind]
  refine sum_congr rfl fun a ha => ?_
  rw [pt_bind,h.exterior ha]

theorem Law.transfer (l : Law W M H x.core) (h : Context W B M x) (g : B.Good M) :
    On (B.Dead M) ((pt x.disk + bind (bd B.team x) (pad H)) +
      bind (pad H x) (Disk.bd B.team)) := by
  have hh : On (B.Dead M)
      (bind (rim H x.core + bind (H x.core) (Disk.bd x.core.crew)) (extend x)) :=
    l.relative.subst fun _ hd => .atom (h.dead_in hd)
  rw [add_bind,h.rim g,core_crew] at hh
  have he := bd_union (T := B.team \ x.crew) (R := x.crew) sdiff_disjoint x
  rw [sdiff_union_of_subset h.sub,add_comm] at he
  rw [he,add_bind,← add_assoc,l.pad_boundary h g,add_add_add_comm,
    cancel,add_zero]
  exact hh

end Marked

end TruthMines.Results.SetAgreement.Space
