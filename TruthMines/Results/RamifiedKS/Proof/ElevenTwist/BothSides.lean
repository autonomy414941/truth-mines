module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwoModes

/-!
# Reconstruction of all the disk maps and their common exterior from one solution
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

namespace Jet

variable {ι : Type} [Fintype ι] {h g : Germ ι} {H G : Ends ι} {r : ℂ}
  {N : Loops ι →L[ℂ] Loops ι} {c : ι → ℂ}

variable (d : Decomposition c r N)
include d

theorem both_sides {x y w : Loops ι} (hw : ∀ i, polar (w i) = 0)
    (he : x + N (y-x) = w) (i : ι) (k : Band) :
    ev L k (x i) = ev L k (w i) + outer c r (fun j => polar (x j)) (boundary c r i k) ∧
      ev L k (y i) = (regular (y i)).val (left k) := by
  have hy : ∀ j, polar (y j) = 0 := by
    intro j
    have hj := congrArg polar (congrFun he j)
    simp only [Pi.add_apply,map_add,d.parts,Pi.sub_apply,map_sub,hw] at hj
    rwa [add_comm,sub_add_cancel] at hj
  constructor
  · have hx : x = w + N (x-y) := by rw [← he,← neg_sub y x,map_neg]; abel
    have hi := congrArg (ev L k) (congrFun hx i)
    rw [Pi.add_apply,map_add,d.values] at hi
    simp only [Pi.sub_apply,map_sub,hy,sub_zero] at hi
    exact hi
  · have hv := on_band (y i) k
    simp only [hy,ZeroMemClass.coe_zero,ContinuousMap.zero_apply,mul_zero,add_zero] at hv
    exact hv

theorem all_values {x : Loops ι × Loops ι} {b : Params}
    (he : couple H G N x = prescribed c r b) (i : ι) (k : Band) :
    ev L k (x.1 i) = r*p k + outer c r (fun j => polar (x.1 j)) (boundary c r i k) ∧
    ev L k (x.1 i) * ev L k (x.2 i) = affine b (boundary c r i k) +
      outer c r (fun j => polar (x.1 j*x.2 j)) (boundary c r i k) ∧
    ev L k (assemble H x i) = (regular (assemble H x i)).val (left k) ∧
    ev L k (assemble G x i) = (regular (assemble G x i)).val (left k) := by
  obtain ⟨ha,hb⟩ := both_sides d (x:=x.1) (y:=assemble H x) (w:=vector r)
    (fun _ => polar_ring r) (congrArg Prod.fst he) i k
  obtain ⟨hc,hd⟩ := both_sides d (x:=x.1*x.2) (y:=assemble G x) (seed_polar c r b)
    (congrArg Prod.snd he) i k
  rw [seed_val,Pi.mul_apply] at hc
  exact ⟨ha,hc,hb,hd⟩

end Jet

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
