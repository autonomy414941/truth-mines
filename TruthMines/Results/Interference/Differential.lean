module

public import TruthMines.Results.Interference.Mixed

/-!
# Boundary of an execution log with one more batch

The new factor can be completed or pending. In addition to its own
faces we have the boundary of the old log. The two orders of taking
an old and a new face cancel.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind cancel cancel_left pt_bind add_bind zero_bind sum_bind
  bind_bind)

namespace Batch

variable {E X Y : Type} [DecidableEq E] (r : E → E → Prop) (p : Prop)
  (A : X → Finset E → X) (J : X → Finset E → Y)

noncomputable def tip (x : X) (s : Finset E) : Ch Y :=
  (∑ i ∈ loose r p s, pt (J x (s.erase i))) +
  ∑ a ∈ cuts r p s, pt (J (A x a) (s \ a))

noncomputable def extend (x : X) (z : Ch X) (s : Finset E) : Ch Y :=
  bind z (fun w => pt (J w s)) + tip r p A J x s

private theorem swap {P : X → Prop} {z : Ch X} (hz : On P z) (s : Finset E) :
    bind z (fun w => tip r p A J w s) =
    (∑ i ∈ loose r p s, bind z (fun w => pt (J w (s.erase i)))) +
    ∑ a ∈ cuts r p s, bind z (fun w => pt (J (A w a) (s \ a))) := by
  induction hz with
  | zero => simp
  | atom => simp only [pt_bind,tip]
  | add _ _ h g => rw [add_bind,h,g,add_add_add_comm]; simp only [add_bind,sum_add_distrib]

private theorem inner [IsStrictOrder E r] (x : X) (s : Finset E) :
    (∑ i ∈ loose r p s, tip r p A J x (s.erase i)) +
    (∑ a ∈ cuts r p s,
      (bind (tip r False A A x a) (fun w => pt (J w (s \ a))) +
        tip r p A J (A x a) (s \ a))) = 0 := by
  simp only [tip,add_bind,sum_bind,pt_bind,sum_add_distrib]
  rw [lose_twice r p s (fun a => pt (J x a)),zero_add]
  rw [mixed r p s (fun a b => pt (J (A x a) b))]
  rw [split_twice r p s (fun a b c => pt (J (A (A x a) b) c))]
  rw [add_add_add_comm _ _ _ (∑ a ∈ cuts r p s, ∑ b ∈ cuts r p (s \ a),
    pt (J (A (A x a) b) ((s \ a) \ b))),cancel,add_zero,cancel]

theorem square [IsStrictOrder E r] (d : X → Ch X) (D : Y → Ch Y)
    (act : ∀ x a, d (A x a) = extend r False A A x (d x) a)
    (last : ∀ x a, D (J x a) = extend r p A J x (d x) a)
    {P : X → Prop} {x : X} (fin : On P (d x)) (dd : bind (d x) d = 0) (s : Finset E) :
    bind (extend r p A J x (d x) s) D = 0 := by
  have before : bind (bind (d x) (fun w => pt (J w s))) D =
      bind (d x) (fun w => tip r p A J w s) := by
    simp only [bind_bind,pt_bind,last,extend]
    rw [fin.distrib,← bind_bind,dd,zero_bind,zero_add]
  have next (a : Finset E) :
      D (J (A x a) (s \ a)) =
      bind (d x) (fun w => pt (J (A w a) (s \ a))) +
      (bind (tip r False A A x a) (fun w => pt (J w (s \ a))) +
        tip r p A J (A x a) (s \ a)) := by
    rw [last,act]
    simp only [extend,add_bind,bind_bind,pt_bind,add_assoc]
  have lost (i : E) :
      D (J x (s.erase i)) =
      bind (d x) (fun w => pt (J w (s.erase i))) + tip r p A J x (s.erase i) :=
    last ..
  rw [extend,add_bind,before,swap r p A J fin,tip]
  simp only [add_bind,sum_bind,pt_bind,next,lost,sum_add_distrib]
  rw [add_add_add_comm (∑ i ∈ loose r p s, bind (d x) (fun w => pt (J w (s.erase i))))
    (∑ i ∈ loose r p s, tip r p A J x (s.erase i)),cancel_left,← sum_add_distrib,inner]

end Batch

end TruthMines.Results.Interference
