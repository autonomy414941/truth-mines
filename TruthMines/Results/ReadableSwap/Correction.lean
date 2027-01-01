module

public import TruthMines.Results.ReadableSwap.Rim

/-!
# Moving all cells through one stage

For each cell x, add the corrections already chosen on its faces.
The resulting chain has boundary in the relative target. Sweeping
and running the fresh batch gives a correction for x itself. At an
already advanced cell the correction is zero. This last rule allows
cells at different covered sets to be processed in the same stage.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk On Ch pt bind pt_bind sum_bind zero_bind)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable [Fintype A] {H G : Map P A V S D}

def Choice (M : Model P A V S D) (k n : ℕ) (H : Map P A V S D)
    (x : Cell P A V S D) (w : Ch (Cell P A V S D)) :=
  (Stage M k n x → w = 0) ∧
  (∀ (h : Input M k (n+1) x) (hn : ¬ Stage M k n x), On (zone h hn).Glue w) ∧
  On (Next M k n x) (rim H x + bind w (Disk.bd univ))

theorem Zone.advance {Z : Zone P A V S D} (hs : Z.n + 1 ≤ Fintype.card A + 1)
    (h : Z.At Z.endCost y) (ht : Z.target y) : Next Z.M Z.k Z.n Z.x y := by
  have hh := Z.layer.next ht h.inside (Z.layer.keep Z.current.dim h.keeps)
  exact ⟨⟨h.fits,h.dim.le.trans Z.current.dim,h.cost.trans (Z.end_le hs),hh⟩,h.carry,h.dim⟩

theorem choice (hs : n + 1 ≤ Fintype.card A + 1)
    (ht : threshold k (Fintype.card A) ≤ Fintype.card P) (g : M.ObstructionFree)
    (h : Input M k (n+1) x) (ih : ∀ c ∈ x.cuts univ, Correct M k n H (x.cut c)) :
    ∃ w, Choice M k n H x w := by
  by_cases hn : Stage M k n x
  · have he : rim H x = pt x := by
      unfold rim Disk.bd
      rw [sum_bind,sum_eq_zero (fun c hc => by rw [pt_bind,(ih c hc).idle (hn.cut hc)]),add_zero]
    have hc : (unavailable x).card ≤ budget k (Fintype.card A) n := by
      rw [← budget_succ hs]
      exact h.cost.trans (Nat.le_add_right ..)
    refine ⟨0,fun _ => rfl,fun _ _ => .zero,?_⟩
    rw [he,zero_bind,add_zero]
    exact .atom ⟨⟨h.fits,h.dim,hc,hn⟩,fun _ e => e,rfl⟩
  let Z := zone h hn
  have hu := rim_begin h hn ih
  obtain ⟨w,hw,he⟩ := Zone.sweep (Z := Z) hs ht g Z.J Subset.rfl Z.x.mem _
    hu (rim_target h hn ih)
  have hc : On (Z.At Z.endCost) (rim H x + bind w (Disk.bd univ)) :=
    (hu.mono fun _ hy => Zone.Sweep.out hy).add
      (hw.subst fun _ hy => Disk.bd_on fun _ ha => hy.cut ha)
  exact ⟨w,fun e => (hn e).elim,fun _ _ => hw,
    (hc.both he).mono fun _ hy => Zone.advance hs hy.1 hy.2⟩

omit [Fintype A] in
theorem rim_cong (e : ∀ y : Cell P A V S D, y.dim univ < x.dim univ → H y = G y) :
    rim H x = rim G x := by
  unfold rim
  rw [Disk.bd,sum_bind,sum_bind]
  exact congrArg (_ + ·) (sum_congr rfl fun c hc => e _ (by have := Disk.dim_cut hc; omega))

theorem Correct.congr (h : Correct M k n H x)
    (e : ∀ y : Cell P A V S D, y.dim univ ≤ x.dim univ → H y = G y) : Correct M k n G x := by
  have hx := e x le_rfl
  refine ⟨fun h' => hx.symm.trans (h.idle h'),fun g hn => hx ▸ h.fill g hn,?_⟩
  rw [result,← hx,← rim_cong (H := H) (fun y he => e y he.le)]
  exact h.next

theorem corrections (hs : n + 1 ≤ Fintype.card A + 1)
    (ht : threshold k (Fintype.card A) ≤ Fintype.card P) (g : M.ObstructionFree)
    (l : ℕ) : ∃ H, ∀ x, Input M k (n+1) x → x.dim univ < l → Correct M k n H x := by
  classical
  induction l with
  | zero => exact ⟨fun _ => 0,fun _ _ he => (Nat.not_lt_zero _ he).elim⟩
  | succ l ih =>
    obtain ⟨G,hG⟩ := ih
    have hc (x) : ∃ w, Input M k (n+1) x → x.dim univ = l → Choice M k n G x w := by
      by_cases h : Input M k (n+1) x ∧ x.dim univ = l
      · obtain ⟨w,hw⟩ := choice (H := G) hs ht g h.1 fun c he =>
          hG _ (h.1.cut he) (by have := Disk.dim_cut he; omega)
        exact ⟨w,fun _ _ => hw⟩
      exact ⟨0,fun hi he => (h ⟨hi,he⟩).elim⟩
    choose w hw using hc
    let H : Map P A V S D := fun y => if y.dim univ = l then w y else G y
    refine ⟨H,fun x hi hd => ?_⟩
    by_cases he : x.dim univ = l
    · obtain ⟨ha,hb,hc⟩ := hw x hi he
      have hh : H x = w x := ite_eq_left he
      have hr : rim H x = rim G x := rim_cong fun _ hy => ite_eq_right (by omega)
      exact ⟨fun h => hh.trans (ha h), fun g hn => hh.symm ▸ hb g hn,
        by rw [result,hr,hh]; exact hc⟩
    exact (hG _ hi (by omega)).congr fun y hy => Eq.symm (ite_eq_right (by omega))

end TruthMines.Results.ReadableSwap
