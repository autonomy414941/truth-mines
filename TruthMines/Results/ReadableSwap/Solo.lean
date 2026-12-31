module

public import TruthMines.Results.ReadableSwap.Motion

/-!
# Running a worker on a uniform bank

After the covering swaps there are no active edges. A fixed live
worker therefore has a common solo path over the whole chain. We
stop the path at the first swap outside J or at a decision.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk Post)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

def Stop (M : Model P A V S D) (J : Finset A) (b : Tag D S) :=
  (∃ d, M.next b.2.2 = .decided d) ∨ ∃ a v f, M.next b.2.2 = .swap a v f ∧ a ∉ J

def Parked (M : Model P A V S D) (J : Finset A) (y : Cell P A V S D) (i : P) :=
  ∃ b, Fixed y i b ∧ Stop M J b

inductive Path (M : Model P A V S D) : (A → V) → Tag D S → Prop
  | done {m b d} : M.next b.2.2 = .decided d → Path M m b
  | read {m b f} : M.next b.2.2 = .read f → Path M m (advance b (f m)) → Path M m b
  | swap {m b a v f} : M.next b.2.2 = .swap a v f →
      Path M (update m a v) (advance b (f (m a))) → Path M m b

omit [Fintype P] [DecidableEq S] [DecidableEq D] in
theorem path_of_solo {b : Tag D S} {c : SetAgreement.State P A V S} (hi : c.pc i = b.2.2)
    {d : D} (hd : M.next ((M.run c (List.replicate n i)).pc i) = .decided d) :
    Path M c.mem b := by
  induction n generalizing c b with
  | zero =>
    change M.next (c.pc i) = _ at hd
    exact .done (hi ▸ hd)
  | succ n ih =>
    rw [List.replicate_succ,Model.run] at hd
    cases he : M.next b.2.2 with
    | decided y => exact .done he
    | read f =>
      apply Path.read he
      have hh := ih (b := advance b (f c.mem)) (c := M.tick c i)
        (by simp [Model.tick,hi,he,advance]) hd
      simpa [Model.tick,hi,he] using hh
    | swap a v f =>
      apply Path.swap he
      have hh := ih (b := advance b (f (c.mem a))) (c := M.tick c i)
        (by simp [Model.tick,hi,he,advance]) hd
      simpa [Model.tick,hi,he] using hh

theorem Fits.path (h : Fits M B x) (g : M.ObstructionFree) {b : Tag D S}
    (hi : Fixed x i b) : Path M x.mem b := by
  obtain ⟨d,w,_,hm,hp⟩ := h.witness
  obtain ⟨n,v,he⟩ := g _ ⟨d,w,rfl⟩ i
  rw [← hm]
  exact path_of_solo (hp i b hi) he

variable [Fintype A]

namespace Zone

variable (Z : Zone P A V S D)

def limit := Z.startCost + Fintype.card A

structure Uniform (m : A → V) (y : Cell P A V S D) : Prop extends Z.At Z.limit y where
  mem : y.mem = m
  quiet : ∀ i, y.act i = none

def Run (K : Cell P A V S D → Prop) (p : P) (m : A → V) (b : Tag D S)
    (y : Cell P A V S D) := Z.Uniform m y ∧ K y ∧ Fixed y p b

variable {Z} {m m' : A → V} {b b' : Tag D S} {K Q R : Cell P A V S D → Prop}

theorem Flow.restrict (h : ∀ y, Q y → R y) (g : Z.Flow R) : Z.Flow Q :=
  fun z hz => g z (hz.mono h)

theorem Flow.runner_step (inv : ∀ y z : Cell P A V S D, K y → (∀ i, i ≠ p → z.box i = y.box i) → K z)
    (hp : ¬ Z.reserved p) (u : Option (Write A V S D))
    (ok : ∀ y, Z.Run K p m b y →
      (Job.mk p b (some b') u).Legal Z.J Z.M y)
    (mem : ∀ y, Z.Run K p m b y → ((Job.mk p b (some b') u).finish y).mem = m')
    (later : Z.Flow (Z.Run K p m' b')) : Z.Flow (Z.Run K p m b) := by
  have hl : Z.limit < Z.endCost := Nat.lt_succ_self _
  apply Flow.step (fun _ h => h.1.shape) ok (fun y h => h.1.prism (ok y h) hp hl) _ later
  intro y h
  have he := ok y h
  refine ⟨⟨h.1.live he hp hl (b := b') rfl,mem y h,?_⟩,inv y _ h.2.1 ?_,he.target⟩
  · intro j
    by_cases hj : j = p
    · subst j; exact Disk.cut_self ..
    unfold Job.finish Job.prism
    rw [Disk.cut_other (show j ≠ p from hj),(y.edge_away hj _ _ _).2,h.1.quiet,Post.trim_none]
  intro j hj
  exact (Disk.cut_away (show j ≠ p from hj)).trans (y.edge_away hj _ _ _).1

theorem Flow.path (inv : ∀ y z : Cell P A V S D, K y → (∀ i, i ≠ p → z.box i = y.box i) → K z)
    (hp : ¬ Z.reserved p) (hp' : Path Z.M m b)
    (later : ∀ m, Z.Flow (fun y => Z.Uniform m y ∧ K y ∧ Parked Z.M Z.J y p)) :
    Z.Flow (Z.Run K p m b) := by
  induction hp' with
  | @done m b d hd =>
    exact restrict (fun _ h => ⟨h.1,h.2.1,b,h.2.2,.inl ⟨d,hd⟩⟩) (later m)
  | @read m b f hf _ ih =>
    refine runner_step inv hp none ?_ ?_ ih
    · intro y h
      exact ⟨h.2.2,fun e => advance_ne b _ (Option.some.inj e),
        .inl ⟨rfl,f,hf,by rw [h.1.mem]⟩⟩
    intro y h
    simp [Job.finish,Job.prism,Disk.cut,Disk.hit,Disk.edge,h.1.mem]
  | @swap m b a v f hf _ ih =>
    by_cases ha : a ∈ Z.J
    · let u : Write A V S D := ⟨some b,some (advance b (f (m a))),a,v,0⟩
      refine runner_step inv hp (some u) ?_ ?_ ih
      · intro y h
        refine ⟨h.2.2,fun e => advance_ne b _ (Option.some.inj e),
          .inr ⟨u,f,rfl,rfl,rfl,hf,ha,?_,.inr ⟨by rw [h.1.mem],?_⟩⟩⟩
        · intro i w hw; rw [h.1.quiet] at hw; contradiction
        intro i w hw; rw [h.1.quiet] at hw; contradiction
      intro y h
      simp [Job.finish,Job.prism,Disk.cut,Disk.hit,Disk.edge,Post.fire,Option.filter,Post.apply,u,h.1.mem]
    exact restrict (fun _ h => ⟨h.1,h.2.1,b,h.2.2,.inr ⟨a,v,f,hf,ha⟩⟩) (later m)

theorem Flow.solo (g : Z.M.ObstructionFree)
    (inv : ∀ y z : Cell P A V S D, K y → (∀ i, i ≠ p → z.box i = y.box i) → K z)
    (hp : ¬ Z.reserved p)
    (later : ∀ m, Z.Flow (fun y => Z.Uniform m y ∧ K y ∧ Parked Z.M Z.J y p)) :
    Z.Flow (Z.Run K p m b) := by
  by_cases hn : ∃ y, Z.Run K p m b y
  · obtain ⟨y,h⟩ := hn
    obtain ⟨B,hf⟩ := h.1.fits
    have hh := hf.path g h.2.2
    rw [h.1.mem] at hh
    exact path inv hp hh later
  exact done fun y hy => (hn ⟨y,hy⟩).elim

end Zone

end TruthMines.Results.ReadableSwap
