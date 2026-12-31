module

public import TruthMines.Results.ReadableSwap.Batch

/-!
# Retiring one writer per covered slot

For each remaining slot use a common fixed writer above all current
priorities. The other fixed workers for that slot remain in reserve.
After the last commitment all active edges have become vertical,
and the entire bank is common.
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

variable [Fintype A]

namespace Zone

variable (Z : Zone P A V S D)

def mask (i : P) (a : A) :=
  Ready Z.M Z.x i a ∧ Guard Z.M Z.k Z.n Z.J Z.x Z.d i ∧
    ¬ Z.reserved i ∧ i ∉ Z.team

def spent (T : Finset A) := Z.startCost + (Fintype.card A - T.card)

structure Sweep (T : Finset A) (m : A → V) (y : Cell P A V S D) : Prop
    extends Z.At (Z.spent T) y where
  agree : ∀ a ∉ T, y.mem a = m a
  pending : Inside T y
  masks : ∀ i a, a ∈ T → Z.mask i a → ∀ b, Fixed Z.x i b → Fixed y i b
  available : Keeps Z.x y (· ∈ Z.team)

variable {Z} {m : A → V} {T : Finset A} {Q : Cell P A V S D → Prop}

def Below (r : ℚ) (y : Cell P A V S D) :=
  ∀ i u, y.act i = some u → u.rank < r

theorem Flow.bound (h : ∀ r : ℚ, Z.Flow (fun y => Q y ∧ Below r y)) : Z.Flow Q := by
  intro z hz hd
  obtain ⟨s,hs⟩ := hz.finite
  let f (w : Cell P A V S D × P) : ℚ := ((w.1.act w.2).map Post.rank).getD 0
  let L := insert 0 ((s ×ˢ univ).image f)
  obtain ⟨r,hr⟩ := exists_gt (L.max' (insert_nonempty ..))
  apply h r z _ hd
  apply hs.mono
  rintro y ⟨hy,hm⟩
  refine ⟨hy,fun i u hu => lt_of_le_of_lt (le_max' L _ ?_) hr⟩
  exact mem_insert_of_mem (mem_image.mpr
    ⟨(y,i),mem_product.mpr ⟨hm,mem_univ _⟩,by simp [f,hu]⟩)

def wipe (p : P) (b : Tag D S) (a : A) (v : V) (r : ℚ) : Job P A V S D :=
  ⟨p,b,none,some ⟨some b,none,a,v,r⟩⟩

variable {b : Tag D S} {r : ℚ} {v : V}

theorem wipe_pending (h : Z.Sweep (insert a T) m y) (hr : Below r y) :
    Inside T ((wipe p b a v r).finish y) := by
  intro i u hu
  obtain ⟨hi,he,hg⟩ := Disk.act_cut.mp hu
  rw [Job.prism,(y.edge_away hi _ _ _).2] at he
  refine (mem_insert.mp (h.pending _ _ he)).resolve_left fun eq => ?_
  have hf : ((wipe p b a v r).prism y).hit ⟨p,some b⟩ =
      some ⟨some b,none,a,v,r⟩ := by
    simp [Disk.hit,Job.prism,Disk.edge,Post.fire,Option.filter,wipe]
  exact hg _ hf ⟨eq,hr _ _ he⟩

theorem wipe_next (h : Z.Sweep (insert a T) m y) (hn : a ∉ T) (hr : Below r y)
    (hp : Z.mask p a) (he : (wipe p b a v r).Legal Z.J Z.M y) :
    Z.Sweep T (update m a v) ((wipe p b a v r).finish y) := by
  have hl : Z.spent (insert a T) + 1 = Z.spent T := by
    have := card_le_univ (insert a T)
    unfold spent
    rw [card_insert_of_notMem hn] at *
    omega
  have hu : Z.spent (insert a T) < Z.endCost := by unfold spent endCost; omega
  have ha := h.finish he hp.2.2.1 hu
  rw [hl] at ha
  refine ⟨ha,?_,wipe_pending h hr,?_,?_⟩
  · intro j hj
    have hm : ((wipe p b a v r).finish y).mem = update y.mem a v := by
      simp [Job.finish,Job.prism,Disk.cut,Disk.hit,Disk.edge,Post.fire,Option.filter,Post.apply,wipe]
    rw [hm]
    by_cases ej : j = a
    · simp [ej]
    rw [update_of_ne ej,update_of_ne ej,h.agree j (fun e => hj ((mem_insert.mp e).resolve_left ej))]
  · intro j c hc hw t ht
    have hj : j ≠ p := by
      rintro rfl
      exact hn (hw.1.unique hp.1 ▸ hc)
    exact Disk.fixed_away he.cut
      ((y.edge_away hj _ _ _).1.trans (h.masks j c (mem_insert_of_mem hc) hw t ht))
  intro j hj t ht
  have hne : j ≠ p := by rintro rfl; exact hp.2.2.2 hj
  exact Disk.fixed_away he.cut ((y.edge_away hne _ _ _).1.trans (h.available _ hj t ht))

theorem sweep (hs : Z.n + 1 ≤ Fintype.card A + 1)
    (ht : threshold Z.k (Fintype.card A) ≤ Fintype.card P) (g : Z.M.ObstructionFree)
    (T : Finset A) (hT : T ⊆ Z.J) (m : A → V) : Z.Flow (Z.Sweep T m) := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    refine Flow.restrict ?_ (drive hs ht g Z.team Subset.rfl m)
    intro y h
    have hc := h.toAt
    rw [spent,card_empty,Nat.sub_zero] at hc
    refine ⟨⟨hc,funext fun j => h.agree j (notMem_empty _),?_⟩,
      h.available,fun i hi hn => (hn hi).elim⟩
    intro i
    cases he : y.act i with
    | none => rfl
    | some u => exact (notMem_empty _ (h.pending _ _ he)).elim
  | @insert a T hn ih =>
    have ha := hT (mem_insert_self ..)
    obtain ⟨p,hp⟩ := Z.layer.mask Z.current.dim ha
    obtain ⟨b,hb,v,f,hf⟩ := hp.1
    apply Flow.bound
    intro r
    have he (y) (h : Z.Sweep (insert a T) m y ∧ Below r y) :
        (wipe p b a v r).Legal Z.J Z.M y :=
      ⟨h.1.masks _ _ (mem_insert_self ..) hp b hb,by simp [wipe],
        .inr ⟨⟨some b,none,a,v,r⟩,f,rfl,rfl,rfl,hf,ha,fun j u hu _ => h.2 j u hu,.inl rfl⟩⟩
    have hl : Z.spent (insert a T) < Z.endCost := by unfold spent endCost; omega
    exact Flow.step (fun _ h => h.1.shape) he (fun y h => h.1.prism (he _ h) hp.2.2.1 hl)
      (fun y h => wipe_next h.1 hn h.2 hp (he _ h)) (ih ((subset_insert ..).trans hT) (update m a v))

end Zone

end TruthMines.Results.ReadableSwap
