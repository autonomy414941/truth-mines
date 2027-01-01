module

public import TruthMines.Results.ReadableSwap.Roster

/-!
# A correction on one cell

Keep the input restrictions, the bank outside J, and the workers
reserved by the roster. All prisms in the correction have degree
one higher. The relative condition ignores any term with a decision
or with enough workers poised at a new address.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk On pt bind pt_bind add_bind bind_bind zero_bind cancel cancel_left)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

open TruthMines.Core.Distributed.ExecutionCells.Space (Move)

variable [Fintype A]

structure Input (M : Model P A V S D) (k n : ℕ) (x : Cell P A V S D) : Prop where
  fits : ∃ B, Fits M B x
  dim : x.dim univ ≤ k
  cost : (unavailable x).card ≤ budget k (Fintype.card A) n
  stage : Stage M k n x

theorem Input.cut (h : Input M k n x) (hc : c ∈ x.cuts univ) : Input M k n (x.cut c) where
  fits := h.fits.imp fun _ he => he.cut hc
  dim := by have := Disk.dim_cut hc; have := h.dim; omega
  cost := (unavailable_cut hc).trans h.cost
  stage := h.stage.cut hc

structure Zone (P A V S D : Type) [Fintype P] [LinearOrder P] [Fintype A]
    [DecidableEq A] [DecidableEq S] [DecidableEq D] where
  M : Model P A V S D
  k : ℕ
  n : ℕ
  J : Finset A
  x : Cell P A V S D
  current : Input M k (n+1) x
  layer : Layer M k n J x

namespace Zone

variable (Z : Zone P A V S D)

def d := Z.x.dim univ
def reserved := Guard Z.M Z.k Z.n Z.J Z.x (Z.d+1)
def startCost := budget Z.k (Fintype.card A) (Z.n+1) + Z.d * (Fintype.card A+1)
def endCost := Z.startCost + Fintype.card A + 1
def target := Escape Z.M Z.J (quota Z.k Z.n)

structure Stable (y : Cell P A V S D) : Prop where
  carry : Carries Z.M Z.x y
  inside : Inside Z.J y
  bank : ∀ a ∉ Z.J, y.mem a = Z.x.mem a
  keeps : Keeps Z.x y Z.reserved

structure At (l : ℕ) (y : Cell P A V S D) : Prop extends Z.Stable y where
  dim : y.dim univ = Z.d
  cost : (unavailable y).card ≤ l

structure Glue (y : Cell P A V S D) : Prop extends Z.Stable y where
  dim : y.dim univ = Z.d + 1
  cost : (unavailable y).card ≤ Z.endCost

def Flow (Q : Cell P A V S D → Prop) := Move (Disk.bd univ) Q Z.Glue Z.target

variable {Z} {l : ℕ} {Q R : Cell P A V S D → Prop} {e : Job P A V S D}

theorem Stable.fits (h : Z.Stable y) : ∃ B, Fits Z.M B y :=
  Z.current.fits.imp fun B g => h.carry B g

theorem Stable.shape (h : Z.Stable y) : Shape y :=
  h.fits.elim fun _ g => g.shape

theorem Stable.cut (h : Z.Stable y) (hc : c ∈ y.cuts univ) : Z.Stable (y.cut c) where
  carry B g := (h.carry B g).cut hc
  inside := h.inside.cut hc
  bank a ha := (h.inside.bank hc ha).trans (h.bank a ha)
  keeps i hi b hb := (h.keeps i hi b hb).cut hc

theorem Glue.cut (h : Z.Glue y) (hc : c ∈ y.cuts univ) : Z.At Z.endCost (y.cut c) where
  toStable := h.toStable.cut hc
  dim := Nat.add_right_cancel ((Disk.dim_cut hc).trans h.dim)
  cost := (unavailable_cut hc).trans h.cost

theorem At.prism (h : Z.At l y) (he : e.Legal Z.J Z.M y) (hp : ¬ Z.reserved e.who)
    (hl : l < Z.endCost) : Z.Glue (e.prism y) := by
  refine ⟨⟨fun B g => he.fit (h.carry B g),?_,h.bank,?_⟩,by rw [he.dim h.shape,h.dim],?_⟩
  · intro j u hu
    by_cases hj : j = e.who
    · subst j; rw [Job.prism,Disk.edge_act] at hu
      exact (he.high hu).1
    rw [Job.prism,(y.edge_away hj _ _ _).2] at hu
    exact h.inside _ _ hu
  · intro i hi b hb
    have hn : i ≠ e.who := fun hg => hp (hg ▸ hi)
    exact (y.edge_away hn _ _ _).1.trans (h.keeps i hi b hb)
  have hs : unavailable (e.prism y) ⊆ insert e.who (unavailable y) := by
    intro i hi
    by_cases hn : i = e.who
    · exact mem_insert.mpr (.inl hn)
    refine mem_insert_of_mem (mem_unavailable.mpr fun ⟨b,hb⟩ => mem_unavailable.mp hi
      ⟨b,(y.edge_away hn _ _ _).1.trans hb⟩)
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by have := h.cost; omega))

theorem At.finish (h : Z.At l y) (he : e.Legal Z.J Z.M y) (hp : ¬ Z.reserved e.who)
    (hl : l < Z.endCost) :
    Z.At (l+1) (e.finish y) := by
  have hg := (h.prism he hp hl).cut he.cut
  have hs : unavailable (e.finish y) ⊆ insert e.who (unavailable y) := by
    intro i hi
    by_cases hn : i = e.who
    · exact mem_insert.mpr (.inl hn)
    refine mem_insert_of_mem (mem_unavailable.mpr fun ⟨b,hb⟩ => mem_unavailable.mp hi
      ⟨b,Disk.fixed_away he.cut ((y.edge_away hn _ _ _).1.trans hb)⟩)
  exact ⟨hg.toStable,hg.dim,(card_le_card hs).trans
    ((card_insert_le ..).trans (Nat.add_le_add_right h.cost 1))⟩

theorem At.live (h : Z.At l y) (he : e.Legal Z.J Z.M y) (hp : ¬ Z.reserved e.who)
    (hl : l < Z.endCost) {b : Tag D S} (hb : e.dst = some b) :
    Z.At l (e.finish y) := by
  have hg := h.finish he hp hl
  refine ⟨hg.toStable,hg.dim,(card_le_card ?_).trans h.cost⟩
  intro i hi
  refine mem_unavailable.mpr fun ⟨t,ht⟩ => mem_unavailable.mp hi ?_
  by_cases hn : i = e.who
  · subst i; exact ⟨b,by rw [Fixed,he.target,hb]⟩
  exact ⟨t,Disk.fixed_away he.cut ((y.edge_away hn _ _ _).1.trans ht)⟩

/-- An old decision or a new outside address is never consumed by
a job inside J, including on a face whose bank is different. -/
theorem target_prism (h : Z.target (y.cut c)) (he : e.Legal Z.J Z.M y)
    (hc : c ∈ y.cuts univ) : Z.target (e.prism (y.cut c)) := by
  have hi := he.fixed.cut hc
  rcases h with ⟨d,j,b,hb,hd⟩|hn
  · have hj : j ≠ e.who := by
      rintro rfl
      cases hi.unique hb
      rcases he.step with ⟨_,_,hh,_⟩|⟨_,_,_,_,_,hh,_⟩ <;> rw [hd] at hh <;> contradiction
    exact .inl ⟨d,j,b,((y.cut c).edge_away hj _ _ _).1.trans hb,hd⟩
  refine .inr fun hs => hn ?_
  intro a ha
  by_cases hm : a ∈ Z.J
  · exact hm
  refine hs (mem_covered.mpr ((mem_covered.mp ha).trans (card_le_card ?_)))
  intro j hj
  obtain ⟨b,hb,hr⟩ := mem_writers.mp hj
  have hne : j ≠ e.who := by
    rintro rfl
    cases hi.unique hb
    obtain ⟨v,f,hf⟩ := hr
    rcases he.step with ⟨_,_,hh,_⟩|⟨u,_,_,_,_,hh,hu,_⟩
    · rw [hf] at hh; contradiction
    exact hm ((Op.swap.inj (hh.symm.trans hf)).1 ▸ hu)
  exact mem_writers.mpr ⟨b,((y.cut c).edge_away hne _ _ _).1.trans hb,hr⟩

theorem Flow.done (h : ∀ y, Q y → Z.target y) : Z.Flow Q := by
  intro z hz _
  exact ⟨0,.zero,by rw [zero_bind,add_zero]; exact hz.mono h⟩

theorem Flow.step (hs : ∀ y, Q y → Shape y) (he : ∀ y, Q y → e.Legal Z.J Z.M y)
    (hg : ∀ y, Q y → Z.Glue (e.prism y))
    (hr : ∀ y, Q y → R (e.finish y)) (later : Z.Flow R) : Z.Flow Q := by
  intro z hz hd
  let H (y) := pt (e.prism y)
  let G (y) := pt (e.finish y)
  have hw : On Z.Glue (bind z H) := hz.subst fun _ h => .atom (hg _ h)
  have hd' := hd.both (hz.subst (F := Disk.bd univ)
    (R := fun w => ∃ y c, Q y ∧ c ∈ y.cuts univ ∧ w = y.cut c)
    fun y hy => Disk.bd_on fun c hc => ⟨y,c,hy,hc,rfl⟩)
  have hrel : On Z.target ((z + bind (bind z H) (Disk.bd univ)) + bind z G) := by
    apply hz.homotopy (F := pt) hd'
    · rintro w ⟨ht,y,c,hy,hc,rfl⟩
      exact .atom (target_prism ht (he _ hy) hc)
    intro y hy
    unfold H G
    rw [pt_bind,(he _ hy).bd (hs _ hy),add_assoc (pt y) (pt _),cancel_left,cancel]
    exact .zero
  have hb : On Z.target (bind (bind z G) (Disk.bd univ)) :=
    hrel.diff (by rw [add_bind,bind_bind,hw.vanish (fun _ h => h.shape.square),add_zero]
                  exact hd) fun _ h => Disk.bd_on fun _ hc => Escape.cut h hc
  obtain ⟨w,hw',hw''⟩ := later _ (hz.subst fun _ h => .atom (hr _ h)) hb
  exact ⟨bind z H + w,hw.add hw', by rw [add_bind,← add_assoc]; exact hrel.trans hw''⟩

end Zone

end TruthMines.Results.ReadableSwap
