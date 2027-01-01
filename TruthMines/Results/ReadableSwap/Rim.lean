module

public import TruthMines.Results.ReadableSwap.Sweep

/-!
# Adding the corrections on the faces

For a degree-d cell the corrections chosen on its faces have degree d.
Any face needing a correction has exactly the same covered set J.
Its correction keeps the rank-d masks and batch d available.
-/

@[expose] public section

namespace TruthMines.Results.ReadableSwap

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells (Box)
open TruthMines.Core.Distributed.ExecutionCells.Space (Disk On Ch pt bind pt_bind bind_pt add_bind sum_bind bind_bind
  zero_bind)

variable {P A V S D : Type} [Fintype P] [LinearOrder P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Model P A V S D} {B : Box P D} {x y : Cell P A V S D}
  {i p : P} {a : A} {s t : Local D S} {c : Cut P D S} {k n : ℕ}

variable [Fintype A]

noncomputable def zone (h : Input M k (n+1) x) (hn : ¬ Stage M k n x) :
    Zone P A V S D :=
  ⟨M,k,n,covered M x (quota k (n+1)),x,h,layer h.stage hn⟩

namespace Zone

def Begin (Z : Zone P A V S D) := Z.Sweep Z.J Z.x.mem

theorem begin_self (Z : Zone P A V S D) : Z.Begin Z.x := by
  have he : (unavailable Z.x).card ≤ Z.spent Z.J := by
    have := Z.current.cost
    unfold spent startCost
    omega
  have hs : Z.Stable Z.x :=
    ⟨fun _ h => h,Z.layer.inside,fun _ _ => rfl,fun _ _ _ h => h⟩
  exact ⟨⟨hs,rfl,he⟩,hs.bank,hs.inside,fun _ _ _ _ _ h => h,fun _ _ _ h => h⟩

theorem Sweep.out {Z : Zone P A V S D} (h : Z.Begin y) : Z.At Z.endCost y := by
  have hs : Z.spent Z.J ≤ Z.endCost := by unfold spent endCost; omega
  exact ⟨h.toStable,h.dim,h.cost.trans hs⟩

theorem end_le (Z : Zone P A V S D) (hs : Z.n + 1 ≤ Fintype.card A + 1) :
    Z.endCost ≤ budget Z.k (Fintype.card A) Z.n := by
  have ht := Nat.mul_le_mul_right (Fintype.card A + 1)
    (show Z.d+1 ≤ Z.k+1 from Nat.add_le_add_right Z.current.dim _)
  rw [Nat.add_mul,one_mul] at ht
  rw [← budget_succ hs]
  unfold endCost startCost
  omega

end Zone

theorem begin_face (h : Input M k (n+1) x) (hn : ¬ Stage M k n x)
    (hc : c ∈ x.cuts univ) (hn' : ¬ Stage M k n (x.cut c))
    (hy : (zone (h.cut hc) hn').Glue y) : (zone h hn).Begin y := by
  let J := covered M x (quota k (n+1))
  let J' := covered M (x.cut c) (quota k (n+1))
  have he : J = J' := (layer h.stage hn).unique hc (layer (h.cut hc).stage hn')
  have hg : Keeps x y (Guard M k n J x (x.dim univ)) := by
    intro i hi b hb
    rw [he] at hi
    exact hy.keeps i (hi.cut hc) b (hb.cut hc)
  have hi : Inside J y := hy.inside.mono he.symm.le
  have hm (a) (ha : a ∉ J) : y.mem a = x.mem a :=
    (hy.bank _ (fun g => ha (he.symm ▸ (show a ∈ J' from g)))).trans
      ((layer h.stage hn).inside.bank hc ha)
  have hy' : (zone h hn).Stable y :=
    ⟨fun B g => hy.carry B (g.cut hc),hi,hm,
      fun i hh => hg i (Guard.mono hh (Nat.le_succ _))⟩
  have hl : (unavailable y).card ≤ (zone h hn).spent J := by
    refine hy.cost.trans ?_
    dsimp only [Zone.endCost,Zone.startCost,Zone.spent,Zone.d,zone]
    rw [← Disk.dim_cut hc,Nat.add_mul,one_mul]
    omega
  refine ⟨⟨hy',hy.dim.trans (Disk.dim_cut hc),hl⟩,hm,hi,?_,?_⟩
  · exact fun i _ _ hh => hg i hh.2.1
  exact fun i hh => hg i (runner hh J).2.1

abbrev Map (P A V S D : Type) := Cell P A V S D → Ch (Cell P A V S D)

def rim (H : Map P A V S D) (x : Cell P A V S D) := pt x + bind (Disk.bd univ x) H

def result (H : Map P A V S D) (x : Cell P A V S D) :=
  rim H x + bind (H x) (Disk.bd univ)

def Next (M : Model P A V S D) (k n : ℕ) (x y : Cell P A V S D) :=
  Input M k n y ∧ Carries M x y ∧ y.dim univ = x.dim univ

structure Correct (M : Model P A V S D) (k n : ℕ) (H : Map P A V S D)
    (x : Cell P A V S D) : Prop where
  idle : Stage M k n x → H x = 0
  fill : ∀ (h : Input M k (n+1) x) (hn : ¬ Stage M k n x), On (zone h hn).Glue (H x)
  next : On (Next M k n x) (result H x)

variable {H G : Map P A V S D}

omit [Fintype A] in
theorem rim_bd (h : Shape x) (H : Map P A V S D) :
    bind (rim H x) (Disk.bd univ) = bind (Disk.bd univ x) (result H) := by
  have hx : On (fun _ => True) (Disk.bd univ x) := Disk.bd_on fun _ _ => trivial
  unfold result rim
  rw [add_bind,pt_bind,hx.distrib,hx.distrib,bind_pt,← bind_bind,h.square,zero_bind,add_zero]
  rfl

theorem Correct.faces (hc : Correct M k n H x) (h : Input M k (n+1) x) :
    bind (result H x) (Disk.bd univ) = bind (Disk.bd univ x) (result H) := by
  have he : bind (bind (H x) (Disk.bd univ)) (Disk.bd univ) = 0 := by
    by_cases hn : Stage M k n x
    · rw [hc.idle hn,zero_bind,zero_bind]
    rw [bind_bind]
    exact (hc.fill h hn).vanish fun _ hy => hy.shape.square
  obtain ⟨B,hb⟩ := h.fits
  rw [result,add_bind,he,add_zero,rim_bd hb.shape]

theorem rim_begin (h : Input M k (n+1) x) (hn : ¬ Stage M k n x)
    (ih : ∀ c ∈ x.cuts univ, Correct M k n H (x.cut c)) :
    On (zone h hn).Begin (rim H x) := by
  refine .add (.atom (Zone.begin_self _)) ?_
  unfold Disk.bd
  rw [sum_bind]
  refine On.sum fun c hc => ?_
  rw [pt_bind]
  by_cases hn' : Stage M k n (x.cut c)
  · rw [(ih c hc).idle hn']; exact .zero
  exact ((ih c hc).fill (h.cut hc) hn').mono fun _ hy => begin_face h hn hc hn' hy

theorem rim_target (h : Input M k (n+1) x) (hn : ¬ Stage M k n x)
    (ih : ∀ c ∈ x.cuts univ, Correct M k n H (x.cut c)) :
    On (zone h hn).target (bind (rim H x) (Disk.bd univ)) := by
  obtain ⟨B,hb⟩ := h.fits
  rw [rim_bd hb.shape,Disk.bd,sum_bind]
  exact On.sum fun c hc => (ih c hc).next.mono fun _ hy => (zone h hn).layer.escape hy.1.stage

end TruthMines.Results.ReadableSwap
