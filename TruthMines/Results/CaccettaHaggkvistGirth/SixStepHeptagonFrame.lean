module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepReduction

/-!
# Heptagons in a sinkless digraph with independence number at most three

A shortest cycle has length at most seven, since four alternating vertices
in any longer shortest cycle are independent. A forward-closed terminal
set of a sinkless digraph of girth at least seven therefore contains an
actual directed heptagon. Short walks between its anchors can only advance
by one up to the number of steps they take.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

variable {V : Type*} {D : Digraph V}

abbrev Index := ZMod 7

theorem shortest_seven (ind : D.noIndependentFour) (existsCycle : ∃ c,D.IsCycle c) :
    D.HasCycleAtMost 7 := by
  classical
  have ex : ∃ n : ℕ,∃ c,D.IsCycle c ∧ c.length=n := by
    obtain ⟨c,h⟩ := existsCycle
    exact ⟨_,c,h,rfl⟩
  let N := Nat.find ex
  obtain ⟨c,cycle,len⟩ : ∃ c,D.IsCycle c ∧ c.length=N := Nat.find_spec ex
  by_contra no
  have big : 7<N := Nat.lt_of_not_ge (fun h => no ⟨c,cycle,len.trans_le h⟩)
  have short {x : V} {l : List V} (walk : D.IsWalk x x l) (ne : l≠[]) (lt : l.length<N) : False := by
    obtain ⟨k,hk,hkl⟩ := D.exists_isCycle_le_of_closedWalk rfl ne walk
    have minimal : N≤k.length := Nat.find_min' ex ⟨k,hk,rfl⟩
    omega
  rcases c with _|⟨x0,c⟩
  · simp at len; omega
  rcases c with _|⟨x1,c⟩
  · simp at len; omega
  rcases c with _|⟨x2,c⟩
  · simp at len; omega
  rcases c with _|⟨x3,c⟩
  · simp at len; omega
  rcases c with _|⟨x4,c⟩
  · simp at len; omega
  rcases c with _|⟨x5,c⟩
  · simp at len; omega
  rcases c with _|⟨x6,c⟩
  · simp at len; omega
  simp only [List.length_cons] at len
  obtain ⟨nd,e0,e1,e2,e3,e4,e5,tail⟩ := cycle
  have n02 : D.nonAdjacentPair x0 x2 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x2::x3::x4::x5::x6::(c++[x0]))
        ⟨fwd,e2,e3,e4,e5,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x1,x2,x0]) ⟨e0,e1,back,rfl⟩ (by simp) (by simp; omega)
  have n04 : D.nonAdjacentPair x0 x4 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x4::x5::x6::(c++[x0]))
        ⟨fwd,e4,e5,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x1,x2,x3,x4,x0]) ⟨e0,e1,e2,e3,back,rfl⟩ (by simp) (by simp; omega)
  have n06 : D.nonAdjacentPair x0 x6 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x6::(c++[x0]))
        ⟨fwd,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x1,x2,x3,x4,x5,x6,x0]) ⟨e0,e1,e2,e3,e4,e5,back,rfl⟩ (by simp) (by simp; omega)
  have n24 : D.nonAdjacentPair x2 x4 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x1::x2::x4::x5::x6::(c++[x0]))
        ⟨e0,e1,fwd,e4,e5,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x3,x4,x2]) ⟨e2,e3,back,rfl⟩ (by simp) (by simp; omega)
  have n26 : D.nonAdjacentPair x2 x6 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x1::x2::x6::(c++[x0]))
        ⟨e0,e1,fwd,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x3,x4,x5,x6,x2]) ⟨e2,e3,e4,e5,back,rfl⟩ (by simp) (by simp; omega)
  have n46 : D.nonAdjacentPair x4 x6 := by
    refine ⟨?_,?_,?_⟩
    · rintro eq
      rw [eq] at nd
      simp at nd
    · intro fwd
      exact short (l:=x1::x2::x3::x4::x6::(c++[x0]))
        ⟨e0,e1,e2,e3,fwd,tail⟩ (by simp) (by simp; omega)
    · intro back
      exact short (l:=[x5,x6,x4]) ⟨e4,e5,back,rfl⟩ (by simp) (by simp; omega)
  exact ind x0 x2 x4 x6 n02 n04 n06 n24 n26 n46

structure Frame (D : Digraph V) (T : Finset V) where
  f : Index → V
  mem : ∀ i,f i∈T
  edge : ∀ i,D.Adj (f i) (f (i+1))

def values (a b c d e f g : V) (i : Index) : V :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

private theorem seven_cases (i : Index) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by
  exact (show ∀ i : Index, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by decide) i

theorem cycle_in_closed [Fintype V] (T : Finset V) (ne : T.Nonempty)
    (closed : ∀ x∈T,∀ y,D.Adj x y → y∈T) (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentFour) (child : ∀ x,∃ y,D.Adj x y) : Nonempty (Frame D T) := by
  classical
  let G := D.induce (·∈T)
  obtain ⟨r,hr⟩ := ne
  letI : Nonempty {x // x∈T} := ⟨⟨r,hr⟩⟩
  have pos (x : {x // x∈T}) : 0<G.outDegree x := by
    obtain ⟨y,e⟩ := child x.val
    exact Finset.card_pos.mpr ⟨⟨y,closed _ x.property _ e⟩,mem_outNeighbors.mpr e⟩
  have small : G.noIndependentFour := by
    have lift {x y : {a // a∈T}} (h : G.nonAdjacentPair x y) : D.nonAdjacentPair x.val y.val :=
      ⟨fun eq => h.1 (Subtype.ext eq),h.2⟩
    exact fun a b c d ab ac ad bc bd cd => ind a.val b.val c.val d.val (lift ab) (lift ac)
      (lift ad) (lift bc) (lift bd) (lift cd)
  obtain ⟨c,hh,_⟩ := exists_isCycle_of_forall_outDegree_pos G pos
  obtain ⟨l,h,le⟩ := shortest_seven small ⟨c,hh⟩
  have len : l.length=7 := by
    by_contra nl
    exact free (hasCycleAtMost_of_induce (P:=(·∈T)) ⟨l,h,by omega⟩)
  rcases l with _|⟨a0,l⟩
  · simp at len
  rcases l with _|⟨a1,l⟩
  · simp at len
  rcases l with _|⟨a2,l⟩
  · simp at len
  rcases l with _|⟨a3,l⟩
  · simp at len
  rcases l with _|⟨a4,l⟩
  · simp at len
  rcases l with _|⟨a5,l⟩
  · simp at len
  rcases l with _|⟨a6,l⟩
  · simp at len
  have empty : l=[] := List.length_eq_zero_iff.mp (by simpa using len)
  subst l
  obtain ⟨_,h0,h1,h2,h3,h4,h5,h6,_⟩ := h
  refine ⟨⟨values a0.val a1.val a2.val a3.val a4.val a5.val a6.val,?_,?_⟩⟩
  · intro i
    rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [a0.property,a1.property,a2.property,a3.property,a4.property,a5.property,a6.property]
  · intro i
    rcases seven_cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h0,h1,h2,h3,h4,h5,h6]

namespace Frame
variable {T : Finset V} (F : Frame D T)

theorem forward (i : Index) (n : ℕ) : ∃ l,D.IsWalk (F.f i) (F.f (i+n)) l ∧ l.length=n := by
  induction n with
  | zero => exact ⟨[],by simp [Digraph.IsWalk],rfl⟩
  | succ n ih =>
    obtain ⟨l,hl,len⟩ := ih
    let j := i+(n:Index)
    have step : D.IsWalk (F.f j) (F.f (j+1)) [F.f (j+1)] := ⟨F.edge j,rfl⟩
    refine ⟨l++[F.f (j+1)],?_,by simp [len]⟩
    simpa [j,Nat.cast_succ,add_assoc] using hl.append step

theorem advance (free : ¬ D.HasCycleAtMost 6) {i j : Index} {l : List V}
    (walk : D.IsWalk (F.f i) (F.f j) l) (ne : l≠[]) (small : l.length≤6) :
    0<(j-i).val ∧ (j-i).val≤l.length := by
  obtain ⟨p,wp,len⟩ := F.forward j (i-j).val
  have back : D.IsWalk (F.f j) (F.f i) p := by simpa using wp
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp [ne]) (walk.append back)
  have big : 6<l.length+(i-j).val :=
    Nat.lt_of_not_ge (fun h => free ⟨c,hc,cl.trans (by simpa [len] using h)⟩)
  have table : ∀ i j : Index, (i-j).val+(j-i).val=0 ∨ (i-j).val+(j-i).val=7 := by decide
  have jd := ZMod.val_lt (i-j)
  have id := ZMod.val_lt (j-i)
  rcases table i j with h|h <;> omega

theorem injective (free : ¬ D.HasCycleAtMost 6) : Function.Injective F.f := by
  intro i j eq
  by_contra ne
  have bound : 0<(j-i).val ∧ (j-i).val≤6 :=
    (show ∀ i j : Index,i≠j → 0<(j-i).val ∧ (j-i).val≤6 by decide) i j ne
  obtain ⟨l,walk,len⟩ := F.forward i (j-i).val
  have fx : F.f (i+((j-i).val:Index))=F.f i := by simpa using eq.symm
  rw [fx] at walk
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by intro nil; simp [nil] at len; omega) walk
  exact free ⟨c,hc,cl.trans (len.trans_le bound.2)⟩

theorem arcs (free : ¬ D.HasCycleAtMost 6) (i j : Index) : D.Adj (F.f i) (F.f j) ↔ j=i+1 := by
  constructor
  · intro edge
    have h := F.advance free (l:=[F.f j]) ⟨edge,rfl⟩ (by simp) (by simp)
    exact (show ∀ i j : Index, 0<(j-i).val → (j-i).val≤1 → j=i+1 by decide) i j h.1 h.2
  · rintro rfl; exact F.edge i

theorem near_two (free : ¬ D.HasCycleAtMost 6) {i j : Index} {x : V}
    (ix : D.Adj (F.f i) x) (xj : D.Adj x (F.f j)) : j=i+1 ∨ j=i+2 := by
  have h := F.advance free (l:=[x,F.f j]) ⟨ix,xj,rfl⟩ (by simp) (by simp)
  exact (show ∀ i j : Index,0<(j-i).val → (j-i).val≤2 → j=i+1 ∨ j=i+2 by decide) i j h.1 h.2

theorem near_three (free : ¬ D.HasCycleAtMost 6) {i j : Index} {x y : V}
    (ix : D.Adj (F.f i) x) (xy : D.Adj x y) (yj : D.Adj y (F.f j)) :
    j=i+1 ∨ j=i+2 ∨ j=i+3 := by
  have h := F.advance free (l:=[x,y,F.f j]) ⟨ix,xy,yj,rfl⟩ (by simp) (by simp)
  exact (show ∀ i j : Index,0<(j-i).val → (j-i).val≤3 → j=i+1 ∨ j=i+2 ∨ j=i+3 by decide) i j h.1 h.2

def adjacentAt (x : V) (j : Index) : Prop := D.Adj (F.f j) x ∨ D.Adj x (F.f j)

/-- Every vertex not on the heptagon meets every stable alternating triple. -/
theorem covers_three (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentFour)
    {x : V} (off : ∀ i,x≠F.f i) (r : Index) : ∃ t : Fin 3,F.adjacentAt x (r+2*t.val) := by
  by_contra! no
  let k := fun t : Fin 3 => r+2*(t.val:Index)
  have ss (a b : Fin 3) (ne : a≠b) : D.nonAdjacentPair (F.f (k a)) (F.f (k b)) := by
    have tab : ∀ r : Index,∀ a b : Fin 3,a≠b →
        r+2*(a.val:Index)≠r+2*(b.val:Index) ∧ r+2*(b.val:Index)≠r+2*(a.val:Index)+1 ∧
        r+2*(a.val:Index)≠r+2*(b.val:Index)+1 := by decide
    obtain ⟨diff,ab,ba⟩ := tab r a b ne
    exact ⟨(F.injective free).ne diff,fun e => ab ((F.arcs free _ _).1 e),
      fun e => ba ((F.arcs free _ _).1 e)⟩
  have sx (a : Fin 3) : D.nonAdjacentPair (F.f (k a)) x :=
    ⟨(off _).symm,fun e => no a (Or.inl e),fun e => no a (Or.inr e)⟩
  exact ind _ _ _ x (ss 0 1 (by decide)) (ss 0 2 (by decide)) (sx 0)
    (ss 1 2 (by decide)) (sx 1) (sx 2)

/-- In particular no two anchor positions contain all neighbors of an off-cycle vertex. -/
theorem third_neighbor (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentFour)
    {x : V} (off : ∀ i,x≠F.f i) (a b : Index) : ∃ j,j≠a ∧ j≠b ∧ F.adjacentAt x j := by
  have tab : ∀ a b : Index,∃ r : Index,∀ t : Fin 3,
      r+2*(t.val:Index)≠a ∧ r+2*(t.val:Index)≠b := by decide
  obtain ⟨r,valid⟩ := tab a b
  obtain ⟨t,hit⟩ := F.covers_three free ind off r
  exact ⟨_,(valid t).1,(valid t).2,hit⟩

end Frame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
