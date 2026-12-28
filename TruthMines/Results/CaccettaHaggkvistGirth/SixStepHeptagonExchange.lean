module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepHeptagonFrame

/-!
# The heptagon exchange and disjoint layer packets
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

variable {V : Type*} {D : Digraph V} {T : Finset V}

namespace Frame
variable (F : Frame D T)

def sends (x : V) : Prop := ∃ j,D.Adj x (F.f j)

def inputs [DecidableRel D.Adj] (y : V) : Finset Index :=
  Finset.univ.filter fun i => D.Adj (F.f i) y

@[simp] theorem mem_inputs [DecidableRel D.Adj] {y : V} {i : Index} :
    i∈F.inputs y ↔ D.Adj (F.f i) y := by simp [inputs]

def cap [DecidableRel D.Adj] (y : V) : ℕ := min 2 (F.inputs y).card

def potential [DecidableRel D.Adj] : ℕ := ∑ y∈T,F.cap y

def replace (i : Index) (x : V) (hx : x∈T) (left : D.Adj (F.f (i-1)) x)
    (right : D.Adj x (F.f (i+1))) : Frame D T where
  f j := if j=i then x else F.f j
  mem j := by split <;> first | exact hx | exact F.mem _
  edge j := by
    by_cases eq : j=i
    · subst j
      have ne : i+1≠i := (show ∀ i : Index,i+1≠i by decide) i
      simpa only [ite_true,ite_eq_right_iff,ne,ite_false] using right
    · by_cases endeq : j+1=i
      · have jpos : j=i-1 := by rw [← endeq]; ring
        simp only [eq,ite_false,endeq,ite_true]
        exact jpos.symm ▸ left
      · simpa only [eq,endeq,ite_false] using F.edge j

private theorem cap_two_of_nonsender [DecidableRel D.Adj] (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentFour) {y : V} (off : ∀ j,y≠F.f j) (no : ¬ F.sends y) :
    F.cap y=2 := by
  obtain ⟨a,_,_,ha⟩ := F.third_neighbor free ind off 0 0
  obtain ⟨b,ba,_,hb⟩ := F.third_neighbor free ind off a a
  have input (j : Index) (hj : F.adjacentAt y j) : j∈F.inputs y :=
    F.mem_inputs.mpr (hj.resolve_right (fun h => no ⟨j,h⟩))
  have bound := Finset.one_lt_card.mpr ⟨a,input _ ha,b,input _ hb,ba.symm⟩
  exact Nat.min_eq_left bound

/-- With two preceding inputs and an output immediately after position i, an
additional new child not already hit by i must be a nonsender off the cycle.
This is exactly the case where capping the input count prevents an increase. -/
private theorem no_new_sender (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentFour)
    {x y : V} (i : Index) (left : D.Adj (F.f (i-1)) x) (mid : D.Adj (F.f i) x)
    (xy : D.Adj x y) (notOld : ¬ D.Adj (F.f i) y) :
    (∀ j,y≠F.f j) ∧ ¬ F.sends y := by
  have xOut (j : Index) (xj : D.Adj x (F.f j)) : j=i+1 := by
    have tab : ∀ i j : Index, (j=(i-1)+1 ∨ j=(i-1)+2) → (j=i+1 ∨ j=i+2) → j=i+1 := by decide
    exact tab i j (F.near_two free left xj) (F.near_two free mid xj)
  have off (j : Index) (eq : y=F.f j) : False := by
    have jpos := xOut j (eq ▸ xy)
    exact notOld (eq.symm ▸ (jpos.symm ▸ F.edge i))
  refine ⟨off,?_⟩
  have yOut (j : Index) (yj : D.Adj y (F.f j)) : j=i+1 ∨ j=i+2 := by
    have tab : ∀ i j : Index, (j=(i-1)+1 ∨ j=(i-1)+2 ∨ j=(i-1)+3) →
      (j=i+1 ∨ j=i+2 ∨ j=i+3) → j=i+1 ∨ j=i+2 := by decide
    exact tab i j (F.near_three free left xy yj) (F.near_three free mid xy yj)
  rintro ⟨j,yj⟩
  by_cases two : D.Adj y (F.f (i+2))
  · obtain ⟨q,n1,n2,edge⟩ := F.third_neighbor free ind off (i+1) (i+2)
    rcases edge with qy|yq
    · have tab : ∀ i q : Index, i+2=q+1 ∨ i+2=q+2 → q=i ∨ q=i+1 := by decide
      rcases tab i q (F.near_two free qy two) with rfl|eq
      · exact notOld qy
      · exact n1 eq
    · exact (yOut q yq).elim n1 n2
  · have one : j=i+1 := (yOut j yj).resolve_right (fun eq => two (eq ▸ yj))
    have yo : D.Adj y (F.f (i+1)) := one ▸ yj
    obtain ⟨q,n0,n1,edge⟩ := F.third_neighbor free ind off (i-1) (i+1)
    rcases edge with qy|yq
    · have tab : ∀ i q : Index, i+1=q+1 ∨ i+1=q+2 → q=i ∨ q=i-1 := by decide
      rcases tab i q (F.near_two free qy yo) with rfl|eq
      · exact notOld qy
      · exact n0 eq
    · exact (yOut q yq).elim n1 (fun eq => two (eq ▸ yq))

/-- The exchange strictly lowers the global capped potential on the closed set. -/
theorem decreases [DecidableRel D.Adj] (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentFour)
    {x : V} (i : Index) (hx : x∈T) (left : D.Adj (F.f (i-1)) x) (mid : D.Adj (F.f i) x)
    (right : D.Adj x (F.f (i+1))) :
    (F.replace i x hx left right).potential<F.potential := by
  classical
  let G := F.replace i x hx left right
  have atMost (y : V) : G.cap y≤F.cap y := by
    by_cases bad : D.Adj x y ∧ ¬ D.Adj (F.f i) y
    · obtain ⟨off,no⟩ := F.no_new_sender free ind i left mid bad.1 bad.2
      rw [F.cap_two_of_nonsender free ind off no]
      exact Nat.min_le_left ..
    · apply min_le_min_left
      apply Finset.card_le_card
      intro j hj
      have newHit := G.mem_inputs.mp hj
      apply F.mem_inputs.mpr
      by_cases eq : j=i
      · subst j
        by_contra old
        exact bad ⟨by simpa [G,replace] using newHit,old⟩
      · simpa [G,replace,eq] using newHit
  have diff : i-1≠i := (show ∀ i : Index,i-1≠i by decide) i
  have old2 : F.cap x=2 :=
    Nat.min_eq_left (Finset.one_lt_card.mpr ⟨i-1,F.mem_inputs.mpr left,i,F.mem_inputs.mpr mid,diff⟩)
  have cover : G.inputs x ⊆ {i-1} := by
    intro j hj
    have newHit := G.mem_inputs.mp hj
    by_cases eq : j=i
    · subst j
      exact (D.loopless x (by simpa [G,replace] using newHit)).elim
    · have oldHit : D.Adj (F.f j) x := by simpa [G,replace,eq] using newHit
      have tab : ∀ i j : Index,i+1=j+1 ∨ i+1=j+2 → j=i ∨ j=i-1 := by decide
      exact Finset.mem_singleton.mpr ((tab i j (F.near_two free oldHit right)).resolve_left eq)
  have few : (G.inputs x).card≤1 := by simpa using Finset.card_le_card cover
  have strict : G.cap x<F.cap x := by rw [old2]; exact lt_of_le_of_lt ((Nat.min_le_right ..).trans few) (by decide)
  exact Finset.sum_lt_sum (fun y _ => atMost y) ⟨x,hx,strict⟩

def minimal [DecidableRel D.Adj] : Prop := ∀ G : Frame D T,F.potential≤G.potential

theorem exists_min [DecidableRel D.Adj] (non : Nonempty (Frame D T)) : ∃ F : Frame D T,F.minimal := by
  classical
  obtain ⟨F⟩ := non
  have ex : ∃ n : ℕ,∃ F : Frame D T,F.potential=n := ⟨_,F,rfl⟩
  obtain ⟨G,eq⟩ := Nat.find_spec ex
  exact ⟨G,fun A => eq.trans_le (Nat.find_min' ex ⟨A,rfl⟩)⟩

theorem no_double [DecidableRel D.Adj] (minim : F.minimal) (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentFour) {x : V} (i : Index) (hx : x∈T)
    (left : D.Adj (F.f (i-1)) x) (mid : D.Adj (F.f i) x) (right : D.Adj x (F.f (i+1))) : False :=
  (not_lt_of_ge (minim _)) (F.decreases free ind i hx left mid right)

/-- Sendership propagates backwards along an actual edge in the terminal
component. A nonsender predecessor would receive from exactly three consecutive
anchors, forcing its successor into the double-input exchange just excluded. -/
theorem sends_of_step [DecidableRel D.Adj] (minim : F.minimal) (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentFour) {a y : V} (hy : y∈T) (ay : D.Adj a y) (sender : F.sends y) : F.sends a := by
  by_contra no
  obtain ⟨q,yq⟩ := sender
  have off (i : Index) : a≠F.f i := fun eq => no ⟨i+1,eq.symm ▸ F.edge i⟩
  have yoff (i : Index) : y≠F.f i := fun eq => no ⟨i,eq ▸ ay⟩
  have near {i : Index} (ia : D.Adj (F.f i) a) : i=q-1 ∨ i=q-2 ∨ i=q-3 := by
    have tab : ∀ i q : Index, q=i+1 ∨ q=i+2 ∨ q=i+3 → i=q-1 ∨ i=q-2 ∨ i=q-3 := by decide
    exact tab i q (F.near_three free ia ay yq)
  have hitOutside (i j : Index) : ∃ k,k≠i ∧ k≠j ∧ D.Adj (F.f k) a := by
    obtain ⟨k,ki,kj,hk⟩ := F.third_neighbor free ind off i j
    exact ⟨k,ki,kj,hk.resolve_right (fun ha => no ⟨k,ha⟩)⟩
  obtain ⟨k,k2,k3,ka⟩ := hitOutside (q-2) (q-3)
  have e1 : k=q-1 := (near ka).resolve_right (fun h => h.elim k2 k3)
  obtain ⟨j,j1,j2,ja⟩ := hitOutside (q-1) (q-2)
  have e3 : j=q-3 := ((near ja).resolve_left j1).resolve_left j2
  have only (t : Index) (yt : D.Adj y (F.f t)) : t=q := by
    have tab : ∀ q t : Index,(t=(q-1)+1 ∨ t=(q-1)+2 ∨ t=(q-1)+3) →
        (t=(q-3)+1 ∨ t=(q-3)+2 ∨ t=(q-3)+3) → t=q := by decide
    exact tab q t (F.near_three free (e1 ▸ ka) ay yt) (F.near_three free (e3 ▸ ja) ay yt)
  have two {i : Index} (iy : D.Adj (F.f i) y) : i=q-1 ∨ i=q-2 :=
    (show ∀ i q : Index, q=i+1 ∨ q=i+2 → i=q-1 ∨ i=q-2 by decide) i q (F.near_two free iy yq)
  have extra (p : Index) : ∃ j,j≠p ∧ D.Adj (F.f j) y := by
    obtain ⟨j,jp,jq,edge⟩ := F.third_neighbor free ind yoff p q
    exact ⟨j,jp,edge.resolve_right (fun out => jq (only j out))⟩
  obtain ⟨r,r1,ry⟩ := extra (q-1)
  obtain ⟨s,s2,sy⟩ := extra (q-2)
  have ry' : D.Adj (F.f (q-2)) y := (two ry).resolve_left r1 ▸ ry
  have sy' : D.Adj (F.f (q-1)) y := (two sy).resolve_right s2 ▸ sy
  apply F.no_double minim free ind (q-1) hy
  · simpa only [show q-1-1=q-2 by ring] using ry'
  · exact sy'
  · simpa using yq

theorem unique_input [DecidableRel D.Adj] (minim : F.minimal) (free : ¬ D.HasCycleAtMost 6)
    (ind : D.noIndependentFour) {x : V} (hx : x∈T) (sends : F.sends x) {i j : Index}
    (ix : D.Adj (F.f i) x) (jx : D.Adj (F.f j) x) : i=j := by
  obtain ⟨q,xq⟩ := sends
  have two {k : Index} (kx : D.Adj (F.f k) x) : k=q-1 ∨ k=q-2 :=
    (show ∀ k q : Index, q=k+1 ∨ q=k+2 → k=q-1 ∨ k=q-2 by decide) k q (F.near_two free kx xq)
  by_contra ne
  have both : D.Adj (F.f (q-1)) x ∧ D.Adj (F.f (q-2)) x := by
    rcases two ix with rfl|rfl <;> rcases two jx with rfl|rfl <;> first | exact (ne rfl).elim | exact ⟨ix,jx⟩ | exact ⟨jx,ix⟩
  exact F.no_double minim free ind (q-1) hx (by simpa only [show q-1-1=q-2 by ring] using both.2)
    both.1 (by simpa using xq)

end Frame

/-- A genuine heptagon in the sinkless layer: every vertex sends to an anchor,
and no vertex receives from two different anchors. -/
theorem packed_heptagon [Fintype V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj]
    (free : ¬ D.HasCycleAtMost 6) (ind : D.noIndependentFour) (child : ∀ x,∃ y,D.Adj x y) :
    ∃ (T : Finset V) (F : Frame D T), (∀ a,F.sends a) ∧
      ∀ a i j,D.Adj (F.f i) a → D.Adj (F.f j) a → i=j := by
  classical
  obtain ⟨T,ne,closed,reachable⟩ := exists_terminal_reachable_set D
  obtain ⟨F,minim⟩ := Frame.exists_min (cycle_in_closed T ne closed free ind child)
  have allSend (a : V) : F.sends a := by
    by_cases h : a∈T
    · obtain ⟨l,walk⟩ := reachable a h (F.f 0) (F.mem 0)
      induction l generalizing a with
      | nil =>
        change a=F.f 0 at walk
        exact ⟨1,walk.symm ▸ F.edge 0⟩
      | cons y l ih =>
        obtain ⟨ay,tail⟩ := walk
        have hy := closed a h y ay
        exact F.sends_of_step minim free ind hy ay (ih y hy tail)
    · have off (i : Index) : a≠F.f i := fun eq => h (eq.symm ▸ F.mem i)
      obtain ⟨j,_,_,edge⟩ := F.third_neighbor free ind off 0 0
      exact ⟨j,edge.resolve_left (fun ia => h (closed _ (F.mem j) _ ia))⟩
  exact ⟨T,F,allSend,fun a i j ia ja => F.unique_input minim free ind (closed _ (F.mem i) _ ia) (allSend a) ia ja⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
