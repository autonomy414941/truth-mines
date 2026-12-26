module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepColumns
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNeutralPaths

/-!
# The nine-orbit graph and its terminal classes

The directed anchor cycle, its compulsory two-step outputs, the terminal
for each overlapping pair, and the maximum-independent-set covering property
are derived from the actual graph. No skeleton distances are assumed.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

abbrev Index := ZMod 9

variable {V : Type*} {D : Digraph V}

structure Frame (D : Digraph V) where
  f : Index → V
  inj : Function.Injective f
  arcs : ∀ i j, D.Adj (f i) (f j) ↔ j=i+1
  force : ∀ i y, D.Adj (f i) y → D.Adj y (f (i+2))
  near : ∀ i j y, D.Adj (f i) y → D.Adj (f j) y → j=i ∨ j=i+1 ∨ j=i-1

/-- In directed order, the pure nine-orbit meets every requirement of the frame. -/
def frameOfPure {x : Index → V} (hr : PureReturn D x) (inj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i, ∃ y,D.Adj (x i) y) : Frame D := by
  have steps (t : Index) : D.Adj (x 0) (x t) ↔ t∈([4] : List Index) :=
    pure_orbit_steps hr inj hg ind child (by decide) t
  let f := fun i : Index => x (4*i)
  refine ⟨f,inj.comp (show Function.Injective (fun i : Index => 4*i) by decide),?_,?_,?_⟩
  · intro i j
    have table : ∀ i j : Index, 4*j-4*i∈([4] : List Index) ↔ j=i+1 := by decide
    exact ((adj_iff_step hr (4*i) (4*j)).trans (steps _)).trans (table i j)
  · intro i y h
    have eq : ∀ i : Index,4*(i+2)=4*i-1 := by decide
    simpa [f,eq] using hr (4*i) y h
  · intro i j y hi hj
    have h4 := (steps 4).2 (by simp)
    have h := nine_column_steps hr hg h4 hi hj
    have table : ∀ i j : Index, (4*j-4*i=0 ∨ 4*j-4*i=4 ∨ 4*j-4*i=5) → j=i ∨ j=i+1 ∨ j=i-1 :=
      by decide
    exact table _ _ h

namespace Frame

variable (F : Frame D)

def double (i : Index) (y : V) : Prop := D.Adj (F.f i) y ∧ D.Adj (F.f (i+1)) y
def marked (i : Index) : Prop := ∃ y,F.double i y

private theorem forward (i : Index) (n : ℕ) : ∃ l, D.IsWalk (F.f i) (F.f (i+n)) l ∧ l.length=n := by
  induction n with
  | zero => exact ⟨[],by simp [Digraph.IsWalk],rfl⟩
  | succ n ih =>
    obtain ⟨l,hl,len⟩ := ih
    let j := i+(n:Index)
    have step : D.IsWalk (F.f j) (F.f (j+1)) [F.f (j+1)] := ⟨(F.arcs j _).2 rfl,rfl⟩
    refine ⟨l++[F.f (j+1)],?_,by simp [len]⟩
    simpa [j,Nat.cast_succ,add_assoc] using hl.append step

private theorem surround (free : ¬ D.HasCycleAtMost 6) {i j : Index} {l : List V}
    (walk : D.IsWalk (F.f i) (F.f j) l) (ne : l≠[]) : 6<l.length+(i-j).val := by
  obtain ⟨k,hk,len⟩ := F.forward j (i-j).val
  have back : D.IsWalk (F.f j) (F.f i) k := by simpa using hk
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp [ne]) (walk.append back)
  by_contra! short
  exact free ⟨c,hc,cl.trans (by simpa [len] using short)⟩

theorem double_inputs {i j : Index} {y : V} (h : F.double i y) :
    D.Adj (F.f j) y ↔ j=i ∨ j=i+1 := by
  constructor
  · intro hj
    have a := F.near i j y h.1 hj
    have b := F.near (i+1) j y h.2 hj
    have table : ∀ i j : Index, (j=i ∨ j=i+1 ∨ j=i-1) →
        (j=i+1 ∨ j=i+1+1 ∨ j=(i+1)-1) → j=i ∨ j=i+1 := by decide
    exact table _ _ a b
  · rintro (rfl|rfl)
    · exact h.1
    · exact h.2

theorem double_outputs (free : ¬ D.HasCycleAtMost 6) {i j : Index} {y : V} (h : F.double i y)
    (out : D.Adj y (F.f j)) : j=i+2 ∨ j=i+3 ∨ j=i+4 := by
  have a := F.surround free (show D.IsWalk (F.f i) (F.f j) [y,F.f j] from ⟨h.1,out,rfl⟩) (by simp)
  have b := F.surround free (show D.IsWalk (F.f (i+1)) (F.f j) [y,F.f j] from ⟨h.2,out,rfl⟩) (by simp)
  have table : ∀ i j : Index, 6<2+(i-j).val → 6<2+(i+1-j).val → j=i+2 ∨ j=i+3 ∨ j=i+4 := by decide
  exact table _ _ a b

theorem double_off {i : Index} {y : V} (h : F.double i y) (j : Index) : y≠F.f j := by
  rintro rfl
  have lo := (F.arcs _ _).1 h.1
  have hi := (F.arcs _ _).1 h.2
  have no : ∀ i : Index, i+1≠i+1+1 := by decide
  exact no i (lo.symm.trans hi)

/-- A marked pair has an actual terminal vertex of its whole double-input
class. It receives from i,i+1; its mandatory outputs are i+2 and i+3, and
it cannot send to any other vertex with both of the same inputs. -/
theorem terminal_of_mark [Fintype V] (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (i : Index) (hm : F.marked i) :
    ∃ t, F.double i t ∧ D.Adj t (F.f (i+2)) ∧ D.Adj t (F.f (i+3)) ∧
      ∀ y,F.double i y → ¬ D.Adj t y := by
  have diff : ∀ i : Index, i+5≠i+7 ∧ i+7≠i+5+1 ∧ i+5≠i+7+1 := by decide
  obtain ⟨d1,d2,d3⟩ := diff i
  have neutral : D.nonAdjacentPair (F.f (i+5)) (F.f (i+7)) :=
    ⟨F.inj.ne d1,fun e => d2 ((F.arcs _ _).1 e),fun e => d3 ((F.arcs _ _).1 e)⟩
  have separate : ∀ i k : Index, (k=i+5 ∨ k=i+7) →
      ¬(k=i ∨ k=i+1) ∧ ¬(k=i+2 ∨ k=i+3 ∨ k=i+4) := by decide
  have off (y : V) (h : F.double i y) (k : Index) (which : k=i+5 ∨ k=i+7) :
      D.nonAdjacentPair (F.f k) y := by
    obtain ⟨n1,n2⟩ := separate i k which
    exact ⟨(F.double_off h k).symm,fun e => n1 ((F.double_inputs h).1 e),fun e => n2 (F.double_outputs free h e)⟩
  obtain ⟨t,ht,terminal⟩ := neutral_subset_sink neutral free ind (F.double i)
    (fun y hy => ⟨off y hy _ (Or.inl rfl),off y hy _ (Or.inr rfl)⟩) hm
  have eq : ∀ i : Index,i+1+2=i+3 := by decide
  exact ⟨t,ht,F.force _ _ ht.1,eq i ▸ F.force _ _ ht.2,terminal⟩

/-- The actual overlap mask has no three marked starts spaced by three. -/
theorem no_three_marks (free : ¬ D.HasCycleAtMost 6) (i : Index)
    (h1 : F.marked i) (h2 : F.marked (i+3)) (h3 : F.marked (i+6)) : False := by
  have skip (j : Index) (h : F.marked j) : ∃ t,D.Adj (F.f j) t ∧ D.Adj t (F.f (j+3)) := by
    obtain ⟨t,ht⟩ := h
    have eq : ∀ j : Index, j+1+2=j+3 := by decide
    exact ⟨t,ht.1,eq j ▸ F.force _ _ ht.2⟩
  obtain ⟨p,ip,pj⟩ := skip i h1
  obtain ⟨q,jq,qk⟩ := skip (i+3) h2
  obtain ⟨r,kr,ri⟩ := skip (i+6) h3
  have e1 : ∀ i : Index, i+3+3=i+6 := by decide
  have e2 : ∀ i : Index, i+6+3=i := by decide
  have w : D.IsWalk (F.f i) (F.f i) [p,F.f (i+3),q,F.f (i+6),r,F.f i] :=
    ⟨ip,pj,jq,e1 i ▸ qk,kr,e2 i ▸ ri,rfl⟩
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) w
  exact free ⟨c,hc,cl.trans (by simp)⟩

/-- An arbitrary non-anchor must be adjacent to at least one anchor of each
stable four-set. This is the graph source of the coverage condition in the
nine-orbit terminal certificates. -/
theorem covers_four (ind : D.independenceAtMostFour) {y : V} (off : ∀ q,y≠F.f q) (r : Index) :
    ∃ j : Fin 4, D.Adj (F.f (r+2*j.val)) y ∨ D.Adj y (F.f (r+2*j.val)) := by
  classical
  by_contra! no
  let slot := fun j : Fin 4 => r+2*(j.val : Index)
  have unique : Function.Injective slot := by
    intro a b eq
    have cancel : (2:Index)*a.val=2*b.val := add_left_cancel eq
    have table : ∀ a b : Fin 4, (2:Index)*a.val=2*b.val → a=b := by decide
    exact table _ _ cancel
  let T := Finset.univ.image (fun j => F.f (slot j))
  have notmem : y∉T := by
    intro h
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    exact off _ e.symm
  have card : T.card=4 := by
    exact (Finset.card_image_of_injective _ (F.inj.comp unique)).trans (by simp)
  have independent (a b : Fin 4) : ¬ D.Adj (F.f (slot a)) (F.f (slot b)) := by
    intro h
    have e := (F.arcs _ _).1 h
    have table : ∀ r : Index, ∀ a b : Fin 4, r+2*(b.val : Index)≠r+2*(a.val : Index)+1 := by decide
    exact table r a b e
  have bound := ind (insert y T) (by
    intro a ha b hb h
    rcases Finset.mem_insert.mp ha with rfl|ha
    · rcases Finset.mem_insert.mp hb with rfl|hb
      · exact D.loopless _ h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
        exact (no j).2 h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (no i).1 h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
        exact independent i j h)
  rw [Finset.card_insert_of_notMem notmem,card] at bound
  omega

end Frame
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
