module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMixed
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepFourteenGraph
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Extract a genuine periodic chain of pure sinks

The existence of a neutral-layer sink at each root is a separate geometric
claim. Once it holds, either an actual mixed pair exists or the chosen pure
successors contain an injectively indexed orbit. Short returns and whole-row
bounds then reduce the possible orders.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

def HasNeutralSinkAt (D : Digraph V) (v : V) : Prop :=
  ∃ z, D.nonAdjacentPair v z ∧ ∀ y, D.nonAdjacentPair v y → ¬ D.Adj z y

private theorem periodic_index [Finite V] [Nonempty V] (f : V → V) :
    ∃ m : ℕ, 0<m ∧ ∃ x : ZMod m → V, Function.Injective x ∧ ∀ i, x (i+1)=f (x i) := by
  classical
  let a := Classical.choice ‹Nonempty V›
  obtain ⟨m,n,he,hn⟩ : ∃ m n : ℕ, f^[m] a=f^[n] a ∧ m≠n := by
    simpa [Function.Injective] using not_injective_infinite_finite (f^[·] a)
  have periodic {i j : ℕ} (hij : i<j) (eq : f^[i] a=f^[j] a) :
      f^[i] a ∈ Function.periodicPts f := by
    apply Function.mk_mem_periodicPts (n:=j-i) (by omega)
    change f^[j-i] (f^[i] a)=f^[i] a
    rw [←Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact eq.symm
  have nonempty : ∃ p, p∈Function.periodicPts f := by
    rcases lt_or_gt_of_ne hn with lt|gt
    · exact ⟨_,periodic lt he⟩
    · exact ⟨_,periodic gt he.symm⟩
  obtain ⟨p,hp⟩ := nonempty
  let k := Function.minimalPeriod f p
  have hk : 0<k := Function.minimalPeriod_pos_of_mem_periodicPts hp
  letI : NeZero k := ⟨hk.ne'⟩
  let x := fun i : ZMod k => f^[i.val] p
  refine ⟨k,hk,x,?_,?_⟩
  · intro i j eq
    exact ZMod.val_injective k
      ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j)).mp eq)
  · intro i
    have repr : i+1=((i.val+1 : ℕ):ZMod k) := by simp
    change f^[(i+1).val] p = f (f^[i.val] p)
    rw [repr,ZMod.val_natCast]
    exact (Function.iterate_mod_minimalPeriod_eq (f:=f) (x:=p) (n:=i.val+1)).trans
      (Function.iterate_succ_apply' f i.val p)

/-- The dichotomy is derived on the input graph; no given list of successive
pure vertices or a mixed pair is assumed. -/
theorem mixed_or_pure_orbit [Fintype V] [Nonempty V] (sink : ∀ v, HasNeutralSinkAt D v) :
    (∃ v z, MixedPair D v z) ∨
      ∃ m : ℕ, 0<m ∧ ∃ x : ZMod m → V, Function.Injective x ∧ PureReturn D x := by
  classical
  by_cases mixed : ∃ v z, MixedPair D v z
  · exact Or.inl mixed
  right
  have choosePure (v : V) : ∃ z, ∀ y, D.Adj z y → D.Adj y v := by
    obtain ⟨z,vz,term⟩ := sink v
    refine ⟨z,fun y zy => ?_⟩
    by_contra yv
    have vy : ¬ D.Adj v y := fun h => mixed ⟨v,z,vz,term,y,h,zy⟩
    have ne : v≠y := fun e => vz.2.2 (e ▸ zy)
    exact term y ⟨ne,vy,yv⟩ zy
  choose f pure using choosePure
  obtain ⟨m,hm,x,inj,next⟩ := periodic_index f
  refine ⟨m,hm,x,inj,?_⟩
  intro i y hi
  apply pure (x (i-1)) y
  have eq : x i=f (x (i-1)) := by simpa using next (i-1)
  rwa [←eq]

variable {m : ℕ} [NeZero m]

private theorem backward_path {x : ZMod m → V} (hr : PureReturn D x)
    (child : ∀ i, ∃ y, D.Adj (x i) y) (i : ZMod m) (k : ℕ) :
    ∃ l, D.IsWalk (x i) (x (i-(k:ZMod m))) l ∧ l.length=2*k := by
  induction k with
  | zero => exact ⟨[],by simp [Digraph.IsWalk],rfl⟩
  | succ k ih =>
    obtain ⟨l,hl,ln⟩ := ih
    obtain ⟨y,hy⟩ := child (i-k)
    have back := hr (i-k) y hy
    have close : D.IsWalk (x (i-k)) (x (i-k-1)) [y,x (i-k-1)] := ⟨hy,back,rfl⟩
    refine ⟨l++[y,x (i-k-1)],?_,by simp [ln]; omega⟩
    simpa [Nat.cast_succ,sub_add_eq_sub_sub] using hl.append close

theorem pure_order_ge_four {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (child : ∀ i, ∃ y, D.Adj (x i) y) : 4≤m := by
  obtain ⟨l,hw,hl⟩ := backward_path hr child 0 m
  have closed : D.IsWalk (x 0) (x 0) l := by simpa using hw
  have hm := NeZero.ne m
  have ne : l≠[] := fun h => by simp [h] at hl; omega
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl ne closed
  by_contra! small
  exact hg ⟨c,hc,by omega⟩

/-- Closing a positive walk between anchors with the forced backward
two-edge moves gives a restriction on its actual endpoint. -/
theorem orbit_route_bound {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (child : ∀ i, ∃ y,D.Adj (x i) y)
    {i j : ZMod m} {l : List V} (walk : D.IsWalk (x i) (x j) l) (pos : l≠[]) :
    6<l.length+2*(j-i).val := by
  obtain ⟨k,hk,hn⟩ := backward_path hr child j (j-i).val
  have back : D.IsWalk (x j) (x i) k := by simpa using hk
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp [pos]) (walk.append back)
  by_contra! short
  exact hg ⟨c,hc,cl.trans (by simpa [hn] using short)⟩

private theorem card_le_four_of_empty_steps {x : ZMod m → V} (hr : PureReturn D x)
    (inj : Function.Injective x) (ind : D.independenceAtMostFour)
    (none : ∀ t, ¬ D.Adj (x 0) (x t)) : m≤4 := by
  classical
  have bound := ind (Finset.univ.image x) (by
    intro a ha b hb h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact none (j-i) ((adj_iff_step hr i j).mp h))
  simpa [Finset.card_image_of_injective _ inj,ZMod.card] using bound

/-- With at most six orbit positions, repeating any increment m times makes
a forbidden closed walk. In particular all four anchors in the remaining
small case are independent. -/
theorem no_step_below_seven {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (hm : m≤6) (t : ZMod m) : ¬ D.Adj (x 0) (x t) := by
  intro step
  have K := graph_word_rules hr hg
  have nonzero := NeZero.ne m
  apply K.nozero (List.replicate m t)
  · intro emp
    have h := congrArg List.length emp
    simp at h
    omega
  · simpa using hm
  · intro r hr'
    simpa [List.eq_of_mem_replicate hr'] using step
  · simp [List.sum_replicate,nsmul_eq_mul]

def Eligible {m : ℕ} (t : ZMod m) : Prop :=
  t∉([0,1,2] : List (ZMod m)) ∧ (-1-t)∉([0,1,2] : List (ZMod m))

private theorem eligible_of_step {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (child : ∀ i,∃ y,D.Adj (x i) y)
    {t} (edge : D.Adj (x 0) (x t)) : Eligible t := by
  obtain ⟨n1,n2⟩ := no_forward_one_two hr hg child
  have n (q : ZMod m) (h : D.Adj (x 0) (x q)) : q∉([0,1,2] : List (ZMod m)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl)
    · exact D.loopless _ h
    · exact n1 h
    · exact n2 h
  exact ⟨n _ edge,n _ (step_reflection hr edge)⟩

private theorem no_eight {x : ZMod 8 → V} (hr : PureReturn D x) (inj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i,∃ y,D.Adj (x i) y) : False := by
  have K := graph_word_rules hr hg
  have n4 (e : D.Adj (x 0) (x 4)) : False :=
    K.nozero [4,4] (by decide) (by decide) (by simpa using e) (by decide)
  have allowed : ∀ t : ZMod 8, Eligible t → t=3 ∨ t=4 := by unfold Eligible; decide
  have bound := card_le_four_of_empty_steps hr inj ind (by
    intro t e
    rcases allowed t (eligible_of_step hr hg child e) with rfl|rfl
    · have refl := K.reflection e
      have eq : (-1-3 : ZMod 8)=4 := by decide
      exact n4 (eq ▸ refl)
    · exact n4 e)
  omega

private theorem no_seven [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : ZMod 7 → V} (hr : PureReturn D x) (inj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i,∃ y,D.Adj (x i) y)
    (w : V → ℕ) {d : ℕ} (hd : 0<d)
    (row : ∀ i, d≤∑ j∈D.outNeighbors (x i),w j) (total : ∑ j,w j ≤ 6*d) : False := by
  have allowed : ∀ t : ZMod 7, Eligible t → t=3 := by unfold Eligible; decide
  have e : D.Adj (x 0) (x 3) := by
    by_contra n
    have bound := card_le_four_of_empty_steps hr inj ind (by
      intro t h
      have eq := allowed t (eligible_of_step hr hg child h)
      exact n (eq ▸ h))
    omega
  have count := column_mass_count (fun i => D.outNeighbors (x i)) w row (c:=1) (by
    intro y
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact seven_column_injective hr hg e (mem_outNeighbors.mp (Finset.mem_filter.mp hi).2)
      (mem_outNeighbors.mp (Finset.mem_filter.mp hj).2))
  simp only [ZMod.card,one_mul] at count
  omega

/-- This order classification has no lower-order restriction: only four
and nine can survive with actual positive regular weights. -/
theorem only_four_or_nine_pure_order [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : ZMod m → V} (hr : PureReturn D x) (inj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i,∃ y,D.Adj (x i) y)
    (w : V → ℕ) (pos : ∀ i,0<w i) {d : ℕ} (hd : 0<d)
    (row : ∀ i, d≤∑ j∈D.outNeighbors (x i),w j) (total : ∑ j,w j ≤ 6*d) : m=4 ∨ m=9 := by
  have lower := pure_order_ge_four hr hg child
  by_cases big : 9≤m
  · exact Or.inr (only_nine_large_pure_orbit hr inj hg ind child big w pos hd row total)
  by_cases small : m≤6
  · have upper := card_le_four_of_empty_steps hr inj ind (no_step_below_seven hr hg small)
    exact Or.inl (by omega)
  have ends : m=7 ∨ m=8 := by omega
  rcases ends with rfl|rfl
  · exact (no_seven hr inj hg ind child w hd row total).elim
  · exact (no_eight hr inj hg ind child).elim

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
