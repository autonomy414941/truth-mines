module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepIndependenceFour

/-!
# Suppressing two atomic consecutive packets

The paper proof uses a directed chain x → u → b in which the two middle
atoms each have a unique predecessor and the two earlier rows have no other
children. This module checks the graph operation itself without assuming that
the three vertices were produced by a heptagon.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-- The two consecutive singletons that are to be suppressed. -/
structure AtomicNeck (D : Digraph V) (x u b : V) : Prop where
  xu : x ≠ u
  xb : x ≠ b
  ub : u ≠ b
  outX : ∀ t, D.Adj x t ↔ t = u
  inU  : ∀ t, D.Adj t u ↔ t = x
  outU : ∀ t, D.Adj u t ↔ t = b
  inB  : ∀ t, D.Adj t b ↔ t = u

namespace AtomicNeck

variable {x u b : V}

abbrev Kept (u b : V) := {v : V // v ≠ u ∧ v ≠ b}

/-- The initial vertex stays; only u and b are removed. -/
def root (N : AtomicNeck D x u b) : Kept u b := ⟨x,N.xu,N.xb⟩

omit [DecidableEq V] in
private theorem noBack (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6) :
    ¬ D.Adj b x := by
  intro h
  have hw : D.IsWalk x x [u,b,x] := ⟨(N.outX u).2 rfl,(N.outU b).2 rfl,h,rfl⟩
  obtain ⟨c,hc,hle⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) hw
  exact hg ⟨c,hc,hle.trans (by simp)⟩

/-- Replace x's only child by the successors of b, on vertices other than u and b. -/
def suppress (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6) : Digraph (Kept u b) where
  Adj p q := if p = N.root then D.Adj b q.val else D.Adj p.val q.val
  loopless p := by
    split
    next h => subst p; exact N.noBack hg
    next => exact D.loopless _

def after (X p : Kept u b) : List V := if p = X then [u,b] else []

def expanded (X : Kept u b) (l : List (Kept u b)) : List V :=
  l.flatMap fun p => p.val :: after X p

private theorem liftArc (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6)
    {p q : Kept u b} (h : (N.suppress hg).Adj p q) :
    D.IsWalk p.val q.val (after N.root p ++ [q.val]) := by
  by_cases hp : p = N.root
  · subst p
    have he : D.Adj b q.val := by simpa [suppress] using h
    simpa [after,root,Digraph.IsWalk] using
      (show D.Adj x u ∧ D.Adj u b ∧ D.Adj b q.val from ⟨(N.outX u).2 rfl,(N.outU b).2 rfl,he⟩)
  · have he : D.Adj p.val q.val := by simpa [suppress,hp] using h
    simpa [after,hp,Digraph.IsWalk] using he

private theorem liftWalk (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6)
    (p q : Kept u b) (l : List (Kept u b))
    (hw : (N.suppress hg).IsWalk p q (l ++ [q])) :
    D.IsWalk p.val q.val (after N.root p ++ (expanded N.root l ++ [q.val])) := by
  induction l generalizing p with
  | nil => exact N.liftArc hg hw.1
  | cons a l ih =>
    obtain ⟨ha,hrest⟩ := hw
    have both := (N.liftArc hg ha).append (ih a hrest)
    simpa [expanded,List.append_assoc] using both

private theorem length_expanded (X : Kept u b) (l : List (Kept u b)) :
    (expanded X l).length = l.length+2*l.count X := by
  induction l with
  | nil => simp [expanded]
  | cons p l ih =>
    change ((p.val :: after X p) ++ expanded X l).length = _
    rw [List.length_append, ih]
    by_cases hp : p=X
    · subst p
      simp [after,Nat.mul_add]
      omega
    · simp [after,hp]
      omega

/-- A compressed cycle of length ≤4 lifts to a positive walk of length ≤6:
a simple cycle visits the changed row at most once. -/
theorem no_four (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6) :
    ¬ (N.suppress hg).HasCycleAtMost 4 := by
  rintro ⟨c,hc,hc4⟩
  cases c with
  | nil => exact hc
  | cons p l =>
    obtain ⟨hnd,hw⟩ := hc
    have hcount : (p::l).count N.root ≤ 1 := List.nodup_iff_count_le_one.mp hnd _
    have hlen := length_expanded N.root (p::l)
    have hrem : (after N.root p ++ (expanded N.root l ++ [p.val])).length =
        (expanded N.root (p::l)).length := by simp [expanded,Nat.add_comm,Nat.add_left_comm]
    obtain ⟨z,hz,hle⟩ := D.exists_isCycle_le_of_closedWalk rfl
      (by simp) (N.liftWalk hg p p l hw)
    apply hg
    refine ⟨z,hz,hle.trans ?_⟩
    rw [hrem,hlen]
    omega

/-- An independent set after suppression gains u if x is absent and b if x is present.
In particular suppression lowers the permitted independence from four to three. -/
theorem independence_three (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6)
    (h4 : D.independenceAtMostFour) (T : Finset (Kept u b))
    (ht : ∀ p ∈ T, ∀ q ∈ T, ¬ (N.suppress hg).Adj p q) : T.card ≤ 3 := by
  classical
  let E : Kept u b ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have base {p q : Kept u b} (hp : p ∈ T) (hq : q ∈ T) : ¬ D.Adj p.val q.val := by
    by_cases hpx : p=N.root
    · subst p
      intro h
      exact q.property.1 ((N.outX _).1 h)
    · simpa [suppress,hpx] using ht p hp q hq
  by_cases hx : N.root ∈ T
  · have hn : b ∉ T.map E := by
      rintro h; obtain ⟨q,_,hq⟩ := Finset.mem_map.mp h
      exact q.property.2 hq
    have hb := h4 (insert b (T.map E)) (by
      intro a ha z hz
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact D.loopless _
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
          simpa [suppress,E] using ht N.root hx q hq
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact fun h => p.property.1 ((N.inB _).1 h)
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
          exact base hp hq)
    rw [Finset.card_insert_of_notMem hn,Finset.card_map] at hb
    omega
  · have hn : u ∉ T.map E := by
      rintro h; obtain ⟨q,_,hq⟩ := Finset.mem_map.mp h
      exact q.property.1 hq
    have hb := h4 (insert u (T.map E)) (by
      intro a ha z hz
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact D.loopless _
        · obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hz
          exact fun h => q.property.2 ((N.outU _).1 h)
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
        rcases Finset.mem_insert.mp hz with rfl|hz
        · intro h
          exact hx ((Subtype.ext ((N.inU _).1 h) : p=N.root) ▸ hp)
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
          exact base hp hq)
    rw [Finset.card_insert_of_notMem hn,Finset.card_map] at hb
    omega

/-- Inclusion of vertices retained by the compression. -/
def inclusion (u b : V) : Kept u b ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

instance decSuppress [DecidableRel D.Adj] (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6) :
    DecidableRel (N.suppress hg).Adj :=
  fun p q => inferInstanceAs (Decidable (if p=N.root then D.Adj b q.val else D.Adj p.val q.val))

variable [Fintype V] [DecidableRel D.Adj]

/-- Each retained row is exactly an entire old row, including all of its targets. -/
theorem retained_targets (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6) (p : Kept u b) :
    ((N.suppress hg).outNeighbors p).map (inclusion u b) =
      D.outNeighbors (if p=N.root then b else p.val) := by
  classical
  ext t
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    have he := Digraph.mem_outNeighbors.mp hq
    apply Digraph.mem_outNeighbors.mpr
    by_cases hp : p=N.root <;> simpa [suppress,hp,inclusion] using he
  · intro ht
    have he := Digraph.mem_outNeighbors.mp ht
    have nhu : t≠u := by
      intro h; subst t
      have hh := (N.inU _).mp he
      by_cases hp : p=N.root
      · simp [hp,N.xb.symm] at hh
      · apply hp
        apply Subtype.ext
        change p.val=x
        simpa only [ite_eq_right hp] using hh
    have nhb : t≠b := by
      intro h; subst t
      have hh := (N.inB _).mp he
      by_cases hp : p=N.root
      · simp [hp,N.ub.symm] at hh
      · exact p.property.1 (by simpa [hp] using hh)
    let q : Kept u b := ⟨t,nhu,nhb⟩
    refine Finset.mem_map.mpr ⟨q,Digraph.mem_outNeighbors.mpr ?_,rfl⟩
    by_cases hp : p=N.root <;> simpa [suppress,hp,q] using he

/-- Suppressing the atoms preserves the common row mass. -/
theorem common_row_mass (N : AtomicNeck D x u b) (hg : ¬ D.HasCycleAtMost 6)
    (w : V → ℕ) {d : ℕ} (hrow : ∀ z, ∑ y ∈ D.outNeighbors z, w y = d) (p : Kept u b) :
    ∑ q ∈ (N.suppress hg).outNeighbors p, w q.val = d := by
  calc
    _ = ∑ t ∈ ((N.suppress hg).outNeighbors p).map (inclusion u b), w t := by simp [inclusion]
    _ = d := by rw [N.retained_targets hg,hrow]

omit [DecidableRel D.Adj] in
/-- The only deleted weights are those of u and b. -/
theorem total_mass (N : AtomicNeck D x u b) (w : V → ℕ) :
    (∑ p : Kept u b, w p.val) + w u + w b = ∑ z : V, w z := by
  classical
  let S := (Finset.univ : Finset (Kept u b)).map (inclusion u b)
  have memS (t : V) : t ∈ S ↔ t≠u ∧ t≠b := by
    constructor
    · intro ht
      obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp ht
      exact q.property
    · intro ht
      exact Finset.mem_map.mpr ⟨⟨t,ht⟩,Finset.mem_univ _,rfl⟩
  have hu : u∉S := fun h => ((memS _).mp h).1 rfl
  have hb : b∉insert u S := by simp [memS,N.ub.symm]
  have hall : (Finset.univ : Finset V) = insert b (insert u S) := by
    ext t
    by_cases htu : t=u <;> by_cases htb : t=b <;> simp [htu,htb,memS]
  conv_rhs => rw [hall,Finset.sum_insert hb,Finset.sum_insert hu]
  simp [S,inclusion,Nat.add_comm,Nat.add_left_comm]

omit [DecidableRel D.Adj] in
/-- In the application the two deleted atoms have mass d and W≤6d. -/
theorem reduced_total (N : AtomicNeck D x u b) (w : V → ℕ) {d : ℕ}
    (hu : w u=d) (hb : w b=d) (htot : ∑ z : V, w z ≤ 6*d) :
    ∑ p : Kept u b, w p.val ≤ 4*d := by
  have h := N.total_mass w
  rw [hu,hb] at h
  omega

theorem positive_subset_mass_eq {T : Type*} [DecidableEq T] (w : T → ℕ)
    (hw : ∀ t, 0<w t) {A B : Finset T} (hAB : A ⊆ B)
    (hsum : ∑ a ∈ A, w a = ∑ b ∈ B, w b) : A=B := by
  apply Finset.Subset.antisymm hAB
  intro t ht
  by_contra hnot
  have hsub : insert t A ⊆ B := Finset.insert_subset ht hAB
  have hle := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_insert hnot,hsum] at hle
  have hpos := hw t
  omega

/-- Three full rows in consecutive completely joined packets actually give the
two claimed atoms and their unique predecessors. No packet transitivity is
needed here once full rows are distinct and have equal positive mass. -/
theorem from_consecutive_full_rows (w : V → ℕ) (hw : ∀ t, 0<w t) {d : ℕ}
    (row : ∀ t, ∑ q ∈ D.outNeighbors t, w q = d) (unique : Function.Injective D.outNeighbors)
    (hxu : D.Adj x u) (hub : D.Adj u b) (hxb : x≠b)
    (nextU : ∀ t, D.Adj x t → D.outNeighbors u ⊆ D.outNeighbors t)
    (nextB : ∀ t, D.Adj u t → D.outNeighbors b ⊆ D.outNeighbors t) :
    AtomicNeck D x u b ∧ w u=d ∧ w b=d := by
  classical
  have identify (r s : V) (hrs : D.Adj r s)
      (h : ∀ t, D.Adj r t → D.outNeighbors s ⊆ D.outNeighbors t) :
      D.outNeighbors r={s} := by
    ext t; simp only [mem_outNeighbors,Finset.mem_singleton]
    constructor
    · intro ht
      exact (unique (positive_subset_mass_eq w hw (h t ht) ((row s).trans (row t).symm))).symm
    · rintro rfl; exact hrs
  have hx := identify x u hxu nextU
  have hu := identify u b hub nextB
  have wu : w u=d := by simpa [hx] using row x
  have wb : w b=d := by simpa [hu] using row u
  have inc (r a s : V) (hr : D.outNeighbors r={s}) (ws : w s=d) (h : D.Adj a s) :
      a=r := by
    have sub : {s} ⊆ D.outNeighbors a := Finset.singleton_subset_iff.mpr (mem_outNeighbors.mpr h)
    have e := positive_subset_mass_eq w hw sub (by simp [row,ws])
    exact unique (e.symm.trans hr.symm)
  refine ⟨⟨fun h => D.loopless _ (h ▸ hxu),hxb,fun h => D.loopless _ (h ▸ hub),?_,?_,?_,?_⟩,wu,wb⟩
  · intro t; rw [← mem_outNeighbors,hx,Finset.mem_singleton]
  · intro t; exact ⟨inc x t u hx wu,fun h => h ▸ hxu⟩
  · intro t; rw [← mem_outNeighbors,hu,Finset.mem_singleton]
  · intro t; exact ⟨inc u t b hu wb,fun h => h ▸ hub⟩

end AtomicNeck
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
