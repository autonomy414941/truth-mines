module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepColumns
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepFourteen

/-!
# A fourteen-anchor pure orbit is impossible

The finite parity packing is applied to marks extracted from the actual graph.
Each mark yields an actual two-edge shortcut, so opposite-parity exclusions
are consequences of girth. Six whole rows are disjoint and miss an anchor.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V}

/-- Strict weighted packing: disjoint full rows missing one positive vertex. -/
theorem strict_mass_of_disjoint_rows {I : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (rows : I → Finset V) (w : V → ℕ) {d : ℕ} (hrows : ∀ i, d≤∑ y ∈ rows i, w y)
    (dis : ∀ (i j : I) (y : V), y∈rows i → y∈rows j → i=j)
    (v : V) (miss : ∀ i, v∉rows i) (pos : 0<w v) :
    Fintype.card I * d < ∑ y : V, w y := by
  classical
  let w' := fun y => if y=v then 0 else w y
  have rr (i : I) : d≤∑ y ∈ rows i, w' y := by
    apply (hrows i).trans_eq
    apply Finset.sum_congr rfl
    intro y hy
    have h : y≠v := fun e => miss i (e ▸ hy)
    simp [w',h]
  have count := column_mass_count rows w' rr (c:=1) (by
    intro y
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact dis i j y (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have split : (∑ y : V, w' y) + w v = ∑ y : V, w y := by
    calc
      _ = ∑ y : V, (w' y + if y=v then w v else 0) := by simp [Finset.sum_add_distrib]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : y=v <;> simp [w',h]
  simp only [one_mul] at count
  omega

namespace Fourteen

def R (D : Digraph V) (n : ℕ) (a b : V) : Prop := ∃ l, l.length=n ∧ D.IsWalk a b l

private theorem R.trans {a b c : V} {n m : ℕ} (h : R D n a b) (k : R D m b c) :
    R D (n+m) a c := by
  obtain ⟨p,hp,wp⟩ := h
  obtain ⟨q,hq,wq⟩ := k
  exact ⟨p++q,by simp [hp,hq],wp.append wq⟩

private theorem R.forbid {a : V} (free : ¬ D.HasCycleAtMost 6) (h : R D 6 a a) : False := by
  obtain ⟨l,hl,hw⟩ := h
  obtain ⟨c,hc,hle⟩ := D.exists_isCycle_le_of_closedWalk rfl (by intro e; simp [e] at hl) hw
  exact free ⟨c,hc,hle.trans hl.le⟩

def parity (b : Bool) (i : Fin 7) : ZMod 14 :=
  2 * (i.val : ZMod 14) + if b then 1 else 0

private theorem parity_succ : ∀ b i, parity b (i+1)=parity b i+2 := by decide

private theorem blocked_diff : ∀ i j : Fin 7, Blocked i j →
    parity true j=parity false i+5 ∨ parity true j=parity false i+7 ∨
    parity true j=parity false i+9 := by decide

private theorem same_parity : ∀ b i j, let t := 9*parity b j-9*parity b i
    (t=0 ∨ t=4 ∨ t=5 ∨ t=9 ∨ t=10) → i=j ∨ j=i+1 ∨ i=j+1 := by decide

private theorem directed_steps : ∀ i j : ZMod 14,
    9*j-9*i ∈ ([4,9] : List (ZMod 14)) ↔ j=i+1 ∨ j=i+2 := by decide

private theorem parity_only : ∀ b i z, parity b z+1=parity b i+1 ∨
    parity b z+1=parity b i+2 → i=z := by decide

def Mark (D : Digraph V) (f : ZMod 14 → V) (i : ZMod 14) : Prop :=
  ∃ y, D.Adj (f i) y ∧ D.Adj (f (i+2)) y

private theorem not_blocked {f : ZMod 14 → V} (free : ¬ D.HasCycleAtMost 6)
    (step : ∀ i, D.Adj (f i) (f (i+2)))
    (jump : ∀ i, Mark D f i → R D 2 (f i) (f (i+5)))
    {p q : ZMod 14} (hp : Mark D f p) (hq : Mark D f q)
    (diff : q=p+5 ∨ q=p+7 ∨ q=p+9) : False := by
  let F := fun k : ZMod 14 => f (p+k)
  have edge (k : ZMod 14) : R D 1 (F k) (F (k+2)) :=
    ⟨[F (k+2)],rfl,by exact ⟨by simpa [F,add_assoc] using step (p+k),rfl⟩⟩
  have skip (k : ZMod 14) (h : Mark D f (p+k)) : R D 2 (F k) (F (k+5)) := by
    simpa [F,add_assoc] using jump (p+k) h
  have j0 := skip 0 (by simpa using hp)
  rcases diff with rfl|rfl|rfl
  · exact R.forbid free (j0.trans ((skip 5 hq).trans ((edge 10).trans (edge 12))))
  · exact R.forbid free (j0.trans ((edge 5).trans ((skip 7 hq).trans (edge 12))))
  · exact R.forbid free (j0.trans ((edge 5).trans ((edge 7).trans (skip 9 hq))))

/-- Excludes order fourteen in the original weighted graph; no terminal mask or
incidence hypothesis is assumed. -/
theorem no_pure_orbit [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : ZMod 14 → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ i, ∃ y, D.Adj (x i) y)
    (w : V → ℕ) (pos : ∀ y, 0<w y) {d : ℕ}
    (rows : ∀ i, d≤∑ y ∈ D.outNeighbors (x i), w y)
    (total : ∑ y : V, w y ≤ 6*d) : False := by
  classical
  have steps (t : ZMod 14) : D.Adj (x 0) (x t) ↔ t∈([4,9] : List (ZMod 14)) :=
    pure_orbit_steps hr hinj hg h4 child (by decide) t
  let f := fun i : ZMod 14 => x (9*i)
  have arcs (i j : ZMod 14) : D.Adj (f i) (f j) ↔ j=i+1 ∨ j=i+2 :=
    ((adj_iff_step hr (9*i) (9*j)).trans (steps _)).trans (directed_steps i j)
  have ret (i : ZMod 14) (y : V) (h : D.Adj (f i) y) : D.Adj y (f (i+3)) := by
    have eq : (9:ZMod 14)*(i+3)=9*i-1 := by
      have c : (9:ZMod 14)*3=(-1) := by decide
      rw [mul_add,c,sub_eq_add_neg]
    simpa [f,eq] using hr (9*i) y h
  have jump (i : ZMod 14) (h : Mark D f i) : R D 2 (f i) (f (i+5)) := by
    obtain ⟨y,hi,hj⟩ := h
    have ret' := ret (i+2) y hj
    have eq : i+2+3=i+(5 : ZMod 14) := by ring
    exact ⟨[y,f (i+5)],rfl,hi,eq ▸ ret',rfl⟩
  let marks := fun b i => Mark D f (parity b i)
  have blocked : ∀ i j, marks false i → marks true j → ¬ Blocked i j := by
    intro i j he ho hb
    exact not_blocked hg (fun k => (arcs k (k+2)).2 (Or.inr rfl)) jump he ho (blocked_diff i j hb)
  obtain ⟨T,hT,choice⟩ := six_on_one_parity _ _ blocked
  have finish (b : Bool) (keep : ∀ i∈T, i+1∈T → ¬ marks b i) : False := by
    have notfull : T≠Finset.univ := by intro h; simp [h] at hT
    have omitted : ∃ z, z∉T := by
      by_contra! hall
      exact notfull (Finset.eq_univ_of_forall hall)
    obtain ⟨z,hz⟩ := omitted
    let rowset := fun i : T => D.outNeighbors (f (parity b i.val))
    have ne (i j : T) (y : V) (hi : y∈rowset i) (hj : y∈rowset j) : i=j := by
      have hi' : D.Adj (f (parity b i.val)) y := mem_outNeighbors.mp hi
      have hj' : D.Adj (f (parity b j.val)) y := mem_outNeighbors.mp hj
      have near := fourteen_column_steps hr hg (fun t ht => (steps t).2 ht) hi' hj'
      obtain h|h|h := same_parity b i.val j.val near
      · exact Subtype.ext h
      · exfalso
        apply keep i i.property (h ▸ j.property)
        exact ⟨y,hi',by simpa [h,parity_succ] using hj'⟩
      · exfalso
        apply keep j j.property (h ▸ i.property)
        exact ⟨y,hj',by simpa [h,parity_succ] using hi'⟩
    let missed := f (parity b z+1)
    have missing (i : T) : missed∉rowset i := by
      intro h
      have ch := (arcs (parity b i.val) (parity b z+1)).1 (mem_outNeighbors.mp h)
      exact hz ((parity_only b i.val z ch) ▸ i.property)
    have count := strict_mass_of_disjoint_rows rowset w (fun i => rows (9*parity b i.val))
      ne missed missing (pos missed)
    simpa [Fintype.card_coe,hT,not_lt_of_ge total] using count
  rcases choice with he|ho
  · exact finish false he
  · exact finish true ho

end Fourteen

/-- Above eight, only a nine-orbit can survive in the putative weighted model. -/
theorem only_nine_large_pure_orbit {m : ℕ} [NeZero m] [Fintype V] [DecidableEq V]
    [DecidableRel D.Adj] {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ i, ∃ y, D.Adj (x i) y) (hm : 9≤m)
    (w : V → ℕ) (pos : ∀ y, 0<w y) {d : ℕ} (hd : 0<d)
    (hrow : ∀ i, d≤∑ y ∈ D.outNeighbors (x i), w y) (total : ∑ y : V, w y ≤ 6*d) : m=9 := by
  rcases weighted_pure_orders hr hinj hg h4 child hm w hd hrow total with h|h
  · exact h
  · subst m
    exact (Fourteen.no_pure_orbit hr hinj hg h4 child w pos hrow total).elim

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
