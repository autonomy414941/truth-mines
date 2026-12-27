module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepOrbit
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepMinimalSupport

/-!
# Exclude the four-anchor pure cycle with four primary rows and two terminal rows

The proof chooses one unmarked terminal from each opposite pair. It never
assumes full-row disjointness, packet purity beyond the original orbit, or an
outgoing anchor for an arbitrary outsider.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Four

variable {V : Type*} {D : Digraph V}

abbrev Z := ZMod 4

private theorem cancel {a b : Z} (h : a-1=b-1) : a=b := by simpa using h

def Shortcut (D : Digraph V) (x : Z → V) (i : Z) : Prop :=
  ∃ l, l.length=3 ∧ D.IsWalk (x i) (x (i-2)) l

private theorem opposite_shortcuts {x : Z → V} (free : ¬ D.HasCycleAtMost 6) (i : Z)
    (a : Shortcut D x i) (b : Shortcut D x (i-2)) : False := by
  obtain ⟨l,hl,hw⟩ := a
  obtain ⟨k,hk,kw⟩ := b
  have wrap : ∀ i : Z, i-2-2=i := by decide
  have back : D.IsWalk (x (i-2)) (x i) k := by simpa [wrap] using kw
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl
    (by intro emp; have e := congrArg List.length emp; simp [hl,hk] at e) (hw.append back)
  exact free ⟨c,hc,cl.trans (by simp [hl,hk])⟩

set_option maxHeartbeats 650000 in
/-- No pure four-orbit survives in the normalized weighted graph. -/
theorem no_pure_orbit [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : Z → V} (hr : PureReturn D x) (inj : Function.Injective x)
    (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i, ∃ y,D.Adj (x i) y)
    (w : V → ℕ) (pos : ∀ v,0<w v) {d : ℕ}
    (row : ∀ v,d≤∑ a∈D.outNeighbors v,w a) (total : ∑ a,w a≤6*d) : False := by
  classical
  have stable (i j : Z) : ¬ D.Adj (x i) (x j) :=
    fun h => no_step_below_seven hr free (by decide) _ ((adj_iff_step hr i j).mp h)
  have two {i j : Z} {a : V} (ia : D.Adj (x i) a) (aj : D.Adj a (x j)) : j=i-1 := by
    have bound := orbit_route_bound hr free child
      (show D.IsWalk (x i) (x j) [a,x j] from ⟨ia,aj,rfl⟩) (by simp)
    have table : ∀ i j : Z, 6<2+2*(j-i).val → j=i-1 := by decide
    exact table i j bound
  have three {i j : Z} {a b : V} (ia : D.Adj (x i) a) (ab : D.Adj a b) (bj : D.Adj b (x j)) :
      j=i-1 ∨ j=i-2 := by
    have bound := orbit_route_bound hr free child
      (show D.IsWalk (x i) (x j) [a,b,x j] from ⟨ia,ab,bj,rfl⟩) (by simp)
    have table : ∀ i j : Z, 6<3+2*(j-i).val → j=i-1 ∨ j=i-2 := by decide
    exact table i j bound
  have unique_input {i j : Z} {a : V} (ia : D.Adj (x i) a) (ja : D.Adj (x j) a) : i=j :=
    cancel (two ja (hr i a ia))
  have roots (i j : Z) (ij : i≠j) : D.nonAdjacentPair (x i) (x j) :=
    ⟨inj.ne ij,stable i j,stable j i⟩
  have unaffected (i k : Z) (ki : k≠i) (kp : k≠i-1) (a : V) (ia : D.Adj (x i) a) :
      D.nonAdjacentPair (x k) a := by
    refine ⟨fun h => stable i k (h ▸ ia),fun ka => ki (unique_input ka ia),fun ak => kp (two ia ak)⟩
  have geometric : ∀ i : Z, i+1≠i+2 ∧ i+1≠i ∧ i+1≠i-1 ∧ i+2≠i ∧ i+2≠i-1 := by decide
  have chooseTerminal (i : Z) : ∃ t, D.Adj (x i) t ∧ ∀ a,D.Adj (x i) a → ¬ D.Adj t a := by
    obtain ⟨h0,h1,h2,h3,h4⟩ := geometric i
    exact neutral_subset_sink (roots _ _ h0) free ind (D.Adj (x i))
      (fun a h => ⟨unaffected i _ h1 h2 a h,unaffected i _ h3 h4 a h⟩) (child i)
  choose t ht terminal using chooseTerminal
  have outside_anchor {y : V} (notA : ∀ k,y≠x k) (notP : ∀ k,¬ D.Adj (x k) y) :
      ∃ k,D.Adj y (x k) := by
    by_contra! no
    let A := Finset.univ.image x
    have off : y∉A := by
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      exact notA i eq.symm
    have card : A.card=4 := by simp [A,Finset.card_image_of_injective _ inj,ZMod.card]
    have bound := ind (insert y A) (by
      intro a ha b hb h
      rcases Finset.mem_insert.mp ha with rfl|ha
      · rcases Finset.mem_insert.mp hb with rfl|hb
        · exact D.loopless _ h
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
          exact no i h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        rcases Finset.mem_insert.mp hb with rfl|hb
        · exact notP i h
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
          exact stable i j h)
    rw [Finset.card_insert_of_notMem off,card] at bound
    omega
  have term_to_packet {i j : Z} {a : V} (ta : D.Adj (t i) a) (ja : D.Adj (x j) a) : j=i-1 := by
    have back := hr j a ja
    rcases three (ht i) ta back with eq|eq
    · have ji := cancel eq
      exact (terminal i a (ji ▸ ja) ta).elim
    · have table : ∀ i j : Z, j-1=i-2 → j=i-1 := by decide
      exact table i j eq
  have shortcut_packet {i j : Z} {a : V} (ta : D.Adj (t i) a) (ja : D.Adj (x j) a) :
      Shortcut D x i := by
    have ij := term_to_packet ta ja
    have h := hr j a ja
    have tble : ∀ i j : Z, j=i-1 → j-1=i-2 := by decide
    have ba : D.Adj a (x (i-2)) := (tble i j ij) ▸ h
    exact ⟨[t i,a,x (i-2)],rfl,ht i,ta,ba,rfl⟩
  have shortcut_shared {i j : Z} (ne : i≠j) {y : V} (iy : D.Adj (t i) y) (jy : D.Adj (t j) y) :
      Shortcut D x i ∨ Shortcut D x j := by
    have notA (k : Z) : y≠x k := by
      rintro rfl
      exact ne (cancel ((two (ht i) iy).symm.trans (two (ht j) jy)))
    have notP (k : Z) : ¬ D.Adj (x k) y := fun ky =>
      ne (cancel ((term_to_packet iy ky).symm.trans (term_to_packet jy ky)))
    obtain ⟨k,yk⟩ := outside_anchor notA notP
    have short (a : Z) (h : D.Adj (t a) y) (eq : k=a-2) : Shortcut D x a :=
      ⟨[t a,y,x (a-2)],rfl,ht a,h,eq ▸ yk,rfl⟩
    rcases three (ht i) iy yk with e1|e1
    · rcases three (ht j) jy yk with e2|e2
      · exact (ne (cancel (e1.symm.trans e2))).elim
      · exact Or.inr (short j jy e2)
    · exact Or.inl (short i iy e1)
  have even : ∃ i : Z, (i=0 ∨ i=2) ∧ ¬ Shortcut D x i := by
    by_cases h : Shortcut D x 0
    · exact ⟨2,Or.inr rfl,fun k => opposite_shortcuts free 0 h (by simpa only [show (0:Z)-2=2 by decide] using k)⟩
    · exact ⟨0,Or.inl rfl,h⟩
  have odd : ∃ j : Z, (j=1 ∨ j=3) ∧ ¬ Shortcut D x j := by
    by_cases h : Shortcut D x 1
    · exact ⟨3,Or.inr rfl,fun k => opposite_shortcuts free 1 h (by simpa only [show (1:Z)-2=3 by decide] using k)⟩
    · exact ⟨1,Or.inl rfl,h⟩
  obtain ⟨i,ii,keep_i⟩ := even
  obtain ⟨j,jj,keep_j⟩ := odd
  have ij : i≠j := by rcases ii with rfl|rfl <;> rcases jj with rfl|rfl <;> decide
  let chosen : Bool → Z := fun b => if b then j else i
  have inject : Function.Injective chosen := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (ij eq).elim
    · exact (ij eq.symm).elim
    · rfl
  have safe (b : Bool) : ¬ Shortcut D x (chosen b) := by cases b <;> assumption
  let src : Z ⊕ Bool → V := Sum.elim x (fun b => t (chosen b))
  have dis (a b : Z ⊕ Bool) (y : V) (ha : D.Adj (src a) y) (hb : D.Adj (src b) y) : a=b := by
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg Sum.inl (unique_input ha hb)
    · exact (safe b (shortcut_packet hb ha)).elim
    · exact (safe a (shortcut_packet ha hb)).elim
    · by_cases same : chosen a=chosen b
      · exact congrArg Sum.inr (inject same)
      · exact ((shortcut_shared same ha hb).elim (safe a) (safe b)).elim
  have omitted : ∀ i j : Z, ∃ k : Z, k≠i-1 ∧ k≠j-1 := by decide
  obtain ⟨k,ki,kj⟩ := omitted i j
  have miss (a : Z ⊕ Bool) : ¬ D.Adj (src a) (x k) := by
    rcases a with a|a
    · exact stable a k
    · cases a
      · exact fun h => ki (two (ht i) h)
      · exact fun h => kj (two (ht j) h)
  have count := strict_mass_of_disjoint_rows (fun i => D.outNeighbors (src i)) w (fun i => row (src i))
    (fun a b y ha hb => dis a b y (mem_outNeighbors.mp ha) (mem_outNeighbors.mp hb))
    (x k) (fun a h => miss a (mem_outNeighbors.mp h)) (pos _)
  simp only [Fintype.card_sum,ZMod.card,Fintype.card_bool] at count
  omega

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Four
namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

/-- Every *ordinary* counterexample yields an induced positive-weighted one
exhibiting one of three precise phenomena. Only the nine-cycle terminal geometry
remains in the pure alternative; no assumptions about the existence of a sink
or a pure chain on the original graph are supplied. -/
theorem ordinary_counterexample_alternatives {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {d : ℕ} (md : D.HasMinOutDegree d)
    (count : Fintype.card V≤6*d) (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour) :
    ∃ S : Finset V, S.Nonempty ∧ Normalization.regularInducedWitness D S ∧
      let G := D.induce fun v => v∈S
      (∃ v, ¬ HasNeutralSinkAt G v) ∨ (∃ v z, MixedPair G v z) ∨
        ∃ x : ZMod 9 → S, Function.Injective x ∧ PureReturn G x := by
  classical
  obtain ⟨S,hS,girth,alpha,reg⟩ := Normalization.regular_induced_counterexample D md count free ind
  refine ⟨S,hS,reg,?_⟩
  let G := D.induce fun a => a∈S
  letI : DecidableRel G.Adj := Normalization.inducedDecision D S
  have _inst : Nonempty S := by obtain ⟨a,ha⟩ := hS; exact ⟨⟨a,ha⟩⟩
  by_cases all : ∀ v, HasNeutralSinkAt G v
  · right
    rcases mixed_or_pure_orbit all with mixture|⟨m,hm,x,inj,pure⟩
    · exact Or.inl mixture
    letI : NeZero m := ⟨hm.ne'⟩
    obtain ⟨w,δ,dpos,pos,total,row,_⟩ : Normalization.RegularWitness G := reg
    have nonemptyrow (v : S) : ∃ y, G.Adj v y := by
      by_contra! none
      have empty : G.outNeighbors v=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun y h => none y (mem_outNeighbors.mp h))
      have z := row v
      rw [empty,Finset.sum_empty] at z
      omega
    have row' (v : S) : δ≤∑ j∈G.outNeighbors v,w j := (row v).ge
    rcases only_four_or_nine_pure_order pure inj girth alpha (fun i => nonemptyrow (x i))
        w pos dpos (fun i => row' (x i)) total with h|h
    · subst m
      exact (Four.no_pure_orbit pure inj girth alpha (fun i => nonemptyrow (x i)) w pos row' total).elim
    · subst m
      exact Or.inr ⟨x,inj,pure⟩
  · exact Or.inl (Classical.not_forall.mp all)

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
