module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepIndependenceFour
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Short additive words in a pure sink orbit

The symmetry h ↦ −1−h converts each difference r between two increments
to a two-step displacement r−1 or −r−1. The resulting short-word exclusions
are the arithmetic core of the unrestricted-order classification in Section 3.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

variable {V : Type*} {D : Digraph V} {m : ℕ} [NeZero m]

/-- A word of actual orbit increments lifts to an ambient walk of the same length. -/
theorem step_word_walk {x : ZMod m → V} (hr : PureReturn D x)
    (s : List (ZMod m)) (hs : ∀ h ∈ s, D.Adj (x 0) (x h)) (i : ZMod m) :
    ∃ l : List V, D.IsWalk (x i) (x (i+s.sum)) l ∧ l.length=s.length := by
  induction s generalizing i with
  | nil => exact ⟨[],by simp [IsWalk],rfl⟩
  | cons h s ih =>
    have edge : D.Adj (x i) (x (i+h)) := (adj_iff_step hr i (i+h)).2 (by simpa using hs h (by simp))
    obtain ⟨l,hw,hle⟩ := ih (fun j hj => hs j (by simp [hj])) (i+h)
    refine ⟨x (i+h)::l,⟨edge,?_⟩,by simp [hle]⟩
    simpa [List.sum_cons,add_assoc] using hw

/-- Reflection and exclusion of zero-sum words of one to six letters, derived
below from the actual graph. -/
structure WordRules (L : ZMod m → Prop) : Prop where
  reflection : ∀ {h}, L h → L (-1-h)
  nozero : ∀ (s : List (ZMod m)), s≠[] → s.length≤6 → (∀ h ∈ s, L h) → s.sum≠0

theorem graph_word_rules {x : ZMod m → V} (hr : PureReturn D x) (hg : ¬ D.HasCycleAtMost 6) :
    WordRules (fun h => D.Adj (x 0) (x h)) where
  reflection := step_reflection hr
  nozero s hn hlen ha h0 := by
    obtain ⟨l,hw,hl⟩ := step_word_walk hr s ha 0
    have hn' : l≠[] := by
      intro h; subst l; simp at hl
      exact hn (List.length_eq_zero_iff.mp hl.symm)
    have hclosed : D.IsWalk (x 0) (x 0) l := by simpa [h0] using hw
    obtain ⟨c,hc,hcl⟩ := D.exists_isCycle_le_of_closedWalk rfl hn' hclosed
    exact hg ⟨c,hc,hcl.trans (hl ▸ hlen)⟩

namespace WordRules

variable {L : ZMod m → Prop}

/-- One of the two two-step displacements is canceled by the supplied short word. -/
private theorem exclude_gap (K : WordRules L) {a r : ZMod m} (ha : L a)
    (extra : List (ZMod m)) (hlen : extra.length≤4) (hmem : ∀ h ∈ extra, L h)
    (cancel : extra.sum= -(r-1) ∨ extra.sum=r+1) : ¬ L (a+r) := by
  intro har
  rcases cancel with h|h
  · apply K.nozero ((a+r)::(-1-a)::extra) (by simp) (by simp; omega)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact har
      rcases List.mem_cons.mp ht with rfl|ht
      · exact K.reflection ha
      · exact hmem _ ht
    · simp only [List.sum_cons,h]
      ring
  · apply K.nozero (a::(-1-(a+r))::extra) (by simp) (by simp; omega)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ha
      rcases List.mem_cons.mp ht with rfl|ht
      · exact K.reflection har
      · exact hmem _ ht
    · simp only [List.sum_cons,h]
      ring

/-- A +3 increment precludes all five possible differences needed by the
explicit independent set at positions 0,1,2,7,8. -/
theorem gaps_three (K : WordRules L) (j : L 3) {a : ZMod m} (ha : L a) :
    ¬ L (a+1) ∧ ¬ L (a+2) ∧ ¬ L (a+3) ∧ ¬ L (a+4) ∧ ¬ L (a+5) := by
  have b : L (-4) := by convert K.reflection j using 1 <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply K.exclude_gap ha [] (by simp) (by simp)
    left; simp
  · apply K.exclude_gap ha [3] (by simp) (by simp [j])
    right; simp; ring
  · apply K.exclude_gap ha [3,3,-4,-4] (by simp) (by simp [j,b])
    left; simp; ring
  · apply K.exclude_gap ha [3,3,3,-4] (by simp) (by simp [j,b])
    right; simp; ring
  · apply K.exclude_gap ha [-4] (by simp) (by simp [b])
    left; simp; ring

/-- With +4, these gap sizes are impossible anywhere in the increment set. -/
theorem gaps_four (K : WordRules L) (j : L 4) {a : ZMod m} (ha : L a) :
    ¬ L (a+1) ∧ ¬ L (a+2) ∧ ¬ L (a+3) ∧ ¬ L (a+12) ∧ ¬ L (a+15) := by
  have b : L (-5) := by convert K.reflection j using 1 <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply K.exclude_gap ha [] (by simp) (by simp)
    left; simp
  · apply K.exclude_gap ha [4,-5] (by simp) (by simp [j,b])
    left; simp; ring
  · apply K.exclude_gap ha [4] (by simp) (by simp [j])
    right; simp; ring
  · apply K.exclude_gap ha [4,-5,-5,-5] (by simp) (by simp [j,b])
    left; simp; ring
  · apply K.exclude_gap ha [4,4,4,4] (by simp) (by simp [j])
    right; simp; ring

/-- Differences four and five cannot coexist: 3+3−6 is a six-letter return. -/
theorem not_mixed_gaps (K : WordRules L) {p q : ZMod m}
    (hp : L p) (hp4 : L (p+4)) (hq : L q) (hq5 : L (q+5)) : False := by
  have hpr := K.reflection hp
  have hqr := K.reflection hq5
  apply K.nozero [p+4,-1-p,p+4,-1-p,q,-1-(q+5)] (by simp) (by simp)
  · simp [hp4,hpr,hq,hqr]
  · simp; ring

end WordRules
/-- Positive rows and purity return one orbit position in two arcs. -/
theorem no_forward_one_two {x : ZMod m → V} (hr : PureReturn D x)
    (hg : ¬ D.HasCycleAtMost 6) (child : ∀ n, ∃ y, D.Adj (x n) y) :
    ¬ D.Adj (x 0) (x 1) ∧ ¬ D.Adj (x 0) (x 2) := by
  have back (i : ZMod m) : ∃ y, D.Adj (x (i+1)) y ∧ D.Adj y (x i) := by
    obtain ⟨y,h⟩ := child (i+1)
    exact ⟨y,h,by simpa using hr (i+1) _ h⟩
  obtain ⟨y,hy,hy0⟩ : ∃ y, D.Adj (x 1) y ∧ D.Adj y (x 0) := by simpa using back 0
  obtain ⟨z,hz,hz1⟩ : ∃ z, D.Adj (x 2) z ∧ D.Adj z (x 1) := by simpa only [one_add_one_eq_two] using back 1
  have reject (l : List V) (h : D.IsWalk (x 0) (x 0) l) (hn : l≠[]) (h6 : l.length≤6) : False := by
    obtain ⟨c,hc,hle⟩ := D.exists_isCycle_le_of_closedWalk rfl hn h
    exact hg ⟨c,hc,hle.trans h6⟩
  constructor
  · intro h; exact reject [x 1,y,x 0] ⟨h,hy,hy0,rfl⟩ (by simp) (by simp)
  · intro h; exact reject [x 2,z,x 1,y,x 0] ⟨h,hz,hz1,hy,hy0,rfl⟩ (by simp) (by simp)

def fivePos (i : Fin 5) : ℕ := if i.val<3 then i.val else i.val+4

private theorem five_no_steps {L : ZMod m → Prop} (K : WordRules L) (j : L 3)
    (h0 : ¬ L 0) (h1 : ¬ L 1) (h2 : ¬ L 2) :
    ∀ i k : Fin 5, ¬ L ((fivePos k : ZMod m)-(fivePos i : ZMod m)) := by
  obtain ⟨a,b,c,d,e⟩ := K.gaps_three j j
  have h4 : ¬ L 4 := by convert a using 1 <;> ring
  have h5 : ¬ L 5 := by convert b using 1 <;> ring
  have h6 : ¬ L 6 := by convert c using 1 <;> ring
  have h7 : ¬ L 7 := by convert d using 1 <;> ring
  have h8 : ¬ L 8 := by convert e using 1 <;> ring
  have rev (v : ZMod m) (hv : ¬ L (-1-v)) : ¬ L v := fun h => hv (K.reflection h)
  have n1 : ¬ L (-1) := by apply rev; convert h0 using 1 <;> ring
  have n2 : ¬ L (-2) := by apply rev; convert h1 using 1 <;> ring
  have n5 : ¬ L (-5) := by apply rev; convert h4 using 1 <;> ring
  have n6 : ¬ L (-6) := by apply rev; convert h5 using 1 <;> ring
  have n7 : ¬ L (-7) := by apply rev; convert h6 using 1 <;> ring
  have n8 : ¬ L (-8) := by apply rev; convert h7 using 1 <;> ring
  intro i k
  fin_cases i <;> fin_cases k <;> norm_num [fivePos] <;> assumption

/-- No pure orbit of length at least nine admits the increment +3 under
global independence at most four. The stable five vertices are explicit. -/
theorem no_plus_three {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (hm : 9≤m) : ¬ D.Adj (x 0) (x 3) := by
  classical
  intro h3
  obtain ⟨h1,h2⟩ := no_forward_one_two hr hg child
  have noStep := five_no_steps (graph_word_rules hr hg) h3 (D.loopless _) h1 h2
  have low : ∀ i : Fin 5, fivePos i<9 := by decide
  have idx : ∀ i j : Fin 5, fivePos i=fivePos j → i=j := by decide
  let f : Fin 5 → V := fun i => x (fivePos i)
  have inject : Function.Injective f := by
    intro i j hij
    have h := congrArg ZMod.val (hinj hij)
    apply idx
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ((low i).trans_le hm),
      Nat.mod_eq_of_lt ((low j).trans_le hm)] using h
  let E : Fin 5 ↪ V := ⟨f,inject⟩
  have bound := h4 (Finset.univ.map E) (by
    intro a ha z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hz
    intro he
    exact noStep i k ((adj_iff_step hr (fivePos i) (fivePos k)).mp he))
  simpa using bound

/-- Five consecutive integer residue slots cannot all be absent from the step
set. Otherwise their last point t extends the four consecutive independent
anchors 0,1,2,3 to a fifth. -/
theorem positive_window {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (n3 : ¬ D.Adj (x 0) (x 3))
    {t : ℕ} (ht : 4≤t) (hm : t<m) :
    ∃ k : Fin 5, D.Adj (x 0) (x ((t : ZMod m)-(k.val : ZMod m))) := by
  classical
  by_contra! none
  let L := fun h : ZMod m => D.Adj (x 0) (x h)
  have K : WordRules L := graph_word_rules hr hg
  have h0 : ¬ L 0 := D.loopless _
  obtain ⟨h1,h2⟩ : ¬ L 1 ∧ ¬ L 2 := no_forward_one_two hr hg child
  have h3 : ¬ L 3 := n3
  have n1 : ¬ L (-1) := fun h => h0 (by convert K.reflection h using 1 <;> ring)
  have n2 : ¬ L (-2) := fun h => h1 (by convert K.reflection h using 1 <;> ring)
  have n3' : ¬ L (-3) := fun h => h2 (by convert K.reflection h using 1 <;> ring)
  have tiny : ∀ i j : Fin 4, ¬ L ((j.val : ZMod m)-(i.val : ZMod m)) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num <;> assumption
  let f : Fin 4 → V := fun i => x (i.val : ZMod m)
  have inj : Function.Injective f := by
    intro i j eq
    have h := congrArg ZMod.val (hinj eq)
    apply Fin.ext
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val<m by omega),
      Nat.mod_eq_of_lt (show j.val<m by omega)] using h
  let E : Fin 4 ↪ V := ⟨f,inj⟩
  let T := Finset.univ.map E
  have nt : x (t : ZMod m) ∉ T := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    have eq : (i.val : ZMod m)=(t : ZMod m) := hinj hi
    have he := congrArg ZMod.val eq
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val<m by omega),
      Nat.mod_eq_of_lt hm] at he
    omega
  have bound := h4 (insert (x t) T) (by
    intro p hp q hq
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rcases Finset.mem_insert.mp hq with rfl|hq
      · exact D.loopless _
      · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hq
        intro he
        have he' := K.reflection ((adj_iff_step hr t i.val).mp he)
        apply none (⟨i.val+1,by omega⟩ : Fin 5)
        change L ((t : ZMod m)-((i.val+1 : ℕ) : ZMod m))
        convert he' using 1 <;> push_cast <;> ring
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact fun he => none (⟨i.val,by omega⟩ : Fin 5) ((adj_iff_step hr i.val t).mp he)
      · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hq
        exact fun he => tiny i j ((adj_iff_step hr i.val j.val).mp he))
  have card : T.card=4 := by simp [T]
  rw [Finset.card_insert_of_notMem nt,card] at bound
  omega

/-- Every already-present increment away from the upper endpoint continues
by exactly a gap of four or five. -/
theorem continue_four_five {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (n3 : ¬ D.Adj (x 0) (x 3))
    (plus : D.Adj (x 0) (x 4)) {a : ℕ} (ha : D.Adj (x 0) (x a)) (hm : a+5<m) :
    D.Adj (x 0) (x ((a : ZMod m)+4)) ∨ D.Adj (x 0) (x ((a : ZMod m)+5)) := by
  obtain ⟨k,hk⟩ := positive_window hr hinj hg h4 child n3 (t:=a+5) (by omega) hm
  obtain ⟨g1,g2,g3,_,_⟩ := (graph_word_rules hr hg).gaps_four plus ha
  fin_cases k
  · right; convert hk using 2 <;> push_cast <;> norm_num <;> ring
  · left; convert hk using 2 <;> push_cast <;> norm_num <;> ring
  · exfalso; apply g3; convert hk using 2 <;> push_cast <;> norm_num <;> ring
  · exfalso; apply g2; convert hk using 2 <;> push_cast <;> norm_num <;> ring
  · exfalso; apply g1; convert hk using 2 <;> push_cast <;> norm_num <;> ring

/-- Once +3 is excluded, the independent first four anchors force +4. -/
theorem forced_four {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (hm : 9≤m) : D.Adj (x 0) (x 4) := by
  have no3 := no_plus_three hr hinj hg h4 child hm
  obtain ⟨no1,no2⟩ := no_forward_one_two hr hg child
  have no0 := D.loopless (x 0)
  obtain ⟨k,hk⟩ := positive_window hr hinj hg h4 child no3 (t:=4) (by decide) (by omega)
  fin_cases k <;> norm_num at hk <;> tauto

/-- Unbounded orbit lengths reduce analytically to four orders. The finitely
many final exclusions below are direct zero words, not a search over circulants. -/
theorem pure_orbit_orders {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (hm : 9≤m) : m=9 ∨ m=13 ∨ m=14 ∨ m=19 := by
  let L := fun h : ZMod m => D.Adj (x 0) (x h)
  have K : WordRules L := graph_word_rules hr hg
  have nj := no_plus_three hr hinj hg h4 child hm
  have j : L 4 := forced_four hr hinj hg h4 child hm
  have b : L (-5) := by convert K.reflection j using 1 <;> ring
  have nxt (a : ℕ) (la : L a) (h : a+5<m) : L ((a+4 : ℕ) : ZMod m) ∨ L ((a+5 : ℕ) : ZMod m) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using continue_four_five hr hinj hg h4 child nj j la h
  have mix (a q : ℕ) (la : L a) (la4 : L ((a+4 : ℕ) : ZMod m))
      (lq : L q) (lq5 : L ((q+5 : ℕ) : ZMod m)) : False :=
    K.not_mixed_gaps la (by simpa only [Nat.cast_add,Nat.cast_ofNat] using la4)
      lq (by simpa only [Nat.cast_add,Nat.cast_ofNat] using lq5)
  obtain ⟨_,_,_,bad16,bad19⟩ := K.gaps_four j j
  have no16 : ¬ L 16 := by convert bad16 using 1 <;> ring
  have no19 : ¬ L 19 := by convert bad19 using 1 <;> ring
  have upper : m≤19 := by
    by_contra! high
    rcases nxt 4 j (by omega) with a|a
    · rcases nxt 8 a (by omega) with c|c
      · rcases nxt 12 c (by omega) with e|e
        · exact no16 e
        · exact mix 4 12 j a c e
      · exact mix 4 8 j a a c
    · rcases nxt 9 a (by omega) with c|c
      · exact mix 9 4 a c j a
      · rcases nxt 14 c (by omega) with e|e
        · exact mix 14 4 c e j a
        · exact no19 e
  by_contra deny
  have cases : m=10 ∨ m=11 ∨ m=12 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 := by omega
  rcases cases with H|H|H|H|H|H|H
  · subst m; exact K.nozero [-5,-5] (by simp) (by simp) (by simp [b]) (by decide)
  · subst m; exact K.nozero [4,-5,-5,-5] (by simp) (by simp) (by simp [j,b]) (by decide)
  · subst m; exact K.nozero [4,4,4] (by simp) (by simp) (by simp [j]) (by decide)
  · subst m; exact K.nozero [-5,-5,-5] (by simp) (by simp) (by simp [b]) (by decide)
  · subst m; exact K.nozero [4,4,4,4] (by simp) (by simp) (by simp [j]) (by decide)
  · subst m
    have b12 : L 12 := by convert b using 1 <;> decide
    rcases nxt 4 j (by decide) with a|a
    · exact K.nozero [12,12,12,12,12,8] (by simp) (by simp) (by simpa [b12] using a) (by decide)
    · have bx := (K.gaps_four j a).2.2.1
      apply bx
      convert b12 using 1 <;> decide
  · subst m
    have b13 : L 13 := by convert b using 1 <;> decide
    rcases nxt 4 j (by decide) with a|a
    · exact mix 4 8 j a a b13
    · exact K.nozero [9,9] (by simp) (by simp) (by simpa using a) (by decide)

abbrev OutsideFour {n : ℕ} (t : ZMod n) : Prop :=
  t≠0 ∧ t≠1 ∧ t≠2 ∧ t≠3

abbrev Compatible {n : ℕ} (A : List (ZMod n)) (t : ZMod n) : Prop :=
  OutsideFour t ∧ OutsideFour (-1-t) ∧
  ∀ a ∈ A, t≠a+1 ∧ t≠a+2 ∧ t≠a+3 ∧ a≠t+1 ∧ a≠t+2 ∧ a≠t+3

private theorem cover9 : ∀ t : ZMod 9, Compatible [4] t → t ∈ [4] := by decide
private theorem cover13 : ∀ t : ZMod 13, Compatible [4,8] t → t ∈ [4,8] := by decide
private theorem cover14 : ∀ t : ZMod 14, Compatible [4,9] t → t ∈ [4,9] := by decide
set_option maxRecDepth 5000 in
private theorem cover19 : ∀ t : ZMod 19, Compatible [4,9,14] t → t ∈ [4,9,14] := by decide

/-- The complete increment lists in the four surviving orders. -/
def classifiedSteps (n : ℕ) : List (ZMod n) :=
  if n=9 then [4] else if n=13 then [4,8] else if n=14 then [4,9]
  else if n=19 then [4,9,14] else []

/-- The necessary circulant classification is obtained directly from the
ambient graph, with no supplied step-size or support constraints. -/
theorem pure_orbit_steps {x : ZMod m → V} (hr : PureReturn D x) (hinj : Function.Injective x)
    (hg : ¬ D.HasCycleAtMost 6) (h4 : D.independenceAtMostFour)
    (child : ∀ n, ∃ y, D.Adj (x n) y) (hm : 9≤m) :
    ∀ t : ZMod m, D.Adj (x 0) (x t) ↔ t ∈ classifiedSteps m := by
  let L := fun h : ZMod m => D.Adj (x 0) (x h)
  have K : WordRules L := graph_word_rules hr hg
  have nj : ¬ L 3 := no_plus_three hr hinj hg h4 child hm
  obtain ⟨n1,n2⟩ : ¬ L 1 ∧ ¬ L 2 := no_forward_one_two hr hg child
  have n0 : ¬ L 0 := D.loopless _
  have j : L 4 := forced_four hr hinj hg h4 child hm
  have b : L (-5) := by convert K.reflection j using 1 <;> ring
  have outside (t : ZMod m) (ht : L t) : OutsideFour t := by
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> contradiction
  have floor (A : List (ZMod m)) (ha : ∀ a ∈ A, L a) (t : ZMod m) (ht : L t) : Compatible A t := by
    refine ⟨outside _ ht,outside _ (K.reflection ht),?_⟩
    intro a hm'
    have a' := ha a hm'
    obtain ⟨d1,d2,d3,_,_⟩ := K.gaps_four j a'
    obtain ⟨e1,e2,e3,_,_⟩ := K.gaps_four j ht
    exact ⟨fun e => d1 (e ▸ ht),fun e => d2 (e ▸ ht),fun e => d3 (e ▸ ht),
      fun e => e1 (e ▸ a'),fun e => e2 (e ▸ a'),fun e => e3 (e ▸ a')⟩
  have finish (A : List (ZMod m)) (ha : ∀ a ∈ A, L a) (hc : ∀ t, Compatible A t → t∈A) :
      ∀ t, L t ↔ t∈A := fun t => ⟨fun ht => hc t (floor A ha t ht),ha t⟩
  rcases pure_orbit_orders hr hinj hg h4 child hm with h|h|h|h
  · subst m; exact finish [4] (by simp [j]) cover9
  · subst m
    have b8 : L 8 := by convert b using 1 <;> decide
    exact finish [4,8] (by simp [j,b8]) cover13
  · subst m
    have b9 : L 9 := by convert b using 1 <;> decide
    exact finish [4,9] (by simp [j,b9]) cover14
  · subst m
    have b14 : L 14 := by convert b using 1 <;> decide
    have nxt (a : ℕ) (la : L a) (h : a+5<19) : L ((a+4 : ℕ) : ZMod 19) ∨ L ((a+5 : ℕ) : ZMod 19) := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using continue_four_five hr hinj hg h4 child nj j la h
    have mix (a q : ℕ) (la : L a) (la4 : L ((a+4 : ℕ) : ZMod 19))
        (lq : L q) (lq5 : L ((q+5 : ℕ) : ZMod 19)) : False :=
      K.not_mixed_gaps la (by simpa only [Nat.cast_add,Nat.cast_ofNat] using la4)
        lq (by simpa only [Nat.cast_add,Nat.cast_ofNat] using lq5)
    have b9 : L 9 := by
      rcases nxt 4 j (by decide) with a|a
      · exfalso
        rcases nxt 8 a (by decide) with c|c
        · rcases nxt 12 c (by decide) with e|e
          · exact (K.gaps_four j j).2.2.2.1 (by convert e using 1 <;> decide)
          · exact mix 4 12 j a c e
        · exact mix 4 8 j a a c
      · exact a
    exact finish [4,9,14] (by simp [j,b9,b14]) cover19

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
