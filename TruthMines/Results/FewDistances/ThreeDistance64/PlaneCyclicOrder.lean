module

public import TruthMines.Results.FewDistances.ThreeDistance64.PlaneChordOrder

/-! # A finite strictly convex planar set has an explicit cyclic order -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- A finite set admits a shear whose first coordinates all differ. -/
theorem exists_separating_planar_shear (S : Finset (ℝ × ℝ)) :
    ∃ q : ℝ,Set.InjOn (fun p : ℝ × ℝ => p.1+q*p.2) (S : Set (ℝ × ℝ)) := by
  classical
  let bad := (S.product S).image (fun p => (p.1.1-p.2.1)/(p.2.2-p.1.2))
  obtain ⟨q,hq⟩ := bad.exists_notMem
  refine ⟨q,?_⟩
  intro a ha b hb h
  by_cases hy : a.2=b.2
  · exact Prod.ext (by linarith only [h,congrArg (fun t : ℝ => q*t) hy]) hy
  · exfalso
    apply hq
    apply Finset.mem_image.mpr
    refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr (fun h => hy h.symm))).2
    linarith only [h]

def planarTurn (a b c : ℝ × ℝ) : ℝ := projectedArea (b-a) (c-a)

theorem planarTurn_cycle (a b c : ℝ × ℝ) : planarTurn b c a=planarTurn a b c := by
  change (c.1-b.1)*(a.2-b.2)-(c.2-b.2)*(a.1-b.1)=
    (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
  ring

theorem planarTurn_swap (a b c : ℝ × ℝ) : planarTurn a c b= -planarTurn a b c :=
  projectedArea_rev _ _

/-- The lower chain is read by increasing abscissa; the upper chain
is read by decreasing abscissa, in a disjoint interval of keys. -/
noncomputable def chordTraversalKey (L R p : ℝ × ℝ) : ℝ :=
  if (chordPointAt L R p.1).2<p.2 then 2*R.1+1-p.1 else p.1

def forwardTriple (a b c : ℝ) : Prop :=
  (a<b ∧ b<c) ∨ (b<c ∧ c<a) ∨ (c<a ∧ a<b)

private theorem forwardTriple_not_reverse {a b c : ℝ} (h : forwardTriple a b c) :
    ¬forwardTriple a c b := by
  rintro (h'|h'|h')
  all_goals
    rcases h with h|h|h <;> linarith only [h.1,h.2,h'.1,h'.2]

private theorem forward_key_of_lower_middle {a b c L R : ℝ × ℝ}
    (hab : a.1<b.1) (hbc : b.1<c.1) (hc : c.1≤R.1)
    (hmid : b.2<(chordPointAt L R b.1).2) :
    forwardTriple (chordTraversalKey L R a) (chordTraversalKey L R b) (chordTraversalKey L R c) := by
  have hbU : ¬(chordPointAt L R b.1).2<b.2 := not_lt_of_ge hmid.le
  by_cases haU : (chordPointAt L R a.1).2<a.2 <;>
    by_cases hcU : (chordPointAt L R c.1).2<c.2 <;>
    simp only [chordTraversalKey,forwardTriple,haU,hbU,hcU,ite_true,ite_false]
  all_goals
    first
    | exact Or.inl ⟨by linarith only [hab,hbc,hc],by linarith only [hab,hbc,hc]⟩
    | exact Or.inr (Or.inl ⟨by linarith only [hab,hbc,hc],by linarith only [hab,hbc,hc]⟩)

private theorem forward_key_of_upper_middle {a b c L R : ℝ × ℝ}
    (hab : a.1<b.1) (hbc : b.1<c.1) (hc : c.1≤R.1)
    (hmid : (chordPointAt L R b.1).2<b.2) :
    forwardTriple (chordTraversalKey L R a) (chordTraversalKey L R c) (chordTraversalKey L R b) := by
  by_cases haU : (chordPointAt L R a.1).2<a.2 <;>
    by_cases hcU : (chordPointAt L R c.1).2<c.2 <;>
    simp only [chordTraversalKey,forwardTriple,haU,hmid,hcU,ite_true,ite_false]
  all_goals
    first
    | exact Or.inl ⟨by linarith only [hab,hbc,hc],by linarith only [hab,hbc,hc]⟩
    | exact Or.inr (Or.inl ⟨by linarith only [hab,hbc,hc],by linarith only [hab,hbc,hc]⟩)

private theorem turn_and_key_sign_of_sorted_abscissa {S : Set (ℝ × ℝ)}
    (hE : ∀ p∈S,p∉convexHull ℝ (S \ {p})) {L R : ℝ × ℝ} (hL : L∈S) (hR : R∈S)
    (hB : ∀ p∈S,L.1≤p.1 ∧ p.1≤R.1)
    {a b c : ℝ × ℝ} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hab : a.1<b.1) (hbc : b.1<c.1) :
    (0<planarTurn a b c ∧ forwardTriple
      (chordTraversalKey L R a) (chordTraversalKey L R b) (chordTraversalKey L R c)) ∨
    (planarTurn a b c<0 ∧ forwardTriple
      (chordTraversalKey L R a) (chordTraversalKey L R c) (chordTraversalKey L R b)) := by
  have hLb : L.1<b.1 := (hB a ha).1.trans_lt hab
  have hbR : b.1<R.1 := hbc.trans_le (hB c hc).2
  have hd {x y : ℝ × ℝ} (hx : x∈S) (hxy : x.1≠y.1) : x∈S \ {y} :=
    ⟨hx,fun h => hxy (congrArg Prod.fst (Set.mem_singleton_iff.mp h))⟩
  rcases projected_area_sign_of_extreme_middle (hE b hb) (hd ha hab.ne) (hd hc hbc.ne')
      (hd hL hLb.ne) (hd hR hbR.ne') hab hbc hLb hbR with h|h
  · exact Or.inl ⟨h.1,forward_key_of_lower_middle hab hbc (hB c hc).2 h.2⟩
  · exact Or.inr ⟨h.1,forward_key_of_upper_middle hab hbc (hB c hc).2 h.2⟩

/-- Three marks in increasing traversal order have positive area,
even if their abscissae use both chains. -/
theorem positive_turn_of_traversal_order {S : Set (ℝ × ℝ)}
    (hE : ∀ p∈S,p∉convexHull ℝ (S \ {p})) {L R : ℝ × ℝ} (hL : L∈S) (hR : R∈S)
    (hB : ∀ p∈S,L.1≤p.1 ∧ p.1≤R.1) (hI : Set.InjOn Prod.fst S)
    {a b c : ℝ × ℝ} (ha : a∈S) (hb : b∈S) (hc : c∈S)
    (hab : chordTraversalKey L R a<chordTraversalKey L R b)
    (hbc : chordTraversalKey L R b<chordTraversalKey L R c) :
    0<planarTurn a b c := by
  let K := chordTraversalKey L R
  have forward {x y z : ℝ × ℝ} (hx : x∈S) (hy : y∈S) (hz : z∈S)
      (hxy : x.1<y.1) (hyz : y.1<z.1) (hK : forwardTriple (K x) (K y) (K z)) :
      0<planarTurn x y z := by
    rcases turn_and_key_sign_of_sorted_abscissa hE hL hR hB hx hy hz hxy hyz with h|h
    · exact h.1
    · exact (forwardTriple_not_reverse hK h.2).elim
  have backward {x y z : ℝ × ℝ} (hx : x∈S) (hy : y∈S) (hz : z∈S)
      (hxy : x.1<y.1) (hyz : y.1<z.1) (hK : forwardTriple (K x) (K z) (K y)) :
      planarTurn x y z<0 := by
    rcases turn_and_key_sign_of_sorted_abscissa hE hL hR hB hx hy hz hxy hyz with h|h
    · exact (forwardTriple_not_reverse hK h.2).elim
    · exact h.1
  have h12 : a.1≠b.1 := fun he => hab.ne (congrArg K (hI ha hb he))
  have h23 : b.1≠c.1 := fun he => hbc.ne (congrArg K (hI hb hc he))
  have h13 : a.1≠c.1 := fun he => (hab.trans hbc).ne (congrArg K (hI ha hc he))
  have hF : forwardTriple (K a) (K b) (K c) := Or.inl ⟨hab,hbc⟩
  have hF' : forwardTriple (K b) (K c) (K a) := Or.inr (Or.inr ⟨hab,hbc⟩)
  have hF'' : forwardTriple (K c) (K a) (K b) := Or.inr (Or.inl ⟨hab,hbc⟩)
  rcases lt_or_gt_of_ne h12 with h₁|h₁
  · rcases lt_or_gt_of_ne h23 with h₂|h₂
    · exact forward ha hb hc h₁ h₂ hF
    · rcases lt_or_gt_of_ne h13 with h₃|h₃
      · have h := backward ha hc hb h₃ h₂ hF
        rw [planarTurn_swap] at h
        linarith only [h]
      · have h := forward hc ha hb h₃ h₁ hF''
        rwa [planarTurn_cycle b c a,planarTurn_cycle a b c] at h
  · rcases lt_or_gt_of_ne h13 with h₃|h₃
    · have h := backward hb ha hc h₁ h₃ hF'
      rw [planarTurn_swap,planarTurn_cycle] at h
      linarith only [h]
    · rcases lt_or_gt_of_ne h23 with h₂|h₂
      · have h := forward hb hc ha h₂ h₃ hF'
        rwa [planarTurn_cycle] at h
      · have h := backward hc hb ha h₂ h₁ hF''
        rw [planarTurn_swap,planarTurn_cycle b c a,planarTurn_cycle a b c] at h
        linarith only [h]

end TruthMines.FewDistances.ThreeDistance64
