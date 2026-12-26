module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineInterpret
public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepFourGraph

/-!
# No pure nine-orbit in a six-step counterexample

Every choice of one more row than the computed capacity is interpreted on
the actual graph. Weighted incidence counting then excludes the entire
nine-orbit alternative, not just the displayed finite skeleton.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

variable {V : Type*} {D : Digraph V}

private theorem choose_hits (l : List ℕ) (p : ℕ → Bool) (k : ℕ) (enough : k≤(l.filter p).length) :
    ∃ X∈selections l k, ∀ j,bit X j=true → j∈l ∧ p j=true := by
  induction l generalizing k with
  | nil =>
    have z : k=0 := by simpa using enough
    subst k
    exact ⟨0,by simp [selections],by simp [bit]⟩
  | cons a l ih =>
    cases k with
    | zero => exact ⟨0,by simp [selections],by simp [bit]⟩
    | succ k =>
      by_cases yes : p a=true
      · have bound : k≤(l.filter p).length := by simpa [List.filter_cons,yes] using enough
        obtain ⟨X,mem,hits⟩ := ih k bound
        refine ⟨X ||| (1 <<< a),List.mem_append_left _ (List.mem_map.mpr ⟨X,mem,rfl⟩),?_⟩
        intro j hit
        rcases (bit_or ..).1 hit with hj|hj
        · obtain ⟨inside,good⟩ := hits j hj
          exact ⟨List.mem_cons_of_mem a inside,good⟩
        · obtain rfl := (bit_one ..).1 hj
          exact ⟨List.mem_cons_self,yes⟩
      · have bound : k+1≤(l.filter p).length := by simpa [List.filter_cons,yes] using enough
        obtain ⟨X,mem,hits⟩ := ih (k+1) bound
        exact ⟨X,List.mem_append_right _ mem,fun j hj => ⟨List.mem_cons_of_mem a (hits j hj).1,(hits j hj).2⟩⟩

private theorem chosen_nodup {h : ℕ} (hard : h∈hardMasks) : (chosen h).Nodup := by
  simp only [hardMasks,List.mem_cons,List.not_mem_nil,or_false] at hard
  rcases hard with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- An exceptional mask with a checked certificate is impossible in the
weighted ambient graph; repeated outside vertices or unlisted arcs are permitted. -/
theorem impossible_certificate [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    (F : Frame D) (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (c : TerminalData) (hard : c.h∈hardMasks) (certified : terminalCertificate c=true)
    (aligned : ∀ i : Index,F.marked i ↔ bit c.h i.val=true)
    (w : V → ℕ) {d : ℕ} (dpos : 0<d)
    (row : ∀ v,d≤∑ j∈D.outNeighbors v,w j) (total : ∑ y,w y≤6*d) : False := by
  classical
  obtain ⟨A⟩ := realized F free ind aligned
  let R := chosen c.h
  have parts : (((ballsOK c=true ∧ R.eraseDups.length=R.length) ∧
      R.all (· < ambientSize c.h)=true) ∧ 6*cap c.h<R.length) ∧
      (selections R (cap c.h+1)).all (familyOK c)=true := by
    simpa only [terminalCertificate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,R] using certified
  have valid (i : ℕ) (hi : i∈R) : i<ambientSize c.h := by
    simpa using List.all_eq_true.mp parts.1.1.2 i hi
  let rows := fun i : R.toFinset => D.outNeighbors (A.node i.val)
  have cols (y : V) : (Finset.univ.filter (fun i : R.toFinset => y∈rows i)).card≤cap c.h := by
    by_contra! big
    let p := fun j => decide (D.Adj (A.node j) y)
    have embed : (Finset.univ.filter (fun i : R.toFinset => y∈rows i)).card≤(R.filter p).toFinset.card := by
      apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro i hi
      have e := mem_outNeighbors.mp (Finset.mem_filter.mp hi).2
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_toFinset.mp i.property,by simpa only [p,decide_eq_true_eq] using e⟩)
    have len := embed.trans (List.toFinset_card_le (R.filter p))
    obtain ⟨X,xmem,hit⟩ := choose_hits R p (cap c.h+1) (by omega)
    have ok := List.all_eq_true.mp parts.2 X xmem
    apply A.family_impossible free ind aligned parts.1.1.1.1 ok y
    intro j sel
    obtain ⟨jm,jgood⟩ := hit j sel
    exact ⟨valid j jm,by simpa only [p,decide_eq_true_eq] using jgood⟩
  have count := column_mass_count rows w (d:=d) (c:=cap c.h) (fun i => row (A.node i.val)) cols
  have size : Fintype.card R.toFinset=R.length :=
    (Fintype.card_coe _).trans (List.toFinset_card_of_nodup (chosen_nodup hard))
  rw [size] at count
  have bound : R.length*d ≤ 6*cap c.h*d := calc
    _ ≤ cap c.h*∑ y,w y := count
    _ ≤ cap c.h*(6*d) := Nat.mul_le_mul_left _ total
    _ = _ := by ring
  exact (not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right parts.1.2 dpos)

/-- The pure nine-orbit is ruled out for every actual positively weighted
graph of independence number at most four, with no graph-to-mask hypothesis. -/
theorem no_pure_orbit [Fintype V] [DecidableEq V] [DecidableRel D.Adj]
    {x : Index → V} (pure : PureReturn D x) (inj : Function.Injective x)
    (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (child : ∀ i,∃ y,D.Adj (x i) y) (w : V → ℕ) (pos : ∀ y,0<w y) {d : ℕ} (dpos : 0<d)
    (row : ∀ v,d≤∑ j∈D.outNeighbors v,w j) (total : ∑ y,w y≤6*d) : False := by
  let F := frameOfPure pure inj free ind child
  obtain ⟨k,h,hard,align⟩ := F.exceptional_mask free w pos row total
  obtain ⟨c,rfl,check⟩ := hard_certificate hard
  exact impossible_certificate (F.shift k) free ind c hard check align w dpos row total

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep

/-- The full pure branch is impossible. Any ordinary counterexample must
have a sinkless neutral layer or a mixed pair in a regular induced witness. -/
theorem ordinary_counterexample_sinkless_or_mixed {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {d : ℕ} (md : D.HasMinOutDegree d)
    (count : Fintype.card V≤6*d) (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour) :
    ∃ S : Finset V, S.Nonempty ∧ Normalization.regularInducedWitness D S ∧
      let G := D.induce fun v => v∈S
      (∃ v, ¬ HasNeutralSinkAt G v) ∨ (∃ v z, MixedPair G v z) := by
  classical
  obtain ⟨S,hS,reg,alternative⟩ := ordinary_counterexample_alternatives D md count free ind
  refine ⟨S,hS,reg,?_⟩
  rcases alternative with none|mixed|⟨x,inj,pure⟩
  · exact Or.inl none
  · exact Or.inr mixed
  · let G := D.induce fun a => a∈S
    letI : DecidableRel G.Adj := Normalization.inducedDecision D S
    obtain ⟨w,δ,dpos,pos,total,row,_⟩ : Normalization.RegularWitness G := reg
    have child (i : ZMod 9) : ∃ y,G.Adj (x i) y := by
      by_contra! no
      have empty : G.outNeighbors (x i)=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun y hy => no y (mem_outNeighbors.mp hy))
      have z := row (x i)
      rw [empty,Finset.sum_empty] at z
      omega
    exact (Nine.no_pure_orbit pure inj (fun h => free (hasCycleAtMost_of_induce h))
      (Normalization.alpha_four_induce ind S) child w pos dpos (fun i => (row i).ge) total).elim

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep
