module

public import TruthMines.Results.CaccettaHaggkvistGirth.SixStepNineProfiles

/-!
# The nine-orbit capacity test excludes actual columns

An integer mask selects rows, never vertices that must exhaust the graph.
The two cases below cover respectively an anchor target and every other
vertex, regardless of the number of vertices outside the skeleton.
-/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine

variable {V : Type*} {D : Digraph V}

private theorem close_one (free : ¬ D.HasCycleAtMost 6) {s t : V} {l : List V}
    (bound : l.length≤5) (walk : D.IsWalk s t l) (back : D.Adj t s) : False := by
  have w := walk.append (show D.IsWalk t s [s] from ⟨back,rfl⟩)
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) w
  exact free ⟨c,hc,cl.trans (by simp; omega)⟩

private theorem close_two (free : ¬ D.HasCycleAtMost 6) {s t y : V} {l : List V}
    (bound : l.length≤4) (walk : D.IsWalk s t l) (e : D.Adj t y) (back : D.Adj y s) : False := by
  have w := walk.append (show D.IsWalk t s [y,s] from ⟨e,back,rfl⟩)
  obtain ⟨c,hc,cl⟩ := D.exists_isCycle_le_of_closedWalk rfl (by simp) w
  exact free ⟨c,hc,cl.trans (by simp; omega)⟩

namespace Realization

variable {F : Frame D} {c : TerminalData} (A : Realization F c.h)

def Hits (X : ℕ) (y : V) : Prop :=
  ∀ k,bit X k=true → k<ambientSize c.h ∧ D.Adj (A.node k) y

/-- A column ending in an anchor is contained in its checked overestimate. -/
theorem anchor_column (free : ¬ D.HasCycleAtMost 6) (balls : ballsOK c=true)
    (q : Index) {X : ℕ} (hits : A.Hits X (F.f q)) :
    submask X (possibleAnchorColumn c q.val)=true := by
  apply (submask_bits ..).2
  intro k selected
  obtain ⟨bound,edge⟩ := hits k selected
  apply (bit_or ..).2
  by_cases small : k<9
  · left
    have e : D.Adj (F.f (k:Index)) (F.f q) := by simpa only [A.anchor k small] using edge
    have table : ∀ i q : Index, q=i+1 → (q.val+8)%9=i.val := by decide
    exact (bit_one ..).2 (by simpa only [ZMod.val_natCast_of_lt small] using table k q ((F.arcs _ _).1 e))
  · right
    obtain ⟨i,mem⟩ := terminal_index c.h (Nat.le_of_not_gt small) bound
    have hi := (terminal_label c.h mem).2.1
    obtain ⟨db,_,_,_⟩ := A.term k i mem
    have table : ∀ i q : Index,(q=i+2 ∨ q=i+3 ∨ q=i+4) →
        ([2,3,4] : List ℕ).contains ((q.val+9-i.val)%9)=true := by decide
    have dist := table (i:Index) q (F.double_outputs free db edge)
    rw [ZMod.val_natCast_of_lt hi] at dist
    have noball : bit (c.ball5[q.val]?.getD 0) k=false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨l,len,walk⟩ := A.ball5_sound rfl balls q hit
      exact close_one free len walk edge
    exact (bit_mask ..).2 (List.mem_map.mpr
      ⟨(k,i),List.mem_filter.mpr ⟨mem,by simp only [dist,noball,Bool.not_false,Bool.true_and]⟩,rfl⟩)

/-- For an occupied column, every true anchor output is admitted by the maximal
output mask: otherwise a four-step skeleton path would close in two more arcs. -/
theorem includes_outputs (free : ¬ D.HasCycleAtMost 6) (balls : ballsOK c=true)
    {X P : ℕ} {y : V} (hits : A.Hits X y) (pb : P<512)
    (profile : ∀ i : Index,bit P i.val=true ↔ D.Adj (F.f i) y)
    {q : Index} (out : D.Adj y (F.f q)) :
    bit (maximalOutputs c P (terminalPart X)) q.val=true := by
  apply (bit_mask ..).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (ZMod.val_lt q),?_⟩
  apply beq_iff_eq.mpr
  apply eq_zero_of_bit_false
  intro k both
  obtain ⟨reach,selected⟩ := (bit_and ..).1 both
  obtain ⟨l,len,walk⟩ := A.ball4_sound rfl balls q reach
  apply close_two free len walk _ out
  rcases (bit_or ..).1 selected with hp|ht
  · have k9 := small_bit pb hp
    rw [A.anchor k k9]
    exact (profile (k:Index)).1 (by simpa only [ZMod.val_natCast_of_lt k9] using hp)
  · exact (hits k ((high_bit ..).1 ht).2).2

/-- No successful outside-exclusion test can exclude an actual nonanchor with
the input profile it really has. -/
theorem outside_column (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (balls : ballsOK c=true) {X P : ℕ} {y : V} (off : ∀ q,y≠F.f q) (hits : A.Hits X y)
    (pb : P<512) (profile : ∀ i : Index,bit P i.val=true ↔ D.Adj (F.f i) y) :
    excludeOutside c X P=false := by
  let Q := maximalOutputs c P (terminalPart X)
  have accepts {q : Index} (e : D.Adj y (F.f q)) : bit Q q.val=true :=
    A.includes_outputs free balls hits pb profile e
  have low : submask (X &&& 511) P=true := (submask_bits ..).2 (by
    intro k hit
    obtain ⟨sel,k9⟩ := (low_bit ..).1 hit
    have e : D.Adj (F.f (k:Index)) y := by simpa only [A.anchor k k9] using (hits k sel).2
    simpa only [ZMod.val_natCast_of_lt k9] using (profile (k:Index)).2 e)
  have simple : ((terminals c.h).any (fun (k,i) => bit (terminalPart X) k && P==pair i))=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨⟨k,i⟩,mem,both⟩ := List.any_eq_true.mp yes
    have pairInfo : bit (terminalPart X) k=true ∧ P=pair i := by
      simpa only [Bool.and_eq_true,beq_iff_eq] using both
    have i9 := (terminal_label c.h mem).2.1
    have bi (j : Index) (same : j=(i:Index) ∨ j=(i:Index)+1) : D.Adj (F.f j) y := by
      apply (profile j).1
      rw [pairInfo.2]
      simpa only [ZMod.val_natCast_of_lt i9] using (pair_bits (i:Index) j).2 same
    have db : F.double (i:Index) y := ⟨bi _ (Or.inl rfl),bi _ (Or.inr rfl)⟩
    exact (A.term k i mem).2.2.2 y db (hits k ((high_bit ..).1 pairInfo.1).2).2
  have nonzero : Q≠0 := by
    obtain ⟨q,hq⟩ := F.output_exists ind off
    have bitq := accepts hq
    rintro eq
    simp [eq,bit] at bitq
  have rotate : submask (rotate9 P 2) Q=true := (submask_bits ..).2 (by
    intro n sel
    have two : (2:Index).val=2 := by decide
    obtain ⟨bound,read⟩ := rotation_read ⟨P,pb⟩ (2:Index)
    rw [two] at bound read
    have n9 := small_bit bound sel
    let j : Index := n
    have jn : j.val=n := ZMod.val_natCast_of_lt n9
    have prev : bit P (j-2).val=true := by rw [← read j,jn]; exact sel
    have e := F.force _ _ ((profile (j-2)).1 prev)
    have eq : j-2+2=j := by ring
    rw [eq] at e
    simpa only [jn] using accepts e)
  have stable : (stableFours.any (fun a => (a &&& (P|||Q)) == 0))=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,mem,zero⟩ := List.any_eq_true.mp yes
    obtain ⟨r,rmem,rfl⟩ := List.mem_map.mp mem
    have r9 := List.mem_range.mp rmem
    let R : Index := r
    have rv : R.val=r := ZMod.val_natCast_of_lt r9
    obtain ⟨t,et⟩ := F.covers_four ind off R
    let j : Index := R+2*(t.val:Index)
    have shared : bit (rotate9 85 r &&& (P|||Q)) j.val=true := by
      apply (bit_and ..).2
      have table : ∀ a : Index, ∀ t : Fin 4,bit (rotate9 85 a.val) (a+2*(t.val:Index)).val=true := by decide
      refine ⟨by simpa only [rv,j] using table R t,(bit_or ..).2 ?_⟩
      exact et.elim (fun e => Or.inl ((profile j).2 e)) (fun e => Or.inr (accepts e))
    have z := beq_iff_eq.mp zero
    simp [z,bit] at shared
  simp only [excludeOutside,low,Bool.not_true,Bool.false_eq_true,ite_false,simple]
  change ((Q==0 || !submask (rotate9 P 2) Q) || stableFours.any (fun a => (a &&& (P|||Q)) == 0))=false
  rw [show (Q==0)=false from beq_eq_false_iff_ne.mpr nonzero,rotate,stable]
  rfl

/-- No real target, on or off the anchor cycle, realizes a successful family. -/
theorem family_impossible (free : ¬ D.HasCycleAtMost 6) (ind : D.independenceAtMostFour)
    (aligned : ∀ i : Index,F.marked i ↔ bit c.h i.val=true) (balls : ballsOK c=true)
    {X : ℕ} (ok : familyOK c X=true) (y : V) (hits : A.Hits X y) : False := by
  classical
  have parts : (nine.all fun q => !submask X (possibleAnchorColumn c q))=true ∧
      ((inputProfiles c.h).all fun P => excludeOutside c X P)=true := by
    simpa only [familyOK,Bool.and_eq_true] using ok
  by_cases on : ∃ q,y=F.f q
  · obtain ⟨q,rfl⟩ := on
    have no := List.all_eq_true.mp parts.1 q.val (List.mem_range.mpr (ZMod.val_lt q))
    simp [A.anchor_column free balls q hits] at no
  · have off : ∀ q,y≠F.f q := fun q e => on ⟨q,e⟩
    obtain ⟨P,pm,pb,profile⟩ := F.input_profile aligned y
    have claimed := List.all_eq_true.mp parts.2 P pm
    simp [A.outside_column free ind balls off hits pb profile] at claimed

end Realization
end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Nine
