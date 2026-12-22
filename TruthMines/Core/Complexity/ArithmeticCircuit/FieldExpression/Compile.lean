module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.SmallBases

/-!
# Simultaneous ordinary and marked program construction at all sizes

The induction cuts the source syntax itself. In the marked branch the two
contexts and the actual sibling term can be put on the same prefix, without
splitting repeated variable names or rearranging a quotient. Work is charged
for all physical gates. Deadlines are absolute and do not count the order
in which two independent suffixes were appended to the gate list.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K]

private def CompleteAt (K V : Type*) [CommRing K] (n : ℕ) : Prop :=
  (∀ x : Term V, occurrences x=n → ∀ {m} (D : CircuitDag K V m),
      Nonempty (VPack D x (valueWork n) (valueTicks n))) ∧
  (∀ p : Path V, sideCount p+1=n → ∀ {m} (D : CircuitDag K V m),
      Nonempty (CPack D p (contextWork n) (budget n)))

private theorem assemble_large_value {n : ℕ} (hn : 5≤n) (ih : ∀ j<n, CompleteAt K V j)
    (x : Term V) (hx : occurrences x=n) {m} (D : CircuitDag K V m) :
    Nonempty (VPack D x (valueWork n) (valueTicks n)) := by
  obtain ⟨op,l,r,p,hs,hl,hr,hcross⟩ := cut_value x ((n+2)/2) (by omega) (by omega)
  have ll := occurrences_pos l; have rr := occurrences_pos r
  have count : n+1 = (sideCount p+1)+occurrences l+occurrences r := by
    rw [← hx,hs,occurrences_plug,node_occurrences]; omega
  have ho : 1≤sideCount p+1 := by omega
  obtain ⟨L⟩ := (ih _ (by omega)).1 l rfl D
  obtain ⟨R⟩ := (ih _ (by omega)).1 r rfl L.ext.dag
  obtain ⟨N⟩ := node_pack op L R
  obtain ⟨O⟩ := (ih _ (by omega)).2 p rfl N.ext.dag
  rw [hs] at hx ⊢
  obtain ⟨Q⟩ := plug_pack p (node op l r) N O (by omega)
  have hcharge : binaryCharge (occurrences l) (occurrences r) ≤ 4 := by unfold binaryCharge; split <;> decide
  have hw := value_work_split hn ho ll rr count
  obtain ⟨tl,tr,to'⟩ := value_reserves hn count hl hr hcross
  have vt : valueTicks n=budget n-2 := by simp [valueTicks,show n≠1 by omega]
  exact ⟨Q.relax (by omega) (by rw [vt]; omega)⟩

private theorem joining_repr (A I : Shape) {a i : ℕ} (ha : A.representative=min a 3)
    (hi : I.representative=min i 3) :
    joiningWork A.representative I.representative = joiningWork a i := by
  rw [ha,hi]; unfold joiningWork; split_ifs <;> omega

private theorem assemble_large_context {n : ℕ} (hn : 5≤n) (ih : ∀ j<n, CompleteAt K V j)
    (p : Path V) (hp : sideCount p+1=n) {m} (D : CircuitDag K V m) :
    Nonempty (CPack D p (contextWork n) (budget n)) := by
  obtain ⟨i,f,o,hs,hi,hcross⟩ := cut_path p ((n+2)/2) (by omega) (by omega)
  have hj := occurrences_pos f.side
  have count : n+1=(sideCount o+1)+(sideCount i+1)+occurrences f.side := by
    rw [← hp,hs]; simp; omega
  have oi : 1≤sideCount o+1 := by omega
  have ii : 1≤sideCount i+1 := by omega
  obtain ⟨bo,bi,bj⟩ := context_reserves hn oi ii count hi hcross
  -- A single frame has no matrix products at all. In particular this is the
  -- actual branch for five leaves with both contexts empty, not a separate
  -- example of a cheaper program computing the same coefficients.
  by_cases single : i=[] ∧ o=[]
  · rcases single with ⟨rfl,rfl⟩
    have hsize : occurrences f.side+1=n := by simpa [hs] using hp
    obtain ⟨S⟩ := (ih _ (by omega)).1 f.side rfl D
    let E := oneFrame f S
    have hw : valueWork (occurrences f.side) ≤ contextWork n := by
      unfold valueWork contextWork; omega
    have hclock : valueTicks (occurrences f.side) ≤ budget n := by omega
    have cost : E.data.ext.size ≤ m+contextWork n := by
      change (oneFrame f S).data.ext.size ≤ _
      rw [oneFrame_ext]
      exact S.cost.trans (Nat.add_le_add_left hw m)
    have span : horizon E.data.ext.dag ≤ max (horizon D) (budget n) := by
      change horizon (oneFrame f S).data.ext.dag ≤ _
      rw [oneFrame_ext]
      exact S.span.trans (max_le_max_left _ hclock)
    have result : CPack D [f] (contextWork n) (budget n) :=
      ⟨E.shape,E.repr,⟨E.data.ext,E.data.get,E.data.value,E.data.kind,
        fun ij => (E.data.ready ij).trans hclock,cost,span⟩⟩
    simpa only [hs,List.nil_append] using (show Nonempty (CPack D [f] _ _) from ⟨result⟩)
  obtain ⟨I⟩ := (ih _ (by omega)).2 i rfl D
  obtain ⟨S⟩ := (ih _ (by omega)).1 f.side rfl I.data.ext.dag
  obtain ⟨O⟩ := (ih _ (by omega)).2 o rfl S.ext.dag
  rw [hs] at hp ⊢
  have bw := fourCost_bound f.pathOp O.shape I.shape (decide (occurrences f.side=1))
  rw [joining_repr O.shape I.shape O.repr I.repr] at bw
  have hw := context_work_split hn oi ii hj count
  apply join_context i o f I S O <;> omega

private theorem complete_all (K V : Type*) [CommRing K] (n : ℕ) : CompleteAt K V n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤4
    · constructor
      · intro x hx m D
        have hp := occurrences_pos x
        obtain ⟨P⟩ := small_values x (by omega) D
        obtain ⟨w,t,_⟩ := tiny_fits (n:=n) (by omega) h
        exact ⟨P.relax (hx ▸ w) (hx ▸ t)⟩
      · intro p hp m D
        obtain ⟨P⟩ := small_contexts p (by omega) D
        obtain ⟨_,_,w,t⟩ := tiny_fits (n:=n) (by omega) h
        exact ⟨P.relax (hp ▸ w) (hp ▸ t)⟩
    · exact ⟨fun x hx _ D => assemble_large_value (by omega) ih x hx D,
        fun p hp _ D => assemble_large_context (by omega) ih p hp D⟩

/-- The real two-output suffix exists for every supplied source expression
and after any already-built prefix, with the three quantitative invariants. -/
theorem compile_value (x : Term V) {m} (D : CircuitDag K V m) :
    Nonempty (VPack D x (valueWork (occurrences x)) (valueTicks (occurrences x))) :=
  (complete_all K V (occurrences x)).1 x rfl D

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
