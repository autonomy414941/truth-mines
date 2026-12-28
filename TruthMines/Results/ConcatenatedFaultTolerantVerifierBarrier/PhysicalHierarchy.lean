module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalSequenceFactor

/-! The hierarchical circuit is constructed from the actual physical
six/16-layer noisy frame matrices at their original times. The
breadth-first forest products are exactly the active parts of the
actual temporal schedule. Leaf pair operators are kept explicit for
the three middle layers and witness preprocessing. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def physicalHierarchy {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) →
      Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)), HierarchicalCircuit (frameTree hqD b br r j h p)
  | 0,j,h,p => .leaf _ (M (br,Fin.cast (congrArg (fun k : ℕ => 9^k) (show j=L by omega)) p))
  | r+1,j,h,p => .node _ _
      (encoderFrameMatrix (⟨j,by omega⟩ : Fin L) P (br,p))
      (decoderFrameMatrix (⟨j,by omega⟩ : Fin L) P (br,p))
      (fun k => physicalHierarchy hqD b br P M r (j+1) (by omega) (childPrefix p k))

def physicalHierarchyLevelPre {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
    {j r : ℕ} (h : j+r=L) (k : ℕ) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  forestProduct h (fun bp => (physicalHierarchy hqD b bp.1 P M r j h bp.2).levelPre k)

def physicalHierarchyLevelPost {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
    {j r : ℕ} (h : j+r=L) (k : ℕ) :
    Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  forestProduct h (fun bp => (physicalHierarchy hqD b bp.1 P M r j h bp.2).levelPost k)

/-- Descending by one spatial level enumerates exactly all the
physical subtrees at that depth. -/
theorem physicalHierarchyLevelPre_next {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
    {j r k : ℕ} (h : j+(r+1)=L) :
    physicalHierarchyLevelPre hqD b P M h (k+1) =
      physicalHierarchyLevelPre hqD b P M (show j+1+r=L by omega) k := by
  unfold physicalHierarchyLevelPre
  change forestProduct h (fun bp => childOperators r (fun i =>
    (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) (childPrefix bp.2 i)).levelPre k)) = _
  exact forestProduct_children h (fun bp => (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) bp.2).levelPre k)

theorem physicalHierarchyLevelPost_next {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
    {j r k : ℕ} (h : j+(r+1)=L) :
    physicalHierarchyLevelPost hqD b P M h (k+1) =
      physicalHierarchyLevelPost hqD b P M (show j+1+r=L by omega) k := by
  unfold physicalHierarchyLevelPost
  change forestProduct h (fun bp => childOperators r (fun i =>
    (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) (childPrefix bp.2 i)).levelPost k)) = _
  exact forestProduct_children h (fun bp => (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) bp.2).levelPost k)

private theorem frameBatch_depth_eq {L j r r' : ℕ} (h : j+1+r=L) (h' : j+1+r'=L)
    (A : Fin (3^L) × Fin (9^j) → Matrix (ABNOut 9) (ABNOut 9) ℂ) :
    frameBatch h A=frameBatch h' A := by
  have he : r=r' := by omega
  subst r'; rfl

theorem physicalHierarchyLevelPre_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ k r j (h : j+r=L) (hk : k<r),
      physicalHierarchyLevelPre hqD b P M h k =
        frameBatch (frameDepth_eq (⟨j+k,by omega⟩ : Fin L))
          (encoderFrameMatrix ⟨j+k,by omega⟩ P) := by
  intro k
  induction k with
  | zero =>
    intro r j h hk
    cases r with
    | zero => omega
    | succ r =>
      unfold physicalHierarchyLevelPre
      change forestProduct h (fun bp => wireLift (treeFrameEmbedding r)
        (encoderFrameMatrix (⟨j,by omega⟩ : Fin L) P bp)) = _
      rw [forestProduct_frame]
      exact frameBatch_depth_eq _ _ _
  | succ k ih =>
    intro r j h hk
    cases r with
    | zero => omega
    | succ r =>
      rw [physicalHierarchyLevelPre_next hqD b P M h]
      have he := ih r (j+1) (by omega) (by omega : k<r)
      have hj : j+1+k=j+(k+1) := by omega
      exact he.trans (congrArg (fun t : Fin L => frameBatch (frameDepth_eq t) (encoderFrameMatrix t P)) (Fin.ext hj))

theorem physicalHierarchyLevelPost_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ k r j (h : j+r=L) (hk : k<r),
      physicalHierarchyLevelPost hqD b P M h k =
        frameBatch (frameDepth_eq (⟨j+k,by omega⟩ : Fin L))
          (decoderFrameMatrix ⟨j+k,by omega⟩ P) := by
  intro k
  induction k with
  | zero =>
    intro r j h hk
    cases r with
    | zero => omega
    | succ r =>
      unfold physicalHierarchyLevelPost
      change forestProduct h (fun bp => wireLift (treeFrameEmbedding r)
        (decoderFrameMatrix (⟨j,by omega⟩ : Fin L) P bp)) = _
      rw [forestProduct_frame]
      exact frameBatch_depth_eq _ _ _
  | succ k ih =>
    intro r j h hk
    cases r with
    | zero => omega
    | succ r =>
      rw [physicalHierarchyLevelPost_next hqD b P M h]
      have he := ih r (j+1) (by omega) (by omega : k<r)
      have hj : j+1+k=j+(k+1) := by omega
      exact he.trans (congrArg (fun t : Fin L => frameBatch (frameDepth_eq t) (decoderFrameMatrix t P)) (Fin.ext hj))

def physicalHierarchyMiddle {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ)
    {j r : ℕ} (h : j+r=L) : Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
  forestProduct h (fun bp => (physicalHierarchy hqD b bp.1 P M r j h bp.2).middle)

theorem physicalHierarchyMiddle_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ r j (h : j+r=L), physicalHierarchyMiddle hqD b P M h=forestProduct (show L+0=L by simp) M := by
  intro r
  induction r with
  | zero =>
    intro j h
    have hj : j=L := by omega
    subst j
    rfl
  | succ r ih =>
    intro j h
    unfold physicalHierarchyMiddle
    change forestProduct h (fun bp => childOperators r (fun k =>
      (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) (childPrefix bp.2 k)).middle)) = _
    exact (forestProduct_children h (fun bp =>
      (physicalHierarchy hqD b bp.1 P M r (j+1) (by omega) bp.2).middle)).trans
      (ih (j+1) (by omega))

theorem physicalHierarchyEntrance_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ s≤L, forestProduct (show 0+L=L by simp)
      (fun bp => (physicalHierarchy hqD b bp.1 P M L 0 (by simp) bp.2).entrancePrefix s) =
        editorActiveEnc P s := by
  intro s
  induction s with
  | zero => intro _; exact forestProduct_one _
  | succ s ih =>
    intro hs
    have h : s<L := by omega
    simp only [HierarchicalCircuit.entrancePrefix,editorActiveEnc,dite_eq_left h]
    rw [forestProduct_mul,ih (by omega)]
    change physicalHierarchyLevelPre hqD b P M (show 0+L=L by simp) s * _ = _
    rw [physicalHierarchyLevelPre_eq hqD b P M s L 0 (by simp) h]
    exact congrArg (fun t : Fin L => frameBatch (frameDepth_eq t) (encoderFrameMatrix t P)*editorActiveEnc P s)
      (Fin.ext (Nat.zero_add s))

theorem physicalHierarchyExit_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    ∀ s≤L, forestProduct (show 0+L=L by simp)
      (fun bp => (physicalHierarchy hqD b bp.1 P M L 0 (by simp) bp.2).exitPrefix s) =
        editorActiveDec P s := by
  intro s
  induction s with
  | zero => intro _; exact forestProduct_one _
  | succ s ih =>
    intro hs
    have h : s<L := by omega
    simp only [HierarchicalCircuit.exitPrefix,editorActiveDec,dite_eq_left h]
    rw [forestProduct_mul,ih (by omega)]
    change _ * physicalHierarchyLevelPost hqD b P M (show 0+L=L by simp) s = _
    rw [physicalHierarchyLevelPost_eq hqD b P M s L 0 (by simp) h]
    exact congrArg (fun t : Fin L => editorActiveDec P s*frameBatch (frameDepth_eq t) (decoderFrameMatrix t P))
      (Fin.ext (Nat.zero_add s))

/-- The full active physical schedule is the genuine recursive
operator on each block branch, not merely a comparison circuit. -/
theorem physicalHierarchy_operator_eq {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (M : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    forestProduct (show 0+L=L by simp)
      (fun bp => (physicalHierarchy hqD b bp.1 P M L 0 (by simp) bp.2).operator) =
      editorActiveDec P L*forestProduct (show L+0=L by simp) M*editorActiveEnc P L := by
  simp only [HierarchicalCircuit.operator_eq_levels,forestProduct_mul]
  rw [physicalHierarchyExit_eq hqD b P M L (le_refl _),
    physicalHierarchyEntrance_eq hqD b P M L (le_refl _)]
  change _ * physicalHierarchyMiddle hqD b P M (show 0+L=L by simp) * _=_
  rw [physicalHierarchyMiddle_eq hqD b P M L 0 (by simp)]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
