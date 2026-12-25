module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.CubicalCochain

/-!
# The cohomology of the periodic cubical torus

A closed Boolean cochain is a sum of a coboundary and a seam representative,
with one bit for each axis set of the relevant degree. Plane evaluation gives
the canonical coordinates; this holds even for periods equal to one.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators

variable {L : Fin 4 → ℕ}

private def normalAxis (i : Fin 4) (f : Form L) : Prop :=
  (∀ I x, i ∈ I → (x i).val+1 ≠ L i → f I x = 0) ∧
  (∀ I x z, i ∉ I → f I (Function.update x i z) = f I x)

private theorem normal_project (i : Fin 4) (f : Form L) :
    normalAxis i (axisProject i f) := by
  constructor
  · intro I x hi hx
    simp [axisProject,hi,seamSum,hx]
  · intro I x z hi
    simp [axisProject,hi,anchor]

private theorem normal_project_other {i j : Fin 4} (hij : i ≠ j)
    {f : Form L} (hf : normalAxis i f) : normalAxis i (axisProject j f) := by
  constructor
  · intro I x hi hx
    by_cases hj : j ∈ I
    · simp only [axisProject,hj,ite_true,seamSum]
      split
      · unfold axisSum cycleSum
        apply Finset.sum_eq_zero
        intro a ha
        exact hf.1 I _ hi (by simpa [Function.update_of_ne hij] using hx)
      · rfl
    · simp only [axisProject,hj,ite_false,anchor]
      exact hf.1 I _ hi (by simpa [Function.update_of_ne hij] using hx)
  · intro I x z hi
    by_cases hj : j ∈ I
    · simp only [axisProject,hj,ite_true,seamSum,Function.update_of_ne hij.symm]
      split
      · unfold axisSum cycleSum
        apply Finset.sum_congr rfl
        intro a ha
        change f I (Function.update (Function.update x i z) j (a : ZMod (L j))) =
          f I (Function.update x j (a : ZMod (L j)))
        rw [Function.update_comm hij]
        exact hf.2 I _ z hi
      · rfl
    · simp only [axisProject,hj,ite_false,anchor]
      rw [Function.update_comm hij]
      exact hf.2 I _ z hi

private def projectList : List (Fin 4) → Form L → Form L
  | [], f => f
  | i :: is, f => projectList is (axisProject i f)

private def contractList : List (Fin 4) → Form L → Form L
  | [], _ => 0
  | i :: is, f => contract i f + contractList is (axisProject i f)

private theorem projectList_normal_preserve (is : List (Fin 4)) (i : Fin 4)
    (f : Form L) (hf : normalAxis i f) : normalAxis i (projectList is f) := by
  induction is generalizing f with
  | nil => exact hf
  | cons j js ih =>
    apply ih
    by_cases h : i = j
    · subst h
      exact normal_project _ _
    · exact normal_project_other h hf

private theorem projectList_normal (is : List (Fin 4)) (i : Fin 4) (f : Form L)
    (hi : i ∈ is) : normalAxis i (projectList is f) := by
  induction is generalizing f with
  | nil => simp at hi
  | cons j js ih =>
    rcases List.mem_cons.mp hi with h | h
    · subst h
      exact projectList_normal_preserve js _ _ (normal_project _ _)
    · exact ih _ h

private theorem projectList_homogeneous {k : ℕ} (is : List (Fin 4))
    (f : Form L) (hf : homogeneous k f) : homogeneous k (projectList is f) := by
  induction is generalizing f with
  | nil => exact hf
  | cons i is ih => exact ih _ (homogeneous_project hf i)

private theorem contractList_homogeneous {k : ℕ} (is : List (Fin 4))
    (f : Form L) (hf : homogeneous (k+1) f) : homogeneous k (contractList is f) := by
  induction is generalizing f with
  | nil => intro I x h; rfl
  | cons i is ih =>
    intro I x h
    change contract i f I x + contractList is (axisProject i f) I x = 0
    rw [homogeneous_contract hf i I x h, ih _ (homogeneous_project hf i) I x h,add_zero]

variable [∀ i, NeZero (L i)]

/-- The unique point on the wrapping seam in each included axis, and at
coordinate zero on every excluded axis. -/
def corner (I : Finset (Fin 4)) : Site4D L :=
  fun i => if i ∈ I then ((L i - 1 : ℕ) : ZMod (L i)) else 0

theorem corner_seam (I : Finset (Fin 4)) {i : Fin 4} (hi : i ∈ I) :
    ((corner I : Site4D L) i).val+1 = L i := by
  have hp : 0 < L i := Nat.pos_of_ne_zero (NeZero.ne _)
  simp only [corner,hi,ite_true,ZMod.val_natCast_of_lt (by omega : L i-1<L i)]
  omega

private theorem seam_unique (I : Finset (Fin 4)) {i : Fin 4} (hi : i ∈ I)
    (z : ZMod (L i)) (hz : z.val+1=L i) : z = (corner I : Site4D L) i := by
  apply ZMod.val_injective
  have := corner_seam (L:=L) I hi
  omega

/-- A cohomology class is represented by the bit on each coordinate subtorus,
concentrated on the wrapping seam in that axis set. -/
def sectorForm (a : Finset (Fin 4) → Bool) : Form L :=
  fun I x => if ∀ i ∈ I, (x i).val+1=L i then a I else 0

theorem sectorForm_corner (a : Finset (Fin 4) → Bool) (I : Finset (Fin 4)) :
    sectorForm (L:=L) a I (corner I) = a I := by
  unfold sectorForm
  rw [ite_eq_left (fun i hi => corner_seam (L:=L) I hi)]

omit [∀ i, NeZero (L i)] in
theorem delta_sectorForm (a : Finset (Fin 4) → Bool) :
    delta (sectorForm (L:=L) a) = 0 := by
  funext I x
  change (∑ i ∈ I, axisDiff i (sectorForm a (I.erase i)) x) = 0
  apply Finset.sum_eq_zero
  intro i hi
  have h : (∀ j ∈ I.erase i, ((shiftSite x i) j).val+1 = L j) ↔
    (∀ j ∈ I.erase i, (x j).val+1 = L j) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      simp [shiftSite,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold axisDiff sectorForm
  by_cases hw : ∀ j ∈ I.erase i, (x j).val+1 = L j
  · rw [ite_eq_left (h.mpr hw),ite_eq_left hw]
    exact BooleanRing.add_self _
  · rw [ite_eq_right (fun h' => hw (h.mp h')),ite_eq_right hw,add_zero]

private theorem normal_sector_eq (f : Form L) (hf : ∀ i, normalAxis i f) :
    f = sectorForm (fun I => f I (corner I)) := by
  funext I x
  by_cases h : ∀ i ∈ I, (x i).val+1 = L i
  · unfold sectorForm
    rw [ite_eq_left h]
    have he (J : Finset (Fin 4)) :
        f I (fun j => if j ∈ J then corner I j else x j) = f I x := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert i J hi ih =>
        have eu : (fun j => if j ∈ insert i J then corner I j else x j) =
            Function.update (fun j => if j ∈ J then corner I j else x j) i (corner I i) := by
          funext j
          by_cases hj : j=i
          · subst hj; simp
          · simp [Finset.mem_insert,hj]
        rw [eu]
        by_cases hm : i ∈ I
        · have e : (fun j => if j ∈ J then corner I j else x j) i = corner I i := by
            simp [hi,seam_unique I hm (x i) (h i hm)]
          rw [← e,Function.update_eq_self,ih]
        · rw [(hf i).2 I _ _ hm,ih]
    simpa using (he Finset.univ).symm
  · unfold sectorForm
    rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact (hf i).1 I x hi hx

private theorem projectList_closed_split (is : List (Fin 4)) (f : Form L)
    (hf : delta f = 0) :
    f = projectList is f + delta (contractList is f) := by
  induction is generalizing f with
  | nil => simp [projectList,contractList,delta_zero]
  | cons i is ih =>
    have he := closed_project f hf i
    have hp := ih (axisProject i f) (delta_project f hf i)
    change f = projectList is (axisProject i f) + delta (contract i f + contractList is (axisProject i f))
    rw [delta_add]
    calc
      f = axisProject i f + delta (contract i f) := by
        rw [← he]
        funext J x
        change f J x = axisProject i f J x + (f J x + axisProject i f J x)
        rw [add_left_comm,BooleanRing.add_self,add_zero]
      _ = _ := by nth_rw 1 [hp]; ac_rfl

/-- The seam representative and an actual primitive of a closed cochain. -/
theorem closed_sector_split {k : ℕ} (f : Form L) (hf : homogeneous (k+1) f)
    (hc : delta f = 0) :
    ∃ a : Finset (Fin 4) → Bool, ∃ h : Form L,
      (∀ I, I.card ≠ k+1 → a I = 0) ∧ homogeneous k h ∧
      f = sectorForm a + delta h := by
  let is : List (Fin 4) := [0,1,2,3]
  let g := projectList is f
  have hg : ∀ i, normalAxis i g := by
    intro i
    apply projectList_normal
    fin_cases i <;> decide
  refine ⟨fun I => g I (corner I),contractList is f,?_,contractList_homogeneous _ _ hf,?_⟩
  · exact fun I h => projectList_homogeneous is f hf I _ h
  · rw [← normal_sector_eq g hg]
    exact projectList_closed_split is f hc

/-- The only closed degree-zero cochains are constant, including on thin
tori. -/
theorem closed_degreeZero_constant (f : Form L) (hf : homogeneous 0 f)
    (hc : delta f = 0) (x : Site4D L) : f ∅ x = f ∅ (fun _ => 0) := by
  have hn (i : Fin 4) : normalAxis i f := by
    have hz : contract i f = 0 := by
      funext I y
      by_cases hi : i ∈ I
      · simp [contract,hi]
      · have hp : (insert i I).card ≠ 0 := ne_of_gt (Finset.card_pos.mpr ⟨i,Finset.mem_insert_self _ _⟩)
        simp [contract,hi,axisPrimitive,primitive,hf _ _ hp]
    have he := closed_project f hc i
    rw [hz,delta_zero] at he
    have hfp : f = axisProject i f := by
      funext I y
      have e : f I y + axisProject i f I y = 0 := congrFun (congrFun he I) y
      calc
        f I y = f I y + (axisProject i f I y + axisProject i f I y) := by rw [BooleanRing.add_self,add_zero]
        _ = (f I y + axisProject i f I y) + axisProject i f I y := by rw [add_assoc]
        _ = _ := by rw [e,zero_add]
    rw [hfp]
    exact normal_project _ _
  have he := normal_sector_eq f hn
  have hx := congrFun (congrFun he ∅) x
  have h0 := congrFun (congrFun he ∅) (fun _ => 0)
  simpa [sectorForm] using hx.trans h0.symm

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
