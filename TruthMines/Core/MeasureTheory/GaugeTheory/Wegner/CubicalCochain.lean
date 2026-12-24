module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.AxisCalculus

/-!
# Boolean cubical cochains of a periodic torus

The axes indexing an oriented cube form a finite set. In characteristic two
the orientation signs in the cellular differential are immaterial. The
one-coordinate contraction yields the cohomology in all degrees, including
periods equal to one.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators

variable {L : Fin 4 → ℕ}

/-- Inhomogeneous Boolean cubical cochains (one coefficient at each cell).
The homogeneous parts are selected by the cardinality of the axis set. -/
abbrev Form (L : Fin 4 → ℕ) := Finset (Fin 4) → Site4D L → Bool

/-- The cochain is supported on cubes of degree `k`. -/
def homogeneous (k : ℕ) (f : Form L) : Prop :=
  ∀ I x, I.card ≠ k → f I x = 0

/-- Cellular coboundary of a periodic cubical torus, in characteristic two. -/
def delta (f : Form L) : Form L :=
  fun I x => ∑ i ∈ I, axisDiff i (f (I.erase i)) x

private theorem axisDiff_sum {A : Type*} (s : Finset A) (i : Fin 4)
    (f : A → Site4D L → Bool) (x : Site4D L) :
    axisDiff i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, axisDiff i (f a) x := by
  simp [axisDiff,Finset.sum_add_distrib]

theorem delta_add (f g : Form L) : delta (f+g) = delta f + delta g := by
  funext I x
  change (∑ i ∈ I, (f (I.erase i) (shiftSite x i) + g (I.erase i) (shiftSite x i) +
    (f (I.erase i) x + g (I.erase i) x))) =
      (∑ i ∈ I, (f (I.erase i) (shiftSite x i) + f (I.erase i) x)) +
      (∑ i ∈ I, (g (I.erase i) (shiftSite x i) + g (I.erase i) x))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

theorem delta_zero : delta (0 : Form L) = 0 := by
  funext I x
  simp [delta,axisDiff]

/-- Pair the two orders of deleting distinct axes in a cubical boundary. -/
private theorem sum_symm_erase {A : Type*} [DecidableEq A] (s : Finset A)
    (F : A → A → Bool) (hsymm : ∀ i j, F i j = F j i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, F i j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.erase_insert ha]
    have h (i : A) (hi : i ∈ s) : i ≠ a := fun h => ha (h ▸ hi)
    have e : (∑ i ∈ s, ∑ j ∈ (insert a s).erase i, F i j) =
        ∑ i ∈ s, (F i a + ∑ j ∈ s.erase i, F i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.erase_insert_of_ne (h i hi).symm,Finset.sum_insert (fun hm => ha (Finset.mem_of_mem_erase hm))]
    rw [e,Finset.sum_add_distrib,ih,add_zero]
    rw [show (∑ i ∈ s, F i a) = ∑ i ∈ s, F a i from Finset.sum_congr rfl (fun i _ => hsymm i a)]
    exact BooleanRing.add_self _

theorem delta_delta (f : Form L) : delta (delta f) = 0 := by
  funext I x
  unfold delta
  simp_rw [axisDiff_sum]
  change (∑ i ∈ I, ∑ j ∈ I.erase i, axisDiff i (axisDiff j (f ((I.erase i).erase j))) x) = 0
  apply sum_symm_erase
  intro i j
  have e : (I.erase i).erase j = (I.erase j).erase i := by ext a; simp [and_left_comm]
  rw [e,axisDiff_comm]

theorem homogeneous_delta {k : ℕ} {f : Form L} (hf : homogeneous k f) :
    homogeneous (k+1) (delta f) := by
  intro I x hI
  apply Finset.sum_eq_zero
  intro i hi
  have h : (I.erase i).card ≠ k := by
    have := Finset.card_erase_of_mem hi
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  simp [axisDiff,hf _ _ h]

/-- Contraction along one axis. On components containing that axis it vanishes. -/
def contract (i : Fin 4) (f : Form L) : Form L :=
  fun I x => if i ∈ I then 0 else axisPrimitive i (f (insert i I)) x

/-- The one-axis projection onto the degree-zero anchor or the wrapping link. -/
def axisProject (i : Fin 4) (f : Form L) : Form L :=
  fun I x => if i ∈ I then seamSum i (f I) x else anchor i (f I) x

theorem homogeneous_contract {k : ℕ} {f : Form L} (hf : homogeneous (k+1) f) (i : Fin 4) :
    homogeneous k (contract i f) := by
  intro I x h
  by_cases hi : i ∈ I
  · simp [contract,hi]
  · have h' : (insert i I).card ≠ k+1 := by rw [Finset.card_insert_of_notMem hi]; omega
    simp [contract,hi,axisPrimitive,primitive,hf _ _ h']

theorem homogeneous_project {k : ℕ} {f : Form L} (hf : homogeneous k f) (i : Fin 4) :
    homogeneous k (axisProject i f) := by
  intro I x h
  simp [axisProject,seamSum,axisSum,cycleSum,anchor,hf _ _ h]

variable [∀ i, NeZero (L i)]

/-- The periodic cubical homotopy identity `δH + Hδ = 1 + P`. -/
theorem delta_contract (i : Fin 4) (f : Form L) :
    delta (contract i f) + contract i (delta f) = f + axisProject i f := by
  funext I x
  change delta (contract i f) I x + contract i (delta f) I x = f I x + axisProject i f I x
  by_cases hi : i ∈ I
  · rw [contract,ite_eq_left hi,add_zero,axisProject,ite_eq_left hi,delta]
    rw [Finset.sum_eq_single i]
    · simp only [axisDiff,contract,Finset.notMem_erase,ite_false,Finset.insert_erase hi]
      exact axisDiff_primitive i (f I) x
    · intro j hj hji
      have hm : i ∈ I.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩
      simp [axisDiff,contract,hm]
    · exact fun h => (h hi).elim
  · rw [contract,ite_eq_right hi,axisProject,ite_eq_right hi,delta]
    have hmem (j : Fin 4) (hj : j ∈ I) : i ≠ j := fun e => hi (e ▸ hj)
    have e1 : (∑ j ∈ I, axisDiff j (contract i f (I.erase j)) x) =
        ∑ j ∈ I, axisPrimitive i (axisDiff j (f ((insert i I).erase j))) x := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn : i ∉ I.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      have he : contract i f (I.erase j) = axisPrimitive i (f (insert i (I.erase j))) :=
        funext (fun y => by simp [contract,hn])
      rw [he,← axisPrimitive_comm_diff (hmem j hj),Finset.erase_insert_of_ne (hmem j hj)]
    rw [e1]
    change (∑ j ∈ I, axisPrimitive i (axisDiff j (f ((insert i I).erase j))) x) +
      axisPrimitive i (fun y => ∑ j ∈ insert i I, axisDiff j (f ((insert i I).erase j)) y) x =
        f I x + anchor i (f I) x
    rw [axisPrimitive_sum,Finset.sum_insert hi,Finset.erase_insert hi,axisPrimitive_diff]
    rw [← add_assoc,add_comm (∑ j ∈ I, axisPrimitive i (axisDiff j (f ((insert i I).erase j))) x),
      add_assoc,BooleanRing.add_self,add_zero]

/-- A cocycle differs from its one-axis projection by an actual coboundary. -/
theorem closed_project (f : Form L) (hf : delta f = 0) (i : Fin 4) :
    f + axisProject i f = delta (contract i f) := by
  have h := delta_contract i f
  rw [hf] at h
  have hz : contract i (0 : Form L) = 0 := by
    funext I x
    simp [contract,axisPrimitive,primitive]
  rw [hz,add_zero] at h
  exact h.symm

theorem delta_project (f : Form L) (hf : delta f = 0) (i : Fin 4) :
    delta (axisProject i f) = 0 := by
  have h := congrArg delta (closed_project f hf i)
  rw [delta_add,hf,zero_add,delta_delta] at h
  exact h

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
