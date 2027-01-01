/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverAxis

/-! # Oriented cubical cochains with arbitrary abelian coefficients

Orientation signs are essential for non-binary central subgroups. The
one-coordinate homotopy reduces a closed cochain to a wrapping-seam
representative, using the actual four periodic coordinates.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators

variable {A : Type*} [AddCommGroup A] {L : Fin 4 → ℕ}

abbrev Form (L : Fin 4 → ℕ) (A : Type*) := Finset (Fin 4) → Site4D L → A

def homogeneous (k : ℕ) (f : Form L A) : Prop :=
  ∀ I x, I.card ≠ k → f I x = 0

/-- The incidence sign for deleting the specified axis from an ordered cube. -/
def incidence (i : Fin 4) (I : Finset (Fin 4)) : ℤ :=
  if (I.filter (· < i)).card % 2 = 0 then 1 else -1

private theorem incidence_sq : ∀ (I : Finset (Fin 4)) (i : Fin 4),
    incidence i I * incidence i I = 1 := by
  intro I i
  unfold incidence
  split <;> decide

private theorem incidence_antisymm : ∀ (I : Finset (Fin 4)) (i j : Fin 4),
    i ∈ I → j ∈ I → i ≠ j →
      incidence i I * incidence j (I.erase i) = -(incidence j I * incidence i (I.erase j)) := by
  decide

private theorem incidence_contract_anti : ∀ (I : Finset (Fin 4)) (i j : Fin 4),
    i ∉ I → j ∈ I →
      incidence j I * incidence i ((insert i I).erase j) =
        -(incidence i (insert i I) * incidence j (insert i I)) := by
  decide

def delta (f : Form L A) : Form L A :=
  fun I x => ∑ i ∈ I, incidence i I • axisDiff i (f (I.erase i)) x

private theorem axisDiff_sum {B : Type*} (s : Finset B) (i : Fin 4)
    (f : B → Site4D L → A) (x : Site4D L) :
    axisDiff i (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, axisDiff i (f a) x := by
  simp [axisDiff,Finset.sum_sub_distrib]

theorem delta_add (f g : Form L A) : delta (f+g) = delta f + delta g := by
  funext I x
  change (∑ i ∈ I, incidence i I •
    ((f (I.erase i) (shiftSite x i) + g (I.erase i) (shiftSite x i)) -
     (f (I.erase i) x + g (I.erase i) x))) =
      (∑ i ∈ I, incidence i I • axisDiff i (f (I.erase i)) x) +
        ∑ i ∈ I, incidence i I • axisDiff i (g (I.erase i)) x
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (f (I.erase i) (shiftSite x i) + g (I.erase i) (shiftSite x i)) -
     (f (I.erase i) x + g (I.erase i) x) =
     axisDiff i (f (I.erase i)) x + axisDiff i (g (I.erase i)) x by
       unfold axisDiff; abel, zsmul_add]

theorem delta_zero : delta (0 : Form L A) = 0 := by
  funext I x
  simp [delta,axisDiff]

/-- Cancellation of the two orders of removing different axes. -/
private theorem sum_antisymm_erase {B : Type*} [DecidableEq B] (s : Finset B)
    (F : B → B → A) (hanti : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i j = -F j i) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, F i j) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.erase_insert ha]
    have h (i : B) (hi : i ∈ s) : i ≠ a := fun h => ha (h ▸ hi)
    have e : (∑ i ∈ s, ∑ j ∈ (insert a s).erase i, F i j) =
        ∑ i ∈ s, (F i a + ∑ j ∈ s.erase i, F i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.erase_insert_of_ne (h i hi).symm,Finset.sum_insert (fun hm => ha (Finset.mem_of_mem_erase hm))]
    rw [e,Finset.sum_add_distrib,ih (fun i hi j hj hn => hanti i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hn),add_zero]
    rw [show (∑ i ∈ s, F i a) = ∑ i ∈ s, -F a i from Finset.sum_congr rfl
      (fun i hi => hanti i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self _ _) (h i hi)),
      Finset.sum_neg_distrib,add_neg_cancel]

theorem delta_delta (f : Form L A) : delta (delta f) = 0 := by
  funext I x
  unfold delta
  simp_rw [axisDiff_sum,axisDiff_zsmul,Finset.smul_sum,smul_smul]
  change (∑ i ∈ I, ∑ j ∈ I.erase i,
    (incidence i I * incidence j (I.erase i)) • axisDiff i (axisDiff j (f ((I.erase i).erase j))) x) = 0
  apply sum_antisymm_erase
  intro i hi j hj hne
  have e : (I.erase i).erase j = (I.erase j).erase i := by ext a; simp [and_left_comm]
  rw [e,axisDiff_comm i j,incidence_antisymm I i j hi hj hne,neg_smul]

theorem homogeneous_delta {k : ℕ} {f : Form L A} (hf : homogeneous k f) :
    homogeneous (k+1) (delta f) := by
  intro I x hI
  apply Finset.sum_eq_zero
  intro i hi
  have h : (I.erase i).card ≠ k := by
    have := Finset.card_erase_of_mem hi
    have := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  simp [axisDiff,hf _ _ h]

/-- Signed homotopy along one periodic axis. -/
def contract (i : Fin 4) (f : Form L A) : Form L A :=
  fun I x => if i ∈ I then 0 else incidence i (insert i I) • axisPrimitive i (f (insert i I)) x

def axisProject (i : Fin 4) (f : Form L A) : Form L A :=
  fun I x => if i ∈ I then seamSum i (f I) x else anchor i (f I) x

theorem homogeneous_contract {k : ℕ} {f : Form L A} (hf : homogeneous (k+1) f) (i : Fin 4) :
    homogeneous k (contract i f) := by
  intro I x h
  by_cases hi : i ∈ I
  · simp [contract,hi]
  · have h' : (insert i I).card ≠ k+1 := by rw [Finset.card_insert_of_notMem hi]; omega
    simp [contract,hi,axisPrimitive,primitive,hf _ _ h']

theorem homogeneous_project {k : ℕ} {f : Form L A} (hf : homogeneous k f) (i : Fin 4) :
    homogeneous k (axisProject i f) := by
  intro I x h
  simp [axisProject,seamSum,axisSum,cycleSum,anchor,hf _ _ h]

variable [∀ i, NeZero (L i)]

/-- The signed periodic cubical identity dH + Hd = 1 - P. -/
theorem delta_contract (i : Fin 4) (f : Form L A) :
    delta (contract i f) + contract i (delta f) = f - axisProject i f := by
  funext I x
  change delta (contract i f) I x + contract i (delta f) I x = f I x - axisProject i f I x
  by_cases hi : i ∈ I
  · rw [contract,ite_eq_left hi,add_zero,axisProject,ite_eq_left hi,delta]
    rw [Finset.sum_eq_single i]
    · have he : contract i f (I.erase i) =
          fun y => incidence i I • axisPrimitive i (f I) y := by
        funext y
        simp [contract,Finset.insert_erase hi]
      rw [he,axisDiff_zsmul,smul_smul,incidence_sq,one_smul,axisDiff_primitive]
    · intro j hj hji
      have hm : i ∈ I.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩
      simp [axisDiff,contract,hm]
    · exact fun h => (h hi).elim
  · rw [contract,ite_eq_right hi,axisProject,ite_eq_right hi,delta]
    have hmem (j : Fin 4) (hj : j ∈ I) : i ≠ j := fun e => hi (e ▸ hj)
    have e1 : (∑ j ∈ I, incidence j I • axisDiff j (contract i f (I.erase j)) x) =
        ∑ j ∈ I, -((incidence i (insert i I) * incidence j (insert i I)) •
          axisPrimitive i (axisDiff j (f ((insert i I).erase j))) x) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn : i ∉ I.erase j := fun h => hi (Finset.mem_of_mem_erase h)
      have he : contract i f (I.erase j) = fun y =>
          incidence i (insert i (I.erase j)) • axisPrimitive i (f (insert i (I.erase j))) y :=
        funext (fun y => by simp [contract,hn])
      rw [he,axisDiff_zsmul,← axisPrimitive_comm_diff (hmem j hj),
        smul_smul,← Finset.erase_insert_of_ne (hmem j hj)]
      rw [incidence_contract_anti I i j hi hj,neg_smul]
    rw [e1]
    change (∑ j ∈ I, -((incidence i (insert i I) * incidence j (insert i I)) •
          axisPrimitive i (axisDiff j (f ((insert i I).erase j))) x)) +
      incidence i (insert i I) • axisPrimitive i (fun y => ∑ j ∈ insert i I,
        incidence j (insert i I) • axisDiff j (f ((insert i I).erase j)) y) x = _
    rw [axisPrimitive_sum,Finset.sum_insert hi,Finset.erase_insert hi]
    simp_rw [axisPrimitive_zsmul,zsmul_add,Finset.smul_sum,smul_smul,incidence_sq,
      one_smul,axisPrimitive_diff,Finset.sum_neg_distrib]
    abel

theorem closed_project (f : Form L A) (hf : delta f = 0) (i : Fin 4) :
    f - axisProject i f = delta (contract i f) := by
  have h := delta_contract i f
  rw [hf] at h
  have hz : contract i (0 : Form L A) = 0 := by
    funext I x
    simp [contract,axisPrimitive,primitive]
  rw [hz,add_zero] at h
  exact h.symm

theorem delta_project (f : Form L A) (hf : delta f = 0) (i : Fin 4) :
    delta (axisProject i f) = 0 := by
  have he := closed_project f hf i
  have he' : f = axisProject i f + delta (contract i f) := by
    rw [← he]
    abel
  have h := congrArg delta he'
  rwa [delta_add,delta_delta,add_zero,hf,eq_comm] at h

end TruthMines.Results.YangMills4DMassGap.CenterCover
