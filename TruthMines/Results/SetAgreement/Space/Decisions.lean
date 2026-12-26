module

public import TruthMines.Results.SetAgreement.Space.Inputs

/-!
# Reading decisions from a terminal cell

Choose a fixed decision of the cell and cone the output chains of its
faces from that decision. Each nonzero term has one witness execution
for all its labels. To make the induction work the witness must retain
*every* fixed decision of the starting cell.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space

open Finset

variable {P A V S D : Type} [Fintype P] [Fintype A] [DecidableEq P]
  [DecidableEq A] [DecidableEq S] [DecidableEq D]
  {M : Protocol P A V S D} {B : Box P D} {x : Disk P A V S}

def cone (d : D) (z : Chain D) (O : Finset D) : ZMod 2 :=
  if d ∈ O then z (O.erase d) else 0

def Supported (M : Protocol P A V S D) (x : Disk P A V S) (O : Finset D) :=
  ∀ B, InputCell M B x → ∃ y, InputCell M B y ∧
    (∀ d, Has M x d → Has M y d) ∧ ∀ d ∈ O, Has M y d

omit [DecidableEq D] in
theorem Supported.empty (M : Protocol P A V S D) (x : Disk P A V S) : Supported M x ∅ :=
  fun _ h => ⟨x,h,fun _ e => e,fun _ e => (notMem_empty _ e).elim⟩

omit [DecidableEq D] in
theorem Supported.cut (g : Regular M) {a : Disk.Place P S} (ha : a ∈ x.cuts univ)
    {O : Finset D} (h : Supported M (x.cut a) O) : Supported M x O := by
  intro B hx
  obtain ⟨y,hy,hu,hv⟩ := h B (hx.cut g ha)
  exact ⟨y,hy,fun d hd => hu d (hd.cut ha),hv⟩

theorem Supported.add {O : Finset D} {d : D} (h : Supported M x O) (hd : Has M x d) :
    Supported M x (insert d O) := by
  intro B hx
  obtain ⟨y,hy,hu,hv⟩ := h B hx
  refine ⟨y,hy,hu,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | hj
  · exact hu _ hd
  exact hv _ hj

def ringChain (x : Disk P A V S) (f : Disk P A V S → Chain D) (R : Finset D) : ZMod 2 :=
  unitTerm (x.dim univ) R + ∑ a ∈ x.cuts univ, f (x.cut a) R

noncomputable def labels (M : Protocol P A V S D) (x : Disk P A V S) : Chain D := by
  classical
  exact if h : Terminal M x then
    cone (Classical.choose h) (fun R =>
      unitTerm (x.dim univ) R + ∑ a ∈ (x.cuts univ).attach, labels M (x.cut a.val) R)
    else 0
termination_by x.dim univ
decreasing_by have := Disk.dim_cut a.property; omega

omit [Fintype A] in
theorem labels_eq (h : Terminal M x) :
    labels M x = cone (Classical.choose h) (ringChain x (labels M)) := by
  rw [labels,dite_eq_left h]
  congr 1
  funext R
  unfold ringChain
  rw [← sum_attach (x.cuts univ) (fun a => labels M (x.cut a) R)]

theorem labels_support {x : Disk P A V S} (g : Regular M) (h : Terminal M x) {O : Finset D}
    (hne : labels M x O ≠ 0) : Supported M x O := by
  rw [labels_eq h,cone] at hne
  split at hne
  · rename_i hd
    suffices he : Supported M x (O.erase (Classical.choose h)) by
      simpa only [insert_erase hd] using he.add (Classical.choose_spec h)
    by_cases e : O.erase (Classical.choose h) = ∅
    · rw [e]; exact .empty _ _
    simp only [ringChain,unitTerm,e,and_false,ite_false,zero_add] at hne
    obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact .cut g ha (labels_support g (h.cut ha) he)
  exact (hne rfl).elim
termination_by x.dim univ
decreasing_by have := Disk.dim_cut ha; omega

variable [Fintype D]

theorem cone_boundary {z : Chain D} (d : D) (h : ∀ R, boundary z R = 0) :
    ∀ R, boundary (cone d z) R = z R := by
  intro R
  by_cases hd : d ∈ R
  · have hset : univ \ R.erase d = insert d (univ \ R) := by
      ext i
      by_cases e : i = d <;> simp [e]
    have he := h (R.erase d)
    rw [boundary, hset, sum_insert (by simp [hd]), insert_erase hd] at he
    refine Eq.trans ?_ (add_left_cancel (he.trans (twice _).symm))
    refine sum_congr rfl fun i hi => ?_
    have hn : i ≠ d := fun ep => (mem_sdiff.mp hi).2 (ep ▸ hd)
    simp [cone, hd, erase_insert_of_ne hn]
  · unfold boundary
    rw [sum_eq_single_of_mem d (mem_sdiff.mpr ⟨mem_univ _,hd⟩)]
    · simp [cone,hd]
    · intro i _ hi
      simp [cone, hd, Ne.symm hi]

omit [Fintype D] in
theorem ring_sum (h : InputCell M B x) (f : Disk P A V S → Chain D) (R : Finset D) :
    (∑ a ∈ x.cuts univ, ringChain (x.cut a) f R) = 0 := by
  unfold ringChain
  have he : (∑ a ∈ x.cuts univ, unitTerm ((x.cut a).dim univ) R) = 0 :=
    Box.cuts_unit x.box R
  rw [sum_add_distrib,he,zero_add]
  have hs := congrFun h.square (fun y => f y R)
  simpa only [Disk.bd,sum_bind,pt_bind,sum_eval,pt,Pi.zero_apply] using hs

theorem labels_faces {x : Disk P A V S} (g : Regular M) (h : OutputCell M B x) (R : Finset D) :
    boundary (labels M x) R = ringChain x (labels M) R := by
  rw [labels_eq h.2]
  apply cone_boundary
  intro Q
  have e : (∑ i ∈ univ \ Q, unitTerm (x.dim univ) (insert i Q)) = 0 :=
    sum_eq_zero fun _ _ => by simp [unitTerm]
  unfold boundary ringChain
  rw [sum_add_distrib,e,zero_add,sum_comm]
  apply Eq.trans _ (ring_sum h.1 (labels M) Q)
  exact sum_congr rfl fun a ha => labels_faces g ⟨h.1.cut g ha,h.2.cut ha⟩ Q
termination_by x.dim univ
decreasing_by have := Disk.dim_cut ha; omega

end TruthMines.Results.SetAgreement.Space
