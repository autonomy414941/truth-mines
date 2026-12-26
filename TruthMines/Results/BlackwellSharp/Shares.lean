module

public import TruthMines.Results.BlackwellSharp.Projection
public import TruthMines.Results.BlackwellSharp.Iteration

/-!
# Extracting one hidden tape from visible shares

Group k marked positions. At each position the left knows the entire
label, while the right knows it only at its ones. Conditional on the
number of ones, the right's subset is from an antichain. Hence for
each other possible subset there is an unseen position where its key
can be changed independently.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

namespace Shares

abbrev Bits (k : ℕ) := Word Bool k
abbrev Label (T : Type) (k : ℕ) := Bits k → T
abbrev Table (T : Type) (k : ℕ) := Word (Label T k) k

variable {T : Type} {k : ℕ} {m : Fin (k+1)}

def ones (b : Bits k) := Finset.univ.filter (fun i ↦ b i = true)

def size (b : Bits k) : Fin (k+1) :=
  ⟨(ones b).card,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

abbrev Slice (m : Fin (k+1)) := {b : Bits k // size b = m}

theorem size_ones (b : Slice m) : (ones b.val).card = m.val :=
  congrArg Fin.val b.property

theorem ones_inj : Function.Injective (ones (k := k)) := by
  intro b c h
  funext i
  have he : b i = true ↔ c i = true := by
    simpa [ones] using (show i ∈ ones b ↔ i ∈ ones c by rw [h])
  exact Bool.eq_iff_iff.mpr he

private theorem spot (hm : 0 < m.val) (z b : Slice m) :
    ∃ i, i ∈ ones b.val ∧ (b ≠ z → i ∉ ones z.val) := by
  by_cases h : b = z
  · obtain ⟨i,hi⟩ := card_pos.mp ((size_ones b).symm ▸ hm : 0 < (ones b.val).card)
    exact ⟨i,hi,fun he ↦ (he h).elim⟩
  · by_contra! h'
    have hsub : ones b.val ⊆ ones z.val := fun i hi ↦ (h' i hi).2
    exact h (Subtype.ext (ones_inj (eq_of_subset_of_card_le hsub
      (by rw [size_ones,size_ones]))))

variable [AddCommGroup T]

def keys (x : Table T k) (b : Slice m) : T := ∑ i ∈ ones b.val, x i b.val

def visible (b : Bits k) (x : Table T k) (i : Fin k) : Label T k :=
  if i ∈ ones b then x i else 0

def project (w : Table T k × Slice m) : SourceKeys T (Slice m) (Slice m) :=
  (keys w.1,w.2)

def view (w : Table T k × Slice m) := (w.2,visible w.2.val w.1)

theorem joint : Joint (Prod.fst : Table T k × Slice m → _) view :=
  fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1

theorem keys_add (x y : Table T k) : keys (m := m) (x+y) = keys x + keys y := by
  funext b
  simp [keys,sum_add_distrib]

theorem visible_add (b : Bits k) (x y : Table T k) :
    visible b (x+y) = visible b x + visible b y := by
  funext i
  by_cases h : i ∈ ones b <;> simp [visible,h]

theorem key_read (b : Slice m) (x y : Table T k)
    (h : visible b.val x = visible b.val y) : keys x b = keys y b := by
  apply sum_congr rfl
  intro i hi
  have he : x i = y i := by simpa [visible,hi] using congrFun h i
  rw [he]

private theorem translate (hm : 0 < m.val) (z : Slice m) (d : Slice m → T) :
    ∃ x : Table T k, keys x = d ∧ (d z = 0 → visible z.val x = 0) := by
  choose i hi using spot hm z
  let x (l : Fin k) (b : Bits k) : T :=
    if h : size b = m then (if i ⟨b,h⟩ = l then d ⟨b,h⟩ else 0) else 0
  have hx (l : Fin k) (b : Slice m) : x l b.val = if i b = l then d b else 0 := by
    simp [x,b.property]
  refine ⟨x,?_,?_⟩
  · funext b
    simp [keys,hx,(hi b).1]
  · intro hd
    funext l b
    by_cases h : l ∈ ones z.val
    · simp only [visible,ite_eq_left h,Pi.zero_apply]
      by_cases e : size b = m
      · let a : Slice m := ⟨b,e⟩
        change x l a.val = 0
        rw [hx]
        by_cases ha : a = z
        · simp [ha,hd]
        · exact ite_eq_right (fun he : i a = l ↦ (hi a).2 ha (he.symm ▸ h))
      · simp [x,e]
    · simp [visible,h]

theorem covers (hm : 0 < m.val) : Spans (project (m := m) (T := T)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  obtain ⟨t,ht,_⟩ := translate hm b (c-a)
  refine ⟨Prod.map (fun x ↦ x+t) (Equiv.swap b d),?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp [Prod.map] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨x,i⟩ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj (show (keys x,i) = (a,b) from h)
    simp [project,keys_add,ht,he]

theorem left_full : Full (project (m := m) (T := T)) Prod.fst Prod.fst := by
  refine ⟨fun _ _ h ↦ congrArg keys h,?_⟩
  rintro ⟨x,i⟩ ⟨a,b⟩ h
  change a = keys x at h
  refine ⟨Prod.map id (Equiv.swap i b),?_,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    simpa [Prod.map] using e
  · rintro ⟨y,j⟩ rfl h'
    have he : j = i := congrArg Prod.snd h'
    simp [project,he,h]

theorem right_full (hm : 0 < m.val) :
    Full (project (m := m) (T := T)) view (pick id) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj (show (i,visible i.val x) = (j,visible j.val y) from h)
    exact Prod.ext rfl (key_read i x y he)
  · rintro ⟨x,i⟩ ⟨a,b⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj (show (b,a b) = (i,keys x i) from h)
    obtain ⟨t,ht,ht'⟩ := translate hm b (a-keys x)
    have hz := ht' (by simp [he])
    refine ⟨Prod.map (fun y ↦ y+t) id,?_,?_⟩
    · rintro ⟨y,j⟩ ⟨z,l⟩ e
      simpa [Prod.map] using e
    · rintro ⟨y,j⟩ h₁ h₂
      obtain ⟨rfl,hv⟩ := Prod.mk.inj (show (j,visible j.val y) = (b,visible b.val x) from h₁)
      have hk : keys (m := m) y = keys x := congrArg Prod.fst h₂
      simp [project,view,keys_add,visible_add,hv,hz,ht,hk]

end Shares

end TruthMines.BMC.Corner.Sharp
