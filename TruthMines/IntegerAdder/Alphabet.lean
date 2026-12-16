module

public import TruthMines.IntegerAdder.Packing

/-!
# Outputs and their three distinguished values

There are m interior symbols. The two endpoints are 0 and m+1.
Reflecting the second code interchanges equal and opposite endpoints.
-/

@[expose] public section

noncomputable section

namespace TruthMines.IntegerAdder

open Finset Function Real
open scoped Classical

abbrev Letter (m : ℕ) := Fin (m + 2)
abbrev Output (m : ℕ) := Fin (2*m + 3)

variable {m : ℕ} {I A B : Type}

def flipLetter (x : Letter m) : Letter m := ⟨m + 1 - x.val, by omega⟩

@[simp] theorem flip_twice (x : Letter m) : flipLetter (flipLetter x) = x := by
  ext
  simp only [flipLetter]
  omega

def addLetter (x y : Letter m) : Output m := ⟨x.val + y.val, by omega⟩

def lo (m : ℕ) : Output m := ⟨0, by omega⟩
def hi (m : ℕ) : Output m := ⟨2*m + 2, by omega⟩
def mid (m : ℕ) : Output m := ⟨m + 1, by omega⟩

theorem ends_ne (m : ℕ) : lo m ≠ hi m := by
  intro h
  apply_fun Fin.val at h
  simp only [lo,hi] at h
  omega

theorem lo_ne (m : ℕ) : lo m ≠ mid m := by
  intro h
  apply_fun Fin.val at h
  simp only [lo,mid] at h
  omega

theorem hi_ne (m : ℕ) : hi m ≠ mid m := by
  intro h
  apply_fun Fin.val at h
  simp only [hi,mid] at h
  omega

def point (j c : Output m) : ℝ := if c = j then 1 else 0

def edge (c : Output m) : ℝ := point (lo m) c + point (hi m) c
def center (c : Output m) : ℝ := point (mid m) c
def skew (c : Output m) : ℝ := point (lo m) c - point (hi m) c

theorem point_nonneg (j c : Output m) : 0 ≤ point j c := by unfold point; split <;> norm_num

theorem edge_nonneg (c : Output m) : 0 ≤ edge c := add_nonneg (point_nonneg ..) (point_nonneg ..)

theorem center_nonneg (c : Output m) : 0 ≤ center c := point_nonneg ..

theorem edge_flip_le (x y : Letter m) :
    edge (addLetter x (flipLetter y)) ≤ center (addLetter x y) := by
  simp only [edge,center,point,Fin.ext_iff,lo,hi,mid,addLetter,flipLetter]
  split_ifs <;> first | omega | norm_num

variable (X : A → I → Letter m) (Y : B → I → Letter m)

def output (z : A × B) (i : I) := addLetter (X z.1 i) (Y z.2 i)

def reflect (b : B) (i : I) := flipLetter (Y b i)

@[simp] theorem reflect_twice : reflect (reflect Y) = Y := by
  funext b i
  simp [reflect]

def Decodes : Prop :=
  ∀ a b a' b', (∀ i, (X a i).val + (Y b i).val = (X a' i).val + (Y b' i).val) →
    a = a' ∧ b = b'

variable {X Y}

theorem Decodes.inj (h : Decodes X Y) : Injective (output X Y) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ he
  obtain ⟨rfl,rfl⟩ := h a b a' b' fun i ↦ congrArg Fin.val (congrFun he i)
  rfl

theorem Decodes.flip (h : Decodes X Y) : Decodes X (reflect Y) := by
  intro a b a' b' he
  obtain ⟨e,f⟩ := h a b' a' b fun i ↦ by
    specialize he i
    simp only [reflect,flipLetter] at he
    omega
  exact ⟨e,f.symm⟩

variable [Fintype I] (X Y)

def edges (z : A × B) := ∑ i, edge (output X Y z i)
def centers (z : A × B) := ∑ i, center (output X Y z i)

theorem edges_nonneg (z : A × B) : 0 ≤ edges X Y z :=
  sum_nonneg fun _ _ ↦ edge_nonneg _

theorem flipped_le (z : A × B) : edges X (reflect Y) z ≤ centers X Y z :=
  sum_le_sum fun _ _ ↦ edge_flip_le ..

end TruthMines.IntegerAdder
