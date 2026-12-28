/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.SliceRank
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Ordinary common-box slice rank for arbitrary rectangular formats,
including unequal or empty coordinate sets. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.Rectangular

open Finset Module
open scoped Classical

noncomputable section

variable {K : Type} [Field K] {d : ℕ} [NeZero d]
  {I : Fin d→ Type} [∀ i,Fintype (I i)]

def form (T : (∀ i,I i)→ K) (x : ∀ i,I i→ K) : K :=
  ∑ a : (∀ i,I i),T a*∏ i,x i (a i)

abbrev Box (K : Type) [Field K] (I : Fin d→ Type) := ∀ i, Submodule K (I i→ K)

def cost (U : Box K I) : ℕ :=
  ∑ i,(Fintype.card (I i)-finrank K (U i))

def Vanishes (T : (∀ i,I i)→ K) (U : Box K I) : Prop :=
  ∀ x : (∀ i,I i→ K), (∀ i,x i∈U i) → form T x=0

def HasCover (W : Submodule K ((∀ i,I i)→ K)) (n : ℕ) : Prop :=
  ∃ U : Box K I,(∀ T∈W,Vanishes T U) ∧ cost U≤ n

theorem cover_exists (W : Submodule K ((∀ i,I i)→ K)) : ∃ n,HasCover W n := by
  refine ⟨_,fun _ => ⊥,?_,le_rfl⟩
  intro T hT x hx
  have he : x=0 := funext fun i => Submodule.mem_bot K |>.mp (hx i)
  simp [form,he,zero_pow (NeZero.ne d)]

def rank (W : Submodule K ((∀ i,I i)→ K)) : ℕ :=
  Nat.find (cover_exists W)

def change (L : Type) [Field L] [Algebra K L] (T : (∀ i,I i)→ K) :
    (∀ i,I i)→ L := fun a=>algebraMap K L (T a)

def changeSpace (L : Type) [Field L] [Algebra K L]
    (W : Submodule K ((∀ i,I i)→ K)) : Submodule L ((∀ i,I i)→ L) :=
  Submodule.span L ((change L) '' (W : Set ((∀ i,I i)→ K)))

end
end TruthMines.Results.SharpInseparableSlice.Rectangular
