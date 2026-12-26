module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Statement: The Sandglass Conjecture on products of odd-sized chains

Specification for `cancels_bound`, `optimal`, and `odd_sandglass`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset
open scoped Classical

abbrev Letter (d : ℕ) := Fin (d+1)

variable {I : Type*}

abbrev Box (d : I → ℕ) := ∀ i, Letter (d i)

/-- A weaker hypothesis than recovery. The decoder also knows the
opposite input in each direction. -/
def Cancels {L : Type*} [Lattice L] (F G : Finset L) : Prop :=
  (∀ b ∈ G, Set.InjOn (fun a ↦ a ⊔ b) (F : Set L)) ∧
  (∀ a ∈ F, Set.InjOn (fun b ↦ a ⊓ b) (G : Set L))

variable [Fintype I] (k : I → ℕ)

abbrev OddBox := Box (fun i ↦ 2*k i)

def center : OddBox k := fun i ↦ ⟨k i,by change k i < 2*k i+1; omega⟩

def topHalf : Finset (OddBox k) :=
  Fintype.piFinset (fun i ↦ Finset.Ici (center k i))

def bottomHalf : Finset (OddBox k) :=
  Fintype.piFinset (fun i ↦ Finset.Iic (center k i))

end TruthMines.ChainSandglass

namespace TruthMines.Results.ChainSandglass

open Finset Real TruthMines.ChainSandglass

/-- Each chain with m elements costs at most ((m+1)/2)².
The fixed-opposite-message condition suffices. -/
def Claim.cancels_bound.{u} : Prop :=
  ∀ {I : Type u} [Fintype I] {d : I → ℕ} {F G : Finset (Box d)},
    Cancels F G → (F.card:ℝ)*G.card ≤ ∏ i, (((d i:ℝ)+2)/2)^2

def Claim.optimal.{u} : Prop :=
  ∀ {I : Type u} [Fintype I] (k : I → ℕ) {F G : Finset (OddBox k)},
    Cancels F G → F.card*G.card ≤ ∏ i, (k i+1)^2

/-- Attainment by the full sandglass, and the bound for every
recovering pair in the sense of Ahlswede and Simonyi. -/
def Claim.odd_sandglass.{u} : Prop :=
  ∀ {I : Type u} [Fintype I] (k : I → ℕ),
    (∀ a ∈ topHalf k, ∀ b ∈ bottomHalf k, a ⊔ b = a ∧ a ⊓ b = b) ∧
    (topHalf k).card * (bottomHalf k).card = ∏ i, (k i+1)^2 ∧
    ∀ F G : Finset (OddBox k),
      (∀ a ∈ F, ∀ b ∈ G, ∀ a' ∈ F, ∀ b' ∈ G,
        (a ⊔ b = a' ⊔ b' → a = a') ∧ (a ⊓ b = a' ⊓ b' → b = b')) →
      F.card * G.card ≤ (topHalf k).card * (bottomHalf k).card

end TruthMines.Results.ChainSandglass
