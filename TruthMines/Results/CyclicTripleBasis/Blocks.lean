module

public import TruthMines.Results.CyclicTripleBasis.Images
public import TruthMines.Results.CyclicTripleBasis.Scale

/-! # Specifications for a cyclic block

A block has a common input alphabet for the labels. We measure how much
of the cyclic group is attained by every three different labels. We will
also ask that particular sets of differences be sparse.
-/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {T : Type}

def Has (p : T × T) (x : T) : Prop := x = p.1 ∨ x = p.2

def Apart (p q : T × T) : Prop := ∀ x, Has p x → Has q x → False

def Separate (p : ThreePairs T) : Prop :=
  Apart p.1 p.2.1 ∧ Apart p.1 p.2.2 ∧ Apart p.2.1 p.2.2

abbrev Test (T : Type) :=
  {p : T × T × T // p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2} ⊕ {p : ThreePairs T // Separate p}

structure Block (T : Type) where
  q : ℕ
  U : Type
  fin : Fintype U
  pos : 0 < q
  nonempty : Nonempty U
  size : Fintype.card U ^ 3 ≤ q
  A : T → U → ZMod q

attribute [instance] Block.fin Block.nonempty

namespace Block

variable (B : Block T)

def Rich (ε : ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (1 - ε) * B.q ≤ (sumCount B.A i j k : ℝ)

def Small (ε : ℝ) : Test T → Prop
  | .inl p => ((outputs (overlap B.A p.val.1 p.val.2.1 p.val.2.2)).card : ℝ) ≤ ε * B.q
  | .inr p => ((outputs (concurrence B.A p.val)).card : ℝ) ≤ ε * (B.q : ℝ) ^ 2

end Block

/-- A private block can be required to have an arbitrarily large alphabet. -/
def Feasible (t : Test T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ B : Block T, L ≤ Fintype.card B.U ∧ B.Rich ε ∧ B.Small ε t

namespace Scale

variable {C R : ℕ} (s : Scale C R)

def top : ℕ := s.N + (C + 1) * s.K

lemma le_N : R ≤ s.N := (Nat.le_mul_of_pos_right _ s.kpos).trans s.bound

lemma top_le (hr : C + 1 ≤ R) : s.top ≤ 2 * s.N := by
  unfold top
  have := (Nat.mul_le_mul_right s.K hr).trans s.bound
  omega

end Scale

end TruthMines.Results.CyclicTripleBasis
