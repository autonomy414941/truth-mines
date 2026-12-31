module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Exact support sizes for plane presentations

Use every fixed-point-free matching of the coordinate list, with ratios
whose d-th powers are -1. The primitive intersection matrix is given by
the dimension of the common solution space of the two sets of linear
equations. Pairings against all planes represent numerical classes on
the nondegenerate plane span. The symmetric projection uses its ordinary
permutation character, including the sign twist of residues.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TatePlaneCosts

abbrev Idx (n a : ℕ) := Fin a × Bool × Fin n

structure Plane (n a : ℕ) where
  mate : Idx n a → Idx n a
  phase : Idx n a → ℂ
  inv : ∀ i, mate (mate i) = i
  distinct : ∀ i, mate i ≠ i
  ratio : ∀ i, phase i ^ (n+1) = -1
  reverse : ∀ i, phase (mate i) * phase i = 1

variable {n a : ℕ}

def linearSpace (P : Plane n a) : Submodule ℂ (Idx n a → ℂ) where
  carrier := {x | ∀ i, x i = P.phase i * x (P.mate i)}
  add_mem' := by
    intro x y hx hy i
    change x i + y i = P.phase i * (x (P.mate i) + y (P.mate i))
    rw [hx i, hy i, mul_add]
  zero_mem' := by
    intro i
    change (0 : ℂ) = P.phase i * 0
    rw [mul_zero]
  smul_mem' := by
    intro b x hx i
    change b * x i = P.phase i * (b * x (P.mate i))
    exact (congrArg (fun z : ℂ => b*z) (hx i)).trans (mul_left_comm b _ _)

def gram (P Q : Plane n a) : ℚ :=
  - ((-(n : ℚ)) ^ Module.finrank ℂ (show Submodule ℂ (Idx n a → ℂ) from linearSpace P ⊓ linearSpace Q)) / ((n : ℚ) + 1)

def blockGraph (z : ℂ) (hz : z^(n+1) = -1)
    (f : Fin a → Equiv.Perm (Fin n)) : Plane n a where
  mate
    | (i, false, k) => (i, true, f i k)
    | (i, true, k) => (i, false, (f i).symm k)
  phase
    | (_, false, _) => z
    | (_, true, _) => z⁻¹
  inv := by
    rintro ⟨i, b, k⟩
    cases b <;> simp
  distinct := by
    rintro ⟨i, b, k⟩
    cases b <;> simp
  ratio := by
    rintro ⟨i, b, k⟩
    cases b <;> simp [inv_pow, hz]
  reverse := by
    have hn : z ≠ 0 := by
      intro h
      simp [h] at hz
    rintro ⟨i, b, k⟩
    cases b <;> simp [hn]

def cyclePairings (n a : ℕ) (z : ℂ) (hz : z^(n+1) = -1)
    (Q : Plane n a) : ℂ :=
  (-1 : ℂ)^a * ∑ f : Fin a → Equiv.Perm (Fin n), (gram (blockGraph z hz f) Q : ℂ)

def Presents (n a k : ℕ) (z : ℂ) (hz : z^(n+1) = -1) : Prop :=
  ∃ (P : Fin k → Plane n a) (u : Fin k → ℂ), ∀ Q : Plane n a,
    cyclePairings n a z hz Q = ∑ i, u i * (gram (P i) Q : ℂ)

def Claim.individualMinimum : Prop :=
  ∀ (n a : ℕ), 3 ≤ n → Odd n → 0 < a →
    ∀ (z : ℂ) (hz : z^(n+1) = -1), ∀ k : ℕ,
      Presents n a k z hz ↔ (Nat.factorial n)^a ≤ k

abbrev P4 := Plane 3 1
abbrev Letter := Idx 3 1
abbrev Sym := Equiv.Perm Letter

def rename (g : Sym) (P : P4) : P4 where
  mate i := g (P.mate (g.symm i))
  phase i := P.phase (g.symm i)
  inv := by intro i; simp [P.inv]
  distinct := by
    intro i he
    have h := congrArg g.symm he
    simp only [Equiv.symm_apply_apply] at h
    exact P.distinct _ h
  ratio := by intro i; exact P.ratio _
  reverse := by intro i; simp [P.reverse]

def weight (g : Sym) : ℚ :=
  let a : ℚ := (Finset.univ.filter fun i : Letter => g i = i).card
  let b : ℚ := ((Finset.univ.filter fun i : Letter => g i ≠ i ∧ g (g i) = i).card : ℚ) / 2
  let s : ℚ := ((Equiv.Perm.sign g : ℤˣ) : ℤ)
  s * (1 + 5*(a-1) + 9*(a*(a-1)/2+b-a))

def stationary (x : P4 → ℚ) : Prop :=
  ∀ Q : P4, (∑ g : Sym, weight g * x (rename g Q)) = 0

def columns : Submodule ℚ (P4 → ℚ) :=
  Submodule.span ℚ (Set.range fun P : P4 => gram P)

def small (k : ℕ) (x : P4 → ℚ) : Prop :=
  ∃ (P : Fin k → P4) (c : Fin k → ℚ), ∀ Q : P4, x Q = ∑ i, c i * gram (P i) Q

def generated (k : ℕ) : Submodule ℚ (P4 → ℚ) :=
  Submodule.span ℚ {x | stationary x ∧ small k x}

def Claim.basisMinimum : Prop :=
  generated 3 = ⊥ ∧ Module.finrank ℚ (generated 4) = 67 ∧
    ∀ x : P4 → ℚ, x ∈ generated 4 ↔ x ∈ columns ∧ stationary x

end TruthMines.Results.TatePlaneCosts
