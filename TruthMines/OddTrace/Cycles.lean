module

public import TruthMines.OddTrace.Cover
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Geometric zero-cycles and correspondences

The free abelian groups here include every geometric point of the
unramified opens. Each operator sends a point to the pushforward of
the entire two-point fiber of the first quotient. These are literal
cycles with integer multiplicities, before any equivalence relation.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k] [CharZero k] {g σ τ ζ : k}

open Cover

abbrev Cycles (g σ : k) := Surface g σ →₀ ℤ
abbrev Correspondence (g σ τ : k) := Cycles g σ →ₗ[ℤ] Cycles g τ

def pt (x : Surface g σ) : Cycles g σ := Finsupp.single x 1

def byPoints (f : Surface g σ → Cycles g τ) : Correspondence g σ τ :=
  Finsupp.linearCombination ℤ f

omit [CharZero k] in
@[simp] theorem byPoints_pt (f : Surface g σ → Cycles g τ) (x : Surface g σ) :
    byPoints f (pt x) = f x := by simp [byPoints, pt]

omit [CharZero k] in
theorem cycle_ext {f h : Correspondence g σ τ}
    (he : ∀ x, f (pt x) = h (pt x)) : f = h := by
  apply Finsupp.lhom_ext
  intro x b
  rw [show Finsupp.single x b = b • pt x by simp [pt, Finsupp.smul_single]]
  rw [map_smul, map_smul, he]

omit [CharZero k] in
theorem fifth_power (h : IsPrimitiveRoot ζ 5) (i : ℤ) : (ζ^i)^5 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,h.pow_eq_one,one_zpow]

def step (h : IsPrimitiveRoot ζ 5) (i : ℤ) (a : Cover g) := turn (fifth_power h i) a

variable (h : IsPrimitiveRoot ζ 5)

theorem step_step (i j : ℤ) (a : Cover g) :
    step h i (step h j a) = step h (i+j) a := by
  apply Cover.ext
  case hw => rfl
  change ζ^i * (ζ^j * a.z) = ζ^(i+j)*a.z
  rw [zpow_add₀ (fifth_ne h.pow_eq_one),mul_assoc]

@[simp] theorem step_zero (a : Cover g) : step h 0 a = a := by
  apply Cover.ext
  case hw => rfl
  change ζ^(0 : ℤ) * a.z = _
  rw [zpow_zero,one_mul]

theorem step_five (i : ℤ) (a : Cover g) : step h (i+5) a = step h i a := by
  apply Cover.ext
  case hw => rfl
  change ζ^(i+5)*a.z = ζ^i*a.z
  have e : ζ^(5 : ℤ) = 1 := by exact h.zpow_eq_one
  rw [zpow_add₀ (fifth_ne h.pow_eq_one),e,mul_one]

theorem step_reverse (i : ℤ) (a : Cover g) :
    step h i a.reverse = (step h i a).reverse := rfl

theorem step_deck (hs : σ^2 = 1) (i : ℤ) (a : Cover g) :
    step h i (deck hs a) = deck hs (step h (-i) a) := by
  rw [step, step, deck_turn]
  apply Cover.ext
  case hw => rfl
  change ζ^i*a.z⁻¹ = (ζ^(-i))⁻¹*a.z⁻¹
  rw [zpow_neg, inv_inv]

def entry (hs : σ^2 = 1) (ht : τ^2 = 1) (i : ℤ) (a : Cover g) : Cycles g τ :=
  pt (project ht (step h i a)) + pt (project ht (step h i (deck hs a)))

theorem entry_deck (hs : σ^2 = 1) (ht : τ^2 = 1) (i : ℤ) (a : Cover g) :
    entry h hs ht i (deck hs a) = entry h hs ht i a := by
  rw [entry, entry, deck_twice,add_comm]

variable [IsAlgClosed k]

def link (g : k) (hs : σ^2 = 1) (ht : τ^2 = 1) (i : ℤ) : Correspondence g σ τ :=
  byPoints fun x => entry h hs ht i (project_surjective hs x).choose

theorem link_at (hs : σ^2 = 1) (ht : τ^2 = 1) (i : ℤ) (a : Cover g) :
    link h g hs ht i (pt (project hs a)) = entry h hs ht i a := by
  rw [link, byPoints_pt]
  have he := (project_surjective hs (project hs a)).choose_spec
  rcases (fiber _ _ _).mp he with p | p
  · rw [p]
  · rw [p,entry_deck]

theorem link_self (hs : σ^2 = 1) (i : ℤ) (a : Cover g) :
    link h g hs hs i (pt (project hs a)) =
      pt (project hs (step h i a)) + pt (project hs (step h (-i) a)) := by
  rw [link_at, entry, step_deck, project_deck]

theorem link_cross (hs : σ^2 = 1) (ht : τ^2 = 1) (he : σ = -τ)
    (i : ℤ) (a : Cover g) : link h g hs ht i (pt (project hs a)) =
      pt (project ht (step h i a)) + pt (project ht (step h (-i) a)).reverse := by
  subst σ
  rw [link_at, entry, step_deck,deck_neg ht,project_reverse,project_deck]

theorem link_symm (hs : σ^2 = 1) (i : ℤ) :
    link h g hs hs (-i) = link h g hs hs i := by
  apply cycle_ext
  intro x
  obtain ⟨a,rfl⟩ := project_surjective hs x
  rw [link_self,link_self,neg_neg,add_comm]

end Twist

end

end TruthMines.OddTrace
