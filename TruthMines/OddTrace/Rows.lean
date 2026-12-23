module

public import TruthMines.OddTrace.Support

/-!
# Evaluation of product cycles on the geometric generic fiber

In characteristic zero the cycle at a prime has multiplicity one at
each geometric conjugate. We take coefficients directly at the prime
of each ordered pair. Finite support here is proved from the two
equations in the product ring.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial AlgebraicGeometry Branch
open scoped Classical

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
  {P : k[X]} {j l : k}

abbrev FiberCycles (P : k[X]) (s : F) (L : Type*) [Field L] [Algebra F L] (j : k) :=
  Cycles (algebraMap F L (aeval s P)) (algebraMap F L (algebraMap k F j))

def FiniteRows (s : F) (L : Type*) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    (Γ : AlgebraicCycle (product P j l) ℤ) : Prop :=
  ∀ x : Point P j s L, (Function.support (fun y : Point P l s L => Γ (genericPoint x y))).Finite

variable {s : F} {Γ : AlgebraicCycle (product P j l) ℤ}

def operator (h : FiniteRows s L Γ) : FiberCycles P s L j →ₗ[ℤ] FiberCycles P s L l :=
  Finsupp.linearCombination ℤ (fun x => Finsupp.ofSupportFinite _ (h x))

theorem matrix_entry (h : FiniteRows s L Γ) (x : Point P j s L) (y : Point P l s L) :
    operator h (pt x) y = Γ (genericPoint x y) := by
  simp [operator,pt]

variable [CharZero L] [IsAlgClosed L]
  {a : Point P j s L} {b : Point P l s L} {ζ : k} {i : ℤ}

theorem rows (hj : j^2 = 1) (hl : l^2 = 1) (hζ : IsPrimitiveRoot ζ 5)
    (hi : ¬ (5:ℤ) ∣ 2*i) (h : Incident ((algebraMap k L ζ)^i) a b) :
    FiniteRows s L (cycle a b) := by
  intro x
  have hζ' := hζ.map_of_injective (algebraMap k L).injective
  have h₁ : (algebraMap F L (algebraMap k F j))^2 = 1 := mapped_square (mapped_square hj)
  have h₂ : (algebraMap F L (algebraMap k F l))^2 = 1 := mapped_square (mapped_square hl)
  let z := link hζ' (algebraMap F L (aeval s P)) h₁ h₂ i (pt x)
  apply z.support.finite_toSet.subset
  intro y hy
  change cycle a b (genericPoint x y) ≠ 0 at hy
  have he : genericPoint x y = genericPoint a b := by
    by_contra hc
    exact hy (by simp [cycle,hc])
  have h' : Incident (algebraMap k L (ζ^i)) a b := by rwa [map_zpow₀]
  have hz : Incident (algebraMap k L (ζ^i)) x y :=
    incident_of_le a b h' (le_of_eq (show prime a b = prime x y from he.symm))
  rw [map_zpow₀] at hz
  change y ∈ z.support
  rw [Finsupp.mem_support_iff]
  simp [z,link_coeff hζ' h₁ h₂ hi,hz]

end Graph

end Twist

end

end TruthMines.OddTrace
