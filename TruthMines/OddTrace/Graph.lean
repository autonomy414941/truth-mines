module

public import TruthMines.OddTrace.FiberScalar
public import TruthMines.OddTrace.Swap
public import TruthMines.OddTrace.Relation
public import TruthMines.OddTrace.Bidegree

/-!
# An irreducible bidegree-(2,2) correspondence with norm-five multiplier

For an arbitrary nonconstant polynomial over an algebraically closed
field of characteristic zero, take the two double planes with opposite
line components. On the product we construct a prime correspondence
with both degrees two. Its transpose composite on rational differential
forms realizes the multiplier of the trace-form twist. We also give the principal-divisor identity on the
geometric generic fiber.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open AlgebraicGeometry Polynomial Branch Transfer Relative

universe u

variable {k : Type u} [Field k] [CharZero k] {P : k[X]} {j l ζ : k}

def Corresponds (a : At P j) (b : At P l) : Prop :=
  cycle a b ≠ 0 ∧ cycle a b (genericPoint a b) = 1 ∧
  (∀ z, cycle b a (flip P j l z) = cycle a b z) ∧
  ((fst P j l) (genericPoint a b)).asIdeal = ⊥ ∧
  ((snd P j l) (genericPoint a b)).asIdeal = ⊥ ∧
  (fst P j l).residueDegree (genericPoint a b) = 2 ∧
  (snd P j l).residueDegree (genericPoint a b) = 2 ∧
  AlgebraicCycle.degree (fst P j l) (cycle a b) = 2 ∧
  AlgebraicCycle.degree (snd P j l) (cycle a b) = 2

theorem paired (hp : P.natDegree ≠ 0) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ (a : At P 1) (b : At P (-1)),
      Corresponds a b ∧ Multiplies a b (place hζ (multiplier ℚ)) ∧
      Relation (param k) (Ambient k) (cycle a b) (cycle b a) := by
  have hs : (1 : k)^2 = 1 := one_pow 2
  have ht : (-1 : k)^2 = 1 := by rw [neg_sq,hs]
  obtain ⟨a,b,hx,h⟩ := generic_incidence P hs ht hζ
  have hxa : Transcendental (Base k) a.x := by rw [hx]; exact Relative.vertical k
  have hu : Transcendental k (param k) := by
    rw [← transcendental_algebraMap_iff (algebraMap (Base k) (Ambient k)).injective]
    exact Relative.horizontal k
  refine ⟨a,b,?_,multiplies a b hp hs ht rfl hζ h hx,
    relation hu hs ht (neg_neg _).symm (parameter_regular hp) hζ hxa h⟩
  refine ⟨nonzero a b,multiplicity a b,transpose_cycle a b,?_⟩
  exact both a b hs ht (Relative.horizontal k) (parameter_regular hp)
    hζ (by decide : ¬ (5:ℤ) ∣ 2*2) h hxa

theorem correspondence [IsAlgClosed k] (hp : P.natDegree ≠ 0) :
    ∃ (ζ : k) (hζ : IsPrimitiveRoot ζ 5) (a : At P 1) (b : At P (-1)),
      Corresponds a b ∧ Multiplies a b (place hζ (multiplier ℚ)) ∧
      Relation (param k) (Ambient k) (cycle a b) (cycle b a) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 5
  exact ⟨ζ,hζ,paired hp hζ⟩

theorem realizes (hp : P.natDegree ≠ 0) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ (a : At P 1) (b : At P (-1)),
      Corresponds a b ∧ Multiplies a b (place hζ (multiplier ℚ)) := by
  obtain ⟨a,b,h₁,h₂,_⟩ := paired hp hζ
  exact ⟨a,b,h₁,h₂⟩

theorem norm_five [IsAlgClosed k] (hp : P.natDegree ≠ 0) :
    ∃ (ζ : k) (hζ : IsPrimitiveRoot ζ 5) (a : At P 1) (b : At P (-1)),
      Corresponds a b ∧ Multiplies a b (place hζ (multiplier ℚ)) := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k 5
  exact ⟨ζ,hζ,realizes hp hζ⟩

end Graph

end Twist

end

end TruthMines.OddTrace
