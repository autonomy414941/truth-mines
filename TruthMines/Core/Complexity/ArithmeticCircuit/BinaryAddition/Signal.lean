module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Carry
public import TruthMines.Core.Complexity.ArithmeticCircuit.BinaryAddition.Marked

/-!
# Actual binary wires for the supplied addition construction

A signal reuses Brent's polynomial port, attaching its truth-value
meaning on two supplied operands. AND and XOR each append one ordinary
existing multiplication or addition gate. Extending the declaration
array cannot delay an already available wire.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.BinaryAddition
open Brent
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

abbrev Meaning (n : ℕ) := BitVec n → BitVec n → Bool
abbrev ADag (n m : ℕ) := CircuitDag B (Inputs n) m

structure Signal {n m : ℕ} (D : ADag n m) (f : Meaning n) (t : ℕ) where
  poly : MvPolynomial (Inputs n) B
  port : Port D poly t
  agrees : ∀ x y, MvPolynomial.eval (inputs x y) poly=bit B (f x y)

variable {n m t u w s : ℕ} {D : ADag n m} {f g : Meaning n}

def Signal.keep (p : Signal D f t) (E : Builder D) : Signal E.dag f t :=
  ⟨p.poly,p.port.keep E,p.agrees⟩

def Signal.later (p : Signal D f t) (ht : t≤u) : Signal D f u :=
  ⟨p.poly,p.port.later ht,p.agrees⟩

def Signal.relabel (p : Signal D f t) (eq : ∀ x y, f x y=g x y) : Signal D g t :=
  ⟨p.poly,p.port,fun x y => (p.agrees x y).trans (congrArg (bit B) (eq x y))⟩

/-- The polynomial evaluation of an original supplied input bit. -/
noncomputable def Signal.input (D : ADag n m) (side : Bool) (i : Fin n) :
    Signal D (fun x y => if side then y.getLsbD i.val else x.getLsbD i.val) 0 :=
  ⟨MvPolynomial.X (side,i),⟨⟨.inl (side,i),trivial⟩,rfl,le_rfl⟩,
    fun x y => by rw [MvPolynomial.eval_X]; rfl⟩

theorem andGate (a : Signal D f t) (b : Signal D g u) :
    ∃ E : Expansion D 1 (max t u+1),
      Nonempty (Signal E.dag (fun x y => f x y && g x y) (max t u+1)) := by
  let v := ValueBlock.gate .mul (by decide) a.port b.port
  refine ⟨v.ext,⟨⟨_,v.port,?_⟩⟩⟩
  intro x y
  change MvPolynomial.eval _ (a.poly*b.poly)=_
  rw [map_mul,a.agrees,b.agrees,encode_and]

theorem xorGate (a : Signal D f t) (b : Signal D g u) :
    ∃ E : Expansion D 1 (max t u+1),
      Nonempty (Signal E.dag (fun x y => f x y ^^ g x y) (max t u+1)) := by
  let v := ValueBlock.gate .add (by decide) a.port b.port
  refine ⟨v.ext,⟨⟨_,v.port,?_⟩⟩⟩
  intro x y
  change MvPolynomial.eval _ (a.poly+b.poly)=_
  rw [map_add,a.agrees,b.agrees,encode_xor]

/-- A missing propagate wire is *certified* equivalent to inclusion of
digit zero in the physical source word; it is not a free constant gate. -/
structure Packet {n m : ℕ} (D : ADag n m) (z : Fin n) (W : List (Fin n)) (T : ℕ) where
  gen : Signal D (fun x y => (group x y W).g) T
  prop : Option (Signal D (fun x y => (group x y W).p) T)
  absent : prop.isNone = decide (z∈W)

variable {z : Fin n} {W : List (Fin n)}

def Packet.keep (p : Packet D z W t) (E : Builder D) : Packet E.dag z W t where
  gen := p.gen.keep E
  prop := p.prop.map (fun k => k.keep E)
  absent := by simpa using p.absent

def Packet.later (p : Packet D z W t) (h : t≤u) : Packet D z W u where
  gen := p.gen.later h
  prop := p.prop.map (fun k => k.later h)
  absent := by simpa using p.absent

end TruthMines.Core.Complexity.DivisionFree.BinaryAddition
