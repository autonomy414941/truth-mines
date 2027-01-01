module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Rounds

/-!
# The existing parallel adder is the physical final stage

Substituting the last two carry-save rows into the certified native
adder preserves the arithmetic instruction set, uses only actual
non-scalar wires, and preserves the numerical meaning of each
output bit. The existing splice clock adds its actual horizon.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open BinaryAddition Brent
open TruthMines.Core.Probability.ProbabilisticPolynomials (bit)

private theorem weaken_atomic {K V : Type*} {m : ℕ} {v : WireRef K V m}
    (h : atomOrGate v) : atomOrGate v.weaken := by
  rcases v with _ | (_ | _) <;> exact h

private theorem splice_input {K V U : Type*} [CommRing K] {m k : ℕ}
    (D : CircuitDag K V m) (env : U → WireRef K V m)
    (S : CircuitDag K U k) (u : U) :
    (spliceDag D env S).mapWire (.inl u)=(spliceDag D env S).ext.lift (env u) := by
  cases S <;> rfl

private theorem splice_safe {K V U : Type*} [CommRing K] {m k : ℕ}
    (D : CircuitDag K V m) (env : U → WireRef K V m) (S : CircuitDag K U k)
    (hD : D.AddMulOnly) (hA : atomicGates D) (he : ∀ u, atomOrGate (env u))
    (hS : S.AddMulOnly) (hB : atomicGates S) :
    let F := spliceDag D env S
    F.ext.dag.AddMulOnly ∧ atomicGates F.ext.dag ∧
      ∀ p, atomOrGate p → atomOrGate (F.mapWire p) := by
  induction S with
  | nil =>
    refine ⟨hD,hA,?_⟩
    rintro (u | (_ | i)) h
    · exact he u
    · exact h
    · exact i.elim0
  | @snoc j S op l r ih =>
    obtain ⟨hQ,hop⟩ := hS
    obtain ⟨hT,hl,hr⟩ := hB
    obtain ⟨hq,ht,hm⟩ := ih hQ hT
    let P := spliceDag D env S
    refine ⟨⟨hq,hop⟩,⟨ht,hm l hl,hm r hr⟩,?_⟩
    rintro (u | (_ | i)) h
    · change atomOrGate (WireRef.weaken (P.ext.lift (env u)))
      rw [← splice_input D env S u]
      exact weaken_atomic (hm (.inl u) trivial)
    · exact h
    · induction i using Fin.lastCases with
      | last =>
        change atomOrGate
          (Fin.lastCases (motive := fun _ => WireRef K V (P.ext.size+1))
            (.inr (.inr (Fin.last P.ext.size)))
            (fun i => WireRef.weaken (P.mapWire (.inr (.inr i)))) (Fin.last j))
        rw [Fin.lastCases_last]
        trivial
      | cast i =>
        change atomOrGate
          (Fin.lastCases (motive := fun _ => WireRef K V (P.ext.size+1))
            (.inr (.inr (Fin.last P.ext.size)))
            (fun i => WireRef.weaken (P.mapWire (.inr (.inr i)))) i.castSucc)
        rw [Fin.lastCases_castSucc]
        exact weaken_atomic (hm (.inr (.inr i)) trivial)

variable {n m w t : ℕ} {D : ADag n m}

def Row.readWord (R : Row D w t) (x y : BitVec n) : BitVec w :=
  packWord (fun i => R.digits i x y)

theorem Row.readWord_value (R : Row D w t) (x y : BitVec n) :
    (R.readWord x y).toNat=R.value x y := packWord_weight _

/-- Read all low wires of the already proved binary adder, using the
two actual lists of supplied signal references as its inputs. -/
theorem finishAdd (hw : 0<w) (hD : D.AddMulOnly) (hA : atomicGates D)
    (R S : Row D w t) :
    ∃ c : MultiCircuit B (Inputs n) (Fin w),
      c.dag.AddMulOnly ∧ atomicGates c.dag ∧ (∀ i, atomOrGate (c.outs i)) ∧
      c.size≤m+14*w ∧ horizon c.dag≤max (horizon D) (t+(2*Nat.clog 2 w+2)) ∧
      ∀ (x y : BitVec n) (i : Fin w), MvPolynomial.eval (inputs x y) (c.eval i) =
        bit B ((R.readWord x y+S.readWord x y).getLsbD i.val) := by
  obtain ⟨g,hg,hga,ho,hs,ht,hv⟩ := suppliedBinaryAdder w hw
  let env (v : Inputs w) : WireRef B (Inputs n) m :=
    if v.1 then (S.wire v.2).port.wire.val else (R.wire v.2).port.wire.val
  have he (v : Inputs w) : atomOrGate (env v) := by
    rcases v with ⟨s,i⟩
    cases s
    · exact (R.wire i).port.wire.property
    · exact (S.wire i).port.wire.property
  have htE (v : Inputs w) : arrival D (env v)≤t := by
    rcases v with ⟨s,i⟩
    cases s
    · exact (R.wire i).port.ready
    · exact (S.wire i).port.ready
  let P := spliceDag D env g.dag
  obtain ⟨hp,hpa,hpout⟩ := splice_safe D env g.dag hD hA he hg hga
  let C : MultiCircuit B (Inputs n) (Fin w) :=
    ⟨P.ext.size,P.ext.dag,fun i => P.mapWire (g.outs (.some i))⟩
  have hc : C.size≤m+14*w := by
    change P.ext.size≤_
    rw [P.size_eq]
    exact Nat.add_le_add_left hs m
  have hP : horizon P.ext.dag≤max (horizon D) (t+horizon g.dag) :=
    (SignedDigitAddition.splice_clock D env t htE g.dag).1
  refine ⟨C,hp,hpa,fun i => hpout _ (ho (.some i)),hc,
    hP.trans (max_le_max_left _ (Nat.add_le_add_left ht t)),?_⟩
  intro x y i
  have inputEq : (fun v => MvPolynomial.eval (inputs x y) (evalWire D (env v))) =
      inputs (R.readWord x y) (S.readWord x y) := by
    funext v
    rcases v with ⟨s,j⟩
    cases s
    · change MvPolynomial.eval _ (evalWire D (R.wire j).port.wire.val)=
        bit B ((R.readWord x y).getLsbD j.val)
      rw [(R.wire j).port.eval,(R.wire j).agrees]
      exact congrArg (bit B) (packWord_bit (fun i => R.digits i x y) j).symm
    · change MvPolynomial.eval _ (evalWire D (S.wire j).port.wire.val)=
        bit B ((S.readWord x y).getLsbD j.val)
      rw [(S.wire j).port.eval,(S.wire j).agrees]
      exact congrArg (bit B) (packWord_bit (fun i => S.digits i x y) j).symm
  change MvPolynomial.eval (inputs x y) (evalWire P.ext.dag (P.mapWire (g.outs (.some i))))=_
  rw [P.mapWire_eval]
  change MvPolynomial.eval₂Hom (RingHom.id B) (inputs x y)
    (MvPolynomial.bind₁ (fun u => evalWire D (env u)) (g.eval (.some i)))=_
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval (fun u => MvPolynomial.eval (inputs x y) (evalWire D (env u)))
    (g.eval (.some i))=_
  rw [inputEq]
  exact hv (R.readWord x y) (S.readWord x y) (.some i)

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
