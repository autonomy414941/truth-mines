module

public import TruthMines.ThermalPressure.Sweep
public import Mathlib.Data.Finset.NoncommProd

/-!
# Products of central single-link operators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {L : ℕ} [NeZero L]

variable {q d : LinkFn}

/-- Product of the same central convolution on a prescribed edge set.
The ambient operator algebra need not be commutative. -/
def layer (s : Finset (Edge L)) (hq : Central q) : Op L :=
  s.noncommProd (fun e => linkOp e hq) fun _ _ _ _ _ => linkOp_commute _ _ hq hq

@[simp] theorem layer_empty (hq : Central q) : layer (L := L) ∅ hq = 1 := rfl

theorem layer_insert {s : Finset (Edge L)} {e : Edge L} (he : e ∉ s) (hq : Central q) :
    layer (insert e s) hq = linkOp e hq * layer s hq := by
  exact Finset.noncommProd_insert_of_notMem s e (fun i => linkOp i hq)
    (fun _ _ _ _ _ => linkOp_commute _ _ hq hq) he

theorem layer_split (s : Finset (Edge L)) (hq : Central q) :
    layer Finset.univ hq = layer s hq * layer sᶜ hq := by
  conv_lhs => rw [← Finset.union_compl s]
  exact Finset.noncommProd_union_of_disjoint (disjoint_compl_right (a := s)) _ _

theorem commute_layer (s : Finset (Edge L)) (hq : Central q) (A : Op L)
    (ha : ∀ e ∈ s, Commute A (linkOp e hq)) : Commute A (layer s hq) :=
  Finset.noncommProd_commute s _ _ A ha

theorem layer_commute (s t : Finset (Edge L)) (hq : Central q) (hd : Central d) :
    Commute (layer s hq) (layer t hd) := by
  apply commute_layer
  intro e _
  exact (commute_layer _ _ _ (fun f _ => linkOp_commute e f hd hq)).symm

theorem layer_smooth (s : Finset (Edge L)) (β : ℝ) (hq : Central q) :
    layer s (stepK_central β) * layer s hq = layer s (hq.smooth β) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hc := commute_layer s (stepK_central β) (linkOp e hq)
      (fun f _ => linkOp_commute _ _ _ _)
    rw [layer_insert he, layer_insert he, layer_insert he, mul_assoc, ← mul_assoc (layer s _),
      ← hc.eq, mul_assoc (linkOp e hq), ih, ← mul_assoc, linkOp_smooth]

theorem layer_apply (s : Finset (Edge L)) (hq : Central q) (v : State L) :
    (layer s hq v).1 = sweep s q v.1 := by
  induction s using Finset.induction_on with
  | empty => rw [layer_empty, one_apply_eq_self, sweep_empty]
  | @insert e s he ih =>
    rw [layer_insert he, mul_apply_eq_comp, linkOp_apply, ih, sweep_insert he]

theorem layer_univ (hq : Central q) (v : State L) :
    (layer Finset.univ hq v).1 =
      ∫ U, (∏ e, q (U e)) • rightRegular (law L) U v.1 ∂law L := by
  have ht (U : Slice L) : mask Finset.univ U = U := by ext i : 1; simp [mask]
  simp only [layer_apply, sweep, density, ht]

end TruthMines.ThermalPressure
