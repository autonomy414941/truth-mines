module

public import TruthMines.KugaSatakeContractions.Metric
public import Mathlib.LinearAlgebra.Trace

/-!
# Detecting zero trace by an even Clifford product

Left multiplication by the product of two nonisotropic vectors is
invertible. Its commutation relations with the prescribed tensors and
with changes of sign give the trace cancellation used below.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Switch

def left (q : QuadraticForm ℝ U) (a b : U) : Module.End ℝ (even q) :=
  LinearMap.mulLeft ℝ ((even.ι q).bilin a b)

theorem left_apply (a b : U) (c : even q) : left q a b c = (even.ι q).bilin a b * c := rfl

theorem left_val (a b : U) (c : even q) :
    (left q a b c).val = ι q a * ι q b * c.val := rfl

theorem left_prod (q : QuadraticForm ℝ U) (a b : U) :
    left q b a * left q a b = (q a * q b) • (1 : Module.End ℝ (even q)) := by
  apply LinearMap.ext
  intro c
  rw [Module.End.mul_apply, left_apply, left_apply, ← mul_assoc,
    EvenHom.contract_mid, EvenHom.contract, smul_mul_assoc, ← Algebra.smul_def,
    smul_smul]
  rfl

theorem cancel (F : Module.End ℝ (even q)) {a b : U}
    (ha : q a ≠ 0) (hb : q b ≠ 0)
    (h : ∀ c, F (left q a b c) = -left q a b (F c)) :
    LinearMap.trace ℝ (even q) F = 0 := by
  have he : F * left q a b = -(left q a b * F) := LinearMap.ext h
  have e := LinearMap.trace_mul_comm ℝ (left q b a * F) (left q a b)
  have en : left q b a * -(left q a b * F) = -(left q b a * (left q a b * F)) :=
    LinearMap.ext fun x => map_neg (left q b a) ((left q a b * F) x)
  rw [mul_assoc, he, en, ← mul_assoc, ← mul_assoc, left_prod, left_prod,
    mul_comm (q b), smul_mul_assoc, one_mul, map_neg, map_smul,
    smul_eq_mul] at e
  apply (mul_eq_zero.mp (show q a * q b * LinearMap.trace ℝ (even q) F = 0
    by linarith)).resolve_left (mul_ne_zero ha hb)

theorem anti {a b : U} (h : QuadraticMap.polar q a b = 0) :
    ι q a * ι q b = -(ι q b * ι q a) := by
  have e := ι_mul_ι_add_swap (Q := q) a b
  rw [h, map_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem kappa_left {x a b : U} (ha : QuadraticMap.polar q x a = 0)
    (hb : QuadraticMap.polar q x b = 0) (d : U) (c : even q) :
    Spin.kappa q d x (left q a b c) = left q a b (Spin.kappa q d x c) := by
  apply Subtype.ext
  rw [Spin.kappa_val, left_val, left_val, Spin.kappa_val, ← mul_assoc (ι q x),
    ← mul_assoc (ι q x), anti ha, neg_mul, mul_assoc (ι q a) (ι q x), anti hb]
  simp only [mul_neg, neg_neg, mul_assoc]

theorem kappa_self {a b : U} (hab : QuadraticMap.polar q a b = 0) (d : U)
    (c : even q) :
    Spin.kappa q d a (left q a b c) = -left q a b (Spin.kappa q d a c) := by
  apply Subtype.ext
  rw [Spin.kappa_val, left_val, Subalgebra.coe_neg, left_val, Spin.kappa_val]
  rw [← mul_assoc (ι q a), ← mul_assoc (ι q a)]
  conv_rhs =>
    rw [mul_assoc (ι q a) c.val, ← mul_assoc _ (ι q a), mul_assoc (ι q a) (ι q b),
      show ι q b * ι q a = -(ι q a * ι q b) from by rw [anti hab, neg_neg]]
  simp only [mul_neg, neg_mul, neg_neg, mul_assoc]

theorem reverse_left (S : q.IsometryEquiv q) {a b : U} (ha : S a = a) (hb : S b = -b)
    (c : even q) :
    Spin.evenEquiv S (left q a b c) = -left q a b (Spin.evenEquiv S c) := by
  rw [left_apply, map_mul, Spin.evenEquiv_ι, ha, hb, map_neg, neg_mul, left_apply]

end Switch

end KS.Descent

end TruthMines.KugaSatakeContractions
