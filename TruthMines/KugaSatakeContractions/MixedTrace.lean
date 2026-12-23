module

public import TruthMines.KugaSatakeContractions.TestAxes
public import TruthMines.KugaSatakeContractions.TraceSign

/-!
# Diagonal and mixed traces of the spin tensors

Anticommutation kills a mixed term by two spare axes of opposite sign.
For the ordinary trace, it kills all distinct-axis terms. On the diagonal,
cyclicity allows the two auxiliary vectors to be polarized directly.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS.Descent

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {q : QuadraticForm ℝ U}

namespace Switch

variable {S : q.IsometryEquiv q} {T : Frame q}

theorem Axes.mixed (E : Axes S) (ht : T.NegativeComplement)
    (u v x y : U) (hx : x ∈ E.points) (hy : y ∈ E.points) :
    LinearMap.trace ℝ (even q)
      (Spin.kappa q u x * (Spin.evenEquiv S).toLinearMap * Spin.kappa q v y) = 0 := by
  obtain ⟨a, ha, hax, hay, hs⟩ := E.spare x y 1 (by norm_num)
  obtain ⟨b, hb, hbx, hby, hs'⟩ := E.spare x y (-1) (by norm_num)
  rw [one_smul] at hs
  rw [neg_one_smul] at hs'
  apply cancel _ (E.value ht ha) (E.value ht hb)
  intro c
  change Spin.kappa q u x (Spin.evenEquiv S (Spin.kappa q v y (left q a b c))) =
    -left q a b (Spin.kappa q u x (Spin.evenEquiv S (Spin.kappa q v y c)))
  rw [kappa_left (E.perp y hy a ha hay.symm) (E.perp y hy b hb hby.symm),
    reverse_left S hs hs', map_neg,
    kappa_left (E.perp x hx a ha hax.symm) (E.perp x hx b hb hbx.symm)]

theorem Axes.distinct (E : Axes S) (ht : T.NegativeComplement)
    (u v x y : U) (hx : x ∈ E.points) (hy : y ∈ E.points) (h : x ≠ y) :
    LinearMap.trace ℝ (even q) (Spin.kappa q u x * Spin.kappa q v y) = 0 := by
  obtain ⟨b, hb, hbx, hby, _⟩ := E.spare x y 1 (by norm_num)
  apply cancel _ (E.value ht hx) (E.value ht hb)
  intro c
  rw [Module.End.mul_apply, Module.End.mul_apply, kappa_left (E.perp y hy x hx h.symm)
    (E.perp y hy b hb hby.symm), kappa_self (E.perp x hx b hb hbx.symm)]

theorem double (q : QuadraticForm ℝ U) (u v x : U) :
    Spin.kappa q u x * Spin.kappa q v x + Spin.kappa q v x * Spin.kappa q u x =
      (q x * QuadraticMap.polar q u v) • (1 : Module.End ℝ (even q)) := by
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rw [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    Module.End.mul_apply, Module.End.mul_apply, Subalgebra.coe_add, Subalgebra.coe_smul]
  simp only [Spin.kappa_val, ← mul_assoc, ι_sq_scalar]
  rw [mul_assoc _ (ι q v), mul_assoc _ (ι q u), ← mul_add,
    add_comm (ι q v * ι q u), ι_mul_ι_add_swap, ← Algebra.commutes,
    ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, mul_comm]

theorem diagonal [FiniteDimensional ℝ (even q)] (u v x : U) :
    LinearMap.trace ℝ (even q) (Spin.kappa q u x * Spin.kappa q v x) =
      Module.finrank ℝ (even q) / (4 : ℝ) *
        QuadraticMap.polar q x x * QuadraticMap.polar q u v := by
  have e := congrArg (LinearMap.trace ℝ (even q)) (double q u v x)
  rw [map_add, LinearMap.trace_mul_comm ℝ (Spin.kappa q v x), map_smul,
    smul_eq_mul, LinearMap.trace_one] at e
  rw [QuadraticMap.polar_self, two_smul]
  linarith

def pairing (q : QuadraticForm ℝ U) (F : Module.End ℝ (even q)) (u v : U) :
    U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => LinearMap.trace ℝ (even q) (Spin.kappa q u x * F * Spin.kappa q v y))
    (by intros; rw [map_add, add_mul, add_mul, map_add])
    (by intros; rw [map_smul, smul_mul_assoc, smul_mul_assoc, map_smul])
    (by intros; rw [map_add, mul_add, map_add])
    (by intros; rw [map_smul, mul_smul_comm, map_smul])

theorem Axes.extend (E : Axes S) (B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ E.points, ∀ y ∈ E.points, B x y = 0) (x y : U) : B x y = 0 := by
  exact E.detect (B.flip y) (fun a ha => E.detect (B a) (h a ha) y) x

theorem Axes.cross_trace (E : Axes S) (ht : T.NegativeComplement) (u v x y : U) :
    LinearMap.trace ℝ (even q)
      (Spin.kappa q u x * (Spin.evenEquiv S).toLinearMap * Spin.kappa q v y) = 0 :=
  E.extend (pairing q (Spin.evenEquiv S).toLinearMap u v)
    (fun a ha b hb => E.mixed ht u v a b ha hb) x y

theorem Axes.main_trace [FiniteDimensional ℝ (even q)] (E : Axes S)
    (ht : T.NegativeComplement) (u v x y : U) :
    LinearMap.trace ℝ (even q) (Spin.kappa q u x * Spin.kappa q v y) =
      Module.finrank ℝ (even q) / (4 : ℝ) *
        QuadraticMap.polar q x y * QuadraticMap.polar q u v := by
  let k := Module.finrank ℝ (even q) / (4 : ℝ) * QuadraticMap.polar q u v
  let B := pairing q 1 u v - k • q.polarBilin
  have he (a b : U) : B a b = LinearMap.trace ℝ (even q)
      (Spin.kappa q u a * Spin.kappa q v b) - Module.finrank ℝ (even q) / (4 : ℝ) *
        QuadraticMap.polar q a b * QuadraticMap.polar q u v := by
    change LinearMap.trace ℝ (even q) (Spin.kappa q u a * 1 * Spin.kappa q v b) -
      k * QuadraticMap.polar q a b = _
    rw [mul_one]
    unfold k
    ring
  apply sub_eq_zero.mp
  rw [← he]
  refine E.extend B ?_ x y
  intro a ha b hb
  rw [he]
  by_cases h : a = b
  · rw [h, diagonal, sub_self]
  · rw [E.distinct ht u v a b ha hb h, E.perp a ha b hb h, mul_zero, zero_mul, sub_zero]

end Switch

end KS.Descent

end TruthMines.KugaSatakeContractions
