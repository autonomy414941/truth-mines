module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

/-!
# The Kuga–Satake tensor on the even algebra

The two vector multiplications act from different sides. All the
maps here are linear maps on the even subalgebra itself.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace KS

open CliffordAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The weight-one space of the even Kuga–Satake construction. -/
abbrev H (q : QuadraticForm K V) := ↥(even q)

/-- The element xy of the even Clifford algebra. -/
abbrev pair (q : QuadraticForm K V) : V →ₗ[K] V →ₗ[K] H q := (even.ι q).bilin

theorem pair_coe (q : QuadraticForm K V) (x y : V) :
    (pair q x y : CliffordAlgebra q) = ι q x * ι q y := rfl

theorem pair_self (q : QuadraticForm K V) (x : V) :
    pair q x x = algebraMap K (H q) (q x) := (even.ι q).contract x

theorem pair_swap (q : QuadraticForm K V) (x y : V) :
    pair q x y + pair q y x = algebraMap K (H q) (QuadraticMap.polar q x y) :=
  Subtype.ext (ι_mul_ι_add_swap x y)

/-- A convenient induction on vectors of the weight-one space. -/
@[elab_as_elim] theorem induction {q : QuadraticForm K V} {P : H q → Prop}
    (scalar : ∀ t : K, P (t • (1 : H q)))
    (add : ∀ x y, P x → P y → P (x + y))
    (step : ∀ x y z, P z → P (pair q x y * z)) (u : H q) : P u := by
  obtain ⟨u,hu⟩ := u
  induction u, hu using even_induction q with
  | algebraMap t =>
    have h := scalar t
    rw [← Algebra.algebraMap_eq_smul_one] at h
    exact h
  | add x y hx hy ihx ihy => exact add _ _ ihx ihy
  | ι_mul_ι_mul a b x hx ih => exact step a b _ ih

theorem sandwich (q : QuadraticForm K V) (x v : V) (u : H q) :
    ι q x * u.val * ι q v ∈ even q := by
  have h := evenOdd_mul_le q 1 0
    (Submodule.mul_mem_mul (ι_mem_evenOdd_one q x) (show u.val ∈ evenOdd q 0 from u.property))
  have e := evenOdd_mul_le q (1 + 0) 1 (Submodule.mul_mem_mul h (ι_mem_evenOdd_one q v))
  rw [show (1 + 0 + 1 : ZMod 2) = 0 by decide] at e
  exact e

/-- The Kuga–Satake tensor x ↦ (u ↦ xuv), with auxiliary vector v. -/
def κ (q : QuadraticForm K V) (v : V) : V →ₗ[K] Module.End K (H q) :=
  LinearMap.mk₂ K (fun x u => ⟨ι q x * u.val * ι q v, sandwich q x v u⟩)
    (fun _ _ _ => by apply Subtype.ext; simp only [map_add, add_mul]; rfl)
    (fun _ _ _ => by apply Subtype.ext; simp only [map_smul, smul_mul_assoc]; rfl)
    (fun _ _ _ => by apply Subtype.ext; simp only [Subalgebra.coe_add, mul_add, add_mul])
    (fun _ _ _ => by
      apply Subtype.ext
      simp only [Subalgebra.coe_smul, mul_smul_comm, smul_mul_assoc])

theorem κ_coe (q : QuadraticForm K V) (v x : V) (u : H q) :
    (κ q v x u : CliffordAlgebra q) = ι q x * u.val * ι q v := rfl

theorem κ_one (q : QuadraticForm K V) (v x : V) : κ q v x 1 = pair q x v := by
  apply Subtype.ext
  rw [κ_coe, Subalgebra.coe_one, mul_one, pair_coe]

theorem κ_mul (q : QuadraticForm K V) (v x y z : V) (u : H q) :
    κ q v x (pair q y z * u) = pair q x y * κ q v z u := by
  apply Subtype.ext
  simp only [κ_coe, Subalgebra.coe_mul, pair_coe, mul_assoc]

theorem κ_comp (q : QuadraticForm K V) (w v x y : V) (u : H q) :
    κ q w x (κ q v y u) = pair q x y * u * pair q v w := by
  apply Subtype.ext
  simp only [κ_coe, Subalgebra.coe_mul, pair_coe, mul_assoc]

theorem κ_twice (q : QuadraticForm K V) (v x y : V) (u : H q) :
    κ q v x (κ q v y u) = q v • (pair q x y * u) := by
  rw [κ_comp, pair_self, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

theorem κ_square (q : QuadraticForm K V) (v x : V) (u : H q) :
    κ q v x (κ q v x u) = q v • q x • u := by
  rw [κ_twice, pair_self, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end KS

end

end TruthMines.MixedRamification
