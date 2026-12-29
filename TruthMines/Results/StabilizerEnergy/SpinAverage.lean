module

public import TruthMines.Results.StabilizerEnergy.Dephase
public import TruthMines.Core.InformationTheory.Quantum.Stabilizer.BinaryWeyl
public import TruthMines.Results.StabilizerEnergy.ReadoutEntropy

/-!
# A uniform conjugation average for arbitrary binary Pauli blocks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n : ℕ}

def bySpin (p : Word n) (T : Op n) : Op n := spin p * T * spin p

theorem bySpin_ap (p : Word n) (T : Op n) (u : Vec n) :
    bySpin p T u = spin p (T (spin p u)) := rfl

theorem spin_symm (p : Word n) : (spin p).IsSymmetric := by
  intro u v
  simpa only [spin_sq] using spin_inner p u (spin p v)

theorem spin_product (p q : Word n) : ∃ c : ℂ, ∀ v,
    spin p (spin q v) = c • spin (p+q) v := by
  have hp : phase (p+q) ≠ 0 := phase_ne _
  refine ⟨phase q * (phase p * sign (dotProduct q.2 p.1)) * (phase (p+q))⁻¹, ?_⟩
  intro v
  rw [spin_apply q, map_smul, spin_apply p, pauli_comp, spin_apply, smul_smul, smul_smul,
    smul_smul, mul_assoc _ (phase (p+q))⁻¹, inv_mul_cancel₀ hp, mul_one, mul_assoc]

theorem bySpin_comp (p q : Word n) (T : Op n) :
    bySpin p (bySpin q T) = bySpin (p+q) T := by
  obtain ⟨c, hc⟩ := spin_product p q
  have h (v : Vec n) :
      bySpin p (bySpin q T) (spin p (spin q v)) = bySpin (p+q) T (spin p (spin q v)) := by
    rw [bySpin_ap, spin_sq, bySpin_ap, spin_sq, hc, hc, map_smul, bySpin_ap, spin_sq]
  apply LinearMap.ext
  intro v
  simpa only [spin_sq] using h (spin q (spin p v))

theorem spin_unit (p : Word n) : spin p * spin p = 1 := by
  apply LinearMap.ext
  exact spin_sq p

theorem bySpin_fixed (p : Word n) {T : Op n} (h : Commute (spin p) T) :
    bySpin p T = T := by
  rw [bySpin, h.eq, mul_assoc, spin_unit, mul_one]

theorem bySpin_dual (p : Word n) (T U : Op n) :
    rtr (bySpin p T * U) = rtr (T * bySpin p U) := by
  rw [bySpin, bySpin, mul_assoc (spin p) T, mul_assoc (spin p), rtr_comm,
    mul_assoc, mul_assoc, mul_assoc]

theorem bySpin_energy (p : Word n) (T : Op n) (x : Vec n) :
    energy (bySpin p T) x = energy T (spin p x) := by
  rw [energy, bySpin_ap, ← spin_symm]
  rfl

theorem bySpin_symm (p : Word n) {T : Op n} (ht : T.IsSymmetric) : (bySpin p T).IsSymmetric := by
  intro v w
  rw [bySpin_ap, bySpin_ap, spin_symm, ht, spin_symm]

variable (A : Block n)

/-- A factor of 1/|A| in the normalized sum. The trivial block is allowed. -/
def invSize : ℝ := (Fintype.card A : ℝ)⁻¹

theorem invSize_pos : 0 < invSize A := by
  have h : 0 < Fintype.card A := Fintype.card_pos
  exact inv_pos.mpr (by exact_mod_cast h)

theorem invSize_cancel : invSize A * (Fintype.card A : ℝ) = 1 := by
  have h : 0 < Fintype.card A := Fintype.card_pos
  exact inv_mul_cancel₀ (by exact_mod_cast h.ne')

def twirl (T : Op n) : Op n := (invSize A : ℂ) • ∑ p : A, bySpin p T

theorem twirl_fixed {T : Op n} (h : ∀ p ∈ A, Commute (spin p) T) :
    twirl A T = T := by
  have e (p : A) : bySpin p.val T = T :=
    bySpin_fixed (T := T) p.val (h p.val p.property)
  have r := congrArg Complex.ofReal (invSize_cancel A)
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one] at r
  have es : (∑ p : A, bySpin p.val T) = ∑ _p : A, T :=
    sum_congr rfl fun p _ => e p
  rw [twirl, es, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, r, one_smul]

theorem twirl_comm (T : Op n) (p : Word n) (hp : p ∈ A) :
    Commute (spin p) (twirl A T) := by
  have e : bySpin p (twirl A T) = twirl A T := by
    rw [bySpin, twirl, mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    apply congrArg (_ • ·)
    apply Fintype.sum_equiv (Equiv.addLeft (⟨p, hp⟩ : A))
    intro q
    exact bySpin_comp p q T
  have he := congrArg (· * spin p) e
  rw [bySpin, mul_assoc (spin p * twirl A T), spin_unit, mul_one] at he
  exact he

theorem twirl_dual (T U : Op n) : rtr (twirl A T * U) = rtr (T * twirl A U) := by
  rw [twirl, twirl, smul_mul_assoc, mul_smul_comm, rtr_real, rtr_real, sum_mul, mul_sum,
    rtr_sum, rtr_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ => bySpin_dual _ _ _)

end TruthMines.Results.StabilizerEnergy
