module

public import TruthMines.Results.StabilizerEnergy.SpinAverage
public import TruthMines.Results.StabilizerEnergy.DensityTest
public import TruthMines.Results.StabilizerEnergy.Coherence

/-!
# Order on invariant tests survives Pauli twirling
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m : ℕ} (A : Block n)

theorem energy_real (c : ℝ) (T : Op n) (x : Vec n) :
    energy ((c : ℂ) • T) x = c * energy T x := by
  rw [energy, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul, energy]

theorem real_symm {T : Op n} (c : ℝ) (h : T.IsSymmetric) : ((c : ℂ) • T).IsSymmetric := by
  intro v w
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h]

theorem sum_symm {α : Type} [Fintype α] (F : α → Op n) (h : ∀ a, (F a).IsSymmetric) :
    (∑ a, F a).IsSymmetric := by
  intro v w
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, inner_sum]
  exact sum_congr rfl fun a _ => h a v w

theorem twirl_symm {T : Op n} (h : T.IsSymmetric) : (twirl A T).IsSymmetric :=
  real_symm _ (sum_symm (fun p : A => bySpin p.val T)
    (fun p => bySpin_symm (T := T) p.val h))

theorem twirl_one : twirl A 1 = 1 := twirl_fixed A (fun _ _ => Commute.one_right _)

theorem Model.comm_block (S : Model n m) (i : Fin m) (p : Word n)
    (h : ∀ q ∈ S.block i, Compatible p q) : Commute (spin p) (S.term i) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro x
  simp only [Module.End.mul_apply, term, LinearMap.sum_apply, map_sum]
  apply sum_congr rfl
  intro q hq
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, spin_move (h q (mem_elements.mp hq))]

theorem Model.twirl_term (S : Model n m) (i : Fin m) (h : Across A (S.block i)) :
    twirl A (S.term i) = S.term i :=
  twirl_fixed _ fun p hp => S.comm_block i p (h p hp)

namespace Density

variable (ρ : Density n)

def averaged (A : Block n) : Density n where
  op := twirl A ρ.op
  symm := twirl_symm A ρ.symm
  nonneg x := by
    rw [twirl, energy_real, energy_sum]
    apply mul_nonneg (invSize_pos A).le
    apply sum_nonneg
    intro p _
    rw [bySpin_energy]
    exact ρ.nonneg _
  mass := by
    change rtr (twirl A ρ.op) = _
    have h := twirl_dual A 1 ρ.op
    rw [twirl_one, one_mul, one_mul] at h
    exact h.symm.trans ρ.mass

theorem avg_averaged (T : Op n) : (ρ.averaged A).avg T = ρ.avg (twirl A T) :=
  (twirl_dual A _ _).symm

theorem spin_permute (p : Word n) (x : Bits n) :
    ∃ c : ℂ, spin p (standard x) = c • standard (x+p.1) := by
  refine ⟨phase p * (if dotProduct p.2 (x+p.1) = 0 then 1 else -1), ?_⟩
  apply PiLp.ext
  intro y
  rw [spin_apply, PiLp.smul_apply, pauli_apply, std_eval, PiLp.smul_apply, std_eval]
  have he : y + p.1 = x ↔ y = x+p.1 := by
    constructor
    · rintro rfl
      rw [add_assoc, bits_self, add_zero]
    · rintro rfl
      rw [add_assoc, bits_self, add_zero]
  by_cases hy : y = x+p.1
  · rw [ite_eq_left (he.mpr hy), ite_eq_left hy, hy]
    simp
  · rw [ite_eq_right (mt he.mp hy), ite_eq_right hy]
    simp

theorem averaged_diagonal (h : ρ.diagonal) : (ρ.averaged A).diagonal := by
  intro x
  let f := fun p : A => ρ.d (x+p.val.1)
  have e (p : A) : bySpin p ρ.op (standard x) = (f p : ℂ) • standard x := by
    obtain ⟨c, hc⟩ := spin_permute p x
    have ee : ρ.op (spin p (standard x)) = (f p : ℂ) • spin p (standard x) := by
      rw [hc, map_smul, h, smul_comm]
      rfl
    rw [bySpin_ap, ee, map_smul, spin_sq]
  have ea : (ρ.averaged A).op (standard x) =
      ((invSize A * ∑ p : A, f p : ℝ) : ℂ) • standard x := by
    change twirl A ρ.op (standard x) = _
    simp only [twirl, LinearMap.smul_apply, LinearMap.sum_apply, e, ← Finset.sum_smul,
      smul_smul, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [energy_eigen (norm_std _) ea, ea]

def invariant (A : Block n) : Prop := ∀ p ∈ A, Commute (spin p) ρ.op

def guarded (ω : Density n) (A : Block n) (R : ℝ) : Prop :=
  ∀ σ : Density n, σ.invariant A → ρ.avg σ.op ≤ R * ω.avg σ.op

variable {ρ A} {ω : Density n} {R : ℝ}

theorem guarded.averaged_below (h : ρ.guarded ω A R) :
    (ρ.averaged A).below (ω.averaged A) R := by
  apply below_of_tests
  intro σ
  rw [avg_averaged, avg_averaged]
  exact h (σ.averaged A) (twirl_comm A σ.op)

theorem guarded.coherence (h : ρ.guarded ω A R) (hr : 0 < R) (hd : ω.diagonal) :
    (ρ.averaged A).coherence ≤ Real.log R :=
  h.averaged_below.coherence_le hr (ω.averaged_diagonal A hd)

end Density

end TruthMines.Results.StabilizerEnergy
