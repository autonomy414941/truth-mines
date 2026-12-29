module

public import TruthMines.Results.PolynomialPegs.Reflection
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Polynomial
open scoped ComplexConjugate
variable {d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Nodes (d : ℕ) (ι : Type) [Fintype ι] where
  z : ι → ℂ
  unit : ∀ i, ‖z i‖ = 1
  inj : Function.Injective z
  size : Fintype.card ι = 2*d+2

abbrev Rest (a : ι) := {i : ι // i ≠ a}

namespace Nodes

variable (s : Nodes d ι) (a : ι)

theorem restCount : Fintype.card (Rest a) = Fintype.card ι - 1 := by
  simp [Rest]

theorem vanish (P : ℂ[X]) (hP : P.natDegree ≤ 2*d)
    (he : ∀ i, i ≠ a → P.eval (s.z i) = 0) : P = 0 := by
  refine P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun i : Rest a => s.z i) (s.inj.comp Subtype.val_injective) (fun i => he i i.2) ?_
  rw [restCount, s.size]
  omega

theorem recover (u : Frame d) (he : ∀ i, i ≠ a → radial (s.z i) u = 0) :
    u = 0 := by
  apply clear_inj
  apply s.vanish a _ (clear_bound u)
  intro i hi
  rw [clear_eval u (s.unit i), he i hi]
  simp

def readings : Frame d →ₗ[ℝ] (Rest a → ℝ) :=
  LinearMap.pi fun i => radial (s.z i)

theorem readings_bijective : Function.Bijective (s.readings a) := by
  have hh : Function.Injective (s.readings a) := by
    refine (injective_iff_map_eq_zero _).2 fun u h => s.recover a _ ?_
    intro i hi
    exact congrFun h ⟨i,hi⟩
  refine ⟨hh, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hh⟩
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, restCount, s.size]
  simp [Complex.finrank_real_complex]
  omega

def sectionMap : Frame d ≃L[ℝ] (Rest a → ℝ) :=
  (LinearEquiv.ofBijective (s.readings a) (s.readings_bijective a)).toContinuousLinearEquiv

def project : (ι → ℝ) →ₗ[ℝ] (Rest a → ℝ) :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

def decode : (ι → ℝ) →ₗ[ℝ] Frame d :=
  (s.sectionMap a).symm.toLinearEquiv.toLinearMap.comp (project a)

theorem read_decode (y : ι → ℝ) (i : ι) (hi : i ≠ a) :
    radial (s.z i) (s.decode a y) = y i :=
  congrFun ((s.sectionMap a).apply_symm_apply (project a y)) ⟨i,hi⟩

/-- Eliminate the frame coefficients. The missing sample contributes one scalar. -/
def defect : (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj a - (radial (s.z a)).comp (s.decode a)

theorem defect_iff (y : ι → ℝ) : s.defect a y = 0 ↔
    ∀ i, radial (s.z i) (s.decode a y) = y i := by
  change y a - radial (s.z a) (s.decode a y) = 0 ↔ _
  constructor
  · intro h i
    by_cases hi : i = a
    · exact hi.symm ▸ (sub_eq_zero.mp h).symm
    exact s.read_decode a y i hi
  · exact fun h => sub_eq_zero.mpr (h a).symm

end Nodes

end TruthMines.PolynomialPegs
