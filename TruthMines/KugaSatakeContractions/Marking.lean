module

public import TruthMines.KugaSatakeContractions.TorusModel
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rational markings and denominators of torus maps

The integral lattice is the span of a marked rational basis. Its points
have rational preimages. A single integer clears denominators for all
values of a rational linear map on a marked lattice.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace Tori

open TruthMines.Core.Geometry.Hodge
open scoped TensorProduct Manifold ContDiff

variable {H : Type*} [AddCommGroup H] [Module ℚ H]
  {K : Type*} [AddCommGroup K] [Module ℚ K]

variable {J : Module.End ℝ (RealSpace H)} {J' : Module.End ℝ (RealSpace K)}

namespace Model

variable (M : Model J) (N : Model J')

def mark : H →ₗ[ℚ] Coordinates M.n :=
  (M.chart.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ H 1)

theorem mark_injective : Function.Injective M.mark := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  intro x y h
  have he := M.chart.injective h
  have e := congrArg (fun z => TensorProduct.lid ℚ H (φ.rTensor H z)) he
  simpa [hφ] using e

theorem basis_mark (i : Fin (Module.finrank ℚ H)) : M.realBasis i = M.mark (M.basis i) :=
  M.realBasis_apply i

theorem mark_mem (i : Fin (Module.finrank ℚ H)) : M.mark (M.basis i) ∈ M.lattice := by
  rw [← M.basis_mark]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem lattice_rational {x : Coordinates M.n} (hx : x ∈ M.lattice) :
    ∃ y : H, M.mark y = x := by
  unfold lattice at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, (M.basis_mark i).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨v + w, map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨v, rfl⟩ := hx
    exact ⟨a • v, map_zsmul _ _ _⟩

/-- Clearing denominator relative to a rational basis. -/
def denom (B : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H) (v : H) : ℕ :=
  ∏ i, (B.repr v i).den

/-- Uniform across all periods with the same two marked lattices. -/
def multiplier (B : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H)
    (C : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K) (F : H →ₗ[ℚ] K) : ℕ :=
  ∏ i, denom C (F (B i))

theorem multiplier_ne (B : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H)
    (C : Module.Basis (Fin (Module.finrank ℚ K)) ℚ K) (F : H →ₗ[ℚ] K) :
    multiplier B C F ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Finset.prod_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _

theorem denominator (v : H) : denom M.basis v • M.mark v ∈ M.lattice := by
  let a (i : Fin (Module.finrank ℚ H)) := (M.basis.repr v i).den
  let n := ∏ i, a i
  change n • M.mark v ∈ M.lattice
  have h (i : Fin (Module.finrank ℚ H)) :
      n • M.mark (M.basis.repr v i • M.basis i) ∈ M.lattice := by
    let t := M.basis.repr v i
    have hd : t.den ∣ n := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hd
    rw [hm, mul_comm, mul_smul, ← map_nsmul]
    rw [← Nat.cast_smul_eq_nsmul ℤ m]
    apply M.lattice.smul_mem
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, map_zsmul]
    exact M.lattice.smul_mem _ (M.mark_mem i)
  have hu := M.lattice.sum_mem (t := Finset.univ) (fun i _ => h i)
  rwa [← Finset.smul_sum, ← map_sum, M.basis.sum_repr] at hu

theorem clear (F : H →ₗ[ℚ] K) (i : Fin (Module.finrank ℚ H)) :
    multiplier M.basis N.basis F • N.mark (F (M.basis i)) ∈ N.lattice := by
  let a := fun j => denom N.basis (F (M.basis j))
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  change (∏ j, a j) • N.mark (F (M.basis i)) ∈ N.lattice
  rw [hm, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℤ m]
  exact N.lattice.smul_mem _ (N.denominator _)

end Model

end Tori

end TruthMines.KugaSatakeContractions
