module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.UnitaryCommutant
public import Mathlib.Algebra.Group.IsCommutative
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHomogeneousCoefficients
public import TruthMines.Core.LinearAlgebra.UnitarySpectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The actual maximal diagonal torus of SU(N)

The diagonal subgroup is the compact group of unit phases with product
one. The subgroup Haar measure is the existing normalized compact
subgroup Haar measure. Every element of SU(N) is conjugate under SU(N)
to a member of this torus.

See Bump, *Lie Groups*, 2nd ed., Chapters 16–17.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators
open Matrix MeasureTheory Finset Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

open TruthMines.Core.LinearAlgebra

open CompactHarmonic.Homogeneous

variable {N : ℕ}

/-- The closed diagonal subgroup of the actual special unitary group. -/
def diagonalTorus (N : ℕ) : Subgroup (SUN N) where
  carrier := {g | g.val.IsDiag}
  one_mem' := Matrix.isDiag_one
  mul_mem' := by
    intro g h hg hh
    change (g.val * h.val).IsDiag
    change g.val.IsDiag at hg; change h.val.IsDiag at hh
    rw [← hg.diagonal_diag, ← hh.diagonal_diag, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  inv_mem' := by
    intro g hg
    change g.val.IsDiag at hg
    exact hg.conjTranspose

abbrev Torus (N : ℕ) : Type := ↥(diagonalTorus N)

/-- The diagonal coordinates of a torus element. -/
def coord (t : Torus N) (i : Fin N) : ℂ := t.val.val i i

theorem matrix_eq_diagonal (t : Torus N) :
    t.val.val = Matrix.diagonal (coord t) := (Matrix.IsDiag.diagonal_diag t.prop).symm

theorem coord_injective : Function.Injective (coord (N := N)) := by
  intro t s h
  apply Subtype.ext
  apply Subtype.ext
  rw [matrix_eq_diagonal t, matrix_eq_diagonal s,h]

theorem coord_norm (t : Torus N) (i : Fin N) : ‖coord t i‖ = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp t.val.prop).1
  rw [matrix_eq_diagonal] at h
  exact CStarRing.norm_of_mem_unitary ((Pi.mem_unitary_iff.mp (Matrix.diagonal_mem_unitary.mp h)) i)

theorem coord_ne_zero (t : Torus N) (i : Fin N) : coord t i ≠ 0 := by
  intro h
  simpa [h] using coord_norm t i

theorem coord_prod (t : Torus N) : ∏ i, coord t i = 1 := by
  have h := (Matrix.mem_specialUnitaryGroup_iff.mp t.val.prop).2
  rw [matrix_eq_diagonal, Matrix.det_diagonal] at h
  exact h

/-- Conversely, every collection of unit phases with product one is a
member of the actual torus. -/
def ofCoords (z : Fin N → ℂ) (hn : ∀ i, ‖z i‖ = 1) (hp : ∏ i, z i = 1) : Torus N :=
  ⟨⟨Matrix.diagonal z, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨
    Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr (fun i => by
      rw [Unitary.mem_iff]
      constructor
      · rw [complex_star_mul_eq_norm_sq, hn]; norm_num
      · rw [complex_mul_star_eq_norm_sq, hn]; norm_num)),
    by rwa [Matrix.det_diagonal]⟩⟩, Matrix.isDiag_diagonal _⟩

@[simp] theorem coord_ofCoords (z : Fin N → ℂ) (hn hp) (i : Fin N) :
    coord (ofCoords z hn hp) i = z i := Matrix.diagonal_apply_eq _ _

@[simp] theorem coord_one (i : Fin N) : coord (1 : Torus N) i = 1 := Matrix.one_apply_eq _

@[simp] theorem coord_mul (t s : Torus N) (i : Fin N) :
    coord (t*s) i = coord t i * coord s i := by
  change (t.val.val*s.val.val) i i = _
  rw [matrix_eq_diagonal t, matrix_eq_diagonal s, Matrix.diagonal_mul_diagonal]
  simp

@[simp] theorem coord_inv (t : Torus N) (i : Fin N) :
    coord t⁻¹ i = (coord t i)⁻¹ := by
  have h := coord_mul t t⁻¹ i
  rw [mul_inv_cancel,coord_one] at h
  exact ((mul_eq_one_iff_inv_eq₀ (coord_ne_zero t i)).mp h.symm).symm

instance (N : ℕ) : IsMulCommutative (Torus N) where
  is_comm := ⟨fun t s => by
    apply coord_injective
    funext i
    simp [mul_comm]⟩

/-- Every coordinate is a character valued in the nonzero complex numbers. -/
def coordUnit (i : Fin N) : Torus N →* ℂˣ where
  toFun t := Units.mk0 (coord t i) (coord_ne_zero t i)
  map_one' := Units.ext (coord_one i)
  map_mul' t s := Units.ext (coord_mul t s i)

theorem coord_zpow (t : Torus N) (m : ℤ) (i : Fin N) :
    coord (t^m) i = coord t i ^ m := by
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) (map_zpow (coordUnit i) t m)
  simpa [coordUnit, Units.val_zpow_eq_zpow_val] using h

theorem continuous_coord (i : Fin N) : Continuous (fun t : Torus N => coord t i) := by
  have h1 : Continuous (fun t : Torus N => t.val) := continuous_subtype_val
  have h2 : Continuous (fun g : SUN N => g.val) := continuous_subtype_val
  exact (continuous_apply i).comp ((continuous_apply i).comp (h2.comp h1))

instance (N : ℕ) : IsClosed (diagonalTorus N : Set (SUN N)) := by
  have h : (diagonalTorus N : Set (SUN N)) =
      ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {g : SUN N | g.val i j = 0} := by
    ext g
    simp [diagonalTorus, Matrix.IsDiag, Pairwise]
  rw [h]
  have h2 : Continuous (fun g : SUN N => g.val) := continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp h2)) continuous_const

instance (N : ℕ) : CompactSpace (Torus N) :=
  isCompact_iff_compactSpace.mp (inferInstance : IsClosed (diagonalTorus N : Set (SUN N))).isCompact

/-- The Haar probability of the actual maximal torus. -/
abbrev torusHaar (N : ℕ) : Measure (Torus N) := subgroupHaar (diagonalTorus N)

/-- Every element of SU(N) is special-unitarily conjugate to a diagonal element. -/
theorem exists_torus_conjugate (hN : 0 < N) (g : SUN N) :
    ∃ (v : SUN N) (t : Torus N), g = v * t.val * v⁻¹ := by
  let U := CompactGraph.sunUnitaryInclusion N g
  obtain ⟨W,d,hd,hg⟩ := TruthMines.Core.LinearAlgebra.unitary_spectral_diagonalization U
  have hgu : g.val = W.val * Matrix.diagonal d * W.valᴴ := hg
  have hWW : W.val * W.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.prop
  have hdetW : W.val.det * W.valᴴ.det = 1 := by
    rw [← Matrix.det_mul,hWW,Matrix.det_one]
  have hprod : ∏ i, d i = 1 := by
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.prop).2
    rw [hgu, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm,hdetW,one_mul] at hdet
    exact hdet
  obtain ⟨z,v,hz,hW⟩ := SUNSchurWeingarten.scalar_times_sun hN W.prop
  refine ⟨v,ofCoords d hd hprod,Subtype.ext ?_⟩
  change g.val = v.val * Matrix.diagonal d * v.valᴴ
  rw [hgu,hW,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  have h : z * star z = 1 := by rw [complex_mul_star_eq_norm_sq,hz]; norm_num
  rw [h,one_smul]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
