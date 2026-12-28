module

public import TruthMines.Results.SquarefulTriples.Directions
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# A lattice in the complex plane with prescribed basis
-/

open Module MeasureTheory ZSpan

@[expose] public noncomputable section

namespace SquarefulTriples.Planar

abbrev PlaneBasis := Basis (Fin 2) ℝ ℂ

variable (b : PlaneBasis)

lemma realize (v : Fin 2 → ℂ) (h : Complex.basisOneI.det v ≠ 0) :
    ∃ b : PlaneBasis, ⇑b = v := by
  have hl : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp Complex.basisOneI.equivFun.toLinearMap
    rw [Basis.det_apply] at h
    exact Matrix.linearIndependent_cols_of_det_ne_zero h
  have hc : Fintype.card (Fin 2) = finrank ℝ ℂ := by simp
  exact ⟨_,coe_basisOfLinearIndependentOfCardEqFinrank hl hc⟩

abbrev lattice := Submodule.span ℤ (Set.range b)

theorem covolume :
    ZLattice.covolume (lattice b) = |Complex.basisOneI.det b| := by
  have he : volume.real (fundamentalDomain Complex.basisOneI) = 1 := by
    rw [measureReal_def,measure_congr
      (fundamentalDomain_ae_parallelepiped Complex.basisOneI volume),
      ← Complex.toBasis_orthonormalBasisOneI]
    change (volume (parallelepiped Complex.orthonormalBasisOneI)).toReal = 1
    rw [OrthonormalBasis.volume_parallelepiped,ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume (b.restrictScalars ℤ)
    Complex.basisOneI,he,mul_one]
  congr 2
  ext1 i
  exact b.restrictScalars_apply ℤ i

def place (w : Dir) : ℂ := w.1 • b 0 + w.2 • b 1

lemma place_mem (w : Dir) : place b w ∈ lattice b :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))

lemma place_onto {z : ℂ} (hz : z ∈ lattice b) : ∃ w, place b w = z := by
  obtain ⟨x,hx⟩ := (b.mem_span_iff_repr_mem ℤ z).mp hz 0
  obtain ⟨y,hy⟩ := (b.mem_span_iff_repr_mem ℤ z).mp hz 1
  refine ⟨(x,y),?_⟩
  have he := b.sum_repr z
  rw [Fin.sum_univ_two,← hx,← hy] at he
  simpa only [place,algebraMap_smul] using he

lemma place_inj : Function.Injective (place b) := by
  intro u v h
  have he := congrArg b.repr h
  have hl := DFunLike.congr_fun he (0 : Fin 2)
  have hr := DFunLike.congr_fun he (1 : Fin 2)
  simp only [place,map_add,map_zsmul,Basis.repr_self] at hl hr
  simp at hl hr
  exact Prod.ext hl hr

end SquarefulTriples.Planar
