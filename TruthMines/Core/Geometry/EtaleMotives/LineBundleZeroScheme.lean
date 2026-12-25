/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.LineBundleRegularSection
public import TruthMines.Core.Geometry.EtaleMotives.RegularSectionIdeal

/-! # The scheme-theoretic zero locus of a section of a line bundle
The local principal ideals on genuine module frames agree on overlaps and give a closed subscheme with the unreduced local ideal on every chart of the atlas. -/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite
namespace TruthMines.Core.Geometry.EtaleMotives
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] {M : X.Modules}

def frameSectionIdeal (s : Γ(M,⊤)) (e : RationalFrame M) : e.U.toScheme.IdealSheafData :=
  openSectionIdeal e.U (sectionFrameCoordinate e s e.U le_rfl)

theorem frameSectionIdeal_restrict (s : Γ(M,⊤)) (e : RationalFrame M)
    {V : X.Opens} (h : V ≤ e.U) :
    (frameSectionIdeal s e).comap (X.homOfLE h) = openSectionIdeal V (sectionFrameCoordinate e s V h) := by
  rw [frameSectionIdeal,openSectionIdeal_restrict,sectionFrameCoordinate_restrict]

theorem frameSectionIdeal_overlap (s : Γ(M,⊤)) (e f : RationalFrame M)
    {V : X.Opens} (he : V ≤ e.U) (hf : V ≤ f.U) :
    (frameSectionIdeal s e).comap (X.homOfLE he) = (frameSectionIdeal s f).comap (X.homOfLE hf) := by
  rw [frameSectionIdeal_restrict,frameSectionIdeal_restrict,sectionFrameCoordinate_convert e f s V he hf]
  unfold openSectionIdeal
  rw [map_mul,Ideal.span_singleton_mul_left_unit ((openFrameTransition e.frame f.frame he hf).isUnit.map V.topIso.inv.hom)]

variable [AlgebraicGeometry.IsNoetherian X]

omit [IsIntegral X] in
theorem exists_finite_frame_atlas (hM : IsRankOneSchemeModule M) :
    ∃ (n : ℕ) (e : Fin n → RationalFrame M), ∀ x : X, ∃ i, x ∈ (e i).U := by
  classical
  let U (x : X) := (pointFrame hM x).U
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,mem_pointFrame hM x⟩)
  let E := Fintype.equivFin s
  refine ⟨_,fun i ↦ pointFrame hM (E.symm i).val,?_⟩
  intro x
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys,hm⟩ := Set.mem_iUnion.mp hy
  exact ⟨E ⟨y,hys⟩,by simpa [U] using hm⟩

structure FiniteFrameAtlas (M : X.Modules) where
  count : ℕ
  chart : Fin count → RationalFrame M
  cover : ∀ x : X, ∃ i, x ∈ (chart i).U

def finiteFrameAtlas (hM : IsRankOneSchemeModule M) : FiniteFrameAtlas M :=
  ⟨_,(exists_finite_frame_atlas hM).choose_spec.choose,(exists_finite_frame_atlas hM).choose_spec.choose_spec⟩

def sectionIdealOfAtlas (A : FiniteFrameAtlas M) (s : Γ(M,⊤)) : X.IdealSheafData :=
  gluedZeroIdeal (fun i ↦ (A.chart i).U) (fun i ↦ frameSectionIdeal s (A.chart i))

theorem sectionIdealOfAtlas_chart (A : FiniteFrameAtlas M) (s : Γ(M,⊤)) (i : Fin A.count) :
    (sectionIdealOfAtlas A s).comap (A.chart i).U.ι = frameSectionIdeal s (A.chart i) :=
  gluedZeroIdeal_restrict _ _ (fun a b ↦ frameSectionIdeal_overlap s (A.chart a) (A.chart b) _ _) i

/-- Canonical scheme-theoretic zero ideal of a global section of a line bundle. -/
def sectionZeroIdeal (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) : X.IdealSheafData :=
  sectionIdealOfAtlas (finiteFrameAtlas hM) s

abbrev sectionZeroScheme (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) : Scheme :=
  (sectionZeroIdeal hM s).subscheme

abbrev sectionZeroImmersion (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) : sectionZeroScheme hM s ⟶ X :=
  (sectionZeroIdeal hM s).subschemeι

end
end TruthMines.Core.Geometry.EtaleMotives
