module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafAcyclicDimensionShift
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Algebra.Homology.Additive

/-!
# Acyclic sheaf resolutions compute cohomology

This comparison identifies the homology of the actual terminal-sections
cochain complex with sheaf cohomology, degree by degree.
-/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite HomologicalComplex AddCommGrpCat

universe u v w
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
variable (R : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ)
variable (hR : ∀ n, R.ExactAt (n+1))
  (hac : ∀ n q : ℕ, Subsingleton (Sheaf.H (R.X n) (q+1)))
variable {R' : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ}
variable (hR' : ∀ n, R'.ExactAt (n+1))
  (hac' : ∀ n q : ℕ, Subsingleton (Sheaf.H (R'.X n) (q+1)))

variable {T : C} (hT : IsTerminal T)

abbrev terminalSections (T : C) : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
  (sheafSections J AddCommGrpCat.{w}).obj (op T)

instance terminalSections_preservesFiniteLimits (T : C) :
    PreservesFiniteLimits (terminalSections (J := J) T : Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w}) := by
  let : (sheafToPresheaf J AddCommGrpCat.{w}).IsRightAdjoint :=
    (sheafificationAdjunction J AddCommGrpCat.{w}).isRightAdjoint
  exact preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J AddCommGrpCat.{w} (X := T)).symm

local notation "Γ" => terminalSections (J := J) T

/-- The actual cochain complex of sections on a terminal object. -/
abbrev resolutionSections (R : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ) :
    CochainComplex AddCommGrpCat.{w} ℕ :=
  ((Γ).mapHomologicalComplex (ComplexShape.up ℕ)).obj R

local notation "ΓR" => resolutionSections (T := T) R
local notation "ΓR'" => resolutionSections (T := T) R'

/-- Global sections preserve the kernel of each outgoing differential. -/
def resolutionSectionsCyclesIso (n : ℕ) :
    (ΓR).cycles n ≅ (Γ).obj (R.cycles n) := by
  let h := R.cyclesIsKernel (i := n) (j := n+1) (by simp [CochainComplex.next])
  let h' := KernelFork.mapIsLimit _ h Γ
  exact IsLimit.conePointUniqueUpToIso
    ((ΓR).cyclesIsKernel (i := n) (j := n+1) (by simp [CochainComplex.next])) h'

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] in
@[reassoc]
theorem resolutionSectionsCyclesIso_hom_i (n : ℕ) :
    (resolutionSectionsCyclesIso (T := T) R n).hom ≫ (Γ).map (R.iCycles n) = (ΓR).iCycles n := by
  exact IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] in
theorem resolutionSectionsCyclesIso_toCycles (n : ℕ) :
    (ΓR).toCycles n (n+1) ≫ (resolutionSectionsCyclesIso (T := T) R (n+1)).hom =
      (Γ).map (R.toCycles n (n+1)) := by
  rw [← cancel_mono ((Γ).map (R.iCycles (n+1))), Category.assoc,
    resolutionSectionsCyclesIso_hom_i, toCycles_i, ← Functor.map_comp, toCycles_i]
  rfl

abbrev resolutionSectionsMap (f : R ⟶ R') : ΓR ⟶ ΓR' :=
  ((Γ).mapHomologicalComplex (ComplexShape.up ℕ)).map f

omit [HasExt.{w} (Sheaf J AddCommGrpCat.{w})] in
theorem resolutionSectionsCyclesIso_natural (f : R ⟶ R') (n : ℕ) :
    cyclesMap (resolutionSectionsMap (T := T) R f) n ≫
      (resolutionSectionsCyclesIso (T := T) R' n).hom =
      (resolutionSectionsCyclesIso (T := T) R n).hom ≫ (Γ).map (cyclesMap f n) := by
  rw [← cancel_mono ((Γ).map (R'.iCycles n)), Category.assoc,
    resolutionSectionsCyclesIso_hom_i, cyclesMap_i, Category.assoc,
    ← Functor.map_comp, cyclesMap_i, Functor.map_comp,
    ← Category.assoc, resolutionSectionsCyclesIso_hom_i]
  rfl

/-- The connecting map on cycles of the actual global-sections complex. -/
def resolutionSectionsBoundary (n : ℕ) :
    (ΓR).cycles (n+1) ⟶ AddCommGrpCat.of (Sheaf.H (R.cycles 0) (shiftDegree n 0)) :=
  (resolutionSectionsCyclesIso (T := T) R (n+1)).hom ≫
    AddCommGrpCat.ofHom (Sheaf.H.equiv₀ (R.cycles (n+1)) hT).symm.toAddMonoidHom ≫
    AddCommGrpCat.ofHom (resolutionBoundary R hR hac n)

theorem resolutionSectionsBoundary_surjective (n : ℕ) :
    Function.Surjective (resolutionSectionsBoundary R hR hac hT n) :=
  (resolutionBoundary_surjective R hR hac n).comp
    ((Sheaf.H.equiv₀ (R.cycles (n+1)) hT).symm.surjective.comp
      (ConcreteCategory.bijective_of_isIso (resolutionSectionsCyclesIso (T := T) R (n+1)).hom).2)

theorem resolutionSectionsBoundary_exact (n : ℕ) (a : (ΓR).cycles (n+1)) :
    resolutionSectionsBoundary R hR hac hT n a = 0 ↔
      ∃ x : (ΓR).X n, (ΓR).toCycles n (n+1) x = a := by
  let e := resolutionSectionsCyclesIso (T := T) R (n+1)
  let b := (Sheaf.H.equiv₀ (R.cycles (n+1)) hT).symm (e.hom a)
  change resolutionBoundary R hR hac n b = 0 ↔ _
  rw [resolutionBoundary_exact R hR hac]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨Sheaf.H.equiv₀ (R.X n) hT x, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    have he := congrArg (fun f ↦ f (Sheaf.H.equiv₀ (R.X n) hT x))
      (resolutionSectionsCyclesIso_toCycles (T := T) R n)
    change e.hom ((ΓR).toCycles n (n+1) (Sheaf.H.equiv₀ (R.X n) hT x)) =
      (R.toCycles n (n+1)).hom.app (op T) (Sheaf.H.equiv₀ (R.X n) hT x) at he
    rw [he, Sheaf.H.equiv₀_naturality, hx]
    exact (Sheaf.H.equiv₀ _ hT).apply_symm_apply _
  · rintro ⟨x,rfl⟩
    refine ⟨(Sheaf.H.equiv₀ (R.X n) hT).symm x, ?_⟩
    rw [Sheaf.H.equiv₀_symm_naturality]
    congr 1
    exact (congrArg (fun f ↦ f x) (resolutionSectionsCyclesIso_toCycles (T := T) R n)).symm

theorem resolutionSectionsBoundary_zero (n : ℕ) :
    (ΓR).toCycles n (n+1) ≫ resolutionSectionsBoundary R hR hac hT n = 0 := by
  ext x
  exact (resolutionSectionsBoundary_exact R hR hac hT n ((ΓR).toCycles n (n+1) x)).2 ⟨x,rfl⟩

/-- The connecting map is the actual cokernel of the preceding boundary. -/
def resolutionSectionsBoundaryCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (resolutionSectionsBoundary R hR hac hT n)
      (resolutionSectionsBoundary_zero R hR hac hT n)) := by
  let S := ShortComplex.mk ((ΓR).toCycles n (n+1)) (resolutionSectionsBoundary R hR hac hT n)
    (resolutionSectionsBoundary_zero R hR hac hT n)
  have h : S.Exact := S.ab_exact_iff.2 (fun a ha ↦
    (resolutionSectionsBoundary_exact R hR hac hT n a).1 ha)
  letI : Epi S.g := (AddCommGrpCat.epi_iff_surjective _).2
    (resolutionSectionsBoundary_surjective R hR hac hT n)
  exact h.gIsCokernel

/-- In every positive degree the actual global-sections homology is
the cohomology of the initial cycle object. -/
def resolutionSectionsHomologyIso (n : ℕ) :
    (ΓR).homology (n+1) ≅ AddCommGrpCat.of (Sheaf.H (R.cycles 0) (shiftDegree n 0)) :=
  IsColimit.coconePointUniqueUpToIso
    ((ΓR).homologyIsCokernel (i := n) (j := n+1) (by simp))
    (resolutionSectionsBoundaryCokernel R hR hac hT n)

@[reassoc]
theorem resolutionSectionsHomologyIso_hom (n : ℕ) :
    (ΓR).homologyπ (n+1) ≫ (resolutionSectionsHomologyIso R hR hac hT n).hom =
      resolutionSectionsBoundary R hR hac hT n := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    ((ΓR).homologyIsCokernel (i := n) (j := n+1) (by simp))
    (resolutionSectionsBoundaryCokernel R hR hac hT n) WalkingParallelPair.one

theorem resolutionSectionsBoundary_natural (f : R ⟶ R') (n : ℕ) :
    cyclesMap (resolutionSectionsMap (T := T) R f) (n+1) ≫
      resolutionSectionsBoundary R' hR' hac' hT n =
      resolutionSectionsBoundary R hR hac hT n ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap f 0) (shiftDegree n 0)) := by
  ext x
  have he := congrArg (fun f ↦ f x) (resolutionSectionsCyclesIso_natural (T := T) R f (n+1))
  change (resolutionSectionsCyclesIso (T := T) R' (n+1)).hom
    (cyclesMap (resolutionSectionsMap (T := T) R f) (n+1) x) =
      (cyclesMap f (n+1)).hom.app (op T) ((resolutionSectionsCyclesIso (T := T) R (n+1)).hom x) at he
  change resolutionBoundary R' hR' hac' n ((Sheaf.H.equiv₀ _ hT).symm
      ((resolutionSectionsCyclesIso (T := T) R' (n+1)).hom
        (cyclesMap (resolutionSectionsMap (T := T) R f) (n+1) x))) = _
  rw [he, ← Sheaf.H.equiv₀_symm_naturality, resolutionBoundary_natural R hR hac hR' hac']
  rfl

theorem resolutionSectionsHomologyIso_natural (f : R ⟶ R') (n : ℕ) :
    homologyMap (resolutionSectionsMap (T := T) R f) (n+1) ≫
      (resolutionSectionsHomologyIso R' hR' hac' hT n).hom =
      (resolutionSectionsHomologyIso R hR hac hT n).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap f 0) (shiftDegree n 0)) := by
  rw [← cancel_epi ((ΓR).homologyπ (n+1)), ← Category.assoc,
    homologyπ_naturality, Category.assoc, resolutionSectionsHomologyIso_hom,
    ← Category.assoc, resolutionSectionsHomologyIso_hom, resolutionSectionsBoundary_natural]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
