module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SheafAcyclicResolutionComparison

/-!
# The natural all-degree acyclic-resolution comparison

Degree zero is the kernel of the outgoing differential. Positive
degrees use the iterated connecting morphisms. The comparison
is natural for cochain maps, including the augmentation when the initial
cycle object is identified with the coefficient sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex AddCommGrpCat

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}] [HasExt.{w} (Sheaf J AddCommGrpCat.{w})]
variable (R : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ)
variable (hR : ∀ n, R.ExactAt (n+1))
  (hac : ∀ n q : ℕ, Subsingleton (Sheaf.H (R.X n) (q+1)))
variable {R' : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℕ}
variable (hR' : ∀ n, R'.ExactAt (n+1))
  (hac' : ∀ n q : ℕ, Subsingleton (Sheaf.H (R'.X n) (q+1)))
variable {T : C} (hT : IsTerminal T)

local notation "ΓR" => resolutionSections (T := T) R
local notation "ΓR'" => resolutionSections (T := T) R'

/-- Degree zero cohomology of a complex of global sections, expressed
in terms of the initial cycle sheaf. -/
def resolutionSectionsHomologyZeroIso :
    (ΓR).homology 0 ≅ AddCommGrpCat.of (Sheaf.H (R.cycles 0) 0) :=
  ((ΓR).isoHomologyπ 0 0 (by simp) (by simp)).symm ≪≫
    resolutionSectionsCyclesIso (T := T) R 0 ≪≫
    (Sheaf.H.equiv₀ (R.cycles 0) hT).symm.toAddCommGrpIso

@[reassoc]
theorem resolutionSectionsHomologyZeroIso_hom :
    (ΓR).homologyπ 0 ≫ (resolutionSectionsHomologyZeroIso R hT).hom =
      (resolutionSectionsCyclesIso (T := T) R 0).hom ≫
        (Sheaf.H.equiv₀ (R.cycles 0) hT).symm.toAddCommGrpIso.hom := by
  simp only [resolutionSectionsHomologyZeroIso, Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc, isoHomologyπ_hom_inv_id, Category.id_comp]

set_option maxHeartbeats 500000 in
theorem resolutionSectionsHomologyZeroIso_natural (f : R ⟶ R') :
    homologyMap (resolutionSectionsMap (T := T) R f) 0 ≫
      (resolutionSectionsHomologyZeroIso R' hT).hom =
      (resolutionSectionsHomologyZeroIso R hT).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap f 0) 0) := by
  have h : (terminalSections (J := J) T).map (cyclesMap f 0) ≫
      (Sheaf.H.equiv₀ (R'.cycles 0) hT).symm.toAddCommGrpIso.hom =
      (Sheaf.H.equiv₀ (R.cycles 0) hT).symm.toAddCommGrpIso.hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap f 0) 0) := by
    ext x
    change (Sheaf.H.equiv₀ (R'.cycles 0) hT).symm
      ((cyclesMap f 0).hom.app (op T) x) =
      Sheaf.H.map (cyclesMap f 0) 0 ((Sheaf.H.equiv₀ (R.cycles 0) hT).symm x)
    exact (Sheaf.H.equiv₀_symm_naturality hT (cyclesMap f 0) x).symm
  rw [← cancel_epi ((ΓR).homologyπ 0), homologyπ_naturality_assoc,
    resolutionSectionsHomologyZeroIso_hom, ← Category.assoc,
    resolutionSectionsCyclesIso_natural, Category.assoc, h,
    resolutionSectionsHomologyZeroIso_hom_assoc]

/-- Natural transport along equality of cohomology degrees. -/
def cohomDegreeIso (F : Sheaf J AddCommGrpCat.{w}) {a b : ℕ} (e : a = b) :
    AddCommGrpCat.of (Sheaf.H F a) ≅ AddCommGrpCat.of (Sheaf.H F b) :=
  eqToIso (congrArg (fun i ↦ AddCommGrpCat.of (Sheaf.H F i)) e)

theorem cohomDegreeIso_natural {F F' : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ F')
    {a b : ℕ} (e : a = b) :
    AddCommGrpCat.ofHom (Sheaf.H.map f a) ≫ (cohomDegreeIso F' e).hom =
      (cohomDegreeIso F e).hom ≫ AddCommGrpCat.ofHom (Sheaf.H.map f b) := by
  subst b
  simp [cohomDegreeIso]

/-- The comparison in every natural degree, without a bound on the complex. -/
def resolutionCohomologyIso (n : ℕ) :
    (ΓR).homology n ≅ AddCommGrpCat.of (Sheaf.H (R.cycles 0) n) := by
  cases n with
  | zero => exact resolutionSectionsHomologyZeroIso R hT
  | succ n =>
    exact resolutionSectionsHomologyIso R hR hac hT n ≪≫
      cohomDegreeIso (R.cycles 0) (shiftDegree_eq n 0)

theorem resolutionCohomologyIso_natural (f : R ⟶ R') (n : ℕ) :
    homologyMap (resolutionSectionsMap (T := T) R f) n ≫
      (resolutionCohomologyIso R' hR' hac' hT n).hom =
      (resolutionCohomologyIso R hR hac hT n).hom ≫
        AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap f 0) n) := by
  cases n with
  | zero => exact resolutionSectionsHomologyZeroIso_natural R hT f
  | succ n =>
    simp only [resolutionCohomologyIso, Iso.trans_hom, ← Category.assoc]
    rw [resolutionSectionsHomologyIso_natural, Category.assoc, cohomDegreeIso_natural,
      ← Category.assoc]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution
