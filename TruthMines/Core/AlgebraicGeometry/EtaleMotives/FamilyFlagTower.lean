/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.TautologicalKernelSequence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSheafLineFiltration
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTowerChowRetraction

/-! # Flags of actual sheaves on iterated projective bundles

The construction uses the universal *quotient* convention. A flag has
invertible successive quotients; no global direct-sum decomposition is asserted.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open Relative
universe u
variable {K : Type u} [Field K]
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In rank two the canonical scheme itself suffices: the subline is the
actual kernel and the quotient line is the positive tautological twist. -/
theorem canonicalRankTwoFlag {X : Scheme.{u}} (E : X.Modules) (h : HasLocalFrames E 2)
    [IsAffineHom (pullback.diagonal (terminal.from X))] :
    HasLineFiltration 2 ((Scheme.Modules.pullback (projection E 2 h)).obj E) := by
  let q := tautologicalQuotient E 2 h
  exact .extend (kernel.ι q) q (kernel.condition q)
    (.line ((hasLocalFrames_one _).mp (tautologicalKernelFrames E 1 h)))
    (twist_isLine E 2 h 1) (universalQuotientLocallySplit E 1 h)

/-- A tower for a single sheaf. The rank-zero case uses its actual zero object. -/
theorem exists_lineFlagTower (r : ℕ) {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (E : X.Modules) (he : HasLocalFrames E r) :
    ∃ (T : Scheme.{u}) (p : T ⟶ X) (d : ℕ), ProjectiveSheafTower p d ∧
      HasLineFiltration r ((Scheme.Modules.pullback p).obj E) := by
  induction r generalizing X with
  | zero =>
    exact ⟨X,𝟙 X,0,.iso _,.empty (isZero_of_rankZero (HasLocalFrames.pullback _ he))⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨X,𝟙 X,0,.iso _,.line ((hasLocalFrames_one _).mp (HasLocalFrames.pullback _ he))⟩
    | succ n =>
      let p := projection E (n+2) he
      have G : ProjectiveSheafTower p (n+1) := .bundle E (n+1) he
      let : IsProper p := (G.geometry s).1
      have : X.IsSeparated := ⟨by rw [← terminal.comp_from s]; infer_instance⟩
      let q := tautologicalQuotient E (n+2) he
      let S := kernelSequence q
      obtain ⟨T,f,v,H,hK⟩ := ih (p ≫ s) (kernel q) (tautologicalKernelFrames E (n+1) he)
      let F := Scheme.Modules.pullback f
      let B := S.map F
      have hB : HasLineFiltration (n+2) B.X₂ :=
        .extend B.f B.g B.zero hK (isRankOneSchemeModule_pullback f (twist_isLine E (n+2) he 1))
          ((universalQuotientLocallySplit E (n+1) he).pullback f)
      exact ⟨T,f ≫ p,n+1+v,.comp H G,hB.ofIso ((Scheme.Modules.pullbackComp f p).app E)⟩

/-- One tower simultaneously filters a finite list of actual vector sheaves.
Subsequent stages preserve previous filtrations, including their actual maps. -/
theorem exists_familyFlagTower_fin (n : ℕ) {X : Scheme.{u}} (s : X ⟶ Spec (.of K))
    [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s] (E : Fin n → X.Modules)
    (r : Fin n → ℕ) (h : ∀ i, HasLocalFrames (E i) (r i)) :
    ∃ (T : Scheme.{u}) (p : T ⟶ X) (d : ℕ), ProjectiveSheafTower p d ∧
      ∀ i, HasLineFiltration (r i) ((Scheme.Modules.pullback p).obj (E i)) := by
  induction n generalizing X with
  | zero => exact ⟨X,𝟙 X,0,.iso _,fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨Y,g,w,G,flags⟩ := ih s (fun i ↦ E i.castSucc) (fun i ↦ r i.castSucc) (fun i ↦ h i.castSucc)
    let : IsProper g := (G.geometry s).1
    let i := Fin.last n
    obtain ⟨T,f,v,F,last⟩ := exists_lineFlagTower (r i) (g ≫ s)
      ((Scheme.Modules.pullback g).obj (E i)) (HasLocalFrames.pullback g (h i))
    refine ⟨T,f ≫ g,w+v,.comp F G,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · exact last.ofIso ((Scheme.Modules.pullbackComp f g).app (E i))
    · exact ((flags k).pullback f).ofIso ((Scheme.Modules.pullbackComp f g).app (E k.castSucc))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
