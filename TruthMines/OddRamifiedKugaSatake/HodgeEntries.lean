module

public import TruthMines.OddRamifiedKugaSatake.CoefficientMaps

/-!
# Extracting rational Hodge maps from a real isomorphism

The real isomorphism must carry the rational coefficients of the
Clifford volume to those of the other volume simultaneously. Under
this condition every scalar coefficient of the isomorphism and of
its inverse is a rational weight-one Hodge map.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Real scalar extension in the two even Clifford models. -/
def extend (L : even q →ₗ[ℚ] even r) :
    even (realForm q) →ₗ[ℝ] even (realForm r) :=
  (scalarEquiv r).toLinearMap.comp
    ((L.baseChange ℝ).comp (scalarEquiv q).symm.toLinearMap)

theorem extend_realize (L : even q →ₗ[ℚ] even r) (c : even q) :
    extend L (realize q c) = realize r (L c) := by
  rw [← scalar_inc, ← scalar_inc]
  change scalarEquiv r (L.baseChange ℝ ((scalarEquiv q).symm (scalarEquiv q (inc c)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem project_extend (L : even q →ₗ[ℚ] even r) (φ : Coeff) (x : even (realForm q)) :
    project r φ (extend L x) = L (project q φ x) := by
  induction x using induction_even with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | pure a c => rw [map_smul, extend_realize, project_pure, project_pure, map_smul]

/-- A rational system of intertwining equations for the weight-one
Hodge morphisms, evaluated on the rational algebra. -/
def Commutes (P : Frame (realForm q)) (T : Frame (realForm r))
    (L : even q →ₗ[ℚ] even r) : Prop :=
  ∀ (φ : Coeff) (c : even q),
    L (project q φ P.volume * c) = project r φ T.volume * L c

theorem Commutes.intertwines {L : even q →ₗ[ℚ] even r} (h : Commutes P T L)
    (x : even (realForm q)) : extend L (P.J x) = T.J (extend L x) := by
  induction x using induction_even with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | pure a c =>
    rw [map_smul, map_smul, map_smul, map_smul, extend_realize]
    congr 1
    apply project_ext
    intro φ
    rw [Frame.J_apply, Frame.J_apply, project_extend, project_right, project_right, h φ]

def Commutes.hodge {L : even q →ₗ[ℚ] even r} (h : Commutes P T L) : HodgeHom P T where
  rational := L
  realMap := extend L
  agrees := extend_realize L
  intertwines := h.intertwines

/-- Simultaneous coefficient condition for a real algebra isomorphism. -/
def Matches (P : Frame (realForm q)) (T : Frame (realForm r))
    (G : even (realForm q) ≃ₐ[ℝ] even (realForm r)) : Prop :=
  ∀ φ, G (realize q (project q φ P.volume)) = realize r (project r φ T.volume)

variable {G : even (realForm q) ≃ₐ[ℝ] even (realForm r)}

theorem Matches.symm (h : Matches P T G) : Matches T P G.symm := by
  intro φ
  rw [← h φ, AlgEquiv.symm_apply_apply]

/-- Rational coefficient of a scalar multiple of a real isomorphism. -/
def entry (G : even (realForm q) ≃ₐ[ℝ] even (realForm r)) (ψ : Coeff) (t : ℝ) :
    even q →ₗ[ℚ] even r :=
  (project r ψ).comp (((t • G.toLinearMap).restrictScalars ℚ).comp (realize q).toLinearMap)

theorem entry_apply (ψ : Coeff) (t : ℝ) (c : even q) :
    entry G ψ t c = project r ψ (t • G (realize q c)) := rfl

theorem Matches.entry_commutes (h : Matches P T G) (ψ : Coeff) (t : ℝ) :
    Commutes P T (entry G ψ t) := by
  intro φ c
  rw [entry_apply, entry_apply, map_mul, map_mul, h φ, ← mul_smul_comm, project_left]

def Matches.hom (h : Matches P T G) (ψ : Coeff) (t : ℝ) : HodgeHom P T :=
  (h.entry_commutes ψ t).hodge

theorem Matches.hom_apply (h : Matches P T G) (ψ : Coeff) (t : ℝ) (c : even q) :
    (h.hom ψ t).rational c = project r ψ (t • G (realize q c)) := rfl

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
