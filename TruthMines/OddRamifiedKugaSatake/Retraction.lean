module

public import TruthMines.OddRamifiedKugaSatake.Descent
public import TruthMines.OddRamifiedKugaSatake.Parts

/-!
# Rational Hodge retraction for a real multiplication twist

Each real Clifford isometry and its inverse has a rational pair
of coefficients intertwining the oriented complex structures.
Together these give explicit mutually split maps on weight one.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Spin

open CliffordAlgebra

variable {K U W : Type*} [Field K] [AddCommGroup U] [AddCommGroup W]
  [Module K U] [Module K W] {q : QuadraticForm K U} {r : QuadraticForm K W}

theorem evenEquiv_symm (g : q.IsometryEquiv r) :
    evenEquiv g.symm = (evenEquiv g).symm := rfl

theorem natural (g : q.IsometryEquiv r) (e x : U) (c : even q) :
    evenEquiv g.symm (kappa r (g e) (g x) (evenEquiv g c)) = kappa q e x c := by
  rw [evenEquiv_symm]
  apply (evenEquiv g).injective
  rw [AlgEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [kappa_val, evenEquiv_val, evenEquiv_val, kappa_val, map_mul, map_mul]
  simp only [equivOfIsometry_apply, map_apply_ι]
  rfl

end Spin

namespace KS

open RM
open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module (E ℚ) V]
  [IsScalarTower ℚ (E ℚ) V]

variable {N : ℚ}

/-- The induced weight-one comparison over the real field. -/
def direct (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) :=
  (Spin.evenEquiv (normalize Q w)).toLinearMap

/-- Its inverse comparison. -/
def backward (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) :=
  (Spin.evenEquiv (normalize Q w).symm).toLinearMap

theorem retract_real (Q : QuadraticForm (E ℚ) V) (w : Weights.Forward N) :
    Function.LeftInverse (backward Q w) (direct Q w) :=
  (Spin.evenEquiv (normalize Q w)).symm_apply_apply

namespace Period

variable {Q : QuadraticForm (E ℚ) V}

theorem direct_parts (D : Period Q) :
    ∃ F G : HodgeHom D.toFrame D.target,
      Parts (direct Q Weights.principal) (direct Q Weights.principal.conjugate)
        F.rational G.rational :=
  hodge_expansion D.toFrame D.target (normalize Q Weights.principal)
    (normalize Q Weights.principal.conjugate) Weights.principal Weights.principal.conjugate
    rfl (normalize_apply _ _) (normalize_apply _ _) rfl rfl D.conjugate_x D.conjugate_y

theorem backward_parts (D : Period Q) :
    ∃ L M : HodgeHom D.target D.toFrame,
      Parts (backward Q Weights.principal) (backward Q Weights.principal.conjugate)
        L.rational M.rational := by
  let w := Weights.principal
  let g := normalize Q w
  let g' := normalize Q w.conjugate
  refine hodge_expansion D.target D.toFrame g.symm g'.symm w.inverse w.conjugate.inverse
    (by ring) (normalize_symm_apply _ _) (normalize_symm_apply _ _)
    (g.symm_apply_apply _) (g.symm_apply_apply _) ?_ ?_
  · rw [← D.conjugate_x]
    exact g'.symm_apply_apply _
  · rw [← D.conjugate_y]
    exact g'.symm_apply_apply _

/-- Retract the original weight-one space from two copies of the
changed one by rational Hodge maps. -/
theorem rational_retraction (D : Period Q) :
    ∃ F G : HodgeHom D.toFrame D.target, ∃ L M : HodgeHom D.target D.toFrame,
      ∀ c, L.rational (F.rational c) + (2 : ℚ) • M.rational (G.rational c) = c := by
  obtain ⟨F, G, hf⟩ := D.direct_parts
  obtain ⟨L, M, hl⟩ := D.backward_parts
  exact ⟨F, G, L, M, hl.retraction hf (retract_real Q _) (retract_real Q _)⟩

end Period

end KS

end TruthMines.OddRamifiedKugaSatake
