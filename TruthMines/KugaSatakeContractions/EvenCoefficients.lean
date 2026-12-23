module

public import TruthMines.KugaSatakeContractions.Coefficients
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Extracting rational weight-one Hodge maps

A real isomorphism of even algebras that matches every rational coefficient
of the two volume elements yields genuine rational Hodge maps in each
direction. The proof uses no assumption on the Mumford–Tate groups.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}

theorem even_finite [FiniteDimensional ℚ V] (q : QuadraticForm ℚ V) :
    FiniteDimensional ℚ (even q) := by
  let : Module.Finite ℚ (ExteriorAlgebra ℚ V) :=
    Module.Finite.of_basis (Module.finBasis ℚ V).ExteriorAlgebra
  let : Module.Finite ℚ (CliffordAlgebra q) := Module.Finite.equiv (equivExterior q).symm
  exact Module.Finite.of_injective (even q).val.toLinearMap (fun _ _ h => Subtype.ext h)

theorem scalar_tmul (q : QuadraticForm ℚ V) (a : ℝ) (c : even q) :
    scalarEquiv q (a ⊗ₜ[ℚ] c) = a • realize q c := scalarMap_tmul _ _ _

theorem scalar_inc (q : QuadraticForm ℚ V) (c : even q) :
    scalarEquiv q (inc c) = realize q c := by
  rw [← one_smul ℝ (inc c), smul_inc, scalar_tmul, one_smul]

@[elab_as_elim] theorem induction_even {motive : even (realForm q) → Prop}
    (x : even (realForm q))
    (pure : ∀ (a : ℝ) (c : even q), motive (a • realize q c))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  obtain ⟨z, rfl⟩ := (scalarEquiv q).surjective x
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a c => rw [scalar_tmul]; exact pure _ _

/-- Rational coefficients after scalar extension. -/
def project (q : QuadraticForm ℚ V) (φ : Coeff) : even (realForm q) →ₗ[ℚ] even q :=
  (cut φ).comp ((scalarEquiv q).symm.toLinearMap.restrictScalars ℚ)

theorem project_pure (φ : Coeff) (a : ℝ) (c : even q) :
    project q φ (a • realize q c) = φ a • c := by
  rw [← scalar_tmul]
  change cut φ ((scalarEquiv q).symm (scalarEquiv q _)) = _
  rw [AlgEquiv.symm_apply_apply, cut_tmul]

theorem project_realize (φ : Coeff) (c : even q) :
    project q φ (realize q c) = φ 1 • c := by
  simpa only [one_smul] using project_pure φ 1 c

theorem project_ext {x y : even (realForm q)} (h : ∀ φ, project q φ x = project q φ y) :
    x = y := (scalarEquiv q).symm.injective (cut_ext h)

theorem project_left (φ : Coeff) (c : even q) (x : even (realForm q)) :
    project q φ (realize q c * x) = c * project q φ x := by
  induction x using induction_even with
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  | pure a d => rw [mul_smul_comm, ← map_mul, project_pure, project_pure, mul_smul_comm]

theorem project_right (φ : Coeff) (x : even (realForm q)) (c : even q) :
    project q φ (x * realize q c) = project q φ x * c := by
  induction x using induction_even with
  | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
  | pure a d => rw [smul_mul_assoc, ← map_mul, project_pure, project_pure, smul_mul_assoc]

/-- Clifford multiplication of a rational two-tensor. -/
def pair (q : QuadraticForm ℚ V) : V ⊗[ℚ] V →ₗ[ℚ] even q :=
  TensorProduct.lift (even.ι q).bilin

theorem pair_tmul (q : QuadraticForm ℚ V) (v w : V) :
    pair q (v ⊗ₜ[ℚ] w) = (even.ι q).bilin v w := rfl

theorem project_pair (q : QuadraticForm ℚ V) (φ : Coeff) (x y : Space V) :
    project q φ ((even.ι (realForm q)).bilin x y) = pair q (part φ x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => rw [map_add, LinearMap.add_apply, map_add, part_add_left, map_add, hx, hz]
  | tmul a v =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, part_add_right, map_add, hy, hz]
    | tmul b w =>
      rw [part_tmul, map_smul, pair_tmul, ← smul_inc, ← smul_inc,
        map_smul (even.ι (realForm q)).bilin, LinearMap.smul_apply,
        map_smul ((even.ι (realForm q)).bilin (inc v)), smul_smul, ← realize_pair, project_pure]

end Descent

end KS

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

end TruthMines.KugaSatakeContractions
