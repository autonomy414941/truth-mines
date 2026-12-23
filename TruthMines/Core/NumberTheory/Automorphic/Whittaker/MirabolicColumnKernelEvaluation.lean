module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnJointDetection
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicOrbitCompactInduction

/-!
# Compactness of the theta evaluation of the ordinary kernel

A vector is fixed by a small column lattice. A finite witness for its
ordinary relation uses only a large column lattice. These two facts
confine its theta evaluations to a compact row shell away from zero.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Representation Set Filter Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv
local notation "H" => mirabolicColumnOrbitStabilizer n Fv
local notation "U" => Multiplicative (Fin (n + 1) → Fv)

/-- The actual kernel of the projection to ordinary column coinvariants. -/
def mirabolicOrdinaryColumnKernel (ρ : Representation ℂ P V) : Subrepresentation ρ :=
  (mirabolicOrdinaryColumnProjection ρ).ker

/-- Evaluate a vector after actual mirabolic translation in the theta quotient. -/
def mirabolicThetaEvaluation (ρ : Representation ℂ P V) :
    V →ₗ[ℂ] (P → Coinvariants (mirabolicColumnThetaTwist v ρ)) where
  toFun x p := Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x)
  map_add' x y := by
    funext p
    simp only [map_add, Pi.add_apply]
  map_smul' a x := by
    funext p
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

theorem mirabolicThetaEvaluation_covariant (ρ : Representation ℂ P V)
    (x : V) (h : H) (p : P) :
    mirabolicThetaEvaluation v ρ x (h.val * p) =
      mirabolicTwistedColumnQuotient v ρ h (mirabolicThetaEvaluation v ρ x p) := by
  change Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ (h.val * p) x) = _
  rw [map_mul, Module.End.mul_apply]
  exact (mirabolicTwistedColumnQuotient_mk v ρ h (ρ p x)).symm

theorem isLocallyConstant_mirabolicThetaEvaluation (ρ : Representation ℂ P V)
    (hρ : IsSmooth ρ) (x : V) : IsLocallyConstant (mirabolicThetaEvaluation v ρ x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro p
  let A : Set P := (fun z : P => p⁻¹ * z) ⁻¹' (ρ.stabilizer x : Set P)
  have hA : IsOpen A := (hρ x).preimage (continuous_const.mul continuous_id)
  have hp : p ∈ A := by
    change p⁻¹ * p ∈ ρ.stabilizer x
    rw [inv_mul_cancel]
    exact (ρ.stabilizer x).one_mem
  refine ⟨A, hA, hp, fun y hy => ?_⟩
  have he : ρ (p⁻¹ * y) x = x := hy
  have he' : ρ y x = ρ p x := by
    calc
      _ = ρ (p * (p⁻¹ * y)) x := by simp
      _ = ρ p (ρ (p⁻¹ * y) x) := by
        rw [map_mul]
        rfl
      _ = _ := congrArg (ρ p) he
  exact congrArg (Coinvariants.mk (mirabolicColumnThetaTwist v ρ)) he'

/-- The evaluation of every vector in the ordinary kernel really has
compact support modulo the twisted-column stabilizer. -/
theorem mirabolicKernelThetaEvaluation_hasCompactSupport
    (ρ : Representation ℂ P V) (hρ : IsSmooth ρ) (x : (mirabolicOrdinaryColumnKernel v ρ).toSubmodule) :
    HasCompactSupportModulo (H).subtype (mirabolicThetaEvaluation v ρ x.val) := by
  classical
  let col := mirabolicColumn (n + 1) Fv
  let σ : Representation ℂ U V := ρ.comp col
  let f := mirabolicThetaEvaluation v ρ x.val
  have hσ : IsSmooth σ := fun z => (hρ z).preimage continuous_mirabolicColumn
  obtain ⟨c0, hc0, hsmall⟩ := exists_mirabolicScaledColumnLattice_subset_nhds v
    ((hσ x.val).mem_nhds (σ.stabilizer x.val).one_mem)
  let L0 := mirabolicScaledColumnLattice v (n + 1) c0
  let B0 := mirabolicColumnAnnihilator v L0
  have hx0 : Coinvariants.mk σ x.val = 0 := x.prop
  obtain ⟨T, hT, hxSpan⟩ :=
    Submodule.mem_span_finite_of_mem_span ((Coinvariants.mk_eq_zero σ).1 hx0)
  have hW (t : T) : ∃ (b : U) (w : V), t.val = σ b w - w := by
    obtain ⟨⟨b, w⟩, h⟩ := hT t.prop
    exact ⟨b, w, h.symm⟩
  choose b w hb using hW
  obtain ⟨c1, hc1, hlarge⟩ :=
    exists_mirabolicScaledColumnLattice_contains_finset v (Finset.univ.image b)
  let L1 := mirabolicScaledColumnLattice v (n + 1) c1
  let B1 := mirabolicColumnAnnihilator v L1
  have hb1 (t : T) : b t ∈ L1 :=
    hlarge _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  let C' : Set U := (B0 : Set U) \ (B1 : Set U)
  have hC' : IsCompact C' :=
    (isCompact_mirabolicColumnAnnihilator_lattice v c0 hc0).inter_right
      (isOpen_mirabolicColumnAnnihilator_lattice v c1 hc1).isClosed_compl
  let C : Set (Fin (n + 1) → Fv) := (fun b : U => b.toAdd) '' C'
  have hC : IsCompact C := hC'.image continuous_id
  have hC0 : 0 ∉ C := by
    rintro ⟨r, hr, he⟩
    apply hr.2
    have er : r = 1 := Multiplicative.ext he
    rw [er]
    exact B1.one_mem
  obtain ⟨D, hD, hRep⟩ := exists_mirabolicColumnOrbit_compact_cover v C hC hC0
  refine ⟨D, hD, fun p hp => hRep p ?_⟩
  let r := Multiplicative.ofAdd (mirabolicColumnOrbitRow p)
  refine ⟨r, ⟨?_, ?_⟩, rfl⟩
  · change ∀ a : L0, mirabolicColumnPairing v (n + 1) r a.val = 1
    intro a
    have ha : ρ (col a.val) x.val = x.val := hsmall a.prop
    have hEval := mirabolicThetaEvaluation_column v ρ p a.val x.val
    rw [ha] at hEval
    change f p = (mirabolicColumnPairing v (n + 1) r a.val).val • f p at hEval
    apply Units.ext
    by_contra hne
    have hz : ((mirabolicColumnPairing v (n + 1) r a.val).val - 1) • f p = 0 := by
      rw [sub_smul, one_smul, ← hEval, sub_self]
    exact hp ((smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne))
  · intro hr
    have hchar (t : T) : mirabolicColumnPairing v (n + 1) r (b t) = 1 :=
      hr ⟨b t, hb1 t⟩
    let e : V →ₗ[ℂ] Coinvariants (mirabolicColumnThetaTwist v ρ) :=
      (Coinvariants.mk (mirabolicColumnThetaTwist v ρ)).comp (ρ p)
    have hKer : Submodule.span ℂ (T : Set V) ≤ LinearMap.ker e := by
      apply Submodule.span_le.mpr
      intro z hz
      let t : T := ⟨z, hz⟩
      have ht : z = σ (b t) (w t) - w t := hb t
      have he := mirabolicThetaEvaluation_column v ρ p (b t) (w t)
      change e (σ (b t) (w t)) =
        (mirabolicColumnPairing v (n + 1) r (b t)).val • e (w t) at he
      rw [hchar t, Units.val_one, one_smul] at he
      change e z = 0
      rw [ht, map_sub, he, sub_self]
    exact hp (hKer hxSpan)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
