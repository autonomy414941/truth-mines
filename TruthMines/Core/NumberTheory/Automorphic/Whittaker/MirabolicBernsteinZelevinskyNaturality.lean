module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicBernsteinZelevinsky

/-!
# Naturality of the Bernstein–Zelevinsky short exact sequence

The maps on both column quotients are Mathlib's coinvariant maps, and the
map on compact induction is the restriction of Mathlib's coinduced map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Representation Set
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv
local notation "H" => mirabolicColumnOrbitStabilizer n Fv

variable {ρ : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v).Completion) V}
  {σ : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v).Completion) W}

/-- A mirabolic intertwiner acts on ordinary column coinvariants. -/
def mirabolicOrdinaryColumnQuotientMap (a : ρ.IntertwiningMap σ) :
    (mirabolicOrdinaryColumnQuotient ρ).IntertwiningMap (mirabolicOrdinaryColumnQuotient σ) := by
  let c := mirabolicColumn (n + 1) Fv
  let a' : IntertwiningMap (ρ.comp c) (σ.comp c) :=
    ⟨a.toLinearMap, fun b => a.isIntertwining' (c b)⟩
  let q := Coinvariants.map _ _ a'
  refine q.intertwiningMap_of_isIntertwiningMap _ _ (fun p z => ?_)
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (ρ.comp c) z
  have hq (y : V) : q (Coinvariants.mk (ρ.comp c) y) = Coinvariants.mk (σ.comp c) (a y) :=
    rfl
  rw [mirabolicOrdinaryColumnQuotient_mk, hq, hq, mirabolicOrdinaryColumnQuotient_mk,
    a.isIntertwining]

@[simp] theorem mirabolicOrdinaryColumnQuotientMap_projection
    (a : ρ.IntertwiningMap σ) (x : V) :
    mirabolicOrdinaryColumnQuotientMap v a (mirabolicOrdinaryColumnProjection ρ x) =
      mirabolicOrdinaryColumnProjection σ (a x) := rfl

/-- A mirabolic intertwiner acts on theta coinvariants, respecting the
actual action of the stabilizer of the column character. -/
def mirabolicTwistedColumnQuotientMap (a : ρ.IntertwiningMap σ) :
    (mirabolicTwistedColumnQuotient v ρ).IntertwiningMap
      (mirabolicTwistedColumnQuotient v σ) := by
  let a' : (mirabolicColumnThetaTwist v ρ).IntertwiningMap (mirabolicColumnThetaTwist v σ) := by
    refine a.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (fun b x => ?_)
    let c := mirabolicColumn (n + 1) Fv
    let w := ((mirabolicColumnTheta v n b)⁻¹ : ℂˣ).val
    change a (w • ρ (c b) x) = w • σ (c b) (a x)
    rw [map_smul, a.isIntertwining]
  let q := Coinvariants.map _ _ a'
  refine q.intertwiningMap_of_isIntertwiningMap _ _ (fun p z => ?_)
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (mirabolicColumnThetaTwist v ρ) z
  have hq (y : V) : q (Coinvariants.mk (mirabolicColumnThetaTwist v ρ) y) =
      Coinvariants.mk (mirabolicColumnThetaTwist v σ) (a y) := rfl
  rw [mirabolicTwistedColumnQuotient_mk, hq, hq, mirabolicTwistedColumnQuotient_mk,
    a.isIntertwining]

@[simp] theorem mirabolicTwistedColumnQuotientMap_mk (a : ρ.IntertwiningMap σ) (x : V) :
    mirabolicTwistedColumnQuotientMap v a (Coinvariants.mk (mirabolicColumnThetaTwist v ρ) x) =
      Coinvariants.mk (mirabolicColumnThetaTwist v σ) (a x) := rfl

/-- Postcomposition with a stabilizer intertwiner preserves both the
existing locally constant coinduction and compact support modulo the
stabilizer. -/
def mirabolicOrbitCompactInductionMap
    {τ : Representation ℂ (mirabolicColumnOrbitStabilizer n (Place.fin v).Completion) V}
    {υ : Representation ℂ (mirabolicColumnOrbitStabilizer n (Place.fin v).Completion) W}
    (a : τ.IntertwiningMap υ) :
    (mirabolicOrbitCompactInduction v τ).toRepresentation.IntertwiningMap
      (mirabolicOrbitCompactInduction v υ).toRepresentation := by
  let A := mirabolicOrbitCompactInduction v τ
  let B := mirabolicOrbitCompactInduction v υ
  let c := coindMap (H).subtype a
  let f := LinearMap.codRestrict B.toSubmodule (c.toLinearMap.comp A.toSubmodule.subtype)
    (fun x => by
      change IsLocallyConstant (fun p : P => a (x.val.val p)) ∧
        HasCompactSupportModulo (H).subtype (fun p : P => a (x.val.val p))
      refine ⟨x.prop.1.comp a, ?_⟩
      obtain ⟨D, hD, hcover⟩ := x.prop.2
      refine ⟨D, hD, fun p hp => hcover p fun h0 => hp ?_⟩
      change a (x.val.val p) = 0
      rw [h0, map_zero])
  refine f.intertwiningMap_of_isIntertwiningMap _ _ (fun p x => ?_)
  apply Subtype.ext
  apply Subtype.ext
  funext q
  rfl

@[simp] theorem mirabolicOrbitCompactInductionMap_apply
    {τ : Representation ℂ (mirabolicColumnOrbitStabilizer n (Place.fin v).Completion) V}
    {υ : Representation ℂ (mirabolicColumnOrbitStabilizer n (Place.fin v).Completion) W}
    (a : τ.IntertwiningMap υ) (f : (mirabolicOrbitCompactInduction v τ).toSubmodule) (p : P) :
    (mirabolicOrbitCompactInductionMap v a f).val.val p = a (f.val.val p) := rfl

/-- The two commuting squares of the canonical natural short exact
sequence, for an arbitrary intertwining map between smooth mirabolic
representations. -/
theorem mirabolicBernsteinZelevinsky_natural (a : ρ.IntertwiningMap σ)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) :
    a.comp (mirabolicBernsteinZelevinsky_inclusion v ρ hρ) =
      (mirabolicBernsteinZelevinsky_inclusion v σ hσ).comp
        (mirabolicOrbitCompactInductionMap v (mirabolicTwistedColumnQuotientMap v a)) ∧
    (mirabolicOrdinaryColumnProjection σ).comp a =
      (mirabolicOrdinaryColumnQuotientMap v a).comp (mirabolicOrdinaryColumnProjection ρ) := by
  constructor
  · apply DFunLike.ext
    intro f
    let g := mirabolicOrbitCompactInductionMap v (mirabolicTwistedColumnQuotientMap v a) f
    let x := mirabolicBernsteinZelevinsky_inclusion v ρ hρ f
    let y := mirabolicBernsteinZelevinsky_inclusion v σ hσ g
    change a x = y
    have hx : mirabolicOrdinaryColumnProjection ρ x = 0 :=
      ((mirabolicBernsteinZelevinsky_shortExact v ρ hρ).2.1 x).2 ⟨f, rfl⟩
    have hy : mirabolicOrdinaryColumnProjection σ y = 0 :=
      ((mirabolicBernsteinZelevinsky_shortExact v σ hσ).2.1 y).2 ⟨g, rfl⟩
    apply sub_eq_zero.mp
    apply mirabolicJointColumnLocalizations_detect v σ hσ
    · change mirabolicOrdinaryColumnProjection σ (a x - y) = 0
      rw [map_sub, ← mirabolicOrdinaryColumnQuotientMap_projection v a, hx, hy, map_zero, sub_self]
    · intro p
      rw [map_sub, map_sub, ← a.isIntertwining,
        ← mirabolicTwistedColumnQuotientMap_mk v a]
      change mirabolicTwistedColumnQuotientMap v a
          (Coinvariants.mk (mirabolicColumnThetaTwist v ρ)
            (ρ p (mirabolicBernsteinZelevinsky_inclusion v ρ hρ f))) -
        Coinvariants.mk (mirabolicColumnThetaTwist v σ)
          (σ p (mirabolicBernsteinZelevinsky_inclusion v σ hσ g)) = 0
      rw [mirabolicBernsteinZelevinsky_inclusion_evaluate,
        mirabolicBernsteinZelevinsky_inclusion_evaluate]
      change mirabolicTwistedColumnQuotientMap v a (f.val.val p) -
        (mirabolicOrbitCompactInductionMap v (mirabolicTwistedColumnQuotientMap v a) f).val.val p = 0
      rw [mirabolicOrbitCompactInductionMap_apply, sub_self]
  · apply DFunLike.ext
    intro x
    exact (mirabolicOrdinaryColumnQuotientMap_projection v a x).symm

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
