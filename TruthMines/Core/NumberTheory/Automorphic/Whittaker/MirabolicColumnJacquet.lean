module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.CompactCoinvariants
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnOrbit
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicUnipotent

/-!
# The ordinary and twisted mirabolic column quotients

Ordinary coinvariants carry the action of the full mirabolic. Twisted
coinvariants for the standard column character carry its stabilizer
action. The quotient types are Mathlib's actual coinvariants.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

section QuotientAction

variable {G U H V : Type*} [Group G] [Group U] [Group H]
  [AddCommGroup V] [Module ℂ V]

/-- Descend the action of an element that transports the defining relations. -/
def coinvariantActionMap (ρ : Representation ℂ G V) (j : H →* G)
    (τ : Representation ℂ U V)
    (hc : ∀ (h : H) (u : U), ∃ u' : U,
      (ρ (j h)).comp (τ u) = (τ u').comp (ρ (j h))) (h : H) :
    Coinvariants τ →ₗ[ℂ] Coinvariants τ :=
  Coinvariants.lift τ ((Coinvariants.mk τ).comp (ρ (j h))) (by
    intro u
    apply LinearMap.ext
    intro x
    obtain ⟨u', hu'⟩ := hc h u
    have hh := DFunLike.congr_fun hu' x
    change ρ (j h) (τ u x) = τ u' (ρ (j h) x) at hh
    change Coinvariants.mk τ (ρ (j h) (τ u x)) = Coinvariants.mk τ (ρ (j h) x)
    rw [hh, Coinvariants.mk_self_apply])

private theorem coinvariantActionMap_mk (ρ : Representation ℂ G V) (j : H →* G)
    (τ : Representation ℂ U V)
    (hc : ∀ (h : H) (u : U), ∃ u' : U,
      (ρ (j h)).comp (τ u) = (τ u').comp (ρ (j h))) (h : H) (x : V) :
    coinvariantActionMap ρ j τ hc h (Coinvariants.mk τ x) =
      Coinvariants.mk τ (ρ (j h) x) := by
  simp only [coinvariantActionMap, Coinvariants.lift_mk, LinearMap.comp_apply]

/-- The action induced on native coinvariants by a compatible normalizing action. -/
def coinvariantAction (ρ : Representation ℂ G V) (j : H →* G)
    (τ : Representation ℂ U V)
    (hc : ∀ (h : H) (u : U), ∃ u' : U,
      (ρ (j h)).comp (τ u) = (τ u').comp (ρ (j h))) :
    Representation ℂ H (Coinvariants τ) where
  toFun := coinvariantActionMap ρ j τ hc
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective τ q
    change coinvariantActionMap ρ j τ hc 1 (Coinvariants.mk τ x) = (1 : Module.End ℂ _) _
    simp [coinvariantActionMap_mk]
  map_mul' g h := by
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective τ q
    change coinvariantActionMap ρ j τ hc (g * h) (Coinvariants.mk τ x) =
      coinvariantActionMap ρ j τ hc g (coinvariantActionMap ρ j τ hc h (Coinvariants.mk τ x))
    simp only [coinvariantActionMap_mk, map_mul, Module.End.mul_apply]

private theorem coinvariantAction_mk (ρ : Representation ℂ G V) (j : H →* G)
    (τ : Representation ℂ U V)
    (hc : ∀ (h : H) (u : U), ∃ u' : U,
      (ρ (j h)).comp (τ u) = (τ u').comp (ρ (j h))) (h : H) (x : V) :
    coinvariantAction ρ j τ hc h (Coinvariants.mk τ x) =
      Coinvariants.mk τ (ρ (j h) x) :=
  coinvariantActionMap_mk ρ j τ hc h x

private theorem coinvariantAction_isSmooth [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup H] (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (j : H →* G) (hj : Continuous j) (τ : Representation ℂ U V)
    (hc : ∀ (h : H) (u : U), ∃ u' : U,
      (ρ (j h)).comp (τ u) = (τ u').comp (ρ (j h))) :
    IsSmooth (coinvariantAction ρ j τ hc) := by
  intro q
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective τ q
  change IsOpen ((coinvariantAction ρ j τ hc).stabilizer (Coinvariants.mk τ x) : Set H)
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  have hOpen := (hρ x).preimage hj
  have hOne : (1 : H) ∈ j ⁻¹' (ρ.stabilizer x : Set G) := by
    change j 1 ∈ ρ.stabilizer x
    rw [map_one]
    exact (ρ.stabilizer x).one_mem
  refine Filter.mem_of_superset (hOpen.mem_nhds hOne) fun h hh => ?_
  change ρ (j h) x = x at hh
  change coinvariantAction ρ j τ hc h (Coinvariants.mk τ x) = Coinvariants.mk τ x
  rw [coinvariantAction_mk, hh]

end QuotientAction

section Column

variable {F : Type*} [Field F] {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Transport the actual column conjugation to any linear representation. -/
theorem mirabolicColumn_action_semiconj
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V)
    (p : mirabolicSubgroup (n + 1) F) (b : Multiplicative (Fin n → F)) (x : V) :
    ρ p (ρ (mirabolicColumn n F b) x) =
      ρ (mirabolicColumn n F
        (Multiplicative.ofAdd ((mirabolicLeviProjection n F p).val *ᵥ b.toAdd))) (ρ p x) := by
  change (ρ p * ρ (mirabolicColumn n F b)) x =
    (ρ (mirabolicColumn n F
      (Multiplicative.ofAdd ((mirabolicLeviProjection n F p).val *ᵥ b.toAdd))) * ρ p) x
  rw [← map_mul, ← map_mul]
  simpa only [ofAdd_toAdd] using
    congrArg (fun g : mirabolicSubgroup (n + 1) F => ρ g x) (mirabolic_mul_column p b.toAdd)

/-- The native ordinary column coinvariants as a mirabolic representation. -/
def mirabolicOrdinaryColumnQuotient
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) :
    Representation ℂ (mirabolicSubgroup (n + 1) F)
      (Coinvariants (ρ.comp (mirabolicColumn n F))) :=
  coinvariantAction ρ (MonoidHom.id _) (ρ.comp (mirabolicColumn n F)) fun p b =>
    ⟨Multiplicative.ofAdd ((mirabolicLeviProjection n F p).val *ᵥ b.toAdd),
      LinearMap.ext (mirabolicColumn_action_semiconj ρ p b)⟩

@[simp] theorem mirabolicOrdinaryColumnQuotient_mk
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V)
    (p : mirabolicSubgroup (n + 1) F) (x : V) :
    mirabolicOrdinaryColumnQuotient ρ p (Coinvariants.mk (ρ.comp (mirabolicColumn n F)) x) =
      Coinvariants.mk (ρ.comp (mirabolicColumn n F)) (ρ p x) :=
  coinvariantAction_mk _ _ _ _ _ _

/-- The canonical, surjective intertwiner to the ordinary column quotient. -/
def mirabolicOrdinaryColumnProjection
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) :
    ρ.IntertwiningMap (mirabolicOrdinaryColumnQuotient ρ) :=
  ⟨Coinvariants.mk _, fun p => LinearMap.ext fun x => (mirabolicOrdinaryColumnQuotient_mk ρ p x).symm⟩

theorem mirabolicOrdinaryColumnProjection_surjective
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) :
    Function.Surjective (mirabolicOrdinaryColumnProjection ρ) :=
  Coinvariants.mk_surjective _

/-- The lower general linear group acting on the ordinary column quotient. -/
def mirabolicOrdinaryLeviQuotient
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) :
    Representation ℂ (Gn n F) (Coinvariants (ρ.comp (mirabolicColumn n F))) :=
  (mirabolicOrdinaryColumnQuotient ρ).comp (mirabolicLevi n F)

theorem mirabolicOrdinaryLeviQuotient_inflate
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) :
    (mirabolicOrdinaryLeviQuotient ρ).comp (mirabolicLeviProjection n F) =
      mirabolicOrdinaryColumnQuotient ρ := by
  apply MonoidHom.ext
  intro p
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (ρ.comp (mirabolicColumn n F)) y
  let A := mirabolicLeviProjection n F p
  let q := Coinvariants.mk (ρ.comp (mirabolicColumn n F))
  change mirabolicOrdinaryColumnQuotient ρ (mirabolicLevi n F A) (q x) =
    mirabolicOrdinaryColumnQuotient ρ p (q x)
  rw [mirabolicOrdinaryColumnQuotient_mk, mirabolicOrdinaryColumnQuotient_mk]
  obtain ⟨b, hb⟩ := mirabolic_eq_column_mul_levi p
  let c := Multiplicative.ofAdd b
  change p = mirabolicColumn n F c * mirabolicLevi n F A at hb
  calc
    _ = q (ρ (mirabolicColumn n F c) (ρ (mirabolicLevi n F A) x)) :=
      (Coinvariants.mk_self_apply (ρ.comp (mirabolicColumn n F)) c _).symm
    _ = q (ρ (mirabolicColumn n F c * mirabolicLevi n F A) x) := by
      rw [map_mul]
      rfl
    _ = _ := congrArg (fun z : mirabolicSubgroup (n + 1) F => q (ρ z x)) hb.symm

variable [TopologicalSpace F] [IsTopologicalRing F]

theorem mirabolicOrdinaryColumnQuotient_isSmooth
    (ρ : Representation ℂ (mirabolicSubgroup (n + 1) F) V) (hρ : IsSmooth ρ) :
    IsSmooth (mirabolicOrdinaryColumnQuotient ρ) :=
  coinvariantAction_isSmooth ρ hρ (MonoidHom.id _) continuous_id _ _

end Column

section Twisted

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)

/-- The restriction of the adopted Whittaker character to the last column. -/
def mirabolicColumnTheta (n : ℕ) : Multiplicative (Fin (n + 1) → Fv) →* ℂˣ :=
  (upperUnipotentWhittakerCharacter v (n + 2)).comp (mirabolicColumnUnipotent (n + 1) Fv)

@[simp] theorem mirabolicColumnTheta_apply (b : Multiplicative (Fin (n + 1) → Fv)) :
    (mirabolicColumnTheta v n b).val = (Place.fin v).psi (b.toAdd (Fin.last n)) :=
  upperUnipotentWhittakerCharacter_column v b.toAdd

theorem mirabolicColumnTheta_stabilizer (p : mirabolicColumnOrbitStabilizer n Fv)
    (b : Multiplicative (Fin (n + 1) → Fv)) :
    mirabolicColumnTheta v n
      (Multiplicative.ofAdd ((mirabolicLeviProjection (n + 1) Fv p.val).val *ᵥ b.toAdd)) =
        mirabolicColumnTheta v n b := by
  let A := mirabolicLeviProjection (n + 1) Fv p.val
  have hRow : lastMatrixRow A = lastMatrixRow 1 :=
    (mem_mirabolicSubgroup_iff_lastMatrixRow A).1 p.prop
  have hAct : (A.val *ᵥ b.toAdd) (Fin.last n) = b.toAdd (Fin.last n) := by
    calc
      _ = dotProduct (lastMatrixRow A) b.toAdd := rfl
      _ = dotProduct (lastMatrixRow (1 : Gn (n + 1) Fv)) b.toAdd :=
        congrArg (fun r => dotProduct r b.toAdd) hRow
      _ = _ := by
        change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Fv) *ᵥ b.toAdd) (Fin.last n) = _
        rw [Matrix.one_mulVec]
  apply Units.ext
  simp only [mirabolicColumnTheta_apply, toAdd_ofAdd]
  exact congrArg (fun y : Fv => (Place.fin v).psi y) hAct

/-- The column twist whose ordinary coinvariants are the theta-coinvariants. -/
def mirabolicColumnThetaTwist (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V) :
    Representation ℂ (Multiplicative (Fin (n + 1) → Fv)) V :=
  SmoothAveraging.inverseCharacterTwist (mirabolicColumnTheta v n)
    (ρ.comp (mirabolicColumn (n + 1) Fv))

/-- The native theta-coinvariants with their genuine stabilizer action. -/
def mirabolicTwistedColumnQuotient
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V) :
    Representation ℂ (mirabolicColumnOrbitStabilizer n Fv)
      (Coinvariants (mirabolicColumnThetaTwist v ρ)) := by
  refine coinvariantAction ρ (mirabolicColumnOrbitStabilizer n Fv).subtype
    (mirabolicColumnThetaTwist v ρ) ?_
  intro p b
  let b' := Multiplicative.ofAdd ((mirabolicLeviProjection (n + 1) Fv p.val).val *ᵥ b.toAdd)
  refine ⟨b', LinearMap.ext fun x => ?_⟩
  have he : mirabolicColumnTheta v n b' = mirabolicColumnTheta v n b :=
    mirabolicColumnTheta_stabilizer v p b
  change ρ p.val (((mirabolicColumnTheta v n b)⁻¹ : ℂˣ).val •
      (ρ (mirabolicColumn (n + 1) Fv b) x)) =
    ((mirabolicColumnTheta v n b')⁻¹ : ℂˣ).val •
      ρ (mirabolicColumn (n + 1) Fv b') (ρ p.val x)
  rw [map_smul, he]
  exact congrArg (((mirabolicColumnTheta v n b)⁻¹ : ℂˣ).val • ·)
    (mirabolicColumn_action_semiconj ρ p.val b x)

@[simp] theorem mirabolicTwistedColumnQuotient_mk
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (p : mirabolicColumnOrbitStabilizer n Fv) (x : V) :
    mirabolicTwistedColumnQuotient v ρ p (Coinvariants.mk (mirabolicColumnThetaTwist v ρ) x) =
      Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p.val x) :=
  coinvariantAction_mk _ _ _ _ _ _

theorem mirabolicTwistedColumnQuotient_isSmooth
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V) (hρ : IsSmooth ρ) :
    IsSmooth (mirabolicTwistedColumnQuotient v ρ) :=
  coinvariantAction_isSmooth ρ hρ (mirabolicColumnOrbitStabilizer n Fv).subtype
    continuous_subtype_val _ _

/-- Twisted quotient evaluation has the genuine theta covariance. -/
theorem mirabolicColumnThetaTwist_mk_column
    (ρ : Representation ℂ (mirabolicSubgroup (n + 2) Fv) V)
    (b : Multiplicative (Fin (n + 1) → Fv)) (x : V) :
    Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ (mirabolicColumn (n + 1) Fv b) x) =
      (mirabolicColumnTheta v n b).val • Coinvariants.mk (mirabolicColumnThetaTwist v ρ) x := by
  let q := Coinvariants.mk (mirabolicColumnThetaTwist v ρ)
  let z := mirabolicColumnTheta v n b
  let w := ρ (mirabolicColumn (n + 1) Fv b) x
  have hx : q ((z⁻¹ : ℂˣ).val • w) = q x :=
    Coinvariants.mk_self_apply (mirabolicColumnThetaTwist v ρ) b x
  rw [map_smul] at hx
  change q w = z.val • q x
  calc
    _ = z.val • ((z⁻¹ : ℂˣ).val • q w) := by
      rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    _ = _ := congrArg (z.val • ·) hx

end Twisted

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
