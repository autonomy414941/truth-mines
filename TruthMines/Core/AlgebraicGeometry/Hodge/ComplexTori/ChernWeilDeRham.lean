module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusComparison
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.DeRham

/-!
# The torus de Rham quotient inside the Chern–Weil de Rham complex

The form-level comparison between `TorusSmoothForm L k` and
`SmoothForm V (ComplexTorus L) k` lives in
`Semiregularity/TorusComparison.lean`: `Semiregularity.Torus.smoothEquiv`
identifies the two spaces, `Semiregularity.Torus.exteriorD` intertwines their
exterior derivatives, and `Semiregularity.Torus.invariant` (with
`invariant_field` and `invariant_closed`) constructs the closed constant forms.

This module builds the quotient-level comparison on top of that existing
equivalence: real-scalar compatibility, closedness and exactness preservation,
and the de Rham theorem for compact tori in the shared Chern–Weil quotient
(`torusSmoothDeRhamEquiv`). Every class in `SmoothDeRhamCohomology` of a
compact torus has exactly one translation-invariant constant representative, so
characteristic classes such as `bundleChernCharacterComponent` are represented
by constant forms.

Reference: Meinrenken, *Group Actions on Manifolds*, Proposition 4.8.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open scoped Manifold ContDiff
open Semiregularity.Torus

@[expose] public section

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Submodule ℤ V)
  [DiscreteTopology L]

attribute [local instance] torusChartedSpace torus_isRealManifold

/-- The value of `(smoothEquiv L k).symm a` at a torus point agrees with its
covering lift at the center of the chart at that point. -/
theorem smoothEquiv_symm_field_eq_lift {k : ℕ} (a : TorusSmoothForm L k) (x : ComplexTorus L) :
    (((smoothEquiv L k).symm a).field x : V [⋀^Fin k]→L[ℝ] ℂ) = a.lift (chartAt V x x) := by
  have hx : (QuotientAddGroup.mk (chartAt V x x) : ComplexTorus L) = x := by
    rw [← torus_chartAt_symm L x]
    exact (chartAt V x).left_inv (mem_chart_source V x)
  rw [TorusSmoothForm.lift_apply, hx]
  rfl

theorem smoothEquiv_symm_real_smul {k : ℕ} (r : ℝ) (a : TorusSmoothForm L k) :
    (smoothEquiv L k).symm ((r : ℂ) • a) = r • (smoothEquiv L k).symm a := by
  ext x m
  exact (Complex.real_smul (x := r) (z := (a.val x : V [⋀^Fin k]→L[ℝ] ℂ) m)).symm

attribute [local instance] closedFormsAddCommGroup

theorem smoothEquiv_symm_mem_closedForms_iff {k : ℕ} (a : TorusSmoothForm L k) :
    (smoothEquiv L k).symm a ∈ closedForms (E := V) (M := ComplexTorus L) k ↔
      a ∈ torusClosedForms L k := by
  change ((smoothEquiv L k).symm a).exteriorDerivative = 0 ↔ TorusSmoothForm.exteriorD L k a = 0
  rw [← (smoothEquiv L (k + 1)).map_eq_zero_iff, Semiregularity.Torus.exteriorD,
    AddEquiv.apply_symm_apply]

/-- The Chern–Weil de Rham class of a constant alternating covector on the torus. -/
def torusSmoothDeRhamClass (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] SmoothDeRhamCohomology (E := V) (M := ComplexTorus L) k where
  toFun c := deRhamClass ⟨invariant L c, invariant_closed L c⟩
  map_add' c c' := by
    rw [← deRhamClass_add]
    congr 1
    apply Subtype.ext
    change (smoothEquiv L k).symm (TorusSmoothForm.constant L k (c + c')) =
      (smoothEquiv L k).symm (TorusSmoothForm.constant L k c) +
        (smoothEquiv L k).symm (TorusSmoothForm.constant L k c')
    rw [map_add, map_add]
  map_smul' r c := by
    have h : (⟨invariant L (r • c), invariant_closed L (r • c)⟩ :
        ↥(closedForms (E := V) (M := ComplexTorus L) k)) =
        r • ⟨invariant L c, invariant_closed L c⟩ := by
      apply Subtype.ext
      change (smoothEquiv L k).symm (TorusSmoothForm.constant L k (r • c)) =
        r • (smoothEquiv L k).symm (TorusSmoothForm.constant L k c)
      rw [← smoothEquiv_symm_real_smul, ← map_smul]
      exact congrArg (fun d => (smoothEquiv L k).symm (TorusSmoothForm.constant L k d))
        (RCLike.real_smul_eq_coe_smul (K := ℂ) r c)
    change deRhamClass ⟨invariant L (r • c), invariant_closed L (r • c)⟩ =
      r • deRhamClass ⟨invariant L c, invariant_closed L c⟩
    rw [h]
    exact Submodule.Quotient.mk_smul _ r _

theorem torusSmoothDeRhamClass_apply {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusSmoothDeRhamClass L k c = deRhamClass ⟨invariant L c, invariant_closed L c⟩ := rfl

/-- A torus-closed form is torus-exact exactly when its Chern–Weil form is exact. -/
theorem toChernWeil_exact_iff {k : ℕ} (a : torusClosedForms L k) :
    (⟨(smoothEquiv L k).symm a.val, (smoothEquiv_symm_mem_closedForms_iff L _).2 a.property⟩ :
        ↥(closedForms (E := V) (M := ComplexTorus L) k)) ∈
        exactForms (E := V) (M := ComplexTorus L) k ↔
      a ∈ torusExactForms L k := by
  cases k with
  | zero =>
    change _ ∈ (⊥ : Submodule ℝ _) ↔ a ∈ torusExactForms L 0
    rw [torusExactForms_zero, Submodule.mem_bot, Submodule.mem_bot]
    have h := (smoothEquiv L 0).symm.map_eq_zero_iff (x := a.val)
    exact ⟨fun h0 => Subtype.ext (h.1 (congrArg Subtype.val h0)),
      fun h0 => Subtype.ext (h.2 (congrArg Subtype.val h0))⟩
  | succ k =>
    rw [mem_torusExactForms_succ_iff]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨smoothEquiv L k β, ?_⟩
      have hβ' : β.exteriorDerivative = (smoothEquiv L (k + 1)).symm a.val :=
        congrArg Subtype.val hβ
      rw [← Semiregularity.Torus.exteriorD, hβ', AddEquiv.apply_symm_apply]
    · rintro ⟨b, hb⟩
      refine ⟨(smoothEquiv L k).symm b, Subtype.ext ?_⟩
      apply (smoothEquiv L (k + 1)).injective
      change smoothEquiv L (k + 1) ((smoothEquiv L k).symm b).exteriorDerivative =
        smoothEquiv L (k + 1) ((smoothEquiv L (k + 1)).symm a.val)
      rw [Semiregularity.Torus.exteriorD, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hb]

variable [FiniteDimensional ℝ V] [IsZLattice ℝ L]

theorem torusSmoothDeRhamClass_injective (k : ℕ) :
    Function.Injective (torusSmoothDeRhamClass L k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h0 : (⟨invariant L c, invariant_closed L c⟩ :
      ↥(closedForms (E := V) (M := ComplexTorus L) k)) ∈
      exactForms (E := V) (M := ComplexTorus L) k := by
    have h := (deRhamClass_eq_iff ⟨invariant L c, invariant_closed L c⟩ 0).1
      (hc.trans (deRhamClass_zero k).symm)
    rwa [sub_zero] at h
  have hex := (toChernWeil_exact_iff L ⟨_, TorusSmoothForm.exteriorD_constant L c⟩).1 h0
  apply (torusDeRhamEquiv L k).injective
  rw [map_zero, torusDeRhamEquiv_apply, torusDeRhamClass_eq_mkQ_constant]
  exact (Submodule.Quotient.mk_eq_zero _).2 hex

theorem torusSmoothDeRhamClass_surjective (k : ℕ) :
    Function.Surjective (torusSmoothDeRhamClass L k) := by
  intro γ
  obtain ⟨⟨α, hα⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨a, rfl⟩ := (smoothEquiv L k).symm.surjective α
  let a' : torusClosedForms L k := ⟨a, (smoothEquiv_symm_mem_closedForms_iff L a).1 hα⟩
  let c := (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a')
  have hc : torusDeRhamClass L k c = (torusExactForms L k).mkQ a' := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply _
  rw [torusDeRhamClass_eq_mkQ_constant] at hc
  refine ⟨c, (deRhamClass_eq_iff _ _).2 ?_⟩
  have hsub : (⟨invariant L c, invariant_closed L c⟩ :
        ↥(closedForms (E := V) (M := ComplexTorus L) k)) -
      ⟨(smoothEquiv L k).symm a, hα⟩ =
      ⟨(smoothEquiv L k).symm (⟨_, TorusSmoothForm.exteriorD_constant L c⟩ - a' :
          torusClosedForms L k).val,
        (smoothEquiv_symm_mem_closedForms_iff L _).2 (Subtype.property _)⟩ :=
    Subtype.ext (map_sub (smoothEquiv L k).symm _ _).symm
  rw [hsub]
  exact (toChernWeil_exact_iff L _).2 ((Submodule.Quotient.eq _).1 hc)

/-- **De Rham theorem for tori, Chern–Weil form.** On a compact torus every
class of the shared smooth de Rham quotient has exactly one constant
translation-invariant representative. -/
def torusSmoothDeRhamEquiv (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) ≃ₗ[ℝ] SmoothDeRhamCohomology (E := V) (M := ComplexTorus L) k :=
  LinearEquiv.ofBijective (torusSmoothDeRhamClass L k)
    ⟨torusSmoothDeRhamClass_injective L k, torusSmoothDeRhamClass_surjective L k⟩

@[simp]
theorem torusSmoothDeRhamEquiv_apply {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusSmoothDeRhamEquiv L k c = deRhamClass ⟨invariant L c, invariant_closed L c⟩ := rfl

end

end

end TruthMines.Core.AlgebraicGeometry.Hodge
