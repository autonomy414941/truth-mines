module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham

/-!
# The torus de Rham complex inside the Chern–Weil de Rham complex

On a torus `V ⧸ L`, the smooth forms of `ComplexTori/DeRhamForms.lean` are the
smooth forms of the shared Chern–Weil development, `ChernWeil/SmoothForm.lean`.
Both are fields of alternating forms on the tangent spaces of the same atlas.
Smoothness is tested on the cover for the first and in every chart for the
second, and `torusFormLift_contDiff_iff_chart` says that these tests agree. The
inverse charts of the covering atlas are the covering projection, with identity
derivative. So the two exterior derivatives agree, and the identification is a
bijection of complexes.

Combined with `torusDeRhamEquiv`, this proves the de Rham theorem for tori in
the Chern–Weil quotient. Every class in `SmoothDeRhamCohomology` of a compact
torus has exactly one translation-invariant constant representative:
`torusSmoothDeRhamEquiv`. Characteristic classes of bundles on a torus, such as
`bundleChernCharacterComponent`, live in this quotient, so constant forms
represent them.

Reference: Meinrenken, *Group Actions on Manifolds*, Proposition 4.8.
-/

namespace TruthMines.Core.Geometry.Hodge

open scoped Manifold ContDiff

@[expose] public section

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : Submodule ℤ V)
  [DiscreteTopology L]

attribute [local instance] torusChartedSpace

/-- Smooth forms in the covering description are exactly the smooth forms on the
torus manifold in the sense of the Chern–Weil complex: both are fields of
alternating forms on the same tangent spaces, and the covering test for
smoothness is equivalent to the chart test. -/
def toChernWeilForm {k : ℕ} : TorusSmoothForm L k ≃+ SmoothForm V (ComplexTorus L) k where
  toFun a := ⟨a.val, (torusFormLift_contDiff_iff_chart a.val).1 a.property⟩
  invFun α := ⟨α.field, (torusFormLift_contDiff_iff_chart α.field).2 α.smooth_chart⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The inverse charts are the covering projection, so every chart pullback is
the covering lift. -/
theorem chartForm_toChernWeilForm {k : ℕ} (a : TorusSmoothForm L k) (x : ComplexTorus L) :
    chartForm (toChernWeilForm L a).field x = a.lift := by
  change torusFormPullback L a.coeff (chartAt V x).symm = a.lift
  rw [torus_chartAt_symm L x, TorusSmoothForm.pullback_mk_eq_lift]

theorem toChernWeilForm_field_eq_lift {k : ℕ} (a : TorusSmoothForm L k) (x : ComplexTorus L) :
    ((toChernWeilForm L a).field x : V [⋀^Fin k]→L[ℝ] ℂ) = a.lift (chartAt V x x) := by
  have hx : (QuotientAddGroup.mk (chartAt V x x) : ComplexTorus L) = x := by
    rw [← torus_chartAt_symm L x]
    exact (chartAt V x).left_inv (mem_chart_source V x)
  rw [TorusSmoothForm.lift_apply, hx]
  rfl

theorem toChernWeilForm_real_smul {k : ℕ} (r : ℝ) (a : TorusSmoothForm L k) :
    toChernWeilForm L ((r : ℂ) • a) = r • toChernWeilForm L a := by
  ext x m
  exact (Complex.real_smul (x := r) (z := (a.val x : V [⋀^Fin k]→L[ℝ] ℂ) m)).symm

variable [hM : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L)]

/-- The covering exterior derivative agrees with the Chern–Weil exterior derivative. -/
theorem toChernWeilForm_exteriorDerivative {k : ℕ} (a : TorusSmoothForm L k) :
    (toChernWeilForm L a).exteriorDerivative =
      toChernWeilForm L (TorusSmoothForm.exteriorD L k a) := by
  apply SmoothForm.ext
  funext x
  obtain ⟨b, hb⟩ := (toChernWeilForm L).surjective (toChernWeilForm L a).exteriorDerivative
  have h := chartForm_exteriorDerivativeField (toChernWeilForm L a) x (mem_chart_target V x)
  change chartForm (toChernWeilForm L a).exteriorDerivative.field x _ = _ at h
  rw [← hb, chartForm_toChernWeilForm, chartForm_toChernWeilForm,
    ← TorusSmoothForm.lift_exteriorD] at h
  rw [← hb]
  exact ((toChernWeilForm_field_eq_lift L b x).trans h).trans
    (toChernWeilForm_field_eq_lift L _ x).symm

attribute [local instance] closedFormsAddCommGroup

theorem toChernWeilForm_mem_closedForms_iff {k : ℕ} (a : TorusSmoothForm L k) :
    toChernWeilForm L a ∈ closedForms (E := V) (M := ComplexTorus L) k ↔
      a ∈ torusClosedForms L k := by
  change (toChernWeilForm L a).exteriorDerivative = 0 ↔ TorusSmoothForm.exteriorD L k a = 0
  rw [toChernWeilForm_exteriorDerivative, EmbeddingLike.map_eq_zero_iff]

/-- The closed Chern–Weil form of a constant alternating covector. -/
def constantClosedForm {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    ↥(closedForms (E := V) (M := ComplexTorus L) k) :=
  ⟨toChernWeilForm L (TorusSmoothForm.constant L k c),
    (toChernWeilForm_mem_closedForms_iff L _).2 (TorusSmoothForm.exteriorD_constant L c)⟩

theorem constantClosedForm_field {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) (x : ComplexTorus L) :
    ((constantClosedForm L c).val.field x : V [⋀^Fin k]→L[ℝ] ℂ) = c :=
  (toChernWeilForm_field_eq_lift L _ x).trans
    (congrFun (TorusSmoothForm.lift_constant L c) _)

/-- The Chern–Weil de Rham class of a constant alternating covector on the torus. -/
def torusSmoothDeRhamClass (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] SmoothDeRhamCohomology (E := V) (M := ComplexTorus L) k where
  toFun c := deRhamClass (constantClosedForm L c)
  map_add' c c' := by
    rw [← deRhamClass_add]
    congr 1
    apply Subtype.ext
    change toChernWeilForm L (TorusSmoothForm.constant L k (c + c')) =
      toChernWeilForm L (TorusSmoothForm.constant L k c) +
        toChernWeilForm L (TorusSmoothForm.constant L k c')
    rw [map_add, map_add]
  map_smul' r c := by
    have h : constantClosedForm L (r • c) = r • constantClosedForm L c := by
      apply Subtype.ext
      change toChernWeilForm L (TorusSmoothForm.constant L k (r • c)) =
        r • toChernWeilForm L (TorusSmoothForm.constant L k c)
      rw [← toChernWeilForm_real_smul, ← map_smul]
      exact congrArg (fun d => toChernWeilForm L (TorusSmoothForm.constant L k d))
        (RCLike.real_smul_eq_coe_smul (K := ℂ) r c)
    change deRhamClass (constantClosedForm L (r • c)) = r • deRhamClass (constantClosedForm L c)
    rw [h]
    exact Submodule.Quotient.mk_smul _ r _

theorem torusSmoothDeRhamClass_apply {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusSmoothDeRhamClass L k c = deRhamClass (constantClosedForm L c) := rfl

/-- A torus-closed form is torus-exact exactly when its Chern–Weil form is exact. -/
theorem toChernWeil_exact_iff {k : ℕ} (a : torusClosedForms L k) :
    (⟨toChernWeilForm L a.val, (toChernWeilForm_mem_closedForms_iff L _).2 a.property⟩ :
        ↥(closedForms (E := V) (M := ComplexTorus L) k)) ∈
        exactForms (E := V) (M := ComplexTorus L) k ↔
      a ∈ torusExactForms L k := by
  cases k with
  | zero =>
    change _ ∈ (⊥ : Submodule ℝ _) ↔ a ∈ torusExactForms L 0
    rw [torusExactForms_zero, Submodule.mem_bot, Submodule.mem_bot]
    have h := (toChernWeilForm L (k := 0)).map_eq_zero_iff (x := a.val)
    exact ⟨fun h0 => Subtype.ext (h.1 (congrArg Subtype.val h0)),
      fun h0 => Subtype.ext (h.2 (congrArg Subtype.val h0))⟩
  | succ k =>
    rw [mem_torusExactForms_succ_iff]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨(toChernWeilForm L).symm β, (toChernWeilForm L).injective ?_⟩
      rw [← toChernWeilForm_exteriorDerivative, AddEquiv.apply_symm_apply]
      exact congrArg Subtype.val hβ
    · rintro ⟨b, hb⟩
      refine ⟨toChernWeilForm L b, Subtype.ext ?_⟩
      change (toChernWeilForm L b).exteriorDerivative = toChernWeilForm L a.val
      rw [toChernWeilForm_exteriorDerivative, hb]

variable [FiniteDimensional ℝ V] [IsZLattice ℝ L]

theorem torusSmoothDeRhamClass_injective (k : ℕ) :
    Function.Injective (torusSmoothDeRhamClass L k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h0 : constantClosedForm L c ∈ exactForms (E := V) (M := ComplexTorus L) k := by
    have h := (deRhamClass_eq_iff (constantClosedForm L c) 0).1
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
  obtain ⟨a, rfl⟩ := (toChernWeilForm L).surjective α
  let a' : torusClosedForms L k := ⟨a, (toChernWeilForm_mem_closedForms_iff L a).1 hα⟩
  let c := (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a')
  have hc : torusDeRhamClass L k c = (torusExactForms L k).mkQ a' := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply _
  rw [torusDeRhamClass_eq_mkQ_constant] at hc
  refine ⟨c, (deRhamClass_eq_iff _ _).2 ?_⟩
  have hsub : constantClosedForm L c - ⟨toChernWeilForm L a, hα⟩ =
      ⟨toChernWeilForm L (⟨_, TorusSmoothForm.exteriorD_constant L c⟩ - a' :
          torusClosedForms L k).val,
        (toChernWeilForm_mem_closedForms_iff L _).2 (Subtype.property _)⟩ :=
    Subtype.ext (map_sub (toChernWeilForm L (k := k)) _ _).symm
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
    torusSmoothDeRhamEquiv L k c = deRhamClass (constantClosedForm L c) := rfl

end

end

end TruthMines.Core.Geometry.Hodge
