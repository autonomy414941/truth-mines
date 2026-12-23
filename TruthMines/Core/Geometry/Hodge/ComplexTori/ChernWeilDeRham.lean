module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Periods
public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham

/-!
# The torus de Rham complex inside the Chern–Weil de Rham complex

On a torus `V ⧸ L`, the smooth forms of `ComplexTori/DeRhamForms.lean` are the
smooth forms of the shared Chern–Weil development, `ChernWeil/SmoothForm.lean`.
The first are periodic smooth functions on the cover. The second are
tangent-space form fields that are smooth in every manifold chart. The inverse
charts of the covering atlas are the covering projection, with identity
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

/-- The inverse charts of the torus are the covering projection, whose
derivative is the identity: every chart pullback of a form field is its
covering pullback. -/
theorem torus_chartForm {k : ℕ} (a : FormField V (ComplexTorus L) k) (x : ComplexTorus L)
    (y : V) : chartForm a x y = a (QuotientAddGroup.mk y) := by
  have key : ∀ f : V → ComplexTorus L, f = QuotientAddGroup.mk →
      (a (f y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f y) =
        a (QuotientAddGroup.mk y) := by
    rintro f rfl
    rw [torus_mfderiv_projection L y]
    ext m
    rfl
  exact key _ (torus_chartAt_symm L x)

omit [NormedSpace ℝ V] in
theorem torus_mk_chartAt_self (x : ComplexTorus L) :
    (QuotientAddGroup.mk (chartAt V x x) : ComplexTorus L) = x := by
  have h := (chartAt V x).left_inv (mem_chart_source V x)
  rwa [torus_chartAt_symm L x] at h

omit [NormedSpace ℝ V] [DiscreteTopology L] in
theorem torus_mk_add_mem (q : V) {l : V} (hl : l ∈ L) :
    (QuotientAddGroup.mk (q + l) : ComplexTorus L) = QuotientAddGroup.mk q := by
  apply QuotientAddGroup.eq_iff_sub_mem.2
  simpa using hl

/-- A periodic function on the cover that is smooth on every chart target of
the torus atlas is smooth. -/
theorem torus_contDiff_of_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hper : ∀ l ∈ L, ∀ q, f (q + l) = f q)
    (hloc : ∀ x : ComplexTorus L, ContDiffOn ℝ ∞ f (chartAt V x).target) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x : ComplexTorus L := QuotientAddGroup.mk y
  let y1 := chartAt V x x
  have hy1 : y1 ∈ (chartAt V x).target := (chartAt V x).map_source (mem_chart_source V x)
  have hd : y1 - y ∈ L := QuotientAddGroup.eq_iff_sub_mem.1 (torus_mk_chartAt_self L x)
  have h1 : ContDiffAt ℝ ∞ f (y + (y1 - y)) := by
    rw [show y + (y1 - y) = y1 by abel]
    exact (hloc x).contDiffAt ((chartAt V x).open_target.mem_nhds hy1)
  have h2 := ContDiffAt.comp (g := f) (f := fun z : V => z + (y1 - y)) y h1
    (contDiffAt_id.add contDiffAt_const)
  have hper' : f ∘ (fun z : V => z + (y1 - y)) = f := funext fun z => hper _ hd z
  rwa [hper'] at h2

theorem formField_congr {k : ℕ} (a : FormField V (ComplexTorus L) k) {p q : ComplexTorus L}
    (h : p = q) : (a p : V [⋀^Fin k]→L[ℝ] ℂ) = a q := by
  subst h
  rfl

theorem real_smul_alternating {k : ℕ} (r : ℝ) (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    (r : ℂ) • c = r • c := by
  ext m
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.real_smul]

/-- A smooth form on the torus in the covering description is a smooth form
on the torus manifold in the sense of the Chern–Weil complex. -/
def toChernWeilForm {k : ℕ} (a : TorusSmoothForm L k) : SmoothForm V (ComplexTorus L) k :=
  ⟨a.coeff, fun x => by
    have h : chartForm (a.coeff : FormField V (ComplexTorus L) k) x = a.lift := by
      funext y
      rw [torus_chartForm, TorusSmoothForm.lift_apply]
    rw [h]
    exact a.lift_contDiff.contDiffOn⟩

theorem chartForm_toChernWeilForm {k : ℕ} (a : TorusSmoothForm L k) (x : ComplexTorus L) :
    chartForm (toChernWeilForm L a).field x = a.lift := by
  funext y
  rw [torus_chartForm, TorusSmoothForm.lift_apply]
  rfl

theorem toChernWeilForm_field_eq_lift {k : ℕ} (a : TorusSmoothForm L k) (x : ComplexTorus L) :
    ((toChernWeilForm L a).field x : V [⋀^Fin k]→L[ℝ] ℂ) = a.lift (chartAt V x x) := by
  rw [TorusSmoothForm.lift_apply, torus_mk_chartAt_self]
  rfl

theorem toChernWeilForm_zero {k : ℕ} : toChernWeilForm L (0 : TorusSmoothForm L k) = 0 := by
  apply SmoothForm.ext
  funext x
  rw [toChernWeilForm_field_eq_lift, TorusSmoothForm.lift_zero]
  rfl

theorem toChernWeilForm_add {k : ℕ} (a b : TorusSmoothForm L k) :
    toChernWeilForm L (a + b) = toChernWeilForm L a + toChernWeilForm L b := by
  apply SmoothForm.ext
  funext x
  change ((toChernWeilForm L (a + b)).field x : V [⋀^Fin k]→L[ℝ] ℂ) =
    (toChernWeilForm L a).field x + (toChernWeilForm L b).field x
  rw [toChernWeilForm_field_eq_lift, toChernWeilForm_field_eq_lift,
    toChernWeilForm_field_eq_lift, TorusSmoothForm.lift_add]
  rfl

theorem toChernWeilForm_sub {k : ℕ} (a b : TorusSmoothForm L k) :
    toChernWeilForm L (a - b) = toChernWeilForm L a - toChernWeilForm L b := by
  apply SmoothForm.ext
  funext x
  change ((toChernWeilForm L (a - b)).field x : V [⋀^Fin k]→L[ℝ] ℂ) =
    (toChernWeilForm L a).field x - (toChernWeilForm L b).field x
  rw [toChernWeilForm_field_eq_lift, toChernWeilForm_field_eq_lift,
    toChernWeilForm_field_eq_lift, TorusSmoothForm.lift_sub]
  rfl

theorem toChernWeilForm_real_smul {k : ℕ} (r : ℝ) (a : TorusSmoothForm L k) :
    toChernWeilForm L ((r : ℂ) • a) = r • toChernWeilForm L a := by
  apply SmoothForm.ext
  funext x
  change ((toChernWeilForm L ((r : ℂ) • a)).field x : V [⋀^Fin k]→L[ℝ] ℂ) =
    r • (toChernWeilForm L a).field x
  rw [toChernWeilForm_field_eq_lift, toChernWeilForm_field_eq_lift, TorusSmoothForm.lift_smul]
  exact real_smul_alternating r _

theorem toChernWeilForm_injective {k : ℕ} :
    Function.Injective (toChernWeilForm L (k := k)) := by
  intro a b h
  apply TorusSmoothForm.ext_of_lift
  funext y
  rw [TorusSmoothForm.lift_apply, TorusSmoothForm.lift_apply]
  exact congrArg (fun α : SmoothForm V (ComplexTorus L) k =>
    (α.field (QuotientAddGroup.mk y) : V [⋀^Fin k]→L[ℝ] ℂ)) h

/-- The pullback of a Chern–Weil form field to the cover. -/
def chernWeilLift {k : ℕ} (a : FormField V (ComplexTorus L) k) : V → (V [⋀^Fin k]→L[ℝ] ℂ) :=
  fun y => a (QuotientAddGroup.mk y)

theorem chernWeilLift_add_mem {k : ℕ} (a : FormField V (ComplexTorus L) k) (l : V) (hl : l ∈ L)
    (q : V) : chernWeilLift L a (q + l) = chernWeilLift L a q :=
  formField_congr L a (torus_mk_add_mem L q hl)

theorem contDiff_chernWeilLift {k : ℕ} (α : SmoothForm V (ComplexTorus L) k) :
    ContDiff ℝ ∞ (chernWeilLift L α.field) := by
  refine torus_contDiff_of_chart L (chernWeilLift_add_mem L α.field) (fun x => ?_)
  have h : chartForm α.field x = chernWeilLift L α.field :=
    funext (torus_chartForm L α.field x)
  rw [← h]
  exact α.smooth_chart x

/-- The covering description of a Chern–Weil smooth form on the torus. -/
def ofChernWeilForm {k : ℕ} (α : SmoothForm V (ComplexTorus L) k) : TorusSmoothForm L k :=
  TorusSmoothForm.ofPeriodic (chernWeilLift L α.field) (contDiff_chernWeilLift L α)
    (chernWeilLift_add_mem L α.field)

theorem toChernWeilForm_ofChernWeilForm {k : ℕ} (α : SmoothForm V (ComplexTorus L) k) :
    toChernWeilForm L (ofChernWeilForm L α) = α := by
  apply SmoothForm.ext
  funext x
  rw [toChernWeilForm_field_eq_lift, ofChernWeilForm, TorusSmoothForm.lift_ofPeriodic]
  exact formField_congr L α.field (torus_mk_chartAt_self L x)

variable [hM : IsManifold 𝓘(ℝ, V) ∞ (ComplexTorus L)]

/-- The covering exterior derivative agrees with the Chern–Weil exterior derivative. -/
theorem toChernWeilForm_exteriorDerivative {k : ℕ} (a : TorusSmoothForm L k) :
    (toChernWeilForm L a).exteriorDerivative =
      toChernWeilForm L (TorusSmoothForm.exteriorD L k a) := by
  apply SmoothForm.ext
  funext x
  have hc : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x : ComplexTorus L → V) x =
      ContinuousLinearMap.id ℝ V :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, V)) (x := x)
  change (extDeriv (chartForm (toChernWeilForm L a).field x) (chartAt V x x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x : ComplexTorus L → V) x) =
    (toChernWeilForm L (TorusSmoothForm.exteriorD L k a)).field x
  rw [hc, chartForm_toChernWeilForm, toChernWeilForm_field_eq_lift,
    TorusSmoothForm.lift_exteriorD]
  ext m
  rfl

local instance closedFormsAddCommGroup' (k : ℕ) :
    AddCommGroup ↥(closedForms (E := V) (M := ComplexTorus L) k) :=
  Submodule.addCommGroup (R := ℝ) (M := SmoothForm V (ComplexTorus L) k) (closedForms k)

theorem toChernWeilForm_mem_closedForms {k : ℕ} (a : torusClosedForms L k) :
    toChernWeilForm L a.val ∈ closedForms (E := V) (M := ComplexTorus L) k := by
  apply LinearMap.mem_ker.mpr
  change (toChernWeilForm L a.val).exteriorDerivative = 0
  rw [toChernWeilForm_exteriorDerivative, a.property, toChernWeilForm_zero]

theorem ofChernWeilForm_mem_torusClosedForms {k : ℕ}
    (α : ↥(closedForms (E := V) (M := ComplexTorus L) k)) :
    ofChernWeilForm L α.val ∈ torusClosedForms L k := by
  apply LinearMap.mem_ker.mpr
  apply toChernWeilForm_injective L
  rw [← toChernWeilForm_exteriorDerivative, toChernWeilForm_ofChernWeilForm,
    toChernWeilForm_zero]
  exact α.property

/-- The closed Chern–Weil form of a constant alternating covector. -/
def constantClosedForm {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    ↥(closedForms (E := V) (M := ComplexTorus L) k) :=
  ⟨toChernWeilForm L (TorusSmoothForm.constant L k c),
    toChernWeilForm_mem_closedForms L ⟨_, TorusSmoothForm.exteriorD_constant L c⟩⟩

theorem constantClosedForm_field {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) (x : ComplexTorus L) :
    ((constantClosedForm L c).val.field x : V [⋀^Fin k]→L[ℝ] ℂ) = c := by
  change ((toChernWeilForm L (TorusSmoothForm.constant L k c)).field x :
    V [⋀^Fin k]→L[ℝ] ℂ) = c
  rw [toChernWeilForm_field_eq_lift, TorusSmoothForm.lift_constant]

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
    rw [map_add, toChernWeilForm_add]
  map_smul' r c := by
    have h : constantClosedForm L (r • c) = r • constantClosedForm L c := by
      apply Subtype.ext
      change toChernWeilForm L (TorusSmoothForm.constant L k (r • c)) =
        r • toChernWeilForm L (TorusSmoothForm.constant L k c)
      rw [← toChernWeilForm_real_smul, ← map_smul, real_smul_alternating]
    change deRhamClass (constantClosedForm L (r • c)) = r • deRhamClass (constantClosedForm L c)
    rw [h]
    exact Submodule.Quotient.mk_smul _ r _

theorem torusSmoothDeRhamClass_apply {k : ℕ} (c : V [⋀^Fin k]→L[ℝ] ℂ) :
    torusSmoothDeRhamClass L k c = deRhamClass (constantClosedForm L c) := rfl

/-- A torus-closed form is torus-exact exactly when its Chern–Weil form is exact. -/
theorem toChernWeil_exact_iff {k : ℕ} (a : torusClosedForms L k) :
    (⟨toChernWeilForm L a.val, toChernWeilForm_mem_closedForms L a⟩ :
        ↥(closedForms (E := V) (M := ComplexTorus L) k)) ∈
        exactForms (E := V) (M := ComplexTorus L) k ↔
      a ∈ torusExactForms L k := by
  cases k with
  | zero =>
    change _ ∈ (⊥ : Submodule ℝ _) ↔ a ∈ torusExactForms L 0
    rw [torusExactForms_zero, Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · intro h
      apply Subtype.ext
      apply toChernWeilForm_injective L
      change toChernWeilForm L a.val = toChernWeilForm L 0
      rw [toChernWeilForm_zero]
      exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      change toChernWeilForm L a.val = 0
      rw [h]
      exact toChernWeilForm_zero L
  | succ k =>
    rw [mem_torusExactForms_succ_iff]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨ofChernWeilForm L β, toChernWeilForm_injective L ?_⟩
      rw [← toChernWeilForm_exteriorDerivative, toChernWeilForm_ofChernWeilForm]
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
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  let a : torusClosedForms L k := ⟨ofChernWeilForm L α.val, ofChernWeilForm_mem_torusClosedForms L α⟩
  let c := (torusDeRhamEquiv L k).symm ((torusExactForms L k).mkQ a)
  have hc : torusDeRhamClass L k c = (torusExactForms L k).mkQ a := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply _
  rw [torusDeRhamClass_eq_mkQ_constant] at hc
  have hdiff := (Submodule.Quotient.eq _).1 hc
  refine ⟨c, ?_⟩
  change deRhamClass (constantClosedForm L c) = deRhamClass α
  rw [deRhamClass_eq_iff]
  have hα : (⟨toChernWeilForm L a.val, toChernWeilForm_mem_closedForms L a⟩ :
      ↥(closedForms (E := V) (M := ComplexTorus L) k)) = α :=
    Subtype.ext (toChernWeilForm_ofChernWeilForm L α.val)
  have hsub : constantClosedForm L c - α =
      ⟨toChernWeilForm L (⟨_, TorusSmoothForm.exteriorD_constant L c⟩ - a :
          torusClosedForms L k).val,
        toChernWeilForm_mem_closedForms L _⟩ := by
    rw [← hα]
    apply Subtype.ext
    change toChernWeilForm L (TorusSmoothForm.constant L k c) - toChernWeilForm L a.val =
      toChernWeilForm L (TorusSmoothForm.constant L k c - a.val)
    rw [toChernWeilForm_sub]
  rw [hsub]
  exact (toChernWeil_exact_iff L _).2 hdiff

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
