module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.UnitaryLineBundle
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultDifferential
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Smooth Dolbeault complex of a unitary character bundle

Forms are sections of the native vector bundle with character transition
on alternating covectors. In the quotient covering atlas the tangent
frame has identity transitions; only the line coordinate transforms.
The projected native exterior derivative is computed in that same flat
holomorphic frame.
-/

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusUnitaryBundle

open TorusHodge TorusHodge.Spectral ContinuousAlternatingMap AppellHumbert
open scoped ContDiff Topology
open Set Filter

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] (χ : Character L)

/-- The native submodule of sections with smooth covering coefficients of
Hodge weight (p,q). Smoothness is the genuine local bundle criterion. -/
def unitaryTypeSections (p q : ℕ) : Submodule ℂ (Section L χ (F := Alt (p+q) E)) where
  carrier := {s | ContDiff ℝ ∞ (coverLift L χ s) ∧
    ∀ x, K (coverLift L χ s x) = weight (p+q) p • coverLift L χ s x}
  zero_mem' := by
    change ContDiff ℝ ∞ (coverLift L χ (0 : Section L χ (F := Alt (p+q) E))) ∧ _
    rw [coverLift_zero]
    refine ⟨contDiff_const, ?_⟩
    intro x
    simp
  add_mem' := by
    intro a b ha hb
    change ContDiff ℝ ∞ (coverLift L χ a) ∧ _ at ha
    change ContDiff ℝ ∞ (coverLift L χ b) ∧ _ at hb
    change ContDiff ℝ ∞ (coverLift L χ (a+b)) ∧ _
    rw [coverLift_add]
    refine ⟨ha.1.add hb.1, ?_⟩
    intro x
    simp only [Pi.add_apply, map_add, ha.2, hb.2, smul_add]
  smul_mem' := by
    intro z a ha
    change ContDiff ℝ ∞ (coverLift L χ a) ∧ _ at ha
    change ContDiff ℝ ∞ (coverLift L χ (z • a)) ∧ _
    rw [coverLift_smul]
    refine ⟨contDiff_const.smul ha.1, ?_⟩
    intro x
    simp only [Pi.smul_apply, map_smul, ha.2]
    exact smul_comm _ _ _

/-- Genuine smooth line-valued type forms, with the native linear structure
of the section submodule. -/
abbrev SmoothTypeForm (p q : ℕ) := ↥(unitaryTypeSections L χ p q)

namespace SmoothTypeForm

variable {L χ} {p q : ℕ}

abbrev coeff (a : SmoothTypeForm L χ p q) : Section L χ (F := Alt (p+q) E) := a.val

theorem smooth (a : SmoothTypeForm L χ p q) : ContDiff ℝ ∞ (coverLift L χ a.coeff) :=
  a.property.1

theorem pure (a : SmoothTypeForm L χ p q) (x : E) :
    K (coverLift L χ a.coeff x) = weight (p+q) p • coverLift L χ a.coeff x :=
  a.property.2 x

@[ext] theorem ext {a b : SmoothTypeForm L χ p q} (h : a.coeff = b.coeff) :
    a = b := Subtype.ext h

@[simp] theorem coeff_zero : (0 : SmoothTypeForm L χ p q).coeff = 0 := rfl
@[simp] theorem coeff_add (a b : SmoothTypeForm L χ p q) :
    (a+b).coeff = a.coeff+b.coeff := rfl
@[simp] theorem coeff_smul (z : ℂ) (a : SmoothTypeForm L χ p q) :
    (z • a).coeff = z • a.coeff := rfl

end SmoothTypeForm

/-- Project the actual exterior derivative onto the antiholomorphic
increment, using the existing Hodge-weight projection. -/
def dbarCover {k : ℕ} (p : ℕ) (f : E → Alt k E) (x : E) : Alt (k+1) E :=
  boundedWeight p (extDeriv f x)

/-- The operator on covering coefficients agrees with the Dolbeault expression
in every native holomorphic bundle trivialization. -/
theorem dbarCover_eq_local {k : ℕ} (p : ℕ)
    (a : Section L χ (F := Alt k E)) (i : ComplexTorus L) {x : E} (hx : x ∈ (chart L i).target) :
    dbarCover p (coverLift L χ a) x = dbarCover p (localCoefficient L χ a i) x := by
  have he : localCoefficient L χ a i =ᶠ[𝓝 x] coverLift L χ a := by
    filter_upwards [(chart L i).open_target.mem_nhds hx] with y hy
    exact localCoefficient_eq_coverLift L χ a i y hy
  simp only [dbarCover, extDeriv]
  rw [he.fderiv_eq]

/-- Translation-equivariance of the actual projected exterior derivative.
This is the bundle-valued counterpart of the periodic derivative. -/
theorem dbarCover_equivariant {k : ℕ} (p : ℕ) (f : E → Alt k E)
    (hf : ContDiff ℝ ∞ f) (h : IsEquivariant L χ f) :
    IsEquivariant L χ (dbarCover p f) := by
  intro v x
  have hd := hf.differentiable (by simp)
  have heq : f ∘ (fun y => y + (v : E)) = scalar L χ v • f := funext (h v)
  have HD := (hd (x + (v : E))).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const (v : E))
  have HD' : HasFDerivAt (scalar L χ v • f) (fderiv ℝ f (x + (v : E))) x := by
    simpa only [id_eq, heq, ContinuousLinearMap.comp_id] using HD
  have hderiv : fderiv ℝ f (x + (v : E)) = scalar L χ v • fderiv ℝ f x := by
    rw [← HD'.fderiv, fderiv_const_smul (hd x)]
  unfold dbarCover extDeriv
  rw [hderiv, alternatizeUncurryFin_smul, map_smul]

/-- The projected derivative is additive on smooth covering coefficients. -/
theorem dbarCover_add {k : ℕ} (p : ℕ) (f g : E → Alt k E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dbarCover p (f+g) = dbarCover p f + dbarCover p g := by
  funext x
  rw [dbarCover, extDeriv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), map_add]
  rfl

/-- Complex scalar linearity uses the ordinary real derivative's scalar tower. -/
theorem dbarCover_smul {k : ℕ} (p : ℕ) (z : ℂ) (f : E → Alt k E)
    (hf : ContDiff ℝ ∞ f) :
    dbarCover p (z • f) = z • dbarCover p f := by
  funext x
  unfold dbarCover extDeriv
  rw [fderiv_const_smul (hf.differentiable (by simp) x), alternatizeUncurryFin_smul, map_smul]
  rfl

/-- The actual character-bundle Dolbeault operator is a single complex-linear
map on its native smooth type-section submodules. -/
def differential (p q : ℕ) :
    SmoothTypeForm L χ p q →ₗ[ℂ] SmoothTypeForm L χ p (q+1) := by
  let d (a : SmoothTypeForm L χ p q) : SmoothTypeForm L χ p (q+1) := by
    let f := coverLift L χ a.coeff
    have he := dbarCover_equivariant L χ p f a.smooth
      (coverLift_equivariant L χ a.coeff)
    refine ⟨ofCover L χ (dbarCover p f), ?_⟩
    change ContDiff ℝ ∞ (coverLift L χ (ofCover L χ (dbarCover p f))) ∧ _
    constructor
    · rw [coverLift_ofCover L χ _ he]
      exact ((boundedWeight (E := E) (k := (p+q)+1) p).restrictScalars ℝ).contDiff.comp
        (TruthMines.Core.AlgebraicGeometry.Hodge.DeRham.extDeriv_contDiff a.smooth)
    · rw [coverLift_ofCover L χ _ he]
      intro x
      rw [dbarCover, boundedWeight_eq]
      exact (K_split (extDeriv f x)).2 p
  have hd (a : SmoothTypeForm L χ p q) :
      coverLift L χ (d a).coeff = dbarCover p (coverLift L χ a.coeff) :=
    coverLift_ofCover L χ _ (dbarCover_equivariant L χ p _ a.smooth
      (coverLift_equivariant L χ a.coeff))
  refine { toFun := d, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply SmoothTypeForm.ext
    apply coverLift_injective L χ
    simp only [hd, SmoothTypeForm.coeff_add, coverLift_add]
    exact dbarCover_add p _ _ a.smooth b.smooth
  · intro z a
    apply SmoothTypeForm.ext
    apply coverLift_injective L χ
    simp only [hd, SmoothTypeForm.coeff_smul, coverLift_smul]
    exact dbarCover_smul p z _ a.smooth

/-- The linear differential in covering coefficients is the genuine local
projected exterior derivative. -/
@[simp] theorem coverLift_differential (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    coverLift L χ (differential L χ p q a).coeff =
      dbarCover p (coverLift L χ a.coeff) :=
  coverLift_ofCover L χ _ (dbarCover_equivariant L χ p _ a.smooth
    (coverLift_equivariant L χ a.coeff))

/-- The ordinary local Dolbeault differential squares to zero on the
cover without a compactness or full-lattice hypothesis. The existing
untwisted complex on the zero lattice is the cover itself. Thus this
uses its local exterior-derivative type splitting directly, rather
than requiring a Fourier expansion or a second proof of that identity. -/
theorem dbarCover_squared (p q : ℕ) (f : E → Alt (p+q) E)
    (hf : ContDiff ℝ ∞ f) (hK : ∀ x, K (f x) = weight (p+q) p • f x) :
    dbarCover p (dbarCover p f) = 0 := by
  let L₀ : Submodule ℤ E := ⊥
  let _ : DiscreteTopology L₀ := inferInstanceAs (DiscreteTopology (⊥ : Submodule ℤ E))
  let A : TorusSmoothForm L₀ (p+q) := TorusSmoothForm.ofPeriodic f hf (fun v hv x => by
    have hv0 : v = 0 := by simpa [L₀] using hv
    simp [hv0])
  have hA : A.lift = f := TorusSmoothForm.lift_ofPeriodic _ _ _
  let a : torusPureForms (k := p+q) L₀ p :=
    ⟨A, (mem_torusPureForms_iff L₀ p A).2 (by rw [hA]; exact hK)⟩
  have hl {r : ℕ} (c : TorusSmoothForm L₀ (p+r)) :
      (TorusDolbeault.dTypeMinus p c).lift = dbarCover p c.lift := by
    rw [TorusDolbeault.dTypeMinus_eq_projection, TorusDolbeault.lift_formWeightPart,
      TorusSmoothForm.lift_exteriorD]
    rfl
  have h := congrArg (fun c : torusPureForms (k := p+(q+2)) L₀ p => c.val.lift)
    (TorusDolbeault.differential_squared p q a)
  change (TorusDolbeault.differential p (q+1) (TorusDolbeault.differential p q a)).val.lift =
    (0 : TorusSmoothForm L₀ (p+(q+2))).lift at h
  rw [TorusDolbeault.differential_val, hl, TorusDolbeault.differential_val, hl,
    TorusSmoothForm.lift_zero] at h
  change dbarCover p (dbarCover p A.lift) = 0 at h
  rwa [hA] at h

/-- The actual bundle-valued differential squares to zero for every
discrete lattice and every unitary character, compact or not. -/
theorem differential_squared (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    differential L χ p (q+1) (differential L χ p q a) = 0 := by
  apply SmoothTypeForm.ext
  apply coverLift_injective L χ
  rw [coverLift_differential, coverLift_differential, SmoothTypeForm.coeff_zero, coverLift_zero]
  exact dbarCover_squared p q _ a.smooth a.pure

/-- For the trivial character, actual line-valued forms are precisely the
existing smooth pure torus forms, with their ordinary differential. -/
def trivialCharacterFormsEquiv (p q : ℕ) :
    SmoothTypeForm L (1 : Character L) p q ≃ₗ[ℂ] torusPureForms (k := p+q) L p := by
  have h1 (v : L) : scalar L (1 : Character L) v = 1 := by simp [scalar]
  let forward (a : SmoothTypeForm L (1 : Character L) p q) : TorusSmoothForm L (p+q) :=
    TorusSmoothForm.ofPeriodic (coverLift L 1 a.coeff) a.smooth (fun v hv x => by
      simpa [scalar] using coverLift_equivariant L 1 a.coeff ⟨v,hv⟩ x)
  have hF (a : SmoothTypeForm L (1 : Character L) p q) : (forward a).lift = coverLift L 1 a.coeff :=
    TorusSmoothForm.lift_ofPeriodic _ _ _
  let back (a : torusPureForms (k := p+q) L p) : SmoothTypeForm L (1 : Character L) p q := by
    have he : IsEquivariant L 1 a.val.lift := by
      intro v x
      rw [h1, one_smul]
      exact a.val.period (v:E) v.property x
    refine ⟨ofCover L 1 a.val.lift, ?_⟩
    change ContDiff ℝ ∞ (coverLift L 1 (ofCover L 1 a.val.lift)) ∧ _
    rw [coverLift_ofCover L 1 _ he]
    exact ⟨a.val.lift_contDiff, (mem_torusPureForms_iff L p a.val).1 a.property⟩
  have hB (a : torusPureForms (k := p+q) L p) :
      coverLift L 1 (back a).coeff = a.val.lift :=
    coverLift_ofCover L 1 _ (fun v x => by
      rw [h1, one_smul]
      exact a.val.period (v:E) v.property x)
  refine { toFun := fun a => ⟨forward a, (mem_torusPureForms_iff L p _).2 (by rw [hF]; exact a.pure)⟩
           invFun := back
           left_inv := fun a => ?_
           right_inv := fun a => ?_
           map_add' := fun a b => ?_
           map_smul' := fun z a => ?_ }
  · apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    change (forward (a+b)).lift = (forward a + forward b).lift
    rw [hF, TorusSmoothForm.lift_add, hF, hF, SmoothTypeForm.coeff_add, coverLift_add]
  · apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    change (forward (z • a)).lift = (z • forward a).lift
    rw [hF, TorusSmoothForm.lift_smul, hF, SmoothTypeForm.coeff_smul, coverLift_smul]
  · apply SmoothTypeForm.ext
    apply coverLift_injective L 1
    rw [hB]
    change (forward a).lift = coverLift L 1 a.coeff
    exact hF a
  · apply Subtype.ext
    apply TorusSmoothForm.ext_of_lift
    change (forward (back a)).lift = a.val.lift
    rw [hF, hB]

theorem trivialCharacterFormsEquiv_lift (p q : ℕ) (a : SmoothTypeForm L (1 : Character L) p q) :
    (trivialCharacterFormsEquiv L p q a).val.lift = coverLift L 1 a.coeff :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

theorem trivialCharacterFormsEquiv_differential (p q : ℕ)
    (a : SmoothTypeForm L (1 : Character L) p q) :
    trivialCharacterFormsEquiv L p (q+1) (differential L 1 p q a) =
      TorusDolbeault.differential p q (trivialCharacterFormsEquiv L p q a) := by
  apply Subtype.ext
  apply TorusSmoothForm.ext_of_lift
  rw [trivialCharacterFormsEquiv_lift, coverLift_differential,
    TorusDolbeault.differential_val, TorusDolbeault.dTypeMinus_eq_projection,
    TorusDolbeault.lift_formWeightPart,
    TorusSmoothForm.lift_exteriorD, trivialCharacterFormsEquiv_lift]
  rfl

/-- Exactness of the actual complex-linear character Dolbeault complex
in every bidegree, including a zero bottom kernel. -/
def UnitaryDolbeaultAcyclic : Prop :=
  ∀ p : ℕ,
    (∀ a : SmoothTypeForm L χ p 0, differential L χ p 0 a = 0 → a = 0) ∧
    ∀ (q : ℕ) (a : SmoothTypeForm L χ p (q+1)), differential L χ p (q+1) a = 0 →
      ∃ b : SmoothTypeForm L χ p q, differential L χ p q b = a


/-- Closed actual smooth type forms. -/
def unitaryDolbeaultClosed (p q : ℕ) : Submodule ℂ (SmoothTypeForm L χ p q) :=
  (differential L χ p q).ker

/-- The incoming differential with its image in the closed type forms. -/
def unitaryDolbeaultIncoming (p q : ℕ) :
    SmoothTypeForm L χ p q →ₗ[ℂ] unitaryDolbeaultClosed L χ p (q+1) :=
  (differential L χ p q).codRestrict _
    (fun a => differential_squared L χ p q a)

/-- Exact forms inside the actual closed submodule, zero at the bottom. -/
def unitaryDolbeaultExact (p : ℕ) : (q : ℕ) → Submodule ℂ (unitaryDolbeaultClosed L χ p q)
  | 0 => ⊥
  | q+1 => LinearMap.range (unitaryDolbeaultIncoming L χ p q)

/-- Genuine Dolbeault cohomology of the character bundle: closed sections
modulo the image of the preceding true differential. -/
abbrev UnitaryDolbeaultCohomology (p q : ℕ) :=
  @HasQuotient.Quotient ↥(unitaryDolbeaultClosed L χ p q) _
    (@Submodule.hasQuotient ℂ ↥(unitaryDolbeaultClosed L χ p q) (inferInstance : Ring ℂ)
      (unitaryDolbeaultClosed L χ p q).addCommGroup (unitaryDolbeaultClosed L χ p q).module)
    (unitaryDolbeaultExact L χ p q)


end
end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusUnitaryBundle
