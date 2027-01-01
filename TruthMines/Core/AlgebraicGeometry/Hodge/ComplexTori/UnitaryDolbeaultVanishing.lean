module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.UnitaryDolbeault
public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.ShiftedDolbeault
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dolbeault vanishing for nontrivial unitary character bundles

Full lattice characters admit real phase coordinates. Multiplying a
covering-frame section by the inverse character makes its coefficients
periodic. The actual bundle Dolbeault differential becomes the translated
Fourier differential; nontriviality of the character excludes resonance.

The vanishing statement is the unitary case of Kasuya, Proposition 2.4,
<https://arxiv.org/abs/1107.4761>, with the character condition identified
in Lemma 2.3 of that reference. The established Picard-zero vanishing
theorem is the zero-Hermitian-form case of Birkenhake–Lange, Complex
Abelian Varieties (2nd ed.), §3.5, Theorem 3.5.5, p. 64. The cotangent
bundle of a complex torus is trivial, explaining all holomorphic degrees.
Mumford, Abelian Varieties, §8(vii), p. 76 is the algebraic Picard-zero
case. We do not formalize the classification of all holomorphic line
bundles or a comparison with sheaf cohomology.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusUnitaryBundle

open TruthMines.Core.AlgebraicGeometry.Hodge
open TorusHodge TorusHodge.Spectral TorusDolbeault TorusDolbeaultModes TorusDolbeaultSymbols
open TorusFourierSynthesis TorusFourierWeights TorusShiftedDolbeault
open TorusLefschetzWedge ContinuousAlternatingMap
open scoped ContDiff BigOperators

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [Fintype ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (χ : Character L) (b : Module.Basis ι ℤ L)

/-- Coordinates of the lattice character, divided by a complete turn. -/
def phaseCoordinates : ι → ℝ := fun i =>
  Complex.arg (scalar L χ (b i)) / (2 * Real.pi)

private theorem realModeReal_basis (α : ι → ℝ) (i : ι) :
    realModeReal L b α (b i : E) = α i := by
  classical
  rw [realModeReal_apply]
  simp [Module.Basis.coord_apply, Module.Basis.ofZLatticeBasis_repr_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/-- The real logarithmic phase extends the original character on the entire lattice. -/
theorem phaseCoordinates_matches (v : L) :
    Complex.exp (realModeLinear L b (phaseCoordinates L χ b) v) = scalar L χ v := by
  let α := phaseCoordinates L χ b
  let θ : L →+ ℝ :=
    { toFun := fun u => 2 * Real.pi * realModeReal L b α (u : E)
      map_zero' := by simp
      map_add' := by intro u w; simp [mul_add] }
  let ch : L →+ Additive Circle :=
    { toFun := fun u => Additive.ofMul (χ (Multiplicative.ofAdd u))
      map_zero' := by change χ 1 = 1; exact map_one χ
      map_add' := by
        intro u w
        change χ (Multiplicative.ofAdd u * Multiplicative.ofAdd w) =
          χ (Multiplicative.ofAdd u) * χ (Multiplicative.ofAdd w)
        exact map_mul χ _ _ }
  have heq : Circle.expHom.comp θ = ch := by
    apply AddMonoidHom.toIntLinearMap_injective
    apply b.ext
    intro i
    change Circle.exp (2 * Real.pi * realModeReal L b α (b i : E)) =
      χ (Multiplicative.ofAdd (b i))
    rw [realModeReal_basis]
    have hangle : 2 * Real.pi * α i = Complex.arg (scalar L χ (b i)) := by
      dsimp [α, phaseCoordinates]
      field_simp [Real.pi_ne_zero]
    rw [hangle]
    exact Circle.exp_arg (χ (Multiplicative.ofAdd (b i)))
  rw [realModeLinear_exp]
  exact congrArg (fun u : Additive Circle => ((Additive.toMul u : Circle) : ℂ))
    (DFunLike.congr_fun heq v)

/-- A nontrivial character necessarily has a nonintegral phase coordinate. -/
theorem phaseCoordinates_nonresonant (hχ : χ ≠ 1) :
    ∃ j : ι, ∀ m : ℤ, phaseCoordinates L χ b j ≠ (m : ℝ) := by
  classical
  by_contra! h
  choose m hm using h
  obtain ⟨v,hv⟩ := (character_ne_one_iff L χ).1 hχ
  apply hv
  have hr : realModeReal L b (phaseCoordinates L χ b) (v : E) =
      ((∑ i, m i * b.repr v i : ℤ) : ℝ) := by
    rw [realModeReal_apply]
    push_cast
    simp only [hm, Module.Basis.coord_apply, Module.Basis.ofZLatticeBasis_repr_apply]
  rw [← phaseCoordinates_matches L χ b v, realModeLinear_exp, hr, Circle.exp_two_pi_mul_int]
  rfl

variable (α : ι → ℝ)

/-- The character on the covering space. -/
def phaseGauge (x : E) : ℂ := Complex.exp (realModeLinear L b α x)

/-- Its everywhere defined inverse. -/
def phaseGaugeInv (x : E) : ℂ := Complex.exp (-(realModeLinear L b α x))

theorem phaseGauge_add (x y : E) :
    phaseGauge L b α (x+y) = phaseGauge L b α x * phaseGauge L b α y := by
  simp [phaseGauge, Complex.exp_add]

theorem phaseGaugeInv_add (x y : E) :
    phaseGaugeInv L b α (x+y) = phaseGaugeInv L b α x * phaseGaugeInv L b α y := by
  simp [phaseGaugeInv, Complex.exp_add, mul_comm]

@[simp] theorem phaseGaugeInv_mul (x : E) :
    phaseGaugeInv L b α x * phaseGauge L b α x = 1 := by
  rw [phaseGaugeInv, phaseGauge, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

@[simp] theorem phaseGauge_mul_inv (x : E) :
    phaseGauge L b α x * phaseGaugeInv L b α x = 1 := by
  rw [mul_comm, phaseGaugeInv_mul]

theorem phaseGauge_ne_zero (x : E) : phaseGauge L b α x ≠ 0 :=
  Complex.exp_ne_zero _

theorem phaseGauge_smooth : ContDiff ℝ ∞ (phaseGauge L b α) :=
  Complex.contDiff_exp.comp (realModeLinear L b α).contDiff

theorem phaseGaugeInv_smooth : ContDiff ℝ ∞ (phaseGaugeInv L b α) :=
  Complex.contDiff_exp.comp ((realModeLinear L b α).contDiff.neg)

variable (hα : ∀ v : L, phaseGauge L b α v = scalar L χ v)
include hα

/-- Multiplication by the inverse phase descends an actual smooth bundle form
to an ordinary periodic form. -/
def untwist (p q : ℕ) (a : SmoothTypeForm L χ p q) : TorusSmoothForm L (p+q) :=
  TorusSmoothForm.ofPeriodic
    (fun x => phaseGaugeInv L b α x • coverLift L χ a.coeff x)
    ((phaseGaugeInv_smooth L b α).smul a.smooth)
    (fun v hv x => by
      let w : L := ⟨v,hv⟩
      have h := coverLift_equivariant L χ a.coeff w x
      change phaseGaugeInv L b α (x+v) • coverLift L χ a.coeff (x+v) = _
      rw [phaseGaugeInv_add, h, ← hα w]
      change (phaseGaugeInv L b α x * phaseGaugeInv L b α v) •
        (phaseGauge L b α v • coverLift L χ a.coeff x) = _
      rw [smul_smul, mul_assoc, phaseGaugeInv_mul, mul_one])

@[simp] theorem lift_untwist (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    (untwist L χ b α hα p q a).lift =
      fun x => phaseGaugeInv L b α x • coverLift L χ a.coeff x :=
  TorusSmoothForm.lift_ofPeriodic _ _ _

theorem untwist_pure (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    untwist L χ b α hα p q a ∈ torusPureForms L p := by
  apply (mem_torusPureForms_iff L p _).2
  intro x
  rw [lift_untwist]
  change K (phaseGaugeInv L b α x • coverLift L χ a.coeff x) =
    weight (p+q) p • (phaseGaugeInv L b α x • coverLift L χ a.coeff x)
  rw [map_smul, a.pure, smul_comm]

/-- Recover the original covering coefficient, not merely its cohomology class. -/
theorem gauge_untwist (p q : ℕ) (a : SmoothTypeForm L χ p q) :
    (fun x => phaseGauge L b α x • (untwist L χ b α hα p q a).lift x) =
      coverLift L χ a.coeff := by
  funext x
  rw [lift_untwist, smul_smul, phaseGauge_mul_inv, one_smul]

theorem gauge_equivariant {k : ℕ} (a : TorusSmoothForm L k) :
    IsEquivariant L χ (fun x => phaseGauge L b α x • a.lift x) := by
  intro v x
  change phaseGauge L b α (x+(v:E)) • a.lift (x+(v:E)) =
    scalar L χ v • (phaseGauge L b α x • a.lift x)
  rw [phaseGauge_add, a.period (v:E) v.property, hα v, mul_smul, smul_comm]

/-- The forward character phase takes a genuine periodic type form to
the corresponding smooth form in the line bundle. -/
def retwist (p q : ℕ) (a : TorusSmoothForm L (p+q)) (ha : a ∈ torusPureForms L p) :
    SmoothTypeForm L χ p q := by
  let f := fun x => phaseGauge L b α x • a.lift x
  have h := gauge_equivariant L χ b α hα a
  refine ⟨ofCover L χ f, ?_⟩
  change ContDiff ℝ ∞ (coverLift L χ (ofCover L χ f)) ∧ _
  constructor
  · rw [coverLift_ofCover L χ _ h]
    exact (phaseGauge_smooth L b α).smul a.lift_contDiff
  · rw [coverLift_ofCover L χ _ h]
    intro x
    change K (phaseGauge L b α x • a.lift x) =
      weight (p+q) p • (phaseGauge L b α x • a.lift x)
    rw [map_smul, (mem_torusPureForms_iff L p a).1 ha x, smul_comm]

@[simp] theorem coverLift_retwist (p q : ℕ) (a : TorusSmoothForm L (p+q))
    (ha : a ∈ torusPureForms L p) :
    coverLift L χ (retwist L χ b α hα p q a ha).coeff =
      fun x => phaseGauge L b α x • a.lift x :=
  coverLift_ofCover L χ _ (gauge_equivariant L χ b α hα a)

omit χ hα in
/-- Actual connection identity in the covering frame. The Leibniz rule
for the scalar phase gives the antiholomorphic shifted symbol. -/
theorem dbarCover_gauge {k : ℕ} (p : ℕ) (hp : p ≤ k)
    (a : TorusSmoothForm L k) (ha : a ∈ torusPureForms L p) (x : E) :
    dbarCover p (fun y => phaseGauge L b α y • a.lift y) x =
      phaseGauge L b α x • (shiftedDifferential L b α p a).lift x := by
  let l := realModeLinear L b α
  have hphase : HasFDerivAt (phaseGauge L b α) (phaseGauge L b α x • l) x :=
    l.hasFDerivAt.cexp
  have hD := hphase.smul ((a.lift_contDiff.differentiable (by simp) x).hasFDerivAt)
  have hsmul : (phaseGauge L b α x • l).smulRight (a.lift x) =
      phaseGauge L b α x • l.smulRight (a.lift x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      smul_eq_mul, mul_smul]
  have hD' : HasFDerivAt (fun y => phaseGauge L b α y • a.lift y)
      (phaseGauge L b α x • fderiv ℝ a.lift x +
        (phaseGauge L b α x • l).smulRight (a.lift x)) x := hD
  rw [dbarCover, extDeriv, hD'.fderiv, hsmul, alternatizeUncurryFin_add,
    alternatizeUncurryFin_smul, alternatizeUncurryFin_smul, map_add, map_smul, map_smul]
  change phaseGauge L b α x • boundedWeight p (extDeriv a.lift x) +
    phaseGauge L b α x • boundedWeight p (leftWedge l (a.lift x)) = _
  rw [boundedWeight_wedgeOne p hp l _ ((mem_torusPureForms_iff L p a).1 ha x)]
  rw [shiftedDifferential, TorusSmoothForm.lift_add, Pi.add_apply,
    dTypeMinus_eq_projection, lift_formWeightPart, Function.comp_apply,
    TorusSmoothForm.lift_exteriorD, lift_wedgeOneForm, smul_add]
  rfl

private theorem untwist_closed (p q : ℕ) (a : SmoothTypeForm L χ p q)
    (h : dbarCover p (coverLift L χ a.coeff) = 0) :
    shiftedDifferential L b α p (untwist L χ b α hα p q a) = 0 := by
  apply TorusSmoothForm.ext_of_lift
  rw [TorusSmoothForm.lift_zero]
  funext x
  have he := dbarCover_gauge L b α p (by omega : p ≤ p+q)
    (untwist L χ b α hα p q a) (untwist_pure L χ b α hα p q a) x
  rw [gauge_untwist L χ b α hα p q a, h, Pi.zero_apply] at he
  exact (smul_eq_zero.1 he.symm).resolve_left (phaseGauge_ne_zero L b α x)

/-- All-bidegree acyclicity in the actual character bundle for any
nonresonant covering phase. -/
theorem unitaryDolbeaultAcyclic_with_phase (j : ι) (hn : ∀ m : ℤ, α j ≠ (m : ℝ)) :
    UnitaryDolbeaultAcyclic L χ := by
  intro p
  constructor
  · intro a ha
    have h : dbarCover p (coverLift L χ a.coeff) = 0 := by
      rw [← coverLift_differential, ha, SmoothTypeForm.coeff_zero, coverLift_zero]
    have hA : untwist L χ b α hα p 0 a = 0 :=
      shifted_bottom_zero L b α j hn p _ (untwist_pure L χ b α hα p 0 a)
        (untwist_closed L χ b α hα p 0 a h)
    have he := gauge_untwist L χ b α hα p 0 a
    rw [hA, TorusSmoothForm.lift_zero] at he
    have hz : coverLift L χ a.coeff = 0 := by
      rw [← he]
      funext x
      change phaseGauge L b α x • (0 : Alt p E) = 0
      exact _root_.smul_zero (A := Alt p E) (phaseGauge L b α x)
    apply SmoothTypeForm.ext
    apply coverLift_injective L χ
    rw [hz, SmoothTypeForm.coeff_zero, coverLift_zero]
  · intro q a ha
    have h : dbarCover p (coverLift L χ a.coeff) = 0 := by
      rw [← coverLift_differential, ha, SmoothTypeForm.coeff_zero, coverLift_zero]
    obtain ⟨c,hc,hD⟩ := shifted_exact L b α j hn p (by omega : p ≤ p+q)
      (untwist L χ b α hα p (q+1) a) (untwist_pure L χ b α hα p (q+1) a)
      (untwist_closed L χ b α hα p (q+1) a h)
    refine ⟨retwist L χ b α hα p q c hc, SmoothTypeForm.ext ?_⟩
    apply coverLift_injective L χ
    rw [coverLift_differential, coverLift_retwist]
    funext x
    rw [dbarCover_gauge L b α p (by omega : p ≤ p+q) c hc x, hD]
    exact congrFun (gauge_untwist L χ b α hα p (q+1) a) x

omit hα in
/-- The compact complex torus's true unitary-character Dolbeault complex.
Nontriviality is essential: at the trivial character even its degree-zero
constant sections need not vanish. -/
theorem unitaryDolbeaultAcyclic (hχ : χ ≠ 1) :
    UnitaryDolbeaultAcyclic L χ := by
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let α := phaseCoordinates L χ b
  obtain ⟨j,hj⟩ := phaseCoordinates_nonresonant L χ b hχ
  exact unitaryDolbeaultAcyclic_with_phase L χ b α
    (phaseCoordinates_matches L χ b) j hj

omit hα in
theorem unitaryDolbeaultExact_eq_top (hχ : χ ≠ 1) (p q : ℕ) :
    unitaryDolbeaultExact L χ p q = ⊤ := by
  obtain ⟨h0,hs⟩ := unitaryDolbeaultAcyclic L χ hχ p
  apply top_unique
  intro a _
  cases q with
  | zero =>
      change a ∈ (⊥ : Submodule ℂ (unitaryDolbeaultClosed L χ p 0))
      rw [Submodule.mem_bot]
      exact Subtype.ext (h0 a.val a.property)
  | succ q =>
      obtain ⟨c,hc⟩ := hs q a.val a.property
      exact ⟨c, Subtype.ext hc⟩

-- Keep the generic quotient instance comparison independent of the large
-- bundle differential underlying the particular closed-form submodule.
omit hα in
private theorem quotient_subsingleton_of_top {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) (h : S = ⊤) :
    Subsingleton (Quotient (@Submodule.quotientRel ℂ M _ _ _ S)) :=
  (@Submodule.Quotient.subsingleton_iff ℂ M _ _ _ S).2 h

omit hα in
/-- All genuine smooth Dolbeault cohomology groups of a nontrivial
unitary character line bundle on the full torus are zero. -/
theorem unitaryDolbeaultCohomology_subsingleton (hχ : χ ≠ 1) (p q : ℕ) :
    Subsingleton (UnitaryDolbeaultCohomology L χ p q) :=
  @quotient_subsingleton_of_top ↥(unitaryDolbeaultClosed L χ p q)
    (unitaryDolbeaultClosed L χ p q).addCommGroup (unitaryDolbeaultClosed L χ p q).module
    (unitaryDolbeaultExact L χ p q) (unitaryDolbeaultExact_eq_top L χ hχ p q)

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusUnitaryBundle
