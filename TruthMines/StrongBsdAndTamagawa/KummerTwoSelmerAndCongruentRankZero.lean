module

public import TruthMines.StrongBsdAndTamagawa.MordellWeilDescentAndTamagawa
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Squarefree

/-!
# Quadratic Kummer Cohomology Over `CharZero` Fields, Complete-`2`-Torsion `2`-Selmer Identification, and Unconditional `#Sel₂ = 4`, `Ш[2] = 0`, `rank = 0` on the Congruent Curve Family

Advances Pillar B (`TruthMines.StrongBsdAndTamagawa`) directly along the core arithmetic route to
`StrongBsdFor W` (`0 sorry`):

* **Section 1 (`QuadraticKummerCohomologyOverCharZero`)**:
  - Clean-room additive square-class group `FieldSquareClass K` (`Kˣ ⧸ (Kˣ)²`) and functoriality
    `mapFieldSquareClassHom (f : K →+* L)` for arbitrary fields.
  - Explicit Galois-equivariant algebraic-closure lift `algClosureMapOfRingHom (f : K →+* L)`
    intertwining `Field.absoluteGaloisGroup.map f`.
  - `quadraticKummerCohomologyEquiv`: canonical additive isomorphism
    `FieldSquareClass K ≃+ continuousCohomology 1 (trivialZMod2TopRep K)` for every characteristic-`0`
    field `K : Type`, together with naturality under field homomorphisms `f : K →+* L`.
* **Section 2 (`CompleteTwoTorsionTwoSelmerIdentification`)**:
  - Complete-`2`-torsion rational Weierstrass family `cubicTwoTorsionCurve e₁ e₂ e₃`
    (`y² = (x - e₁)(x - e₂)(x - e₃)` for pairwise distinct `e₁, e₂, e₃ : ℚ`), explicit `G_ℚ`-trivial
    `2`-torsion decomposition `W[2](ℚ̄) ≃+ ZMod 2 × ZMod 2`, and cohomological identification
    `H¹_cont(G_ℚ, W[2](ℚ̄)) ≃+ FieldSquareClass ℚ × FieldSquareClass ℚ`.
  - Universal polynomial halving theorem computing `globalKummerHom W two_pos P` on every rational
    point `P ∈ W(ℚ)` and proving that every `s ∈ ellipticSelmer W two_pos` restricts at every place
    `v : RatPlace` (`ℝ` and `ℚ_[p]`) into the classical local square-class Kummer image of
    `(W.toAffine.baseChange (ratCompletion v)).Point`.
* **Section 3 (`UnconditionalTwoSelmerAndRankZeroCongruentFamily`)**:
  - Unconditional `#Sel₂ = 4`, `Ш(W/ℚ)[2] = 0`, `padicValNat 2 (shaCard W) = 0`,
    `IsMordellWeilBasisModTorsion W ![]`, `bsdRegulator W ![] = 1`, and
    `∀ Q : W.toAffine.Point, IsOfFinAddOrder Q` for `congruentCurve` (`y² = x³ - x`) and for the
    infinite prime congruent-number family `primeCongruentCurve p` (`y² = x³ - p² x` for every
    rational prime `p` with `p % 8 = 3`), discharging the rank-`0` Mordell–Weil hypothesis of
    `ArchimedeanBsdAssembly.analyticBsdData_rank_zero_of_cuspForm_period`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Quadratic Kummer Cohomology `Kˣ / (Kˣ)² ≃+ H¹_cont(G_K, ℤ/2ℤ)` Over `CharZero` Fields -/

section QuadraticKummerCohomologyOverCharZero

theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- Canonical algebraic-closure ring homomorphism `AlgebraicClosure K →+* AlgebraicClosure L`
attached to a field homomorphism `f : K →+* L`, chosen via the exact `IsAlgClosed.lift` instance
used inside `Field.absoluteGaloisGroup.map f`. -/
def algClosureMapOfRingHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  haveI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  (@IsAlgClosed.lift (AlgebraicClosure L) _ _ K _ _ (AlgebraicClosure K) _ _ _ _ _ _ _).toRingHom

theorem algClosureMapOfRingHom_comm_algebraMap {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (a : K) :
    algClosureMapOfRingHom f (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (f a) := by
  let _ : Algebra K L := f.toAlgebra
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  exact liftHom.commutes a

/-- `algClosureMapOfRingHom f` intertwines the induced continuous homomorphism
`Field.absoluteGaloisGroup.map f : G_L →ₜ* G_K` on algebraic closures. -/
theorem algClosureMapOfRingHom_comm_galois {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algClosureMapOfRingHom f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) =
      σ.toAlgHom (algClosureMapOfRingHom f x) := by
  let _ : Algebra K L := f.toAlgebra
  have _ : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).mpr f.injective
  let liftHom : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := liftHom.toRingHom.toAlgebra
  have _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
    IsScalarTower.of_algebraMap_eq (fun a ↦ (liftHom.commutes a).symm)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (AlgebraicClosure K) x

/-- Subgroup `(Kˣ)²` of squares in the multiplicative group `Kˣ` of a field `K`. -/
def squareSubgroup (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {u : Kˣ | ∃ v : Kˣ, v ^ 2 = u}
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦ ⟨v₁ * v₂, by rw [mul_pow, hv₁, hv₂]⟩
  inv_mem' := fun ⟨v, hv⟩ ↦ ⟨v⁻¹, by rw [inv_pow, hv]⟩

/-- First-class additive group wrapper around the multiplicative square-class quotient
`Kˣ ⧸ squareSubgroup K`. -/
@[ext]
structure FieldSquareClass (K : Type*) [Field K] where
  /-- Underlying multiplicative coset in `Kˣ ⧸ squareSubgroup K`. -/
  toQuot : Kˣ ⧸ squareSubgroup K

instance instZeroFieldSquareClass (K : Type*) [Field K] : Zero (FieldSquareClass K) := ⟨⟨1⟩⟩
instance instAddFieldSquareClass (K : Type*) [Field K] : Add (FieldSquareClass K) :=
  ⟨fun x y ↦ ⟨x.toQuot * y.toQuot⟩⟩
instance instNegFieldSquareClass (K : Type*) [Field K] : Neg (FieldSquareClass K) :=
  ⟨fun x ↦ ⟨x.toQuot⁻¹⟩⟩
instance instSubFieldSquareClass (K : Type*) [Field K] : Sub (FieldSquareClass K) :=
  ⟨fun x y ↦ ⟨x.toQuot / y.toQuot⟩⟩

@[simp] theorem FieldSquareClass.toQuot_zero (K : Type*) [Field K] :
    (0 : FieldSquareClass K).toQuot = 1 := rfl
@[simp] theorem FieldSquareClass.toQuot_add {K : Type*} [Field K] (x y : FieldSquareClass K) :
    (x + y).toQuot = x.toQuot * y.toQuot := rfl
@[simp] theorem FieldSquareClass.toQuot_neg {K : Type*} [Field K] (x : FieldSquareClass K) :
    (-x).toQuot = x.toQuot⁻¹ := rfl
@[simp] theorem FieldSquareClass.toQuot_sub {K : Type*} [Field K] (x y : FieldSquareClass K) :
    (x - y).toQuot = x.toQuot / y.toQuot := rfl

instance instAddCommGroupFieldSquareClass (K : Type*) [Field K] :
    AddCommGroup (FieldSquareClass K) where
  nsmul n x := ⟨x.toQuot ^ n⟩
  zsmul n x := ⟨x.toQuot ^ n⟩
  add_assoc x y z := FieldSquareClass.ext (mul_assoc x.toQuot y.toQuot z.toQuot)
  zero_add x := FieldSquareClass.ext (one_mul x.toQuot)
  add_zero x := FieldSquareClass.ext (mul_one x.toQuot)
  nsmul_zero x := FieldSquareClass.ext (pow_zero x.toQuot)
  nsmul_succ n x := FieldSquareClass.ext (pow_succ x.toQuot n)
  sub_eq_add_neg x y := FieldSquareClass.ext (div_eq_mul_inv x.toQuot y.toQuot)
  zsmul_zero' x := FieldSquareClass.ext (zpow_zero x.toQuot)
  zsmul_succ' n x := FieldSquareClass.ext (by
    show x.toQuot ^ ((n.succ : ℕ) : ℤ) = x.toQuot ^ (n : ℤ) * x.toQuot
    rw [Nat.cast_succ, zpow_add_one])
  zsmul_neg' n x := FieldSquareClass.ext (zpow_negSucc x.toQuot n)
  neg_add_cancel x := FieldSquareClass.ext (inv_mul_cancel x.toQuot)
  add_comm x y := FieldSquareClass.ext (mul_comm x.toQuot y.toQuot)

/-- Additive square-class element `[a] ∈ FieldSquareClass K` attached to `a ≠ 0` in `K`. -/
def fieldSquareClassOf (K : Type*) [Field K] {a : K} (ha : a ≠ 0) :
    FieldSquareClass K :=
  ⟨QuotientGroup.mk (Units.mk0 a ha)⟩

@[simp] theorem fieldSquareClassOf_toQuot (K : Type*) [Field K] {a : K} (ha : a ≠ 0) :
    (fieldSquareClassOf K ha).toQuot = QuotientGroup.mk (Units.mk0 a ha) := rfl

theorem fieldSquareClassOf_one (K : Type*) [Field K] :
    fieldSquareClassOf K (one_ne_zero : (1 : K) ≠ 0) = 0 := by
  apply FieldSquareClass.ext
  simp [Units.mk0_one]

theorem fieldSquareClassOf_eq_zero_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    fieldSquareClassOf K ha = 0 ↔ ∃ r : K, r ^ 2 = a := by
  rw [FieldSquareClass.ext_iff, fieldSquareClassOf_toQuot, FieldSquareClass.toQuot_zero,
    QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.1, by simpa [Units.ext_iff] using hv⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hr
      exact ha hr.symm
    exact ⟨Units.mk0 r hr0, Units.ext (by simpa using hr)⟩

theorem fieldSquareClassOf_mul {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldSquareClassOf K (mul_ne_zero ha hb) =
      fieldSquareClassOf K ha + fieldSquareClassOf K hb := by
  apply FieldSquareClass.ext
  rw [fieldSquareClassOf_toQuot, FieldSquareClass.toQuot_add,
    fieldSquareClassOf_toQuot, fieldSquareClassOf_toQuot, ← QuotientGroup.mk_mul, Units.mk0_mul]

theorem fieldSquareClassOf_sq {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    fieldSquareClassOf K (pow_ne_zero 2 hr) = 0 :=
  (fieldSquareClassOf_eq_zero_iff (pow_ne_zero 2 hr)).mpr ⟨r, rfl⟩

theorem fieldSquareClassOf_mul_sq {K : Type*} [Field K] {a r : K} (ha : a ≠ 0) (hr : r ≠ 0) :
    fieldSquareClassOf K (mul_ne_zero ha (pow_ne_zero 2 hr)) = fieldSquareClassOf K ha := by
  rw [fieldSquareClassOf_mul ha (pow_ne_zero 2 hr), fieldSquareClassOf_sq hr, add_zero]

theorem fieldSquareClassOf_eq_iff {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    fieldSquareClassOf K ha = fieldSquareClassOf K hb ↔ ∃ r : K, r ≠ 0 ∧ a = b * r ^ 2 := by
  rw [FieldSquareClass.ext_iff, fieldSquareClassOf_toQuot, fieldSquareClassOf_toQuot,
    QuotientGroup.eq]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.1⁻¹, inv_ne_zero v.ne_zero, ?_⟩
    have hv_val : (v.1) ^ 2 = a⁻¹ * b := by
      simpa [Units.ext_iff] using hv
    have hv_ne : v.1 ≠ 0 := v.ne_zero
    have hb_eq : b = a * v.1 ^ 2 := by
      calc b = a * (a⁻¹ * b) := by field_simp
        _ = a * v.1 ^ 2 := by rw [hv_val]
    rw [hb_eq]
    field_simp
  · rintro ⟨r, hr0, hab⟩
    refine ⟨(Units.mk0 r hr0)⁻¹, Units.ext ?_⟩
    change (r⁻¹) ^ 2 = a⁻¹ * b
    rw [hab]
    field_simp

theorem two_nsmul_fieldSquareClass {K : Type*} [Field K] (x : FieldSquareClass K) :
    (2 : ℕ) • x = 0 := by
  rw [two_nsmul]
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
  apply FieldSquareClass.ext
  rw [FieldSquareClass.toQuot_add, FieldSquareClass.toQuot_zero, ← hu, ← sq,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨u, rfl⟩

theorem neg_fieldSquareClass_eq_self {K : Type*} [Field K] (x : FieldSquareClass K) :
    -x = x := by
  have h2 := two_nsmul_fieldSquareClass x
  rw [two_nsmul] at h2
  exact neg_eq_iff_add_eq_zero.mpr h2

/-- Functorial pushforward `FieldSquareClass K →+ FieldSquareClass L` along `f : K →+* L`. -/
def mapFieldSquareClassHom {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    FieldSquareClass K →+ FieldSquareClass L :=
  let qMap : (Kˣ ⧸ squareSubgroup K) →* (Lˣ ⧸ squareSubgroup L) :=
    QuotientGroup.map (squareSubgroup K) (squareSubgroup L) (Units.map f.toMonoidHom)
      (by
        rintro _ ⟨v, rfl⟩
        exact ⟨Units.map f.toMonoidHom v, (map_pow (Units.map f.toMonoidHom) v 2).symm⟩)
  { toFun := fun x ↦ ⟨qMap x.toQuot⟩
    map_zero' := FieldSquareClass.ext (by simp)
    map_add' := fun x y ↦ FieldSquareClass.ext (by simp [map_mul]) }

theorem mapFieldSquareClassHom_of {K L : Type*} [Field K] [Field L] (f : K →+* L)
    {a : K} (ha : a ≠ 0) :
    mapFieldSquareClassHom f (fieldSquareClassOf K ha) =
      fieldSquareClassOf L (show f a ≠ 0 from fun h ↦ ha ((map_eq_zero f).mp h)) := by
  apply FieldSquareClass.ext
  change QuotientGroup.mk (Units.map f.toMonoidHom (Units.mk0 a ha)) =
    QuotientGroup.mk (Units.mk0 (f a) _)
  congr 1
  ext
  rfl

/-- Trivial continuous `ℤ`-representation of `Field.absoluteGaloisGroup K` on discrete `ZMod 2`. -/
def trivialZMod2ContRep (K : Type*) [Field K] :
    ContRepresentation ℤ (Field.absoluteGaloisGroup K) (ZMod 2) where
  toMonoidHom :=
    { toFun := fun _ ↦ ContinuousLinearMap.id ℤ (ZMod 2)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- `TopRep ℤ (Field.absoluteGaloisGroup K)` object for trivial discrete `ZMod 2` (`K : Type`). -/
abbrev trivialZMod2TopRep (K : Type) [Field K] :
    TopRep ℤ (Field.absoluteGaloisGroup K) :=
  letI : TopologicalSpace ℤ := ⊥
  letI : DiscreteTopology ℤ := ⟨rfl⟩
  TopRep.of (trivialZMod2ContRep K)

theorem hasOpenStabilizers_trivialZMod2ContRep (K : Type*) [Field K] :
    HasOpenStabilizers (trivialZMod2ContRep K) := by
  intro a
  have huniv : {σ : Field.absoluteGaloisGroup K | trivialZMod2ContRep K σ a = a} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ rfl
  rw [huniv]
  exact isOpen_univ

theorem oneCoboundarySubgroup_trivialZMod2ContRep_eq_bot (K : Type*) [Field K] :
    OneCoboundarySubgroup (hasOpenStabilizers_trivialZMod2ContRep K) = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨a, rfl⟩
  change _ = (0 : ContinuousOneCocycle (trivialZMod2ContRep K))
  apply Subtype.ext; ext σ
  change a - a = 0
  exact sub_self a

/-- Given a nonzero element `s : AlgebraicClosure K` (`[CharZero K]`) whose square `s ^ 2` is fixed
by `G_K`, `kummerZMod2CocycleOfRoot s` is the continuous `1`-cocycle `G_K → ZMod 2` sending `σ` to
`0` if `σ s = s` and to `1` if `σ s = -s`. -/
def kummerZMod2CocycleOfRoot {K : Type*} [Field K] [CharZero K]
    (s : AlgebraicClosure K) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom (s ^ 2) = s ^ 2) :
    ContinuousOneCocycle (trivialZMod2ContRep K) := by
  let fn : Field.absoluteGaloisGroup K → ZMod 2 :=
    fun σ ↦ if σ.toAlgHom s = s then 0 else 1
  have hneg_ne : -s ≠ s := by
    intro h
    have h2 : (2 : AlgebraicClosure K) * s = 0 := by linear_combination -h
    exact (mul_ne_zero two_ne_zero hs_ne) h2
  have hdich : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom s = s ∨ σ.toAlgHom s = -s := by
    intro σ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hsq_fix σ]
  have hcont : Continuous fn := by
    rw [continuous_discrete_rng]
    intro z
    have hfix_open : IsOpen {σ : Field.absoluteGaloisGroup K | σ.toAlgHom s = s} :=
      isOpen_galois_fix_singleton s
    let S_sub : Subgroup (Field.absoluteGaloisGroup K) :=
      { carrier := {σ : Field.absoluteGaloisGroup K | σ.toAlgHom s = s}
        one_mem' := rfl
        mul_mem' := fun {σ τ} hσ hτ ↦ by
          change σ.toAlgHom (τ.toAlgHom s) = s; rw [hτ, hσ]
        inv_mem' := fun {σ} hσ ↦ by
          change (σ⁻¹).toAlgHom s = s
          have h1 : σ.toAlgHom ((σ⁻¹).toAlgHom s) = s := by
            change (σ * σ⁻¹).toAlgHom s = s; rw [mul_inv_cancel]; rfl
          exact σ.injective (h1.trans hσ.symm) }
    have hfix_closed : IsClosed {σ : Field.absoluteGaloisGroup K | σ.toAlgHom s = s} :=
      S_sub.isClosed_of_isOpen hfix_open
    rcases zmod2_eq_zero_or_one z with rfl | rfl
    · have hpre0 : fn ⁻¹' {(0 : ZMod 2)} = {σ | σ.toAlgHom s = s} := by
        ext σ; simp [fn]
      rw [hpre0]; exact hfix_open
    · have hpre1 : fn ⁻¹' {(1 : ZMod 2)} = {σ | σ.toAlgHom s = s}ᶜ := by
        ext σ; simp [fn]
      rw [hpre1]; exact hfix_closed.isOpen_compl
  refine ⟨⟨fn, hcont⟩, ?_⟩
  intro σ τ
  change fn (σ * τ) = fn σ + fn τ
  have hmul : (σ * τ).toAlgHom s = σ.toAlgHom (τ.toAlgHom s) := rfl
  rcases hdich σ with hσ | hσ <;> rcases hdich τ with hτ | hτ
  · have hστ : (σ * τ).toAlgHom s = s := by rw [hmul, hτ, hσ]
    simp [fn, hσ, hτ, hστ]
  · have hστ : (σ * τ).toAlgHom s = -s := by rw [hmul, hτ, map_neg, hσ]
    simp [fn, hσ, hτ, hστ, hneg_ne]
  · have hστ : (σ * τ).toAlgHom s = -s := by rw [hmul, hτ, hσ]
    simp [fn, hσ, hτ, hστ, hneg_ne]
  · have hστ : (σ * τ).toAlgHom s = s := by rw [hmul, hτ, map_neg, hσ, neg_neg]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [fn, hσ, hτ, hστ, hneg_ne, h11]

theorem kummerZMod2CocycleOfRoot_apply {K : Type*} [Field K] [CharZero K]
    (s : AlgebraicClosure K) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom (s ^ 2) = s ^ 2)
    (σ : Field.absoluteGaloisGroup K) :
    (kummerZMod2CocycleOfRoot s hs_ne hsq_fix).1 σ =
      if σ.toAlgHom s = s then 0 else 1 :=
  rfl

theorem kummerZMod2CocycleOfRoot_apply_sign {K : Type*} [Field K] [CharZero K]
    (s : AlgebraicClosure K) (hs_ne : s ≠ 0)
    (hsq_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom (s ^ 2) = s ^ 2)
    (σ : Field.absoluteGaloisGroup K) :
    σ.toAlgHom s =
      (-1 : AlgebraicClosure K) ^ ((kummerZMod2CocycleOfRoot s hs_ne hsq_fix).1 σ).val * s := by
  have hneg_ne : -s ≠ s := by
    intro h
    have h2 : (2 : AlgebraicClosure K) * s = 0 := by linear_combination -h
    exact (mul_ne_zero two_ne_zero hs_ne) h2
  have hdich : σ.toAlgHom s = s ∨ σ.toAlgHom s = -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hsq_fix σ]
  rw [kummerZMod2CocycleOfRoot_apply]
  rcases hdich with hσ | hσ
  · simp [hσ, ZMod.val_zero]
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hσ]
    simp [hneg_ne, hv1]

/-- Chosen square root in `AlgebraicClosure K` for `u : Kˣ`. -/
def chosenUnitSqrt {K : Type*} [Field K] (u : Kˣ) : AlgebraicClosure K :=
  Classical.choose (IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) u.1))

theorem chosenUnitSqrt_sq {K : Type*} [Field K] (u : Kˣ) :
    (chosenUnitSqrt u) ^ 2 = algebraMap K (AlgebraicClosure K) u.1 := by
  have h := Classical.choose_spec (IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) u.1))
  rw [sq]
  exact h.symm

theorem chosenUnitSqrt_ne_zero {K : Type*} [Field K] (u : Kˣ) :
    chosenUnitSqrt u ≠ 0 := by
  intro h0
  have hsq := chosenUnitSqrt_sq u
  rw [h0, zero_pow two_ne_zero] at hsq
  exact u.ne_zero ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp hsq.symm)

theorem chosenUnitSqrt_sq_fixed {K : Type*} [Field K] (u : Kˣ)
    (σ : Field.absoluteGaloisGroup K) :
    σ.toAlgHom ((chosenUnitSqrt u) ^ 2) = (chosenUnitSqrt u) ^ 2 := by
  rw [chosenUnitSqrt_sq u]
  exact σ.commutes u.1

/-- Quadratic Kummer map `Kˣ →* Multiplicative (ContinuousOneCocycle (trivialZMod2ContRep K))`
sending `u` to the sign character `σ ↦ σ(√u) / √u ∈ ZMod 2`. -/
def unitsToZMod2CocycleMulHom (K : Type*) [Field K] [CharZero K] :
    Kˣ →* Multiplicative (ContinuousOneCocycle (trivialZMod2ContRep K)) where
  toFun u := Multiplicative.ofAdd
    (kummerZMod2CocycleOfRoot (chosenUnitSqrt u) (chosenUnitSqrt_ne_zero u)
      (chosenUnitSqrt_sq_fixed u))
  map_one' := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0 : ContinuousOneCocycle _)
    congr 1
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    have hsq1 : (chosenUnitSqrt (1 : Kˣ)) ^ 2 = (1 : AlgebraicClosure K) ^ 2 := by
      rw [chosenUnitSqrt_sq 1, Units.val_one, map_one, one_pow]
    have hfix1 : σ.toAlgHom (chosenUnitSqrt (1 : Kˣ)) = chosenUnitSqrt (1 : Kˣ) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h1 | hn1
      · rw [h1, map_one]
      · rw [hn1, map_neg, map_one]
    simp [hfix1]
  map_mul' u v := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1
    apply Subtype.ext; ext σ
    let cu := (kummerZMod2CocycleOfRoot (chosenUnitSqrt u) (chosenUnitSqrt_ne_zero u)
      (chosenUnitSqrt_sq_fixed u)).1 σ
    let cv := (kummerZMod2CocycleOfRoot (chosenUnitSqrt v) (chosenUnitSqrt_ne_zero v)
      (chosenUnitSqrt_sq_fixed v)).1 σ
    let cuv := (kummerZMod2CocycleOfRoot (chosenUnitSqrt (u * v))
      (chosenUnitSqrt_ne_zero (u * v)) (chosenUnitSqrt_sq_fixed (u * v))).1 σ
    change cuv = cu + cv
    have hprod_sq : (chosenUnitSqrt (u * v)) ^ 2 = (chosenUnitSqrt u * chosenUnitSqrt v) ^ 2 := by
      rw [mul_pow, chosenUnitSqrt_sq (u * v), chosenUnitSqrt_sq u, chosenUnitSqrt_sq v,
        Units.val_mul, map_mul]
    have hu_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt u)
      (chosenUnitSqrt_ne_zero u) (chosenUnitSqrt_sq_fixed u) σ
    have hv_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt v)
      (chosenUnitSqrt_ne_zero v) (chosenUnitSqrt_sq_fixed v) σ
    have huv_s := kummerZMod2CocycleOfRoot_apply_sign (chosenUnitSqrt (u * v))
      (chosenUnitSqrt_ne_zero (u * v)) (chosenUnitSqrt_sq_fixed (u * v)) σ
    have hσ_uv : σ.toAlgHom (chosenUnitSqrt (u * v)) =
        ((-1 : AlgebraicClosure K) ^ cu.val * (-1 : AlgebraicClosure K) ^ cv.val) *
          chosenUnitSqrt (u * v) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hpos | hneg
      · rw [hpos, map_mul, hu_s, hv_s]; ring
      · rw [hneg, map_neg, map_mul, hu_s, hv_s]; ring
    have hsign_eq : (-1 : AlgebraicClosure K) ^ cuv.val =
        (-1 : AlgebraicClosure K) ^ cu.val * (-1 : AlgebraicClosure K) ^ cv.val := by
      apply mul_right_cancel₀ (chosenUnitSqrt_ne_zero (u * v))
      rw [← huv_s, hσ_uv]
    have hone_ne_neg : (1 : AlgebraicClosure K) ≠ -1 := by
      intro h
      have : (2 : AlgebraicClosure K) = 0 := by linear_combination h
      exact two_ne_zero this
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_eq_zero_or_one cu with hcu | hcu <;>
      rcases zmod2_eq_zero_or_one cv with hcv | hcv <;>
      rcases zmod2_eq_zero_or_one cuv with hcuv | hcuv <;>
      rw [hcu, hcv, hcuv] at hsign_eq ⊢
    · rfl
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, one_mul] at hsign_eq
      exact hone_ne_neg hsign_eq.symm
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, one_mul] at hsign_eq
      exact hone_ne_neg hsign_eq
    · rfl
    · exfalso; simp only [hv0, hv1, pow_zero, pow_one, mul_one] at hsign_eq
      exact hone_ne_neg hsign_eq
    · rfl
    · rfl
    · exfalso; simp only [hv1, pow_one, neg_mul, one_mul, neg_neg] at hsign_eq
      exact hone_ne_neg hsign_eq.symm

/-- Characterization of `unitsToZMod2CocycleMulHom K` via ANY square root `s` of `u` in
`AlgebraicClosure K`. -/
theorem unitsToZMod2CocycleMulHom_eq_of_sq {K : Type*} [Field K] [CharZero K]
    (u : Kˣ) (s : AlgebraicClosure K) (hs : s ^ 2 = algebraMap K (AlgebraicClosure K) u.1) :
    Multiplicative.toAdd (unitsToZMod2CocycleMulHom K u) =
      kummerZMod2CocycleOfRoot s
        (fun h0 ↦ u.ne_zero ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
          (by rw [← hs, h0, zero_pow two_ne_zero])))
        (fun σ ↦ by rw [hs]; exact σ.commutes u.1) := by
  have hrs_sq : (chosenUnitSqrt u) ^ 2 = s ^ 2 := (chosenUnitSqrt_sq u).trans hs.symm
  apply Subtype.ext; ext σ
  change (kummerZMod2CocycleOfRoot (chosenUnitSqrt u)
      (chosenUnitSqrt_ne_zero u) (chosenUnitSqrt_sq_fixed u)).1 σ =
    (kummerZMod2CocycleOfRoot s _ _).1 σ
  rw [kummerZMod2CocycleOfRoot_apply, kummerZMod2CocycleOfRoot_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hrs_sq with hpos | hneg
  · rw [hpos]
  · have hiff : σ.toAlgHom (-s) = -s ↔ σ.toAlgHom s = s := by
      rw [map_neg, neg_inj]
    rw [hneg]
    by_cases hσ : σ.toAlgHom s = s
    · simp [hσ]
    · simp [hσ]

/-- Kernel of `unitsToZMod2CocycleMulHom K` is precisely `(Kˣ)²`. -/
theorem unitsToZMod2CocycleMulHom_eq_one_iff {K : Type*} [Field K] [CharZero K] (u : Kˣ) :
    unitsToZMod2CocycleMulHom K u = 1 ↔ u ∈ squareSubgroup K := by
  change Multiplicative.toAdd (unitsToZMod2CocycleMulHom K u) = 0 ↔ u ∈ squareSubgroup K
  let r := chosenUnitSqrt u
  have hr_sq : r ^ 2 = algebraMap K (AlgebraicClosure K) u.1 := chosenUnitSqrt_sq u
  rw [unitsToZMod2CocycleMulHom_eq_of_sq u r hr_sq]
  constructor
  · intro h0
    have hfix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom r = r := by
      intro σ
      have hσ0 : (if σ.toAlgHom r = r then (0 : ZMod 2) else 1) = 0 :=
        congrArg (fun c : ContinuousOneCocycle (trivialZMod2ContRep K) ↦ c.1 σ) h0
      by_contra hne
      simp [hne] at hσ0
    obtain ⟨q, hq⟩ := mem_range_algebraMap_of_galois_fixed r hfix
    have hq_sq : q ^ 2 = u.1 := by
      apply (algebraMap K (AlgebraicClosure K)).injective
      rw [map_pow, hq, hr_sq]
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_pow two_ne_zero] at hq_sq
      exact u.ne_zero hq_sq.symm
    exact ⟨Units.mk0 q hq_ne, Units.ext (by simpa using hq_sq)⟩
  · rintro ⟨v, rfl⟩
    have hv_sq : (algebraMap K (AlgebraicClosure K) v.1) ^ 2 =
        algebraMap K (AlgebraicClosure K) ((v ^ 2 : Kˣ).1) := by
      rw [Units.val_pow_eq_pow_val, map_pow]
    rw [← unitsToZMod2CocycleMulHom_eq_of_sq (v ^ 2) r hr_sq,
      unitsToZMod2CocycleMulHom_eq_of_sq (v ^ 2) (algebraMap K (AlgebraicClosure K) v.1) hv_sq]
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    have hcomm : σ.toAlgHom (algebraMap K (AlgebraicClosure K) v.1) =
        algebraMap K (AlgebraicClosure K) v.1 := σ.commutes v.1
    simp [hcomm]

/-- Every degree-`2` field extension `L / K` in characteristic `0` is generated by a square root:
there exist `d : K` (`d ≠ 0`) and `β : L` such that `β ^ 2 = algebraMap K L d` and `{1, β}` spans
`L` over `K`. -/
theorem exists_sq_generator_of_finrank_two {K L : Type*} [Field K] [CharZero K] [Field L]
    [Algebra K L] (hfin : Module.finrank K L = 2) :
    ∃ (d : K) (_ : d ≠ 0) (β : L),
      β ^ 2 = algebraMap K L d ∧
      (∀ y : L, ∃ a b : K, y = algebraMap K L a + algebraMap K L b * β) := by
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hnot_surj : ¬ Function.Surjective (algebraMap K L) := by
    intro hsurj
    let e : K ≃ₗ[K] L := LinearEquiv.ofBijective (Algebra.linearMap K L)
      ⟨(algebraMap K L).injective, hsurj⟩
    have h1 : Module.finrank K L = 1 := by
      rw [← e.finrank_eq, Module.finrank_self]
    omega
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨α, hα_not⟩ := hnot_surj
  have hspan_of_not_mem : ∀ (γ : L), (∀ k : K, algebraMap K L k ≠ γ) →
      ∀ y : L, ∃ a b : K, y = algebraMap K L a + algebraMap K L b * γ := by
    intro γ hγ y
    let vec : Fin 3 → L := ![1, γ, y]
    have hnot_li : ¬ LinearIndependent K vec := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hfin] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hnot_li
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot_li
    have hsum3 : c 0 • (1 : L) + c 1 • γ + c 2 • y = 0 := by
      simpa [Fin.sum_univ_three, vec, add_assoc] using hc_sum
    have hsum_alg : algebraMap K L (c 0) + algebraMap K L (c 1) * γ +
        algebraMap K L (c 2) * y = 0 := by
      simpa [Algebra.smul_def] using hsum3
    have hc2_ne : c 2 ≠ 0 := by
      intro hc2
      rw [hc2, map_zero, zero_mul, add_zero] at hsum_alg
      by_cases hc1 : c 1 = 0
      · rw [hc1, map_zero, zero_mul, add_zero] at hsum_alg
        have hc0 : c 0 = 0 := (map_eq_zero (algebraMap K L)).mp hsum_alg
        fin_cases i₀
        · exact hi₀ hc0
        · exact hi₀ hc1
        · exact hi₀ hc2
      · have hγ_eq : algebraMap K L (-(c 0 / c 1)) = γ := by
          have hc1_alg : algebraMap K L (c 1) ≠ 0 :=
            fun h ↦ hc1 ((map_eq_zero (algebraMap K L)).mp h)
          rw [map_neg, map_div₀]
          apply mul_left_cancel₀ hc1_alg
          calc algebraMap K L (c 1) * -(algebraMap K L (c 0) / algebraMap K L (c 1))
              = -algebraMap K L (c 0) := by field_simp
            _ = algebraMap K L (c 1) * γ := by linear_combination -hsum_alg
        exact hγ (-(c 0 / c 1)) hγ_eq
    refine ⟨-(c 0 / c 2), -(c 1 / c 2), ?_⟩
    have hc2_alg : algebraMap K L (c 2) ≠ 0 :=
      fun h ↦ hc2_ne ((map_eq_zero (algebraMap K L)).mp h)
    rw [map_neg, map_neg, map_div₀, map_div₀]
    apply mul_left_cancel₀ hc2_alg
    calc algebraMap K L (c 2) * y
        = -(algebraMap K L (c 0) + algebraMap K L (c 1) * γ) := by
            linear_combination hsum_alg
      _ = algebraMap K L (c 2) *
            (-(algebraMap K L (c 0) / algebraMap K L (c 2)) +
              -(algebraMap K L (c 1) / algebraMap K L (c 2)) * γ) := by
            field_simp; ring
  obtain ⟨p, q, hpq⟩ := hspan_of_not_mem α hα_not (α ^ 2)
  let β : L := α - algebraMap K L (q / 2)
  have hβ_not : ∀ k : K, algebraMap K L k ≠ β := by
    intro k hk
    apply hα_not (k + q / 2)
    rw [map_add, hk]
    dsimp [β]
    ring
  let d : K := p + (q / 2) ^ 2
  have hβ_sq : β ^ 2 = algebraMap K L d := by
    dsimp [β, d]
    have h2 : (2 : L) ≠ 0 := two_ne_zero
    rw [map_add, map_pow, map_div₀, map_ofNat]
    calc (α - algebraMap K L q / 2) ^ 2
        = α ^ 2 - algebraMap K L q * α + (algebraMap K L q / 2) ^ 2 := by
            field_simp; ring
      _ = algebraMap K L p + (algebraMap K L q / 2) ^ 2 := by
            rw [hpq]; ring
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, map_zero] at hβ_sq
    have hβ0 : β = 0 := sq_eq_zero_iff.mp hβ_sq
    exact hβ_not 0 (by rw [map_zero, hβ0])
  exact ⟨d, hd_ne, β, hβ_sq, hspan_of_not_mem β hβ_not⟩

/-- Surjectivity of `unitsToZMod2CocycleMulHom K` for every `[Field K] [CharZero K]`:
every continuous homomorphism `G_K → ZMod 2` is the quadratic Kummer character of some `u : Kˣ`. -/
theorem unitsToZMod2CocycleMulHom_surjective (K : Type*) [Field K] [CharZero K] :
    Function.Surjective (unitsToZMod2CocycleMulHom K) := by
  intro c_mul
  set c : ContinuousOneCocycle (trivialZMod2ContRep K) := Multiplicative.toAdd c_mul
  have hc_hom : ∀ σ τ : Field.absoluteGaloisGroup K, c.1 (σ * τ) = c.1 σ + c.1 τ := c.2
  have hc_one : c.1 (1 : Field.absoluteGaloisGroup K) = 0 := by
    have h1 := hc_hom 1 1
    rw [mul_one] at h1
    exact add_left_cancel (h1.symm.trans (add_zero (c.1 1)).symm)
  by_cases hzero : c = 0
  · refine ⟨1, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [map_one, ← show c = Multiplicative.toAdd c_mul from rfl, hzero]
    rfl
  · have hex_ne : ∃ σ₀ : Field.absoluteGaloisGroup K, c.1 σ₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hzero
      apply Subtype.ext; ext σ
      exact hall σ
    obtain ⟨σ₀, hσ₀_ne⟩ := hex_ne
    have hσ₀_eq1 : c.1 σ₀ = 1 :=
      (zmod2_eq_zero_or_one (c.1 σ₀)).resolve_left hσ₀_ne
    let U : Subgroup Gal(AlgebraicClosure K / K) :=
      { carrier := {σ : Gal(AlgebraicClosure K / K) | c.1 σ = 0}
        one_mem' := hc_one
        mul_mem' := fun {σ τ} hσ hτ ↦ by
          let σ' : Field.absoluteGaloisGroup K := σ
          let τ' : Field.absoluteGaloisGroup K := τ
          have h := hc_hom σ' τ'
          rw [show c.1 σ' = 0 from hσ, show c.1 τ' = 0 from hτ, add_zero] at h
          exact h
        inv_mem' := fun {σ} hσ ↦ by
          let σ' : Field.absoluteGaloisGroup K := σ
          have h := hc_hom σ' σ'⁻¹
          rw [mul_inv_cancel, hc_one, show c.1 σ' = 0 from hσ, zero_add] at h
          exact h.symm }
    have hU_open : IsOpen (U : Set Gal(AlgebraicClosure K / K)) := by
      have hpre : (U : Set Gal(AlgebraicClosure K / K)) = c.1 ⁻¹' {(0 : ZMod 2)} := rfl
      rw [hpre]
      exact (isOpen_discrete {(0 : ZMod 2)}).preimage c.1.continuous
    have hU_nhds : (U : Set Gal(AlgebraicClosure K / K)) ∈ 𝓝 (1 : Gal(AlgebraicClosure K / K)) :=
      hU_open.mem_nhds U.one_mem
    rw [krullTopology_mem_nhds_one_iff K (AlgebraicClosure K)] at hU_nhds
    obtain ⟨E₀, hfinE₀, hE₀_sub⟩ := hU_nhds
    let F := IntermediateField.normalClosure K E₀ (AlgebraicClosure K)
    have _ : FiniteDimensional K F := normalClosure.is_finiteDimensional K E₀ (AlgebraicClosure K)
    have _ : Normal K F := normalClosure.normal K E₀ (AlgebraicClosure K)
    have _ : IsGalois K F := IsGalois.mk
    have hF_sub : (F.fixingSubgroup : Set Gal(AlgebraicClosure K / K)) ⊆ (U : Set _) := by
      intro σ hσ
      apply hE₀_sub
      intro y
      exact hσ ⟨y.1, IntermediateField.le_normalClosure E₀ y.2⟩
    let resF : Gal(AlgebraicClosure K / K) →* Gal(F / K) := AlgEquiv.restrictNormalHom F
    have hresF_surj : Function.Surjective resF :=
      AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
    have hker_sub : resF.ker ≤ U := by
      intro σ hσ
      apply hF_sub
      intro y
      have hy := AlgEquiv.restrictNormal_commutes σ F y
      change (resF σ y).1 = σ y.1 at hy
      have hres1 : resF σ = 1 := hσ
      rw [hres1] at hy
      exact hy.symm
    let H : Subgroup Gal(F / K) := U.map resF
    have hmem_H_iff : ∀ σ : Gal(AlgebraicClosure K / K), resF σ ∈ H ↔ c.1 σ = 0 := by
      intro σ
      constructor
      · rintro ⟨σ', hσ'_U, hEq⟩
        have hker : σ'⁻¹ * σ ∈ resF.ker := by
          change resF (σ'⁻¹ * σ) = 1
          rw [map_mul, map_inv, hEq, inv_mul_cancel]
        have hprod_U : σ ∈ U := by
          have : σ' * (σ'⁻¹ * σ) ∈ U := U.mul_mem hσ'_U (hker_sub hker)
          simpa using this
        exact hprod_U
      · intro hσ0
        exact ⟨σ, hσ0, rfl⟩
    have hH_index : H.index = 2 := by
      let τ₀ : Gal(F / K) := resF σ₀
      have hτ₀_not : τ₀ ∉ H := by
        rw [hmem_H_iff σ₀, hσ₀_eq1]
        exact one_ne_zero
      let f_coset : Bool → Gal(F / K) ⧸ H
        | false => QuotientGroup.mk 1
        | true => QuotientGroup.mk τ₀
      have hbij : Function.Bijective f_coset := by
        refine ⟨?_, ?_⟩
        · intro b₁ b₂ hb
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have h1 : (1 : Gal(F / K))⁻¹ * τ₀ ∈ H := QuotientGroup.eq.mp hb
            exact hτ₀_not (by simpa using h1)
          · exfalso
            have h1 : (1 : Gal(F / K))⁻¹ * τ₀ ∈ H := QuotientGroup.eq.mp hb.symm
            exact hτ₀_not (by simpa using h1)
          · rfl
        · intro q
          obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨σ, rfl⟩ := hresF_surj τ
          by_cases hσ0 : c.1 σ = 0
          · refine ⟨false, ?_⟩
            dsimp [f_coset]
            rw [QuotientGroup.eq, inv_one, one_mul]
            exact (hmem_H_iff σ).mpr hσ0
          · refine ⟨true, ?_⟩
            dsimp [f_coset]
            let σ' : Field.absoluteGaloisGroup K := σ
            have hσ1 : c.1 σ' = 1 :=
              (zmod2_eq_zero_or_one (c.1 σ')).resolve_left hσ0
            rw [QuotientGroup.eq]
            let σ₀_gal : Gal(AlgebraicClosure K / K) := σ₀
            change (resF σ₀_gal)⁻¹ * resF σ ∈ H
            rw [← map_inv, ← map_mul, hmem_H_iff (σ₀_gal⁻¹ * σ)]
            have hinv1 : c.1 σ₀⁻¹ = 1 := by
              have h := hc_hom σ₀ σ₀⁻¹
              rw [mul_inv_cancel, hc_one, hσ₀_eq1] at h
              rcases zmod2_eq_zero_or_one (c.1 σ₀⁻¹) with h0' | h1'
              · rw [h0'] at h; simp at h
              · exact h1'
            change c.1 (σ₀⁻¹ * σ') = 0
            rw [hc_hom, hinv1, hσ1]
            decide
      unfold Subgroup.index
      rw [← Nat.card_congr (Equiv.ofBijective f_coset hbij)]
      simp
    let L : IntermediateField K F := IntermediateField.fixedField H
    have hfin_LF : Module.finrank L F = Nat.card H :=
      IntermediateField.finrank_fixedField_eq_card H
    have hfin_KF : Module.finrank K F = Nat.card Gal(F / K) :=
      (IsGalois.card_aut_eq_finrank K F).symm
    have hcard_H_pos : 0 < Nat.card H := Nat.card_pos
    have hfin_KL : Module.finrank K L = 2 := by
      have hmul := Module.finrank_mul_finrank K L F
      have hind := Subgroup.index_mul_card H
      rw [hfin_LF, hfin_KF, ← hind, hH_index] at hmul
      exact Nat.mul_right_cancel hcard_H_pos hmul
    have hfix_L : L.fixingSubgroup = H := IntermediateField.fixingSubgroup_fixedField H
    obtain ⟨d, hd_ne, β, hβ_sq, hβ_span⟩ := exists_sq_generator_of_finrank_two hfin_KL
    let b : AlgebraicClosure K := algebraMap L (AlgebraicClosure K) β
    have hb_sq : b ^ 2 = algebraMap K (AlgebraicClosure K) (Units.mk0 d hd_ne).1 := by
      change (algebraMap L (AlgebraicClosure K) β) ^ 2 = algebraMap K (AlgebraicClosure K) d
      rw [← map_pow, hβ_sq, ← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
    refine ⟨Units.mk0 d hd_ne, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [unitsToZMod2CocycleMulHom_eq_of_sq (Units.mk0 d hd_ne) b hb_sq]
    apply Subtype.ext; ext σ
    rw [kummerZMod2CocycleOfRoot_apply]
    have hb_fix_iff : σ.toAlgHom b = b ↔ c.1 σ = 0 := by
      rw [← hmem_H_iff σ, ← hfix_L]
      have hcomm : σ.toAlgHom b = ((resF σ) β.1 : AlgebraicClosure K) :=
        (AlgEquiv.restrictNormal_commutes σ F β.1).symm
      rw [hcomm]
      constructor
      · intro hEq
        have hβ_eq : (resF σ) β.1 = β.1 := Subtype.ext hEq
        intro y
        obtain ⟨k₁, k₂, hy⟩ := hβ_span y
        have hy_val : y.1 = algebraMap K F k₁ + algebraMap K F k₂ * β.1 :=
          congrArg Subtype.val hy
        change (resF σ) y.1 = y.1
        rw [hy_val, map_add, map_mul, (resF σ).commutes k₁, (resF σ).commutes k₂, hβ_eq]
      · intro hmem
        exact congrArg Subtype.val (hmem β)
    change (if σ.toAlgHom b = b then (0 : ZMod 2) else 1) = c.1 σ
    by_cases hσ0 : c.1 σ = 0
    · have hfix : σ.toAlgHom b = b := hb_fix_iff.mpr hσ0
      rw [hσ0]; simp [hfix]
    · have hnfix : σ.toAlgHom b ≠ b := mt hb_fix_iff.mp hσ0
      have hσ1 : c.1 σ = 1 := (zmod2_eq_zero_or_one (c.1 σ)).resolve_left hσ0
      rw [hσ1]; simp [hnfix]

/-- Induced additive isomorphism
`FieldSquareClass K ≃+ ContinuousOneCocycle (trivialZMod2ContRep K)`
for every characteristic-`0` field `K`. -/
def fieldSquareClassEquivZMod2Cocycle (K : Type*) [Field K] [CharZero K] :
    FieldSquareClass K ≃+ ContinuousOneCocycle (trivialZMod2ContRep K) := by
  let liftMul :
      (Kˣ ⧸ squareSubgroup K) →* Multiplicative (ContinuousOneCocycle (trivialZMod2ContRep K)) :=
    QuotientGroup.lift (squareSubgroup K) (unitsToZMod2CocycleMulHom K)
      (fun u hu ↦ (unitsToZMod2CocycleMulHom_eq_one_iff u).mpr hu)
  let hom : FieldSquareClass K →+ ContinuousOneCocycle (trivialZMod2ContRep K) :=
    { toFun := fun x ↦ Multiplicative.toAdd (liftMul x.toQuot)
      map_zero' := by
        rw [FieldSquareClass.toQuot_zero, map_one]; rfl
      map_add' := fun x y ↦ by
        rw [FieldSquareClass.toQuot_add, map_mul]; rfl }
  refine AddEquiv.ofBijective hom ⟨?_, ?_⟩
  · intro x₁ x₂ h12
    rw [← sub_eq_zero] at h12 ⊢
    rw [← map_sub] at h12
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (x₁ - x₂).toQuot
    have hu1 : unitsToZMod2CocycleMulHom K u = 1 := by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (liftMul (QuotientGroup.mk u)) = 0
      rw [hu]; exact h12
    have hmem : u ∈ squareSubgroup K := (unitsToZMod2CocycleMulHom_eq_one_iff u).mp hu1
    apply FieldSquareClass.ext
    rw [FieldSquareClass.toQuot_zero, ← hu, QuotientGroup.eq_one_iff]
    exact hmem
  · intro c
    obtain ⟨u, hu⟩ := unitsToZMod2CocycleMulHom_surjective K (Multiplicative.ofAdd c)
    refine ⟨⟨QuotientGroup.mk u⟩, ?_⟩
    change Multiplicative.toAdd (unitsToZMod2CocycleMulHom K u) = c
    rw [hu]; rfl

theorem fieldSquareClassEquivZMod2Cocycle_of_sq {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (s : AlgebraicClosure K)
    (hs : s ^ 2 = algebraMap K (AlgebraicClosure K) a) :
    fieldSquareClassEquivZMod2Cocycle K (fieldSquareClassOf K ha) =
      kummerZMod2CocycleOfRoot s
        (fun h0 ↦ ha ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
          (by rw [← hs, h0, zero_pow two_ne_zero])))
        (fun σ ↦ by rw [hs]; exact σ.commutes a) :=
  unitsToZMod2CocycleMulHom_eq_of_sq (Units.mk0 a ha) s hs

/-- **Quadratic Kummer Cohomology Theorem Over `CharZero` Fields (`K : Type`)**:
For every field `K : Type` of characteristic `0`, `FieldSquareClass K` (`Kˣ / (Kˣ)²`) is
canonically isomorphic to `continuousCohomology 1 (trivialZMod2TopRep K)` (`H¹_cont(G_K, ℤ/2ℤ)`). -/
def quadraticKummerCohomologyEquiv (K : Type) [Field K] [CharZero K] :
    FieldSquareClass K ≃+
      (letI : TopologicalSpace ℤ := ⊥; continuousCohomology 1 (trivialZMod2TopRep K)) := by
  let hρ := hasOpenStabilizers_trivialZMod2ContRep K
  let quotBotEquiv : ContinuousOneCocycle (trivialZMod2ContRep K) ≃+
      (ContinuousOneCocycle (trivialZMod2ContRep K) ⧸ OneCoboundarySubgroup hρ) :=
    AddEquiv.ofBijective (QuotientAddGroup.mk' (OneCoboundarySubgroup hρ))
      ⟨by
        intro c₁ c₂ h12
        rw [← sub_eq_zero] at h12 ⊢
        rw [← map_sub] at h12
        change QuotientAddGroup.mk (c₁ - c₂) = 0 at h12
        rw [QuotientAddGroup.eq_zero_iff, oneCoboundarySubgroup_trivialZMod2ContRep_eq_bot K] at h12
        exact h12,
       QuotientAddGroup.mk_surjective⟩
  exact (fieldSquareClassEquivZMod2Cocycle K).trans
    (quotBotEquiv.trans (continuousCohomologyOneEquiv hρ).symm)

/-- Naturality of `fieldSquareClassEquivZMod2Cocycle` under any field homomorphism `f : K →+* L`:
pulling back a `ZMod 2` cocycle along `Field.absoluteGaloisGroup.map f` corresponds to
`mapFieldSquareClassHom f`. -/
theorem fieldSquareClassEquivZMod2Cocycle_naturality {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →+* L) (x : FieldSquareClass K)
    (σ : Field.absoluteGaloisGroup L) :
    (fieldSquareClassEquivZMod2Cocycle L (mapFieldSquareClassHom f x)).1 σ =
      (fieldSquareClassEquivZMod2Cocycle K x).1 (Field.absoluteGaloisGroup.map f σ) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.toQuot
  have hx : x = ⟨QuotientGroup.mk u⟩ := FieldSquareClass.ext hu.symm
  rw [hx]
  let r := chosenUnitSqrt u
  have hr_sq : r ^ 2 = algebraMap K (AlgebraicClosure K) u.1 := chosenUnitSqrt_sq u
  let r_L : AlgebraicClosure L := algClosureMapOfRingHom f r
  have hr_L_sq : r_L ^ 2 = algebraMap L (AlgebraicClosure L) (Units.map f.toMonoidHom u).1 := by
    dsimp [r_L]
    rw [← map_pow, hr_sq, algClosureMapOfRingHom_comm_algebraMap f u.1]
  change (Multiplicative.toAdd (unitsToZMod2CocycleMulHom L (Units.map f.toMonoidHom u))).1 σ =
    (Multiplicative.toAdd (unitsToZMod2CocycleMulHom K u)).1 (Field.absoluteGaloisGroup.map f σ)
  rw [unitsToZMod2CocycleMulHom_eq_of_sq (Units.map f.toMonoidHom u) r_L hr_L_sq,
    unitsToZMod2CocycleMulHom_eq_of_sq u r hr_sq,
    kummerZMod2CocycleOfRoot_apply, kummerZMod2CocycleOfRoot_apply]
  have hiff : σ.toAlgHom r_L = r_L ↔ (Field.absoluteGaloisGroup.map f σ).toAlgHom r = r := by
    dsimp [r_L]
    rw [← algClosureMapOfRingHom_comm_galois f σ r]
    exact (algClosureMapOfRingHom f).injective.eq_iff
  by_cases h : (Field.absoluteGaloisGroup.map f σ).toAlgHom r = r
  · have h' : σ.toAlgHom r_L = r_L := hiff.mpr h
    simp [h, h']
  · have h' : σ.toAlgHom r_L ≠ r_L := mt hiff.mp h
    simp [h, h']

end QuadraticKummerCohomologyOverCharZero

/-! ## Section 2: Complete-`2`-Torsion `2`-Selmer Identification and Universal Polynomial Halving -/

section CompleteTwoTorsionTwoSelmerIdentification

instance instCharZeroRatCompletion (v : RatPlace) : CharZero (ratCompletion v) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (ratCompletion v)).injective

/-- Rational Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` with complete rational `2`-torsion. -/
def cubicTwoTorsionCurve (e₁ e₂ e₃ : ℚ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -(e₁ + e₂ + e₃)
  a₃ := 0
  a₄ := e₁ * e₂ + e₂ * e₃ + e₃ * e₁
  a₆ := -(e₁ * e₂ * e₃)

theorem cubicTwoTorsionCurve_zero_one_neg_one :
    cubicTwoTorsionCurve 0 1 (-1) = congruentCurve := by
  ext <;> norm_num [cubicTwoTorsionCurve, congruentCurve]

theorem cubicTwoTorsionCurve_Δ (e₁ e₂ e₃ : ℚ) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).Δ =
      16 * (e₁ - e₂) ^ 2 * (e₂ - e₃) ^ 2 * (e₃ - e₁) ^ 2 := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈ cubicTwoTorsionCurve
  ring

theorem cubicTwoTorsionCurve_isElliptic {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (cubicTwoTorsionCurve e₁ e₂ e₃).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, cubicTwoTorsionCurve_Δ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
  · exact pow_ne_zero 2 (sub_ne_zero.mpr h₁₂)
  · exact pow_ne_zero 2 (sub_ne_zero.mpr h₂₃)
  · exact pow_ne_zero 2 (sub_ne_zero.mpr h₃₁)

theorem cubicTwoTorsionCurve_baseChange_isElliptic {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).IsElliptic := by
  have hW : (cubicTwoTorsionCurve e₁ e₂ e₃).IsElliptic :=
    cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  change ((cubicTwoTorsionCurve e₁ e₂ e₃).map (algebraMap ℚ F)).Δ ≠ 0
  rw [WeierstrassCurve.map_Δ]
  exact fun h0 ↦ hW.1.ne_zero ((algebraMap ℚ F).injective (h0.trans (map_zero _).symm))

theorem cubicTwoTorsionCurve_equation_iff {F : Type*} [Field F] [Algebra ℚ F]
    (e₁ e₂ e₃ : ℚ) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Equation x y ↔
      y ^ 2 =
        (x - algebraMap ℚ F e₁) * (x - algebraMap ℚ F e₂) * (x - algebraMap ℚ F e₃) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
    WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
    WeierstrassCurve.Affine.baseChange_a₆, cubicTwoTorsionCurve,
    map_zero, map_neg, map_add, map_mul]
  constructor <;> intro h <;> linear_combination h

theorem cubicTwoTorsionCurve_nonsingular_iff {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y ↔
      y ^ 2 =
        (x - algebraMap ℚ F e₁) * (x - algebraMap ℚ F e₂) * (x - algebraMap ℚ F e₃) := by
  have _ : ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).IsElliptic :=
    cubicTwoTorsionCurve_baseChange_isElliptic h₁₂ h₂₃ h₃₁
  have hEq : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F =
      ((cubicTwoTorsionCurve e₁ e₂ e₃).baseChange F).toAffine := rfl
  rw [hEq, ← WeierstrassCurve.Affine.equation_iff_nonsingular, ← hEq,
    cubicTwoTorsionCurve_equation_iff]

theorem cubicTwoTorsionCurve_negY {F : Type*} [Field F] [Algebra ℚ F]
    (e₁ e₂ e₃ : ℚ) (x y : F) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).negY x y = -y := by
  unfold WeierstrassCurve.Affine.negY
  simp [cubicTwoTorsionCurve]

theorem cubicTwoTorsionCurve_neg_some {F : Type*} [Field F] [DecidableEq F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} {x y : F}
    (h : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (h' : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x (-y)) :
    -Point.some x y h = Point.some x (-y) h' := by
  rw [Point.neg_some]
  congr 1
  exact cubicTwoTorsionCurve_negY e₁ e₂ e₃ x y

/-- Explicit `2`-torsion point `T₁ = (e₁, 0)` over any `ℚ`-algebra field `F`. -/
def cubicTorsionPt₁ {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap ℚ F e₁) 0
    ((cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

/-- Explicit `2`-torsion point `T₂ = (e₂, 0)` over any `ℚ`-algebra field `F`. -/
def cubicTorsionPt₂ {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap ℚ F e₂) 0
    ((cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

/-- Explicit `2`-torsion point `T₃ = (e₃, 0)` over any `ℚ`-algebra field `F`. -/
def cubicTorsionPt₃ {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (algebraMap ℚ F e₃) 0
    ((cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ _ _).mpr (by ring))

theorem two_nsmul_cubicTorsion_zero {F : Type*} [Field F] [DecidableEq F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} {x : F}
    (h : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x 0) :
    (2 : ℕ) • Point.some x 0 h = 0 := by
  have hneg : -Point.some x 0 h = Point.some x 0 h := by
    rw [Point.neg_some, Point.some.injEq]
    exact ⟨rfl, by rw [cubicTwoTorsionCurve_negY, neg_zero]⟩
  rw [two_nsmul]
  nth_rw 2 [← hneg]
  exact add_neg_cancel _

theorem cubicTorsionPt₂_add_cubicTorsionPt₁ {F : Type*} [Field F] [DecidableEq F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :
        ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) +
      cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ =
      cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := by
  dsimp [cubicTorsionPt₁, cubicTorsionPt₂, cubicTorsionPt₃]
  have hx_ne : algebraMap ℚ F e₂ ≠ algebraMap ℚ F e₁ :=
    fun h ↦ h₁₂ ((algebraMap ℚ F).injective h).symm
  rw [Point.add_of_X_ne hx_ne]
  have hslope : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
      (algebraMap ℚ F e₂) (algebraMap ℚ F e₁) 0 0 = 0 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne]
    simp
  have haddX : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
      (algebraMap ℚ F e₂) (algebraMap ℚ F e₁)
      (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
        (algebraMap ℚ F e₂) (algebraMap ℚ F e₁) 0 0) =
      algebraMap ℚ F e₃ := by
    rw [hslope]
    unfold WeierstrassCurve.Affine.addX
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      cubicTwoTorsionCurve, map_zero, map_neg, map_add]
    ring
  rw [Point.some.injEq]
  refine ⟨haddX, ?_⟩
  unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
  rw [haddX, hslope]
  simp [cubicTwoTorsionCurve]

theorem two_nsmul_eq_zero_iff_cubic {F : Type*} [Field F] [DecidableEq F] [CharZero F]
    [Algebra ℚ F] {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) :
    (2 : ℕ) • P = 0 ↔
      P = 0 ∨ P = cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ ∨
        P = cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ ∨ P = cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := by
  constructor
  · intro h2P
    rcases P with _ | ⟨x, y, h⟩
    · exact Or.inl rfl
    · have heq_neg : Point.some x y h = -Point.some x y h := by
        rw [two_nsmul] at h2P
        exact eq_neg_of_add_eq_zero_left h2P
      rw [Point.neg_some] at heq_neg
      have hy_neg : y = -y := by
        have h2 := (Point.some.inj heq_neg).2
        rwa [cubicTwoTorsionCurve_negY] at h2
      have hy0 : y = 0 := by
        have h2y : (2 : F) * y = 0 := by linear_combination hy_neg
        exact (mul_eq_zero.mp h2y).resolve_left two_ne_zero
      subst hy0
      have heq := (cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ x 0).mp h
      have hprod :
          ((x - algebraMap ℚ F e₁) * (x - algebraMap ℚ F e₂)) * (x - algebraMap ℚ F e₃) = 0 := by
        linear_combination -heq
      rcases mul_eq_zero.mp hprod with h12_0 | h3_0
      · rcases mul_eq_zero.mp h12_0 with h1_0 | h2_0
        · have hx1 : x = algebraMap ℚ F e₁ := sub_eq_zero.mp h1_0
          subst hx1; exact Or.inr (Or.inl rfl)
        · have hx2 : x = algebraMap ℚ F e₂ := sub_eq_zero.mp h2_0
          subst hx2; exact Or.inr (Or.inr (Or.inl rfl))
      · have hx3 : x = algebraMap ℚ F e₃ := sub_eq_zero.mp h3_0
        subst hx3; exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact nsmul_zero 2
    · exact two_nsmul_cubicTorsion_zero _
    · exact two_nsmul_cubicTorsion_zero _
    · exact two_nsmul_cubicTorsion_zero _

/-- Explicit `(ZMod 2 × ZMod 2)` parametrization `(c₁, c₂) ↦ c₁.val • T₂ + c₂.val • T₁` of the
`2`-torsion points over any characteristic-`0` `ℚ`-algebra field `F`. -/
def cubicZMod2ToPoint {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (ZMod 2 × ZMod 2) →+ ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point where
  toFun c :=
    c.1.val • (cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :
        ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) +
      c.2.val • cubicTorsionPt₁ h₁₂ h₂₃ h₃₁
  map_zero' := by simp [ZMod.val_zero]
  map_add' c d := by
    have hT₁ : (2 : ℕ) • (cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :
        ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) = 0 :=
      two_nsmul_cubicTorsion_zero _
    have hT₂ : (2 : ℕ) • (cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :
        ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point) = 0 :=
      two_nsmul_cubicTorsion_zero _
    have hzmod_smul : ∀ {P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point},
        (2 : ℕ) • P = 0 → ∀ a b : ZMod 2, (a + b).val • P = a.val • P + b.val • P := by
      intro P h2P a b
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · simp [hv0]
      · simp [hv0, hv1]
      · simp [hv0, hv1]
      · rw [h11, hv0, hv1, zero_nsmul, one_nsmul, ← two_nsmul, h2P]
    dsimp
    rw [hzmod_smul hT₂ c.1 d.1, hzmod_smul hT₁ c.2 d.2]
    abel

theorem cubicZMod2ToPoint_00 {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h₁₂ h₂₃ h₃₁ (0, 0) = 0 :=
  map_zero _

theorem cubicZMod2ToPoint_01 {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h₁₂ h₂₃ h₃₁ (0, 1) = cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]
  rw [hv0, hv1, zero_nsmul, one_nsmul, zero_add]

theorem cubicZMod2ToPoint_10 {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h₁₂ h₂₃ h₃₁ (1, 0) = cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]
  rw [hv0, hv1, zero_nsmul, one_nsmul, add_zero]

theorem cubicZMod2ToPoint_11 {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    cubicZMod2ToPoint (F := F) h₁₂ h₂₃ h₃₁ (1, 1) = cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  dsimp [cubicZMod2ToPoint]
  rw [hv1, one_nsmul, one_nsmul]
  exact cubicTorsionPt₂_add_cubicTorsionPt₁ h₁₂ h₂₃ h₃₁

theorem two_nsmul_zmod2_pair (c : ZMod 2 × ZMod 2) : (2 : ℕ) • c = 0 := by
  revert c; decide

/-- Canonical additive equivalence `(ZMod 2 × ZMod 2) ≃+ W[2](ℚ̄)` for
`W = cubicTwoTorsionCurve e₁ e₂ e₃`. -/
def cubicTwoTorsionZMod2Equiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (ZMod 2 × ZMod 2) ≃+ EllipticTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2 := by
  let φ : (ZMod 2 × ZMod 2) →+ EllipticTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2 :=
    { toFun := fun c ↦
        ⟨cubicZMod2ToPoint (F := AlgebraicClosure ℚ) h₁₂ h₂₃ h₃₁ c, by
          show (2 : ℕ) • cubicZMod2ToPoint (F := AlgebraicClosure ℚ) h₁₂ h₂₃ h₃₁ c = 0
          rw [← map_nsmul, two_nsmul_zmod2_pair c, map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d ↦ Subtype.ext (map_add _ c d) }
  have hφ00 : (φ (0, 0)).1 = 0 := cubicZMod2ToPoint_00 h₁₂ h₂₃ h₃₁
  have hφ01 : (φ (0, 1)).1 = cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_01 h₁₂ h₂₃ h₃₁
  have hφ10 : (φ (1, 0)).1 = cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_10 h₁₂ h₂₃ h₃₁
  have hφ11 : (φ (1, 1)).1 = cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := cubicZMod2ToPoint_11 h₁₂ h₂₃ h₃₁
  have h01_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₁]
  have h02_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₂]
  have h03_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₃]
  have h12_ne : (cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₁₂ ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (Point.some.inj h).1)
  have h23_ne : (cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₂₃ ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (Point.some.inj h).1)
  have h31_ne : (cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (AlgebraicClosure ℚ)).Point) ≠
      cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₃₁ ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (Point.some.inj h).1)
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
    have hval : (φ (a₁, b₁)).1 = (φ (a₂, b₂)).1 := congrArg Subtype.val hab
    rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
    · rfl
    · exfalso; rw [hφ00, hφ01] at hval; exact h01_ne hval
    · exfalso; rw [hφ00, hφ10] at hval; exact h02_ne hval
    · exfalso; rw [hφ00, hφ11] at hval; exact h03_ne hval
    · exfalso; rw [hφ01, hφ00] at hval; exact h01_ne hval.symm
    · rfl
    · exfalso; rw [hφ01, hφ10] at hval; exact h12_ne hval
    · exfalso; rw [hφ01, hφ11] at hval; exact h31_ne hval.symm
    · exfalso; rw [hφ10, hφ00] at hval; exact h02_ne hval.symm
    · exfalso; rw [hφ10, hφ01] at hval; exact h12_ne hval.symm
    · rfl
    · exfalso; rw [hφ10, hφ11] at hval; exact h23_ne hval
    · exfalso; rw [hφ11, hφ00] at hval; exact h03_ne hval.symm
    · exfalso; rw [hφ11, hφ01] at hval; exact h31_ne hval
    · exfalso; rw [hφ11, hφ10] at hval; exact h23_ne hval.symm
    · rfl
  · rintro ⟨P, hP⟩
    rcases (two_nsmul_eq_zero_iff_cubic (F := AlgebraicClosure ℚ) h₁₂ h₂₃ h₃₁ P).mp hP with
      rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), Subtype.ext hφ00⟩
    · exact ⟨(0, 1), Subtype.ext hφ01⟩
    · exact ⟨(1, 0), Subtype.ext hφ10⟩
    · exact ⟨(1, 1), Subtype.ext hφ11⟩

theorem cubicTwoTorsionZMod2Equiv_apply_val {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (c : ZMod 2 × ZMod 2) :
    (cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁ c).1 =
      cubicZMod2ToPoint (F := AlgebraicClosure ℚ) h₁₂ h₂₃ h₃₁ c :=
  rfl

/-- Rational `2`-torsion cardinality `#W(ℚ)[2] = 4` on `W = cubicTwoTorsionCurve e₁ e₂ e₃`. -/
theorem card_rational_two_torsion_cubic {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    Nat.card (nsmulTorsionSubgroup (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point 2) = 4 := by
  let e_base := ratBaseChangePointEquiv (cubicTwoTorsionCurve e₁ e₂ e₃)
  let compHom : (ZMod 2 × ZMod 2) →+ (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point :=
    e_base.symm.toAddMonoidHom.comp (cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁)
  let ψ : (ZMod 2 × ZMod 2) →+
      nsmulTorsionSubgroup (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point 2 :=
    { toFun := fun c ↦
        ⟨compHom c, by
          show (2 : ℕ) • compHom c = 0
          rw [← map_nsmul, two_nsmul_zmod2_pair c, map_zero]⟩
      map_zero' := Subtype.ext (map_zero compHom)
      map_add' := fun c d ↦ Subtype.ext (map_add compHom c d) }
  have h00 : cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (0, 0) = 0 :=
    cubicZMod2ToPoint_00 h₁₂ h₂₃ h₃₁
  have h01 : cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (0, 1) = cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :=
    cubicZMod2ToPoint_01 h₁₂ h₂₃ h₃₁
  have h10 : cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (1, 0) = cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :=
    cubicZMod2ToPoint_10 h₁₂ h₂₃ h₃₁
  have h11 : cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (1, 1) = cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ :=
    cubicZMod2ToPoint_11 h₁₂ h₂₃ h₃₁
  have h01_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₁]
  have h02_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₂]
  have h03_ne : (0 : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ := by simp [cubicTorsionPt₃]
  have h12_ne : (cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₁₂ (Point.some.inj h).1
  have h23_ne : (cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₂₃ (Point.some.inj h).1
  have h31_ne : (cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point) ≠
      cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ :=
    fun h ↦ h₃₁ (Point.some.inj h).1
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
      have hval : cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (a₁, b₁) =
          cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (a₂, b₂) :=
        e_base.symm.injective (congrArg Subtype.val hab)
      rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
      · rfl
      · exfalso; rw [h00, h01] at hval; exact h01_ne hval
      · exfalso; rw [h00, h10] at hval; exact h02_ne hval
      · exfalso; rw [h00, h11] at hval; exact h03_ne hval
      · exfalso; rw [h01, h00] at hval; exact h01_ne hval.symm
      · rfl
      · exfalso; rw [h01, h10] at hval; exact h12_ne hval
      · exfalso; rw [h01, h11] at hval; exact h31_ne hval.symm
      · exfalso; rw [h10, h00] at hval; exact h02_ne hval.symm
      · exfalso; rw [h10, h01] at hval; exact h12_ne hval.symm
      · rfl
      · exfalso; rw [h10, h11] at hval; exact h23_ne hval
      · exfalso; rw [h11, h00] at hval; exact h03_ne hval.symm
      · exfalso; rw [h11, h01] at hval; exact h31_ne hval
      · exfalso; rw [h11, h10] at hval; exact h23_ne hval.symm
      · rfl
    · rintro ⟨P, hP⟩
      have h2_base : (2 : ℕ) • e_base P = 0 := by
        rw [← map_nsmul, show (2 : ℕ) • P = 0 from hP, map_zero]
      rcases (two_nsmul_eq_zero_iff_cubic (F := ℚ) h₁₂ h₂₃ h₃₁ (e_base P)).mp h2_base with
        hp0 | hp1 | hp2 | hp3
      · exact ⟨(0, 0), Subtype.ext (by
          change e_base.symm (cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (0, 0)) = P
          rw [h00, ← hp0, e_base.symm_apply_apply])⟩
      · exact ⟨(0, 1), Subtype.ext (by
          change e_base.symm (cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (0, 1)) = P
          rw [h01, ← hp1, e_base.symm_apply_apply])⟩
      · exact ⟨(1, 0), Subtype.ext (by
          change e_base.symm (cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (1, 0)) = P
          rw [h10, ← hp2, e_base.symm_apply_apply])⟩
      · exact ⟨(1, 1), Subtype.ext (by
          change e_base.symm (cubicZMod2ToPoint (F := ℚ) h₁₂ h₂₃ h₃₁ (1, 1)) = P
          rw [h11, ← hp3, e_base.symm_apply_apply])⟩
  rw [← Nat.card_congr (Equiv.ofBijective ψ hbij), Nat.card_prod]
  simp

/-- Every element of `W[2](ℚ̄)` on `W = cubicTwoTorsionCurve e₁ e₂ e₃` is fixed by `G_ℚ`. -/
theorem ellipticTorsionContRep_two_trivial {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (σ : Field.absoluteGaloisGroup ℚ)
    (t : EllipticTorsionAlgPoints (cubicTwoTorsionCurve e₁ e₂ e₃) 2) :
    ellipticTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2 σ t = t := by
  apply Subtype.ext
  change Point.map (W' := (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine) σ.toAlgHom t.1 = t.1
  rcases (two_nsmul_eq_zero_iff_cubic (F := AlgebraicClosure ℚ) h₁₂ h₂₃ h₃₁ t.1).mp t.2 with
    h0 | h1 | h2 | h3
  · rw [h0]; rfl
  · rw [h1]; dsimp [cubicTorsionPt₁]
    rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₁, map_zero σ.toAlgHom⟩
  · rw [h2]; dsimp [cubicTorsionPt₂]
    rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₂, map_zero σ.toAlgHom⟩
  · rw [h3]; dsimp [cubicTorsionPt₃]
    rw [Point.map_some, Point.some.injEq]
    exact ⟨σ.commutes e₃, map_zero σ.toAlgHom⟩

/-- Coordinate splitting equivalence between continuous `1`-cocycles valued in `W[2](ℚ̄)` and pairs
of continuous `1`-cocycles valued in `ZMod 2`. -/
def cubicTorsionCocycleSplitEquiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type) [Field K]
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ) :
    ContinuousOneCocycle
      (TopRep.res φ.toMonoidHom
        (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ ≃+
      (ContinuousOneCocycle (trivialZMod2ContRep K) ×
        ContinuousOneCocycle (trivialZMod2ContRep K)) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let ρ_K := (TopRep.res φ.toMonoidHom (ellipticTorsionTopRep W 2)).ρ
  have htriv : ∀ (σ : Field.absoluteGaloisGroup K) (t : EllipticTorsionAlgPoints W 2),
      ρ_K σ t = t :=
    fun σ t ↦ ellipticTorsionContRep_two_trivial h₁₂ h₂₃ h₃₁ (φ σ) t
  let eT := cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁
  exact
    { toFun := fun c ↦
        (⟨⟨fun σ ↦ (eT.symm (c.1 σ)).1,
            continuous_fst.comp (continuous_of_discreteTopology.comp c.1.continuous)⟩,
          fun σ τ ↦ by
            change (eT.symm (c.1 (σ * τ))).1 =
              (eT.symm (c.1 σ)).1 + (eT.symm (c.1 τ)).1
            have hc := c.2 σ τ
            change c.1 (σ * τ) = c.1 σ + ρ_K σ (c.1 τ) at hc
            rw [htriv σ (c.1 τ)] at hc
            rw [hc, map_add]; rfl⟩,
         ⟨⟨fun σ ↦ (eT.symm (c.1 σ)).2,
            continuous_snd.comp (continuous_of_discreteTopology.comp c.1.continuous)⟩,
          fun σ τ ↦ by
            change (eT.symm (c.1 (σ * τ))).2 =
              (eT.symm (c.1 σ)).2 + (eT.symm (c.1 τ)).2
            have hc := c.2 σ τ
            change c.1 (σ * τ) = c.1 σ + ρ_K σ (c.1 τ) at hc
            rw [htriv σ (c.1 τ)] at hc
            rw [hc, map_add]; rfl⟩)
      invFun := fun p ↦
        ⟨⟨fun σ ↦ eT (p.1.1 σ, p.2.1 σ),
          continuous_of_discreteTopology.comp (p.1.1.continuous.prodMk p.2.1.continuous)⟩,
         fun σ τ ↦ by
          change eT (p.1.1 (σ * τ), p.2.1 (σ * τ)) =
            eT (p.1.1 σ, p.2.1 σ) + ρ_K σ (eT (p.1.1 τ, p.2.1 τ))
          rw [htriv σ]
          have h1 : p.1.1 (σ * τ) = p.1.1 σ + p.1.1 τ := p.1.2 σ τ
          have h2 : p.2.1 (σ * τ) = p.2.1 σ + p.2.1 τ := p.2.2 σ τ
          have hpair : (p.1.1 (σ * τ), p.2.1 (σ * τ)) =
              (p.1.1 σ, p.2.1 σ) + (p.1.1 τ, p.2.1 τ) := Prod.ext h1 h2
          rw [hpair, map_add]⟩
      left_inv := fun c ↦ by
        apply Subtype.ext; ext σ
        change eT ((eT.symm (c.1 σ)).1, (eT.symm (c.1 σ)).2) = c.1 σ
        simp
      right_inv := fun p ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext σ
          change (eT.symm (eT (p.1.1 σ, p.2.1 σ))).1 = p.1.1 σ
          simp
        · apply Subtype.ext; ext σ
          change (eT.symm (eT (p.1.1 σ, p.2.1 σ))).2 = p.2.1 σ
          simp
      map_add' := fun c₁ c₂ ↦ by
        apply Prod.ext
        · apply Subtype.ext; ext σ
          change (eT.symm (c₁.1 σ + c₂.1 σ)).1 =
            (eT.symm (c₁.1 σ)).1 + (eT.symm (c₂.1 σ)).1
          rw [map_add]; rfl
        · apply Subtype.ext; ext σ
          change (eT.symm (c₁.1 σ + c₂.1 σ)).2 =
            (eT.symm (c₁.1 σ)).2 + (eT.symm (c₂.1 σ)).2
          rw [map_add]; rfl }

/-- Trivial-coboundary quotient equivalence `(Z¹ ⧸ B¹) ≃+ Z¹` for `W[2](ℚ̄)`. -/
def cubicTorsionCocycleQuotEquiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type) [Field K]
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ) :
    (ContinuousOneCocycle
        (TopRep.res φ.toMonoidHom
          (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ ⧸
      OneCoboundarySubgroup
        (hasOpenStabilizers_of_res
          (hasOpenStabilizers_ellipticTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ)) ≃+
    ContinuousOneCocycle
      (TopRep.res φ.toMonoidHom
        (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let ρ_K := (TopRep.res φ.toMonoidHom (ellipticTorsionTopRep W 2)).ρ
  let hρ_K : HasOpenStabilizers ρ_K :=
    hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W 2) φ
  have hcob_bot : OneCoboundarySubgroup hρ_K = ⊥ := by
    rw [eq_bot_iff]
    rintro c ⟨t, rfl⟩
    change _ = (0 : ContinuousOneCocycle ρ_K)
    apply Subtype.ext; ext σ
    change ρ_K σ t - t = 0
    have htriv : ρ_K σ t = t := ellipticTorsionContRep_two_trivial h₁₂ h₂₃ h₃₁ (φ σ) t
    rw [htriv, sub_self]
  let liftHom := QuotientAddGroup.lift (OneCoboundarySubgroup hρ_K)
    (AddMonoidHom.id (ContinuousOneCocycle ρ_K))
    (fun c hc ↦ by rw [hcob_bot] at hc; exact hc)
  exact
    { toFun := liftHom
      invFun := QuotientAddGroup.mk' (OneCoboundarySubgroup hρ_K)
      left_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
        rfl
      right_inv := fun c ↦ by
        change liftHom (QuotientAddGroup.mk c) = c
        rfl
      map_add' := map_add liftHom }

/-- Over any characteristic-`0` field `K : Type` equipped with `φ : G_K →ₜ* G_ℚ`, continuous
`1`-cohomology of `TopRep.res φ (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)` is
canonically isomorphic to `FieldSquareClass K × FieldSquareClass K`. -/
def cubicResCohomologyEquiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type) [Field K] [CharZero K]
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ) :
    (letI : TopologicalSpace ℤ := ⊥
     continuousCohomology 1
       (TopRep.res φ.toMonoidHom (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))) ≃+
      (FieldSquareClass K × FieldSquareClass K) :=
  let hρ_K := hasOpenStabilizers_of_res
    (hasOpenStabilizers_ellipticTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ
  (continuousCohomologyOneEquiv hρ_K).trans
    ((cubicTorsionCocycleQuotEquiv h₁₂ h₂₃ h₃₁ K φ).trans
      ((cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ K φ).trans
        ((fieldSquareClassEquivZMod2Cocycle K).symm.prodCongr
          (fieldSquareClassEquivZMod2Cocycle K).symm)))

/-- Explicit formula for `cubicResCohomologyEquiv` on a class represented by a `1`-cocycle `c`. -/
theorem cubicResCohomologyEquiv_of_cocycle {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type) [Field K] [CharZero K]
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ)
    (s : letI : TopologicalSpace ℤ := ⊥
         continuousCohomology 1
           (TopRep.res φ.toMonoidHom
             (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)))
    (c : ContinuousOneCocycle
          (TopRep.res φ.toMonoidHom
            (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)).ρ)
    (hc : continuousCohomologyOneEquiv
            (hasOpenStabilizers_of_res
              (hasOpenStabilizers_ellipticTorsionContRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2) φ)
            s = QuotientAddGroup.mk c) :
    cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K φ s =
      ((fieldSquareClassEquivZMod2Cocycle K).symm
        (cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ K φ c).1,
       (fieldSquareClassEquivZMod2Cocycle K).symm
        (cubicTorsionCocycleSplitEquiv h₁₂ h₂₃ h₃₁ K φ c).2) := by
  dsimp [cubicResCohomologyEquiv]
  rw [hc]
  apply Prod.ext <;> rfl

/-- Global `H¹_cont(G_ℚ, W[2](ℚ̄)) ≃+ FieldSquareClass ℚ × FieldSquareClass ℚ`. -/
def cubicGlobalCohomologyEquiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    (letI : TopologicalSpace ℤ := ⊥
     continuousCohomology 1 (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) ≃+
      (FieldSquareClass ℚ × FieldSquareClass ℚ) :=
  cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ ℚ (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))

/-- Local `H¹_cont(G_{ℚ_v}, W[2](ℚ̄)) ≃+ FieldSquareClass ℚ_v × FieldSquareClass ℚ_v` at `v`. -/
def cubicLocalCohomologyEquiv {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) (v : RatPlace) :
    (letI : TopologicalSpace ℤ := ⊥
     continuousCohomology 1
       (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
         (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2))) ≃+
      (FieldSquareClass (ratCompletion v) × FieldSquareClass (ratCompletion v)) :=
  cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ (ratCompletion v)
    (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v)))

/-- Compatibility of `cubicGlobalCohomologyEquiv` and `cubicLocalCohomologyEquiv` under
`resTorsionCohomologyHom`: restricting a global `2`-torsion cohomology class to `v : RatPlace`
maps `(α, β)` to `(map_v α, map_v β)`. -/
theorem cubicLocalCohomologyEquiv_res {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (v : RatPlace)
    (s : letI : TopologicalSpace ℤ := ⊥
         continuousCohomology 1 (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)) :
    cubicLocalCohomologyEquiv h₁₂ h₂₃ h₃₁ v
        (resTorsionCohomologyHom (cubicTwoTorsionCurve e₁ e₂ e₃) 2 v s) =
      (mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1,
       mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
        (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2) := by
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let idQ := ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ)
  let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))
  let hρ_Q := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W 2) idQ
  let hρ_v := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W 2) φ_v
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (continuousCohomologyOneEquiv hρ_Q s)
  have hQ_eq := cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ ℚ idQ s c hc.symm
  have hnat := continuousCohomologyOneEquiv_map
    (hasOpenStabilizers_ellipticTorsionContRep W 2) hρ_v φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W 2))) s
  let c_v := mapContinuousOneCocycleHom φ_v
    (𝟙 (TopRep.res φ_v.toMonoidHom (ellipticTorsionTopRep W 2))) c
  have hv_coc : continuousCohomologyOneEquiv hρ_v (resTorsionCohomologyHom W 2 v s) =
      QuotientAddGroup.mk c_v := by
    refine hnat.trans ?_
    have hc' : continuousCohomologyOneEquiv (hasOpenStabilizers_ellipticTorsionContRep W 2) s =
        QuotientAddGroup.mk c := hc.symm
    rw [hc']
    rfl
  have hv_eq := cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ (ratCompletion v) φ_v
    (resTorsionCohomologyHom W 2 v s) c_v hv_coc
  change cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ (ratCompletion v) φ_v
      (resTorsionCohomologyHom W 2 v s) = _
  rw [hv_eq]
  change _ =
    (mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
      (cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ ℚ idQ s).1,
     mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
      (cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ ℚ idQ s).2)
  rw [hQ_eq]
  apply Prod.ext
  · apply (fieldSquareClassEquivZMod2Cocycle (ratCompletion v)).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext; ext σ
    rw [fieldSquareClassEquivZMod2Cocycle_naturality (algebraMap ℚ (ratCompletion v)) _ σ,
      AddEquiv.apply_symm_apply]
    rfl
  · apply (fieldSquareClassEquivZMod2Cocycle (ratCompletion v)).injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext; ext σ
    rw [fieldSquareClassEquivZMod2Cocycle_naturality (algebraMap ℚ (ratCompletion v)) _ σ,
      AddEquiv.apply_symm_apply]
    rfl

/-- `X`-coordinate `x + s₁ s₂ + s₂ s₃ + s₃ s₁` of the universal polynomial halving point on
`y² = (x - e₁)(x - e₂)(x - e₃)`. -/
def cubicHalvingX {F : Type*} [Field F] (x s₁ s₂ s₃ : F) : F :=
  x + s₁ * s₂ + s₂ * s₃ + s₃ * s₁

/-- `Y`-coordinate `(s₁ + s₂)(s₂ + s₃)(s₃ + s₁)` of the universal polynomial halving point on
`y² = (x - e₁)(x - e₂)(x - e₃)`. -/
def cubicHalvingY {F : Type*} [Field F] (s₁ s₂ s₃ : F) : F :=
  (s₁ + s₂) * (s₂ + s₃) * (s₃ + s₁)

theorem cubicHalvingY_ne_zero {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap ℚ F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap ℚ F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap ℚ F e₃) :
    cubicHalvingY s₁ s₂ s₃ ≠ 0 := by
  have h12_ne : s₁ + s₂ ≠ 0 := by
    intro h0
    have hs1_neg : s₁ = -s₂ := eq_neg_of_add_eq_zero_left h0
    have heq : algebraMap ℚ F e₁ = algebraMap ℚ F e₂ := by
      have hsq : s₁ ^ 2 = s₂ ^ 2 := by rw [hs1_neg, neg_sq]
      rw [hs₁, hs₂] at hsq
      linear_combination -hsq
    exact h₁₂ ((algebraMap ℚ F).injective heq)
  have h23_ne : s₂ + s₃ ≠ 0 := by
    intro h0
    have hs2_neg : s₂ = -s₃ := eq_neg_of_add_eq_zero_left h0
    have heq : algebraMap ℚ F e₂ = algebraMap ℚ F e₃ := by
      have hsq : s₂ ^ 2 = s₃ ^ 2 := by rw [hs2_neg, neg_sq]
      rw [hs₂, hs₃] at hsq
      linear_combination -hsq
    exact h₂₃ ((algebraMap ℚ F).injective heq)
  have h31_ne : s₃ + s₁ ≠ 0 := by
    intro h0
    have hs3_neg : s₃ = -s₁ := eq_neg_of_add_eq_zero_left h0
    have heq : algebraMap ℚ F e₃ = algebraMap ℚ F e₁ := by
      have hsq : s₃ ^ 2 = s₁ ^ 2 := by rw [hs3_neg, neg_sq]
      rw [hs₃, hs₁] at hsq
      linear_combination -hsq
    exact h₃₁ ((algebraMap ℚ F).injective heq)
  exact mul_ne_zero (mul_ne_zero h12_ne h23_ne) h31_ne

theorem cubicHalving_nonsingular {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap ℚ F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap ℚ F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap ℚ F e₃) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular
      (cubicHalvingX x s₁ s₂ s₃) (cubicHalvingY s₁ s₂ s₃) := by
  rw [cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁]
  have he1 : algebraMap ℚ F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap ℚ F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap ℚ F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  rw [he1, he2, he3]
  unfold cubicHalvingX cubicHalvingY
  ring

/-- Universal polynomial halving point `Q(x, s₁, s₂, s₃) ∈ W(F)` satisfying `2 • Q = (x, y)`
for every point `(x, y)` (including `2`-torsion points with `y = 0`). -/
def cubicHalvingPt {F : Type*} [Field F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x s₁ s₂ s₃ : F}
    (hs₁ : s₁ ^ 2 = x - algebraMap ℚ F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap ℚ F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap ℚ F e₃) :
    ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Point :=
  Point.some (cubicHalvingX x s₁ s₂ s₃) (cubicHalvingY s₁ s₂ s₃)
    (cubicHalving_nonsingular h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃)

/-- **Universal Cubic Duplication Identity (`2 • Q(x, s₁, s₂, s₃) = (x, y)`)**. -/
theorem two_nsmul_cubicHalvingPt {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x y s₁ s₂ s₃ : F}
    (hxy : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (hs₁ : s₁ ^ 2 = x - algebraMap ℚ F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap ℚ F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap ℚ F e₃)
    (hy : s₁ * s₂ * s₃ = y) :
    (2 : ℕ) • cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ = Point.some x y hxy := by
  dsimp [cubicHalvingPt]
  set u := cubicHalvingX x s₁ s₂ s₃
  set v := cubicHalvingY s₁ s₂ s₃
  have hv_ne : v ≠ 0 := cubicHalvingY_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero
  have hy_ne_negY :
      v ≠ ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).negY u v := by
    rw [cubicTwoTorsionCurve_negY]
    intro h
    have h2v : (2 : F) * v = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2v).elim h2_ne hv_ne
  rw [two_nsmul, Point.add_of_Y_ne (hy := hy_ne_negY), Point.some.injEq]
  have hslope :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v =
        (3 * u ^ 2 + 2 * algebraMap ℚ F (-(e₁ + e₂ + e₃)) * u +
          algebraMap ℚ F (e₁ * e₂ + e₂ * e₃ + e₃ * e₁)) / (2 * v) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_negY, cubicTwoTorsionCurve_negY]
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      WeierstrassCurve.Affine.baseChange_a₄, cubicTwoTorsionCurve, map_zero]
    congr 1 <;> ring
  have he1 : algebraMap ℚ F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap ℚ F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap ℚ F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  have ha2_eq : algebraMap ℚ F (-(e₁ + e₂ + e₃)) =
      -((x - s₁ ^ 2) + (x - s₂ ^ 2) + (x - s₃ ^ 2)) := by
    rw [map_neg, map_add, map_add, he1, he2, he3]
  have ha4_eq : algebraMap ℚ F (e₁ * e₂ + e₂ * e₃ + e₃ * e₁) =
      (x - s₁ ^ 2) * (x - s₂ ^ 2) + (x - s₂ ^ 2) * (x - s₃ ^ 2) +
        (x - s₃ ^ 2) * (x - s₁ ^ 2) := by
    rw [map_add, map_add, map_mul, map_mul, map_mul, he1, he2, he3]
  have haddX :
      ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX u u
        (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v) = x := by
    rw [hslope]
    unfold WeierstrassCurve.Affine.addX
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
    rw [ha2_eq, ha4_eq]
    have hv_def : v = (s₁ + s₂) * (s₂ + s₃) * (s₃ + s₁) := rfl
    have hu_def : u = x + s₁ * s₂ + s₂ * s₃ + s₃ * s₁ := rfl
    field_simp [hv_ne, h2_ne]
    rw [hv_def, hu_def]
    ring
  refine ⟨haddX, ?_⟩
  change ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addY u u v
      (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope u u v v) = y
  unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
  rw [haddX, hslope]
  simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
    cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
  rw [ha2_eq, ha4_eq, ← hy]
  field_simp [hv_ne, h2_ne]
  dsimp only [u, v, cubicHalvingX, cubicHalvingY]
  ring

/-- **Universal Cubic Sign-Shift Identity**:
Flipping `(s₁, s₂, s₃) ↦ ((-1)^c₁ s₁, (-1)^c₂ s₂, (-1)^(c₁+c₂) s₃)` translates
`cubicHalvingPt` by `cubicZMod2ToPoint (c₁, c₂) = c₁ • T₂ + c₂ • T₁`. -/
theorem cubicHalvingPt_sign_sub {F : Type*} [Field F] [DecidableEq F] [CharZero F] [Algebra ℚ F]
    {e₁ e₂ e₃ : ℚ} (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    {x y s₁ s₂ s₃ : F}
    (hxy : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular x y)
    (hs₁ : s₁ ^ 2 = x - algebraMap ℚ F e₁)
    (hs₂ : s₂ ^ 2 = x - algebraMap ℚ F e₂)
    (hs₃ : s₃ ^ 2 = x - algebraMap ℚ F e₃)
    (hy : s₁ * s₂ * s₃ = y)
    (c₁ c₂ : ZMod 2) :
    let ε₁ : F := (-1 : F) ^ c₁.val
    let ε₂ : F := (-1 : F) ^ c₂.val
    let ε₃ : F := ε₁ * ε₂
    have ht₁ : (ε₁ * s₁) ^ 2 = x - algebraMap ℚ F e₁ := by
      dsimp [ε₁]; rw [mul_pow, ← pow_mul, mul_comm c₁.val 2, pow_mul, neg_one_sq, one_pow, one_mul, hs₁]
    have ht₂ : (ε₂ * s₂) ^ 2 = x - algebraMap ℚ F e₂ := by
      dsimp [ε₂]; rw [mul_pow, ← pow_mul, mul_comm c₂.val 2, pow_mul, neg_one_sq, one_pow, one_mul, hs₂]
    have ht₃ : (ε₃ * s₃) ^ 2 = x - algebraMap ℚ F e₃ := by
      dsimp [ε₃, ε₁, ε₂]
      have hε1 : ((-1 : F) ^ c₁.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm c₁.val 2, pow_mul, neg_one_sq, one_pow]
      have hε2 : ((-1 : F) ^ c₂.val) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm c₂.val 2, pow_mul, neg_one_sq, one_pow]
      calc (((-1 : F) ^ c₁.val * (-1 : F) ^ c₂.val) * s₃) ^ 2
          = ((-1 : F) ^ c₁.val) ^ 2 * ((-1 : F) ^ c₂.val) ^ 2 * s₃ ^ 2 := by ring
        _ = x - algebraMap ℚ F e₃ := by rw [hε1, hε2, one_mul, one_mul, hs₃]
    cubicHalvingPt h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ - cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
      cubicZMod2ToPoint (F := F) h₁₂ h₂₃ h₃₁ (c₁, c₂) := by
  intro ε₁ ε₂ ε₃ ht₁ ht₂ ht₃
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have he1 : algebraMap ℚ F e₁ = x - s₁ ^ 2 := by linear_combination hs₁
  have he2 : algebraMap ℚ F e₂ = x - s₂ ^ 2 := by linear_combination hs₂
  have he3 : algebraMap ℚ F e₃ = x - s₃ ^ 2 := by linear_combination hs₃
  have ha2_eq : algebraMap ℚ F (-(e₁ + e₂ + e₃)) =
      -((x - s₁ ^ 2) + (x - s₂ ^ 2) + (x - s₃ ^ 2)) := by
    rw [map_neg, map_add, map_add, he1, he2, he3]
  have hv_ne : cubicHalvingY s₁ s₂ s₃ ≠ 0 := cubicHalvingY_ne_zero h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
  have h12_ne : s₁ + s₂ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have h23_ne : s₂ + s₃ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have h31_ne : s₃ + s₁ ≠ 0 := fun h ↦ hv_ne (by unfold cubicHalvingY; rw [h]; ring)
  have h2_ne : (2 : F) ≠ 0 := two_ne_zero
  have hns_negQ : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).Nonsingular
      (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) := by
    rw [cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁, neg_sq]
    exact (cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ _ _).mp
      (cubicHalving_nonsingular h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃)
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · -- Case `(0, 0)`: `Q - Q = 0`
    have hEq : cubicHalvingPt h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ = cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
      dsimp [cubicHalvingPt, ε₁, ε₂, ε₃]
      rw [Point.some.injEq]
      simp [hv0, cubicHalvingX, cubicHalvingY]
    rw [hEq, sub_self, cubicZMod2ToPoint_00]
  · -- Case `(0, 1)`: `Q(s₁, -s₂, -s₃) - Q(s₁, s₂, s₃) = T₁`
    have hneg_Q : -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some _ hns_negQ
    rw [cubicZMod2ToPoint_01]
    by_cases hs₁0 : s₁ = 0
    · have hQ_neg : cubicHalvingPt h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]
        dsimp [cubicHalvingPt]
        rw [Point.some.injEq]
        dsimp [ε₁, ε₂, ε₃]
        simp only [hv0, hv1, pow_zero, pow_one, one_mul, neg_one_mul, cubicHalvingX,
          cubicHalvingY, hs₁0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₁]
      rw [Point.some.injEq]
      have hx1 : x = algebraMap ℚ F e₁ := by rw [he1, hs₁0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₁0]; ring
      refine ⟨hx1, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₁ * (s₂ + s₃)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv0, hv1, pow_zero, pow_one]
        ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := by
        intro hEq
        have h0 : -(2 * s₁ * (s₂ + s₃)) = 0 := by rw [← hu_diff, hEq, sub_self]
        exact mul_ne_zero (mul_ne_zero h2_ne hs₁0) h23_ne (neg_eq_zero.mp h0)
      rw [Point.add_of_X_ne hu_ne, show cubicTorsionPt₁ h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) =
          -(s₂ + s₃) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]
        rw [hv0, hv1, pow_zero, pow_one]
        field_simp [h2_ne, hs₁0, h23_ne]
        ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) =
          algebraMap ℚ F e₁ := by
        rw [hslope_eq]
        unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he1]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv0, hv1, pow_zero, pow_one]
        ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he1]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]
      rw [hv0, hv1, pow_zero, pow_one]
      ring
  · -- Case `(1, 0)`: `Q(-s₁, s₂, -s₃) - Q(s₁, s₂, s₃) = T₂`
    have hneg_Q : -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some _ hns_negQ
    rw [cubicZMod2ToPoint_10]
    by_cases hs₂0 : s₂ = 0
    · have hQ_neg : cubicHalvingPt h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]
        dsimp [cubicHalvingPt]
        rw [Point.some.injEq]
        dsimp [ε₁, ε₂, ε₃]
        simp only [hv0, hv1, pow_zero, pow_one, one_mul, neg_one_mul, cubicHalvingX,
          cubicHalvingY, hs₂0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₂]
      rw [Point.some.injEq]
      have hx2 : x = algebraMap ℚ F e₂ := by rw [he2, hs₂0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₂0]; ring
      refine ⟨hx2, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₂ * (s₃ + s₁)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv0, hv1, pow_zero, pow_one]
        ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := by
        intro hEq
        have h0 : -(2 * s₂ * (s₃ + s₁)) = 0 := by rw [← hu_diff, hEq, sub_self]
        exact mul_ne_zero (mul_ne_zero h2_ne hs₂0) h31_ne (neg_eq_zero.mp h0)
      rw [Point.add_of_X_ne hu_ne, show cubicTorsionPt₂ h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) =
          -(s₃ + s₁) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]
        rw [hv0, hv1, pow_zero, pow_one]
        field_simp [h2_ne, hs₂0, h31_ne]
        ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) =
          algebraMap ℚ F e₂ := by
        rw [hslope_eq]
        unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he2]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv0, hv1, pow_zero, pow_one]
        ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he2]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]
      rw [hv0, hv1, pow_zero, pow_one]
      ring
  · -- Case `(1, 1)`: `Q(-s₁, -s₂, s₃) - Q(s₁, s₂, s₃) = T₃ = T₂ + T₁`
    have hneg_Q : -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ =
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ :=
      cubicTwoTorsionCurve_neg_some _ hns_negQ
    rw [cubicZMod2ToPoint_11]
    by_cases hs₃0 : s₃ = 0
    · have hQ_neg : cubicHalvingPt h₁₂ h₂₃ h₃₁ ht₁ ht₂ ht₃ =
          -cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃ := by
        rw [hneg_Q]
        dsimp [cubicHalvingPt]
        rw [Point.some.injEq]
        dsimp [ε₁, ε₂, ε₃]
        simp only [hv1, pow_one, neg_mul, one_mul, neg_neg, cubicHalvingX,
          cubicHalvingY, hs₃0]
        constructor <;> ring
      rw [hQ_neg, sub_eq_add_neg, ← neg_add, ← two_nsmul,
        two_nsmul_cubicHalvingPt h₁₂ h₂₃ h₃₁ hxy hs₁ hs₂ hs₃ hy, Point.neg_some]
      dsimp [cubicTorsionPt₃]
      rw [Point.some.injEq]
      have hx3 : x = algebraMap ℚ F e₃ := by rw [he3, hs₃0]; ring
      have hy0 : y = 0 := by rw [← hy, hs₃0]; ring
      refine ⟨hx3, ?_⟩
      simp [cubicTwoTorsionCurve, hy0]
    · rw [sub_eq_add_neg, hneg_Q]
      change Point.some (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
          (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃)) _ +
        Point.some (cubicHalvingX x s₁ s₂ s₃) (-cubicHalvingY s₁ s₂ s₃) hns_negQ = _
      have hu_diff :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) - cubicHalvingX x s₁ s₂ s₃ =
            -(2 * s₃ * (s₁ + s₂)) := by
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv1, pow_one]
        ring
      have hu_ne :
          cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃) ≠ cubicHalvingX x s₁ s₂ s₃ := by
        intro hEq
        have h0 : -(2 * s₃ * (s₁ + s₂)) = 0 := by rw [← hu_diff, hEq, sub_self]
        exact mul_ne_zero (mul_ne_zero h2_ne hs₃0) h12_ne (neg_eq_zero.mp h0)
      rw [Point.add_of_X_ne hu_ne, show cubicTorsionPt₃ h₁₂ h₂₃ h₃₁ = Point.some _ _ _ from rfl, Point.some.injEq]
      have hslope_eq :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (-cubicHalvingY s₁ s₂ s₃) =
          -(s₁ + s₂) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hu_ne, hu_diff]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingY]
        rw [hv1, pow_one]
        field_simp [h2_ne, hs₃0, h12_ne]
        ring
      have haddX :
          ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).addX
            (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
            (cubicHalvingX x s₁ s₂ s₃)
            (((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange F).slope
              (cubicHalvingX x (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (cubicHalvingX x s₁ s₂ s₃)
              (cubicHalvingY (ε₁ * s₁) (ε₂ * s₂) (ε₃ * s₃))
              (-cubicHalvingY s₁ s₂ s₃)) =
          algebraMap ℚ F e₃ := by
        rw [hslope_eq]
        unfold WeierstrassCurve.Affine.addX
        simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
          cubicTwoTorsionCurve, map_zero, zero_mul, add_zero]
        rw [ha2_eq, he3]
        dsimp [ε₁, ε₂, ε₃, cubicHalvingX]
        rw [hv1, pow_one]
        ring
      refine ⟨haddX, ?_⟩
      unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.negAddY
      rw [haddX, hslope_eq, he3]
      simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₃,
        cubicTwoTorsionCurve, map_zero, zero_mul, sub_zero]
      dsimp [ε₁, ε₂, ε₃, cubicHalvingX, cubicHalvingY]
      rw [hv1, pow_one]
      ring

/-- Classical `2`-descent square-class pair `δ_K(P) ∈ FieldSquareClass K × FieldSquareClass K`
on `y² = (x - e₁)(x - e₂)(x - e₃)`:
- `0 ↦ (0, 0)` (multiplicatively `(1, 1)`);
- `(e₁, 0) ↦ ([(e₁ - e₂)(e₁ - e₃)], [e₁ - e₂])`;
- `(e₂, 0) ↦ ([e₂ - e₁], [(e₂ - e₁)(e₂ - e₃)])`;
- `(x, y)` (`x ∉ {e₁, e₂}`) `↦ ([x - e₁], [x - e₂])`. -/
def cubicClassicalKummer {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type*) [Field K] [Algebra ℚ K]
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange K).Point) :
    FieldSquareClass K × FieldSquareClass K :=
  match P with
  | 0 => (0, 0)
  | Point.some x _ _ =>
    if hx1 : x = algebraMap ℚ K e₁ then
      have h12K : algebraMap ℚ K (e₁ - e₂) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h))
      have h13K : algebraMap ℚ K (e₁ - e₃) ≠ 0 :=
        fun h ↦ h₃₁ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h)).symm
      (fieldSquareClassOf K (mul_ne_zero h12K h13K), fieldSquareClassOf K h12K)
    else if hx2 : x = algebraMap ℚ K e₂ then
      have h21K : algebraMap ℚ K (e₂ - e₁) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h)).symm
      have h23K : algebraMap ℚ K (e₂ - e₃) ≠ 0 :=
        fun h ↦ h₂₃ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h))
      (fieldSquareClassOf K h21K, fieldSquareClassOf K (mul_ne_zero h21K h23K))
    else
      (fieldSquareClassOf K (sub_ne_zero.mpr hx1), fieldSquareClassOf K (sub_ne_zero.mpr hx2))

/-- Coordinate-matching predicate between a `K`-rational point `P_K ∈ W(K)` and an algebraic point
`P_alg ∈ W(ℚ̄)` under an algebraic-closure embedding `ι : AlgebraicClosure ℚ →+* AlgebraicClosure K`. -/
def PointCoordsMatch {W : WeierstrassCurve ℚ} {K : Type*} [Field K] [Algebra ℚ K]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (P_K : (W.toAffine.baseChange K).Point)
    (P_alg : EllipticAlgPoints W) : Prop :=
  (P_K = 0 ∧ P_alg = 0) ∨
    ∃ (x_K y_K : K) (h_K : (W.toAffine.baseChange K).Nonsingular x_K y_K)
      (x_alg y_alg : AlgebraicClosure ℚ)
      (h_alg : (W.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x_alg y_alg),
      P_K = Point.some x_K y_K h_K ∧
      P_alg = Point.some x_alg y_alg h_alg ∧
      ι x_alg = algebraMap K (AlgebraicClosure K) x_K ∧
      ι y_alg = algebraMap K (AlgebraicClosure K) y_K

/-- Unified evaluation of `cubicResCohomologyEquiv ∘ abstractKummerHom` against
`cubicClassicalKummer` for any characteristic-`0` `ℚ`-algebra field `K : Type`. -/
theorem cubicResCohomologyEquiv_abstractKummer {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (K : Type) [Field K] [CharZero K] [Algebra ℚ K]
    (φ : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ)
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (hι_rat : ∀ q : ℚ,
      ι (algebraMap ℚ (AlgebraicClosure ℚ) q) =
        algebraMap K (AlgebraicClosure K) (algebraMap ℚ K q))
    (hι_gal : ∀ (σ : Field.absoluteGaloisGroup K) (z : AlgebraicClosure ℚ),
      ι ((φ σ).toAlgHom z) = σ.toAlgHom (ι z))
    (P_K : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange K).Point)
    (P_alg : (TopRep.res φ.toMonoidHom
              (ellipticTopRep (cubicTwoTorsionCurve e₁ e₂ e₃))).ρ.invariants)
    (hP_match : PointCoordsMatch ι P_K P_alg.1) :
    letI := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
    let W := cubicTwoTorsionCurve e₁ e₂ e₃
    cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K φ
      (abstractKummerHom
        (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ)
        (hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W 2) φ)
        ((TopRep.resFunctor φ.toMonoidHom).map (torsionInclTopRep W 2))
        (torsionInclTopRep_inj W 2)
        (torsionInclTopRep_range_iff W 2)
        (nsmul_surjective_ellipticAlgPoints W two_pos)
        P_alg) =
      cubicClassicalKummer h₁₂ h₂₃ h₃₁ K P_K := by
  let _ := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  let hρ_K := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticContRep W) φ
  let hρ_2K := hasOpenStabilizers_of_res (hasOpenStabilizers_ellipticTorsionContRep W 2) φ
  let ι_2K :
      TopRep.of (TopRep.res φ.toMonoidHom (ellipticTorsionTopRep W 2)).ρ ⟶
        TopRep.of (TopRep.res φ.toMonoidHom (ellipticTopRep W)).ρ :=
    (TopRep.resFunctor φ.toMonoidHom).map (torsionInclTopRep W 2)
  set kumHom := abstractKummerHom hρ_K hρ_2K ι_2K
    (torsionInclTopRep_inj W 2) (torsionInclTopRep_range_iff W 2)
    (nsmul_surjective_ellipticAlgPoints W two_pos)
  change cubicResCohomologyEquiv h₁₂ h₂₃ h₃₁ K φ (kumHom P_alg) =
    cubicClassicalKummer h₁₂ h₂₃ h₃₁ K P_K
  rcases hP_match with ⟨rfl, hPa0⟩ |
    ⟨x_K, y_K, h_K, x_alg, y_alg, h_alg, rfl, hPa, hx_ι, hy_ι⟩
  · have hP0 : P_alg = 0 := Subtype.ext hPa0
    rw [hP0, map_zero, map_zero]
    rfl
  · suffices hex : ∃ (a₁ a₂ : K) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
        (w₁ w₂ s₁ s₂ s₃ : AlgebraicClosure ℚ)
        (hs₁ : s₁ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₁)
        (hs₂ : s₂ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₂)
        (hs₃ : s₃ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₃)
        (hy_prod : s₁ * s₂ * s₃ = y_alg),
        cubicClassicalKummer h₁₂ h₂₃ h₃₁ K (Point.some x_K y_K h_K) =
          (fieldSquareClassOf K ha₁, fieldSquareClassOf K ha₂) ∧
        (ι w₁) ^ 2 = algebraMap K (AlgebraicClosure K) a₁ ∧
        (ι w₂) ^ 2 = algebraMap K (AlgebraicClosure K) a₂ ∧
        (∀ (σ : Field.absoluteGaloisGroup K) (ε₁ ε₂ : AlgebraicClosure ℚ),
          (φ σ).toAlgHom w₁ = ε₁ * w₁ →
          (φ σ).toAlgHom w₂ = ε₂ * w₂ →
          ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 →
          (φ σ).toAlgHom s₁ = ε₁ * s₁ ∧
          (φ σ).toAlgHom s₂ = ε₂ * s₂ ∧
          (φ σ).toAlgHom s₃ = (ε₁ * ε₂) * s₃) by
      obtain ⟨a₁, a₂, ha₁, ha₂, w₁, w₂, s₁, s₂, s₃, hs₁, hs₂, hs₃, hy_prod,
        hkum_eq, hw₁_sq, hw₂_sq, hgal_s⟩ := hex
      let Q : EllipticAlgPoints W := cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃
      have h2Q : (2 : ℕ) • Q = P_alg.1 := by
        rw [hPa]
        exact two_nsmul_cubicHalvingPt h₁₂ h₂₃ h₃₁ h_alg hs₁ hs₂ hs₃ hy_prod
      let c_kum := abstractKummerCocycleOfDiv hρ_K ι_2K (torsionInclTopRep_inj W 2)
        (torsionInclTopRep_range_iff W 2) Q
        (nsmul_orbit_sub_eq_zero_of_invariant P_alg h2Q)
      have hcoc := abstractKummerHom_apply_of_nsmul hρ_K hρ_2K ι_2K
        (torsionInclTopRep_inj W 2) (torsionInclTopRep_range_iff W 2)
        (nsmul_surjective_ellipticAlgPoints W two_pos) P_alg h2Q
      rw [cubicResCohomologyEquiv_of_cocycle h₁₂ h₂₃ h₃₁ K φ (kumHom P_alg) c_kum hcoc, hkum_eq]
      have hw₁K_ne : ι w₁ ≠ 0 := fun h0 ↦ ha₁
        ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
          (by rw [← hw₁_sq, h0, zero_pow two_ne_zero]))
      have hw₂K_ne : ι w₂ ≠ 0 := fun h0 ↦ ha₂
        ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp
          (by rw [← hw₂_sq, h0, zero_pow two_ne_zero]))
      have hw₁K_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom ((ι w₁) ^ 2) = (ι w₁) ^ 2 :=
        fun σ ↦ by rw [hw₁_sq]; exact σ.commutes a₁
      have hw₂K_fix : ∀ σ : Field.absoluteGaloisGroup K, σ.toAlgHom ((ι w₂) ^ 2) = (ι w₂) ^ 2 :=
        fun σ ↦ by rw [hw₂_sq]; exact σ.commutes a₂
      let z₁ := kummerZMod2CocycleOfRoot (ι w₁) hw₁K_ne hw₁K_fix
      let z₂ := kummerZMod2CocycleOfRoot (ι w₂) hw₂K_ne hw₂K_fix
      have hsplit_eq : ∀ σ : Field.absoluteGaloisGroup K,
          c_kum.1 σ = cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁ (z₁.1 σ, z₂.1 σ) := by
        intro σ
        apply Subtype.ext
        have hspec : (c_kum.1 σ).1 = (TopRep.res φ.toMonoidHom (ellipticTopRep W)).ρ σ Q - Q :=
          abstractKummerCocycleOfDiv_spec hρ_K ι_2K (torsionInclTopRep_inj W 2)
            (torsionInclTopRep_range_iff W 2) Q
            (nsmul_orbit_sub_eq_zero_of_invariant P_alg h2Q) σ
        rw [hspec, cubicTwoTorsionZMod2Equiv_apply_val]
        have hsign₁_K := kummerZMod2CocycleOfRoot_apply_sign (ι w₁) hw₁K_ne hw₁K_fix σ
        have hsign₂_K := kummerZMod2CocycleOfRoot_apply_sign (ι w₂) hw₂K_ne hw₂K_fix σ
        let c₁_val := (z₁.1 σ).val
        let c₂_val := (z₂.1 σ).val
        have hw₁_gal : (φ σ).toAlgHom w₁ = (-1 : AlgebraicClosure ℚ) ^ c₁_val * w₁ := by
          apply ι.injective
          rw [hι_gal, map_mul, map_pow, map_neg, map_one]
          exact hsign₁_K
        have hw₂_gal : (φ σ).toAlgHom w₂ = (-1 : AlgebraicClosure ℚ) ^ c₂_val * w₂ := by
          apply ι.injective
          rw [hι_gal, map_mul, map_pow, map_neg, map_one]
          exact hsign₂_K
        have hε₁_sq : ((-1 : AlgebraicClosure ℚ) ^ c₁_val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm c₁_val 2, pow_mul, neg_one_sq, one_pow]
        have hε₂_sq : ((-1 : AlgebraicClosure ℚ) ^ c₂_val) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm c₂_val 2, pow_mul, neg_one_sq, one_pow]
        obtain ⟨hs₁_gal, hs₂_gal, hs₃_gal⟩ :=
          hgal_s σ ((-1) ^ c₁_val) ((-1) ^ c₂_val) hw₁_gal hw₂_gal hε₁_sq hε₂_sq
        have hx_gal : (φ σ).toAlgHom x_alg = x_alg := by
          have hinv := P_alg.2 σ
          change Point.map (φ σ).toAlgHom P_alg.1 = P_alg.1 at hinv
          rw [hPa, Point.map_some, Point.some.injEq] at hinv
          exact hinv.1
        have hmap_Q :
            (TopRep.res φ.toMonoidHom (ellipticTopRep W)).ρ σ Q =
              Point.some
                (cubicHalvingX x_alg ((-1) ^ c₁_val * s₁) ((-1) ^ c₂_val * s₂)
                  (((-1) ^ c₁_val * (-1) ^ c₂_val) * s₃))
                (cubicHalvingY ((-1) ^ c₁_val * s₁) ((-1) ^ c₂_val * s₂)
                  (((-1) ^ c₁_val * (-1) ^ c₂_val) * s₃))
                (cubicHalving_nonsingular h₁₂ h₂₃ h₃₁
                  (by rw [mul_pow, hε₁_sq, one_mul, hs₁])
                  (by rw [mul_pow, hε₂_sq, one_mul, hs₂])
                  (by rw [mul_pow, mul_pow, hε₁_sq, hε₂_sq, one_mul, one_mul, hs₃])) := by
          change Point.map (φ σ).toAlgHom (cubicHalvingPt h₁₂ h₂₃ h₃₁ hs₁ hs₂ hs₃) = _
          dsimp [cubicHalvingPt]
          rw [Point.map_some, Point.some.injEq]
          dsimp [cubicHalvingX, cubicHalvingY]
          simp only [map_add, map_mul, hx_gal, hs₁_gal, hs₂_gal, hs₃_gal, and_self]
        rw [hmap_Q]
        exact cubicHalvingPt_sign_sub h₁₂ h₂₃ h₃₁ h_alg hs₁ hs₂ hs₃ hy_prod (z₁.1 σ) (z₂.1 σ)
      apply Prod.ext
      · apply (fieldSquareClassEquivZMod2Cocycle K).injective
        rw [AddEquiv.apply_symm_apply, fieldSquareClassEquivZMod2Cocycle_of_sq ha₁ (ι w₁) hw₁_sq]
        apply Subtype.ext; ext σ
        change ((cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁).symm (c_kum.1 σ)).1 = z₁.1 σ
        rw [hsplit_eq σ, AddEquiv.symm_apply_apply]
      · apply (fieldSquareClassEquivZMod2Cocycle K).injective
        rw [AddEquiv.apply_symm_apply, fieldSquareClassEquivZMod2Cocycle_of_sq ha₂ (ι w₂) hw₂_sq]
        apply Subtype.ext; ext σ
        change ((cubicTwoTorsionZMod2Equiv h₁₂ h₂₃ h₃₁).symm (c_kum.1 σ)).2 = z₂.1 σ
        rw [hsplit_eq σ, AddEquiv.symm_apply_apply]
    by_cases hx1 : x_K = algebraMap ℚ K e₁
    · have hx_alg1 : x_alg = algebraMap ℚ (AlgebraicClosure ℚ) e₁ := by
        apply ι.injective
        rw [hx_ι, hx1, hι_rat]
      have hy_alg0 : y_alg = 0 := by
        have heq := (cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
        rw [hx_alg1, sub_self, zero_mul, zero_mul] at heq
        exact sq_eq_zero_iff.mp heq
      have h12K : algebraMap ℚ K (e₁ - e₂) ≠ 0 :=
        fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h))
      have h13K : algebraMap ℚ K (e₁ - e₃) ≠ 0 :=
        fun h ↦ h₃₁ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h)).symm
      obtain ⟨r₂, hr₂⟩ :=
        IsAlgClosed.isSquare (algebraMap ℚ (AlgebraicClosure ℚ) (e₁ - e₂))
      obtain ⟨r₃, hr₃⟩ :=
        IsAlgClosed.isSquare (algebraMap ℚ (AlgebraicClosure ℚ) (e₁ - e₃))
      have hr₂_sq : r₂ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (e₁ - e₂) := by
        rw [sq]; exact hr₂.symm
      have hr₃_sq : r₃ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (e₁ - e₃) := by
        rw [sq]; exact hr₃.symm
      have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ h₁₂ (sub_eq_zero.mp
        ((map_eq_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mp
          (by rw [← hr₂_sq, h0, zero_pow two_ne_zero])))
      refine ⟨algebraMap ℚ K (e₁ - e₂) * algebraMap ℚ K (e₁ - e₃),
        algebraMap ℚ K (e₁ - e₂), mul_ne_zero h12K h13K, h12K,
        r₂ * r₃, r₂, 0, r₂, r₃,
        by rw [hx_alg1, sub_self, zero_pow two_ne_zero],
        by rw [hx_alg1, ← map_sub, hr₂_sq],
        by rw [hx_alg1, ← map_sub, hr₃_sq],
        by rw [zero_mul, zero_mul, hy_alg0],
        ?_, ?_, ?_, ?_⟩
      · dsimp only [cubicClassicalKummer]; split_ifs; rfl
      · rw [map_mul, mul_pow, ← map_pow, ← map_pow, hr₂_sq, hr₃_sq,
          hι_rat, hι_rat, map_mul]
      · rw [← map_pow, hr₂_sq, hι_rat]
      · intro σ ε₁ ε₂ hw₁ hw₂ _ hε₂_sq
        refine ⟨by rw [map_zero, mul_zero], hw₂, ?_⟩
        rw [map_mul, hw₂] at hw₁
        apply mul_left_cancel₀ hr₂_ne
        calc r₂ * (φ σ).toAlgHom r₃
            = ε₂ * (ε₂ * r₂ * (φ σ).toAlgHom r₃) := by
                rw [← mul_assoc, ← mul_assoc, ← sq, hε₂_sq, one_mul]
          _ = ε₂ * (ε₁ * (r₂ * r₃)) := by rw [hw₁]
          _ = r₂ * ((ε₁ * ε₂) * r₃) := by ring
    · by_cases hx2 : x_K = algebraMap ℚ K e₂
      · have hx_alg2 : x_alg = algebraMap ℚ (AlgebraicClosure ℚ) e₂ := by
          apply ι.injective
          rw [hx_ι, hx2, hι_rat]
        have hy_alg0 : y_alg = 0 := by
          have heq := (cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
          rw [hx_alg2, sub_self, mul_zero, zero_mul] at heq
          exact sq_eq_zero_iff.mp heq
        have h21K : algebraMap ℚ K (e₂ - e₁) ≠ 0 :=
          fun h ↦ h₁₂ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h)).symm
        have h23K : algebraMap ℚ K (e₂ - e₃) ≠ 0 :=
          fun h ↦ h₂₃ (sub_eq_zero.mp ((map_eq_zero (algebraMap ℚ K)).mp h))
        obtain ⟨r₁, hr₁⟩ :=
          IsAlgClosed.isSquare (algebraMap ℚ (AlgebraicClosure ℚ) (e₂ - e₁))
        obtain ⟨r₃, hr₃⟩ :=
          IsAlgClosed.isSquare (algebraMap ℚ (AlgebraicClosure ℚ) (e₂ - e₃))
        have hr₁_sq : r₁ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (e₂ - e₁) := by
          rw [sq]; exact hr₁.symm
        have hr₃_sq : r₃ ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) (e₂ - e₃) := by
          rw [sq]; exact hr₃.symm
        have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ h₁₂ (sub_eq_zero.mp
          ((map_eq_zero (algebraMap ℚ (AlgebraicClosure ℚ))).mp
            (by rw [← hr₁_sq, h0, zero_pow two_ne_zero]))).symm
        refine ⟨algebraMap ℚ K (e₂ - e₁),
          algebraMap ℚ K (e₂ - e₁) * algebraMap ℚ K (e₂ - e₃),
          h21K, mul_ne_zero h21K h23K,
          r₁, r₁ * r₃, r₁, 0, r₃,
          by rw [hx_alg2, ← map_sub, hr₁_sq],
          by rw [hx_alg2, sub_self, zero_pow two_ne_zero],
          by rw [hx_alg2, ← map_sub, hr₃_sq],
          by rw [mul_zero, zero_mul, hy_alg0],
          ?_, ?_, ?_, ?_⟩
        · dsimp only [cubicClassicalKummer]; split_ifs; rfl
        · rw [← map_pow, hr₁_sq, hι_rat]
        · rw [map_mul, mul_pow, ← map_pow, ← map_pow, hr₁_sq, hr₃_sq,
            hι_rat, hι_rat, map_mul]
        · intro σ ε₁ ε₂ hw₁ hw₂ hε₁_sq _
          refine ⟨hw₁, by rw [map_zero, mul_zero], ?_⟩
          rw [map_mul, hw₁] at hw₂
          apply mul_left_cancel₀ hr₁_ne
          calc r₁ * (φ σ).toAlgHom r₃
              = ε₁ * (ε₁ * r₁ * (φ σ).toAlgHom r₃) := by
                  rw [← mul_assoc, ← mul_assoc, ← sq, hε₁_sq, one_mul]
            _ = ε₁ * (ε₂ * (r₁ * r₃)) := by rw [hw₂]
            _ = r₁ * ((ε₁ * ε₂) * r₃) := by ring
      · have ha₁ : x_K - algebraMap ℚ K e₁ ≠ 0 := sub_ne_zero.mpr hx1
        have ha₂ : x_K - algebraMap ℚ K e₂ ≠ 0 := sub_ne_zero.mpr hx2
        obtain ⟨s₁, hs₁_mul⟩ :=
          IsAlgClosed.isSquare (x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₁)
        obtain ⟨s₂, hs₂_mul⟩ :=
          IsAlgClosed.isSquare (x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₂)
        have hs₁ : s₁ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₁ := by
          rw [sq]; exact hs₁_mul.symm
        have hs₂ : s₂ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₂ := by
          rw [sq]; exact hs₂_mul.symm
        have hs₁_ne : s₁ ≠ 0 := by
          intro h0
          have hsub0 : x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₁ = 0 := by
            rw [← hs₁, h0, zero_pow two_ne_zero]
          have hι0 := congrArg ι hsub0
          rw [map_sub, map_zero, hx_ι, hι_rat, ← map_sub] at hι0
          exact ha₁ ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp hι0)
        have hs₂_ne : s₂ ≠ 0 := by
          intro h0
          have hsub0 : x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₂ = 0 := by
            rw [← hs₂, h0, zero_pow two_ne_zero]
          have hι0 := congrArg ι hsub0
          rw [map_sub, map_zero, hx_ι, hι_rat, ← map_sub] at hι0
          exact ha₂ ((map_eq_zero (algebraMap K (AlgebraicClosure K))).mp hι0)
        let s₃ : AlgebraicClosure ℚ := y_alg / (s₁ * s₂)
        have heq_alg := (cubicTwoTorsionCurve_nonsingular_iff h₁₂ h₂₃ h₃₁ x_alg y_alg).mp h_alg
        have hs₃ : s₃ ^ 2 = x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₃ := by
          dsimp [s₃]
          rw [div_pow, mul_pow, heq_alg, hs₁, hs₂]
          have hd1 : x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₁ ≠ 0 := by
            rw [← hs₁]; exact pow_ne_zero 2 hs₁_ne
          have hd2 : x_alg - algebraMap ℚ (AlgebraicClosure ℚ) e₂ ≠ 0 := by
            rw [← hs₂]; exact pow_ne_zero 2 hs₂_ne
          field_simp [hd1, hd2]
        have hy_prod : s₁ * s₂ * s₃ = y_alg := by
          dsimp [s₃]
          field_simp [hs₁_ne, hs₂_ne]
        refine ⟨x_K - algebraMap ℚ K e₁, x_K - algebraMap ℚ K e₂, ha₁, ha₂,
          s₁, s₂, s₁, s₂, s₃, hs₁, hs₂, hs₃, hy_prod, ?_, ?_, ?_, ?_⟩
        · dsimp only [cubicClassicalKummer]; split_ifs; rfl
        · rw [← map_pow, hs₁, map_sub, hx_ι, hι_rat, map_sub]
        · rw [← map_pow, hs₂, map_sub, hx_ι, hι_rat, map_sub]
        · intro σ ε₁ ε₂ hw₁ hw₂ hε₁_sq hε₂_sq
          refine ⟨hw₁, hw₂, ?_⟩
          have hy_gal : (φ σ).toAlgHom y_alg = y_alg := by
            have hinv := P_alg.2 σ
            change Point.map (φ σ).toAlgHom P_alg.1 = P_alg.1 at hinv
            rw [hPa, Point.map_some, Point.some.injEq] at hinv
            exact hinv.2
          dsimp [s₃]
          rw [map_div₀, map_mul, hy_gal, hw₁, hw₂]
          have hε₁_ne : ε₁ ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow two_ne_zero] at hε₁_sq; exact zero_ne_one hε₁_sq
          have hε₂_ne : ε₂ ≠ 0 := fun h0 ↦ by
            rw [h0, zero_pow two_ne_zero] at hε₂_sq; exact zero_ne_one hε₂_sq
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hε₁_ne hε₂_ne)
            (mul_ne_zero hs₁_ne hs₂_ne))
          calc (ε₁ * ε₂ * (s₁ * s₂)) * (y_alg / (ε₁ * s₁ * (ε₂ * s₂)))
              = y_alg := by field_simp
            _ = (ε₁ ^ 2 * ε₂ ^ 2) * ((s₁ * s₂) * (y_alg / (s₁ * s₂))) := by
                rw [hε₁_sq, hε₂_sq]; field_simp
            _ = (ε₁ * ε₂ * (s₁ * s₂)) * ((ε₁ * ε₂) * (y_alg / (s₁ * s₂))) := by ring

/-- **Global Kummer Identification on `cubicTwoTorsionCurve e₁ e₂ e₃`**:
Under `cubicGlobalCohomologyEquiv`, `globalKummerHom W two_pos P` equals the classical square-class
pair `cubicClassicalKummer h₁₂ h₂₃ h₃₁ ℚ (ratBaseChangePointEquiv W P)`. -/
theorem cubicGlobalCohomologyEquiv_globalKummerHom {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    letI := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
    ∀ P : (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point,
      cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁
          (globalKummerHom (cubicTwoTorsionCurve e₁ e₂ e₃) two_pos P) =
        cubicClassicalKummer h₁₂ h₂₃ h₃₁ ℚ
          (ratBaseChangePointEquiv (cubicTwoTorsionCurve e₁ e₂ e₃) P) := by
  let _ := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  intro P
  let P_Q := ratBaseChangePointEquiv W P
  let P_alg := ellipticAlgInvariantsEquiv W P
  have hmatch : PointCoordsMatch (RingHom.id (AlgebraicClosure ℚ)) P_Q P_alg.1 := by
    have hEq : P_alg.1 = Point.map (W' := W.toAffine) (Algebra.ofId ℚ (AlgebraicClosure ℚ)) P_Q :=
      rfl
    rcases hPQ : P_Q with _ | ⟨x_K, y_K, h_K⟩
    · exact Or.inl ⟨rfl, by rw [hEq, hPQ]; rfl⟩
    · refine Or.inr ⟨x_K, y_K, h_K,
        algebraMap ℚ (AlgebraicClosure ℚ) x_K,
        algebraMap ℚ (AlgebraicClosure ℚ) y_K,
        (W.toAffine.baseChange_nonsingular (Algebra.ofId ℚ (AlgebraicClosure ℚ)).injective
          x_K y_K).mpr h_K,
        rfl, ?_, rfl, rfl⟩
      rw [hEq, hPQ, Point.map_some]
      rfl
  exact cubicResCohomologyEquiv_abstractKummer h₁₂ h₂₃ h₃₁ ℚ
    (ContinuousMonoidHom.id (Field.absoluteGaloisGroup ℚ))
    (RingHom.id (AlgebraicClosure ℚ))
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    P_Q P_alg hmatch

/-- Canonical descent of a `G_{ℚ_v}`-invariant algebraic point `P_alg ∈ W(ℚ̄)^{G_{ℚ_v}}` to an
actual completion point `P_v ∈ W(ratCompletion v)` satisfying `PointCoordsMatch`. -/
theorem exists_completion_point_coords_match (W : WeierstrassCurve ℚ) (v : RatPlace)
    (P_alg : (TopRep.res (Field.absoluteGaloisGroup.map (algebraMap ℚ (ratCompletion v))).toMonoidHom
      (ellipticTopRep W)).ρ.invariants) :
    ∃ P_v : (W.toAffine.baseChange (ratCompletion v)).Point,
      PointCoordsMatch (algClosureMapOfRingHom (algebraMap ℚ (ratCompletion v))) P_v P_alg.1 := by
  let f_v := algebraMap ℚ (ratCompletion v)
  let ι_v := algClosureMapOfRingHom f_v
  rcases hPa : P_alg.1 with _ | ⟨x_alg, y_alg, h_alg⟩
  · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · have hx_fix : ∀ σ : Field.absoluteGaloisGroup (ratCompletion v),
        σ.toAlgHom (ι_v x_alg) = ι_v x_alg := by
      intro σ
      rw [← algClosureMapOfRingHom_comm_galois f_v σ x_alg]
      have hinv := P_alg.2 σ
      change Point.map (Field.absoluteGaloisGroup.map f_v σ).toAlgHom P_alg.1 = P_alg.1 at hinv
      rw [hPa, Point.map_some, Point.some.injEq] at hinv
      rw [hinv.1]
    have hy_fix : ∀ σ : Field.absoluteGaloisGroup (ratCompletion v),
        σ.toAlgHom (ι_v y_alg) = ι_v y_alg := by
      intro σ
      rw [← algClosureMapOfRingHom_comm_galois f_v σ y_alg]
      have hinv := P_alg.2 σ
      change Point.map (Field.absoluteGaloisGroup.map f_v σ).toAlgHom P_alg.1 = P_alg.1 at hinv
      rw [hPa, Point.map_some, Point.some.injEq] at hinv
      rw [hinv.2]
    obtain ⟨x_v, hx_v⟩ := mem_range_algebraMap_of_galois_fixed (ι_v x_alg) hx_fix
    obtain ⟨y_v, hy_v⟩ := mem_range_algebraMap_of_galois_fixed (ι_v y_alg) hy_fix
    have hns_v : (W.toAffine.baseChange (ratCompletion v)).Nonsingular x_v y_v := by
      let _ : Algebra ℚ (AlgebraicClosure (ratCompletion v)) :=
        ((algebraMap (ratCompletion v) (AlgebraicClosure (ratCompletion v))).comp f_v).toAlgebra
      let ι_alg : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (ratCompletion v) :=
        { ι_v with commutes' := fun q ↦ algClosureMapOfRingHom_comm_algebraMap f_v q }
      let j_alg : ratCompletion v →ₐ[ℚ] AlgebraicClosure (ratCompletion v) :=
        { algebraMap (ratCompletion v) (AlgebraicClosure (ratCompletion v)) with
          commutes' := fun _ ↦ rfl }
      have hns_algv :
          (W.toAffine.baseChange (AlgebraicClosure (ratCompletion v))).Nonsingular
            (ι_v x_alg) (ι_v y_alg) :=
        (W.toAffine.baseChange_nonsingular ι_alg.injective x_alg y_alg).mpr h_alg
      rw [← hx_v, ← hy_v] at hns_algv
      exact (W.toAffine.baseChange_nonsingular j_alg.injective x_v y_v).mp hns_algv
    exact ⟨Point.some x_v y_v hns_v,
      Or.inr ⟨x_v, y_v, hns_v, x_alg, y_alg, h_alg, rfl, rfl, hx_v.symm, hy_v.symm⟩⟩

/-- **Local `2`-Selmer Square-Class Constraint at Every Place `v : RatPlace`**:
For any `s ∈ ellipticSelmer (cubicTwoTorsionCurve e₁ e₂ e₃) two_pos` with global square-class
pair `(α, β) = cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s`, and for every place `v : RatPlace`
(`ℝ` and `ℚ_[p]` for all primes `p`), there exists an actual `ℚ_v`-rational point
`P_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (ratCompletion v)).Point` such that
`(mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v)) α,
  mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v)) β) =
  cubicClassicalKummer h₁₂ h₂₃ h₃₁ (ratCompletion v) P_v`. -/
theorem exists_local_completion_point_of_mem_cubic_two_selmer {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁) :
    letI := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
    ∀ (s : letI : TopologicalSpace ℤ := ⊥
           continuousCohomology 1 (ellipticTorsionTopRep (cubicTwoTorsionCurve e₁ e₂ e₃) 2)),
      s ∈ ellipticSelmer (cubicTwoTorsionCurve e₁ e₂ e₃) two_pos →
      ∀ v : RatPlace,
        ∃ P_v : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange (ratCompletion v)).Point,
          (mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
            (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).1,
           mapFieldSquareClassHom (algebraMap ℚ (ratCompletion v))
            (cubicGlobalCohomologyEquiv h₁₂ h₂₃ h₃₁ s).2) =
            cubicClassicalKummer h₁₂ h₂₃ h₃₁ (ratCompletion v) P_v := by
  let _ := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  intro s hs v
  obtain ⟨P_alg, hP_alg⟩ := hs v
  obtain ⟨P_v, hmatch⟩ := exists_completion_point_coords_match W v P_alg
  refine ⟨P_v, ?_⟩
  rw [← cubicLocalCohomologyEquiv_res h₁₂ h₂₃ h₃₁ v s, ← hP_alg]
  let f_v := algebraMap ℚ (ratCompletion v)
  exact cubicResCohomologyEquiv_abstractKummer h₁₂ h₂₃ h₃₁ (ratCompletion v)
    (Field.absoluteGaloisGroup.map f_v) (algClosureMapOfRingHom f_v)
    (fun q ↦ algClosureMapOfRingHom_comm_algebraMap f_v q)
    (fun σ z ↦ algClosureMapOfRingHom_comm_galois f_v σ z)
    P_v P_alg hmatch

end CompleteTwoTorsionTwoSelmerIdentification

/-! ## Section 3: Unconditional `#Sel₂ = 4`, `Ш[2] = 0`, and `rank = 0` on `congruentCurve` and `primeCongruentCurve p` (`p ≡ 3 (mod 8)`) -/

section UnconditionalTwoSelmerAndRankZeroCongruentFamily

/-- Every positive natural number `n ≠ 0` decomposes as `n = m * k ^ 2` with `m ≠ 0`, `k ≠ 0`, and
`∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ m)`. -/
theorem exists_nat_sq_free_decomp :
    ∀ n : ℕ, n ≠ 0 →
      ∃ m k : ℕ, m ≠ 0 ∧ k ≠ 0 ∧ (∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ m)) ∧ n = m * k ^ 2 := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn0 ↦ ?_
  by_cases hsqf : ∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ n)
  · exact ⟨n, 1, hn0, one_ne_zero, hsqf, by ring⟩
  · push Not at hsqf
    obtain ⟨q, hq_prime, hq2_dvd⟩ := hsqf
    obtain ⟨n', hn'_eq⟩ := hq2_dvd
    have hn'0 : n' ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hn'_eq
      exact hn0 hn'_eq
    have hq_gt1 : 1 < q := hq_prime.one_lt
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith
    have hn'_lt : n' < n := by
      rw [hn'_eq]
      nlinarith [Nat.pos_of_ne_zero hn'0]
    obtain ⟨m, k, hm0, hk0, hm_sqf, hn'_decomp⟩ := ih n' hn'_lt hn'0
    refine ⟨m, q * k, hm0, mul_ne_zero hq_prime.ne_zero hk0, hm_sqf, ?_⟩
    rw [hn'_eq, hn'_decomp]
    ring

/-- Every rational square class `α : FieldSquareClass ℚ` admits an integer representative `a : ℤ`
(`a ≠ 0`) whose absolute value `a.natAbs` is divisible by no prime square `q²`. -/
theorem exists_squarefree_int_rep (α : FieldSquareClass ℚ) :
    ∃ (a : ℤ) (ha : (a : ℚ) ≠ 0),
      (∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ a.natAbs)) ∧
      α = fieldSquareClassOf ℚ ha := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective α.toQuot
  have hu_ne : u.1 ≠ 0 := u.ne_zero
  let z : ℤ := u.1.num * (u.1.den : ℤ)
  have hnum_ne : u.1.num ≠ 0 := Rat.num_ne_zero.mpr hu_ne
  have hden_ne : (u.1.den : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr u.1.den_nz
  have hz_ne : z ≠ 0 := mul_ne_zero hnum_ne hden_ne
  have hN_ne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz_ne
  obtain ⟨m, k, hm0, hk0, hm_sqf, hN_eq⟩ := exists_nat_sq_free_decomp z.natAbs hN_ne
  let a : ℤ := if 0 ≤ z then (m : ℤ) else -(m : ℤ)
  have ha_natAbs : a.natAbs = m := by
    dsimp [a]
    split_ifs <;> simp
  have ha_ne_int : a ≠ 0 := Int.natAbs_ne_zero.mp (ha_natAbs.symm ▸ hm0)
  have ha_ne_rat : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne_int
  have hz_eq : z = a * (k : ℤ) ^ 2 := by
    dsimp [a]
    split_ifs with hz_nonneg
    · have hz_abs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz_nonneg
      rw [← hz_abs, hN_eq]
      push_cast; ring
    · have hz_neg : z ≤ 0 := le_of_not_ge hz_nonneg
      have hz_abs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hz_neg
      have h1 : -z = (m : ℤ) * (k : ℤ) ^ 2 := by
        rw [← hz_abs, hN_eq]; push_cast; ring
      linear_combination -h1
  refine ⟨a, ha_ne_rat, ha_natAbs.symm ▸ hm_sqf, ?_⟩
  have hα_eq : α = fieldSquareClassOf ℚ hu_ne := by
    apply FieldSquareClass.ext
    rw [← hu, fieldSquareClassOf_toQuot]
    congr 1
    ext; rfl
  rw [hα_eq, fieldSquareClassOf_eq_iff]
  have hk_rat_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  set d_rat : ℚ := (u.1.den : ℚ)
  have hden_rat_ne : d_rat ≠ 0 := Nat.cast_ne_zero.mpr u.1.den_nz
  refine ⟨(k : ℚ) / d_rat, div_ne_zero hk_rat_ne hden_rat_ne, ?_⟩
  have hu_rat : u.1 = (u.1.num : ℚ) / d_rat := (Rat.num_div_den u.1).symm
  have hz_rat : (z : ℚ) = (a : ℚ) * (k : ℚ) ^ 2 := by
    exact_mod_cast hz_eq
  have hz_def : (z : ℚ) = (u.1.num : ℚ) * d_rat := by
    dsimp [z, d_rat]; push_cast; rfl
  conv_lhs => rw [hu_rat]
  field_simp [hden_rat_ne]
  linear_combination hz_def.symm.trans hz_rat

/-- Squarefree divisor elimination I: if `m ≠ 0` has no prime divisors, then `m = 1`. -/
theorem eq_one_of_forall_prime_not_dvd {m : ℕ} (_hm0 : m ≠ 0)
    (hno : ∀ q : ℕ, q.Prime → ¬ (q ∣ m)) : m = 1 := by
  by_contra hm1
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hm1
  exact hno q hq_prime hq_dvd

/-- Squarefree divisor elimination II: if `m ≠ 0` has no square prime divisors and no prime divisors
other than `p₀`, then `m = 1 ∨ m = p₀`. -/
theorem eq_one_or_prime_of_sqf {m p₀ : ℕ} (hm0 : m ≠ 0) (_hp₀ : p₀.Prime)
    (hsqf : ∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ m))
    (honly : ∀ q : ℕ, q.Prime → q ≠ p₀ → ¬ (q ∣ m)) :
    m = 1 ∨ m = p₀ := by
  by_cases hdvd : p₀ ∣ m
  · obtain ⟨m', hm'_eq⟩ := hdvd
    have hm'0 : m' ≠ 0 := fun h0 ↦ hm0 (by rw [hm'_eq, h0, mul_zero])
    have hm'1 : m' = 1 := by
      refine eq_one_of_forall_prime_not_dvd hm'0 fun q hq hq_m' ↦ ?_
      by_cases hqp : q = p₀
      · subst hqp
        apply hsqf q hq
        rw [hm'_eq, sq]
        exact Nat.mul_dvd_mul_left q hq_m'
      · exact honly q hq hqp (dvd_trans hq_m' ⟨p₀, by rw [hm'_eq, mul_comm]⟩)
    exact Or.inr (by rw [hm'_eq, hm'1, mul_one])
  · refine Or.inl (eq_one_of_forall_prime_not_dvd hm0 fun q hq ↦ ?_)
    by_cases hqp : q = p₀
    · subst hqp; exact hdvd
    · exact honly q hq hqp

/-- Squarefree divisor elimination III: if `m ≠ 0` has no square prime divisors and no prime
divisors outside `{2, p₀}`, then `m = 1 ∨ m = 2 ∨ m = p₀ ∨ m = 2 * p₀`. -/
theorem eq_one_or_two_or_prime_or_two_mul_of_sqf {m p₀ : ℕ} (hm0 : m ≠ 0) (hp₀ : p₀.Prime)
    (hsqf : ∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ m))
    (honly : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p₀ → ¬ (q ∣ m)) :
    m = 1 ∨ m = 2 ∨ m = p₀ ∨ m = 2 * p₀ := by
  by_cases hdvd2 : 2 ∣ m
  · obtain ⟨m', hm'_eq⟩ := hdvd2
    have hm'0 : m' ≠ 0 := fun h0 ↦ hm0 (by rw [hm'_eq, h0, mul_zero])
    have hm'_sqf : ∀ q : ℕ, q.Prime → ¬ (q ^ 2 ∣ m') :=
      fun q hq hq2 ↦ hsqf q hq (dvd_trans hq2 ⟨2, by rw [hm'_eq, mul_comm]⟩)
    have hm'_not2 : ¬ (2 ∣ m') := by
      intro h2m'
      apply hsqf 2 Nat.prime_two
      rw [hm'_eq, sq]
      exact Nat.mul_dvd_mul_left 2 h2m'
    have hm'_only : ∀ q : ℕ, q.Prime → q ≠ p₀ → ¬ (q ∣ m') := by
      intro q hq hqp hqm'
      by_cases hq2 : q = 2
      · subst hq2; exact hm'_not2 hqm'
      · exact honly q hq hq2 hqp (dvd_trans hqm' ⟨2, by rw [hm'_eq, mul_comm]⟩)
    rcases eq_one_or_prime_of_sqf hm'0 hp₀ hm'_sqf hm'_only with rfl | rfl
    · exact Or.inr (Or.inl (by rw [hm'_eq, mul_one]))
    · exact Or.inr (Or.inr (Or.inr hm'_eq))
  · have honly' : ∀ q : ℕ, q.Prime → q ≠ p₀ → ¬ (q ∣ m) := by
      intro q hq hqp
      by_cases hq2 : q = 2
      · subst hq2; exact hdvd2
      · exact honly q hq hq2 hqp
    rcases eq_one_or_prime_of_sqf hm0 hp₀ hsqf honly' with h1 | hp
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl hp))

/-- Real sign invariance of `fieldSquareClassOf ℝ`: equal square classes in `ℝ` have matching sign. -/
theorem real_pos_iff_of_fieldSquareClassOf_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : fieldSquareClassOf ℝ ha = fieldSquareClassOf ℝ hb) :
    0 < a ↔ 0 < b := by
  obtain ⟨r, hr0, hab⟩ := (fieldSquareClassOf_eq_iff ha hb).mp heq
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
  rw [hab]
  exact ⟨fun hpos ↦ pos_of_mul_pos_left hpos hr2.le, fun hpos ↦ mul_pos hpos hr2⟩

/-- Even `q`-adic valuation predicate `‖x‖ = q ^ (2 * m)` on `ℚ_[q]`. -/
def HasEvenPadicNorm (q : ℕ) [Fact q.Prime] (x : ℚ_[q]) : Prop :=
  ∃ m : ℤ, ‖x‖ = (q : ℝ) ^ (2 * m)

theorem hasEvenPadicNorm_of_norm_eq_one {q : ℕ} [Fact q.Prime] {x : ℚ_[q]} (hx : ‖x‖ = 1) :
    HasEvenPadicNorm q x :=
  ⟨0, by simp [hx]⟩

theorem hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq {q : ℕ} [hq : Fact q.Prime]
    {a b : ℚ_[q]} (ha : a ≠ 0) (hb : b ≠ 0)
    (heq : fieldSquareClassOf ℚ_[q] ha = fieldSquareClassOf ℚ_[q] hb) :
    HasEvenPadicNorm q a ↔ HasEvenPadicNorm q b := by
  obtain ⟨r, hr0, hab⟩ := (fieldSquareClassOf_eq_iff ha hb).mp heq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
  have hr_norm : ‖r‖ = (q : ℝ) ^ (-r.valuation) := Padic.norm_eq_zpow_neg_valuation hr0
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m + r.valuation, ?_⟩
    have hmul : ‖a‖ = ‖b‖ * ‖r‖ ^ 2 := by rw [hab, norm_mul, norm_pow]
    rw [hm, hr_norm, ← zpow_natCast, ← zpow_mul] at hmul
    have hr2_pos : 0 < ((q : ℝ) ^ (-r.valuation * (2 : ℕ))) := zpow_pos hq_pos _
    calc ‖b‖ = (q : ℝ) ^ (2 * m) * ((q : ℝ) ^ (-r.valuation * ((2 : ℕ) : ℤ)))⁻¹ := by
            apply mul_right_cancel₀ hr2_pos.ne'
            rw [inv_mul_cancel_right₀ hr2_pos.ne', ← hmul]
      _ = (q : ℝ) ^ (2 * (m + r.valuation)) := by
            rw [← zpow_neg, ← zpow_add₀ hq_pos.ne']
            congr 1; push_cast; ring
  · rintro ⟨m, hm⟩
    refine ⟨m - r.valuation, ?_⟩
    rw [hab, norm_mul, norm_pow, hm, hr_norm, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ hq_pos.ne']
    congr 1; push_cast; ring

theorem hasEvenPadicNorm_of_norm_cube_eq_sq {q : ℕ} [Fact q.Prime]
    {x y : ℚ_[q]} (hx : x ≠ 0) (hy : y ≠ 0) (hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 3) :
    HasEvenPadicNorm q x := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr (Fact.out : q.Prime).one_lt
  have hx_v : ‖x‖ = (q : ℝ) ^ (-x.valuation) := Padic.norm_eq_zpow_neg_valuation hx
  have hy_v : ‖y‖ = (q : ℝ) ^ (-y.valuation) := Padic.norm_eq_zpow_neg_valuation hy
  rw [hx_v, hy_v, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hnorm
  have hexp : -y.valuation * ((2 : ℕ) : ℤ) = -x.valuation * ((3 : ℕ) : ℤ) :=
    (zpow_right_inj₀ (by linarith) hq_gt1.ne').mp hnorm
  refine ⟨-y.valuation + x.valuation, ?_⟩
  rw [hx_v]
  congr 1
  omega

theorem hasEvenPadicNorm_of_norm_eq_sq {q : ℕ} [Fact q.Prime]
    {x y : ℚ_[q]} (hy : y ≠ 0) (hnorm : ‖y‖ ^ 2 = ‖x‖) :
    HasEvenPadicNorm q x := by
  have hy_v : ‖y‖ = (q : ℝ) ^ (-y.valuation) := Padic.norm_eq_zpow_neg_valuation hy
  refine ⟨-y.valuation, ?_⟩
  rw [← hnorm, hy_v, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast; ring

theorem padic_norm_natCast_eq_one_of_not_dvd {q k : ℕ} [hq : Fact q.Prime]
    (hk : ¬ (q ∣ k)) :
    ‖(k : ℚ_[q])‖ = 1 := by
  have hcoe : ‖((k : ℤ_[q]) : ℚ_[q])‖ = ‖(k : ℤ_[q])‖ := rfl
  have hcast : ((k : ℤ_[q]) : ℚ_[q]) = (k : ℚ_[q]) := by simp
  rw [← hcast, hcoe]
  have hle : ‖(k : ℤ_[q])‖ ≤ 1 := PadicInt.norm_le_one (k : ℤ_[q])
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd (k : ℤ_[q])).mp hlt
    have hmod := congrArg (PadicInt.toZMod (p := q)) ht
    rw [map_natCast, map_mul, map_natCast, CharP.cast_eq_zero (ZMod q) q, zero_mul] at hmod
    exact hk ((ZMod.natCast_eq_zero_iff k q).mp hmod)
  · exact heq

theorem not_dvd_natAbs_of_hasEvenPadicNorm {a : ℤ} {q : ℕ} [hq : Fact q.Prime]
    (ha_sqf : ¬ (q ^ 2 ∣ a.natAbs))
    (heven : HasEvenPadicNorm q (a : ℚ_[q])) :
    ¬ (q ∣ a.natAbs) := by
  intro hdvd
  obtain ⟨k, hk_eq⟩ := hdvd
  have hk_not_dvd : ¬ (q ∣ k) := by
    intro hqk
    apply ha_sqf
    rw [hk_eq, sq]
    exact Nat.mul_dvd_mul_left q hqk
  have ha_norm : ‖(a : ℚ_[q])‖ = (q : ℝ) ^ (-1 : ℤ) := by
    have hnorm_abs : ‖(a : ℚ_[q])‖ = ‖((a.natAbs : ℕ) : ℚ_[q])‖ := by
      rcases Int.natAbs_eq a with hpos | hneg
      · rw [hpos]; simp
      · rw [hneg]; simp
    rw [hnorm_abs, hk_eq, Nat.cast_mul, norm_mul,
      padic_norm_natCast_eq_one_of_not_dvd hk_not_dvd, mul_one]
    have hnorm_q : ‖(q : ℚ_[q])‖ = (q : ℝ)⁻¹ := Padic.norm_p (p := q)
    rw [hnorm_q, zpow_neg_one]
  obtain ⟨m, hm⟩ := heven
  rw [ha_norm] at hm
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq.1.one_lt
  have hexp : (-1 : ℤ) = 2 * m := (zpow_right_inj₀ (by linarith) hq_gt1.ne').mp hm
  omega

/-- Symmetric congruent-number curve `y² = x(x - d)(x + d) = x³ - d² x` for `d : ℕ`. -/
abbrev symmetricCongruentCurve (d : ℕ) : WeierstrassCurve ℚ :=
  cubicTwoTorsionCurve 0 (d : ℚ) (-(d : ℚ))

/-- Prime congruent-number curve `y² = x³ - p² x` for `p : ℕ`. -/
abbrev primeCongruentCurve (p : ℕ) : WeierstrassCurve ℚ :=
  symmetricCongruentCurve p

theorem symmetricCongruentCurve_one_eq_congruentCurve :
    symmetricCongruentCurve 1 = congruentCurve := by
  simpa [symmetricCongruentCurve] using cubicTwoTorsionCurve_zero_one_neg_one

theorem symmetricCongruent_h12 {d : ℕ} (hd : 0 < d) : (0 : ℚ) ≠ (d : ℚ) := by
  exact_mod_cast hd.ne

theorem symmetricCongruent_h23 {d : ℕ} (hd : 0 < d) : (d : ℚ) ≠ -(d : ℚ) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  linarith

theorem symmetricCongruent_h31 {d : ℕ} (hd : 0 < d) : -(d : ℚ) ≠ (0 : ℚ) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  linarith

instance instIsEllipticPrimeCongruentCurve (p : ℕ) [hp : Fact p.Prime] :
    (primeCongruentCurve p).IsElliptic :=
  cubicTwoTorsionCurve_isElliptic
    (symmetricCongruent_h12 hp.1.pos)
    (symmetricCongruent_h23 hp.1.pos)
    (symmetricCongruent_h31 hp.1.pos)

/-- Local archimedean (`v = ∞`) sign matching on `symmetricCongruentCurve d` (`d > 0`):
every point `P_ℝ ∈ W_d(ℝ)` has matching signs on its two square-class Kummer coordinates. -/
theorem symmetricCongruent_real_sign_eq {d : ℕ} (hd : 0 < d)
    (P_R : ((symmetricCongruentCurve d).toAffine.baseChange ℝ).Point)
    {a b : ℤ} (ha : (a : ℚ) ≠ 0) (hb : (b : ℚ) ≠ 0)
    (hmatch :
      (mapFieldSquareClassHom (algebraMap ℚ ℝ) (fieldSquareClassOf ℚ ha),
       mapFieldSquareClassHom (algebraMap ℚ ℝ) (fieldSquareClassOf ℚ hb)) =
        cubicClassicalKummer (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
          (symmetricCongruent_h31 hd) ℝ P_R) :
    (0 < a ↔ 0 < b) := by
  have h1 := (congrArg Prod.fst hmatch).symm.trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℝ) ha)
  have h2 := (congrArg Prod.snd hmatch).symm.trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℝ) hb)
  have hd_R : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  suffices hreal : (0 : ℝ) < (a : ℝ) ↔ (0 : ℝ) < (b : ℝ) by
    exact ⟨fun h ↦ Int.cast_pos.mp (hreal.mp (Int.cast_pos.mpr h)),
           fun h ↦ Int.cast_pos.mp (hreal.mpr (Int.cast_pos.mpr h))⟩
  have ha_cast : (algebraMap ℚ ℝ (a : ℚ)) = (a : ℝ) := by simp
  have hb_cast : (algebraMap ℚ ℝ (b : ℚ)) = (b : ℝ) := by simp
  rcases P_R with _ | ⟨x, y, hns⟩
  · dsimp [cubicClassicalKummer] at h1 h2
    rw [← fieldSquareClassOf_one ℝ] at h1 h2
    have hpos_a := (real_pos_iff_of_fieldSquareClassOf_eq one_ne_zero _ h1).mp zero_lt_one
    have hpos_b := (real_pos_iff_of_fieldSquareClassOf_eq one_ne_zero _ h2).mp zero_lt_one
    rw [ha_cast] at hpos_a
    rw [hb_cast] at hpos_b
    exact ⟨fun _ ↦ hpos_b, fun _ ↦ hpos_a⟩
  · dsimp only [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx0 hxd
    · have hc1_neg : ¬ (0 : ℝ) < algebraMap ℚ ℝ ((0 : ℚ) - (d : ℚ)) *
          algebraMap ℚ ℝ ((0 : ℚ) - -(d : ℚ)) := by
        have hval : algebraMap ℚ ℝ ((0 : ℚ) - (d : ℚ)) *
            algebraMap ℚ ℝ ((0 : ℚ) - -(d : ℚ)) = -((d : ℝ) ^ 2) := by push_cast; ring
        rw [hval]; nlinarith
      have hc2_neg : ¬ (0 : ℝ) < algebraMap ℚ ℝ ((0 : ℚ) - (d : ℚ)) := by
        have hval : algebraMap ℚ ℝ ((0 : ℚ) - (d : ℚ)) = -(d : ℝ) := by push_cast; ring
        rw [hval]; linarith
      have hna := mt (real_pos_iff_of_fieldSquareClassOf_eq _ _ h1).mpr hc1_neg
      have hnb := mt (real_pos_iff_of_fieldSquareClassOf_eq _ _ h2).mpr hc2_neg
      rw [ha_cast] at hna; rw [hb_cast] at hnb
      exact ⟨fun h ↦ False.elim (hna h), fun h ↦ False.elim (hnb h)⟩
    · have hc1_pos : (0 : ℝ) < algebraMap ℚ ℝ ((d : ℚ) - 0) := by
        have hval : algebraMap ℚ ℝ ((d : ℚ) - 0) = (d : ℝ) := by push_cast; ring
        rw [hval]; exact hd_R
      have hc2_pos : (0 : ℝ) < algebraMap ℚ ℝ ((d : ℚ) - 0) *
          algebraMap ℚ ℝ ((d : ℚ) - -(d : ℚ)) := by
        have hval : algebraMap ℚ ℝ ((d : ℚ) - 0) *
            algebraMap ℚ ℝ ((d : ℚ) - -(d : ℚ)) = 2 * (d : ℝ) ^ 2 := by push_cast; ring
        rw [hval]; positivity
      have hpa := (real_pos_iff_of_fieldSquareClassOf_eq _ _ h1).mp hc1_pos
      have hpb := (real_pos_iff_of_fieldSquareClassOf_eq _ _ h2).mp hc2_pos
      rw [ha_cast] at hpa; rw [hb_cast] at hpb
      exact ⟨fun _ ↦ hpb, fun _ ↦ hpa⟩
    · have heq := (cubicTwoTorsionCurve_nonsingular_iff
        (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
        (symmetricCongruent_h31 hd) x y).mp hns
      have heq_R : y ^ 2 = x * (x - (d : ℝ)) * (x + (d : ℝ)) := by
        have h0 : algebraMap ℚ ℝ 0 = 0 := map_zero _
        have hd1 : algebraMap ℚ ℝ (d : ℚ) = (d : ℝ) := by simp
        have hd2 : algebraMap ℚ ℝ (-(d : ℚ)) = -(d : ℝ) := by simp
        rw [h0, hd1, hd2, sub_zero, sub_neg_eq_add] at heq
        exact heq
      have hiff_x : (0 : ℝ) < x - algebraMap ℚ ℝ 0 ↔ (0 : ℝ) < x - algebraMap ℚ ℝ (d : ℚ) := by
        have h0 : algebraMap ℚ ℝ 0 = 0 := map_zero _
        have hd1 : algebraMap ℚ ℝ (d : ℚ) = (d : ℝ) := by simp
        have hne_d : x ≠ (d : ℝ) := by rwa [hd1] at hxd
        rw [h0, hd1, sub_zero]
        constructor
        · intro hx_pos
          have hnonneg : 0 ≤ x * (x - (d : ℝ)) * (x + (d : ℝ)) := by
            rw [← heq_R]; exact sq_nonneg y
          have hsum_pos : 0 < x + (d : ℝ) := by linarith
          have hprod_pos : 0 < x * (x + (d : ℝ)) := mul_pos hx_pos hsum_pos
          have hrew : x * (x + (d : ℝ)) * (x - (d : ℝ)) ≥ 0 := by linarith
          have hsub_nonneg : 0 ≤ x - (d : ℝ) := nonneg_of_mul_nonneg_right hrew hprod_pos
          exact lt_of_le_of_ne hsub_nonneg (Ne.symm (sub_ne_zero.mpr hne_d))
        · intro hsub_pos
          linarith
      have hpa := real_pos_iff_of_fieldSquareClassOf_eq _ _ h1
      have hpb := real_pos_iff_of_fieldSquareClassOf_eq _ _ h2
      rw [ha_cast] at hpa; rw [hb_cast] at hpb
      exact hpa.symm.trans (hiff_x.trans hpb)

/-- Local `q`-adic valuation parity of the FIRST Kummer coordinate on `symmetricCongruentCurve d`
at every prime `q` with `¬ (q ∣ d)` (including `q = 2` whenever `d` is odd!). -/
theorem symmetricCongruent_first_coord_not_dvd {d q : ℕ} (hd : 0 < d) [hq : Fact q.Prime]
    (hqd : ¬ (q ∣ d))
    (P_q : ((symmetricCongruentCurve d).toAffine.baseChange ℚ_[q]).Point)
    {a : ℤ} (ha : (a : ℚ) ≠ 0) (ha_sqf : ¬ (q ^ 2 ∣ a.natAbs))
    (hmatch1 :
      mapFieldSquareClassHom (algebraMap ℚ ℚ_[q]) (fieldSquareClassOf ℚ ha) =
        (cubicClassicalKummer (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
          (symmetricCongruent_h31 hd) ℚ_[q] P_q).1) :
    ¬ (q ∣ a.natAbs) := by
  apply not_dvd_natAbs_of_hasEvenPadicNorm ha_sqf
  have h1 := hmatch1.symm.trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[q]) ha)
  have ha_cast : (algebraMap ℚ ℚ_[q] (a : ℚ)) = (a : ℚ_[q]) := by simp
  have hd_norm : ‖(d : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hqd
  rcases P_q with _ | ⟨x, y, hns⟩
  · dsimp [cubicClassicalKummer] at h1
    rw [← fieldSquareClassOf_one ℚ_[q]] at h1
    have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mp
      (hasEvenPadicNorm_of_norm_eq_one norm_one)
    rwa [ha_cast] at hev
  · dsimp only [cubicClassicalKummer] at h1
    split_ifs at h1 with hx0 hxd
    · have hnorm1 : ‖algebraMap ℚ ℚ_[q] ((0 : ℚ) - (d : ℚ)) *
          algebraMap ℚ ℚ_[q] ((0 : ℚ) - -(d : ℚ))‖ = 1 := by
        have hval : algebraMap ℚ ℚ_[q] ((0 : ℚ) - (d : ℚ)) *
            algebraMap ℚ ℚ_[q] ((0 : ℚ) - -(d : ℚ)) = -((d : ℚ_[q]) ^ 2) := by
          push_cast; ring
        rw [hval, norm_neg, norm_pow, hd_norm, one_pow]
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mp
        (hasEvenPadicNorm_of_norm_eq_one hnorm1)
      rwa [ha_cast] at hev
    · have hnorm1 : ‖algebraMap ℚ ℚ_[q] ((d : ℚ) - 0)‖ = 1 := by
        have hval : algebraMap ℚ ℚ_[q] ((d : ℚ) - 0) = (d : ℚ_[q]) := by push_cast; ring
        rw [hval, hd_norm]
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mp
        (hasEvenPadicNorm_of_norm_eq_one hnorm1)
      rwa [ha_cast] at hev
    · have heq := (cubicTwoTorsionCurve_nonsingular_iff
        (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
        (symmetricCongruent_h31 hd) x y).mp hns
      have h0_cast : algebraMap ℚ ℚ_[q] 0 = 0 := map_zero _
      have hd_cast : algebraMap ℚ ℚ_[q] (d : ℚ) = (d : ℚ_[q]) := by simp
      have hnd_cast : algebraMap ℚ ℚ_[q] (-(d : ℚ)) = -(d : ℚ_[q]) := by simp
      have heq_q : y ^ 2 = x * (x ^ 2 - (d : ℚ_[q]) ^ 2) := by
        rw [h0_cast, hd_cast, hnd_cast] at heq
        linear_combination heq
      have hx_ne0 : x ≠ 0 := by rwa [h0_cast] at hx0
      have hev_sub : HasEvenPadicNorm q (x - algebraMap ℚ ℚ_[q] 0) := by
        rw [h0_cast, sub_zero]
        by_cases hxnd : x = -(d : ℚ_[q])
        · rw [hxnd]
          exact hasEvenPadicNorm_of_norm_eq_one (by rw [norm_neg, hd_norm])
        · have hy_ne0 : y ≠ 0 := by
            intro hy0
            rw [hy0, zero_pow two_ne_zero] at heq_q
            have hfac : x * ((x - (d : ℚ_[q])) * (x + (d : ℚ_[q]))) = 0 := by
              linear_combination -heq_q
            rcases mul_eq_zero.mp hfac with h0' | hpm
            · exact hx_ne0 h0'
            · rcases mul_eq_zero.mp hpm with hpos_d | hneg_d
              · exact hxd (by rw [hd_cast]; exact sub_eq_zero.mp hpos_d)
              · exact hxnd (eq_neg_of_add_eq_zero_left hneg_d)
          rcases lt_trichotomy ‖x‖ 1 with hlt1 | heq1 | hgt1
          · have hx2_lt1 : ‖x ^ 2‖ < ‖-((d : ℚ_[q]) ^ 2)‖ := by
              rw [norm_pow, norm_neg, norm_pow, hd_norm, one_pow]
              nlinarith [norm_nonneg x]
            have hdiff_1 : ‖x ^ 2 - (d : ℚ_[q]) ^ 2‖ = 1 := by
              rw [sub_eq_add_neg, add_comm,
                padic_norm_add_eq_left_of_lt hx2_lt1, norm_neg, norm_pow, hd_norm, one_pow]
            have hy2 : ‖y‖ ^ 2 = ‖x‖ := by
              have hn := congrArg norm heq_q
              rw [norm_pow, norm_mul, hdiff_1, mul_one] at hn
              exact hn
            exact hasEvenPadicNorm_of_norm_eq_sq hy_ne0 hy2
          · exact hasEvenPadicNorm_of_norm_eq_one heq1
          · have hx2_gt1 : ‖-((d : ℚ_[q]) ^ 2)‖ < ‖x ^ 2‖ := by
              rw [norm_neg, norm_pow, norm_pow, hd_norm, one_pow]
              nlinarith
            have hdiff_x2 : ‖x ^ 2 - (d : ℚ_[q]) ^ 2‖ = ‖x‖ ^ 2 := by
              rw [sub_eq_add_neg, padic_norm_add_eq_left_of_lt hx2_gt1, norm_pow]
            have hy2 : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
              have hn := congrArg norm heq_q
              rw [norm_pow, norm_mul, hdiff_x2] at hn
              linear_combination hn
            exact hasEvenPadicNorm_of_norm_cube_eq_sq hx_ne0 hy_ne0 hy2
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mp hev_sub
      rwa [ha_cast] at hev

/-- Local `q`-adic valuation parity of the SECOND Kummer coordinate on `symmetricCongruentCurve d`
at every odd prime `q ≠ 2` with `¬ (q ∣ d)`. -/
theorem symmetricCongruent_second_coord_not_dvd {d q : ℕ} (hd : 0 < d) [hq : Fact q.Prime]
    (hq2 : q ≠ 2) (hqd : ¬ (q ∣ d))
    (P_q : ((symmetricCongruentCurve d).toAffine.baseChange ℚ_[q]).Point)
    {b : ℤ} (hb : (b : ℚ) ≠ 0) (hb_sqf : ¬ (q ^ 2 ∣ b.natAbs))
    (hmatch2 :
      mapFieldSquareClassHom (algebraMap ℚ ℚ_[q]) (fieldSquareClassOf ℚ hb) =
        (cubicClassicalKummer (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
          (symmetricCongruent_h31 hd) ℚ_[q] P_q).2) :
    ¬ (q ∣ b.natAbs) := by
  apply not_dvd_natAbs_of_hasEvenPadicNorm hb_sqf
  have h2 := hmatch2.symm.trans (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[q]) hb)
  have hb_cast : (algebraMap ℚ ℚ_[q] (b : ℚ)) = (b : ℚ_[q]) := by simp
  have hd_norm : ‖(d : ℚ_[q])‖ = 1 := padic_norm_natCast_eq_one_of_not_dvd hqd
  have h2_not_dvd : ¬ (q ∣ 2) := fun hdvd ↦
    hq2 (le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hq.1.two_le)
  have h2_norm : ‖(2 : ℚ_[q])‖ = 1 := by
    simpa using padic_norm_natCast_eq_one_of_not_dvd (k := 2) h2_not_dvd
  rcases P_q with _ | ⟨x, y, hns⟩
  · dsimp [cubicClassicalKummer] at h2
    rw [← fieldSquareClassOf_one ℚ_[q]] at h2
    have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h2).mp
      (hasEvenPadicNorm_of_norm_eq_one norm_one)
    rwa [hb_cast] at hev
  · dsimp only [cubicClassicalKummer] at h2
    split_ifs at h2 with hx0 hxd
    · have hnorm1 : ‖algebraMap ℚ ℚ_[q] ((0 : ℚ) - (d : ℚ))‖ = 1 := by
        have hval : algebraMap ℚ ℚ_[q] ((0 : ℚ) - (d : ℚ)) = -(d : ℚ_[q]) := by push_cast; ring
        rw [hval, norm_neg, hd_norm]
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h2).mp
        (hasEvenPadicNorm_of_norm_eq_one hnorm1)
      rwa [hb_cast] at hev
    · have hnorm1 : ‖algebraMap ℚ ℚ_[q] ((d : ℚ) - 0) *
          algebraMap ℚ ℚ_[q] ((d : ℚ) - -(d : ℚ))‖ = 1 := by
        have hval : algebraMap ℚ ℚ_[q] ((d : ℚ) - 0) *
            algebraMap ℚ ℚ_[q] ((d : ℚ) - -(d : ℚ)) = (2 : ℚ_[q]) * (d : ℚ_[q]) ^ 2 := by
          push_cast; ring
        rw [hval, norm_mul, norm_pow, h2_norm, hd_norm, one_pow, mul_one]
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h2).mp
        (hasEvenPadicNorm_of_norm_eq_one hnorm1)
      rwa [hb_cast] at hev
    · have heq := (cubicTwoTorsionCurve_nonsingular_iff
        (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd)
        (symmetricCongruent_h31 hd) x y).mp hns
      have h0_cast : algebraMap ℚ ℚ_[q] 0 = 0 := map_zero _
      have hd_cast : algebraMap ℚ ℚ_[q] (d : ℚ) = (d : ℚ_[q]) := by simp
      have hnd_cast : algebraMap ℚ ℚ_[q] (-(d : ℚ)) = -(d : ℚ_[q]) := by simp
      set z : ℚ_[q] := x - (d : ℚ_[q])
      have hz_ne0 : z ≠ 0 := sub_ne_zero.mpr (by rwa [hd_cast] at hxd)
      have heq_z : y ^ 2 = (z + (d : ℚ_[q])) * z * (z + (2 : ℚ_[q]) * (d : ℚ_[q])) := by
        rw [h0_cast, hd_cast, hnd_cast] at heq
        dsimp [z]
        linear_combination heq
      have h2d_norm : ‖(2 : ℚ_[q]) * (d : ℚ_[q])‖ = 1 := by
        rw [norm_mul, h2_norm, hd_norm, mul_one]
      have hev_z : HasEvenPadicNorm q (x - algebraMap ℚ ℚ_[q] (d : ℚ)) := by
        rw [hd_cast]
        change HasEvenPadicNorm q z
        by_cases hxnd : x = -(d : ℚ_[q])
        · have hzn : z = -((2 : ℚ_[q]) * (d : ℚ_[q])) := by
            dsimp [z]; rw [hxnd]; ring
          rw [hzn]
          exact hasEvenPadicNorm_of_norm_eq_one (by rw [norm_neg, h2d_norm])
        · have hy_ne0 : y ≠ 0 := by
            intro hy0
            rw [hy0, zero_pow two_ne_zero] at heq_z
            rcases mul_eq_zero.mp heq_z.symm with h12 | h3
            · rcases mul_eq_zero.mp h12 with h1' | h2'
              · apply hx0; rw [h0_cast]; dsimp [z] at h1'; linear_combination h1'
              · exact hz_ne0 h2'
            · apply hxnd; dsimp [z] at h3; linear_combination h3
          rcases lt_trichotomy ‖z‖ 1 with hlt1 | heq1 | hgt1
          · have hn1 : ‖z + (d : ℚ_[q])‖ = 1 := by
              rw [add_comm, padic_norm_add_eq_left_of_lt (by rwa [hd_norm]), hd_norm]
            have hn2 : ‖z + (2 : ℚ_[q]) * (d : ℚ_[q])‖ = 1 := by
              rw [add_comm, padic_norm_add_eq_left_of_lt (by rwa [h2d_norm]), h2d_norm]
            have hy2 : ‖y‖ ^ 2 = ‖z‖ := by
              have hn := congrArg norm heq_z
              rw [norm_pow, norm_mul, norm_mul, hn1, hn2, one_mul, mul_one] at hn
              exact hn
            exact hasEvenPadicNorm_of_norm_eq_sq hy_ne0 hy2
          · exact hasEvenPadicNorm_of_norm_eq_one heq1
          · have hn1 : ‖z + (d : ℚ_[q])‖ = ‖z‖ :=
              padic_norm_add_eq_left_of_lt (by rwa [hd_norm])
            have hn2 : ‖z + (2 : ℚ_[q]) * (d : ℚ_[q])‖ = ‖z‖ :=
              padic_norm_add_eq_left_of_lt (by rwa [h2d_norm])
            have hy2 : ‖y‖ ^ 2 = ‖z‖ ^ 3 := by
              have hn := congrArg norm heq_z
              rw [norm_pow, norm_mul, norm_mul, hn1, hn2] at hn
              linear_combination hn
            exact hasEvenPadicNorm_of_norm_cube_eq_sq hz_ne0 hy_ne0 hy2
      have hev := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h2).mp hev_z
      rwa [hb_cast] at hev

/-- Helper converting a rational `2`-torsion affine point on `(W.toAffine.baseChange ℚ)` into an
element of `nsmulTorsionSubgroup W.toAffine.Point 2`. -/
def cubicRatTorsionElem {e₁ e₂ e₃ : ℚ}
    (P : ((cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.baseChange ℚ).Point)
    (h2P : (2 : ℕ) • P = 0) :
    nsmulTorsionSubgroup (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point 2 :=
  ⟨(ratBaseChangePointEquiv (cubicTwoTorsionCurve e₁ e₂ e₃)).symm P, by
    show (2 : ℕ) • (ratBaseChangePointEquiv (cubicTwoTorsionCurve e₁ e₂ e₃)).symm P = 0
    rw [← map_nsmul, h2P, map_zero]⟩

/-- Explicit evaluation of the `4` rational `2`-torsion Kummer images on `symmetricCongruentCurve d`:
`0 ↦ (0, 0)`, `(0, 0) ↦ ([-1], [-d])`, `(d, 0) ↦ ([d], [2])`, `(-d, 0) ↦ ([-d], [-2 d])`. -/
theorem symmetricCongruent_torsion_kummer_images {d : ℕ} (hd : 0 < d) :
    letI := cubicTwoTorsionCurve_isElliptic
      (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)
    let W := symmetricCongruentCurve d
    let eG := cubicGlobalCohomologyEquiv
      (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)
    let e_base := ratBaseChangePointEquiv W
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hnd_ne : -(d : ℚ) ≠ 0 := neg_ne_zero.mpr hd_ne
    have hn1_ne : (-1 : ℚ) ≠ 0 := by norm_num
    have h2_ne : (2 : ℚ) ≠ 0 := by norm_num
    have hn2d_ne : -(2 * (d : ℚ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h2_ne hd_ne)
    eG (globalKummerHom W two_pos 0) = (0, 0) ∧
    eG (globalKummerHom W two_pos
        (e_base.symm (cubicTorsionPt₁ (symmetricCongruent_h12 hd)
          (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)))) =
      (fieldSquareClassOf ℚ hn1_ne, fieldSquareClassOf ℚ hnd_ne) ∧
    eG (globalKummerHom W two_pos
        (e_base.symm (cubicTorsionPt₂ (symmetricCongruent_h12 hd)
          (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)))) =
      (fieldSquareClassOf ℚ hd_ne, fieldSquareClassOf ℚ h2_ne) ∧
    eG (globalKummerHom W two_pos
        (e_base.symm (cubicTorsionPt₃ (symmetricCongruent_h12 hd)
          (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)))) =
      (fieldSquareClassOf ℚ hnd_ne, fieldSquareClassOf ℚ hn2d_ne) := by
  let _ := cubicTwoTorsionCurve_isElliptic
    (symmetricCongruent_h12 hd) (symmetricCongruent_h23 hd) (symmetricCongruent_h31 hd)
  let h12 := symmetricCongruent_h12 hd
  let h23 := symmetricCongruent_h23 hd
  let h31 := symmetricCongruent_h31 hd
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨by rw [map_zero, map_zero]; rfl, ?_, ?_, ?_⟩
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31, AddEquiv.apply_symm_apply]
    dsimp only [cubicTorsionPt₁, cubicClassicalKummer]
    split_ifs with h0 _
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨(d : ℚ), hd_ne, by push_cast; ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by push_cast; ring⟩
    · exact False.elim (h0 rfl)
    · exact False.elim (h0 rfl)
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31, AddEquiv.apply_symm_apply]
    dsimp only [cubicTorsionPt₂, cubicClassicalKummer]
    split_ifs with h0 h2'
    · exact False.elim (h12 (by simpa using h0.symm))
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by push_cast; ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨(d : ℚ), hd_ne, by push_cast; ring⟩
    · exact False.elim (h2' rfl)
  · rw [cubicGlobalCohomologyEquiv_globalKummerHom h12 h23 h31, AddEquiv.apply_symm_apply]
    dsimp only [cubicTorsionPt₃, cubicClassicalKummer]
    split_ifs with h0 h2'
    · exact False.elim (h31 (by simpa using h0))
    · exact False.elim (h23 (by simpa using h2'.symm))
    · apply Prod.ext
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by push_cast; ring⟩
      · rw [fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by push_cast; ring⟩

/-- Master `2`-Selmer descent criterion for complete-`2`-torsion curves:
if the `4` rational `2`-torsion points surject onto `ellipticSelmer W two_pos` under
`globalKummerHom W two_pos`, then unconditionally:
1. `Finite (ellipticSelmer W two_pos)` and `Nat.card (ellipticSelmer W two_pos) = 4`;
2. `nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥`;
3. `IsMordellWeilBasisModTorsion W ![]` (`rank W(ℚ) = 0`) and `bsdRegulator W ![] = 1`;
4. `∀ Q : W.toAffine.Point, IsOfFinAddOrder Q` (every rational point is torsion). -/
theorem rank_zero_and_two_selmer_card_four_of_torsion_surj {e₁ e₂ e₃ : ℚ}
    (h₁₂ : e₁ ≠ e₂) (h₂₃ : e₂ ≠ e₃) (h₃₁ : e₃ ≠ e₁)
    (hsurj :
      letI := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
      ∀ s : ellipticSelmer (cubicTwoTorsionCurve e₁ e₂ e₃) two_pos,
        ∃ T : nsmulTorsionSubgroup (cubicTwoTorsionCurve e₁ e₂ e₃).toAffine.Point 2,
          globalKummerHom (cubicTwoTorsionCurve e₁ e₂ e₃) two_pos T.1 = s.1) :
    letI := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
    let W := cubicTwoTorsionCurve e₁ e₂ e₃
    Finite (ellipticSelmer W two_pos) ∧
    Nat.card (ellipticSelmer W two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥ ∧
    IsMordellWeilBasisModTorsion W ![] ∧
    bsdRegulator W ![] = 1 ∧
    (∀ Q : W.toAffine.Point, IsOfFinAddOrder Q) := by
  let _ := cubicTwoTorsionCurve_isElliptic h₁₂ h₂₃ h₃₁
  let W := cubicTwoTorsionCurve e₁ e₂ e₃
  have _ : Finite (nsmulTorsionSubgroup W.toAffine.Point 2) :=
    Nat.finite_of_card_ne_zero (by rw [card_rational_two_torsion_cubic h₁₂ h₂₃ h₃₁]; norm_num)
  let τ : nsmulTorsionSubgroup W.toAffine.Point 2 → ellipticSelmer W two_pos :=
    fun T ↦ ⟨globalKummerHom W two_pos T.1, globalKummerHom_mem_ellipticSelmer W two_pos T.1⟩
  have hτ_surj : Function.Surjective τ := by
    intro s
    obtain ⟨T, hT⟩ := hsurj s
    exact ⟨T, Subtype.ext hT⟩
  have hfin_sel : Finite (ellipticSelmer W two_pos) := Finite.of_surjective τ hτ_surj
  have hle4 : Nat.card (ellipticSelmer W two_pos) ≤ 4 := by
    let _ : Fintype (nsmulTorsionSubgroup W.toAffine.Point 2) := Fintype.ofFinite _
    let _ : Fintype (ellipticSelmer W two_pos) := Fintype.ofFinite _
    have hle := Fintype.card_le_of_surjective τ hτ_surj
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_rational_two_torsion_cubic h₁₂ h₂₃ h₃₁] at hle
    exact hle
  obtain ⟨r, P, hP⟩ :=
    (@exists_isMordellWeilBasisModTorsion_of_finite_selmer W _ 2 (by norm_num) hfin_sel).2.2
  have hcard_mw :
      Nat.card (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) = 2 ^ r * 4 := by
    rw [card_mordellWeilQuotient W hP two_pos, card_rational_two_torsion_cubic h₁₂ h₂₃ h₃₁]
  let rangeSub := (selmerKummerQuotientHom W two_pos).range
  have hcard_range : Nat.card rangeSub = 2 ^ r * 4 := by
    let e_range :
        (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point 2) ≃+ rangeSub :=
      AddEquiv.ofBijective (selmerKummerQuotientHom W two_pos).rangeRestrict
        ⟨fun x y hxy ↦ selmerKummerQuotientHom_injective W two_pos (congrArg Subtype.val hxy),
         (selmerKummerQuotientHom W two_pos).rangeRestrict_surjective⟩
    rw [← Nat.card_congr e_range.toEquiv, hcard_mw]
  have hfin_sha2 : Finite (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Finite.of_equiv _ (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv
  have hsha2_pos : 0 < Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
    Nat.card_pos
  have hcard_sel_prod :
      Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) * (2 ^ r * 4) =
        Nat.card (ellipticSelmer W two_pos) := by
    have hind := AddSubgroup.index_mul_card rangeSub
    unfold AddSubgroup.index at hind
    rw [Nat.card_congr (ellipticSelmerQuotientEquivShaTorsion W two_pos).toEquiv,
      hcard_range] at hind
    exact hind
  have hr_pos_pow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
  have hcard_sel4 : Nat.card (ellipticSelmer W two_pos) = 4 := by
    nlinarith
  have hsha2_card1 : Nat.card (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 1 := by
    nlinarith
  have hpow1 : 2 ^ r = 1 := by
    nlinarith
  have hr0 : r = 0 := by
    by_contra hr_ne
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hr_ne)
    omega
  subst hr0
  have hsha2_bot : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let _ : Fintype (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hsha2_card1
    have hsub : Subsingleton (nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) :=
      Fintype.card_le_one_iff_subsingleton.mp hsha2_card1.le
    have hEq : (⟨x, hx⟩ : nsmulTorsionSubgroup (ellipticTateShafarevich W) 2) = 0 :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val hEq
  have hall_tors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q := by
    intro Q
    obtain ⟨T, c, hT, hQ⟩ := hP.2 Q
    rw [hQ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hT
  have hbasis0 : IsMordellWeilBasisModTorsion W ![] := by
    refine ⟨Fintype.linearIndependent_iff.mpr fun c _ i ↦ Fin.elim0 i, ?_⟩
    intro Q
    exact ⟨Q, ![], hall_tors Q, by simp⟩
  have hreg1 : bsdRegulator W ![] = 1 := by
    unfold bsdRegulator
    simp
  exact ⟨hfin_sel, hcard_sel4, hsha2_bot, hbasis0, hreg1, hall_tors⟩

/-- Auxiliary descent theorem on `symmetricCongruentCurve 1` (transported below to
`congruentCurve`). -/
theorem symmetricCongruentCurve_one_descent :
    letI := cubicTwoTorsionCurve_isElliptic
      (symmetricCongruent_h12 Nat.one_pos)
      (symmetricCongruent_h23 Nat.one_pos)
      (symmetricCongruent_h31 Nat.one_pos)
    let W := symmetricCongruentCurve 1
    Finite (ellipticSelmer W two_pos) ∧
    Nat.card (ellipticSelmer W two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich W) 2 = ⊥ ∧
    IsMordellWeilBasisModTorsion W ![] ∧
    bsdRegulator W ![] = 1 ∧
    (∀ Q : W.toAffine.Point, IsOfFinAddOrder Q) := by
  have hd1 : 0 < (1 : ℕ) := Nat.one_pos
  let h12 := symmetricCongruent_h12 hd1
  let h23 := symmetricCongruent_h23 hd1
  let h31 := symmetricCongruent_h31 hd1
  refine rank_zero_and_two_selmer_card_four_of_torsion_surj h12 h23 h31 ?_
  let _ := cubicTwoTorsionCurve_isElliptic h12 h23 h31
  let W := symmetricCongruentCurve 1
  let eG := cubicGlobalCohomologyEquiv h12 h23 h31
  obtain ⟨hT0, hT1, hT2, _⟩ := symmetricCongruent_torsion_kummer_images hd1
  intro s
  obtain ⟨a, ha_ne, ha_sqf, ha_eq⟩ := exists_squarefree_int_rep (eG s.1).1
  have ha_abs1 : a.natAbs = 1 := by
    refine eq_one_of_forall_prime_not_dvd
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp ha_ne)) fun q hq ↦ ?_
    let _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨P_q, hPq⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inr ⟨q, hq⟩)
    exact symmetricCongruent_first_coord_not_dvd hd1 hq.not_dvd_one P_q ha_ne (ha_sqf q hq)
      (by rw [← ha_eq]; exact congrArg Prod.fst hPq)
  have hex_Ta : ∃ T_a : nsmulTorsionSubgroup W.toAffine.Point 2,
      (eG (globalKummerHom W two_pos T_a.1)).1 = (eG s.1).1 := by
    rcases Int.natAbs_eq_iff.mp ha_abs1 with rfl | rfl
    · refine ⟨0, ?_⟩
      change (eG (globalKummerHom W two_pos 0)).1 = (eG s.1).1
      rw [hT0, ha_eq]
      simpa using (fieldSquareClassOf_one ℚ).symm
    · refine ⟨cubicRatTorsionElem (cubicTorsionPt₁ h12 h23 h31)
        (two_nsmul_cubicTorsion_zero _), ?_⟩
      change (eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31)))).1 = (eG s.1).1
      rw [hT1, ha_eq, fieldSquareClassOf_eq_iff]
      exact ⟨1, one_ne_zero, by norm_num⟩
  obtain ⟨T_a, hTa⟩ := hex_Ta
  let s' : ellipticSelmer W two_pos :=
    s - ⟨globalKummerHom W two_pos T_a.1, globalKummerHom_mem_ellipticSelmer W two_pos T_a.1⟩
  have hs'_fst : (eG s'.1).1 = 0 := by
    change (eG (s.1 - globalKummerHom W two_pos T_a.1)).1 = 0
    rw [map_sub, Prod.fst_sub, hTa, sub_self]
  obtain ⟨b, hb_ne, hb_sqf, hb_eq⟩ := exists_squarefree_int_rep (eG s'.1).2
  have hb_pos : 0 < b := by
    obtain ⟨P_R, hPR⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inl ())
    have h1_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) := by
      rw [hs'_fst]; simpa using (fieldSquareClassOf_one ℚ).symm
    refine (symmetricCongruent_real_sign_eq hd1 P_R
      (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne ?_).mp Int.one_pos
    rw [← h1_eq, ← hb_eq]
    exact hPR
  have hb_abs_12 : b.natAbs = 1 ∨ b.natAbs = 2 := by
    refine eq_one_or_prime_of_sqf
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hb_ne)) Nat.prime_two hb_sqf fun q hq hq2 ↦ ?_
    let _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨P_q, hPq⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inr ⟨q, hq⟩)
    exact symmetricCongruent_second_coord_not_dvd hd1 hq2 hq.not_dvd_one P_q hb_ne (hb_sqf q hq)
      (by rw [← hb_eq]; exact congrArg Prod.snd hPq)
  have hb_eq_natAbs : b = (b.natAbs : ℤ) := (Int.natAbs_of_nonneg hb_pos.le).symm
  have hex_Tb : ∃ T_b : nsmulTorsionSubgroup W.toAffine.Point 2,
      globalKummerHom W two_pos T_b.1 = s'.1 := by
    rcases hb_abs_12 with hb1 | hb2
    · have hb_val : b = 1 := by rw [hb_eq_natAbs, hb1]; rfl
      subst hb_val
      refine ⟨0, ?_⟩
      apply eG.injective
      change eG (globalKummerHom W two_pos 0) = eG s'.1
      rw [hT0]
      apply Prod.ext
      · exact hs'_fst.symm
      · rw [hb_eq]; simpa using (fieldSquareClassOf_one ℚ).symm
    · have hb_val : b = 2 := by rw [hb_eq_natAbs, hb2]; rfl
      subst hb_val
      refine ⟨cubicRatTorsionElem (cubicTorsionPt₂ h12 h23 h31)
        (two_nsmul_cubicTorsion_zero _), ?_⟩
      apply eG.injective
      change eG (globalKummerHom W two_pos
        ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31))) = eG s'.1
      rw [hT2]
      apply Prod.ext
      · rw [hs'_fst]; simpa using fieldSquareClassOf_one ℚ
      · rw [hb_eq, fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by norm_num⟩
  obtain ⟨T_b, hTb⟩ := hex_Tb
  refine ⟨T_a + T_b, ?_⟩
  show globalKummerHom W two_pos (T_a.1 + T_b.1) = s.1
  rw [map_add, hTb]
  change globalKummerHom W two_pos T_a.1 + (s.1 - globalKummerHom W two_pos T_a.1) = s.1
  abel

/-- **Unconditional `2`-Selmer, `Ш[2] = 0`, Rank-`0`, and Exact `#E(ℚ) = 4` Theorem on
`congruentCurve` (`y² = x³ - x`)**:
Proves unconditionally (with zero unproven hypotheses) that:
1. `Finite (ellipticSelmer congruentCurve two_pos)` and
   `Nat.card (ellipticSelmer congruentCurve two_pos) = 4`;
2. `nsmulTorsionSubgroup (ellipticTateShafarevich congruentCurve) 2 = ⊥` (and
   `padicValNat 2 (shaCard congruentCurve) = 0` whenever
   `[Finite (ellipticTateShafarevich congruentCurve)]`);
3. `IsMordellWeilBasisModTorsion congruentCurve ![]` and `bsdRegulator congruentCurve ![] = 1`;
4. `∀ Q : congruentCurve.toAffine.Point, IsOfFinAddOrder Q` (discharging the rank-`0` Mordell–Weil
   hypothesis of `ArchimedeanBsdAssembly.analyticBsdData_rank_zero_of_cuspForm_period`); and
5. `Nat.card congruentCurve.toAffine.Point = 4` (Fermat's theorem that `1` is not a congruent number). -/
theorem congruentCurve_twoSelmer_shaTwo_rankZero :
    Finite (ellipticSelmer congruentCurve two_pos) ∧
    Nat.card (ellipticSelmer congruentCurve two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich congruentCurve) 2 = ⊥ ∧
    IsMordellWeilBasisModTorsion congruentCurve ![] ∧
    bsdRegulator congruentCurve ![] = 1 ∧
    (∀ Q : congruentCurve.toAffine.Point, IsOfFinAddOrder Q) ∧
    Nat.card congruentCurve.toAffine.Point = 4 := by
  have hmain := symmetricCongruentCurve_one_descent
  dsimp only at hmain
  have htrans : ∀ (W₁ W₂ : WeierstrassCurve ℚ) [W₁.IsElliptic] [W₂.IsElliptic],
      W₁ = W₂ →
      (Finite (ellipticSelmer W₁ two_pos) ∧
       Nat.card (ellipticSelmer W₁ two_pos) = 4 ∧
       nsmulTorsionSubgroup (ellipticTateShafarevich W₁) 2 = ⊥ ∧
       IsMordellWeilBasisModTorsion W₁ ![] ∧
       bsdRegulator W₁ ![] = 1 ∧
       (∀ Q : W₁.toAffine.Point, IsOfFinAddOrder Q)) →
      (Finite (ellipticSelmer W₂ two_pos) ∧
       Nat.card (ellipticSelmer W₂ two_pos) = 4 ∧
       nsmulTorsionSubgroup (ellipticTateShafarevich W₂) 2 = ⊥ ∧
       IsMordellWeilBasisModTorsion W₂ ![] ∧
       bsdRegulator W₂ ![] = 1 ∧
       (∀ Q : W₂.toAffine.Point, IsOfFinAddOrder Q)) := by
    intro W₁ W₂ h₁ h₂ hEq h
    subst hEq
    convert h
  have h1 := @htrans (symmetricCongruentCurve 1) congruentCurve
    (cubicTwoTorsionCurve_isElliptic
      (symmetricCongruent_h12 Nat.one_pos)
      (symmetricCongruent_h23 Nat.one_pos)
      (symmetricCongruent_h31 Nat.one_pos))
    inferInstance
    symmetricCongruentCurve_one_eq_congruentCurve hmain
  obtain ⟨hfin, hcard4, hsha_bot, hbasis, hreg, hall_tors⟩ := h1
  have hcard_pts : Nat.card congruentCurve.toAffine.Point = 4 := by
    let e_all : congruentCurve.toAffine.Point ≃
        {Q : congruentCurve.toAffine.Point // IsOfFinAddOrder Q} :=
      { toFun := fun Q ↦ ⟨Q, hall_tors Q⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr e_all]
    exact congruentCurve_torsionCard
  exact ⟨hfin, hcard4, hsha_bot, hbasis, hreg, hall_tors, hcard_pts⟩

/-- Direct corollary for `ArchimedeanBsdAssembly.analyticBsdData_rank_zero_of_cuspForm_period`
on `congruentCurve`. -/
theorem congruentCurve_forall_isOfFinAddOrder :
    ∀ Q : congruentCurve.toAffine.Point, IsOfFinAddOrder Q :=
  congruentCurve_twoSelmer_shaTwo_rankZero.2.2.2.2.2.1

/-- Unconditional oddness (`2`-adic valuation `0`) of `shaCard congruentCurve` whenever
`Ш(congruentCurve / ℚ)` is finite. -/
theorem congruentCurve_padicValNat_two_shaCard
    [Finite (ellipticTateShafarevich congruentCurve)] :
    padicValNat 2 (shaCard congruentCurve) = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold shaCard
  rw [padicValNat_card_eq_zero_iff_card_nsmulTorsion_prime_eq_one
    (A := ellipticTateShafarevich congruentCurve) 2,
    congruentCurve_twoSelmer_shaTwo_rankZero.2.2.1]
  simp

/-- Local `p`-adic residue elimination on `primeCongruentCurve p` for every rational prime `p`
with `p % 8 = 3`: no `P_p ∈ E_p(ℚ_[p])` can realize `([1], [b])` for `b ∈ {2, p, 2 * p}`. -/
theorem primeCongruent_padic_self_elim {p : ℕ} [hp : Fact p.Prime] (hp8 : p % 8 = 3)
    (P_p : ((primeCongruentCurve p).toAffine.baseChange ℚ_[p]).Point)
    {b : ℕ} (hb_cases : b = 1 ∨ b = 2 ∨ b = p ∨ b = 2 * p)
    (hb_ne : ((b : ℤ) : ℚ) ≠ 0)
    (hmatch :
      (mapFieldSquareClassHom (algebraMap ℚ ℚ_[p])
        (fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0)),
       mapFieldSquareClassHom (algebraMap ℚ ℚ_[p]) (fieldSquareClassOf ℚ hb_ne)) =
        cubicClassicalKummer (symmetricCongruent_h12 hp.1.pos)
          (symmetricCongruent_h23 hp.1.pos) (symmetricCongruent_h31 hp.1.pos) ℚ_[p] P_p) :
    b = 1 := by
  have hp4 : p % 4 = 3 := by omega
  have hp_ne2 : p ≠ 2 := by omega
  have hnot_sq_neg1 : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    exact fun h ↦ h hp4
  have hnot_sq_two : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]
    omega
  have hp_norm : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p (p := p)
  have h2_not_dvd : ¬ (p ∣ 2) := fun hdvd ↦ by
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using padic_norm_natCast_eq_one_of_not_dvd (q := p) (k := 2) h2_not_dvd
  have hlift_int : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → ∃ z₀ : ℤ_[p], (z₀ : ℚ_[p]) = z :=
    fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩
  have htoZMod_zero_of_lt1 : ∀ z₀ : ℤ_[p], ‖(z₀ : ℚ_[p])‖ < 1 →
      PadicInt.toZMod z₀ = 0 := by
    intro z₀ hz₀
    have hz₀_int : ‖z₀‖ < 1 := hz₀
    obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd z₀).mp hz₀_int
    have hm := congrArg (PadicInt.toZMod (p := p)) ht
    rw [map_mul, map_natCast, CharP.cast_eq_zero (ZMod p) p, zero_mul] at hm
    exact hm
  have hnot_sq_neg1_padic : ∀ r : ℚ_[p], r ^ 2 ≠ -1 := by
    intro r hr
    have hr_norm1 : ‖r‖ = 1 := by
      have hn := congrArg norm hr
      rw [norm_pow, norm_neg, norm_one] at hn
      nlinarith [norm_nonneg r]
    obtain ⟨r₀, hr₀⟩ := hlift_int r hr_norm1.le
    have hr₀_eq : r₀ ^ 2 = -1 := by
      apply Subtype.ext
      push_cast; rwa [hr₀]
    have hm := congrArg (PadicInt.toZMod (p := p)) hr₀_eq
    rw [map_pow, map_neg, map_one, sq] at hm
    exact hnot_sq_neg1 ⟨PadicInt.toZMod r₀, hm.symm⟩
  have h1 := (congrArg Prod.fst hmatch).symm.trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[p]) (one_ne_zero : (1 : ℚ) ≠ 0))
  have h2 := (congrArg Prod.snd hmatch).symm.trans
    (mapFieldSquareClassHom_of (algebraMap ℚ ℚ_[p]) hb_ne)
  have helim_one_unit : ∀ (c : ℚ_[p]) (hc : c ≠ 0) (δ : ℚ_[p]),
      c = 1 + δ → ‖δ‖ < 1 →
      fieldSquareClassOf ℚ_[p] hc =
        fieldSquareClassOf ℚ_[p]
          (show algebraMap ℚ ℚ_[p] ((b : ℤ) : ℚ) ≠ 0 from
            fun h ↦ hb_ne ((map_eq_zero (algebraMap ℚ ℚ_[p])).mp h)) →
      b = 1 := by
    intro c hc δ hc_eq hδ_lt1 hcb
    have hc_norm1 : ‖c‖ = 1 := by
      rw [hc_eq]
      exact (padic_norm_add_eq_left_of_lt (by simpa using hδ_lt1)).trans norm_one
    have hb_cast : algebraMap ℚ ℚ_[p] ((b : ℤ) : ℚ) = (b : ℚ_[p]) := by simp
    rcases hb_cases with hb1 | hb2 | hbp | hb2p
    · exact hb1
    · exfalso
      obtain ⟨w, _, hcw⟩ := (fieldSquareClassOf_eq_iff hc _).mp hcb
      rw [hb_cast, hb2] at hcw
      have hcw' : c = (2 : ℚ_[p]) * w ^ 2 := by rw [Nat.cast_ofNat] at hcw; exact hcw
      have hw_norm1 : ‖w‖ = 1 := by
        have hn := congrArg norm hcw'
        rw [hc_norm1, norm_mul, norm_pow, h2_norm, one_mul] at hn
        nlinarith [norm_nonneg w]
      obtain ⟨δ₀, hδ₀⟩ := hlift_int δ hδ_lt1.le
      obtain ⟨w₀, hw₀⟩ := hlift_int w hw_norm1.le
      have hint_eq : 1 + δ₀ = (2 : ℤ_[p]) * w₀ ^ 2 := by
        apply Subtype.ext
        push_cast
        rw [hδ₀, hw₀, ← hc_eq, hcw']
        rfl
      have hm := congrArg (PadicInt.toZMod (p := p)) hint_eq
      rw [map_add, map_one, htoZMod_zero_of_lt1 δ₀ (by rwa [hδ₀]), add_zero,
        map_mul, map_ofNat, map_pow] at hm
      refine hnot_sq_two ⟨2 * PadicInt.toZMod w₀, ?_⟩
      calc (2 : ZMod p) = 2 * 1 := (mul_one 2).symm
        _ = 2 * (2 * (PadicInt.toZMod w₀) ^ 2) := by rw [hm]
        _ = (2 * PadicInt.toZMod w₀) * (2 * PadicInt.toZMod w₀) := by ring
    · exfalso
      have hev_b := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc _ hcb).mp
        (hasEvenPadicNorm_of_norm_eq_one hc_norm1)
      rw [hb_cast, hbp] at hev_b
      have hsqf_p : ¬ (p ^ 2 ∣ (p : ℤ).natAbs) := by
        rw [Int.natAbs_natCast, sq]
        intro hdvd
        have hle := Nat.le_of_dvd hp.1.pos hdvd
        nlinarith [hp.1.one_lt]
      exact not_dvd_natAbs_of_hasEvenPadicNorm (a := (p : ℤ)) hsqf_p (by simpa using hev_b)
        (by rw [Int.natAbs_natCast])
    · exfalso
      have hev_b := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq hc _ hcb).mp
        (hasEvenPadicNorm_of_norm_eq_one hc_norm1)
      rw [hb_cast, hb2p] at hev_b
      have hsqf_2p : ¬ (p ^ 2 ∣ ((2 * p : ℕ) : ℤ).natAbs) := by
        rw [Int.natAbs_natCast, sq]
        rintro ⟨k, hk⟩
        have h2_eq : 2 = p * k :=
          Nat.mul_left_cancel hp.1.pos (by rw [mul_comm p 2, hk, mul_assoc])
        exact h2_not_dvd ⟨k, h2_eq⟩
      exact not_dvd_natAbs_of_hasEvenPadicNorm (a := ((2 * p : ℕ) : ℤ)) hsqf_2p
        (by simpa using hev_b) (by rw [Int.natAbs_natCast]; exact ⟨2, mul_comm _ _⟩)
  rcases P_p with _ | ⟨x, y, hns⟩
  · dsimp [cubicClassicalKummer] at h2
    rw [← fieldSquareClassOf_one ℚ_[p]] at h2
    exact helim_one_unit 1 one_ne_zero 0 (by ring) (by simp) h2
  · dsimp only [cubicClassicalKummer] at h1 h2
    split_ifs at h1 h2 with hx0 hxp
    · exfalso
      obtain ⟨r, _, hcr⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
      have hval1 : algebraMap ℚ ℚ_[p] (1 : ℚ) = 1 := map_one _
      have hval0 : algebraMap ℚ ℚ_[p] ((0 : ℚ) - (p : ℚ)) *
          algebraMap ℚ ℚ_[p] ((0 : ℚ) - -(p : ℚ)) = -((p : ℚ_[p]) ^ 2) := by
        push_cast; ring
      rw [hval1, hval0] at hcr
      have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      refine hnot_sq_neg1_padic (r / (p : ℚ_[p])) ?_
      rw [div_pow]
      field_simp [hp_ne0]
      linear_combination -hcr
    · exfalso
      have hval1 : algebraMap ℚ ℚ_[p] (1 : ℚ) = 1 := map_one _
      have hvalp : algebraMap ℚ ℚ_[p] ((p : ℚ) - 0) = (p : ℚ_[p]) := by push_cast; ring
      have hev_p := (hasEvenPadicNorm_iff_of_fieldSquareClassOf_eq _ _ h1).mpr
        (hasEvenPadicNorm_of_norm_eq_one (by rw [hval1, norm_one]))
      rw [hvalp] at hev_p
      have hsqf_p : ¬ (p ^ 2 ∣ (p : ℤ).natAbs) := by
        rw [Int.natAbs_natCast, sq]
        intro hdvd
        have hle := Nat.le_of_dvd hp.1.pos hdvd
        nlinarith [hp.1.one_lt]
      exact not_dvd_natAbs_of_hasEvenPadicNorm (a := (p : ℤ)) hsqf_p (by simpa using hev_p)
        (by rw [Int.natAbs_natCast])
    · have h0_cast : algebraMap ℚ ℚ_[p] 0 = 0 := map_zero _
      have hp_cast : algebraMap ℚ ℚ_[p] (p : ℚ) = (p : ℚ_[p]) := by simp
      have hnp_cast : algebraMap ℚ ℚ_[p] (-(p : ℚ)) = -(p : ℚ_[p]) := by simp
      have h1_cast : algebraMap ℚ ℚ_[p] (1 : ℚ) = 1 := map_one _
      obtain ⟨u, hu0, hxu⟩ := (fieldSquareClassOf_eq_iff _ _).mp h1
      rw [h0_cast, sub_zero, h1_cast, one_mul] at hxu
      have heq := (cubicTwoTorsionCurve_nonsingular_iff
        (symmetricCongruent_h12 hp.1.pos) (symmetricCongruent_h23 hp.1.pos)
        (symmetricCongruent_h31 hp.1.pos) x y).mp hns
      rw [h0_cast, hp_cast, hnp_cast] at heq
      have hp_ne0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.1.one_lt
      have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
      by_cases hu_lt1 : ‖u‖ < 1
      · exfalso
        have hu_le_pinv : ‖u‖ ≤ (p : ℝ)⁻¹ := by
          obtain ⟨u₀, hu₀⟩ := hlift_int u hu_lt1.le
          have hu₀_lt1 : ‖u₀‖ < 1 := by change ‖(u₀ : ℚ_[p])‖ < 1; rwa [hu₀]
          obtain ⟨t, ht⟩ := (PadicInt.norm_lt_one_iff_dvd u₀).mp hu₀_lt1
          have hn := congrArg (fun z : ℤ_[p] ↦ ‖(z : ℚ_[p])‖) ht
          push_cast at hn
          have ht_norm : ‖(t : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one t
          rw [hu₀, norm_mul, hp_norm] at hn
          rw [hn]
          exact mul_le_of_le_one_right (by positivity) ht_norm
        have hxp_lt1 : ‖x / (p : ℚ_[p])‖ < 1 := by
          rw [hxu, norm_div, norm_pow, hp_norm]
          have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
          rw [div_lt_one hpos]
          calc ‖u‖ ^ 2 ≤ ((p : ℝ)⁻¹) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg u) hu_le_pinv 2
            _ < (p : ℝ)⁻¹ := by nlinarith
        let w : ℚ_[p] := y / (u * (p : ℚ_[p]))
        have hw_sq : w ^ 2 = (x / (p : ℚ_[p])) ^ 2 - 1 := by
          dsimp [w]
          have heq' : y ^ 2 = u ^ 2 * (x ^ 2 - (p : ℚ_[p]) ^ 2) := by
            rw [← hxu]; linear_combination heq
          rw [div_pow, heq']
          field_simp [hu0, hp_ne0]
        have hw_norm1 : ‖w‖ = 1 := by
          have hn := congrArg norm hw_sq
          have hxp2_lt1 : ‖(x / (p : ℚ_[p])) ^ 2‖ < 1 := by
            rw [norm_pow]; nlinarith [norm_nonneg (x / (p : ℚ_[p]))]
          rw [norm_pow, sub_eq_add_neg, add_comm,
            padic_norm_add_eq_left_of_lt (by simpa using hxp2_lt1), norm_neg, norm_one] at hn
          nlinarith [norm_nonneg w]
        obtain ⟨w₀, hw₀⟩ := hlift_int w hw_norm1.le
        obtain ⟨z₀, hz₀⟩ := hlift_int (x / (p : ℚ_[p])) hxp_lt1.le
        have hint_eq : w₀ ^ 2 = z₀ ^ 2 - 1 := by
          apply Subtype.ext
          push_cast
          rw [hw₀, hz₀, hw_sq]
        have hm := congrArg (PadicInt.toZMod (p := p)) hint_eq
        rw [map_pow, map_sub, map_pow, map_one,
          htoZMod_zero_of_lt1 z₀ (by rwa [hz₀]), zero_pow two_ne_zero, zero_sub, sq] at hm
        exact hnot_sq_neg1 ⟨PadicInt.toZMod w₀, hm.symm⟩
      · have hu_ge1 : 1 ≤ ‖u‖ := le_of_not_gt hu_lt1
        have hu_inv_le1 : ‖u⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ hu_ge1
        let c : ℚ_[p] := 1 - (p : ℚ_[p]) * (u⁻¹) ^ 2
        have hδ_lt1 : ‖-((p : ℚ_[p]) * (u⁻¹) ^ 2)‖ < 1 := by
          rw [norm_neg, norm_mul, norm_pow, hp_norm]
          have hu2 : ‖u⁻¹‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u⁻¹]
          calc (p : ℝ)⁻¹ * ‖u⁻¹‖ ^ 2 ≤ (p : ℝ)⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hu2 (by positivity)
            _ < 1 := by simpa using hp_inv_lt1
        have hc_ne0 : c ≠ 0 := by
          intro hc0
          have hn : ‖c‖ = 1 := by
            have hce : c = 1 + (-((p : ℚ_[p]) * (u⁻¹) ^ 2)) := by dsimp [c]; ring
            rw [hce, padic_norm_add_eq_left_of_lt (by rw [norm_one]; exact hδ_lt1), norm_one]
          rw [hc0, norm_zero] at hn
          norm_num at hn
        have hxp_eq_c : x - algebraMap ℚ ℚ_[p] (p : ℚ) = c * u ^ 2 := by
          rw [hp_cast, hxu]
          dsimp [c]
          field_simp [hu0]
        have hc_class :
            fieldSquareClassOf ℚ_[p] hc_ne0 =
              fieldSquareClassOf ℚ_[p]
                (show algebraMap ℚ ℚ_[p] ((b : ℤ) : ℚ) ≠ 0 from
                  fun h ↦ hb_ne ((map_eq_zero (algebraMap ℚ ℚ_[p])).mp h)) := by
          rw [← h2, eq_comm, fieldSquareClassOf_eq_iff]
          exact ⟨u, hu0, hxp_eq_c⟩
        exact helim_one_unit c hc_ne0 (-((p : ℚ_[p]) * (u⁻¹) ^ 2))
          (by dsimp [c]; ring) hδ_lt1 hc_class

/-- **Unconditional `#Sel₂ = 4`, `Ш[2] = 0`, and `rank = 0` Theorem on the Infinite Prime Family
`primeCongruentCurve p` (`y² = x³ - p² x`, every prime `p ≡ 3 (mod 8)`)**:
For every rational prime `p` with `p % 8 = 3` (`p = 3, 11, 19, 43, 59, 67, 83, ...`):
1. `Finite (ellipticSelmer (primeCongruentCurve p) two_pos)` and
   `Nat.card (ellipticSelmer (primeCongruentCurve p) two_pos) = 4`;
2. `nsmulTorsionSubgroup (ellipticTateShafarevich (primeCongruentCurve p)) 2 = ⊥` (and
   `padicValNat 2 (shaCard (primeCongruentCurve p)) = 0` whenever
   `[Finite (ellipticTateShafarevich (primeCongruentCurve p))]`);
3. `IsMordellWeilBasisModTorsion (primeCongruentCurve p) ![]` and
   `bsdRegulator (primeCongruentCurve p) ![] = 1`; and
4. `∀ Q : (primeCongruentCurve p).toAffine.Point, IsOfFinAddOrder Q` (every rational point on
   `y² = x³ - p² x` is torsion, discharging the rank-`0` Mordell–Weil hypothesis of
   `ArchimedeanBsdAssembly.analyticBsdData_rank_zero_of_cuspForm_period` across the entire infinite
   prime family `p ≡ 3 (mod 8)`). -/
theorem primeCongruentCurve_twoSelmer_shaTwo_rankZero (p : ℕ) [hp : Fact p.Prime]
    (hp8 : p % 8 = 3) :
    Finite (ellipticSelmer (primeCongruentCurve p) two_pos) ∧
    Nat.card (ellipticSelmer (primeCongruentCurve p) two_pos) = 4 ∧
    nsmulTorsionSubgroup (ellipticTateShafarevich (primeCongruentCurve p)) 2 = ⊥ ∧
    IsMordellWeilBasisModTorsion (primeCongruentCurve p) ![] ∧
    bsdRegulator (primeCongruentCurve p) ![] = 1 ∧
    (∀ Q : (primeCongruentCurve p).toAffine.Point, IsOfFinAddOrder Q) := by
  have hdp : 0 < p := hp.1.pos
  let h12 := symmetricCongruent_h12 hdp
  let h23 := symmetricCongruent_h23 hdp
  let h31 := symmetricCongruent_h31 hdp
  refine rank_zero_and_two_selmer_card_four_of_torsion_surj h12 h23 h31 ?_
  let _ := cubicTwoTorsionCurve_isElliptic h12 h23 h31
  let W := primeCongruentCurve p
  let eG := cubicGlobalCohomologyEquiv h12 h23 h31
  obtain ⟨hT0, hT1, hT2, hT3⟩ := symmetricCongruent_torsion_kummer_images hdp
  intro s
  obtain ⟨a, ha_ne, ha_sqf, ha_eq⟩ := exists_squarefree_int_rep (eG s.1).1
  have ha_abs_1p : a.natAbs = 1 ∨ a.natAbs = p := by
    refine eq_one_or_prime_of_sqf
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp ha_ne)) hp.1 ha_sqf fun q hq hqp ↦ ?_
    let _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨P_q, hPq⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s.1 s.2 (.inr ⟨q, hq⟩)
    have hnot_dvdp : ¬ (q ∣ p) := fun hdvd ↦
      hqp ((hp.1.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
    exact symmetricCongruent_first_coord_not_dvd hdp hnot_dvdp P_q ha_ne (ha_sqf q hq)
      (by rw [← ha_eq]; exact congrArg Prod.fst hPq)
  have hex_Ta : ∃ T_a : nsmulTorsionSubgroup W.toAffine.Point 2,
      (eG (globalKummerHom W two_pos T_a.1)).1 = (eG s.1).1 := by
    rcases ha_abs_1p with ha1 | hap
    · rcases Int.natAbs_eq_iff.mp ha1 with rfl | rfl
      · refine ⟨0, ?_⟩
        change (eG (globalKummerHom W two_pos 0)).1 = (eG s.1).1
        rw [hT0, ha_eq]
        simpa using (fieldSquareClassOf_one ℚ).symm
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₁ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₁ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT1, ha_eq, fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by norm_num⟩
    · rcases Int.natAbs_eq_iff.mp hap with ha_pos | ha_neg
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₂ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₂ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT2, ha_eq, fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by rw [ha_pos]; push_cast; ring⟩
      · refine ⟨cubicRatTorsionElem (cubicTorsionPt₃ h12 h23 h31)
          (two_nsmul_cubicTorsion_zero _), ?_⟩
        change (eG (globalKummerHom W two_pos
          ((ratBaseChangePointEquiv W).symm (cubicTorsionPt₃ h12 h23 h31)))).1 = (eG s.1).1
        rw [hT3, ha_eq, fieldSquareClassOf_eq_iff]
        exact ⟨1, one_ne_zero, by rw [ha_neg]; push_cast; ring⟩
  obtain ⟨T_a, hTa⟩ := hex_Ta
  let s' : ellipticSelmer W two_pos :=
    s - ⟨globalKummerHom W two_pos T_a.1, globalKummerHom_mem_ellipticSelmer W two_pos T_a.1⟩
  have hs'_fst : (eG s'.1).1 = 0 := by
    change (eG (s.1 - globalKummerHom W two_pos T_a.1)).1 = 0
    rw [map_sub, Prod.fst_sub, hTa, sub_self]
  obtain ⟨b, hb_ne, hb_sqf, hb_eq⟩ := exists_squarefree_int_rep (eG s'.1).2
  have hb_pos : 0 < b := by
    obtain ⟨P_R, hPR⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inl ())
    have h1_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) := by
      rw [hs'_fst]; simpa using (fieldSquareClassOf_one ℚ).symm
    refine (symmetricCongruent_real_sign_eq hdp P_R
      (by norm_num : ((1 : ℤ) : ℚ) ≠ 0) hb_ne ?_).mp Int.one_pos
    rw [← h1_eq, ← hb_eq]
    exact hPR
  have hb_abs_cases :
      b.natAbs = 1 ∨ b.natAbs = 2 ∨ b.natAbs = p ∨ b.natAbs = 2 * p := by
    refine eq_one_or_two_or_prime_or_two_mul_of_sqf
      (Int.natAbs_ne_zero.mpr (Int.cast_ne_zero.mp hb_ne)) hp.1 hb_sqf fun q hq hq2 hqp ↦ ?_
    let _ : Fact q.Prime := ⟨hq⟩
    obtain ⟨P_q, hPq⟩ :=
      exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inr ⟨q, hq⟩)
    have hnot_dvdp : ¬ (q ∣ p) := fun hdvd ↦
      hqp ((hp.1.eq_one_or_self_of_dvd q hdvd).resolve_left hq.ne_one)
    exact symmetricCongruent_second_coord_not_dvd hdp hq2 hnot_dvdp P_q hb_ne (hb_sqf q hq)
      (by rw [← hb_eq]; exact congrArg Prod.snd hPq)
  have hb_eq_natAbs : b = (b.natAbs : ℤ) := (Int.natAbs_of_nonneg hb_pos.le).symm
  have hb_nat_ne : ((b.natAbs : ℤ) : ℚ) ≠ 0 := by rwa [← hb_eq_natAbs]
  obtain ⟨P_p, hPp⟩ :=
    exists_local_completion_point_of_mem_cubic_two_selmer h12 h23 h31 s'.1 s'.2 (.inr ⟨p, hp.1⟩)
  have h1_eq : (eG s'.1).1 = fieldSquareClassOf ℚ (one_ne_zero : (1 : ℚ) ≠ 0) := by
    rw [hs'_fst, fieldSquareClassOf_one]
  have hb_eq' : (eG s'.1).2 = fieldSquareClassOf ℚ hb_nat_ne := by
    rw [hb_eq, fieldSquareClassOf_eq_iff]
    exact ⟨1, one_ne_zero, by rw [← hb_eq_natAbs]; ring⟩
  have hb_abs1 : b.natAbs = 1 :=
    primeCongruent_padic_self_elim hp8 P_p hb_abs_cases hb_nat_ne
      (by rw [← h1_eq, ← hb_eq']; exact hPp)
  have hs'0 : s'.1 = 0 := by
    apply eG.injective
    rw [map_zero]
    apply Prod.ext
    · exact hs'_fst
    · change (eG s'.1).2 = 0
      rw [hb_eq', fieldSquareClassOf_eq_zero_iff]
      have hb1_cast : ((b.natAbs : ℤ) : ℚ) = 1 := by rw [hb_abs1]; norm_num
      exact ⟨1, by rw [hb1_cast]; norm_num⟩
  refine ⟨T_a, ?_⟩
  have hsub0 : s.1 - globalKummerHom W two_pos T_a.1 = 0 := hs'0
  exact (sub_eq_zero.mp hsub0).symm

/-- Unconditional oddness (`2`-adic valuation `0`) of `shaCard (primeCongruentCurve p)` for every
prime `p` with `p % 8 = 3` whenever `Ш(primeCongruentCurve p / ℚ)` is finite. -/
theorem primeCongruentCurve_padicValNat_two_shaCard (p : ℕ) [Fact p.Prime] (hp8 : p % 8 = 3)
    [Finite (ellipticTateShafarevich (primeCongruentCurve p))] :
    padicValNat 2 (shaCard (primeCongruentCurve p)) = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold shaCard
  rw [padicValNat_card_eq_zero_iff_card_nsmulTorsion_prime_eq_one
    (A := ellipticTateShafarevich (primeCongruentCurve p)) 2,
    (primeCongruentCurve_twoSelmer_shaTwo_rankZero p hp8).2.2.1]
  simp

end UnconditionalTwoSelmerAndRankZeroCongruentFamily

end TruthMines.StrongBsdAndTamagawa

end