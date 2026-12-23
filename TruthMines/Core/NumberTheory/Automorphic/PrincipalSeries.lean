module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular
public import TruthMines.Core.NumberTheory.Arith.Place.Relative
public import TruthMines.Core.NumberTheory.Automorphic.Iwasawa
public import TruthMines.Core.NumberTheory.Automorphic.LocalTopology
public import TruthMines.Core.NumberTheory.Automorphic.Spherical

/-!
# Normalized unramified principal series of the local general linear group

This uses the locally constant vectors of Mathlib coinduction along the upper Borel.
The normalized inducing character uses the square root of the standard upper-Borel
modulus. Evaluation at the identity identifies the hyperspecial fixed space with the scalar line.
This is the GL(n) case of Casselman (1980), Corollary 2.2.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic

open Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {F : Type*} [Field F] {n : ℕ}

private theorem upperBorel_upper (b : upperBorel (F := F) n) {i j : Fin n}
    (h : j < i) : b.val i j = 0 :=
  b.property.1 h

private theorem upperBorel_mul_entry (b c : upperBorel (F := F) n) (i : Fin n) :
    (b * c).val i i = b.val i i * c.val i i := by
  change ((b.val : Matrix (Fin n) (Fin n) F) * (c.val : Matrix (Fin n) (Fin n) F)) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [upperBorel_upper b hj, zero_mul]
    · rw [upperBorel_upper c hj, mul_zero]
  · simp

/-- Projection of an upper Borel matrix onto its diagonal torus. -/
def upperBorelDiagonal (n : ℕ) : upperBorel (F := F) n →* (Fin n → Fˣ) where
  toFun b i :=
    ⟨b.val i i, (b⁻¹).val i i, by rw [← upperBorel_mul_entry, mul_inv_cancel]; simp,
      by rw [← upperBorel_mul_entry, inv_mul_cancel]; simp⟩
  map_one' := by
    funext i
    apply Units.ext
    exact Matrix.one_apply_eq i
  map_mul' b c := by
    funext i
    apply Units.ext
    exact upperBorel_mul_entry b c i

@[simp] theorem upperBorelDiagonal_val (b : upperBorel (F := F) n) (i : Fin n) :
    (upperBorelDiagonal n b i : F) = b.val i i := rfl

/-- Embed a tuple of diagonal units into the upper Borel. -/
def diagonalInBorel (a : Fin n → Fˣ) : upperBorel (F := F) n :=
  let d := Units.map (Matrix.diagonalRingHom (Fin n) F).toMonoidHom (MulEquiv.piUnits.symm a)
  ⟨d, ⟨by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (ne_of_gt h), by
    intro i j h
    exact Matrix.diagonal_apply_ne _ (ne_of_gt h)⟩⟩

/-- The ambient matrix of a Borel diagonal is the standard group diagonal. -/
theorem diagonalInBorel_val (d : Fin n → Fˣ) :
    (diagonalInBorel d).val = Gn.diag d := by
  apply Units.ext
  rfl

/-- The Borel diagonal inclusion respects multiplication of unit coordinates. -/
theorem diagonalInBorel_mul (a b : Fin n → Fˣ) :
    diagonalInBorel (a * b) = diagonalInBorel a * diagonalInBorel b := by
  apply Subtype.ext
  simp [diagonalInBorel, map_mul]

/-- The actual upper unitriangular group lies in the upper Borel. -/
theorem mem_upperBorel_of_mem_unipotent (g : Gn n F)
    (hg : g ∈ Gn.N n F) : g ∈ upperBorel (F := F) n := by
  apply mem_upperBorel_of_triangular
  intro i j hij
  have he := (Gn.mem_N g).mp hg hij.le
  change g.val i j = 0
  simpa only [id_eq, Matrix.one_apply_ne hij.ne'] using he

@[simp] theorem upperBorelDiagonal_diagonalInBorel (a : Fin n → Fˣ) :
    upperBorelDiagonal n (diagonalInBorel a) = a := by
  funext i
  apply Units.ext
  rw [upperBorelDiagonal_val]
  change Matrix.diagonal (fun j => (a j : F)) i i = (a i : F)
  exact Matrix.diagonal_apply_eq _ _

variable {K : Type*} [Field K] [NumberField K]

/-- An unramified torus character, pulled back to the Borel.
The entries of `α` are its values on the individual uniformizer coordinates. -/
def unramifiedBorelCharacter (v : FinPlace K) (α : Fin n → ℂˣ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ where
  toFun b := ∏ i, α i ^ v.ord (upperBorelDiagonal n b i)
  map_one' := by simp
  map_mul' b c := by
    simp only [map_mul, Pi.mul_apply, FinPlace.ord_mul, zpow_add, Finset.prod_mul_distrib]

/-- Positive roots for the fixed upper Borel, indexed by their endpoints. -/
def positiveRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The exponent of the normalized Borel half modulus in the square root of
the residue cardinality. -/
def positiveRootOrderSum (ℓ : Fin n → ℤ) : ℤ :=
  ∑ p ∈ positiveRootPairs n, (ℓ p.2 - ℓ p.1)

private theorem finitePlace_residueCard_pos (v : FinPlace K) :
    0 < (v.asIdeal.absNorm : ℝ) := by
  exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))

/-- The positive square root of the residue cardinality, as a complex unit. -/
def residueCardSqrt (v : FinPlace K) : ℂˣ :=
  Units.mk0 (Real.sqrt (v.asIdeal.absNorm : ℝ) : ℂ)
    (by exact_mod_cast (Real.sqrt_pos.2 (finitePlace_residueCard_pos v)).ne')

theorem residueCardSqrt_sq (v : FinPlace K) :
    (residueCardSqrt v : ℂ)^2 = (v.asIdeal.absNorm : ℂ) := by
  change (↑(Real.sqrt (v.asIdeal.absNorm : ℝ)) : ℂ)^2 = _
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

/-- The positive square root of the standard upper-Borel modulus.
Each positive root contributes `|b_ii / b_jj|_v^(1/2)`. -/
def borelHalfModulus (v : FinPlace K) (n : ℕ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ where
  toFun b := ∏ p ∈ positiveRootPairs n,
    residueCardSqrt v ^ (v.ord (upperBorelDiagonal n b p.2) -
      v.ord (upperBorelDiagonal n b p.1))
  map_one' := by simp
  map_mul' b c := by
    simp only [map_mul, Pi.mul_apply, FinPlace.ord_mul]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← zpow_add]
    congr 1
    abel

/-- Write the Borel half modulus as one power, using the shared positive-root
sum. This is the same normalization for minuscule eigenvalues and Weyl integrals. -/
theorem borelHalfModulus_eq_zpow (v : FinPlace K)
    (b : upperBorel (F := (Place.fin v).Completion) n) :
    borelHalfModulus v n b = residueCardSqrt v ^ positiveRootOrderSum
      (fun k => v.ord (upperBorelDiagonal n b k)) := by
  change (∏ p ∈ positiveRootPairs n, residueCardSqrt v ^
    (v.ord (upperBorelDiagonal n b p.2) - v.ord (upperBorelDiagonal n b p.1))) = _
  rw [positiveRootOrderSum]
  generalize positiveRootPairs n = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp hT =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, hT, zpow_add]

/-- The character `χ δ_B^(1/2)` in normalized induction. -/
def normalizedUnramifiedCharacter (v : FinPlace K) (α : Fin n → ℂˣ) :
    upperBorel (F := (Place.fin v).Completion) n →* ℂˣ :=
  unramifiedBorelCharacter v α * borelHalfModulus v n

section Coinduction

variable {G V : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [AddCommGroup V] [Module ℂ V]

/-- The locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoindV (B : Subgroup G) (σ : Representation ℂ B V) :
    Submodule ℂ (Representation.coindV B.subtype σ) where
  carrier := {f | IsLocallyConstant f.val}
  zero_mem' := IsLocallyConstant.const 0
  add_mem' hf hg := hf.comp₂ hg (· + ·)
  smul_mem' a _ hf := hf.comp (a • ·)

/-- Right translation on the locally constant vectors in Mathlib coinduction. -/
def locallyConstantCoind (B : Subgroup G) (σ : Representation ℂ B V) :
    Representation ℂ G (locallyConstantCoindV B σ) :=
  (Representation.coind B.subtype σ).subrepresentation _ fun g _f hf =>
    hf.comp_continuous (continuous_id.mul_const g)

end Coinduction

/-- The one-dimensional representation afforded by a complex character. -/
def characterRepresentation {G : Type*} [Group G] (χ : G →* ℂˣ) :
    Representation ℂ G ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp ((Units.coeHom ℂ).comp χ)

/-- The space of locally constant functions in the normalized induced representation. -/
abbrev UnramifiedPrincipalSeriesSpace (v : FinPlace K) (α : Fin n → ℂˣ) :=
  ↥(locallyConstantCoindV (upperBorel n) (characterRepresentation
      (normalizedUnramifiedCharacter v α)))

/-- The standard normalized unramified principal series. -/
def unramifiedPrincipalSeries (v : FinPlace K) (α : Fin n → ℂˣ) :
    Representation ℂ (FinitePlaceGL n v)
      (UnramifiedPrincipalSeriesSpace v α) :=
  locallyConstantCoind _ _

/-- Evaluation at the identity on the integer-subgroup invariants. -/
def sphericalEvaluation (v : FinPlace K) (α : Fin n → ℂˣ) :
    sphericalInvariants (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v
      (unramifiedPrincipalSeries v α) →ₗ[ℂ] ℂ where
  toFun f := f.val.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Statement of Casselman's hyperspecial fixed-line theorem in the local GL(n) model. -/
def SphericalPrincipalSeriesStatement (v : FinPlace K) (α : Fin n → ℂˣ) : Prop :=
  Function.Bijective (sphericalEvaluation v α)

/-- The diagonal orders vanish on the Borel intersection with the integer subgroup. -/
theorem diagonalOrder_eq_zero_of_integral (v : FinPlace K)
    (b : upperBorel (F := (Place.fin v).Completion) n)
    (hb : b.val ∈ finitePlaceIntegralSubgroup n v) (i : Fin n) :
    v.ord (upperBorelDiagonal n b i) = 0 := by
  rw [finitePlaceIntegralSubgroup, integralSubgroup_eq_matrix_units] at hb
  obtain ⟨h, hi⟩ := (Submonoid.mem_units_iff _ _).1 hb
  have hu : upperBorelDiagonal n b i ∈ (Place.fin v).subgroup :=
    ((Place.fin v).mem_subgroup_subring _).2 ⟨h i i, hi i i⟩
  rw [v.ord_eq_iff, neg_zero, zpow_zero]
  exact (Place.mem_subgroup_fin v _).1 hu

/-- The normalized inducing character is trivial on the Borel intersection with K. -/
theorem normalizedUnramifiedCharacter_apply_integral (v : FinPlace K) (α : Fin n → ℂˣ)
    (b : upperBorel (F := (Place.fin v).Completion) n)
    (hb : b.val ∈ finitePlaceIntegralSubgroup n v) :
    normalizedUnramifiedCharacter v α b = 1 := by
  simp [normalizedUnramifiedCharacter, unramifiedBorelCharacter, borelHalfModulus,
    diagonalOrder_eq_zero_of_integral v b hb]

section SphericalLine

/-- Upper Borel of the actual finite completion. -/
abbrev finitePlaceBorel (n : ℕ) (v : FinPlace K) :=
  upperBorel (F := (Place.fin v).Completion) n

variable {n : ℕ} (v : FinPlace K)
local notation "Gv" => FinitePlaceGL n v
local notation "Bv" => finitePlaceBorel n v
local notation "Kv" => finitePlaceIntegralSubgroup n v

/-- Choose a genuine Iwasawa factorization into the Borel and the integral subgroup. -/
def borelIntegralFactor (g : Gv) :
    {bk : Bv × Kv // g = bk.1.val * bk.2.val} :=
  Classical.choice <| by
    obtain ⟨b, hb, k, hk, hg⟩ := finitePlace_iwasawa n v g
    exact ⟨⟨(⟨b, hb⟩, ⟨k, hk⟩), hg⟩⟩

/-- The overlap of two Iwasawa factorizations is computed in the compact factor. -/
theorem borelIntegralOverlap_val {b b' : Bv} {k k' : Kv}
    (h : b.val * k.val = b'.val * k'.val) :
    (b'⁻¹ * b).val = k'.val * k.val⁻¹ := calc
  _ = b'.val⁻¹ * (b.val * k.val) * k.val⁻¹ := by simp [mul_assoc]
  _ = _ := by rw [h]; simp

theorem borelIntegralOverlap_mem {b b' : Bv} {k k' : Kv}
    (h : b.val * k.val = b'.val * k'.val) : (b'⁻¹ * b).val ∈ Kv := by
  rw [borelIntegralOverlap_val v h]
  exact (finitePlaceIntegralSubgroup n v).mul_mem k'.property
    ((finitePlaceIntegralSubgroup n v).inv_mem k.property)

variable (α : Fin n → ℂˣ)
local notation "χv" => normalizedUnramifiedCharacter v α

/-- The Borel character is independent of the Iwasawa factorization. -/
theorem character_eq_of_bk_eq {b b' : Bv} {k k' : Kv}
    (h : b.val * k.val = b'.val * k'.val) : χv b = χv b' := by
  have hmem := borelIntegralOverlap_mem v h
  have hχ := normalizedUnramifiedCharacter_apply_integral v α (b'⁻¹ * b) hmem
  calc
    χv b = χv (b' * (b'⁻¹ * b)) := by simp
    _ = χv b' := by rw [map_mul, hχ, mul_one]

private def sphericalFormula (x : ℂ) (g : Gv) : ℂ :=
  (χv (borelIntegralFactor v g).val.1 : ℂ) * x

private theorem sphericalFormula_apply {g : Gv} {b : Bv} {k : Kv}
    (h : g = b.val * k.val) (x : ℂ) : sphericalFormula v α x g = (χv b : ℂ) * x := by
  unfold sphericalFormula
  rw [character_eq_of_bk_eq v α ((borelIntegralFactor v g).property.symm.trans h)]

private theorem sphericalFormula_right (x : ℂ) (g : Gv) (k : Kv) :
    sphericalFormula v α x (g * k.val) = sphericalFormula v α x g := by
  let bk := borelIntegralFactor v g
  have h : g * k.val = bk.val.1.val * (bk.val.2 * k).val := by
    exact (congrArg (fun z => z * k.val) bk.property).trans (mul_assoc _ _ _)
  rw [sphericalFormula_apply v α h, sphericalFormula_apply v α bk.property]

private theorem sphericalFormula_left (x : ℂ) (b : Bv) (g : Gv) :
    sphericalFormula v α x (b.val * g) = (χv b : ℂ) * sphericalFormula v α x g := by
  let bk := borelIntegralFactor v g
  have h : b.val * g = (b * bk.val.1).val * bk.val.2.val := by
    exact (congrArg (fun z => b.val * z) bk.property).trans (mul_assoc _ _ _).symm
  rw [sphericalFormula_apply v α h, sphericalFormula_apply v α bk.property,
    map_mul, Units.val_mul, mul_assoc]

private theorem sphericalFormula_isLocallyConstant (x : ℂ) :
    IsLocallyConstant (sphericalFormula v α x) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro g
  refine ⟨(fun h : Gv => g⁻¹ * h) ⁻¹' (Kv : Set Gv), ?_, by simp, ?_⟩
  · exact (finitePlaceIntegralSubgroup_isOpen n v).preimage (continuous_const.mul continuous_id)
  · intro h hh
    have hk : g⁻¹ * h ∈ Kv := hh
    simpa using sphericalFormula_right v α x g ⟨g⁻¹ * h, hk⟩

/-- The hyperspecial fixed space of the normalized unramified principal series. -/
abbrev UnramifiedSphericalSpace :=
  ↥(sphericalInvariants (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v
    (unramifiedPrincipalSeries v α))

/-- Evaluate a hyperspecial fixed vector without unpacking the underlying submodules. -/
def UnramifiedSphericalSpace.valueAt (f : UnramifiedSphericalSpace v α) (g : Gv) : ℂ :=
  f.val.val.val g

private theorem fixed_right_translate (f : UnramifiedSphericalSpace v α) (g : Gv) (k : Kv) :
    f.val.val.val (g * k.val) = f.val.val.val g := by
  have hk : unramifiedPrincipalSeries v α k.val f.val = f.val := f.property k
  exact congrArg (fun h : UnramifiedPrincipalSeriesSpace v α => h.val.val g) hk

private theorem fixed_apply_bk (f : UnramifiedSphericalSpace v α) (b : Bv) (k : Kv) :
    f.val.val.val (b.val * k.val) = (χv b : ℂ) * sphericalEvaluation v α f := by
  rw [fixed_right_translate]
  change f.val.val.val b.val = (χv b : ℂ) * f.val.val.val 1
  have h := f.val.val.property b (1 : Gv)
  change f.val.val.val (b.val * 1) = (χv b : ℂ) * f.val.val.val 1 at h
  simpa only [mul_one] using h

/-- The value of any hyperspecial fixed vector on a Borel–integer product. -/
theorem sphericalValue_mul (f : UnramifiedSphericalSpace v α)
    (b : upperBorel (F := (Place.fin v).Completion) n) (k : finitePlaceIntegralSubgroup n v) :
    f.valueAt v α (b.val * k.val) =
      (normalizedUnramifiedCharacter v α b : ℂ) * sphericalEvaluation v α f :=
  fixed_apply_bk v α f b k

/-- Left Borel covariance and right integral invariance on an arbitrary argument. -/
theorem sphericalValue_mul_left_right (f : UnramifiedSphericalSpace v α)
    (b : upperBorel (F := (Place.fin v).Completion) n) (g : Gv)
    (k : finitePlaceIntegralSubgroup n v) :
    f.valueAt v α (b.val * g * k.val) =
      (normalizedUnramifiedCharacter v α b : ℂ) * f.valueAt v α g := by
  change f.val.val.val (b.val * g * k.val) = _ * f.val.val.val g
  rw [fixed_right_translate]
  exact f.val.val.property b g

/-- Evaluation of a hyperspecial fixed vector is continuous on the full local group. -/
theorem UnramifiedSphericalSpace.continuous_valueAt (f : UnramifiedSphericalSpace v α) :
    Continuous (f.valueAt v α) :=
  f.val.property.continuous

/-- Casselman's hyperspecial fixed-line theorem, expressed as bijectivity of evaluation. -/
theorem sphericalEvaluation_bijective : SphericalPrincipalSeriesStatement v α := by
  constructor
  · intro f f' h
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext ?_)))
    intro g
    let bk := borelIntegralFactor v g
    rw [bk.property, fixed_apply_bk, fixed_apply_bk, h]
  · intro x
    let f : UnramifiedPrincipalSeriesSpace v α :=
      ⟨⟨sphericalFormula v α x, fun b g => sphericalFormula_left v α x b g⟩,
        sphericalFormula_isLocallyConstant v α x⟩
    have hf : f ∈ sphericalInvariants (n := n) v (unramifiedPrincipalSeries v α) := by
      intro k
      refine Subtype.ext (Subtype.ext (funext ?_))
      intro g
      exact sphericalFormula_right v α x g k
    refine ⟨⟨f, hf⟩, ?_⟩
    change sphericalFormula v α x 1 = x
    have h : (1 : Gv) = (1 : Bv).val * (1 : Kv).val := by simp
    rw [sphericalFormula_apply v α h, map_one, Units.val_one, one_mul]

end SphericalLine

section Smoothness

open Filter Topology
open scoped Topology

/-- The right translations that fix a function on a group. -/
def rightFunctionStabilizer {G V : Type*} [Group G] (f : G → V) : Subgroup G where
  carrier := {u | ∀ g, f (g * u) = f g}
  one_mem' g := by rw [mul_one]
  mul_mem' {u w} hu hw g := by
    rw [← mul_assoc, hw (g * u), hu g]
  inv_mem' {u} hu g := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using (hu (g * u⁻¹)).symm

/-- Locally constant vectors in this principal series have open right stabilizer. -/
theorem unramifiedPrincipalSeries_isSmooth (v : FinPlace K) (α : Fin n → ℂˣ) :
    IsSmooth (G := FinitePlaceGL n v) (V := UnramifiedPrincipalSeriesSpace v α)
      (unramifiedPrincipalSeries v α) := by
  intro f
  let fn : FinitePlaceGL n v → ℂ := f.val.val
  have hLC : IsLocallyConstant fn := f.property
  have hnear (k : FinitePlaceGL n v) (_ : k ∈ finitePlaceIntegralSubgroup n v) :
      ∀ᶠ z : FinitePlaceGL n v × FinitePlaceGL n v in 𝓝 (1, k),
        fn (z.2 * z.1) = fn z.2 := by
    have hmul : Continuous (fun z : FinitePlaceGL n v × FinitePlaceGL n v => z.2 * z.1) :=
      continuous_snd.mul continuous_fst
    have hsnd : Continuous (Prod.snd : FinitePlaceGL n v × FinitePlaceGL n v → FinitePlaceGL n v) :=
      continuous_snd
    have hl := (hLC.comp_continuous hmul).eventually_eq (1, k)
    have hr := (hLC.comp_continuous hsnd).eventually_eq (1, k)
    simp only [Function.comp_apply, mul_one] at hl hr
    filter_upwards [hl, hr] with z h₁ h₂ using h₁.trans h₂.symm
  have hunif : ∀ᶠ u : FinitePlaceGL n v in 𝓝 1,
      ∀ k ∈ finitePlaceIntegralSubgroup n v, fn (k * u) = fn k :=
    (finitePlaceIntegralSubgroup_isCompact n v).eventually_forall_of_forall_eventually
      (P := fun (u k : FinitePlaceGL n v) => fn (k * u) = fn k) hnear
  have hopen : IsOpen (rightFunctionStabilizer fn : Set (FinitePlaceGL n v)) := by
    apply Subgroup.isOpen_of_mem_nhds (g := 1)
    filter_upwards [hunif] with u hu
    intro g
    obtain ⟨b, hb, k, hk, rfl⟩ := finitePlace_iwasawa n v g
    change f.val.val (b * k * u) = f.val.val (b * k)
    have hleft := f.val.property ⟨b, hb⟩ (k * u)
    have hright := f.val.property ⟨b, hb⟩ k
    change f.val.val (b * (k * u)) = _ at hleft
    change f.val.val (b * k) = _ at hright
    rw [mul_assoc, hleft, hright, show f.val.val (k * u) = f.val.val k from hu k hk]
  change IsOpen {u | unramifiedPrincipalSeries v α u f = f}
  have hEq : {u | unramifiedPrincipalSeries v α u f = f} = (rightFunctionStabilizer fn : Set _) :=
    Set.ext fun u => by
      constructor
      · intro hu g
        exact congrArg (fun f' : UnramifiedPrincipalSeriesSpace v α => f'.val.val g) hu
      · intro hu
        exact Subtype.ext (Subtype.ext (funext hu))
  rw [hEq]
  exact hopen

end Smoothness

/-- Evaluation at identity identifies the hyperspecial fixed space with the scalar line. -/
def sphericalEvaluationEquiv (v : FinPlace K) (α : Fin n → ℂˣ) :
    UnramifiedSphericalSpace v α ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (sphericalEvaluation v α) (sphericalEvaluation_bijective v α)

/-- The canonical spherical vector, normalized to take value one at the identity. -/
def normalizedSphericalVector (v : FinPlace K) (α : Fin n → ℂˣ) : UnramifiedSphericalSpace v α :=
  (sphericalEvaluationEquiv v α).symm 1

@[simp] theorem sphericalEvaluation_normalizedSphericalVector (v : FinPlace K)
    (α : Fin n → ℂˣ) : sphericalEvaluation v α (normalizedSphericalVector v α) = 1 :=
  (sphericalEvaluationEquiv v α).apply_symm_apply 1

/-- The explicit normalized Casselman vector on a Borel–integer product. -/
theorem normalizedSphericalVector_apply (v : FinPlace K) (α : Fin n → ℂˣ)
    (b : upperBorel (F := (Place.fin v).Completion) n) (k : finitePlaceIntegralSubgroup n v) :
    (normalizedSphericalVector v α).valueAt v α (b.val * k.val) =
      (normalizedUnramifiedCharacter v α b : ℂ) := by
  rw [sphericalValue_mul, sphericalEvaluation_normalizedSphericalVector, mul_one]

/-- At rank two, the spherical vector at `diag(π,1)` has value `α₀/√q`.
This checks both the uniformizer direction and the upper-Borel modulus sign. -/
theorem normalizedSphericalVector_diag_uniformizer (v : FinPlace K) (α : Fin 2 → ℂˣ) :
    (normalizedSphericalVector v α).valueAt v α
      (diagonalInBorel (fun i : Fin 2 => if i = 0 then v.uniformizer else 1)).val =
        (α 0 : ℂ) / (residueCardSqrt v : ℂ) := by
  let d := diagonalInBorel (fun i : Fin 2 => if i = 0 then v.uniformizer else 1)
  have hp : positiveRootPairs 2 = {(0, 1)} := by decide
  have hχ : normalizedUnramifiedCharacter v α d = α 0 * (residueCardSqrt v)⁻¹ := by
    simp [normalizedUnramifiedCharacter, unramifiedBorelCharacter, borelHalfModulus,
      d, hp, Fin.prod_univ_two]
  have h := normalizedSphericalVector_apply v α d (1 : finitePlaceIntegralSubgroup 2 v)
  change (normalizedSphericalVector v α).valueAt v α (d.val * 1) = _ at h
  simpa only [mul_one, hχ, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv] using h

end TruthMines.Core.NumberTheory.Automorphic
