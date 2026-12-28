-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicBaseLattice4
public import TruthMines.Core.NumberTheory.Arith.Place.IntegerUniformizer
public import Mathlib.Topology.Algebra.Group.Quotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryTensor
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

/-! # The actual finite étale completed algebra of the monogenic order

The genuine completed characteristic algebra is identified with the
product of the completions at the primes of its rational number field
above the specified prime. The natural integral polynomial quotient
embeds into that product. This is the algebra to which Yun's local
lattice argument applies, not a choice of independent local factors. -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical Polynomial TensorProduct BigOperators
open Polynomial Set Topology Module
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X])
variable [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]
variable (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "F" => Place.Completion (Place.fin v)
local notation "Pq" => Polynomial.map (algebraMap ℤ ℚ) P
local notation "Q" => Polynomial.map (algebraMap ℚ F) Pq
local notation "O" => integers F
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)

@[reducible] local instance localAboveNormedAlgebra4 (w : W) : NormedAlgebra F w.val.Completion :=
  Place.Above.algebra w

abbrev monogenicLocalProduct4 := (w : W) → w.val.Completion

@[reducible] local instance localProductAlgebra4 : Algebra F (monogenicLocalProduct4 P v) :=
  inferInstanceAs (Algebra F ((w : W) → w.val.Completion))

/-- The natural local base change followed by the existing local-global
tensor decomposition at actual primes above v. -/
def monogenicLocalToProduct4 : AdjoinRoot Q ≃ₐ[F] monogenicLocalProduct4 P v :=
  (rootBaseChangeLeft (E := F) Pq).symm.trans
    (Place.tensorEquiv E₀ (Place.fin v))

omit [Fact (Irreducible Pq)] [NumberField E₀] in
theorem rootBaseChangeLeft_root4 :
    rootBaseChangeLeft (E := F) Pq ((1 : F) ⊗ₜ[ℚ] AdjoinRoot.root Pq) = AdjoinRoot.root Q := by
  exact rootBaseChange_root (E := F) Pq

theorem monogenicLocalToProduct4_root (w : W) :
    monogenicLocalToProduct4 P v (AdjoinRoot.root Q) w =
      algebraMap E₀ w.val.Completion (AdjoinRoot.root Pq) := by
  change Place.tensorEquiv E₀ (Place.fin v)
    ((rootBaseChangeLeft (E := F) Pq).symm (AdjoinRoot.root Q)) w = _
  have he := (rootBaseChangeLeft (E := F) Pq).symm_apply_apply
    ((1 : F) ⊗ₜ[ℚ] AdjoinRoot.root Pq)
  rw [rootBaseChangeLeft_root4 P v] at he
  rw [he,Place.tensorEquiv_tmul,map_one,one_mul]

/-- The actual integral complete order polynomial and its scalar
extension to the same local characteristic algebra. -/
def monogenicLocalIntegralPoly4 : (O)[X] := P.map (algebraMap ℤ O)

omit [Fact (Irreducible Pq)] [NumberField E₀] in
theorem monogenicLocalIntegralPoly4_map :
    (monogenicLocalIntegralPoly4 P v).map (O).toSubring.subtype = Q := by
  rw [monogenicLocalIntegralPoly4,Polynomial.map_map,Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

private theorem adjoinRoot_map_injective_of_eq4 {R S : Type*} [CommRing R] [CommRing S]
    (i : R →+* S) (hi : Function.Injective i) (p : R[X]) (q : S[X])
    (hp : p.Monic) (hq : q = p.map i) :
    Function.Injective (AdjoinRoot.map i p q (by rw [hq])) := by
  subst q
  exact monogenicBaseMap4_injective i hi p hp

/-- The actual complete monogenic order embedded in the product of the
completion fields, including its behavior at all bad primes. -/
def monogenicLocalOrderEmbed4 :
    AdjoinRoot (monogenicLocalIntegralPoly4 P v) →+* monogenicLocalProduct4 P v :=
  (monogenicLocalToProduct4 P v).toRingHom.comp
    (AdjoinRoot.map (O).toSubring.subtype (monogenicLocalIntegralPoly4 P v) Q
      (by rw [monogenicLocalIntegralPoly4_map]))

theorem monogenicLocalOrderEmbed4_injective (hP : P.Monic) :
    Function.Injective (monogenicLocalOrderEmbed4 P v) :=
  (monogenicLocalToProduct4 P v).injective.comp
    (adjoinRoot_map_injective_of_eq4 (O).toSubring.subtype Subtype.val_injective _ _
      (hP.map _) (monogenicLocalIntegralPoly4_map P v).symm)

theorem monogenicLocalOrderEmbed4_root (w : W) :
    monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w =
      algebraMap E₀ w.val.Completion (AdjoinRoot.root Pq) := by
  unfold monogenicLocalOrderEmbed4
  rw [RingHom.comp_apply,AdjoinRoot.map_root]
  exact monogenicLocalToProduct4_root P v w

theorem monogenicLocalOrderEmbed4_coeff (x : O) (w : W) :
    monogenicLocalOrderEmbed4 P v (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) x) w =
      algebraMap F w.val.Completion (x : F) := by
  unfold monogenicLocalOrderEmbed4
  rw [RingHom.comp_apply,AdjoinRoot.map_of]
  have he := (monogenicLocalToProduct4 P v).commutes (x : F)
  exact congrFun he w

/-- Product of the actual local integer rings; at a finite base prime
all places above it are finite. -/
def monogenicLocalProductIntegers4 : Subring (monogenicLocalProduct4 P v) where
  carrier := {f | ∀ w : W, f w ∈ w.val.subring}
  zero_mem' w := (w.val.subring).zero_mem
  one_mem' w := (w.val.subring).one_mem
  add_mem' h₁ h₂ w := (w.val.subring).add_mem (h₁ w) (h₂ w)
  neg_mem' h w := (w.val.subring).neg_mem (h w)
  mul_mem' h₁ h₂ w := (w.val.subring).mul_mem (h₁ w) (h₂ w)

theorem monogenicLocalProductIntegers4_isCompact :
    IsCompact (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) := by
  have hw (w : W) : ¬w.val.IsInf := by
    obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
    change ¬ (Place.fin z.val).IsInf
    simp
  have he : (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) =
      Set.pi Set.univ (fun w : W => (w.val.subring : Set w.val.Completion)) := by
    ext f
    change (∀ w : W, f w ∈ w.val.subring) ↔ _
    rw [Set.mem_pi]
    simp
  rw [he]
  exact isCompact_univ_pi fun w => w.val.isCompact_subring (hw w)

theorem monogenicLocalProductIntegers4_isOpen :
    IsOpen (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) := by
  have he : (monogenicLocalProductIntegers4 P v : Set (monogenicLocalProduct4 P v)) =
      Set.pi Set.univ (fun w : W => (w.val.subring : Set w.val.Completion)) := by
    ext f
    change (∀ w : W, f w ∈ w.val.subring) ↔ _
    rw [Set.mem_pi]
    simp
  rw [he]
  exact isOpen_set_pi Set.finite_univ fun w _ => w.val.isOpen_subring

private theorem monogenicRationalRoot4_integralAtPlace (hP : P.Monic) (w : Place E₀) :
    algebraMap E₀ w.Completion (AdjoinRoot.root Pq) ∈ w.subring := by
  cases w with
  | inf w => simp
  | fin w =>
    apply (Place.mem_subring_fin w _).mpr
    exact (Place.norm_algebraMap (Place.fin w) (AdjoinRoot.root Pq)).trans_le
      (w.abv_le_one ⟨AdjoinRoot.root Pq,monogenicRationalRoot4_isIntegral P hP⟩)

/-- The embedded complete order really lies in the product of the
integer rings. -/
theorem monogenicLocalOrderEmbed4_integral (hP : P.Monic)
    (x : AdjoinRoot (monogenicLocalIntegralPoly4 P v)) :
    monogenicLocalOrderEmbed4 P v x ∈ monogenicLocalProductIntegers4 P v := by
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  change ∀ w : W, monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v) q) w ∈ w.val.subring
  intro w
  let T := w.val.subring
  let φ := (monogenicLocalOrderEmbed4 P v).comp (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v))
  change φ q w ∈ T
  have hroot : φ X w ∈ T := by
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) w ∈ T
    rw [monogenicLocalOrderEmbed4_root]
    exact monogenicRationalRoot4_integralAtPlace P hP w.val
  have hcoeff (a : O) : φ (C a) w ∈ T := by
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.mk (monogenicLocalIntegralPoly4 P v) (C a)) w ∈ T
    rw [AdjoinRoot.mk_C,monogenicLocalOrderEmbed4_coeff]
    apply (w.val.mem_subring _).mpr
    intro _
    rw [norm_algebraMap']
    exact a.property
  induction q using Polynomial.induction_on with
  | C a => exact hcoeff a
  | add p q hp hq =>
    rw [map_add,Pi.add_apply]
    exact T.add_mem hp hq
  | monomial n a _ =>
    rw [map_mul,map_pow,Pi.mul_apply,Pi.pow_apply]
    exact T.mul_mem (hcoeff a) (T.pow_mem hroot _)


/-- The same actual local algebra, with the polynomial presented
directly as a scalar extension from the integral valuation ring. -/
def monogenicIntegralPresentation4 :
    AdjoinRoot ((monogenicLocalIntegralPoly4 P v).map (O).toSubring.subtype) ≃ₐ[F]
      monogenicLocalProduct4 P v :=
  (AdjoinRoot.algEquivOfEq F _ _ (monogenicLocalIntegralPoly4_map P v)).trans
    (monogenicLocalToProduct4 P v)

theorem monogenicLocalOrderEmbed4_eq_comp :
    monogenicLocalOrderEmbed4 P v =
      (monogenicIntegralPresentation4 P v).toRingHom.comp
        (monogenicBaseMap4 (O).toSubring.subtype (monogenicLocalIntegralPoly4 P v)) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a) =
      monogenicIntegralPresentation4 P v
        (monogenicBaseMap4 (O).toSubring.subtype (monogenicLocalIntegralPoly4 P v)
          (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a))
    rw [monogenicBaseMap4,AdjoinRoot.map_of]
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.of (monogenicLocalIntegralPoly4 P v) a) =
      monogenicIntegralPresentation4 P v (algebraMap F _ (a : F))
    rw [(monogenicIntegralPresentation4 P v).commutes]
    funext w
    exact monogenicLocalOrderEmbed4_coeff P v a w
  · rw [RingHom.comp_apply,monogenicBaseMap4,AdjoinRoot.map_root]
    change monogenicLocalOrderEmbed4 P v (AdjoinRoot.root (monogenicLocalIntegralPoly4 P v)) =
      (monogenicLocalToProduct4 P v)
        (AdjoinRoot.algEquivOfEq F _ _ (monogenicLocalIntegralPoly4_map P v) (AdjoinRoot.root _))
    rw [AdjoinRoot.algEquivOfEq_root]
    ext w
    rw [monogenicLocalOrderEmbed4_root,monogenicLocalToProduct4_root]

/-- The actual integral order's power basis, transported to the
product of the local fields. -/
def monogenicLocalPowerBasis4 (hP : P.Monic) :
    Basis (Fin (monogenicLocalIntegralPoly4 P v).natDegree) F (monogenicLocalProduct4 P v) :=
  (monogenicMappedBasis4 (O).toSubring.subtype _ (hP.map _)).map
    (monogenicIntegralPresentation4 P v).toLinearEquiv

theorem monogenicLocalOrderRange4_iff (hP : P.Monic) (x : monogenicLocalProduct4 P v) :
    x ∈ Set.range (monogenicLocalOrderEmbed4 P v) ↔
      ∀ j, ‖(monogenicLocalPowerBasis4 P v hP).repr x j‖ ≤ 1 := by
  let e := monogenicIntegralPresentation4 P v
  let i := (O).toSubring.subtype
  let p := monogenicLocalIntegralPoly4 P v
  let h := hP.map (algebraMap ℤ O)
  let b := monogenicMappedBasis4 i p h
  let b' := monogenicLocalPowerBasis4 P v hP
  have hmap (u : AdjoinRoot p) : monogenicLocalOrderEmbed4 P v u = e (monogenicBaseMap4 i p u) :=
    RingHom.congr_fun (monogenicLocalOrderEmbed4_eq_comp P v) u
  have hcoord (y : monogenicLocalProduct4 P v) (j : Fin p.natDegree) :
      b'.repr y j = b.repr (e.symm y) j := rfl
  constructor
  · rintro ⟨u,rfl⟩ j
    rw [hcoord,hmap,AlgEquiv.symm_apply_apply]
    have he : b.repr (monogenicBaseMap4 i p u) j = i ((AdjoinRoot.powerBasisAux' h).repr u j) :=
      monogenicBaseMap4_repr i p h u j
    rw [he]
    exact ((AdjoinRoot.powerBasisAux' h).repr u j).property
  · intro hx
    have hm : e.symm x ∈ Set.range (monogenicBaseMap4 i p) := by
      apply (monogenicBaseMap4_mem_range_iff i p h _).mpr
      intro j
      exact ⟨⟨b.repr (e.symm x) j,(congrArg norm (hcoord x j)).symm.trans_le (hx j)⟩,rfl⟩
    obtain ⟨u,hu⟩ := hm
    refine ⟨u,?_⟩
    rw [hmap,hu,AlgEquiv.apply_symm_apply]

attribute [local instance] Place.Above.finite

/-- Every coordinate of a genuine local power basis is continuous on
the actual product local-field topology. -/
theorem monogenicLocalPowerBasis4_coord_continuous (hP : P.Monic)
    (j : Fin (monogenicLocalIntegralPoly4 P v).natDegree) :
    Continuous (fun x : monogenicLocalProduct4 P v =>
      (monogenicLocalPowerBasis4 P v hP).repr x j) := by
  let b := monogenicLocalPowerBasis4 P v hP
  let : FiniteDimensional F (monogenicLocalProduct4 P v) := Module.Finite.of_basis b
  exact (b.coord j).continuous_of_finiteDimensional

/-- The complete order really is open in the local algebra. -/
theorem monogenicLocalOrderRange4_isOpen (hP : P.Monic) :
    IsOpen (Set.range (monogenicLocalOrderEmbed4 P v)) := by
  let b := monogenicLocalPowerBasis4 P v hP
  have he : Set.range (monogenicLocalOrderEmbed4 P v) =
      ⋂ j : Fin (monogenicLocalIntegralPoly4 P v).natDegree,
        (fun x : monogenicLocalProduct4 P v => b.repr x j) ⁻¹' ((Place.fin v).subring : Set F) := by
    ext x
    rw [monogenicLocalOrderRange4_iff P v hP,Set.mem_iInter]
    exact forall_congr' fun j => (Place.mem_subring_fin v _).symm
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    (Place.fin v).isOpen_subring.preimage (monogenicLocalPowerBasis4_coord_continuous P v hP j)

/-- There is a nonzero genuine scalar in the base valuation ring whose
multiple of the entire maximal-order product lies in the complete
monogenic order. This supplies a conductor ideal without assuming
an index or any finite-model exhaustion. -/
theorem monogenicLocalOrder_hasConductorScalar4 (hP : P.Monic) :
    ∃ a : F, a ≠ 0 ∧ ‖a‖ ≤ 1 ∧
      ∀ x ∈ monogenicLocalProductIntegers4 P v,
        a • x ∈ Set.range (monogenicLocalOrderEmbed4 P v) := by
  let b := monogenicLocalPowerBasis4 P v hP
  let f (x : monogenicLocalProduct4 P v) : ℝ := ∑ j, ‖b.repr x j‖
  have hf : Continuous f := continuous_finsetSum _ fun j _ =>
    (monogenicLocalPowerBasis4_coord_continuous P v hP j).norm
  obtain ⟨R,hR⟩ := (monogenicLocalProductIntegers4_isCompact P v).bddAbove_image hf.continuousOn
  let B := max 1 R
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hBnd (x : monogenicLocalProduct4 P v) (hx : x ∈ monogenicLocalProductIntegers4 P v)
      (j : Fin (monogenicLocalIntegralPoly4 P v).natDegree) : ‖b.repr x j‖ ≤ B :=
    (Finset.single_le_sum (fun k _ => norm_nonneg (b.repr x k)) (Finset.mem_univ j)).trans
      ((hR ⟨x,hx,rfl⟩).trans (le_max_right _ _))
  have hπ : ‖(v.uniformizer : F)‖ < 1 := by
    rw [v.norm_eq,v.ord_uniformizer,zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ v.one_lt_step
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hB) hπ
  let a : F := (v.uniformizer : F)^N
  refine ⟨a,pow_ne_zero _ v.uniformizer.ne_zero,?_,?_⟩
  · change ‖(v.uniformizer : F)^N‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hπ.le
  · intro x hx
    apply (monogenicLocalOrderRange4_iff P v hP _).mpr
    intro j
    change ‖b.repr (a • x) j‖ ≤ 1
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,norm_mul]
    apply (mul_le_mul_of_nonneg_left (hBnd x hx j) (norm_nonneg _)).trans
    change ‖(v.uniformizer : F)^N‖ * B ≤ 1
    rw [norm_pow]
    exact ((mul_lt_mul_of_pos_right hN hB).trans_eq (inv_mul_cancel₀ hB.ne')).le



local notation "Z" => (monogenicLocalProductIntegers4 P v)

def monogenicLocalOrderIntoIntegers4 (hP : P.Monic) :
    AdjoinRoot (monogenicLocalIntegralPoly4 P v) →+* Z :=
  (monogenicLocalOrderEmbed4 P v).codRestrict Z (monogenicLocalOrderEmbed4_integral P v hP)

/-- Scalar multiplication in the true maximal integer product. -/
def scalarIntegralProduct4 (a : F) (ha : ‖a‖ ≤ 1) : Z →+ Z where
  toFun x := ⟨a • x.val,by
    intro w
    change a • x.val w ∈ w.val.subring
    rw [Algebra.smul_def]
    apply (w.val.subring).mul_mem _ (x.property w)
    apply (w.val.mem_subring _).mpr
    intro _
    rw [norm_algebraMap']
    exact ha⟩
  map_zero' := Subtype.ext (smul_zero a)
  map_add' x y := Subtype.ext (smul_add a x.val y.val)

theorem scalarIntegralProduct4_mul (a : F) (ha : ‖a‖ ≤ 1) (x y : Z) :
    scalarIntegralProduct4 P v a ha (x*y) = scalarIntegralProduct4 P v a ha x*y := by
  apply Subtype.ext
  change a • (x.val*y.val) = a • x.val*y.val
  exact (Algebra.smul_mul_assoc a x.val y.val).symm

/-- The normalization condition is the actual saturation by the
maximal integer product: O_E M = O_E. Stability under the genuine
monogenic order is required. Conductor inclusion will be a theorem. -/
@[ext] structure NormalizedLocalOrderLattice4 (hP : P.Monic) where
  carrier : AddSubgroup Z
  stable : ∀ r ∈ (monogenicLocalOrderIntoIntegers4 P v hP).range,
    ∀ m ∈ carrier, r*m ∈ carrier
  saturated : Ideal.span (carrier : Set Z) = ⊤

/-- Every normalized R-lattice contains the same conductor ideal.
This is derived from O_E M = O_E, not an imposed finite search bound. -/
theorem normalizedLocalOrderLattice4_containsConductor (hP : P.Monic)
    (a : F) (ha : ‖a‖ ≤ 1)
    (hC : ∀ x ∈ Z, a • x ∈ Set.range (monogenicLocalOrderEmbed4 P v))
    (M : NormalizedLocalOrderLattice4 P v hP) :
    (scalarIntegralProduct4 P v a ha).range ≤ M.carrier := by
  let A := scalarIntegralProduct4 P v a ha
  have haR (x : Z) : A x ∈ (monogenicLocalOrderIntoIntegers4 P v hP).range := by
    obtain ⟨u,hu⟩ := hC x.val x.property
    exact ⟨u,Subtype.ext hu⟩
  let J : Ideal Z :=
    { carrier := {x | ∀ y : Z, A (y*x) ∈ M.carrier}
      zero_mem' := fun y => by rw [mul_zero,map_zero]; exact M.carrier.zero_mem
      add_mem' := fun hx hy z => by rw [mul_add,map_add]; exact M.carrier.add_mem (hx z) (hy z)
      smul_mem' := fun r x hx y => by
        change A (y*(r*x)) ∈ M.carrier
        rw [←mul_assoc]
        exact hx (y*r) }
  have hMJ : (M.carrier : Set Z) ⊆ J := by
    intro x hx
    change ∀ y : Z, A (y*x) ∈ M.carrier
    intro y
    change scalarIntegralProduct4 P v a ha (y*x) ∈ M.carrier
    rw [scalarIntegralProduct4_mul]
    exact M.stable (A y) (haR y) x hx
  have htop : (⊤ : Ideal Z) ≤ J := by
    rw [← M.saturated]
    exact Ideal.span_le.mpr hMJ
  have h1 : (1 : Z) ∈ J := htop (by simp)
  rintro y ⟨z,rfl⟩
  change A z ∈ M.carrier
  have hz := (show ∀ y : Z, A (y*1) ∈ M.carrier from h1) z
  simpa only [mul_one] using hz

/-- The conductor scalar gives an open subgroup of the compact product
integer ring. Its additive quotient is finite by actual compactness and
discreteness. -/
theorem scalarIntegralProduct4_finiteQuotient (a : F) (ha0 : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    Finite (Z ⧸ (scalarIntegralProduct4 P v a ha).range) := by
  let H : AddSubgroup Z := (scalarIntegralProduct4 P v a ha).range
  let S : Set (monogenicLocalProduct4 P v) := (fun x => a • x) '' (Z : Set (monogenicLocalProduct4 P v))
  have hS : IsOpen S := isOpenMap_smul₀ ha0 _ (monogenicLocalProductIntegers4_isOpen P v)
  have hEq : (H : Set Z) = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
    · rintro ⟨u,hu,hEq⟩
      exact ⟨⟨u,hu⟩,Subtype.ext hEq⟩
  have hH : IsOpen (H : Set Z) := hEq ▸ hS.preimage continuous_subtype_val
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (monogenicLocalProductIntegers4_isCompact P v)
  let : CompactSpace (Z ⧸ H) := inferInstance
  have himg : (QuotientAddGroup.mk : Z → Z ⧸ H) '' (H : Set Z) = {0} := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuotientAddGroup.eq_zero_iff z).mpr hz)
    · intro hq
      have hq' : q = 0 := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨0,H.zero_mem,by simp⟩
  let : DiscreteTopology (Z ⧸ H) := discreteTopology_iff_isOpen_singleton_zero.mpr
    (himg ▸ QuotientAddGroup.isOpenMap_coe _ hH)
  exact finite_of_compact_of_discrete

/-- All actual normalized local monogenic lattices form a finite type,
because the genuine conductor is common to every one of them. -/
theorem normalizedLocalOrderLattice4_finite (hP : P.Monic) :
    Finite (NormalizedLocalOrderLattice4 P v hP) := by
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  let H : AddSubgroup Z := (scalarIntegralProduct4 P v a ha).range
  let : Finite (Z ⧸ H) := scalarIntegralProduct4_finiteQuotient P v a ha0 ha
  let : Finite (AddSubgroup (Z ⧸ H)) :=
    Finite.of_injective (fun M : AddSubgroup (Z ⧸ H) => (M : Set (Z ⧸ H))) SetLike.coe_injective
  let q : Z →+ (Z ⧸ H) := QuotientAddGroup.mk' H
  let f (M : NormalizedLocalOrderLattice4 P v hP) := M.carrier.map q
  apply Finite.of_injective f
  intro M N h
  have hM : q.ker ≤ M.carrier := by
    rw [QuotientAddGroup.ker_mk']
    exact normalizedLocalOrderLattice4_containsConductor P v hP a ha hC M
  have hN : q.ker ≤ N.carrier := by
    rw [QuotientAddGroup.ker_mk']
    exact normalizedLocalOrderLattice4_containsConductor P v hP a ha hC N
  apply NormalizedLocalOrderLattice4.ext
  calc
    M.carrier = (M.carrier.map q).comap q := (AddSubgroup.comap_map_eq_self hM).symm
    _ = (N.carrier.map q).comap q := congrArg (fun J : AddSubgroup (Z ⧸ H) => J.comap q) h
    _ = N.carrier := AddSubgroup.comap_map_eq_self hN


/-- The maximal integer ring of the completed algebra is literally
the finite product of the respective integer rings. -/
def localProductIntegerEquiv4 : Z ≃+* ((w : W) → w.val.subring) where
  toFun x w := ⟨x.val w,x.property w⟩
  invFun x := ⟨fun w => (x w).val,fun w => (x w).property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

local instance localProductDVR4 (w : W) : IsDiscreteValuationRing w.val.subring := by
  obtain ⟨z,rfl⟩ := (FinPlace.aboveEquiv (algebraMap ℚ E₀) v).surjective w
  change IsDiscreteValuationRing (integers (Place.fin z.val).Completion)
  infer_instance

/-- A chosen genuine uniformizer in each of the actual component DVRs. -/
def localProductUniformizer4 (w : W) : w.val.subring :=
  Classical.choose (IsDiscreteValuationRing.exists_irreducible w.val.subring)

theorem localProductUniformizer4_irreducible (w : W) :
    Irreducible (localProductUniformizer4 P v w) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible w.val.subring)

/-- The canonical vector of uniformizer powers associated to a tuple
of valuations. It is in the actual product integer ring. -/
def localProductValuationGenerator4 (k : W → ℕ) : Z :=
  (localProductIntegerEquiv4 P v).symm (fun w => (localProductUniformizer4 P v w)^k w)

theorem localProductValuationGenerator4_ne_zero (k : W → ℕ) (w : W) :
    (localProductValuationGenerator4 P v k).val w ≠ 0 := by
  have h : (localProductUniformizer4 P v w)^k w ≠ 0 :=
    pow_ne_zero _ (localProductUniformizer4_irreducible P v w).ne_zero
  intro hz
  exact h (Subtype.ext hz)

/-- Every ideal of the actual integer product which is nonzero in
every component has a generator given by genuine uniformizer powers.
The tuple indexes actual valuations, not formal Euler factors. -/
theorem localProductIdeal_eq_valuationGenerator4 (I : Ideal Z)
    (hI : ∀ w : W, ∃ x ∈ I, x.val w ≠ 0) :
    ∃ k : W → ℕ, I = Ideal.span {localProductValuationGenerator4 P v k} := by
  let e := localProductIntegerEquiv4 P v
  let J := I.map e.toRingHom
  let Jw (w : W) := J.map (Pi.evalRingHom (fun w : W => w.val.subring) w)
  have hJw (w : W) : Jw w ≠ ⊥ := by
    obtain ⟨x,hx,hx0⟩ := hI w
    have hxmem : e x w ∈ Jw w :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
    intro hz
    rw [hz,Ideal.mem_bot] at hxmem
    exact hx0 (congrArg Subtype.val hxmem)
  choose k hk using fun w =>
    IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (hJw w)
      (localProductUniformizer4_irreducible P v w)
  refine ⟨k,?_⟩
  have hprod : Ideal.pi Jw = J := (Ideal.piOrderIso.symm_apply_apply J)
  have hmem (x : Z) : x ∈ I ↔ ∀ w, e x w ∈ Jw w := by
    have h' : x ∈ I ↔ e x ∈ J := by
      constructor
      · exact Ideal.mem_map_of_mem _
      · intro hx
        obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hx
        exact e.injective he ▸ hy
    rw [h',←hprod,Ideal.mem_pi]
  ext x
  rw [hmem,Ideal.mem_span_singleton']
  constructor
  · intro hx
    have hm (w : W) : e x w ∈ Ideal.span {(localProductUniformizer4 P v w)^k w} := hk w ▸ hx w
    choose d hd using fun w => Ideal.mem_span_singleton'.mp (hm w)
    refine ⟨e.symm d,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply]
    rw [show e (localProductValuationGenerator4 P v k) =
      fun w => (localProductUniformizer4 P v w)^k w from e.apply_symm_apply _]
    funext w
    exact hd w
  · rintro ⟨d,rfl⟩ w
    rw [hk w]
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨e d w,?_⟩
    rw [map_mul,Pi.mul_apply]
    have he : e (localProductValuationGenerator4 P v k) w =
      (localProductUniformizer4 P v w)^k w := congrFun (e.apply_symm_apply _) w
    rw [he]

theorem localProductValuationGenerator4_span_injective :
    Function.Injective (fun k : W → ℕ => Ideal.span ({localProductValuationGenerator4 P v k} : Set Z)) := by
  intro k l h
  funext w
  let e := localProductIntegerEquiv4 P v
  let f := (Pi.evalRingHom (fun w : W => w.val.subring) w).comp e.toRingHom
  have h' := congrArg (Ideal.map f) h
  rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at h'
  have hk : f (localProductValuationGenerator4 P v k) = (localProductUniformizer4 P v w)^k w :=
    congrFun (e.apply_symm_apply _) w
  have hl : f (localProductValuationGenerator4 P v l) = (localProductUniformizer4 P v w)^l w :=
    congrFun (e.apply_symm_apply _) w
  rw [hk,hl,←IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible (k w)
    (localProductUniformizer4_irreducible P v w),
    ←IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe_of_irreducible (l w)
    (localProductUniformizer4_irreducible P v w)] at h'
  have hn := (IsDiscreteValuationRing.idealOrderIsoENat w.val.subring).symm.injective h'
  exact ENat.natCast_inj.mp hn


/-- Divisibility in the actual product of DVRs gives a finite cutoff in
each valuation coordinate: above its conductor threshold the change
of power is in the genuine conductor. -/
theorem localValuationGenerator4_conductorCutoff (a : F) (ha0 : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    ∃ c : W → ℕ,
      (∀ k : W → ℕ,
        localProductValuationGenerator4 P v k -
          localProductValuationGenerator4 P v (fun w => min (k w) (c w)) ∈
          (scalarIntegralProduct4 P v a ha).range) ∧
      (∀ k : W → ℕ, (∀ w, c w ≤ k w) →
        localProductValuationGenerator4 P v k ∈ (scalarIntegralProduct4 P v a ha).range) := by
  let A := scalarIntegralProduct4 P v a ha
  let e := localProductIntegerEquiv4 P v
  let z := A 1
  have hz (w : W) : e z w ≠ 0 := by
    intro h
    have he := congrArg Subtype.val h
    change a • (1 : monogenicLocalProduct4 P v) w = 0 at he
    change (algebraMap F w.val.Completion a)*1 = 0 at he
    rw [mul_one] at he
    exact ha0 ((algebraMap F w.val.Completion).injective (he.trans (map_zero _).symm))
  choose c hc using fun w =>
    IsDiscreteValuationRing.associated_pow_irreducible (hz w)
      (localProductUniformizer4_irreducible P v w)
  have hmul (x : Z) : A x = z*x := by
    have h := scalarIntegralProduct4_mul P v a ha (1 : Z) x
    rwa [one_mul] at h
  have hDvd (w : W) (m : ℕ) (hm : c w ≤ m) :
      e z w ∣ (localProductUniformizer4 P v w)^m :=
    (hc w).dvd.trans (pow_dvd_pow _ hm)
  have hRange (x : Z) (h : ∀ w, e z w ∣ e x w) :
      x ∈ A.range := by
    choose y hy using h
    refine ⟨e.symm y,?_⟩
    rw [hmul]
    apply e.injective
    rw [map_mul,e.apply_symm_apply]
    funext w
    exact (hy w).symm
  refine ⟨c,?_,?_⟩
  · intro k
    apply hRange
    intro w
    rw [map_sub,Pi.sub_apply]
    change e z w ∣ (localProductUniformizer4 P v w)^k w -
      (localProductUniformizer4 P v w)^min (k w) (c w)
    by_cases h : k w ≤ c w
    · rw [min_eq_left h,sub_self]
      exact dvd_zero _
    · rw [min_eq_right (le_of_not_ge h)]
      exact dvd_sub (hDvd w (k w) (le_of_not_ge h)) (hc w).dvd
  · intro k hk
    apply hRange
    intro w
    exact hDvd w _ (hk w)

/-- A valuation tuple is admissible exactly when the corresponding
integral stable lattice lies in the actual complete order. -/
def localValuationValid4 (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) : Prop :=
  ∀ x ∈ M.carrier, localProductValuationGenerator4 P v k*x ∈
    (monogenicLocalOrderIntoIntegers4 P v hP).range

/-- The two consequences used in the local ideal generating series:
truncating all saturated tail coordinates preserves admissibility,
and the whole tail lies in the order. This is exact for every normalized
lattice and every valuation tuple, including bad primes. -/
theorem localValuationValid4_finiteTail (hP : P.Monic) :
    ∃ c : W → ℕ,
      (∀ (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ),
        localValuationValid4 P v hP M k ↔
          localValuationValid4 P v hP M (fun w => min (k w) (c w))) ∧
      (∀ (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ),
        (∀ w, c w ≤ k w) → localValuationValid4 P v hP M k) := by
  obtain ⟨a,ha0,ha,hC⟩ := monogenicLocalOrder_hasConductorScalar4 P v hP
  obtain ⟨c,htrunc,htail⟩ := localValuationGenerator4_conductorCutoff P v a ha0 ha
  let A := scalarIntegralProduct4 P v a ha
  let R := (monogenicLocalOrderIntoIntegers4 P v hP).range
  have hAmem (y : Z) : A y ∈ R := by
    obtain ⟨u,hu⟩ := hC y.val y.property
    exact ⟨u,Subtype.ext hu⟩
  have hmulMem (y x : Z) (hy : y ∈ A.range) : y*x ∈ R := by
    obtain ⟨z,rfl⟩ := hy
    rw [←scalarIntegralProduct4_mul]
    exact hAmem _
  refine ⟨c,?_,?_⟩
  · intro M k
    let z₀ := localProductValuationGenerator4 P v k
    let z₁ := localProductValuationGenerator4 P v (fun w => min (k w) (c w))
    have hd : z₀-z₁ ∈ A.range := htrunc k
    constructor
    · intro h x hx
      have hz0 : z₀*x ∈ R := h x hx
      have hzD : (z₀-z₁)*x ∈ R := hmulMem _ _ hd
      have he : z₀*x - (z₀-z₁)*x = z₁*x := by ring
      exact he ▸ R.sub_mem hz0 hzD
    · intro h x hx
      have hz1 : z₁*x ∈ R := h x hx
      have hzD : (z₀-z₁)*x ∈ R := hmulMem _ _ hd
      have he : z₁*x + (z₀-z₁)*x = z₀*x := by ring
      exact he ▸ R.add_mem hz1 hzD
  · intro M k hk x hx
    exact hmulMem _ _ (htail k hk)

end Local

end TruthMines.Results.GL4BeyondEndoscopy
