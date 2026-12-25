/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.RingTheory.Polynomial.Ideal
public import TruthMines.Core.AlgebraicGeometry.Blowup.Affine
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ReesRegularStep

/-! # The time chart of the blowup along a closed centre in the zero fibre

In the chart where the degree-one homogenization of the time coordinate
generates the exceptional ideal, the blowup is the *existing* extended
Rees deformation. No injectivity condition on a generator of the ideal,
finite generation, or normality is required. Stacks, Section 42.53. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial LaurentPolynomial nonZeroDivisors
namespace TruthMines.Core.AlgebraicGeometry.Blowup
open TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
namespace TimeChart
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The ideal of the original closed centre, embedded at time zero. -/
def center : Ideal R[X] :=
  I.map Polynomial.C ⊔ Ideal.span ({Polynomial.X} : Set R[X])

/-- This is the kernel ideal of the actual closed immersion of the centre
into the zero section; it is not a proxy for the relative centre. -/
theorem center_eq_comap_eval_zero : center I = I.comap (evalRingHom 0) := by
  apply le_antisymm
  · apply sup_le
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change (C r).eval 0 ∈ I
      simpa using hr
    · apply Ideal.span_le.mpr
      rintro _ (rfl : _ = X)
      change (X : R[X]).eval 0 ∈ I
      simp
  · intro p hp
    change p.eval 0 ∈ I at hp
    have hc : C (p.eval 0) ∈ center I :=
      (le_sup_left : I.map C ≤ center I) (Ideal.mem_map_of_mem _ hp)
    have hd : p - C (p.eval 0) ∈ RingHom.ker (Polynomial.evalRingHom (0:R)) := by
      change (p - C (p.eval 0)).eval 0 = 0
      simp
    rw [Polynomial.ker_evalRingHom] at hd
    have hdx : p - C (p.eval 0) ∈ Ideal.span ({X} : Set R[X]) := by simpa using hd
    simpa using Ideal.add_mem (center I)
      ((le_sup_right : Ideal.span ({X} : Set R[X]) ≤ center I) hdx) hc

def evalClosed : R[X] →+* R ⧸ I :=
  (Ideal.Quotient.mk I).comp (evalRingHom 0)

theorem center_eq_ker : center I = RingHom.ker (evalClosed I) := by
  rw [center_eq_comap_eval_zero]
  apply SetLike.ext
  intro p
  change p.eval 0 ∈ I ↔ Ideal.Quotient.mk I (p.eval 0) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.symm

theorem evalClosed_surjective : Function.Surjective (evalClosed I) := by
  intro u
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨C r,by simp [evalClosed]⟩

/-- The base of the projective completion is the original closed centre,
not just a scheme with the same underlying set. -/
def closedTimeQuotient : R[X] ⧸ center I ≃+* R ⧸ I :=
  (Ideal.quotEquivOfEq (center_eq_ker I)).trans
    (RingHom.quotientKerEquivOfSurjective (evalClosed_surjective I))

@[simp] theorem closedTimeQuotient_mk (p : R[X]) :
    closedTimeQuotient I (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk I (p.eval 0) := rfl

/-- The degree-one exceptional coordinate defining the time chart. -/
def timeGenerator : center I :=
  ⟨X, (le_sup_right : Ideal.span ({X} : Set R[X]) ≤ center I)
    (Ideal.subset_span (Set.mem_singleton _))⟩

def timeMap : R[X] →+* extendedRees I :=
  Polynomial.eval₂RingHom (algebraMap R (extendedRees I)) (TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter I)

private theorem direction_mul_parameter (b : I) :
    extendedDirection I b * TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter I = algebraMap R (extendedRees I) b.val := by
  apply Subtype.ext
  change (extendedDirection I b).val * LaurentPolynomial.T (-1) = LaurentPolynomial.C b.val
  rw [extendedDirection_val,LaurentPolynomial.mul_T_assoc]
  simp

private theorem center_maps_into_parameter : center I ≤
    (Ideal.span ({TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter I} : Set (extendedRees I))).comap (timeMap I) := by
  apply sup_le
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change timeMap I (C r) ∈ Ideal.span _
    rw [Ideal.mem_span_singleton']
    refine ⟨extendedDirection I ⟨r,hr⟩,?_⟩
    simpa [timeMap] using direction_mul_parameter I ⟨r,hr⟩
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = X)
    change timeMap I X ∈ Ideal.span _
    simp [timeMap]

theorem lift_exists :
    ∃ g : affineAlgebra (center I) (timeGenerator I) →+* extendedRees I,
      g.comp (algebraMap R[X] _) = timeMap I := by
  apply (existsUnique_lift (center I) (timeGenerator I) (timeMap I) ?_ ?_).exists
  · change timeMap I X ∈ _
    simpa [timeMap] using (isRegular_iff_mem_nonZeroDivisors.mp (parameter_regular I))
  · intro b
    change timeMap I X ∣ timeMap I b.val
    simpa [timeMap] using
      (Ideal.mem_span_singleton.mp (center_maps_into_parameter I b.property))

def comparison : affineAlgebra (center I) (timeGenerator I) →+* extendedRees I :=
  (lift_exists I).choose

@[simp] theorem comparison_base (r : R[X]) :
    comparison I (algebraMap R[X] _ r) = timeMap I r :=
  DFunLike.congr_fun (lift_exists I).choose_spec r

@[simp] theorem comparison_time :
    comparison I (algebraMap R[X] _ X) = TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter I := by
  simp [timeMap]

def spatialGenerator (b : I) : center I :=
  ⟨C b.val,(le_sup_left : I.map Polynomial.C ≤ center I) (Ideal.mem_map_of_mem _ b.property)⟩

@[simp] theorem comparison_direction (b : I) :
    comparison I (generator (center I) (timeGenerator I) (spatialGenerator I b)) =
        extendedDirection I b := by
  apply (parameter_regular I).right
  have e := congrArg (comparison I) (generator_mul (center I) (timeGenerator I) (spatialGenerator I b))
  rw [map_mul,comparison_base,comparison_base] at e
  dsimp only
  rw [direction_mul_parameter]
  simpa [timeGenerator,spatialGenerator,timeMap] using e

private theorem timeMap_injective : Function.Injective (timeMap I) := by
  have h : (extendedRees I).val.toRingHom.comp (timeMap I) =
      LaurentPolynomial.invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro r
      simp [timeMap]
    · simp [timeMap,TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter]
  intro x y he
  apply Polynomial.toLaurent_injective
  apply LaurentPolynomial.invert.injective
  exact ((DFunLike.congr_fun h x).symm.trans (congrArg Subtype.val he)).trans
    (DFunLike.congr_fun h y)

theorem comparison_injective : Function.Injective (comparison I) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 0
  change comparison I z = 0 at hz
  obtain ⟨⟨r,b⟩,hr⟩ := IsLocalization.surj (.powers ((timeGenerator I).val)) z.val
  obtain ⟨n,hn⟩ := b.property
  change (timeGenerator I).val ^ n = b.val at hn
  have e : z * (algebraMap R[X] (affineAlgebra (center I) (timeGenerator I)) (timeGenerator I).val)^n = algebraMap R[X] _ r := by
    apply Subtype.ext
    change z.val * (algebraMap R[X] (Localization.Away (timeGenerator I).val) (timeGenerator I).val)^n = algebraMap R[X] _ r
    rwa [← map_pow,hn]
  have hh := congrArg (comparison I) e
  rw [map_mul,hz,zero_mul,comparison_base] at hh
  have hr0 : r = 0 := (timeMap_injective I) (hh.symm.trans (map_zero _).symm)
  rw [hr0,map_zero] at e
  exact (mem_nonZeroDivisors_iff_right.mp
    (pow_mem (exceptional_regular (center I) (timeGenerator I)) n)) z e

theorem comparison_surjective : Function.Surjective (comparison I) := by
  let P : Subalgebra R (extendedRees I) :=
    { (comparison I).range with
      algebraMap_mem' := fun r ↦ ⟨algebraMap R[X] _ (C r), by simp [timeMap]⟩ }
  have hdir (a : I) : extendedDirection I a ∈ P :=
    ⟨generator (center I) (timeGenerator I) (spatialGenerator I a),comparison_direction I a⟩
  let B := (P.comap (positiveEmbedding I)).map (reesAlgebra I).val
  have h : reesAlgebra I ≤ B := by
    rw [← adjoin_monomial_eq_reesAlgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨⟨monomial 1 a,reesAlgebra.monomial_mem.mpr (by simpa using ha)⟩,hdir ⟨a,ha⟩,rfl⟩
  have hpos (p : reesAlgebra I) : positiveEmbedding I p ∈ P := by
    obtain ⟨q,hq,eq⟩ := h p.property
    exact (Subtype.ext eq : q = p) ▸ hq
  have ht : TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.parameter I ∈ P := ⟨algebraMap R[X] _ X,comparison_time I⟩
  intro z
  obtain ⟨p,rfl⟩ := reesParameter_surjective I z
  change Polynomial.eval₂ _ _ p ∈ P
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [Polynomial.eval₂_add]; exact P.add_mem ha hb
  | monomial n a => rw [Polynomial.eval₂_monomial]; exact P.mul_mem (hpos a) (P.pow_mem ht n)

/-- The standard chart of the blowup of the zero-time centre is the actual
extended Rees deformation; the old base coordinate is its time parameter,
and the quotient of each centre element by time is its normal direction. -/
def timeChartEquiv : affineAlgebra (center I) (timeGenerator I) ≃+* extendedRees I :=
  RingEquiv.ofBijective (comparison I) ⟨comparison_injective I,comparison_surjective I⟩

end TimeChart
end TruthMines.Core.AlgebraicGeometry.Blowup
