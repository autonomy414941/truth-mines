/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.CompactNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.FiniteCounting

/-!
# HaarCoset

The arithmetic Shintani equality for Haar averages of tests factoring through a finite quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

section FiniteHaarQuotient

/-! Haar pushforward to finite quotient groups is exactly normalized counting. -/


open scoped BigOperators ENNReal
open MeasureTheory

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G Q : Type*} [Group G] [Group Q] [MeasurableSpace G] [MeasurableSpace Q]
  [MeasurableMul G] [MeasurableMul Q] [MeasurableSingletonClass Q] [Fintype Q]

/-- A measurable surjective finite quotient pushes any normalized
left-invariant measure to normalized counting, without a choice of
coset representatives or of an ambient Haar normalization. -/
theorem finiteQuotient_map_eq_count (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (r : G →* Q) (hr : Measurable r) (hs : Function.Surjective r) :
    Measure.map r μ = (Fintype.card Q : ℝ≥0∞)⁻¹ • Measure.count := by
  classical
  let ν := Measure.map r μ
  let : ν.IsMulLeftInvariant := isMulLeftInvariant_map r.toMulHom hr hs
  have ht : ν Set.univ = 1 := by simp [ν, Measure.map_apply hr]
  have hm (x : Q) : ν {x} = ν {1} := by
    have he : (fun y : Q => x * y) ⁻¹' ({x} : Set Q) = {1} := by
      ext a
      change x*a = x ↔ a = 1
      simp
    simpa only [he] using (measure_preimage_mul ν x ({x} : Set Q)).symm
  have hh : (∑ q : Q, ν {q}) = 1 := by simpa only [sum_measure_singleton, Finset.coe_univ] using ht
  simp only [hm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hd0 : (Fintype.card Q : ℝ≥0∞) ≠ 0 := by simp
  have hdt : (Fintype.card Q : ℝ≥0∞) ≠ ∞ := by simp
  have hd : ν {1} = (Fintype.card Q : ℝ≥0∞)⁻¹ := by
    calc
      ν {1} = (Fintype.card Q : ℝ≥0∞)⁻¹ * ((Fintype.card Q : ℝ≥0∞) * ν {1}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hd0 hdt, one_mul]
      _ = _ := by rw [hh, mul_one]
  apply Measure.ext_of_singleton
  intro q
  change ν {q} = _
  rw [hm, hd]
  simp

/-- A real test function on the finite quotient has the exact
normalized-sum formula for its integral on the compact source. -/
theorem finiteQuotient_integral_eq_sum (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (r : G →* Q) (hr : Measurable r) (hs : Function.Surjective r) (f : Q → ℝ) :
    (∫ x, f (r x) ∂μ) = (∑ q : Q, f q) / Fintype.card Q := by
  have hf : Measurable f := measurable_of_countable f
  rw [← integral_map hr.aemeasurable hf.aestronglyMeasurable, finiteQuotient_map_eq_count μ r hr hs,
    integral_smul_measure, integral_count]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteHaarQuotient

section FiniteRationalMeanBridge

/-! Transfer of rational exact counting identities to all real
observables on the same finite tests. -/


open scoped BigOperators

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

def realCountingMean {U : Type*} [Finite U] (f : U → ℝ) : ℝ :=
  letI := Fintype.ofFinite U
  (∑ x : U, f x) / Nat.card U

private theorem countingMean_cast {U : Type*} [Finite U] (f : U → ℚ) :
    (countingMean f : ℝ) = realCountingMean (fun x => (f x : ℝ)) := by
  unfold countingMean realCountingMean
  push_cast
  rfl

private theorem realCountingMean_partition {U W : Type*} [Finite U] [Fintype W] [DecidableEq W] (p : U → W)
    (f : W → ℝ) :
    realCountingMean (fun x => f (p x)) =
      ∑ w : W, realCountingMean (fun x => if p x = w then 1 else 0) * f w := by
  classical
  let := Fintype.ofFinite U
  have h (x : U) : f (p x) = ∑ w : W, (if p x = w then 1 else 0) * f w := by
    simp [ite_mul, eq_comm]
  change (∑ x : U, f (p x)) / Nat.card U =
    ∑ w : W, (((∑ x : U, if p x = w then (1 : ℝ) else 0) / Nat.card U) * f w)
  have hh : (∑ x : U, f (p x)) = ∑ x : U, ∑ w : W, (if p x = w then 1 else 0) * f w :=
    Finset.sum_congr rfl (fun x _ => h x)
  rw [hh, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_mul, mul_div_right_comm]

/-- Equality for all rational-valued tests identifies the same
finite distribution for every real-valued test. -/
theorem realCountingMean_eq_of_rational {U V W : Type*} [Finite U] [Finite V] [Finite W]
    (p : U → W) (q : V → W)
    (h : ∀ f : W → ℚ, countingMean (fun x => f (p x)) = countingMean (fun y => f (q y)))
    (f : W → ℝ) :
    realCountingMean (fun x => f (p x)) = realCountingMean (fun y => f (q y)) := by
  classical
  let := Fintype.ofFinite W
  rw [realCountingMean_partition p f, realCountingMean_partition q f]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  have hh := congrArg (fun z : ℚ => (z : ℝ)) (h (fun v => if v = w then 1 else 0))
  rw [countingMean_cast, countingMean_cast] at hh
  simpa only [apply_ite (fun z : ℚ => (z : ℝ)), Rat.cast_one, Rat.cast_zero] using hh

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end FiniteRationalMeanBridge

section CompactKernelCosetArithmeticMeasure

/-! Haar averages on compact congruence cosets give exact finite
uniform averages on their finer reduction fibres. -/


open scoped BigOperators
open MeasureTheory

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {G H J : Type*} [Group G] [Group H] [Group J]

/-- Restricting a finer reduction to the coarse kernel gives the
finer quotient's coarse kernel. -/
def mapCoarseKernel (g : G →* H) (r : H →* J) : (r.comp g).ker →* r.ker where
  toFun := fun x => ⟨g x.val,x.property⟩
  map_one' := Subtype.ext (map_one g)
  map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)

theorem mapCoarseKernel_surjective (g : G →* H) (r : H →* J)
    (hg : Function.Surjective g) : Function.Surjective (mapCoarseKernel g r) := by
  intro y
  obtain ⟨x,hx⟩ := hg y.val
  exact ⟨⟨x,by change r (g x) = 1; rw [hx]; exact y.property⟩,Subtype.ext hx⟩

variable [MeasurableSpace G] [MeasurableSpace H] in
theorem mapCoarseKernel_measurable (g : G →* H) (r : H →* J)
    (hg : Measurable g) : Measurable (mapCoarseKernel g r) :=
  (hg.comp measurable_subtype_coe).subtype_mk

/-- Translation by a representative identifies the finite kernel
with its exact reduction fibre. -/
def leftReductionFibreEquiv (r : H →* J) (y : H) : r.ker ≃ {z // r z = r y} where
  toFun := fun z => ⟨y * z.val,by rw [map_mul, show r z.val = 1 from z.property, mul_one]⟩
  invFun := fun z => ⟨y⁻¹ * z.val,by change r (y⁻¹ * z.val) = 1; rw [map_mul,map_inv,z.property,inv_mul_cancel]⟩
  left_inv := fun z => Subtype.ext (by change y⁻¹ * (y * z.val) = z.val; group)
  right_inv := fun z => Subtype.ext (by change y * (y⁻¹ * z.val) = z.val; group)

variable [MeasurableSpace G] [MeasurableMul G]
  [MeasurableSpace H] [MeasurableMul H] [MeasurableSingletonClass H] [Finite H]

/-- The normalized Haar averaging over the fine image of a coset
is the normalized finite counting average over that exact fibre. -/
theorem integral_coarseKernel_coset_eq_countingMean (g : G →* H) (r : H →* J)
    (hg : Function.Surjective g) (hgm : Measurable g)
    (μ : Measure (r.comp g).ker) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (x : G) (f : H → ℝ) :
    (∫ k : (r.comp g).ker, f (g (x * k.val)) ∂μ) =
      realCountingMean (fun z : {z // r z = r (g x)} => f z.val) := by
  classical
  let := Fintype.ofFinite r.ker
  let := Fintype.ofFinite {z // r z = r (g x)}
  let e := leftReductionFibreEquiv r (g x)
  let f' := fun z : r.ker => f (g x * z.val)
  let : MeasurableMul (r.comp g).ker :=
    ⟨fun c => (measurable_subtype_coe.const_mul c.val).subtype_mk,
      fun c => (measurable_subtype_coe.mul_const c.val).subtype_mk⟩
  let : MeasurableMul r.ker :=
    ⟨fun c => (measurable_subtype_coe.const_mul c.val).subtype_mk,
      fun c => (measurable_subtype_coe.mul_const c.val).subtype_mk⟩
  have h := finiteQuotient_integral_eq_sum μ (mapCoarseKernel g r)
    (mapCoarseKernel_measurable g r hgm) (mapCoarseKernel_surjective g r hg) f'
  change (∫ k : (r.comp g).ker, f (g (x * k.val)) ∂μ) = _
  simp_rw [map_mul g]
  change (∫ k : (r.comp g).ker, f' (mapCoarseKernel g r k) ∂μ) = _
  rw [h]
  have he : (∑ k : r.ker, f' k) = ∑ z : {z // r z = r (g x)}, f z.val :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  change (∑ k : r.ker, f' k) / Fintype.card r.ker =
    (∑ z : {z // r z = r (g x)}, f z.val) / Nat.card {z // r z = r (g x)}
  rw [he, Nat.card_eq_fintype_card, Fintype.card_congr e]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end CompactKernelCosetArithmeticMeasure

section ActualCompactKernelIntegral

/-! The finite-quotient Haar averaging identity for the arithmetic
Shintani norm on integral orders. -/


open scoped TensorProduct
open Algebra IsLocalRing Module NumberField MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L] {v : FinPlace K} {w : FinPlace L}
  {M : Type*} [Ring M] [Algebra (integers v.place.Completion) M]
  [Module.Free (integers v.place.Completion) M] [Module.Finite (integers v.place.Completion) M]

set_option maxHeartbeats 1000000 in
/-- Haar averaging over a coarse congruence coset commutes with
the genuine integral norm when the class test depends on a finer
finite two-sided quotient. All measures are normalized on the kernels;
the unnormalized Haar masses of those kernels may differ. -/
theorem finitePlaceCompactOrderNorm_kernelIntegral
    (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1) {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    {I J : Ideal M} [I.IsTwoSided] [J.IsTwoSided] [Finite (M ⧸ I)] [Finite (M ⧸ J)] (h : I ≤ J) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let R := integers v.place.Completion
    let S := integers w.place.Completion
    let U := (M ⊗[R] S)ˣ
    let V := Mˣ
    letI : TopologicalSpace M := moduleTopology R M
    letI : TopologicalSpace (M ⊗[R] S) := moduleTopology R _
    letI : MeasurableSpace U := borel U
    letI : MeasurableSpace V := borel V
    let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let F := orderUnitFrob (A := M) σ
    let hF := finitePlaceOrderUnitFrob_period (A := M) hw he hg
    let p := rightOrderUnitReduction (R := R) (S := S) I
    let q := baseOrderUnitReduction (R := R) I
    let r := relativeOrderUnitFactor (R := R) (S := S) h
    let s := baseOrderUnitFactor (R := R) h
    ∀ (μ : Measure (r.comp p).ker) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
        (ν : Measure (s.comp q).ker) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
        (δ : U) (γ : V),
        finitePlaceCompactOrderNorm hw he hg (orderTwistClass F hF δ) = ConjClasses.mk γ →
        ∀ (f : ConjClasses (M ⧸ I)ˣ → ℝ),
          (∫ z : (r.comp p).ker,
            f (ConjClasses.map q (finitePlaceCompactOrderNorm hw he hg
              (orderTwistClass F hF (δ * z.val)))) ∂μ) =
          (∫ z : (s.comp q).ker, f (ConjClasses.mk (q (γ * z.val))) ∂ν) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let R := integers v.place.Completion
  let S := integers w.place.Completion
  let U := (M ⊗[R] S)ˣ
  let V := Mˣ
  let A := (M ⧸ I) ⊗[R] S
  let B := (M ⧸ J) ⊗[R] S
  let : TopologicalSpace M := moduleTopology R M
  let : IsModuleTopology R M := ⟨rfl⟩
  let : TopologicalSpace (M ⊗[R] S) := moduleTopology R _
  let : IsModuleTopology R (M ⊗[R] S) := ⟨rfl⟩
  let D := MulAction.stabilizer Gal(L/K) (Place.fin w)
  let : Fintype D := Fintype.ofFinite _
  obtain ⟨b,_⟩ := exists_actual_integral_normal_basis (K := K) (L := L) (v := v) (w := w) hw he
  let c := Module.Free.chooseBasis R M
  let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
  let : Module.Finite R S := Module.Finite.of_basis b
  let : Module.Finite R (M ⊗[R] S) := Module.Finite.of_basis (c.tensorProduct b)
  let : IsTopologicalRing M := IsModuleTopology.isTopologicalRing R M
  let : IsTopologicalRing (M ⊗[R] S) := IsModuleTopology.isTopologicalRing R _
  let : MeasurableSpace U := borel U
  let : MeasurableSpace V := borel V
  let : BorelSpace U := ⟨rfl⟩
  let : BorelSpace V := ⟨rfl⟩
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : TopologicalSpace (M ⧸ I) := ⊥
  let : DiscreteTopology (M ⧸ I) := ⟨rfl⟩
  let : Finite A := finitePlaceOrderTensorFinite (A := M ⧸ I) hw he
  let : Finite B := finitePlaceOrderTensorFinite (A := M ⧸ J) hw he
  let : MeasurableSpace Aˣ := ⊤
  let : MeasurableSpace (M ⧸ I)ˣ := ⊤
  let : DiscreteMeasurableSpace Aˣ := ⟨fun _ => trivial⟩
  let : DiscreteMeasurableSpace (M ⧸ I)ˣ := ⟨fun _ => trivial⟩
  let : BorelSpace Aˣ := inferInstance
  let : BorelSpace (M ⧸ I)ˣ := inferInstance
  let : Finite (ConjClasses (M ⧸ I)ˣ) := Finite.of_surjective _ ConjClasses.mk_surjective
  let σ := actualIntegerFrobHom hw ⟨g, FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
  let F := orderUnitFrob (A := M) σ
  let Fq := orderUnitFrob (A := M ⧸ I) σ
  let FJ := orderUnitFrob (A := M ⧸ J) σ
  let hF := finitePlaceOrderUnitFrob_period (A := M) hw he hg
  let hFq := finitePlaceOrderUnitFrob_period (A := M ⧸ I) hw he hg
  let hFJ := finitePlaceOrderUnitFrob_period (A := M ⧸ J) hw he hg
  let p := rightOrderUnitReduction (R := R) (S := S) I
  let q := baseOrderUnitReduction (R := R) I
  let r := relativeOrderUnitFactor (R := R) (S := S) h
  let s := baseOrderUnitFactor (R := R) h
  let rJ := rightOrderUnitReduction (R := R) (S := S) J
  let sJ := baseOrderUnitReduction (R := R) J
  let N := finitePlaceOrderNorm (A := M ⧸ I) hw he hg
  let N' := finitePlaceOrderNorm (A := M ⧸ J) hw he hg
  have hp : Function.Surjective p := rightOrderUnitReduction_surjective I b
  have hq : Function.Surjective q := baseOrderUnitReduction_surjective (R := R) I
  have hpm : Measurable p :=
    (finitePlaceRightOrderUnitReduction_continuous hw he I).measurable
  have hqm : Measurable q := (finitePlaceBaseOrderUnitReduction_continuous I).measurable
  dsimp only
  intro μ _ _ ν _ _ δ γ hγ f
  have hcoarse : N' (orderTwistClass FJ hFJ (r (p δ))) = ConjClasses.mk (s (q γ)) := by
    rw [show r (p δ) = rJ δ from rightOrderUnitReduction_factor h δ,
      show s (q γ) = sJ γ from baseOrderUnitReduction_factor (R := R) h γ]
    have h' := finitePlaceCompactOrderNorm_allFiniteReductions hw he hg J (orderTwistClass F hF δ)
    rw [hγ] at h'
    exact h'.symm
  let p' := fun x : {x : Aˣ // r x = r (p δ)} => N (orderTwistClass Fq hFq x.val)
  let q' := fun y : {y : (M ⧸ I)ˣ // s y = s (q γ)} => ConjClasses.mk y.val
  have havg := realCountingMean_eq_of_rational p' q'
    (fun f₀ => finitePlaceOrderNorm_fibreMean h hw he hg (r (p δ)) (s (q γ)) hcoarse f₀) f
  have hPull (z : U) :
      ConjClasses.map q (finitePlaceCompactOrderNorm hw he hg (orderTwistClass F hF z)) =
        N (orderTwistClass Fq hFq (p z)) := by
    exact finitePlaceCompactOrderNorm_allFiniteReductions hw he hg I (orderTwistClass F hF z)
  calc
    (∫ z : (r.comp p).ker,
      f (ConjClasses.map q (finitePlaceCompactOrderNorm hw he hg
        (orderTwistClass F hF (δ * z.val)))) ∂μ) =
        (∫ z : (r.comp p).ker, f (N (orderTwistClass Fq hFq (p (δ * z.val)))) ∂μ) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => congrArg f (hPull (δ * z.val)))
    _ = realCountingMean (fun x => f (p' x)) :=
      integral_coarseKernel_coset_eq_countingMean p r hp hpm μ δ
        (fun x => f (N (orderTwistClass Fq hFq x)))
    _ = realCountingMean (fun y => f (q' y)) := havg
    _ = _ := (integral_coarseKernel_coset_eq_countingMean q s hq hqm ν γ
      (fun y => f (ConjClasses.mk y))).symm

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Order

end ActualCompactKernelIntegral
