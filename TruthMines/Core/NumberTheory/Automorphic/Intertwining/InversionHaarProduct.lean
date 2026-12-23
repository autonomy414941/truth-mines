/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionHaarAction
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar

/-!
# Splitting the Haar integral at a simple Weyl step

In the multiplication chart the left translation action is a product of an
additive translation in the simple-coordinate field and a Haar-preserving
automorphism followed by a left translation in the smaller inversion subgroup.
The compact open integer set maps exactly to the product of the two integer sets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory MeasureTheory.Measure Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {n : ℕ} {i j : Fin n} (h : IsSimpleRoot i j)
variable (w : Equiv.Perm (Fin n)) (ha : w.symm i < w.symm j)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Ov" => Place.subring (Place.fin v)
local notation "s" => Equiv.swap i j
local notation "H₀" => inversionUnipotent Fv w
local notation "I" => inversionSimpleEmbedding h w ha
local notation "A" => inversionSimpleCoordinate h w
local notation "N" => inversionSimpleSection h w ha

private theorem inversionSimpleEmbedding_integral_iff (u : H₀) :
    (I u).val ∈ Kv ↔ u.val ∈ Kv := by
  let P := Gn.perm Fv s
  have hp : P ∈ Kv := perm_mem_finitePlaceIntegralSubgroup v s
  have hp' : P⁻¹ ∈ Kv := (finitePlaceIntegralSubgroup n v).inv_mem hp
  change P * u.val * P⁻¹ ∈ Kv ↔ _
  constructor
  · intro hu
    have he := (finitePlaceIntegralSubgroup n v).mul_mem
      ((finitePlaceIntegralSubgroup n v).mul_mem hp' hu) hp
    simpa [mul_assoc] using he
  · intro hu
    exact (finitePlaceIntegralSubgroup n v).mul_mem
      ((finitePlaceIntegralSubgroup n v).mul_mem hp hu) hp'

theorem inversionSimpleSplitHomeomorph_integral_iff (x : Fv) (u : H₀) :
    inversionSimpleSplitHomeomorph h w ha (x,u) ∈ inversionUnipotentIntegers v (s*w) ↔
      x ∈ Ov ∧ u ∈ inversionUnipotentIntegers v w := by
  let z := I u * N (Multiplicative.ofAdd x)
  change z.val ∈ Kv ↔ x ∈ Ov ∧ u.val ∈ Kv
  have hN (hx : x ∈ Ov) : (N (Multiplicative.ofAdd x)).val ∈ Kv :=
    transvection_mem_integralSubgroup Ov h.lt.ne hx
  constructor
  · intro hz
    have he : A z = Multiplicative.ofAdd x := by
      rw [show z = I u * N (Multiplicative.ofAdd x) by rfl,map_mul,
        inversionSimpleCoordinate_embedding,inversionSimpleCoordinate_section,one_mul]
    have hzEntry : z.val.val i j ∈ Ov := by
      change z.val ∈ integralSubgroup n Ov at hz
      rw [integralSubgroup_eq_matrix_units] at hz
      exact hz.1 i j
    have hx : x ∈ Ov := (show z.val.val i j = x from he) ▸ hzEntry
    have hu : z.val * ((N (Multiplicative.ofAdd x)).val)⁻¹ ∈ Kv :=
      (finitePlaceIntegralSubgroup n v).mul_mem hz
        ((finitePlaceIntegralSubgroup n v).inv_mem (hN hx))
    have hu' : (I u).val ∈ Kv := by simpa [z, mul_assoc] using hu
    exact ⟨hx,(inversionSimpleEmbedding_integral_iff v h w ha u).mp hu'⟩
  · rintro ⟨hx,hu⟩
    exact (finitePlaceIntegralSubgroup n v).mul_mem
      ((inversionSimpleEmbedding_integral_iff v h w ha u).mpr hu) (hN hx)

/-- The genuine normalized Haar is the product of the smaller Haar and the
simple additive Haar in the actual multiplication chart. -/
theorem inversionSimpleSplit_measurePreserving :
    MeasurePreserving (inversionSimpleSplitHomeomorph h w ha)
      ((unitAdditiveHaar v).prod (inversionUnipotentHaar v w))
      (inversionUnipotentHaar v (s*w)) := by
  let e := (inversionSimpleSplitHomeomorph (F := Fv) h w ha).toMeasurableEquiv
  let μ := unitAdditiveHaar v
  let ν := inversionUnipotentHaar v w
  let η := (μ.prod ν).map e
  have : SigmaFinite η := e.sigmaFinite_map
  have : IsMulLeftInvariant η := by
    constructor
    intro z
    obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective z
    let φ : Fv × H₀ → Fv × H₀ := fun p => (x+p.1, u * inversionSimpleAction h w ha x p.2)
    have hφ : MeasurePreserving φ (μ.prod ν) (μ.prod ν) :=
      (measurePreserving_add_left μ x).prod
        ((measurePreserving_mul_left ν u).comp (inversionSimpleAction_preservesHaar v h w ha x))
    have he : (e (x,u) * ·) ∘ e = e ∘ φ :=
      funext fun p => inversionSimpleSplitEquiv_mul h w ha x p.1 u p.2
    change Measure.map (e (x,u) * ·) ((μ.prod ν).map e) = _
    rw [Measure.map_map (measurable_const_mul _) e.measurable, he,
      ← Measure.map_map e.measurable hφ.measurable, hφ.map_eq]
  have hi : η (inversionUnipotentIntegers v (s*w)) = 1 := by
    have he : e ⁻¹' (inversionUnipotentIntegers v (s*w) : Set (inversionUnipotent Fv (s*w))) =
        (Ov : Set Fv) ×ˢ (inversionUnipotentIntegers v w : Set H₀) :=
      Set.ext fun p => inversionSimpleSplitHomeomorph_integral_iff v h w ha p.1 p.2
    rw [show η = (μ.prod ν).map e by rfl,
      Measure.map_apply e.measurable (inversionUnipotentIntegers_isOpen v (s*w)).measurableSet,
      he, Measure.prod_prod, unitAdditiveHaar_integers, inversionUnipotentHaar_integers, one_mul]
  exact ⟨e.measurable, ((haarMeasure_eq_iff (inversionUnipotentPositiveCompact v (s*w)) η).mpr hi).symm⟩

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
