/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionSplit
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The new simple root preserves normalized Haar on the old inversion factor

For the actual transvection at a fixed field parameter, a diagonal conjugates
it into the hyperspecial group. Thus its action fixes the intersection of the
transported old inversion subgroup with a conjugate of the hyperspecial. This
compact open set determines the Haar scalar of the action.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix MeasureTheory MeasureTheory.Measure Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal

noncomputable section

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
variable {n : ℕ} {i j : Fin n} (h : IsSimpleRoot i j)
variable (w : Equiv.Perm (Fin n)) (ha : w.symm i < w.symm j)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Hv" => inversionUnipotent Fv w
local notation "s" => Equiv.swap i j
local notation "I" => inversionSimpleEmbedding h w ha
local notation "N" => inversionSimpleSection h w ha

private theorem root_moved_to_integral (x : Fv) :
    ∃ D : Gv, D⁻¹ * (N (Multiplicative.ofAdd x)).val * D ∈ Kv := by
  by_cases hx : x = 0
  · subst x
    refine ⟨1,?_⟩
    change (1 : Gv)⁻¹ * (N 1).val * 1 ∈ Kv
    rw [map_one]
    simp
  · let a := fun k : Fin n => if k = i then Units.mk0 x hx else (1 : Fvˣ)
    let D : Gv := Gn.diag a
    have hD : D⁻¹ * (N (Multiplicative.ofAdd x)).val * D =
        GeneralLinearGroup.transvection i j h.lt.ne (1 : Fv) := by
      apply Units.ext
      change (Matrix.diagonal (fun k => (↑((a k)⁻¹) : Fv)) * Matrix.transvection i j x) *
        Matrix.diagonal (fun k => (a k : Fv)) = Matrix.transvection i j 1
      ext k l
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hk : k = l
      · subst l
        have hn : ¬ (i = k ∧ j = k) := fun he => h.lt.ne (he.1.trans he.2.symm)
        simp [Matrix.transvection,hn]
      · by_cases he : i = k ∧ j = l
        · rcases he with ⟨he₁,he₂⟩
          subst k
          subst l
          simp [Matrix.transvection,Matrix.one_apply_ne h.lt.ne,
            a,h.lt.ne',hx]
        · simp [Matrix.transvection,Matrix.one_apply_ne hk,he]
    exact ⟨D,hD ▸ transvection_mem_integralSubgroup (Place.fin v).subring h.lt.ne
      (Place.fin v).subring.one_mem⟩

theorem inversionSimpleAction_preservesHaar (x : Fv) :
    MeasurePreserving (inversionSimpleActionHomeomorph h w ha x)
      (inversionUnipotentHaar v w) (inversionUnipotentHaar v w) := by
  let θ := inversionSimpleActionHomeomorph h w ha x
  let μ := inversionUnipotentHaar v w
  change MeasurePreserving θ μ μ
  let a := (N (Multiplicative.ofAdd x)).val
  obtain ⟨D,hD⟩ := root_moved_to_integral v h w ha x
  let P := Gn.perm Fv s
  let T := D⁻¹ * P
  let e : Gv ≃ₜ Gv := (Homeomorph.mulLeft T).trans (Homeomorph.mulRight T⁻¹)
  let g : Hv → Gv := fun u => e u.val
  let S : Set Hv := g ⁻¹' (Kv : Set Gv)
  have hclosed : IsClosedEmbedding g :=
    e.isClosedEmbedding.comp (inversionUnipotent_subtype_isClosedEmbedding v w)
  have hopen : IsOpen S := (finitePlaceIntegralSubgroup_isOpen n v).preimage hclosed.continuous
  have hcomp : IsCompact S :=
    hclosed.isCompact_preimage (finitePlaceIntegralSubgroup_isCompact n v)
  have hS : (1 : Hv) ∈ S := by
    change T * (1 : Gv) * T⁻¹ ∈ Kv
    simp
  have hg (u : Hv) : g u = D⁻¹ * (I u).val * D := by
    change T * u.val * T⁻¹ = D⁻¹ * (P * u.val * P⁻¹) * D
    dsimp [T]
    group
  let r := D⁻¹ * a * D
  have hr : r ∈ Kv := hD
  have hex (u : Hv) : g (θ u) = r * g u * r⁻¹ := by
    rw [hg,hg]
    have hθ := congrArg Subtype.val (inversionSimpleEmbedding_action h w ha x u)
    change (I (θ u)).val = a * (I u).val * a⁻¹ at hθ
    rw [hθ]
    dsimp [r]
    group
  have hpre : θ ⁻¹' S = S := by
    ext u
    change g (θ u) ∈ Kv ↔ g u ∈ Kv
    rw [hex]
    constructor
    · intro hm
      have he := (finitePlaceIntegralSubgroup n v).mul_mem
        ((finitePlaceIntegralSubgroup n v).mul_mem ((finitePlaceIntegralSubgroup n v).inv_mem hr) hm) hr
      simpa [mul_assoc] using he
    · intro hm
      exact (finitePlaceIntegralSubgroup n v).mul_mem
        ((finitePlaceIntegralSubgroup n v).mul_mem hr hm)
        ((finitePlaceIntegralSubgroup n v).inv_mem hr)
  have hμpos : μ S ≠ 0 := (measure_pos_of_nonempty_interior μ (by
    rw [hopen.interior_eq]
    exact ⟨1,hS⟩)).ne'
  have hμtop : μ S ≠ ∞ := hcomp.measure_ne_top
  have hθm : Measurable (θ : Hv → Hv) := θ.continuous_toFun.measurable
  have me : μ.map θ S = μ S := by
    rw [Measure.map_apply hθm hopen.measurableSet,hpre]
  refine ⟨hθm,?_⟩
  have he := measure_eq_div_smul (μ.map θ) μ hμpos hμtop
  rwa [me, ENNReal.div_self hμpos hμtop, one_smul] at he

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
