/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldChowLocalization

/-! # Codimension indexing on a pure-dimensional scheme
For a scheme locally of finite type over a field whose components all have
dimension d, the degree d−r cycles are precisely those supported in actual
Krull codimension r. No regularity or irreducibility is assumed.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Order TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}

private theorem dim_mono (δ : CycleDimensionFunction X) : Monotone δ.dim := by
  intro a b h
  by_cases hr : b ≤ a
  · exact le_of_eq (congrArg _ ((Scheme.le_iff_specializes.mp hr).antisymm
      (Scheme.le_iff_specializes.mp h)).eq)
  · exact (δ.strictMono (lt_of_le_not_ge h hr)).le

/-- Pure dimension expressed at the actual generic points of the irreducible
components. -/
def PureFieldDimension (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (d : ℕ) : Prop :=
  ∀ η : genericPoints X, (CycleDimensionFunction.ofField f).dim η = d

private theorem exists_generic_above (x : X) : ∃ η : genericPoints X, x ≤ η.val := by
  let c : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  exact ⟨genericPoints.ofComponent c,
    (genericPoints.isGenericPoint_ofComponent c).specializes mem_irreducibleComponent⟩

/-- Pointwise dimension formula: actual Krull codimension is the pure
dimension minus the residue transcendence degree. -/
theorem coheight_eq_complement_degree (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {d : ℕ} (hp : PureFieldDimension f d) (x : X) :
    coheight x = (Int.toNat ((d : ℤ) - (CycleDimensionFunction.ofField f).dim x) : ℕ) := by
  let δ := CycleDimensionFunction.ofField f
  let c := fun y : X => Int.toNat ((d : ℤ) - δ.dim y)
  have hub (y : X) : δ.dim y ≤ d := by
    obtain ⟨η,hη⟩ := exists_generic_above y
    exact (dim_mono δ hη).trans_eq (hp η)
  have hc (y : X) : (c y : ℤ) = (d : ℤ) - δ.dim y := Int.toNat_of_nonneg (by have := hub y; omega)
  have hcanti : StrictAnti c := by
    intro a b hab
    have h := δ.strictMono hab
    have ha := hc a
    have hb := hc b
    omega
  have hmono : StrictMono (fun y : X => (pointTranscendenceDegree f y).toNat) := by
    intro a b h
    exact Nat.cast_lt.mp (δ.strictMono h)
  have : WellFoundedLT X :=
    Subrelation.wf (fun h => hmono h) (measure (fun y : X => (pointTranscendenceDegree f y).toNat)).wf
  change coheight x = (c x : ℕ)
  generalize hn : c x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hu : coheight x ≤ (n : ℕ∞) := by
      apply coheight_le_coe_iff.mpr
      intro y hy
      have hcy : c y < n := hn ▸ hcanti hy
      rw [ih (c y) hcy y rfl]
      exact_mod_cast hcy
    refine le_antisymm hu ?_
    cases n with
    | zero => exact bot_le
    | succ n =>
      have hnm : ¬ IsMax x := by
        obtain ⟨η,hη⟩ := exists_generic_above x
        intro hm
        have hxη := ((Scheme.le_iff_specializes.mp (hm hη)).antisymm (Scheme.le_iff_specializes.mp hη)).eq
        have hd : δ.dim x = d := hxη ▸ hp η
        have hcx := hc x
        omega
      obtain ⟨y,hxy⟩ := exists_covBy_of_wellFoundedLT hnm
      have hy : c y = n := by
        have hstep := δ.step hxy
        have hcx := hc x
        have hcy := hc y
        omega
      have H := coheight_add_one_le hxy.lt
      rw [ih n (Nat.lt_succ_self _) y hy] at H
      exact_mod_cast H

/-- Geometric support characterization for codimension-r cycles. -/
theorem mem_degreeCycles_iff_codimension (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    {d : ℕ} (hp : PureFieldDimension f d) (r : ℕ) (a : AlgebraicCycle X ℤ) :
    a ∈ degreeCycles (.ofField f) ((d : ℤ) - r) ↔
      ∀ x, a x ≠ 0 → coheight x = r := by
  rw [mem_degreeCycles]
  constructor <;> intro h x hx
  · rw [coheight_eq_complement_degree f hp, h x hx]
    simp
  · obtain ⟨η,hη⟩ := exists_generic_above x
    have hub := (dim_mono (.ofField f) hη).trans_eq (hp η)
    have hc := h x hx
    rw [coheight_eq_complement_degree f hp] at hc
    have hc' : ((d : ℤ) - (CycleDimensionFunction.ofField f).dim x).toNat = r := by exact_mod_cast hc
    omega

/-- The dimension of an integral scheme, measured by the transcendence degree of its generic residue field. -/
abbrev genericFieldDimension {T : Scheme.{u}} [IsIntegral T] (t : T ⟶ Spec (.of K)) :=
  (pointTranscendenceDegree t (genericPoint T)).toNat


theorem CycleDimensionFunction.dim_lt_generic [IsIntegral X] (δ : CycleDimensionFunction X) (x : X) (hx : x ≠ genericPoint X) :
    δ.dim x < δ.dim (genericPoint X) := by
  have h : x ≤ genericPoint X := Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x))
  apply δ.strictMono (lt_of_le_not_ge h ?_)
  intro hh
  exact hx ((Scheme.le_iff_specializes.mp hh).antisymm (Scheme.le_iff_specializes.mp h)).eq

variable (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [_root_.AlgebraicGeometry.IsNoetherian X] [IsIntegral X]

/-- The principal cycle of a rational function on an integral scheme lies
in degree one below its actual generic dimension. -/
theorem principal_mem_top_sub_one (q : X.functionField) :
    principalCycle q ∈ degreeCycles (.ofField f) ((genericFieldDimension f : ℤ)-1) := by
  intro x hx
  have h := dimension_order_support (.ofField f) q (show X.ord q x ≠ 0 from hx)
  change (genericFieldDimension f : ℤ) = _ + 1 at h
  exact eq_sub_of_add_eq h.symm


end TruthMines.Core.AlgebraicGeometry.EtaleMotives
