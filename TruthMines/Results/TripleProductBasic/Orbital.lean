/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Profile
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Evaluation of the Fourier integral of a profile
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory
open scoped Classical

/-!
## Integrating out the last tensor coordinate

Only the ray terms retain a phase in the off-diagonal entries of
the bottom two rows.
-/

section

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)

namespace Raw

variable (r : Raw) (A : Weights) (p : ℤ) (z : Angular v) (w : Angles v)

@[expose] public def residual (y : Triple v) : ℂ :=
  if r.early then if p = r.level then 1 else 0
  else if 0 ≤ p then phase v χ (∑ i, (entry v p z * fiber v r.point w i) * y i) else 0

@[expose] public def last (y : Triple v) : ℂ :=
  ∫ d, r.profile v A w y d * oscillator v χ r.point p z w y d ∂unitAdditiveHaar v

public lemma last_int (y : Triple v) :
    Integrable (fun d => r.profile v A w y d * oscillator v χ r.point p z w y d)
      (unitAdditiveHaar v) := by
  by_cases hy : y ∈ box v r.J
  · simp only [profile,ite_eq_left hy,mul_assoc]
    apply Integrable.const_mul
    by_cases he : r.early
    · simp only [shapeFunction,ite_eq_left he]
      exact band_int v χ _ _ _
    · simp only [shapeFunction,ite_eq_right he,oscillator,joint,mul_add,AddChar.map_add_eq_mul,
        ← mul_assoc]
      exact (disk_int v χ _ _).mul_const _
  · simp [profile,hy]

private lemma integrate_shape (y : Triple v) :
    (∫ d, r.shapeFunction v w y d * oscillator v χ r.point p z w y d
      ∂unitAdditiveHaar v) = r.residual v χ p z w y := by
  by_cases he : r.early
  · simp only [shapeFunction,ite_eq_left he,oscillator,joint,band_fourier,residual]
  · simp only [shapeFunction,ite_eq_right he,oscillator,joint,mul_add,AddChar.map_add_eq_mul,
      ← mul_assoc,integral_mul_const,disk_fourier,zpow_zero,residual,Finset.mul_sum]
    split <;> simp [mul_assoc]

public lemma last_eq :
    r.last v χ A p z w =
      fun y => r.amplitude v A * (box v r.J).indicator (r.residual v χ p z w) y := by
  funext y
  by_cases hy : y ∈ box v r.J
  · simp only [last,profile,ite_eq_left hy,mul_assoc,integral_const_mul,integrate_shape,
      Set.indicator_of_mem hy]
  · simp [last,profile,hy]

public lemma rows_int :
    Integrable (r.last v χ A p z w) (tensorHaar v) := by
  rw [last_eq]
  apply Integrable.const_mul
  rw [integrable_indicator_iff (box_measurable v _)]
  have hc : IsCompact (box v r.J) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  unfold tensorHaar
  apply ContinuousOn.integrableOn_compact hc
  apply Continuous.continuousOn
  unfold residual
  split_ifs <;> first
    | exact continuous_const
    | apply (phase_continuous v χ).comp
      exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_apply _))

end Raw

end

/-!
## The three remaining additive integrations

On a ray the Fourier cutoffs implement exactly the three lower
bounds on the degree. On a single level we just get the volume.
-/

section

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)

public lemma phase_sum (a : Triple v) (s : Finset B) :
    phase v χ (∑ i ∈ s, a i) = ∏ i ∈ s, phase v χ (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih]

public lemma box_transform (J : Orders) (ξ : Triple v) :
    (∫ y in box v J, phase v χ (∑ i, ξ i * y i) ∂tensorHaar v) =
      if ∀ i, ‖ξ i‖ * v.step ^ J i ≤ 1 then ∏ i, q v ^ J i else 0 := by
  rw [tensorHaar,box,Measure.restrict_pi_pi]
  simp_rw [phase_sum]
  rw [integral_fintype_prod_eq_prod (fun i t => phase v χ (ξ i*t))]
  simp only [ball_transform,zpow_natCast]
  split
  next h => simp only [ite_eq_left (h _)]
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

private lemma box_volume (J : Orders) :
    (∫ _ in box v J, (1 : ℂ) ∂tensorHaar v) = ∏ i, q v ^ J i := by
  obtain ⟨a⟩ := scale_exists v
  have h := box_transform v a J 0
  simp only [Pi.zero_apply,norm_zero,zero_mul,Finset.sum_const_zero,AddChar.map_zero_eq_one,
    zero_le_one,implies_true,ite_true] at h
  exact h

public lemma ray_cutoff (x : Base) (w : Angles v) (p : ℤ) (z : Angular v) (J : Orders) :
    (∀ i, ‖entry v p z * fiber v x w i‖ * v.step ^ J i ≤ 1) ↔
      ∀ i, (J i : ℤ) ≤ p + x.κ i := by
  apply forall_congr'
  intro i
  rw [norm_mul,norm_entry,norm_fiber,← zpow_natCast,← zpow_add₀ v.step_pos.ne',
    ← zpow_add₀ v.step_pos.ne',← zpow_zero v.step,step_cmp]
  omega

namespace Raw

variable (r : Raw) (A : Weights) (p : ℤ) (z : Angular v) (w : Angles v)

private lemma integrate_residual :
    (∫ y in box v r.J, r.residual v χ p z w y ∂tensorHaar v) =
      if r.emits p then ∏ i, q v ^ r.J i else 0 := by
  by_cases he : r.early
  · simp only [residual,emits,ite_eq_left he,level]
    by_cases hp : p = (r.1.n : ℤ) - r.shift
    · subst p
      simp only [ite_true,box_volume]
    · have hn : p ≠ r.level := hp
      rw [setIntegral_const,ite_eq_right hp]
      change _ • (if p = r.level then (1 : ℂ) else 0) = _
      rw [ite_eq_right hn,smul_zero]
  · simp only [residual,emits,ite_eq_right he,guard]
    by_cases hp : 0 ≤ p
    · simp only [hp,ite_true,box_transform,ray_cutoff,true_and]
    · simp only [hp,ite_false,false_and,integral_zero]

@[expose] public def outputValue (A : Weights) (p : ℤ) : ℂ :=
  if r.emits p then r.amplitude v A * ∏ i, q v ^ r.J i else 0

public lemma rows_value :
    (∫ y, r.last v χ A p z w y ∂tensorHaar v) = r.outputValue v A p := by
  rw [last_eq,integral_const_mul,integral_indicator (box_measurable v _),integrate_residual,
    outputValue]
  split <;> simp

end Raw

end

/-!
## Local finiteness with a polynomial bound

At fixed integral orders each table entry is at most the total
order of the column and tensor variables.
-/

section

open Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

public lemma entry_limit {r : Raw} (h : r.anchor) (a : Letter) :
    r.1 a ≤ r.point.mass := by
  have hm := r.mass h.1
  rcases a with c | (⟨i,b⟩ | ⟨i,b⟩)
  · exact le_trans (single_le_sum_of_canonicallyOrdered (f := r.1.tri) (mem_univ c))
      (r.anchor_bound h)
  · have hs : r.1.single i b ≤ r.1.k i :=
      single_le_sum_of_canonicallyOrdered (f := r.1.single i) (mem_univ b)
    exact (hs.trans (le_size r.1.k i)).trans (by omega)
  · have hs : r.1.pair i b ≤ r.1.l i :=
      single_le_sum_of_canonicallyOrdered (f := r.1.pair i) (mem_univ b)
    exact (hs.trans (le_size r.1.l i)).trans (by omega)

variable (x : Base)

private def encode (a : {a : Atom // a.val.point = x}) :
    (Letter → Fin (x.mass + 1)) × Weyl :=
  (fun b => ⟨a.val.val.1 b,Nat.lt_succ_of_le
      ((entry_limit a.val.property b).trans_eq (congrArg Base.mass a.property))⟩,
    a.val.val.2)

private lemma encode_injective : Function.Injective (encode x) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact congrArg (fun z => (z.1 i).val) h
  · have hs := congrArg Prod.snd h
    exact hs

public lemma finite_fiber : {a : Atom | a.val.point = x}.Finite :=
  Set.finite_coe_iff.mp (Finite.of_injective _ (encode_injective x))

@[expose] public def pool := (finite_fiber x).toFinset

public lemma mem_pool (a : Atom) : a ∈ pool x ↔ a.val.point = x :=
  Set.Finite.mem_toFinset _

public lemma pool_card : (pool x).card ≤ 216 * (1 + x.mass) ^ 45 := by
  let f : ↥(pool x) → {a : Atom // a.val.point = x} :=
    fun a => ⟨a.val,(mem_pool x a.val).mp a.property⟩
  have hi : Function.Injective f := by
    intro a b h
    have hs := congrArg Subtype.val h
    exact Subtype.ext hs
  have hh := Fintype.card_le_of_injective _ ((encode_injective x).comp hi)
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hh
  have hc : Fintype.card Letter = 45 := by
    simp [Letter,Cell,B]
  have hw : Fintype.card Weyl = 216 := by
    simp [Weyl,B,Fintype.card_perm,Nat.factorial]
  rwa [hc,hw,mul_comm,add_comm x.mass] at hh

@[expose] public def basic (A : Weights) : Section v :=
  fun t w y d => ∑ a ∈ pool t, a.val.profile v A w y d

end

/-!
## The oscillatory integral of the locally finite sum

At fixed orders the same finite set suffices at every point.
Both angular integrations now have constant integrands.
-/

section

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K) (χ : Scale v)

variable (A : Weights) (x : Base) (p : ℤ)

private lemma last_sum (z : Angular v) (w : Angles v) (y : Triple v) :
    (∫ d, basic v A x w y d * oscillator v χ x p z w y d ∂unitAdditiveHaar v) =
      ∑ a ∈ pool x, a.val.last v χ A p z w y := by
  simp only [basic,Finset.sum_mul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [← (mem_pool x a).mp ha]
    rfl
  · intro a ha
    rw [← (mem_pool x a).mp ha]
    exact a.val.last_int v χ A p z w y

private lemma rows_sum (z : Angular v) (w : Angles v) :
    (∫ y, ∫ d, basic v A x w y d * oscillator v χ x p z w y d
      ∂unitAdditiveHaar v ∂tensorHaar v) =
      ∑ a ∈ pool x, a.val.outputValue v A p := by
  simp_rw [last_sum]
  rw [integral_finsetSum _ (fun a _ => a.val.rows_int v χ A p z w)]
  simp_rw [Raw.rows_value]

public lemma angular_univ : angularHaar v Set.univ = 1 := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  rw [angularHaar,Measure.pi_univ]
  simp

public lemma orbital_basic : orbital v χ (basic v A) x p =
    ∑ a ∈ pool x, a.val.outputValue v A p := by
  simp only [orbital,rows_sum,integral_const,Measure.real,angular_univ,angle_univ,
    ENNReal.toReal_one,one_smul]

end

end TruthMines.Results.TripleProductBasic
