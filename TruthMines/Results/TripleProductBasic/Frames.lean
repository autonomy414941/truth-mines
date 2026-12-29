/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Actions
public import TruthMines.Results.TripleProductBasic.Support

/-!
# The ambiguity of frames and the induced lift
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Change of representative in the spherical chart

The row translations disappear from the coupled argument. What
remains is a unit and an error in the smaller of the two balls.
-/

section

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open IsUltrametricDist

variable {x : Base} {w w' : Angles v} {y y' : Triple v} {d d' ε : LocalField v}
  {u s t : Triple v}

public lemma box_change (J : Orders) (hb : ∀ i, x.b i - x.a i ≤ J i)
    (hu : ∀ i, ‖u i‖ = 1) (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i +
      power v ((x.a i : ℤ) - x.b i) * t i) :
    y' ∈ box v J ↔ y ∈ box v J := by
  rw [mem_box,mem_box]
  apply forall_congr'
  intro i
  have ht' : ‖power v ((x.a i : ℤ) - x.b i) * t i‖ ≤ v.step ^ J i := by
    rw [norm_mul,norm_power]
    apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (ht i)).trans
    rw [← zpow_natCast,step_cmp]
    have := hb i
    omega
  have hs' : ‖-s i‖ ≤ v.step ^ J i := by
    rw [norm_neg]
    exact (hs i).trans (one_le_pow₀ v.one_lt_step.le)
  rw [hy,translate_bound v ht',sub_eq_add_neg,translate_bound v hs',norm_mul,norm_inv,hu,
    inv_one,one_mul]

private lemma disk_change {n : ℤ} (hε : ‖ε‖ = 1)
    {z z' a : LocalField v} (hz : z' = ε*z + a) (ha : ‖a‖ ≤ v.step ^ n) :
    disk v n z' = disk v n z := by
  simp only [disk_apply,hz,translate_bound v ha,norm_mul,hε,one_mul]

public lemma shift_final (x : Base) (w' : Angles v) (hs : ∀ i, ‖s i‖ ≤ 1) :
    ‖∑ i, fiber v x w' i * s i‖ ≤ 1 := by
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_fiber]
  exact (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (hs i)).trans
    (zpow_le_one_of_nonpos₀ v.one_lt_step.le (by omega))

public lemma change_joint (hu : ∀ i, ‖u i‖ = 1)
    (hw : ∀ i, fiber v x w' i = ε * u i * fiber v x w i)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i)
    (hd : d' = ε*d + ∑ i, fiber v x w' i * s i) :
    joint v x w' y' d' = ε * joint v x w y d +
      ∑ i, fiber v x w' i * power v ((x.a i : ℤ) - x.b i) * t i := by
  rw [joint,joint,hd,mul_add,Finset.mul_sum,add_assoc,add_assoc,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hn : u i ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [hy,hw]
  field_simp
  ring

public lemma shift_joint (w' : Angles v) {p : ℤ} (hp : x.dominant p)
    (ht : ∀ i, ‖t i‖ ≤ 1) :
    ‖∑ i, fiber v x w' i * power v ((x.a i : ℤ) - x.b i) * t i‖ ≤ v.step ^ p := by
  apply norm_sum_le_of_forall_le_of_nonneg (zpow_pos v.step_pos _).le
  intro i _
  rw [norm_mul,norm_mul,norm_fiber,norm_power,← zpow_add₀ v.step_pos.ne']
  apply (mul_le_of_le_one_right (zpow_pos v.step_pos _).le (ht i)).trans
  rw [step_cmp]
  have := hp i
  omega

private lemma change_band {p : ℤ} (hp : x.dominant p) (hε : ‖ε‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hw : ∀ i, fiber v x w' i = ε * u i * fiber v x w i)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i)
    (hd : d' = ε*d + ∑ i, fiber v x w' i * s i) :
    band v p (joint v x w' y' d') = band v p (joint v x w y d) := by
  have ha := shift_joint v w' hp ht
  have he := change_joint v hu hw hy hd
  rw [band,disk_change v hε he ha,
    disk_change v hε he (ha.trans ((step_cmp v p (p+1)).mpr (by omega)))]
  rfl

public lemma basic_spherical (A : Weights) : spherical v (basic v A) := by
  intro x w w' y y' d d' ε u s t hε h hd
  have hu := fun i => (h i).1
  have hs := fun i => (h i).2.1
  have ht := fun i => (h i).2.2.1
  have hw := fun i => (h i).2.2.2.1
  have hy := fun i => (h i).2.2.2.2
  apply Finset.sum_congr rfl
  intro a ha
  have he := (mem_pool x a).mp ha
  subst x
  have hb := box_change v a.val.J (fun i => (a.val.J_bounds i).1) hu hs ht hy
  simp only [Raw.profile,hb,Raw.shapeFunction]
  by_cases hi : a.val.early
  · have hp : a.val.point.dominant a.val.level := Raw.admissible_slice a.property.1 hi
    simp only [ite_eq_left hi,change_band v hp hε hu ht hw hy hd]
  · simp only [ite_eq_right hi,disk_change v hε hd (by rw [zpow_zero]; exact shift_final v _ _ hs)]

end

/-!
## Frames of an arbitrary triple of matrices

Both the integer orders and the necessary bounds on the simple
root translations follow from the actual Iwasawa decomposition.
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset

variable {v}

public abbrev Exponents := B → B → ℤ

@[expose] public def Base.read (T κ : Orders) (m : Exponents) : Base :=
  ⟨T,κ,fun i => (m i 1).toNat,fun i => (m i 2).toNat⟩

public lemma Base.read_diagonal (x : Base) : Base.read x.T x.κ x.diagonal = x := by
  have ha (i : B) : x.diagonal i 1 = x.a i := rfl
  have hb (i : B) : x.diagonal i 2 = x.b i := rfl
  simp only [read,ha,hb,Int.toNat_natCast]

@[expose] public def matrixTuple (u : Uppers v) (m : Exponents) (k : CompactFactors v) :
    Groups v := fun i => (u i).val * iwasawaDiagonal v (m i) * (k i).val

public lemma frame_exists (g : Groups v) :
    ∃ (u : Uppers v) (m : Exponents) (k : CompactFactors v), g = matrixTuple u m k := by
  choose u m k h using fun i => exists_unipotent_diagonal_hyperspecial v (g i)
  exact ⟨u,m,k,funext h⟩

public lemma frame_unique {u u' : Uppers v} {m m' : Exponents} {k k' : CompactFactors v}
    (he : matrixTuple u m k = matrixTuple u' m' k') : m = m' := by
  funext i
  exact iwasawa_exponent_unique v (u i) (u' i) _ _ (k i) (k' i) (congrFun he i)

variable {u u' : Uppers v} {x : Base} {k k' : CompactFactors v}

public lemma frame_charge (χ : Scale v) (hx : x.integral)
    (he : matrixTuple u x.diagonal k = matrixTuple u' x.diagonal k') :
    charge v χ x.T u = charge v χ x.T u' := by
  have hb : ‖∑ i, power v (x.T i) * ((u' i).val.val 0 1 - (u i).val.val 0 1)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    have h := root_ambiguity (u := u i) (w := u' i) (m := x.diagonal i)
      (k := k i) (k' := k' i) (congrFun he i) 0 1
    rw [Upper.first,Upper.first_inv,neg_add_eq_sub] at h
    rw [norm_mul,norm_power]
    apply (mul_le_mul_of_nonneg_left h (zpow_pos v.step_pos _).le).trans
    rw [← zpow_add₀ v.step_pos.ne']
    apply zpow_le_one_of_nonpos₀ v.one_lt_step.le
    change -(x.T i : ℤ) + (x.a i - -((x.a i : ℤ) + x.b i)) ≤ 0
    have := hx i
    omega
  have ht := phase_integral v χ hb
  simp only [mul_sub,sum_sub_distrib] at ht
  unfold charge
  conv_rhs => rw [← mul_one (phase v χ _),← ht,← AddChar.map_add_eq_mul]
  congr 1
  abel

public lemma frame_lower {f : Section v} (hs : spherical v f)
    (w : Angles v) (d : LocalField v)
    (he : matrixTuple u x.diagonal k = matrixTuple u' x.diagonal k') :
    f x w (lastRoot u) d = f x w (lastRoot u') d := by
  let t : Triple v := fun i => (lastRoot u i - lastRoot u' i) /
    power v ((x.a i : ℤ) - x.b i)
  apply hs x w w _ _ d d 1 1 0 t (norm_one)
  · intro i
    have h := root_ambiguity (u := u' i) (w := u i) (m := x.diagonal i)
      (k := k' i) (k' := k i) (congrFun he.symm i) 1 2
    rw [Upper.second,Upper.second_inv,neg_add_eq_sub] at h
    have hn : power v ((x.a i : ℤ) - x.b i) ≠ 0 := Units.ne_zero _
    refine ⟨norm_one,by simp,?_,by simp,?_⟩
    · dsimp only [t]
      rw [norm_div,div_le_one (norm_pos_iff.mpr hn),norm_power,neg_sub]
      exact h
    · simp only [t,Pi.one_apply,Pi.zero_apply,inv_one,one_mul,sub_zero,mul_div_cancel₀ _ hn]
      abel
  · simp

end

/-!
## Lifting the chart function to all GL₃ triples

The phase and lower row ambiguities have been checked separately.
Outside the admissible integer orders the extension is zero.
-/

section

open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open Finset

variable {v}

variable (χ : Scale v) (f : Section v)

@[expose] public def value (T κ : Orders) (w : Angles v) (d : LocalField v)
    (u : Uppers v) (m : Exponents) : ℂ :=
  if (Base.read T κ m).diagonal = m then
    charge v χ T u * f (Base.read T κ m) w (lastRoot u) d else 0

@[expose] public def Lifts (F : Bundle v) : Prop :=
  ∀ T κ w d u m k, F T κ w d (matrixTuple u m k) = value χ f T κ w d u m

private lemma unique_value (hf : supported v f) (hs : spherical v f)
    (T κ : Orders) (w : Angles v) (d : LocalField v)
    {u u' : Uppers v} {m m' : Exponents} {k k' : CompactFactors v}
    (he : matrixTuple u m k = matrixTuple u' m' k') :
    value χ f T κ w d u m = value χ f T κ w d u' m' := by
  have hm := frame_unique he
  subst m'
  unfold value
  split
  next hm =>
    rw [← hm] at he
    rw [frame_lower hs w d he]
    by_cases hn : f (Base.read T κ m) w (lastRoot u') d = 0
    · rw [hn,mul_zero,mul_zero]
    · have hi := (hf _ _ _ _ hn).1
      have hc : charge v χ T u = charge v χ T u' :=
        frame_charge (x := Base.read T κ m) χ hi he
      rw [hc]
  next => rfl

public lemma extend_section (hf : supported v f) (hs : spherical v f) :
    ∃ F, Lifts χ f F := by
  have hex (T κ : Orders) (w : Angles v) (d : LocalField v) (g : Groups v) :
      ∃ z : ℂ, ∀ u m k, g = matrixTuple u m k → z = value χ f T κ w d u m := by
    obtain ⟨u,m,k,h⟩ := frame_exists g
    exact ⟨_,fun _ _ _ he => unique_value χ f hf hs T κ w d (h.symm.trans he)⟩
  choose F hF using hex
  exact ⟨F,fun T κ w d u m k => hF _ _ _ _ _ u m k rfl⟩

namespace Lifts

variable {χ f} {F : Bundle v} (h : Lifts χ f F)
include h

public lemma at_point (x : Base) (w : Angles v) (d : LocalField v)
    (u : Uppers v) (k : CompactFactors v) :
    F x.T x.κ w d (matrixTuple u x.diagonal k) =
      charge v χ x.T u * f x w (lastRoot u) d := by
  rw [h,value,Base.read_diagonal,ite_eq_left rfl]

public lemma restrict : restriction v F = f := by
  funext x w y d
  let u : Uppers v := fun i => Upper.translate (y i)
  have hg : (fun i => shear v (y i) * iwasawaDiagonal v (x.diagonal i)) =
      matrixTuple u x.diagonal 1 := by
    funext i
    change _ = _ * (1 : FinitePlaceGL 3 v)
    rw [mul_one]
    rfl
  have hu : lastRoot u = y := funext fun i => Upper.translate_second _
  rw [restriction,hg,h.at_point,hu]
  simp [charge,u,Upper.translate_first]

end Lifts

end

end TruthMines.Results.TripleProductBasic
