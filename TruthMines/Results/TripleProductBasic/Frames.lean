/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.DiagonalAction
public import TruthMines.Results.TripleProductBasic.Ambiguity

/-!
# Frames of an arbitrary triple of matrices

Both the integer orders and the necessary bounds on the simple
root translations follow from the actual Iwasawa decomposition.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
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

@[expose] public def lastRoot (u : Uppers v) : Triple v :=
  fun i => (u i).val.val 1 2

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

end TruthMines.Results.TripleProductBasic
