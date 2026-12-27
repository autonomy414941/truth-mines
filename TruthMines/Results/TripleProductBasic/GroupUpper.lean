/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GroupLevels

/-!
# The four additive coordinates of the unipotent quotient

These and the three first roots are additive under multiplication
in the full upper group.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

variable {v}

@[expose] public def short (h : ShortUppers v) : Triple v := fun i => (h i).val.val 0 1
@[expose] public def start (u : Uppers v) : LocalField v := ∑ i, (u i).val.val 0 1
@[expose] public def free (u : Uppers v) (h : ShortUppers v) : Free v :=
  (lastRoot u - short h,∑ i, short h i)

public lemma upper_mul (u u' : Uppers v) (h h' : ShortUppers v) :
    upper v (u*u') (h*h') = upper v u h * upper v u' h' := by
  apply Prod.ext rfl
  exact Prod.ext rfl (one_mul _).symm

public lemma short_entry (u : Short v) {i j : Fin 2} (hle : j ≤ i) :
    u.val.val i j = if i = j then 1 else 0 := by
  rw [(Gn.mem_N u.val).mp u.property hle,Matrix.one_apply]

public lemma short_mul (h h' : ShortUppers v) (i : B) :
    short (h*h') i = short h i + short h' i := by
  change ((h i).val.val * (h' i).val.val) 0 1 = _
  rw [Matrix.mul_apply,Fin.sum_univ_two,short_entry (h i) (le_refl 0),
    short_entry (h' i) (le_refl 1)]
  simp [short,add_comm]

public lemma start_mul (u u' : Uppers v) : start (u*u') = start u + start u' := by
  simp only [start,Pi.mul_apply,Upper.first,sum_add_distrib]

public lemma free_mul (u u' : Uppers v) (h h' : ShortUppers v) :
    free (u*u') (h*h') = free u h + free u' h' := by
  apply Prod.ext
  · funext i
    simp only [free,Prod.fst_add,Pi.add_apply,Pi.sub_apply,lastRoot,Pi.mul_apply,Upper.second,
      short_mul]
    abel
  · simp only [free,Prod.snd_add,short_mul,sum_add_distrib]

public lemma short_det (u : Short v) : Gn.det u.val = 1 := by
  apply Units.ext
  change u.val.val.det = 1
  rw [Matrix.det_fin_two,short_entry u (le_refl 0),short_entry u (le_refl 1),
    short_entry u (by decide : (0 : Fin 2) ≤ 1)]
  simp

public lemma order_upper (u : Uppers v) (h : ShortUppers v) :
    order v (upper v u h) = 0 := by
  simp only [order,upper,short_det,FinPlace.ord_one,sum_const_zero]

public lemma grade_upper (u : Uppers v) (h : ShortUppers v) :
    grade v (upper v u h) = 0 := by
  rw [grade,order_upper]
  change (0 : ℤ) - 2 * 0 = 0
  ring

@[expose] public def unip (z : LocalField v) : Short v := by
  refine ⟨line v z,?_⟩
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact (Whittaker.Genericity.upperUnipotentRoot (by decide : (0 : Fin 2) < 1) z).property

public lemma unip_entry (z : LocalField v) : (unip z).val.val 0 1 = z := by
  change Matrix.transvection (0 : Fin 2) 1 z 0 1 = z
  simp [Matrix.transvection]

public lemma input_exists (z : Free v) : ∃ u h,
    input v z = upper v u h ∧ start u = 0 ∧ free u h = z := by
  let s : Triple v := Pi.single 0 z.2
  let u : Uppers v := fun i => Upper.translate (z.1 i + s i)
  let h : ShortUppers v := fun i => unip (s i)
  refine ⟨u,h,rfl,?_,?_⟩
  · simp [start,u,Upper.translate_first]
  · have hf : short h = s := funext fun i => unip_entry _
    have hl : lastRoot u = z.1 + s := funext fun i => Upper.translate_second _
    simp [free,hf,hl,s]

end Fourier

end TruthMines.Results.TripleProductBasic
