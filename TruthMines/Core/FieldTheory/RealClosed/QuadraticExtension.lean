/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RealClosed.QuadraticClosure
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Quadratic extensions of real closed fields are quadratically closed

The nontrivial quadratic conjugation identifies every element with
a + i b for a,b in the real closed base. The usual complex square-root
calculation uses only the fact that sums of squares are squares, not
completeness or an Archimedean assumption.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K : Type u) [Field K] [IsRealClosed K]

/-- The algebraic equations for the square root of a complex pair
over an arbitrary real closed field always admit a solution. -/
theorem exists_square_pair (a b : K) :
    ∃ u v : K, u^2-v^2 = a ∧ 2*u*v = b := by
  by_cases hb : b = 0
  · subst b
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨u,hu⟩ | ⟨v,hv⟩
    · exact ⟨u,0,by simp [pow_two,hu],by simp⟩
    · exact ⟨0,v,by simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub,pow_two]; linear_combination hv,
        by simp⟩
  · have hsums : IsSumSq (a^2+b^2) := by
      simpa only [pow_two] using (IsSumSq.mul_self a).add (IsSumSq.mul_self b)
    obtain ⟨s,hs⟩ := (isSquare_iff_isSumSq K _).2 hsums
    have hs2 : s^2 = a^2+b^2 := by simpa [pow_two] using hs.symm
    rcases IsRealClosed.isSquare_or_isSquare_neg ((a+s)/2) with ⟨u,hu⟩ | ⟨v,hv⟩
    · have hu2 : 2*u^2 = a+s := by rw [pow_two,← hu]; field_simp
      have hu0 : u ≠ 0 := by
        intro h
        rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu2
        have hh : s = -a := by linear_combination -hu2
        exact pow_ne_zero 2 hb (by rw [hh,neg_pow,show (-1 : K)^2=1 by norm_num,one_mul] at hs2; linear_combination -hs2)
      let v := b/(2*u)
      have hs' : s = 2*u^2-a := by linear_combination -hu2
      have hrel : b^2 = (u^2-a)*(2*u)^2 := by
        rw [hs'] at hs2
        linear_combination -hs2
      have hv : v^2 = u^2-a := by
        dsimp [v]
        rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hu0))]
        exact hrel
      exact ⟨u,v,by rw [hv]; ring,by dsimp [v]; field_simp⟩
    · have hv2 : 2*v^2 = -(a+s) := by rw [pow_two,← hv]; field_simp
      have hv0 : v ≠ 0 := by
        intro h
        rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hv2
        have hh : s = -a := by linear_combination hv2
        have hbad : b^2 = 0 := by rw [hh] at hs2; linear_combination -hs2
        exact pow_ne_zero 2 hb hbad
      let u := b/(2*v)
      have hs' : s = -2*v^2-a := by linear_combination hv2
      have hrel : b^2 = (v^2+a)*(2*v)^2 := by
        rw [hs'] at hs2
        linear_combination -hs2
      have hu : u^2 = v^2+a := by
        dsimp [u]
        rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) hv0))]
        exact hrel
      exact ⟨u,v,by rw [hu]; ring,by dsimp [u]; field_simp⟩

variable (E : Type u) [Field E] [Algebra K E] [FiniteDimensional K E]

/-- A quadratic extension of a real closed field has conjugation and
an element i with i² = -1, with the usual coordinate decomposition. -/
theorem exists_quadratic_coordinates (hdeg : Module.finrank K E = 2) :
    ∃ (i : E) (σ : E ≃ₐ[K] E), i^2 = -1 ∧ σ i = -i ∧
      ∀ x : E, ∃ a b : K, x = algebraMap K E a+i*algebraMap K E b := by
  letI : Algebra.IsQuadraticExtension K E := ⟨hdeg⟩
  letI : IsGalois K E := inferInstance
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  obtain ⟨σ,hσ,htwo,hfix⟩ := exists_quadratic_conjugation K E hdeg
  have hσsq (a : E) : σ (σ a) = a := by
    have h := congrArg (fun f : E ≃ₐ[K] E => f a) htwo
    simpa [pow_two,AlgEquiv.mul_apply] using h
  have hex : ∃ y : E, σ y ≠ y := by
    by_contra! h
    exact hσ (AlgEquiv.ext h)
  obtain ⟨y,hy⟩ := hex
  let x := σ y-y
  have hx0 : x ≠ 0 := sub_ne_zero.mpr hy
  have hx : σ x = -x := by simp [x,map_sub,hσsq,neg_sub]
  have hxs : σ (x^2) = x^2 := by rw [map_pow,hx,neg_pow,show (-1:E)^2=1 by norm_num,one_mul]
  obtain ⟨d,hd⟩ := (hfix (x^2)).1 hxs
  rcases IsRealClosed.isSquare_or_isSquare_neg d with ⟨c,hc⟩ | ⟨c,hc⟩
  · have hsq : x^2 = (algebraMap K E c)^2 := by rw [← hd,hc,map_mul,pow_two]
    have hfixx : σ x = x := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hh | hh
      · rw [hh,σ.commutes]
      · rw [hh,map_neg,σ.commutes]
    exact False.elim ((mul_ne_zero (by norm_num : (2:E) ≠ 0) hx0) (by linear_combination hx-hfixx))
  · have hc0 : c ≠ 0 := by
      intro h
      have hd0 : d = 0 := by simp [h] at hc; exact hc
      exact pow_ne_zero 2 hx0 (by rw [← hd,hd0,map_zero])
    let i := x/algebraMap K E c
    have hi : i^2 = -1 := by
      have hn : d = -(c*c) := by linear_combination -hc
      dsimp [i]
      rw [div_pow,div_eq_iff (pow_ne_zero _ (by simpa using (algebraMap K E).injective.ne hc0)),
        ← hd,hn,map_neg,map_mul,pow_two]
      ring
    have hsi : σ i = -i := by dsimp [i]; rw [map_div₀,hx,σ.commutes,neg_div]
    have hi0 : i ≠ 0 := by intro h; simp [h] at hi
    refine ⟨i,σ,hi,hsi,fun z => ?_⟩
    let a' := (z+σ z)/2
    let b' := (z-σ z)/(2*i)
    have ha' : σ a' = a' := by
      simp [a',map_div₀,map_add,hσsq,add_comm,map_ofNat]
    have hb' : σ b' = b' := by
      dsimp [b']
      rw [map_div₀,map_sub,hσsq,map_mul,map_ofNat,hsi,mul_neg,div_neg,← neg_div,neg_sub]
    obtain ⟨a,ha⟩ := (hfix a').1 ha'
    obtain ⟨b,hb⟩ := (hfix b').1 hb'
    refine ⟨a,b,?_⟩
    rw [ha,hb]
    dsimp [a',b']
    field_simp
    ring

/-- Every element of any genuine quadratic extension of a real
closed field is a square. -/
theorem isSquare_of_quadraticExtension (hdeg : Module.finrank K E = 2) (x : E) :
    IsSquare x := by
  obtain ⟨i,_,hi,_,hcoord⟩ := exists_quadratic_coordinates K E hdeg
  obtain ⟨a,b,hx⟩ := hcoord x
  obtain ⟨u,v,hu,hv⟩ := exists_square_pair K a b
  refine ⟨algebraMap K E u+i*algebraMap K E v,?_⟩
  rw [hx,← show algebraMap K E (u^2-v^2) = algebraMap K E a from congrArg _ hu,
    ← show algebraMap K E (2*u*v) = algebraMap K E b from congrArg _ hv,
    map_sub,map_pow,map_mul,map_mul,map_ofNat,map_pow]
  linear_combination -(algebraMap K E v)^2 * hi

end TruthMines.Core.FieldTheory.RealClosed
