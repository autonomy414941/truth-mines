/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RealClosed.Ordering
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A quadratic separable closure forces real closedness

The nonidentity conjugation of a quadratic separable closure must send
a square root of -1 to its negative. Its fixed field is semireal:
the product of conjugates of a square root of a + i b gives a square
root of a² + b² in the base. Every base element or its negative is a
square. Odd-degree polynomials have a base root since irreducible
polynomial degrees divide the quadratic algebraic closure degree.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsSepClosure K L]
    [FiniteDimensional K L]

omit [IsSepClosure K L] in
/-- The nontrivial conjugation in a quadratic Galois extension. -/
theorem exists_quadratic_conjugation [IsGalois K L] (hdeg : Module.finrank K L = 2) :
    ∃ σ : L ≃ₐ[K] L, σ ≠ 1 ∧ σ^2 = 1 ∧
      (∀ x : L, σ x = x ↔ ∃ a : K, algebraMap K L a = x) := by
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 :=
    (IsGalois.card_aut_eq_finrank K L).trans hdeg
  letI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_prime_card hcard
  obtain ⟨σ,hσ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (L ≃ₐ[K] L))
  have hgen (g : L ≃ₐ[K] L) : g ∈ Subgroup.zpowers σ := hσ.symm ▸ Subgroup.mem_top g
  have hord := orderOf_eq_card_of_forall_mem_zpowers hgen
  rw [hcard] at hord
  have hne : σ ≠ 1 := by
    intro h
    simp [h] at hord
  have htwo : σ^2 = 1 := hord ▸ pow_orderOf_eq_one σ
  refine ⟨σ,hne,htwo,fun x => ⟨?_,?_⟩⟩
  · intro hx
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).2
    intro g
    obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr (hgen g)
    induction n with
    | zero => rfl
    | succ n ih =>
      change (σ^(n+1)) x = x
      rw [pow_succ,AlgEquiv.mul_apply,hx]
      exact ih
  · rintro ⟨a,rfl⟩
    exact σ.commutes a

variable {K L}

/-- Conjugation sends a square root of -1 to its negative. In
particular such a root cannot lie in the base field. -/
theorem quadratic_conjugation_neg_i (σ : L ≃ₐ[K] L) (hσ : σ ≠ 1)
    (htwo : σ^2 = 1) (h2 : (2 : L) ≠ 0) (i : L) (hi : i^2 = -1) :
    σ i = -i := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  letI : NeZero (2 : L) := ⟨h2⟩
  have hσsq (a : L) : σ (σ a) = a := by
    have h := congrArg (fun f : L ≃ₐ[K] L => f a) htwo
    simpa [pow_two,AlgEquiv.mul_apply] using h
  have hi' : (σ i)^2 = i^2 := by rw [← map_pow,hi,map_neg,map_one]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hi' with he | he
  · exfalso
    have hex : ∃ a : L, σ a ≠ a := by
      by_contra! h
      exact hσ (AlgEquiv.ext h)
    obtain ⟨x,hx⟩ := hex
    let a := σ x-x
    have ha : a ≠ 0 := sub_ne_zero.mpr hx
    have hsa : σ a = -a := by
      simp [a,map_sub,hσsq,neg_sub]
    obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq a 2
    have hb0 : b ≠ 0 := by intro h; simp [h] at hb; exact ha hb.symm
    let c := σ b/b
    have hc : c^2 = i^2 := by
      rw [div_pow,← map_pow,hb,hsa,hi,neg_div,div_self ha]
    have hcs : σ c = c := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hc with h | h
      · rw [h,he]
      · rw [h,map_neg,he]
    have hcb : σ b = c*b := by dsimp [c]; field_simp
    have hbad : b = -b := by
      calc
        b = σ (σ b) := (hσsq b).symm
        _ = σ (c*b) := congrArg σ hcb
        _ = c*(c*b) := by rw [map_mul,hcs,hcb]
        _ = c*c*b := by ring
        _ = -b := by
          calc
            c*c*b = c^2*b := by ring
            _ = -b := by rw [hc,hi,neg_one_mul]
    have hc0 : (2 : L)*b = 0 := by linear_combination hbad
    exact (mul_ne_zero h2 hb0) hc0
  · exact he

/-- Every field having a degree-two separable closure in characteristic
different from two is real closed. -/
theorem isRealClosed_of_quadratic_sepClosure (hdeg : Module.finrank K L = 2)
    (h2 : (2 : L) ≠ 0) : IsRealClosed K := by
  letI : IsSepClosed L := IsSepClosure.sep_closed K
  letI : NeZero (2 : L) := ⟨h2⟩
  obtain ⟨σ,hσ,htwo,hfix⟩ := exists_quadratic_conjugation K L hdeg
  have hσsq (a : L) : σ (σ a) = a := by
    have h := congrArg (fun f : L ≃ₐ[K] L => f a) htwo
    simpa [pow_two,AlgEquiv.mul_apply] using h
  obtain ⟨i,hi⟩ := IsSepClosed.exists_pow_nat_eq (-1 : L) 2
  have hsi := quadratic_conjugation_neg_i σ hσ htwo h2 i hi
  have hi0 : i ≠ 0 := by intro h; simp [h] at hi
  have hnot : ¬ IsSquare (-1 : K) := by
    rintro ⟨a,ha⟩
    have hs : (algebraMap K L a)^2 = i^2 := by
      rw [← map_pow,hi,pow_two,← ha,map_neg,map_one]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with h | h
    · have hh := σ.commutes a
      rw [h,hsi] at hh
      exact (mul_ne_zero h2 hi0) (by linear_combination -hh)
    · have hh := σ.commutes a
      rw [h,map_neg,hsi,neg_neg] at hh
      exact (mul_ne_zero h2 hi0) (by linear_combination hh)
  have hsum (a b : K) : IsSquare (a*a+b*b) := by
    obtain ⟨z,hz⟩ := IsSepClosed.exists_pow_nat_eq
      (algebraMap K L a+i*algebraMap K L b) 2
    let t := z*σ z
    have hst : σ t = t := by simp [t,map_mul,hσsq,mul_comm]
    obtain ⟨c,hc⟩ := (hfix t).1 hst
    refine ⟨c,(algebraMap K L).injective ?_⟩
    rw [map_add,map_mul,map_mul,map_mul,hc]
    have hz' : (σ z)^2 = algebraMap K L a-i*algebraMap K L b := by
      rw [← map_pow,hz,map_add,map_mul,σ.commutes,σ.commutes,hsi,neg_mul,sub_eq_add_neg]
    have hnorm : t^2 = (algebraMap K L a)^2+(algebraMap K L b)^2 := by
      dsimp [t]
      rw [mul_pow,hz,hz']
      linear_combination -(algebraMap K L b)^2 * hi
    simpa [pow_two] using hnorm.symm
  have hsumSq (x : K) (hx : IsSumSq x) : IsSquare x := by
    induction hx with
    | zero => exact IsSquare.zero
    | sq_add a hs ih =>
      obtain ⟨b,rfl⟩ := ih
      exact hsum a b
  letI : IsSemireal K := IsSemireal.of_not_isSumSq_neg_one fun h => hnot (hsumSq _ h)
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  letI : IsAlgClosed L := inferInstance
  refine ⟨?_,?_⟩
  · intro a
    obtain ⟨b,hb⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K L a) 2
    have hsb : (σ b)^2 = b^2 := by rw [← map_pow,hb,σ.commutes]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsb with he | he
    · obtain ⟨c,hc⟩ := (hfix b).1 he
      left
      exact ⟨c,(algebraMap K L).injective (by rw [map_mul,hc,← pow_two,hb])⟩
    · have hbi : σ (b/i) = b/i := by rw [map_div₀,he,hsi,neg_div_neg_eq]
      obtain ⟨c,hc⟩ := (hfix (b/i)).1 hbi
      right
      refine ⟨c,(algebraMap K L).injective ?_⟩
      rw [map_neg,map_mul,hc,← pow_two,div_pow,hb,hi,div_neg,div_one]
  · intro f hf
    have hirr (g : K[X]) (hg : Irreducible g) (hodd : Odd g.natDegree) :
        ∃ x : K, g.IsRoot x := by
      have hs := IsAlgClosed.splits (g.map (algebraMap K L))
      have hdvd := hg.natDegree_dvd_finrank hs
      rw [hdeg] at hdvd
      have h1 : g.natDegree = 1 := by
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h | h
        · exact h
        · exfalso; exact (by decide : ¬ Odd 2) (h ▸ hodd)
      have hlinear := eq_X_add_C_of_natDegree_le_one (show g.natDegree ≤ 1 by simp [h1])
      -- A degree-one polynomial has the ordinary linear root.
      have hne : g.coeff 1 ≠ 0 := h1 ▸ g.leadingCoeff_ne_zero.mpr hg.ne_zero
      let x := -g.coeff 0 / g.coeff 1
      refine ⟨x,?_⟩
      change g.eval x = 0
      rw [hlinear]
      simp only [eval_add,eval_mul,eval_C,eval_X]
      dsimp [x]
      field_simp
      ring
    have hgoal (n : ℕ) (g : K[X]) (hn : g.natDegree = n)
        (hodd : Odd g.natDegree) : ∃ x : K, g.IsRoot x := by
      induction n using Nat.strong_induction_on generalizing g with
      | h n ih =>
        by_cases hg : Irreducible g
        · exact hirr g hg hodd
        · have hunit : ¬ IsUnit g := by
            intro hu
            have hz := natDegree_eq_zero_of_isUnit hu
            simp [hz] at hodd
          rw [irreducible_iff] at hg
          push Not at hg
          obtain ⟨a,b,hab,ha,hb⟩ := hg hunit
          have hne : g ≠ 0 := by intro h; simp [h] at hodd
          have ha0 : a ≠ 0 := by intro h; simp [hab,h] at hne
          have hb0 : b ≠ 0 := by intro h; simp [hab,h] at hne
          have hda : 0 < a.natDegree := by
            by_contra! h
            exact ha (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree ha0,Nat.eq_zero_of_le_zero h]; rfl))
          have hdb : 0 < b.natDegree := by
            by_contra! h
            exact hb (isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree hb0,Nat.eq_zero_of_le_zero h]; rfl))
          have hd : a.natDegree+b.natDegree = n := by
            rw [hab,natDegree_mul ha0 hb0] at hn
            exact hn
          have ho : Odd (a.natDegree+b.natDegree) := by simpa [hab,natDegree_mul ha0 hb0] using hodd
          rcases Nat.even_or_odd a.natDegree with h | h
          · have hbodd : Odd b.natDegree := Nat.not_even_iff_odd.mp (fun he => (Nat.not_odd_iff_even.2 h) ((Nat.odd_add.mp ho).2 he))
            obtain ⟨x,hx⟩ := ih b.natDegree (by omega) b rfl hbodd
            exact ⟨x,by rw [IsRoot.def] at hx ⊢; rw [hab,eval_mul,hx,mul_zero]⟩
          · obtain ⟨x,hx⟩ := ih a.natDegree (by omega) a rfl h
            exact ⟨x,by rw [IsRoot.def] at hx ⊢; rw [hab,eval_mul,hx,zero_mul]⟩
    exact hgoal f.natDegree f rfl hf

end TruthMines.Core.FieldTheory.RealClosed
