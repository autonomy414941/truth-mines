module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteCorestriction
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# First cohomology of the adjoint special linear representation

The trace-zero adjoint representation of `SL₂` over a finite field of
odd characteristic has zero first cohomology outside the exceptional
five-element field (Darmon–Diamond–Taylor, *Fermat's Last Theorem*,
Lemma 2.48). For fields of order greater than three this agrees with
Cline–Parshall–Scott, Table 4.5; Lemma 2.48 includes the three-element field.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.RepresentationTheory.FiniteAdjoint

open Matrix CategoryTheory groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open scoped Classical Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {k : Type u} [Field k]

abbrev SL2 (k : Type u) [Field k] := SpecialLinearGroup (Fin 2) k
abbrev sl2 (k : Type u) [Field k] :=
  (LieAlgebra.SpecialLinear.sl (Fin 2) k).toSubmodule

/-- Conjugation on the native trace-zero Lie subalgebra. -/
def adjointMap (g : SL2 k) : sl2 k →ₗ[k] sl2 k where
  toFun X := ⟨g.val * X.val * (g⁻¹).val, by
    change Matrix.trace (g.val * X.val * (g⁻¹).val) = 0
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show (g⁻¹).val * g.val = 1 from congrArg Subtype.val (inv_mul_cancel g), Matrix.one_mul]
    exact X.2⟩
  map_add' X Y := by
    apply Subtype.ext
    change g.val * (X.val + Y.val) * (g⁻¹).val = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' r X := by
    apply Subtype.ext
    change g.val * (r • X.val) * (g⁻¹).val = _
    rw [Matrix.mul_smul, Matrix.smul_mul] <;> rfl

/-- The actual adjoint representation. -/
def adjoint : SL2 k →* (sl2 k →ₗ[k] sl2 k) where
  toFun := adjointMap
  map_one' := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (1 : SL2 k).val * X.val * ((1 : SL2 k)⁻¹).val = X.val
    rw [inv_one, SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (g*h).val * X.val * ((g*h)⁻¹).val =
      g.val * (h.val * X.val * (h⁻¹).val) * (g⁻¹).val
    simp only [_root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

abbrev adjointRep (k : Type u) [Field k] : Rep k (SL2 k) := Rep.of adjoint

/-- The native upper transvection in rank two. -/
abbrev upper (t : k) : SL2 k :=
  SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) (by decide) t

theorem upper_val (t : k) : (upper t).val = !![(1:k),t;0,1] := by
  rw [SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, Matrix.single]

@[simp] theorem upper_zero : upper (0 : k) = 1 :=
  SpecialLinearGroup.transvection_coeff_zero _

theorem upper_add (s t : k) : upper (s+t) = upper s * upper t :=
  SpecialLinearGroup.transvection_add _ s t

def upperHom : Multiplicative k →* SL2 k where
  toFun t := upper t.toAdd
  map_one' := upper_zero
  map_mul' _ _ := upper_add _ _

theorem upperHom_injective : Function.Injective (upperHom (k := k)) := by
  intro x y h
  have hx := congrArg (fun z : SL2 k => z.val 0 1) h
  change (upper x.toAdd).val 0 1 = (upper y.toAdd).val 0 1 at hx
  rw [upper_val,upper_val] at hx
  exact hx

/-- The native rank-two diagonal construction on a unit. -/
abbrev diagonal (t : kˣ) : SL2 k := SpecialLinearGroup.diag2 (t : k) (Units.ne_zero t)

theorem diagonal_val (t : kˣ) :
    (diagonal t).val = !![(t:k),0;0,((t⁻¹ : kˣ):k)] := by
  simpa only [Units.val_inv_eq_inv_val] using SpecialLinearGroup.diag2_coe' (Units.ne_zero t)

def diagonalHom : kˣ →* SL2 k where
  toFun := diagonal
  map_one' := by
    apply Subtype.ext
    rw [diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_mul, diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem diagonal_upper_conjugation (a : kˣ) (t : k) :
    diagonal a * upper t = upper ((a:k)^2*t) * diagonal a := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, diagonal_val, upper_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero]

private theorem sl2_trace (X : sl2 k) : X.val 1 1 = -X.val 0 0 := by
  have hx : Matrix.trace X.val = 0 := X.property
  simp [Matrix.trace,Fin.sum_univ_two] at hx
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hx)

theorem adjoint_upper_apply (t : k) (X : sl2 k) :
    (adjoint (upper t) X).val =
      !![X.val 0 0+t*X.val 1 0,X.val 0 1-2*t*X.val 0 0-t^2*X.val 1 0;
        X.val 1 0,-X.val 0 0-t*X.val 1 0] := by
  change (upper t).val * X.val * ((upper t)⁻¹).val = _
  rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [upper_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,Fin.sum_univ_two, sl2_trace]
  all_goals ring

private theorem diagonal_adj (a : kˣ) (X : sl2 k) :
    (adjoint (diagonal a) X).val =
      !![X.val 0 0,(a:k)^2*X.val 0 1;
        ((a:k)⁻¹)^2*X.val 1 0,X.val 1 1] := by
  change (diagonal a).val * X.val * ((diagonal a)⁻¹).val = _
  rw [SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
  simp only [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul_apply, dotProduct,Fin.sum_univ_two,
      Units.val_inv_eq_inv_val]
  all_goals field_simp [Units.ne_zero]

section Finite
variable [Fintype k]

private theorem upper_index_nonzero : ((upperHom (k := k)).range.index : k) ≠ 0 := by
  let q := Fintype.card k
  have hq : 1 < q := Fintype.one_lt_card
  have hcard : Nat.card (SL2 k) = q*(q^2-1) := by
    rw [Matrix.card_SL_field, Fin.prod_univ_two]
    change ((q^2-q^0)*(q^2-q^1))/(q-1) = q*(q^2-1)
    have h : q^2-q = q*(q-1) := by rw [Nat.mul_sub, pow_two, mul_one]
    simp only [pow_zero,pow_one,h]
    rw [show (q^2-1)*(q*(q-1)) = q*(q^2-1)*(q-1) by ring,
      Nat.mul_div_cancel _ (by omega : 0 < q-1)]
  have hu : Nat.card (upperHom (k := k)).range = q := by
    rw [Nat.card_congr (MonoidHom.ofInjective upperHom_injective).symm.toEquiv]
    rw [Nat.card_congr (Multiplicative.ofAdd : k ≃ Multiplicative k).symm]
    exact Nat.card_eq_fintype_card
  have hindex := Subgroup.card_mul_index ((upperHom (k := k)).range)
  rw [hcard,hu] at hindex
  have hi : (upperHom (k := k)).range.index = q^2-1 := Nat.eq_of_mul_eq_mul_left (by omega) hindex
  rw [hi, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega : q ≠ 0))), Nat.cast_pow, Nat.cast_one,
    show (q:k)=0 from FiniteField.cast_card_eq_zero k, zero_pow (by decide), zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- A cocycle trivial on the upper subgroup represents zero in genuine
first cohomology; this uses the existing finite restriction-transfer identity. -/
theorem h1_eq_zero_of_upper_coboundary (z : cocycles₁ (adjointRep k)) (m : sl2 k)
    (hz : ∀ t : k, z (upper t) = adjoint (upper t) m - m) :
    H1π (adjointRep k) z = 0 := by
  let U := (upperHom (k := k)).range
  have hres : finiteSubgroupRestriction U (adjointRep k) 1 (H1π (adjointRep k) z) = 0 := by
    change groupCohomology.map U.subtype (𝟙 (Rep.res U.subtype (adjointRep k))) 1
      (H1π (adjointRep k) z) = 0
    rw [H1π_comp_map_apply]
    apply (H1π_eq_zero_iff _).mpr
    refine ⟨m, funext fun g => ?_⟩
    obtain ⟨t, ht⟩ := g.property
    change upper t.toAdd = g.val at ht
    change adjoint g.val m - m = z g.val
    rw [← ht,hz]
  have hn := index_nsmul_eq_zero_of_finiteRestriction U (adjointRep k) 1 _ hres
  have hscalar : (U.index : k) • H1π (adjointRep k) z = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hn
  exact (smul_eq_zero.mp hscalar).resolve_left upper_index_nonzero

/-- Vanishing outside the exceptional cardinality, for the genuine
trace-zero adjoint representation. -/
theorem adjointH1_eq_zero (hodd : (2:k) ≠ 0) (hfive : Fintype.card k ≠ 5)
    (x : H1 (adjointRep k)) : x = 0 := by
  refine H1_induction_on (C := fun x => x = 0) x ?_
  intro z
  let c : SL2 k → sl2 k := z
  let ρ := adjoint (k := k)
  have hc (g h : SL2 k) : c (g*h) = c g + ρ g (c h) := by
    change z (g*h) = z g + (adjointRep k).ρ g (z h)
    rw [(mem_cocycles₁_iff z).mp z.property, add_comm]
  have hc0 : c 1 = 0 := cocycles₁_map_one z
  let ν := (Fintype.card kˣ : k)
  have hν : ν ≠ 0 := by
    change (Fintype.card kˣ : k) ≠ 0
    rw [Fintype.card_units, Nat.cast_sub (by have := Fintype.one_lt_card (α := k); omega),
      Nat.cast_one, FiniteField.cast_card_eq_zero, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  let T := ∑ a : kˣ, c (diagonal a)
  let m₀ := (-ν⁻¹) • T
  have hT (a : kˣ) : c (diagonal a) = ρ (diagonal a) m₀ - m₀ := by
    have hs : (∑ b : kˣ, c (diagonal (a*b))) = T :=
      Equiv.sum_comp (Equiv.mulLeft a) (fun b : kˣ => c (diagonal b))
    have hs' : (∑ b : kˣ, c (diagonal a * diagonal b)) = T := by
      rw [← hs]
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg c ((diagonalHom (k := k)).map_mul a b).symm
    simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← map_sum] at hs'
    rw [← Nat.cast_smul_eq_nsmul k] at hs'
    change ν • c (diagonal a) + ρ (diagonal a) T = T at hs'
    have he : ν⁻¹ • (ν • c (diagonal a)) =
        ν⁻¹ • (T - ρ (diagonal a) T) :=
      congrArg (fun y : sl2 k => ν⁻¹ • y) (eq_sub_of_add_eq hs')
    rw [smul_smul, inv_mul_cancel₀ hν, one_smul, smul_sub] at he
    rw [he]
    simp [m₀,map_smul,neg_smul]
    abel
  let w : SL2 k → sl2 k := fun g => c g - (ρ g m₀ - m₀)
  have hw (g h : SL2 k) : w (g*h) = w g + ρ g (w h) := by
    dsimp [w]
    rw [hc,map_mul,Module.End.mul_apply,map_sub,map_sub]
    abel
  have hw0 : w 1 = 0 := by simp [w,hc0,ρ]
  have hwt (a : kˣ) : w (diagonal a) = 0 := by simp [w,hT a]
  let A := fun t : k => (w (upper t)).val 0 0
  let B := fun t : k => (w (upper t)).val 0 1
  let C := fun t : k => (w (upper t)).val 1 0
  have hu (s t : k) : w (upper (s+t)) = w (upper s) + ρ (upper s) (w (upper t)) := by
    rw [upper_add,hw]
  have ha (s t : k) : A (s+t) = A s + A t+s*C t := by
    have h := congrArg (fun z : sl2 k => z.val 0 0) (hu s t)
    change A (s+t) = A s + (ρ (upper s) (w (upper t))).val 0 0 at h
    rw [show ρ (upper s) = adjoint (upper s) from rfl, adjoint_upper_apply] at h
    simpa [A,C,add_assoc] using h
  have hb (s t : k) : B (s+t) = B s + B t-2*s*A t-s^2*C t := by
    have h := congrArg (fun z : sl2 k => z.val 0 1) (hu s t)
    change B (s+t) = B s + (ρ (upper s) (w (upper t))).val 0 1 at h
    rw [show ρ (upper s) = adjoint (upper s) from rfl, adjoint_upper_apply] at h
    change B (s+t)= B s + (B t-2*s*A t-s^2*C t) at h
    linear_combination h
  have hcov (a : kˣ) (t : k) :
      w (upper ((a:k)^2*t)) = ρ (diagonal a) (w (upper t)) := by
    have h := congrArg w (diagonal_upper_conjugation a t)
    rw [hw, hw, hwt, map_zero, zero_add, add_zero] at h
    exact h.symm
  have hcovA (a : kˣ) (t : k) : A ((a:k)^2*t) = A t := by
    have h := congrArg (fun z : sl2 k => z.val 0 0) (hcov a t)
    change A ((a:k)^2*t) = (adjoint (diagonal a) (w (upper t))).val 0 0 at h
    rwa [diagonal_adj] at h
  have hcovC (a : kˣ) (t : k) : C ((a:k)^2*t) = ((a:k)⁻¹)^2*C t := by
    have h := congrArg (fun z : sl2 k => z.val 1 0) (hcov a t)
    change C ((a:k)^2*t) = (adjoint (diagonal a) (w (upper t))).val 1 0 at h
    rwa [diagonal_adj] at h
  have hcovB (a : kˣ) (t : k) : B ((a:k)^2*t) = (a:k)^2*B t := by
    have h := congrArg (fun z : sl2 k => z.val 0 1) (hcov a t)
    change B ((a:k)^2*t) = (adjoint (diagonal a) (w (upper t))).val 0 1 at h
    rwa [diagonal_adj] at h
  have hC (t : k) : C t = t * C 1 := by
    have h := (ha 1 t).symm.trans (by rw [add_comm 1 t,ha])
    linear_combination h
  have hC0 : C 1 = 0 := by
    by_cases hq : Fintype.card k > 5
    · have hExist : ∃ a : kˣ, a^4 ≠ 1 := by
        by_contra! h
        have hd := (FiniteField.forall_pow_eq_one_iff (K := k) 4).mp h
        have hp := Nat.le_of_dvd (by decide : 0 < 4) hd
        omega
      obtain ⟨a,ha4⟩ := hExist
      have h := hcovC a 1
      rw [mul_one,hC] at h
      have hn : ((a:k)^4 - 1) * C 1 = 0 := by
        field_simp [Units.ne_zero] at h
        linear_combination h
      apply (mul_eq_zero.mp hn).resolve_left
      intro h0
      apply ha4
      apply Units.ext
      simpa using sub_eq_zero.mp h0
    · have hchar : (3:k)=0 := by
        obtain ⟨p, hp, n, hpn, hn⟩ := FiniteField.card' k
        have hq' : Fintype.card k = 3 := by
          have hsmall : 1 < Fintype.card k := Fintype.one_lt_card
          have hodd' : Odd (Fintype.card k) := by
            have hp2 : p ≠ 2 := by
              intro he
              subst p
              letI : CharP k 2 := hp
              exact hodd (CharP.cast_eq_zero k 2)
            rw [hn]
            exact (hpn.odd_of_ne_two hp2).pow
          obtain ⟨j,hj⟩ := hodd'
          omega
        simpa [hq'] using (FiniteField.cast_card_eq_zero (K := k))
      have h2 := hb 1 1
      have h3 := hb (1+1) 1
      have hA2 := ha 1 1
      have hB0 : B 0 = 0 := by simp [B,hw0]
      rw [show (1+1+1:k)=0 by linear_combination hchar, hB0] at h3
      rw [h2] at h3
      linear_combination -h3 + (-B 1 + 2*A 1 + 2*C 1)*hchar
  -- The two upper entries are treated using commutation, and the
  -- torus covariance forces the remaining additive coefficient to be linear.
  have hCz (t : k) : C t = 0 := by rw [hC,hC0,mul_zero]
  have hA (t : k) : A t = t*A 1 := by
    have h := (hb 1 t).symm.trans (by rw [add_comm 1 t,hb])
    simp only [hCz,mul_zero,sub_zero] at h
    apply (mul_left_cancel₀ hodd)
    linear_combination -h
  -- This final diagonal adjustment does not require a primitive element:
  -- use the identity x = ((x+1)/2)^2 - ((x-1)/2)^2.
  have hBad (s t : k) : B (s+t) = B s+B t-2*s*t*A 1 := by
    rw [hb,hCz,mul_zero,sub_zero,hA]
    ring
  let L := fun t : k => B t + t^2*A 1
  have hLadd (s t : k) : L (s+t) = L s+L t := by dsimp [L]; rw [hBad]; ring
  have hLzero : L 0 = 0 := by
    dsimp [L]
    rw [show B 0 = 0 by simp [B,hw0]]
    ring
  have hLscale (a : kˣ) (t : k) : L ((a:k)^2*t) = (a:k)^2*L t := by
    have h := hcovA a 1
    rw [mul_one,hA] at h
    dsimp [L]
    rw [hcovB]
    linear_combination ((a:k)^2*t^2)*h
  have hLsq (a : k) : L (a^2) = a^2*L 1 := by
    by_cases ha : a=0
    · simp [ha,hLzero]
    · simpa using hLscale (Units.mk0 a ha) 1
  have hLlin (t : k) : L t = t * L 1 := by
    let a := (t+1)/2
    let b := (t-1)/2
    have h : a^2-b^2=t := by dsimp [a,b]; field_simp [hodd]; ring
    have ht : L (a^2) = L t+L (b^2) := by rw [← hLadd, ← h, sub_add_cancel]
    rw [hLsq,hLsq] at ht
    linear_combination -ht + L 1 * h
  let v := -(L 1)/2
  let m : sl2 k := ⟨!![v,0;A 1,-v], by
    change Matrix.trace (!![v,0;A 1,-v] : Matrix (Fin 2) (Fin 2) k)=0
    simp [Matrix.trace,Fin.sum_univ_two]⟩
  apply h1_eq_zero_of_upper_coboundary z (m₀+m)
  intro t
  have ha' := hA t
  have hb' := hLlin t
  dsimp only [L] at hb'
  have he : w (upper t) = ρ (upper t) m-m := by
    apply Subtype.ext
    change (w (upper t)).val = (adjoint (upper t) m).val - m.val
    rw [adjoint_upper_apply]
    ext i j
    fin_cases i <;> fin_cases j
    · change A t = v+t*A 1-v
      linear_combination ha'
    · change B t = 0-2*t*v-t^2*A 1-0
      dsimp [v]
      field_simp [hodd]
      linear_combination hb'
    · change C t = A 1-A 1
      rw [hCz,sub_self]
    · change (w (upper t)).val 1 1 = -v-t*A 1- -v
      rw [sl2_trace]
      change -A t = _
      linear_combination -ha'
  change c (upper t) = ρ (upper t) (m₀+m)-(m₀+m)
  calc
    c (upper t) = w (upper t) + (ρ (upper t) m₀-m₀) := by dsimp [w]; abel
    _ = _ := by rw [he,map_add]; abel

end Finite
end TruthMines.Core.RepresentationTheory.FiniteAdjoint

