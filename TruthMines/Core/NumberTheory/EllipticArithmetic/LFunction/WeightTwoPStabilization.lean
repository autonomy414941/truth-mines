module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoHeckePeriods
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical weight-two p-stabilization

The weight-two slash normalization turns the second degeneracy map into
`f ↦ p f(pz)`. The ramified Hecke operator uses only the upper-triangular
prime representatives. For a root of the unramified Hecke polynomial, the
nonzero stabilization has the required ramified eigenvalue, preserves the
prime-to-level Hecke action, and has the exact rational central-value
correction and distribution relation. See Pollack, *Overconvergent modular
symbols*, §§3.7 and 5.1. All modular forms and q-expansions are Mathlib's;
no algebraic period or comparison to a p-adic measure is asserted.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup CongruenceSubgroup UpperHalfPlane Filter
open scoped BigOperators MatrixGroups ModularForm Pointwise Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.PStabilization

open HeckeMatrix HeckePeriods WeightTwoAdditiveTwist ComplexPeriodSymbols

private theorem gamma0_dvd_entry {N : ℕ} (g : Gamma0 N) : (N : ℤ) ∣ g.val 1 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp g.property)

private theorem gamma0_mem_of_dvd {N : ℕ} {g : SL(2,ℤ)} (h : (N : ℤ) ∣ g 1 0) :
    g ∈ Gamma0 N :=
  Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)

private abbrev upperMatrix (p : ℕ) [Fact p.Prime] (u : ZMod p) : Gq :=
  primeHeckeMatrix p (some u)

private abbrev diagMatrix (p : ℕ) [Fact p.Prime] : Gq :=
  primeHeckeMatrix p none

private theorem upperPerm (M p : ℕ) [Fact p.Prime] (hpM : p ∣ M) (g : Gamma0 M) :
    ∃ σ : Equiv.Perm (ZMod p), ∀ u, ∃ v : Gamma0 M,
      upperMatrix p u * mapGL ℚ g.val = mapGL ℚ v.val * upperMatrix p (σ u) := by
  let a : ℤ := g.val 0 0
  let b : ℤ := g.val 0 1
  let c : ℤ := g.val 1 0
  let d : ℤ := g.val 1 1
  have hcM : (M : ℤ) ∣ c := gamma0_dvd_entry g
  have hcp : (c : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((Int.natCast_dvd_natCast.mpr hpM).trans hcM)
  have hdet : a*d-b*c = 1 := by
    change (g.val : Mat2) 0 0 * (g.val : Mat2) 1 1 - (g.val : Mat2) 0 1 * (g.val : Mat2) 1 0 = _
    rw [← det_fin_two, det_coe]
  have hdmod : (a : ZMod p) * (d : ZMod p) = 1 := by
    have h := congrArg (fun m : ℤ ↦ (m : ZMod p)) hdet
    simpa only [Int.cast_sub, Int.cast_mul, hcp, mul_zero, sub_zero, Int.cast_one] using h
  have hne : (a : ZMod p) * (d : ZMod p) ≠ 0 := by rw [hdmod]; exact one_ne_zero
  have had := mul_ne_zero_iff.mp hne
  let F (x : ZMod p) := ((b : ZMod p) + x*(d : ZMod p)) * (a : ZMod p)⁻¹
  have hF : Function.Injective F := by
    intro x y h
    change (((b : ZMod p) + x*(d : ZMod p)) * (a : ZMod p)⁻¹) =
      (((b : ZMod p) + y*(d : ZMod p)) * (a : ZMod p)⁻¹) at h
    exact mul_right_cancel₀ had.2 (add_left_cancel (mul_right_cancel₀ (inv_ne_zero had.1) h))
  let σ : Equiv.Perm (ZMod p) := Equiv.ofBijective F ⟨hF,Finite.injective_iff_surjective.mp hF⟩
  refine ⟨σ,fun u ↦ ?_⟩
  let v := σ u
  let A : ℤ := a + (u.val : ℤ)*c
  let B : ℤ := b + (u.val : ℤ)*d
  have hpdiv : (p : ℤ) ∣ B - A*(v.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hv : v = F u := rfl
    simp only [B,A,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
      hcp,mul_zero,add_zero,hv,F]
    rw [mul_comm (a : ZMod p), mul_assoc, inv_mul_cancel₀ had.1, mul_one, sub_self]
  let C : Mat2 := !![A, (B - A*(v.val : ℤ))/(p : ℤ); (p : ℤ)*c, d-c*(v.val : ℤ)]
  have he : (B - A*(v.val : ℤ))/(p : ℤ)*(p : ℤ) = B - A*(v.val : ℤ) :=
    Int.ediv_mul_cancel hpdiv
  have hfactor : heckeU p u.val * (g.val : Mat2) = C * heckeU p v.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [C,heckeU,Matrix.mul_apply,Fin.sum_univ_two]
    · change 1*a+(u.val : ℤ)*c = A*1+((B-A*(v.val : ℤ))/(p : ℤ))*0
      simp [A]
    · change 1*b+(u.val : ℤ)*d = A*(v.val : ℤ)+((B-A*(v.val : ℤ))/(p : ℤ))*(p : ℤ)
      rw [one_mul, he]
      change B = A*(v.val : ℤ)+(B-A*(v.val : ℤ))
      ring
    · change 0*a+(p : ℤ)*c = ((p : ℤ)*c)*1+(d-c*(v.val : ℤ))*0
      simp
    · change 0*b+(p : ℤ)*d = ((p : ℤ)*c)*(v.val : ℤ)+(d-c*(v.val : ℤ))*(p : ℤ)
      ring
  have hdetC : C.det = 1 := by
    have h := congrArg Matrix.det hfactor
    rw [det_mul, det_mul, heckeU_det, heckeU_det, det_coe, mul_one] at h
    exact mul_right_cancel₀ (prime_cast_ne_zero p) (by simpa only [one_mul] using h.symm)
  let z : SL(2,ℤ) := ⟨C,hdetC⟩
  have hz : z ∈ Gamma0 M := gamma0_mem_of_dvd (show (M : ℤ) ∣ (p : ℤ)*c from dvd_mul_of_dvd_right hcM _)
  refine ⟨⟨z,hz⟩,?_⟩
  change primeHeckeMatrix p (some u) * mapGL ℚ g.val =
    mapGL ℚ z * primeHeckeMatrix p (some v)
  simp only [primeHeckeMatrix_some]
  exact ratGL_mul_refactor _ _ _ _ g.val z hfactor

/-- Ramified weight-two `U_p` on the native cusp forms of level divisible by p. -/
@[no_expose] def cuspFormUp (M p : ℕ) [NeZero M] [Fact p.Prime] (hpM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) : CuspForm (Gamma0 M) 2 :=
  cuspFormSlashSum M (upperMatrix p) (upperPerm M p hpM) f

theorem cuspFormUp_apply (M p : ℕ) [NeZero M] [Fact p.Prime] (hpM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (z : ℍ) :
    cuspFormUp M p hpM f z =
      ∑ u : ZMod p, ((f : ℍ → ℂ) ∣[(2 : ℤ)] (primeHeckeMatrix p (some u)).map (Rat.castHom ℝ)) z :=
  cuspFormSlashSum_apply M _ (upperPerm M p hpM) f z

private theorem gamma0_mul_le (N p : ℕ) :
    (Gamma0 (N*p) : Subgroup (GL (Fin 2) ℝ)) ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rintro _ ⟨a,ha,rfl⟩
  have hd := gamma0_dvd_entry (⟨a,ha⟩ : Gamma0 (N*p))
  refine ⟨a,gamma0_mem_of_dvd ?_,rfl⟩
  exact (Int.natCast_dvd_natCast.mpr (dvd_mul_right N p)).trans hd

/-- The first degeneracy map to level Np, keeping the same function. -/
@[no_expose] def levelRaise (N p : ℕ) (f : CuspForm (Gamma0 N) 2) : CuspForm (Gamma0 (N*p)) 2 :=
  CuspForm.restrict (gamma0_mul_le N p) f

@[simp] theorem levelRaise_apply (N p : ℕ) (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    levelRaise N p f z = f z := by
  unfold levelRaise
  rfl

private theorem diagLevel (N p : ℕ) [Fact p.Prime] :
    (Gamma0 (N*p) : Subgroup (GL (Fin 2) ℝ)) ≤ rationalLevel (Gamma0 N) (diagMatrix p) := by
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨k,hk⟩ := gamma0_dvd_entry (⟨g,hg⟩ : Gamma0 (N*p))
  change g 1 0 = ((N*p : ℕ) : ℤ)*k at hk
  rw [Nat.cast_mul] at hk
  let C : Mat2 := !![g 0 0, (p : ℤ)*g 0 1; (N : ℤ)*k, g 1 1]
  have hmat : heckeD p * (g : Mat2) = C * heckeD p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C,heckeD,Matrix.mul_apply,Fin.sum_univ_two,hk] <;> ring
  have hdet : C.det = 1 := by
    have h := congrArg Matrix.det hmat
    rw [det_mul, det_mul, heckeD_det, det_coe, mul_one] at h
    exact mul_right_cancel₀ (prime_cast_ne_zero p) (by simpa only [one_mul] using h.symm)
  let c : SL(2,ℤ) := ⟨C,hdet⟩
  have hc : c ∈ Gamma0 N := gamma0_mem_of_dvd (show (N : ℤ) ∣ (N : ℤ)*k from dvd_mul_right _ _)
  have hq : diagMatrix p * mapGL ℚ g = mapGL ℚ c * diagMatrix p := by
    change primeHeckeMatrix p none * mapGL ℚ g = mapGL ℚ c * primeHeckeMatrix p none
    rw [primeHeckeMatrix_none]
    exact ratGL_mul_refactor _ _ _ _ g c hmat
  let D := (diagMatrix p).map (Rat.castHom ℝ)
  have hR : D * mapGL ℝ g = mapGL ℝ c * D := by
    have hg' (a : SL(2,ℤ)) : (mapGL ℚ a).map (Rat.castHom ℝ) = mapGL ℝ a := by
      apply Units.ext
      ext i j
      change (((a i j : ℤ) : ℚ) : ℝ) = (a i j : ℝ)
      norm_cast
    simpa only [map_mul,hg',D] using congrArg (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) hq
  rw [rationalLevel, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  change (ConjAct.toConjAct D⁻¹)⁻¹ • (mapGL ℝ g) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
  rw [← ConjAct.toConjAct_inv,inv_inv,ConjAct.toConjAct_smul]
  rw [hR,mul_assoc,mul_inv_cancel,mul_one]
  exact ⟨c,hc,rfl⟩

/-- Second degeneracy map, with the weight-two slash normalization. -/
@[no_expose] def levelDilate (N p : ℕ) [Fact p.Prime] (f : CuspForm (Gamma0 N) 2) :
    CuspForm (Gamma0 (N*p)) 2 :=
  CuspForm.restrict (diagLevel N p) (rationalTranslate f (diagMatrix p))

theorem levelDilate_apply (N p : ℕ) [Fact p.Prime] (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    levelDilate N p f z = ((f : ℍ → ℂ) ∣[(2 : ℤ)] (primeHeckeMatrix p none).map (Rat.castHom ℝ)) z := by
  unfold levelDilate rationalTranslate
  rfl

private abbrev primeReal (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) : GL (Fin 2) ℝ :=
  (primeHeckeMatrix p i).map (Rat.castHom ℝ)

private theorem primeReal_none_val (p : ℕ) [Fact p.Prime] :
    (primeReal p none).val = !![(p : ℝ), 0; 0, 1] := by
  change (Rat.castHom ℝ).mapMatrix (primeHeckeMatrix p none).val = _
  rw [primeHeckeMatrix_none,ratGL_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heckeD]

private theorem primeReal_some_val (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (primeReal p (some b)).val = !![1, (b.val : ℝ); 0, (p : ℝ)] := by
  change (Rat.castHom ℝ).mapMatrix (primeHeckeMatrix p (some b)).val = _
  rw [primeHeckeMatrix_some,ratGL_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [heckeU]
  rw [ZMod.cast_eq_val,ZMod.cast_eq_val]
  norm_cast

private theorem primeReal_det (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    (primeReal p i).det.val = (p : ℝ) := by
  rw [val_det_apply]
  cases i with
  | none => rw [primeReal_none_val]; simp [Matrix.det_fin_two]
  | some b => rw [primeReal_some_val]; simp [Matrix.det_fin_two]

private theorem primeReal_det_pos (p : ℕ) [Fact p.Prime] (i : Option (ZMod p)) :
    0 < (primeReal p i).det.val := by
  rw [primeReal_det]
  exact_mod_cast (Fact.out : p.Prime).pos

/-- The ramified operator is complex-linear on the native cusp forms. -/
@[no_expose] def cuspFormUpₗ (M p : ℕ) [NeZero M] [Fact p.Prime] (hpM : p ∣ M) :
    Module.End ℂ (CuspForm (Gamma0 M) 2) where
  toFun := cuspFormUp M p hpM
  map_add' f g := by
    apply CuspForm.ext
    intro z
    simp only [cuspFormUp_apply, FunLike.coe_add, SlashAction.add_slash, Pi.add_apply,
      Finset.sum_add_distrib, _root_.add_apply]
  map_smul' a f := by
    apply CuspForm.ext
    intro z
    simp only [cuspFormUp_apply, FunLike.coe_smul, RingHom.id_apply, ModularForm.smul_slash,
      Pi.smul_apply, _root_.smul_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change σ (primeReal p (some b)) a • _ = a • _
    have hs : σ (primeReal p (some b)) a = a := by
      rw [σ, ite_eq_left (primeReal_det_pos p (some b)), ContinuousAlgEquiv.refl_apply]
    rw [hs]

@[simp] theorem cuspFormUpₗ_apply (M p : ℕ) [NeZero M] [Fact p.Prime] (hpM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) : cuspFormUpₗ M p hpM f = cuspFormUp M p hpM f := by
  unfold cuspFormUpₗ
  rfl

private theorem diag_mul_upper_val (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    (primeReal p none * primeReal p (some b)).val = !![(p : ℝ), p*b.val; 0, p] := by
  change (primeReal p none).val * (primeReal p (some b)).val = _
  rw [primeReal_none_val,primeReal_some_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

private theorem diag_mul_upper_smul (p : ℕ) [Fact p.Prime] (b : ZMod p) (z : ℍ) :
    (primeReal p none * primeReal p (some b)) • z =
      (ModularGroup.T ^ (b.val : ℤ)) • z := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdet : 0 < (primeReal p none * primeReal p (some b)).det.val := by
    rw [map_mul,Units.val_mul,primeReal_det,primeReal_det]
    exact mul_pos hp hp
  apply UpperHalfPlane.ext
  rw [modular_T_zpow_smul, coe_vadd, coe_smul_of_det_pos hdet]
  simp only [UpperHalfPlane.num,UpperHalfPlane.denom,diag_mul_upper_val]
  change ((p : ℂ) * (z : ℂ) + ((p : ℝ)*b.val : ℝ)) / (0 * (z : ℂ) + (p : ℝ)) =
    (((b.val : ℤ) : ℝ) : ℂ) + (z : ℂ)
  push_cast
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [zero_mul, zero_add]
  rw [← mul_add, mul_comm (p : ℂ), mul_div_cancel_right₀ _ hpC, add_comm]

private theorem integral_translation_apply (N : ℕ) (f : CuspForm (Gamma0 N) 2) (b : ℤ) (z : ℍ) :
    f ((ModularGroup.T ^ b) • z) = f z := by
  let t : SL(2,ℤ) := ModularGroup.T ^ b
  have hT : t ∈ Gamma0 N := by simp [t,ModularGroup.coe_T_zpow]
  have hs := congrFun (SlashInvariantFormClass.slash_action_eq f (mapGL ℝ t) ⟨t,hT,rfl⟩) z
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] t) z = f z at hs
  rw [ModularForm.SL_slash_apply] at hs
  have hdenom : UpperHalfPlane.denom t z = 1 := by
    change ((((t 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((t 1 1 : ℤ) : ℝ) : ℂ)) = 1
    simp [t,ModularGroup.coe_T_zpow]
  simpa only [hdenom,_root_.one_zpow,mul_one] using hs

private theorem diag_mul_upper_slash (N p : ℕ) [Fact p.Prime] (f : CuspForm (Gamma0 N) 2)
    (b : ZMod p) (z : ℍ) :
    ((f : ℍ → ℂ) ∣[(2 : ℤ)] (primeReal p none * primeReal p (some b))) z = f z := by
  let g := primeReal p none * primeReal p (some b)
  have hdet : g.det.val = (p : ℝ)*(p : ℝ) := by
    rw [show g = primeReal p none * primeReal p (some b) from rfl, map_mul,Units.val_mul,
      primeReal_det,primeReal_det]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdet' : 0 < g.det.val := hdet.symm ▸ mul_pos hp hp
  have hdenom : UpperHalfPlane.denom g z = (p : ℂ) := by
    change (g.val 1 0 : ℂ) * (z : ℂ) + (g.val 1 1 : ℂ) = _
    rw [show g.val = !![(p : ℝ), p*b.val; 0, p] from diag_mul_upper_val p b]
    simp
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] g) z = _
  rw [ModularForm.slash_apply, hdenom]
  rw [σ, ite_eq_left hdet',ContinuousAlgEquiv.refl_apply,hdet,abs_of_pos (mul_pos hp hp)]
  rw [show g • z = (ModularGroup.T ^ (b.val : ℤ)) • z from diag_mul_upper_smul p b z,
    integral_translation_apply]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  norm_num [_root_.zpow_neg, zpow_natCast, hpC]
  field_simp [hpC]

/-- On the second degeneracy component, the native ramified operator is p
times the first degeneracy component. -/
theorem cuspFormUp_levelDilate (N p : ℕ) [NeZero N] [Fact p.Prime] (f : CuspForm (Gamma0 N) 2) :
    cuspFormUp (N*p) p (dvd_mul_left p N) (levelDilate N p f) = (p : ℂ) • levelRaise N p f := by
  apply CuspForm.ext
  intro z
  rw [cuspFormUp_apply,_root_.smul_apply,levelRaise_apply]
  have hfun : (levelDilate N p f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] primeReal p none :=
    funext (levelDilate_apply N p f)
  simp only [hfun, ← SlashAction.slash_mul, diag_mul_upper_slash, Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul,smul_eq_mul]

/-- Unramified `T_p`, after raising the level, splits into the genuine
ramified `U_p` and the second degeneracy component. -/
theorem levelRaise_cuspFormHecke_prime (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hcop : Nat.Coprime N p) (f : CuspForm (Gamma0 N) 2) :
    levelRaise N p (cuspFormHecke N p (Fact.out : p.Prime).pos hcop f) =
      cuspFormUp (N*p) p (dvd_mul_left p N) (levelRaise N p f) + levelDilate N p f := by
  apply CuspForm.ext
  intro z
  rw [levelRaise_apply, cuspFormHecke_apply, _root_.add_apply, cuspFormUp_apply, levelDilate_apply]
  have h := sum_unramifiedHeckeMatrix_prime p
    (fun g : Gq ↦ ((f : ℍ → ℂ) ∣[(2 : ℤ)] g.map (Rat.castHom ℝ)) z)
  rw [Fintype.sum_option] at h
  have hr : (levelRaise N p f : ℍ → ℂ) = f := funext (levelRaise_apply N p f)
  rw [hr,add_comm]
  exact h

/-- The actual weight-two p-stabilized cusp form at level Np. The factor
multiplying `f(pz)` is `p / α`, since the degeneracy map includes p. -/
@[no_expose] def pStabilize (N p : ℕ) [Fact p.Prime] (α : ℂ) (f : CuspForm (Gamma0 N) 2) :
    CuspForm (Gamma0 (N*p)) 2 :=
  levelRaise N p f - α⁻¹ • levelDilate N p f

/-- A root of the unramified Hecke polynomial gives the classical
ramified eigenidentity at the raised level. -/
theorem cuspFormUp_pStabilize (N p : ℕ) [NeZero N] [Fact p.Prime] (hcop : Nat.Coprime N p)
    (f : CuspForm (Gamma0 N) 2) (a α : ℂ) (hroot : α^2 - a*α + (p : ℂ) = 0)
    (hT : cuspFormHecke N p (Fact.out : p.Prime).pos hcop f = a • f) :
    cuspFormUp (N*p) p (dvd_mul_left p N) (pStabilize N p α f) = α • pStabilize N p α f := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hα : α ≠ 0 := by
    rintro rfl
    exact hpC (by simpa using hroot)
  have hsplit := levelRaise_cuspFormHecke_prime N p hcop f
  have hra : levelRaise N p (a • f) = a • levelRaise N p f := by
    apply CuspForm.ext
    intro z
    simp only [levelRaise_apply,_root_.smul_apply]
  rw [hT,hra] at hsplit
  have hup := eq_sub_of_add_eq hsplit.symm
  rw [← cuspFormUpₗ_apply]
  unfold pStabilize
  rw [map_sub,map_smul,cuspFormUpₗ_apply,cuspFormUpₗ_apply,hup,cuspFormUp_levelDilate]
  apply CuspForm.ext
  intro z
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  field_simp [hα]
  linear_combination (-levelRaise N p f z)*hroot

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

private theorem cuspPeriodValue_congr_rational {Γ Δ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Δ.IsArithmetic] (f : CuspForm Γ 2) (g : CuspForm Δ 2)
    (heq : ∀ z : ℍ, f z = g z) (r : ℚ) :
    cuspPeriodValue f (rationalManinCusp r) = cuspPeriodValue g (rationalManinCusp r) := by
  obtain ⟨P,hP,hPi⟩ := exists_normalizedPrimitive f
  have hQ (z : ℍ) : HasDerivAt P (twoPiI * g z) (z : ℂ) := by rw [← heq z]; exact hP z
  rw [cuspPeriodValue_rational,cuspPeriodValue_rational]
  exact tendsto_nhds_unique (tendsto_normalizedPrimitive_at_rational f r hP hPi)
    (tendsto_normalizedPrimitive_at_rational g r hQ hPi)

private theorem cuspPeriodValue_levelRaise (N p : ℕ) [NeZero N] [Fact p.Prime]
    (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    cuspPeriodValue (levelRaise N p f) (rationalManinCusp r) = cuspPeriodValue f (rationalManinCusp r) :=
  cuspPeriodValue_congr_rational _ _ (levelRaise_apply N p f) r

private theorem cuspPeriodValue_levelDilate (N p : ℕ) [NeZero N] [Fact p.Prime]
    (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    cuspPeriodValue (levelDilate N p f) (rationalManinCusp r) =
      cuspPeriodValue f (rationalManinCusp (p*r)) := by
  have hEq : ∀ z : ℍ, levelDilate N p f z = rationalTranslate f (diagMatrix p) z := by
    intro z
    unfold levelDilate
    rfl
  rw [cuspPeriodValue_congr_rational _ _ hEq]
  have h := cuspPeriodValue_translate_upper f (diagMatrix p) p 0 1
    (by exact_mod_cast (Fact.out : p.Prime).pos) one_pos (by
      simpa only [Rat.cast_natCast,Rat.cast_zero,Rat.cast_one] using primeReal_none_val p) r
  simpa only [add_zero,div_one] using h

/-- The exact rational central values of the p-stabilized form are the
original central values minus the inverse-root correction at p times the cusp. -/
theorem additiveL_pStabilize_one (N p : ℕ) [NeZero N] [Fact p.Prime]
    (α : ℂ) (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    additiveL (pStabilize N p α f) r 1 = additiveL f r 1 - α⁻¹ * additiveL f (p*r) 1 := by
  have h : cuspPeriodValue (pStabilize N p α f) (rationalManinCusp r) =
      cuspPeriodValue f (rationalManinCusp r) - α⁻¹ * cuspPeriodValue f (rationalManinCusp (p*r)) := by
    unfold pStabilize
    rw [sub_eq_add_neg, show -(α⁻¹ • levelDilate N p f) = (-α⁻¹) • levelDilate N p f from
      (_root_.neg_smul _ _).symm, cuspPeriodValue_add,cuspPeriodValue_smul,
      cuspPeriodValue_levelRaise,cuspPeriodValue_levelDilate,neg_mul,← sub_eq_add_neg]
  simpa only [cuspPeriodValue_rational,strictWidthInfty_Gamma0,Complex.ofReal_one,one_mul] using h

/-- At every rational endpoint the integral-symbol period of the
p-stabilization is the explicit ordinary-measure correction. -/
theorem complexPeriodSymbol_pStabilize_edge (N p : ℕ) [NeZero N] [Fact p.Prime]
    (α : ℂ) (f : CuspForm (Gamma0 N) 2) (r : ℚ) :
    complexPeriodSymbol (N*p) (pStabilize N p α f)
        (weightTwoCuspEdge (N*p) (maninCuspAt 1) (rationalManinCusp r)) =
      complexPeriodSymbol N f (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp r)) -
      α⁻¹ * complexPeriodSymbol N f (weightTwoCuspEdge N (maninCuspAt 1) (rationalManinCusp (p*r))) := by
  simp only [complexPeriodSymbol_eq_additiveL,additiveL_pStabilize_one]

private theorem diag_smul_coe (p : ℕ) [Fact p.Prime] (z : ℍ) :
    ((primeReal p none • z : ℍ) : ℂ) = (p : ℂ)*(z : ℂ) := by
  rw [coe_smul_of_det_pos (primeReal_det_pos p none),UpperHalfPlane.num,UpperHalfPlane.denom,
    primeReal_none_val]
  simp

private theorem levelDilate_eval (N p : ℕ) [Fact p.Prime] (f : CuspForm (Gamma0 N) 2) (z : ℍ) :
    levelDilate N p f z = (p : ℂ) * f (primeReal p none • z) := by
  rw [levelDilate_apply]
  change ((f : ℍ → ℂ) ∣[(2 : ℤ)] primeReal p none) z = _
  rw [ModularForm.slash_apply]
  have hdenom : UpperHalfPlane.denom (primeReal p none) z = 1 := by
    rw [UpperHalfPlane.denom,primeReal_none_val]
    simp
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [hdenom,σ,ite_eq_left (primeReal_det_pos p none),ContinuousAlgEquiv.refl_apply,
    primeReal_det,abs_of_pos hp]
  norm_num [mul_comm]

private theorem periodOne (N : ℕ) :
    1 ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma0]
  exact ⟨1,by simp⟩

private theorem qParam_diag_smul (p : ℕ) [Fact p.Prime] (z : ℍ) :
    Function.Periodic.qParam 1 ((primeReal p none • z : ℍ) : ℂ) =
      Function.Periodic.qParam 1 (z : ℂ) ^ p := by
  rw [diag_smul_coe]
  unfold Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- The second degeneracy map multiplies coefficients by p and places the
nth coefficient at index pn in the actual q-expansion. -/
theorem qExpansion_levelDilate_coeff (N p : ℕ) [NeZero N] [Fact p.Prime]
    (f : CuspForm (Gamma0 N) 2) (n : ℕ) :
    (qExpansion 1 (levelDilate N p f)).coeff n =
      if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0 := by
  let c (m : ℕ) : ℂ := if p ∣ m then (p : ℂ) * (qExpansion 1 f).coeff (m/p) else 0
  change (qExpansion 1 (levelDilate N p f)).coeff n = c n
  symm
  apply ModularFormClass.qExpansion_coeff_unique (f := levelDilate N p f) one_pos (periodOne (N*p)) _ n
  intro z
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let s (m : ℕ) : ℂ := c m * q^m
  let g (m : ℕ) : ℕ := p*m
  have hp := (Fact.out : p.Prime).pos
  have hg : Function.Injective g := mul_right_injective₀ hp.ne'
  have ho (m : ℕ) (hm : m ∉ Set.range g) : s m = 0 := by
    have hmd : ¬ p ∣ m := fun ⟨k,hk⟩ ↦ hm ⟨k,hk.symm⟩
    simp [s,c,hmd]
  change HasSum s (levelDilate N p f z)
  apply (hg.hasSum_iff ho).mp
  have hs := (ModularForm.hasSum_qExpansion f one_pos (periodOne N) (primeReal p none • z)).mul_left (p : ℂ)
  rw [levelDilate_eval]
  convert hs using 1
  funext m
  change s (p*m) = (p : ℂ)*((qExpansion 1 f).coeff m *
    Function.Periodic.qParam 1 ((primeReal p none • z : ℍ) : ℂ)^m)
  dsimp only [s,c,q]
  rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp, qParam_diag_smul, pow_mul, mul_assoc]

private theorem qExpansion_levelRaise (N p : ℕ) (f : CuspForm (Gamma0 N) 2) :
    qExpansion 1 (levelRaise N p f) = qExpansion 1 f := by
  have h : (levelRaise N p f : ℍ → ℂ) = f := funext (levelRaise_apply N p f)
  rw [h]

/-- The native p-stabilized q-expansion is the classical sparse correction. -/
theorem qExpansion_pStabilize_coeff (N p : ℕ) [NeZero N] [Fact p.Prime]
    (α : ℂ) (f : CuspForm (Gamma0 N) 2) (n : ℕ) :
    (qExpansion 1 (pStabilize N p α f)).coeff n =
      (qExpansion 1 f).coeff n -
        α⁻¹ * (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) := by
  unfold pStabilize
  rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos (periodOne (N*p)) (levelRaise N p f)
    (α⁻¹ • levelDilate N p f),FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (periodOne (N*p)) α⁻¹ (levelDilate N p f),
    map_sub,PowerSeries.coeff_smul,
    qExpansion_levelRaise, qExpansion_levelDilate_coeff,smul_eq_mul]

/-- In particular, a normalized cusp form keeps its first coefficient
under p-stabilization. -/
theorem qExpansion_pStabilize_coeff_one (N p : ℕ) [NeZero N] [Fact p.Prime]
    (α : ℂ) (f : CuspForm (Gamma0 N) 2) :
    (qExpansion 1 (pStabilize N p α f)).coeff 1 = (qExpansion 1 f).coeff 1 := by
  have hp : ¬ p ∣ 1 := fun h ↦ (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp h)
  simp only [qExpansion_pStabilize_coeff,ite_eq_right hp,mul_zero,sub_zero]

/-- Stabilization preserves a nonzero cusp form: its first nonzero q-term
cannot be canceled by the p-dilated form. -/
theorem pStabilize_ne_zero (N p : ℕ) [NeZero N] [Fact p.Prime] (α : ℂ)
    (f : CuspForm (Gamma0 N) 2) (hf : f ≠ 0) :
    pStabilize N p α f ≠ 0 := by
  classical
  have hnon : ∃ n, (qExpansion 1 f).coeff n ≠ 0 := by
    by_contra! hzero
    apply hf
    apply CuspForm.ext
    intro z
    have hs := ModularForm.hasSum_qExpansion f one_pos (periodOne N) z
    have hs' : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (f z) := by simpa only [hzero,zero_mul] using hs
    simpa only [_root_.zero_apply] using hs'.unique (show HasSum (fun _ : ℕ ↦ (0 : ℂ)) 0 from hasSum_zero)
  let k := Nat.find hnon
  have hk : (qExpansion 1 f).coeff k ≠ 0 := Nat.find_spec hnon
  have hconst : (qExpansion 1 f).coeff 0 = 0 := CuspFormClass.qExpansion_coeff_zero f one_pos (periodOne N)
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h ↦ hk (h ▸ hconst))
  have hlt : k/p < k := Nat.div_lt_self hkpos (Fact.out : p.Prime).one_lt
  have hzero : (qExpansion 1 f).coeff (k/p) = 0 :=
    not_ne_iff.mp (Nat.find_min hnon hlt)
  have heq := qExpansion_pStabilize_coeff N p α f k
  simp only [hzero,mul_zero,ite_self,sub_zero] at heq
  intro hz
  rw [hz] at heq
  exact hk (by simpa only [FunLike.coe_zero,qExpansion_zero,map_zero] using heq.symm)

private def permDigit (p d : ℕ) (hpd : Nat.Coprime p d) (hd : 0 < d) : Equiv.Perm (Fin d) := by
  letI : NeZero d := ⟨hd.ne'⟩
  let φ (b : Fin d) : Fin d := ⟨p*b.val % d,Nat.mod_lt _ hd⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have hc := congrArg (fun z : Fin d ↦ (z.val : ZMod d)) hab
    change ((p*a.val % d : ℕ) : ZMod d) = ((p*b.val % d : ℕ) : ZMod d) at hc
    simp only [ZMod.natCast_mod,Nat.cast_mul] at hc
    have hu : IsUnit (p : ZMod d) := ZMod.coe_unitOfCoprime p hpd ▸ (ZMod.unitOfCoprime p hpd).isUnit
    have heq := hu.mul_left_cancel hc
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt a.isLt,ZMod.val_natCast_of_lt b.isLt] using congrArg ZMod.val heq
  exact Equiv.ofBijective φ ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩

private def heckeDilatePerm (p n : ℕ) (hpn : Nat.Coprime p n) : Equiv.Perm (UnramifiedHeckeIndex n) :=
  Equiv.sigmaCongrRight fun d ↦ permDigit p d.val
    (hpn.coprime_dvd_right (Nat.mem_divisors.mp d.property).1) (Nat.pos_of_mem_divisors d.property)

/-- D followed by an unramified representative can be refactored using an
integral translation and a permutation of the upper entries. -/
private theorem diag_mul_hecke (p n : ℕ) [Fact p.Prime] (hn : 0 < n) (hpn : Nat.Coprime p n)
    (i : UnramifiedHeckeIndex n) :
    primeReal p none * heckeMatrixReal n hn i =
      mapGL ℝ (ModularGroup.T ^ ((p*i.2.val / i.1.val : ℕ) : ℤ)) *
        heckeMatrixReal n hn (heckeDilatePerm p n hpn i) * primeReal p none := by
  let k : ℕ := p*i.2.val / i.1.val
  let T : SL(2,ℤ) := ModularGroup.T ^ (k : ℤ)
  let j := heckeDilatePerm p n hpn i
  have hj : j.1.val = i.1.val := rfl
  have hjb : j.2.val = p*i.2.val % i.1.val := rfl
  have hq : (p : ℝ)*i.2.val = (k : ℝ)*i.1.val + j.2.val := by
    have h := (Nat.mod_add_div (p*i.2.val) i.1.val).symm
    rw [hjb]
    dsimp only [k]
    exact_mod_cast (by simpa only [Nat.add_comm,Nat.mul_comm] using h)
  have hT : (mapGL ℝ T).val = !![1,(k : ℝ);0,1] := by
    change (Int.castRingHom ℝ).mapMatrix (T : Mat2) = _
    rw [show (T : Mat2) = !![1,(k : ℤ);0,1] from ModularGroup.coe_T_zpow (k : ℤ)]
    ext l m
    fin_cases l <;> fin_cases m <;> simp
  apply Units.ext
  change (primeReal p none).val * (heckeMatrixReal n hn i).val =
    (mapGL ℝ T).val * (heckeMatrixReal n hn j).val * (primeReal p none).val
  rw [primeReal_none_val,heckeMatrixReal_val,heckeMatrixReal_val,hT]
  ext l m
  fin_cases l <;> fin_cases m <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hj]
  · ring
  · simpa only [add_comm] using hq

private theorem levelRaise_hecke (N p n : ℕ) [NeZero N] [Fact p.Prime] (hn : 0 < n)
    (hcop : Nat.Coprime (N*p) n) (f : CuspForm (Gamma0 N) 2) :
    cuspFormHecke (N*p) n hn hcop (levelRaise N p f) =
      levelRaise N p (cuspFormHecke N n hn (hcop.coprime_dvd_left (dvd_mul_right N p)) f) := by
  apply CuspForm.ext
  intro z
  have hf : (levelRaise N p f : ℍ → ℂ) = f := funext (levelRaise_apply N p f)
  rw [levelRaise_apply,cuspFormHecke_apply,cuspFormHecke_apply,hf]

private theorem levelDilate_hecke (N p n : ℕ) [NeZero N] [Fact p.Prime] (hn : 0 < n)
    (hcop : Nat.Coprime (N*p) n) (f : CuspForm (Gamma0 N) 2) :
    cuspFormHecke (N*p) n hn hcop (levelDilate N p f) =
      levelDilate N p (cuspFormHecke N n hn (hcop.coprime_dvd_left (dvd_mul_right N p)) f) := by
  have hpn := hcop.coprime_dvd_left (dvd_mul_left p N)
  have hNn := hcop.coprime_dvd_left (dvd_mul_right N p)
  apply CuspForm.ext
  intro z
  rw [cuspFormHecke_apply,levelDilate_apply]
  have hD : (levelDilate N p f : ℍ → ℂ) = (f : ℍ → ℂ) ∣[(2 : ℤ)] primeReal p none :=
    funext (levelDilate_apply N p f)
  have hH : (cuspFormHecke N n hn hNn f : ℍ → ℂ) =
      ∑ i, (f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i := by
    funext z
    rw [cuspFormHecke_apply,Finset.sum_apply]
  rw [hD,hH,SlashAction.sum_slash,Finset.sum_apply]
  change (∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] primeReal p none) ∣[(2 : ℤ)] heckeMatrixReal n hn i) z) =
    ∑ i, (((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) ∣[(2 : ℤ)] primeReal p none) z
  rw [← Equiv.sum_comp (heckeDilatePerm p n hpn)
    (fun i ↦ (((f : ℍ → ℂ) ∣[(2 : ℤ)] heckeMatrixReal n hn i) ∣[(2 : ℤ)] primeReal p none) z)]
  apply Finset.sum_congr rfl
  intro i _
  let T : SL(2,ℤ) := ModularGroup.T ^ ((p*i.2.val / i.1.val : ℕ) : ℤ)
  have ht : T ∈ Gamma0 N := by
    apply Gamma0_mem.mpr
    change ((((ModularGroup.T ^ ((p*i.2.val / i.1.val : ℕ) : ℤ)).val 1 0 : ℤ)) : ZMod N) = 0
    rw [ModularGroup.coe_T_zpow]
    simp
  have hfT : (f : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ T = f :=
    SlashInvariantFormClass.slash_action_eq f _ ⟨T,ht,rfl⟩
  rw [← SlashAction.slash_mul, diag_mul_hecke p n hn hpn i]
  simp only [SlashAction.slash_mul, show (ModularGroup.T ^ ((p*i.2.val / i.1.val : ℕ) : ℤ)) = T from rfl,hfT]

/-- p-stabilization commutes with every Hecke operator whose determinant
is coprime to the raised level. In particular it preserves the eigenvalues
at all primes away from the level and p. -/
theorem cuspFormHecke_pStabilize (N p n : ℕ) [NeZero N] [Fact p.Prime] (hn : 0 < n)
    (hcop : Nat.Coprime (N*p) n) (α : ℂ) (f : CuspForm (Gamma0 N) 2) :
    cuspFormHecke (N*p) n hn hcop (pStabilize N p α f) =
      pStabilize N p α (cuspFormHecke N n hn (hcop.coprime_dvd_left (dvd_mul_right N p)) f) := by
  unfold pStabilize
  rw [← cuspFormHeckeₗ_apply,map_sub,map_smul,cuspFormHeckeₗ_apply,cuspFormHeckeₗ_apply,
    levelRaise_hecke,levelDilate_hecke]

/-- At primes dividing the level, the ramified operator's central value
is the sum at exactly the p lifted rational cusps. -/
theorem additiveL_cuspFormUp_one (M p : ℕ) [NeZero M] [Fact p.Prime] (hpM : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (r : ℚ) :
    additiveL (cuspFormUp M p hpM f) r 1 =
      ∑ u : ZMod p, additiveL f ((r + u.val)/p) 1 := by
  have hsum := cuspPeriodValue_cuspFormSlashSum M (upperMatrix p) (upperPerm M p hpM) f
    (rationalManinCusp r)
  change cuspPeriodValue (cuspFormUp M p hpM f) (rationalManinCusp r) = _ at hsum
  have ht (u : ZMod p) :
      cuspPeriodValue (rationalTranslate f (upperMatrix p u)) (rationalManinCusp r) =
        cuspPeriodValue f (rationalManinCusp ((r + u.val)/p)) := by
    have hh := cuspPeriodValue_translate_upper f (upperMatrix p u) 1 u.val p one_pos
      (by exact_mod_cast (Fact.out : p.Prime).pos) (by
        simpa only [Rat.cast_one,Rat.cast_natCast] using primeReal_some_val p u) r
    simpa only [one_mul] using hh
  simpa only [ht,cuspPeriodValue_rational,strictWidthInfty_Gamma0,Complex.ofReal_one,one_mul] using hsum

/-- The p-stabilized analytically continued central values satisfy the
classical p-fold distribution relation at every rational argument. -/
theorem additiveL_pStabilize_distribution (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hcop : Nat.Coprime N p) (f : CuspForm (Gamma0 N) 2) (a α : ℂ)
    (hroot : α^2 - a*α + (p : ℂ) = 0)
    (hT : cuspFormHecke N p (Fact.out : p.Prime).pos hcop f = a • f) (r : ℚ) :
    (∑ u : ZMod p, additiveL (pStabilize N p α f) ((r+u.val)/p) 1) =
      α * additiveL (pStabilize N p α f) r 1 := by
  rw [← additiveL_cuspFormUp_one (N*p) p (dvd_mul_left p N),cuspFormUp_pStabilize N p hcop f a α hroot hT]
  have h := cuspPeriodValue_smul (N*p) α (pStabilize N p α f) (rationalManinCusp r)
  simpa only [cuspPeriodValue_rational,strictWidthInfty_Gamma0,Complex.ofReal_one,one_mul] using h

end TruthMines.Core.NumberTheory.EllipticArithmetic.PStabilization
