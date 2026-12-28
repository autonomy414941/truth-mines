-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticOrbitalShell4
public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicIntegerComparison4

/-! # Exact global rational support of the finite Hecke shell -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial NumberField
open scoped Classical Matrix Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

theorem ratPlaceOfPrime_resPrime4 (p : ℕ) (hp : p.Prime) :
    (ratPlaceOfPrime p hp).resPrime.val=p :=
  congrArg Subtype.val (ratFinPlaceEquiv.apply_symm_apply ⟨p,hp⟩)

theorem ratPlaceOfPrime_absNorm4 (p : ℕ) (hp : p.Prime) :
    (ratPlaceOfPrime p hp).asIdeal.absNorm=p := by
  rw [(ratPlaceOfPrime p hp).absNorm_of_rank_one (by simp),ratPlaceOfPrime_resPrime4]

private theorem rationalStep4 (v : FinPlace ℚ) : v.step=(v.resPrime.val:ℝ) := by
  have he : v.e=1 := (mul_eq_one.mp (v.deg_one (by simp))).1
  simpa [he] using v.step_pow_e

private theorem rationalPrimeAbv4 (p : ℕ) (hp : p.Prime) (v : FinPlace ℚ) :
    v.abv (p:ℚ) = if v=ratPlaceOfPrime p hp then (p:ℝ)⁻¹ else 1 := by
  by_cases hv : v=ratPlaceOfPrime p hp
  · subst v
    rw [ite_eq_left rfl]
    simpa only [ratPlaceOfPrime_resPrime4] using (ratPlaceOfPrime p hp).abv_resPrime
  · rw [ite_eq_right hv]
    have hn : v.resPrime.val≠p := by
      intro h
      apply hv
      apply ratFinPlaceEquiv.injective
      apply Subtype.ext
      exact h.trans (ratPlaceOfPrime_resPrime4 p hp).symm
    change v.abv ((p:𝓞 ℚ):ℚ)=1
    exact (v.abv_eq_one_iff (p:𝓞 ℚ)).mpr (fun h => hn ((v.prime_mem_iff p hp).mp h))

theorem rationalUnitFromAbv4 (x : ℚ) (hx : ∀ v : FinPlace ℚ, v.abv x=1) :
    x=1∨x= -1 := by
  have hxi : ∀ v : FinPlace ℚ, v.abv x⁻¹=1 := by
    intro v
    rw [map_inv₀,hx v,inv_one]
  have h0 : x≠0 := by
    intro h
    have hh := hx (ratPlaceOfPrime 2 (by decide))
    rw [h] at hh
    simp at hh
  have hInt : IsIntegral ℤ x := (FinPlace.isIntegral_iff x).mpr fun v => (hx v).le
  have hInti : IsIntegral ℤ x⁻¹ := (FinPlace.isIntegral_iff x⁻¹).mpr fun v => (hxi v).le
  let z := Rat.ringOfIntegersEquiv ⟨x,hInt⟩
  let w := Rat.ringOfIntegersEquiv ⟨x⁻¹,hInti⟩
  have hz : (z:ℚ)=x := Rat.ringOfIntegersEquiv_apply_coe _
  have hw : (w:ℚ)=x⁻¹ := Rat.ringOfIntegersEquiv_apply_coe _
  have hzw : z*w=1 := by
    exact_mod_cast (show (z:ℚ)*(w:ℚ)=1 by rw [hz,hw,mul_inv_cancel₀ h0])
  rcases Int.isUnit_iff.mp ((isUnit_iff_exists_inv.mpr ⟨w,hzw⟩)) with h|h
  · left
    rw [←hz,h,Int.cast_one]
  · right
    rw [←hz,h,Int.cast_neg,Int.cast_one]

/-- A rational determinant in the prescribed local order shells has
exactly the magnitude p^k; both signs are allowed. -/
theorem rationalDetFromShellOrders4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (p : ℕ) (hp : p.Prime) (k : ℕ)
    (h : ∀ v : FinPlace ℚ,
      v.ord (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ))=
        if v=ratPlaceOfPrime p hp then (k:ℤ) else 0) :
    γ.val.det=(p:ℚ)^k ∨ γ.val.det= -((p:ℚ)^k) := by
  let d := γ.val.det
  let x := d/(p:ℚ)^k
  have hpow : (p:ℚ)^k≠0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have habv (v : FinPlace ℚ) : v.abv d=
      (v.resPrime.val:ℝ)^(-(if v=ratPlaceOfPrime p hp then (k:ℤ) else 0)) := by
    have he := v.norm_eq (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ))
    rw [h v,rationalStep4] at he
    have hm : (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ)).val =
        algebraMap ℚ (Place.fin v).Completion d := by
      change (γ.val.map (algebraMap ℚ (Place.fin v).Completion)).det = _
      exact (RingHom.map_det _ _).symm
    rw [hm] at he
    exact (Place.norm_algebraMap (Place.fin v) d).symm.trans he
  have hx (v : FinPlace ℚ) : v.abv x=1 := by
    rw [show x=d/(p:ℚ)^k from rfl,map_div₀,map_pow,rationalPrimeAbv4 p hp v,habv]
    by_cases hv : v=ratPlaceOfPrime p hp
    · rw [ite_eq_left hv,ite_eq_left hv,hv,ratPlaceOfPrime_resPrime4, _root_.zpow_neg,zpow_natCast,inv_pow]
      exact div_self (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)))
    · simp [hv]
  rcases rationalUnitFromAbv4 x hx with h1|h1
  · left
    exact (div_eq_iff hpow).mp h1 |>.trans (one_mul _)
  · right
    exact (div_eq_iff hpow).mp h1 |>.trans (neg_one_mul _)

/-- Conversely, a determinant of the specified magnitude belongs to
every prescribed local determinant-order shell. -/
theorem rationalDetOrdersFromShell4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (ε : ℤ) (hε : ε=1∨ε= -1)
    (hd : γ.val.det=(ε:ℚ)*(p:ℚ)^k) (v : FinPlace ℚ) :
    v.ord (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ))=
      if v=ratPlaceOfPrime p hp then (k:ℤ) else 0 := by
  apply (v.ord_eq_iff _ _).mpr
  have hm : (Matrix.GeneralLinearGroup.det (embedFinitePlaceGL4 v γ)).val =
      algebraMap ℚ (Place.fin v).Completion γ.val.det := by
    change (γ.val.map (algebraMap ℚ (Place.fin v).Completion)).det = _
    exact (RingHom.map_det _ _).symm
  rw [hm]
  refine (Place.norm_algebraMap (Place.fin v) γ.val.det).trans ?_
  rw [Place.abv_fin,hd,map_mul,map_pow,rationalPrimeAbv4 p hp v]
  have hε' : v.abv (ε:ℚ)=1 := by
    rcases hε with rfl|rfl <;> simp
  rw [hε',one_mul,rationalStep4]
  by_cases hv : v=ratPlaceOfPrime p hp
  · rw [ite_eq_left hv,ite_eq_left hv,hv,ratPlaceOfPrime_resPrime4,_root_.zpow_neg,zpow_natCast,inv_pow]
  · simp [hv]

theorem rationalCharpolyIntegral4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (h : ∀ v : FinPlace ℚ, ∃ g : FinitePlaceGL 4 v,
      g⁻¹*embedFinitePlaceGL4 v γ*g∈GodementJacquet.integralMatrixTest v) (j : ℕ) :
    ∃ z : ℤ, (z:ℚ)=γ.val.charpoly.coeff j := by
  let x := γ.val.charpoly.coeff j
  have hi : IsIntegral ℤ x := (FinPlace.isIntegral_iff x).mpr fun v => by
    obtain ⟨g,hg⟩ := h v
    let F := (Place.fin v).Completion
    let t := g⁻¹*embedFinitePlaceGL4 v γ*g
    have hnorm : ∀ i j : Fin 4, ‖t.val i j‖≤1 := fun i j => (Place.mem_subring_fin v _).mp (hg i j)
    let A := localMatrixLift4 F t.val hnorm
    have he : A.map (integers F).toSubring.subtype=t.val := rfl
    have hp : t.val.charpoly=(embedFinitePlaceGL4 v γ).val.charpoly := by
      simpa only [t,inv_inv] using gl4_groupConj_charpoly g⁻¹ (embedFinitePlaceGL4 v γ)
    have hn : ‖t.val.charpoly.coeff j‖≤1 := by
      rw [←he,Matrix.charpoly_map,Polynomial.coeff_map]
      exact Local.mem_integers.mp (A.charpoly.coeff j).property
    rw [hp] at hn
    change ‖(γ.val.map (algebraMap ℚ F)).charpoly.coeff j‖≤1 at hn
    rw [Matrix.charpoly_map,Polynomial.coeff_map] at hn
    exact (Place.norm_algebraMap (Place.fin v) x).symm.trans_le hn
  exact ⟨Rat.ringOfIntegersEquiv ⟨x,hi⟩,Rat.ringOfIntegersEquiv_apply_coe _⟩

end TruthMines.Results.GL4BeyondEndoscopy
