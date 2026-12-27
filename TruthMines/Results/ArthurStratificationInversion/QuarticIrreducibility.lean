-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.ArthurStratificationInversion.QuarticGeometry
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Uniform prime-determinant irreducibility over a compact part of the chamber. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.ArthurStratificationInversion

open Polynomial Complex
open scoped BigOperators Classical Polynomial

/-- Dilation in the genuine weighted coefficient coordinates. -/
def quarticDilation {R : Type*} [CommRing R] (r : R) (y : Fin 3 → R) : Fin 3 → R :=
  ![r*y 0,r^2*y 1,r^3*y 2]

theorem quartic_eval_dilation {R : Type*} [CommRing R] (r : R) (y : Fin 3 → R)
    (c x : R) :
    (steinbergCharPoly 4 (quarticDilation r y) (r^4*c)).eval (r*x) =
      r^4*(steinbergCharPoly 4 y c).eval x := by
  simp [steinbergCharPoly_four,quarticDilation]
  ring

theorem quartic_disc_dilation (r : ℝ) (y : Fin 3 → ℝ) (c : ℝ) :
    quarticDiscReal (quarticDilation r y) (r^4*c)=r^12*quarticDiscReal y c := by
  simp [quarticDiscReal,quarticDilation]
  ring

theorem quartic_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (y : Fin 3 → R) (c : R) :
    (steinbergCharPoly 4 y c).map f=steinbergCharPoly 4 (fun i => f (y i)) (f c) := by
  simp [steinbergCharPoly_four]

theorem quartic_rescale_data (p : ℕ) (hp : 0<p) (b : Fin 3 → ℤ) :
    let r := Real.rpow (p:ℝ) (1/4)
    let y := rescaledQuarticCoord (p:ℝ) b
    0<r ∧ r^4=(p:ℝ) ∧ (fun i => (b i:ℝ))=quarticDilation r y := by
  let r := Real.rpow (p:ℝ) (1/4)
  let y := rescaledQuarticCoord (p:ℝ) b
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hr : 0<r := Real.rpow_pos_of_pos hp' _
  have hrpow (k : ℕ) : r^k=Real.rpow (p:ℝ) ((k:ℝ)/4) := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hp'.le]
    congr 1
    ring
  refine ⟨hr,by rw [hrpow]; norm_num,?_⟩
  funext i
  fin_cases i
  · change (b 0:ℝ) = r*((b 0:ℝ)/r)
    field_simp [hr.ne']
  · change (b 1:ℝ) = r^2*((b 1:ℝ)/Real.rpow (p:ℝ) (2/4))
    have h2 : r^2=Real.rpow (p:ℝ) (2/4) := by simpa only [Nat.cast_ofNat] using hrpow 2
    rw [←h2]
    field_simp [hr.ne']
  · change (b 2:ℝ) = r^3*((b 2:ℝ)/Real.rpow (p:ℝ) (3/4))
    have h3 : r^3=Real.rpow (p:ℝ) (3/4) := by simpa only [Nat.cast_ofNat] using hrpow 3
    rw [←h3]
    field_simp [hr.ne']

/-- A monic integral quadratic, with a unit constant and without real roots,
has a complex root of norm one. -/
theorem monic_quadratic_unit_root (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree=2)
    (hunit : IsUnit (f.coeff 0))
    (hnoreal : ∀ x : ℝ, (f.map (Int.castRingHom ℝ)).eval x ≠ 0) :
    ∃ z : ℂ, ‖z‖=1 ∧ (f.map (Int.castRingHom ℂ)).eval z=0 := by
  let F := f.map (Int.castRingHom ℝ)
  have hFm : F.Monic := hm.map _
  have hFd : F.natDegree=2 := by
    rw [natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective,hd]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (F.map Complex.ofRealHom) (by
    rw [degree_map_eq_of_injective Complex.ofReal_injective,degree_eq_natDegree hFm.ne_zero,hFd]
    norm_num)
  have hz' : F.aeval z=0 := by
    rw [←eval_map_algebraMap,show algebraMap ℝ ℂ=Complex.ofRealHom from rfl]
    exact hz
  have hzi : z.im≠0 := by
    intro hi
    have hR : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hi]
    rw [hR] at hz'
    have he : F.eval z.re=0 := by
      apply Complex.ofReal_injective
      rw [←eval_map_algebraMap,show algebraMap ℝ ℂ=Complex.ofRealHom from rfl] at hz'
      change (F.map Complex.ofRealHom).eval (Complex.ofRealHom z.re)=0 at hz'
      rw [eval_map_apply] at hz'
      simpa using hz'
    exact hnoreal z.re he
  have hdiv : conjugateQuadratic z ∣ F := by
    simpa [conjugateQuadratic,Complex.normSq_eq_norm_sq] using
      F.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz' hzi
  have hF : F=conjugateQuadratic z := eq_of_monic_of_dvd_of_natDegree_le
    (conjugateQuadratic_monic z) hFm hdiv (by rw [hFd,conjugateQuadratic_natDegree])
  have hconst := congrArg (fun f : ℝ[X] => f.coeff 0) hF
  have hconst' : (f.coeff 0:ℝ)=Complex.normSq z := by
    simpa [F,conjugateQuadratic,coeff_map,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using hconst
  have hs : Complex.normSq z=1 := by
    rcases Int.isUnit_iff.mp hunit with hp|hn
    · simpa [hp] using hconst'.symm
    · have hn' : (-1:ℝ)=Complex.normSq z := by simpa [hn] using hconst'
      linarith [Complex.normSq_nonneg z]
  have hn : ‖z‖=1 := by rw [Complex.normSq_eq_norm_sq] at hs; nlinarith [norm_nonneg z]
  refine ⟨z,hn,?_⟩
  simpa [F,Polynomial.map_map,show Complex.ofRealHom.comp (Int.castRingHom ℝ) =
    Int.castRingHom ℂ from RingHom.ext_int _ _] using hz

/-- Any nonzero-degree odd real polynomial factor has a real root, and hence
cannot divide a real polynomial which has none. -/
theorem factor_degree_even_of_no_real_roots {f g : ℤ[X]} (hf : f.Monic)
    (hdiv : f∣g) (hno : ∀ x : ℝ, (g.map (Int.castRingHom ℝ)).eval x≠0) :
    Even f.natDegree := by
  by_contra h
  let F := f.map (Int.castRingHom ℝ)
  have hFm : F.Monic := hf.map _
  have ho : Odd F.natDegree := by
    rw [show F.natDegree=f.natDegree from natDegree_map_eq_of_injective (f := Int.castRingHom ℝ) Int.cast_injective f]
    exact Nat.not_even_iff_odd.mp h
  have hnoF (x : ℝ) : ¬ F.IsRoot x := by
    intro hx
    obtain ⟨j,hj⟩ := map_dvd (Int.castRingHom ℝ) hdiv
    exact hno x (by rw [hj,eval_mul]; exact mul_eq_zero.mpr (Or.inl hx))
  have hl : 0≤F.leadingCoeff := by rw [hFm.leadingCoeff]; norm_num
  have hp : 0<F.eval 0 :=
    zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun x hx => (hnoF x hx).elim) hl
  have hn : 0 < (Int.negOnePow F.natDegree : ℝ)*F.eval 0 :=
    zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg
      (fun x hx => (hnoF x hx).elim) hl
  rw [Int.negOnePow_odd _ (by exact_mod_cast ho)] at hn
  norm_num at hn
  linarith

/-- Uniform elementary lower bound for the norm of a root of a unit-determinant quartic. -/
theorem quartic_root_not_small (R : ℝ) (hR : 0<R) (y : Fin 3 → ℝ)
    (hbound : ∀ i, ‖y i‖≤R) (v : ℂ)
    (hv : (steinbergCharPoly 4 (fun i => (y i:ℂ)) 1).eval v=0) :
    ¬ ‖v‖<(1+3*R)⁻¹ := by
  intro h
  let a := ‖v‖
  have ha₀ : 0≤a := norm_nonneg v
  have ha : a<1 := h.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have h1 : a^2≤a := by nlinarith [mul_nonneg ha₀ (show 0≤1-a by linarith)]
  have h2 : a^3≤a := by nlinarith [mul_le_mul_of_nonneg_right h1 ha₀]
  have h3 : a^4≤a := by nlinarith [mul_le_mul_of_nonneg_right h2 ha₀]
  have he : (1:ℂ) = -(v^4)+(y 0:ℂ)*v^3-(y 1:ℂ)*v^2+(y 2:ℂ)*v := by
    simp [steinbergCharPoly_four] at hv
    linear_combination hv
  have hh (i : Fin 3) : ‖(y i:ℂ)‖≤R := by simpa using hbound i
  have hsum : 1≤a^4+R*a^3+R*a^2+R*a := by
    calc
      1 = ‖-(v^4)+(y 0:ℂ)*v^3-(y 1:ℂ)*v^2+(y 2:ℂ)*v‖ := by rw [←he,norm_one]
      _ ≤ ‖-(v^4)+(y 0:ℂ)*v^3-(y 1:ℂ)*v^2‖+‖(y 2:ℂ)*v‖ := norm_add_le _ _
      _ ≤ (‖-(v^4)+(y 0:ℂ)*v^3‖+‖(y 1:ℂ)*v^2‖)+‖(y 2:ℂ)*v‖ :=
        by gcongr; exact norm_sub_le _ _
      _ ≤ (‖-(v^4)‖+‖(y 0:ℂ)*v^3‖+‖(y 1:ℂ)*v^2‖)+‖(y 2:ℂ)*v‖ :=
        by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_neg,norm_pow,norm_mul]
        dsimp [a]
        gcongr
        exacts [hh 0,hh 1,hh 2]
  have hupper : a^4+R*a^3+R*a^2+R*a ≤ (1+3*R)*a := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hR.le,mul_le_mul_of_nonneg_left h1 hR.le]
  have hsmall : (1+3*R)*a < 1 := by
    rw [mul_comm]
    rw [←one_div] at h
    exact (lt_div_iff₀ (by positivity : 0<1+3*R)).mp h
  exact (not_lt_of_ge (hsum.trans hupper)) hsmall

/-- The original prime determinant assertion, for all compact subsets of the full chamber. -/
theorem quartic_irreducibility_on_compact (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hsub : K ⊆ totallyComplexQuarticChamber) :
    ∃ P₀ : ℕ, ∀ (p : ℕ), p.Prime → P₀≤p → ∀ b : Fin 3 → ℤ,
      rescaledQuarticCoord (p:ℝ) b ∈ K →
        0<quarticDiscReal (fun i => (b i:ℝ)) (p:ℝ) ∧
        Irreducible ((steinbergCharPoly 4 b (p:ℤ)).map (Int.castRingHom ℚ)) := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨P₀,hP₀⟩ := exists_nat_gt ((1+3*R)^4)
  refine ⟨P₀,?_⟩
  intro p hp hP b hy
  let r := Real.rpow (p:ℝ) (1/4)
  let y := rescaledQuarticCoord (p:ℝ) b
  have hy' : y ∈ totallyComplexQuarticChamber := hsub hy
  obtain ⟨hr0,hr40,hb0⟩ := quartic_rescale_data p hp.pos b
  have hr : 0<r := hr0
  have hr4 : r^4=(p:ℝ) := hr40
  have hb : (fun i => (b i:ℝ))=quarticDilation r y := hb0
  have hrlarge : 1+3*R<r := by
    by_contra! h
    have hp4 : r^4≤(1+3*R)^4 := pow_le_pow_left₀ hr.le h 4
    have hpge : (P₀:ℝ)≤p := by exact_mod_cast hP
    linarith
  have hd : 0<quarticDiscReal (fun i => (b i:ℝ)) (p:ℝ) := by
    have he : quarticDiscReal (fun i => (b i:ℝ)) (p:ℝ) =
        r^12*quarticDiscReal y 1 := calc
      _ = quarticDiscReal (quarticDilation r y) (r^4*1) :=
        congrArg₂ quarticDiscReal hb (by rw [mul_one,hr4])
      _ = _ := quartic_disc_dilation r y 1
    rw [he]
    exact mul_pos (pow_pos hr _) (quartic_positive_discriminant hy')
  refine ⟨hd,?_⟩
  let F := steinbergCharPoly 4 b (p:ℤ)
  have hFm : F.Monic := quartic_monic b (p:ℤ)
  have hFd : F.natDegree=4 := quartic_natDegree b (p:ℤ)
  have hFno (x : ℝ) : (F.map (Int.castRingHom ℝ)).eval x≠0 := by
    have hval : (F.map (Int.castRingHom ℝ)).eval x =
        r^4*(steinbergCharPoly 4 y 1).eval (x/r) := by
      have hs : F.map (Int.castRingHom ℝ)=steinbergCharPoly 4 (quarticDilation r y) (r^4*1) := by
        rw [quartic_map]
        change steinbergCharPoly 4 (fun i => (b i:ℝ)) (p:ℝ)=_
        rw [hb,mul_one,hr4]
      rw [hs]
      conv_lhs => rw [show x=r*(x/r) by field_simp [hr.ne']]
      exact quartic_eval_dilation r y 1 (x/r)

    exact fun h => (mul_pos (pow_pos hr _) (quartic_eval_positive hy' (x/r))).ne' (hval ▸ h)
  have hFnounit (z : ℂ) (hz : ‖z‖=1) : (F.map (Int.castRingHom ℂ)).eval z≠0 := by
    intro hzero
    let v := z/(r:ℂ)
    have hv : (steinbergCharPoly 4 (fun i => (y i:ℂ)) 1).eval v=0 := by
      have hbC : (fun i => (b i:ℂ))=quarticDilation (r:ℂ) (fun i => (y i:ℂ)) := by
        funext i
        have h := congrFun hb i
        fin_cases i
        · change (b 0:ℝ)=r*y 0 at h
          change (b 0:ℂ)=(r:ℂ)*(y 0:ℂ)
          exact_mod_cast h
        · change (b 1:ℝ)=r^2*y 1 at h
          change (b 1:ℂ)=(r:ℂ)^2*(y 1:ℂ)
          exact_mod_cast h
        · change (b 2:ℝ)=r^3*y 2 at h
          change (b 2:ℂ)=(r:ℂ)^3*(y 2:ℂ)
          exact_mod_cast h
      have hrC : (r:ℂ)^4=(p:ℂ) := by exact_mod_cast hr4
      have hval : (F.map (Int.castRingHom ℂ)).eval z =
        (r:ℂ)^4*(steinbergCharPoly 4 (fun i => (y i:ℂ)) 1).eval v := by
        have hs : F.map (Int.castRingHom ℂ)=steinbergCharPoly 4
            (quarticDilation (r:ℂ) (fun i => (y i:ℂ))) ((r:ℂ)^4*1) := by
          rw [quartic_map]
          change steinbergCharPoly 4 (fun i => (b i:ℂ)) (p:ℂ)=_
          rw [hbC,mul_one,hrC]
        rw [hs]
        conv_lhs => rw [show z=(r:ℂ)*v by dsimp [v]; field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']]
        exact quartic_eval_dilation _ _ 1 v

      exact (mul_eq_zero.mp (hval ▸ hzero)).resolve_left
        (pow_ne_zero _ (by exact_mod_cast hr.ne'))
    have hsm : ‖v‖<(1+3*R)⁻¹ := by
      simp only [v,norm_div,hz,Complex.norm_real,Real.norm_eq_abs,one_div]
      rw [abs_of_pos hr]
      exact (inv_lt_inv₀ hr (by positivity)).mpr hrlarge
    exact quartic_root_not_small R hR y (fun i => (norm_le_pi_norm y i).trans (hbound y hy)) v hv hsm
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hFm.isPrimitive).mp
  apply (hFm.irreducible_iff_natDegree).mpr
  refine ⟨?_,?_⟩
  · intro h
    rw [h,natDegree_one] at hFd
    omega
  · intro f g hf hg he
    by_contra! hn
    have hdeg : f.natDegree+g.natDegree=4 := by
      rw [←hf.natDegree_mul hg,he,hFd]
    have hdf : f∣F := ⟨g,he.symm⟩
    have hdg : g∣F := ⟨f,he.symm.trans (mul_comm _ _)⟩
    have hef := factor_degree_even_of_no_real_roots hf hdf hFno
    have heg := factor_degree_even_of_no_real_roots hg hdg hFno
    obtain ⟨i,hi⟩ := hef
    obtain ⟨j,hj⟩ := heg
    have hfn : f.natDegree≠0 := hn.1
    have hgn : g.natDegree≠0 := hn.2
    have hf2 : f.natDegree=2 := by omega
    have hg2 : g.natDegree=2 := by omega
    have hc : f.coeff 0*g.coeff 0=(p:ℤ) := by
      have h := congrArg (fun P : ℤ[X] => P.coeff 0) he
      simpa [F,steinbergCharPoly_four,mul_coeff_zero,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_X_pow,coeff_one] using h
    have hpZ : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hpZ.irreducible.isUnit_or_isUnit hc.symm with hu|hu
    · have hno (x : ℝ) : (f.map (Int.castRingHom ℝ)).eval x≠0 := by
        intro h
        have hF := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval x) he
        simp [Polynomial.map_mul,eval_mul,h] at hF
        exact hFno x hF.symm
      obtain ⟨z,hz,hroot⟩ := monic_quadratic_unit_root f hf hf2 hu hno
      have hF := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℂ)).eval z) he
      simp [Polynomial.map_mul,eval_mul,hroot] at hF
      exact hFnounit z hz hF.symm
    · have hno (x : ℝ) : (g.map (Int.castRingHom ℝ)).eval x≠0 := by
        intro h
        have hF := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℝ)).eval x) he
        simp [Polynomial.map_mul,eval_mul,h] at hF
        exact hFno x hF.symm
      obtain ⟨z,hz,hroot⟩ := monic_quadratic_unit_root g hg hg2 hu hno
      have hF := congrArg (fun P : ℤ[X] => (P.map (Int.castRingHom ℂ)).eval z) he
      simp [Polynomial.map_mul,eval_mul,hroot] at hF
      exact hFnounit z hz hF.symm

/-- Exact original Claim 3, interpreted as its explicit arithmetic and trigonometric assertions. -/
theorem gl4_totally_complex_elliptic_irreducibility_and_speh_positivity_holds :
    Claim.gl4_totally_complex_elliptic_irreducibility_and_speh_positivity := by
  refine ⟨⟨quartic_chamber_nonempty,quartic_chamber_open,fun _ => quartic_positive_discriminant⟩,
    quartic_irreducibility_on_compact,?_⟩
  intro κ r θ _ _ hr hθ hθπ
  exact speh_diagonal_identity κ r θ hr hθ hθπ

end TruthMines.Results.ArthurStratificationInversion
