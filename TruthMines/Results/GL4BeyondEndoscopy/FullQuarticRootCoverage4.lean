-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticChamberMoment4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitVietaChambers4
public import Mathlib.Analysis.Polynomial.CauchyBound
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.NakayamaPeriodicity

/-! # Coverage of every genuine regular coefficient tuple by a bounded root chart -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set Filter MeasureTheory
open scoped Classical BigOperators NNReal
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4→ℝ

def fullQuarticPolynomial4 {K : Type*} [CommRing K] (x : Fin 4→K) : K[X] :=
  steinbergCharPoly 4 (fun i : Fin 3=>x i.castSucc) (x 3)

theorem fullQuarticPolynomial4_injective {K : Type*} [CommRing K] :
    Function.Injective (fullQuarticPolynomial4 : (Fin 4→K)→K[X]) := by
  intro a b hab
  obtain ⟨h,h'⟩ := steinbergCharPoly4_inj hab
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact h'

def pairedQuadratic4 (τ : Bool) (a b : ℝ) : ℝ[X] :=
  let p := quadraticRootPair4 τ a b
  X^2-C p.1*X+C p.2

theorem fullQuarticVieta_poly4 (τ₁ τ₂ : Bool) (x : V4) :
    fullQuarticPolynomial4 (fullQuarticVieta4 τ₁ τ₂ x)=
      pairedQuadratic4 τ₁ (x 0) (x 1)*pairedQuadratic4 τ₂ (x 2) (x 3) := by
  unfold fullQuarticPolynomial4
  rw [steinbergCharPoly4_eq]
  simp [fullQuarticVieta4,quarticPairCoeff4,quadraticProductCoeff4,pairedQuadratic4]
  cases τ₁ <;> cases τ₂ <;> simp [quadraticRootPair4] <;> ring

theorem fullQuarticVieta_split_poly4 (x : V4) :
    fullQuarticPolynomial4 (fullQuarticVieta4 false false x)=quarticRootPolynomial4 x := by
  rw [fullQuarticVieta_poly4,quarticRootPolynomial4,Fin.prod_univ_four]
  simp [pairedQuadratic4,quadraticRootPair4]
  ring

theorem fullQuarticVieta_mixed_poly4 (a b : ℝ) (z : ℂ) :
    fullQuarticPolynomial4 (fullQuarticVieta4 false true ![a,b,z.re,|z.im|])=
      (mixedMat4 a b z).charpoly := by
  rw [fullQuarticVieta_poly4,charpoly_mixedMat4]
  simp [pairedQuadratic4,quadraticRootPair4,sq_abs]
  ring
  simp

theorem fullQuarticVieta_elliptic_poly4 (z w : ℂ) :
    fullQuarticPolynomial4 (fullQuarticVieta4 true true ![z.re,|z.im|,w.re,|w.im|])=
      (ellipticMat4 z w).charpoly := by
  rw [fullQuarticVieta_poly4,charpoly_ellipticMat4]
  simp [pairedQuadratic4,quadraticRootPair4,sq_abs]

theorem fullQuarticMap4 (x : V4) :
    (fullQuarticPolynomial4 x).map (algebraMap ℝ ℂ)=
      fullQuarticPolynomial4 (fun i=>(x i:ℂ)) := by
  exact map_steinbergCharPoly4 _ _ _

theorem quartic_rootBound4 (q : V4) (R : ℝ) (hR : 0≤R)
    (hq : q∈quarticRootBox4 R) (z : ℂ)
    (hz : Polynomial.IsRoot (fullQuarticPolynomial4 (fun i=>(q i:ℂ))) z) :
    ‖z‖≤1+R := by
  let P : ℂ[X] := fullQuarticPolynomial4 (fun i=>(q i:ℂ))
  have hm : P.Monic := steinbergCharPoly_monic (by decide) _ _
  have hd : P.natDegree=4 := steinbergCharPoly_natDegree (by decide) _ _
  have h := hz.norm_lt_cauchyBound hm.ne_zero
  have hc : P.cauchyBound≤R.toNNReal+1 := by
    rw [Polynomial.cauchyBound,hm.leadingCoeff,nnnorm_one,div_one,hd]
    apply add_le_add_left
    apply Finset.sup_le
    intro i hi
    have hi' : i<4 := Finset.mem_range.mp hi
    have hqi (i : Fin 4) : |q i| ≤R := abs_le.mpr ⟨hq.1 i,hq.2 i⟩
    interval_cases i
    all_goals rw [←NNReal.coe_le_coe,Real.coe_toNNReal R hR]
    all_goals change ‖P.coeff _‖≤R
    all_goals simp only [P,fullQuarticPolynomial4,steinbergCharPoly4_eq,coeff_add,coeff_sub,
      coeff_C_mul,coeff_X_pow,coeff_C]
    all_goals norm_num [Polynomial.coeff_X,Complex.norm_real,Real.norm_eq_abs] <;> first | exact hqi _ | simpa using hqi _
  have hh : (P.cauchyBound:ℝ)≤(R.toNNReal:ℝ)+1 := by exact_mod_cast hc
  rw [Real.coe_toNNReal R hR] at hh
  exact (show ‖z‖<(P.cauchyBound:ℝ) from h).le.trans (by linarith)

theorem rootBox_of_bounds4 (R : ℝ) (x : V4) (h : ∀ i,|x i| ≤R) :
    x∈quarticRootBox4 R :=
  ⟨fun i=>(abs_le.mp (h i)).1,fun i=>(abs_le.mp (h i)).2⟩

/-- Every genuine regular quartic with nonzero determinant belongs to one
of the five compact coefficient images. No choice of special signature
or numerical root approximation occurs. -/
theorem fullQuarticRootCoverage4 (q : V4) (R : ℝ) (hR : 0≤R)
    (hq : q∈quarticRootBox4 R) (hD : fullDisc4 q≠0) (hc : q 3≠0) :
    ∃ j : Fin 5,q∈quarticChamberVieta4 j '' quarticRootChamber4 j (1+R) := by
  let b : Fin 3→ℝ := fun i=>q i.castSucc
  let c := q 3
  obtain ⟨_,hrep,_,_,_⟩ := clause3_quarticSignature_partition (fun _=>0) b c hD hc
  let P : ℂ[X] := fullQuarticPolynomial4 (fun i=>(q i:ℂ))
  have hmap : (fullQuarticPolynomial4 q).map (algebraMap ℝ ℂ)=P := fullQuarticMap4 q
  have hroot (z : ℂ) (hh : P.IsRoot z) : ‖z‖≤1+R := quartic_rootBound4 q R hR hq z hh
  rcases hrep with ⟨hs,⟨⟨_,d,rfl⟩,hd⟩⟩|⟨hm,⟨⟨_,⟨u,v,z⟩,rfl⟩,hd⟩⟩|⟨he,⟨⟨_,⟨z,w⟩,rfl⟩,hd⟩⟩
  · let x : V4 := fun i=>(d i:ℝ)
    have hp : quarticRootPolynomial4 x=fullQuarticPolynomial4 q := by
      rwa [quarticRootPolynomial4,Fin.prod_univ_four,←charpoly_splitTorusHom4 d]
    have hi : Function.Injective x := by
      have hD' : fullDisc4 (fullQuarticVieta4 false false x)≠0 := by
        rw [show fullQuarticVieta4 false false x=q from
          fullQuarticPolynomial4_injective ((fullQuarticVieta_split_poly4 x).trans hp)]
        exact hD
      have hx : x=![x 0,x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
      have hdeq := fullQuarticDisc_split4 (x 0) (x 1) (x 2) (x 3)
      have hdeq' : fullDisc4 (fullQuarticVieta4 false false x)=(splitVandermonde4 x)^2 := by rwa [←hx] at hdeq
      rw [hdeq'] at hD'
      intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals exfalso; apply hD'; unfold splitVandermonde4; simp at hij ⊢
      all_goals first | rw [hij]; simp | rw [←hij]; simp
    obtain ⟨σ,hσ⟩ := exists_strictMono_rootPerm4 x hi
    let y : V4 := x ∘ σ
    have hy : quarticRootPolynomial4 y=fullQuarticPolynomial4 q :=
      (quarticRootPolynomial4_perm x σ).trans hp
    have hby (i : Fin 4) : |y i| ≤1+R := by
      have hz : P.IsRoot (y i:ℂ) := by
        rw [←hmap,←hy,quarticRootPolynomial4,Polynomial.map_prod]
        simp only [Polynomial.IsRoot.def,Polynomial.eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp
      simpa [Complex.norm_real,Real.norm_eq_abs] using hroot _ hz
    refine ⟨0,y,⟨rootBox_of_bounds4 _ _ hby,?_⟩,?_⟩
    · exact ⟨(hσ (by decide : (0:Fin 4)<1)).le,(hσ (by decide : (1:Fin 4)<2)).le,
        (hσ (by decide : (2:Fin 4)<3)).le⟩
    · exact fullQuarticPolynomial4_injective ((fullQuarticVieta_split_poly4 y).trans hy)
  · let a : ℝ := min (u:ℝ) (v:ℝ)
    let d : ℝ := max (u:ℝ) (v:ℝ)
    let ξ : ℂ := z.val
    let y : V4 := ![a,d,ξ.re,|ξ.im|]
    have had : a≤d := (min_le_left _ _).trans (le_max_left _ _)
    have hp : fullQuarticPolynomial4 (fullQuarticVieta4 false true y)=fullQuarticPolynomial4 q := by
      rw [show fullQuarticPolynomial4 (fullQuarticVieta4 false true y)=
        (mixedMat4 a d ξ).charpoly from fullQuarticVieta_mixed_poly4 a d ξ]
      change (mixedMat4 (u:ℝ) (v:ℝ) ξ).charpoly=fullQuarticPolynomial4 q at hd
      rw [←hd]
      rw [charpoly_mixedMat4,charpoly_mixedMat4]
      dsimp [a,d]
      rcases le_total (u:ℝ) (v:ℝ) with h|h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h]
        ring
    have hreal : ∀ r∈({a,d}:Finset ℝ),P.IsRoot (r:ℂ) := by
      intro r hr
      rw [←hmap,←hp,fullQuarticVieta_poly4]
      change Polynomial.IsRoot ((pairedQuadratic4 false a d*
        pairedQuadratic4 true ξ.re |ξ.im|).map (algebraMap ℝ ℂ)) (r:ℂ)
      rw [Polynomial.map_mul,Polynomial.IsRoot.def,Polynomial.eval_mul]
      apply mul_eq_zero.mpr
      left
      change eval (r:ℂ) ((X^2-C (a+d)*X+C (a*d):ℝ[X]).map (algebraMap ℝ ℂ))=0
      have he : (X^2-C (a+d)*X+C (a*d):ℝ[X])=(X-C a)*(X-C d) := by
        rw [map_add,map_mul]
        ring
      rw [he,Polynomial.map_mul,Polynomial.eval_mul]
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl <;> simp
    have hz : P.IsRoot ξ := by
      rw [←hmap,←hp,fullQuarticVieta_poly4]
      simp [pairedQuadratic4,quadraticRootPair4,y,Polynomial.IsRoot.def,sq_abs]
      have heq : ξ^2-(2*(ξ.re:ℂ))*ξ+((ξ.re^2+ξ.im^2:ℝ):ℂ)=0 := by
        apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
          Complex.sub_re,Complex.sub_im] <;> ring
      exact Or.inr (by simpa using heq)
    have hA : |a| ≤1+R := by simpa [Complex.norm_real,Real.norm_eq_abs] using hroot (a:ℂ) (hreal a (by simp))
    have hB : |d| ≤1+R := by simpa [Complex.norm_real,Real.norm_eq_abs] using hroot (d:ℂ) (hreal d (by simp))
    have hZ := hroot ξ hz
    have hby : y∈quarticRootBox4 (1+R) := by
      apply rootBox_of_bounds4
      intro i
      fin_cases i
      · exact hA
      · exact hB
      · exact (Complex.abs_re_le_norm ξ).trans hZ
      · change abs (abs ξ.im) ≤_
        rw [abs_abs]
        exact (Complex.abs_im_le_norm ξ).trans hZ
    have hq' : fullQuarticVieta4 false true y=q := fullQuarticPolynomial4_injective hp
    by_cases h₁ : ξ.re≤a
    · exact ⟨1,y,⟨hby,⟨h₁,had,abs_nonneg _⟩⟩,hq'⟩
    · by_cases h₂ : ξ.re≤d
      · exact ⟨2,y,⟨hby,⟨(not_le.mp h₁).le,h₂,abs_nonneg _⟩⟩,hq'⟩
      · exact ⟨3,y,⟨hby,⟨had,(not_le.mp h₂).le,abs_nonneg _⟩⟩,hq'⟩
  · let ξ : ℂ := if |z.val.im| ≤|w.val.im| then z.val else w.val
    let ω : ℂ := if |z.val.im| ≤|w.val.im| then w.val else z.val
    let y : V4 := ![ξ.re,|ξ.im|,ω.re,|ω.im|]
    have hord : |ξ.im| ≤|ω.im| := by
      dsimp [ξ,ω]
      split_ifs with h
      · exact h
      · exact (not_le.mp h).le
    have hp : fullQuarticPolynomial4 (fullQuarticVieta4 true true y)=fullQuarticPolynomial4 q := by
      rw [show fullQuarticPolynomial4 (fullQuarticVieta4 true true y)=
        (ellipticMat4 ξ ω).charpoly from fullQuarticVieta_elliptic_poly4 ξ ω]
      change (ellipticMat4 z.val w.val).charpoly=fullQuarticPolynomial4 q at hd
      rw [←hd,charpoly_ellipticMat4,charpoly_ellipticMat4]
      unfold ξ ω
      split_ifs
      · rfl
      · ring
    have hz (r : ℂ) (hr : r=ξ∨r=ω) : P.IsRoot r := by
      rw [←hmap,←hp,fullQuarticVieta_poly4]
      simp [pairedQuadratic4,quadraticRootPair4,y,Polynomial.IsRoot.def,sq_abs]
      have hroot' (r : ℂ) : r^2-(2*(r.re:ℂ))*r+((r.re^2+r.im^2:ℝ):ℂ)=0 := by
        apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
          Complex.sub_re,Complex.sub_im] <;> ring
      rcases hr with rfl|rfl
      · exact Or.inl (by simpa using hroot' ξ)
      · exact Or.inr (by simpa using hroot' ω)
    have hξ := hroot ξ (hz ξ (Or.inl rfl))
    have hω := hroot ω (hz ω (Or.inr rfl))
    have hby : y∈quarticRootBox4 (1+R) := by
      apply rootBox_of_bounds4
      intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm ξ).trans hξ
      · change abs (abs ξ.im) ≤_
        rw [abs_abs]
        exact (Complex.abs_im_le_norm ξ).trans hξ
      · exact (Complex.abs_re_le_norm ω).trans hω
      · change abs (abs ω.im) ≤_
        rw [abs_abs]
        exact (Complex.abs_im_le_norm ω).trans hω
    exact ⟨4,y,⟨hby,⟨abs_nonneg _,hord⟩⟩,fullQuarticPolynomial4_injective hp⟩

end TruthMines.Results.GL4BeyondEndoscopy
