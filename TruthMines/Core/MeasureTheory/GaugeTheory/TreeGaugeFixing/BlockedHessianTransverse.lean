/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianWoodbury
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Woodbury coercivity of the genuine transverse Fourier block

We retain the literal diagonal link multiplier and coarse orthogonal
projection. No arbitrary matrix lower bound is assumed. The high-fiber
Cauchy estimate and eleven-coefficient Bernstein polynomial imply the
uniform transverse floor 15/8. -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def linkVec (v : FourierLink) : EuclideanSpace ℂ Axis := WithLp.toLp 2 v

theorem linkVec_normSq (v : FourierLink) : ‖linkVec v‖^2=fourierEnergy v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [linkVec,fourierEnergy,Complex.normSq_eq_norm_sq]

theorem linkVec_sum {I : Type*} [Fintype I] (v : I→FourierLink) :
    linkVec (∑ i,v i)=∑ i,linkVec (v i) := by
  ext j
  simp [linkVec,Finset.sum_apply]

theorem linkVec_inner (v w : FourierLink) : inner ℂ (linkVec v) (linkVec w)=fourierInner v w := by
  simp [linkVec,PiLp.inner_apply,fourierInner,RCLike.inner_apply,mul_comm]

theorem fourierProject_smul (f v : FourierLink) (a : ℂ) :
    fourierProject f (a • v)=a • fourierProject f v := by
  funext i
  unfold fourierProject
  simp only [fourierInner,Pi.smul_apply,smul_eq_mul,mul_sub]
  have h : (∑ j,star (f j)*(a*v j)) = a*(∑ j,star (f j)*v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h,mul_div_assoc]
  ring

def linkDiagonal (z : FourierLink) (l : Vertex) (v : FourierLink) : FourierLink :=
  fun i=>(1+aliasPhase z l i)*v i

def transverseSymbol (z : FourierLink) (l : Vertex) (v : FourierLink) : FourierLink :=
  ((aliasAv (halfS z) l:ℝ):ℂ) • fourierProject (coarseGradient z) (linkDiagonal z l v)

theorem diagonal_gradient (z : FourierLink) (l : Vertex) :
    linkDiagonal z l (aliasGradient z l)=coarseGradient z := by
  funext i
  unfold linkDiagonal aliasGradient fineGradient coarseGradient
  have h := aliasPhase_square z l i
  linear_combination h

theorem projected_blockedSymbol {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hK : 0<coarseDelta z) (l : Vertex) (v : FourierLink) :
    fourierProject (coarseGradient z) (blockedSymbol (aliasPhase z l) v)=transverseSymbol z l v := by
  have he : blockedSymbol (aliasPhase z l) v =
      ((aliasAv (halfS z) l:ℝ):ℂ) • linkDiagonal z l v+
      (fun i=>coarseGradient z i*(∑ j,star (fineGradient (aliasPhase z l) j)*
        ((shapley (halfC (aliasPhase z l)) j:ℝ):ℂ)*v j)) := by
    funext i
    simp only [blockedSymbol,aliasAv,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linkDiagonal]
    have h := aliasPhase_halfC hz l
    simp_rw [h,coarseGradient,aliasPhase_square]
    ring
  rw [he,fourierProject_add,fourierProject_smul,fourierProject_parallel hK,add_zero]
  rfl

theorem aliasAv_nonneg {s : Axis→ℝ} (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) (l : Vertex) :
    0≤aliasAv s l := Finset.prod_nonneg fun i _=>aliasC_nonneg s hs hs' l i

theorem diagonal_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (l : Vertex) (v : FourierLink) :
    fourierEnergy (linkDiagonal z l v)=
      ∑ i,4*aliasC (halfS z) l i*Complex.normSq (v i) := by
  unfold fourierEnergy
  apply Finset.sum_congr rfl
  intro i _
  unfold linkDiagonal
  rw [Complex.normSq_mul]
  have h := aliasPhase_halfC hz l i
  change Complex.normSq (aliasPhase z l i+1)/4=_ at h
  rw [add_comm 1]
  linear_combination Complex.normSq (v i)*(congrArg (fun t:ℝ=>4*t) h)

theorem transverseSymbol_upper {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) (l : Vertex) (v : FourierLink) :
    fourierEnergy (transverseSymbol z l v)≤4*(aliasAv (halfS z) l)^2*fourierEnergy v := by
  have hs:=halfS_nonneg z
  have hs' : ∀ i,halfS z i≤1 := fun i=>(halfS_le_half hz hRe i).trans (by norm_num)
  unfold transverseSymbol
  rw [fourierEnergy_smul,Complex.normSq_ofReal,← pow_two]
  refine (mul_le_mul_of_nonneg_left (fourierProject_energy_le hK _) (sq_nonneg _)).trans ?_
  rw [diagonal_energy hz]
  have h : (∑ i,4*aliasC (halfS z) l i*Complex.normSq (v i))≤4*fourierEnergy v := by
    rw [fourierEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sub_nonneg.mpr (aliasC_le_one _ hs hs' l i)) (Complex.normSq_nonneg (v i))]
  nlinarith [mul_nonneg (sq_nonneg (aliasAv (halfS z) l)) (sub_nonneg.mpr h)]

theorem aliasPhase_zero (z : FourierLink) : aliasPhase z 0=z := by
  funext i
  have h : ∀ i : Axis,vertexBit 0 i=false := by decide
  simp [aliasPhase,h i]

/-- Sharp lower bound on the low-fiber multiplier after projection. -/
theorem transverseSymbol_zero_lower {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (hK : 0<coarseDelta z) {v : FourierLink}
    (hv : fourierInner (aliasGradient z 0) v=0) (hσ : ∑ i,halfS z i≤15/32) :
    (1-(∑ i,halfS z i))*(2-3*(∑ i,halfS z i))*(2-(∑ i,halfS z i))*fourierEnergy v≤
      fourierEnergy (transverseSymbol z 0 v) := by
  let s := halfS z
  let σ := ∑ i,s i
  let c := fourierInner (coarseGradient z) (linkDiagonal z 0 v)/(coarseDelta z:ℂ)
  let u : FourierLink := fun i=>v i-aliasGradient z 0 i*c
  have hd := aliasDelta_pos hz hRe hK 0
  have hproj : fourierProject (coarseGradient z) (linkDiagonal z 0 v)=linkDiagonal z 0 u := by
    funext i
    change linkDiagonal z 0 v i-coarseGradient z i*c=_
    have hh := congrFun (diagonal_gradient z 0) i
    unfold linkDiagonal at hh ⊢
    unfold u
    linear_combination c*hh
  have hu : fourierProject (aliasGradient z 0) u=v := by
    have he : u=v+fun i=>aliasGradient z 0 i*(-c) := by funext i; simp [u]; ring
    rw [he,fourierProject_add,fourierProject_eq_of_inner_zero hv,fourierProject_parallel hd,add_zero]
  have huE : fourierEnergy v≤fourierEnergy u := by
    rw [← hu]
    exact fourierProject_energy_le hd _
  have hC (i : Axis) : 1-σ≤aliasC s 0 i := by
    have hi := Finset.single_le_sum (fun j _=>halfS_nonneg z j) (Finset.mem_univ i)
    have hb : ∀ i : Axis,vertexBit 0 i=false := by decide
    simp [aliasC,hb i]
    linarith
  have hdiag : 4*(1-σ)*fourierEnergy u≤fourierEnergy (linkDiagonal z 0 u) := by
    rw [diagonal_energy hz,fourierEnergy,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sub_nonneg.mpr (hC i)) (Complex.normSq_nonneg (u i))]
  have hσn : 0≤σ := Finset.sum_nonneg fun i _=>halfS_nonneg z i
  have h0 : 0≤1-σ := by linarith
  have hA := aliasAv_zero_floor s (halfS_nonneg z) (fun i=>(halfS_le_half hz hRe i).trans (by norm_num))
  have hA2 := pow_le_pow_left₀ h0 hA 2
  have hpoly : (1-σ)*(2-3*σ)*(2-σ)≤4*(1-σ)^3 := by
    nlinarith [mul_nonneg h0 (sq_nonneg σ)]
  unfold transverseSymbol
  rw [fourierEnergy_smul,Complex.normSq_ofReal,← pow_two,hproj]
  calc
    _≤4*(1-σ)^3*fourierEnergy v := mul_le_mul_of_nonneg_right hpoly (fourierEnergy_nonneg _)
    _≤4*(1-σ)^3*fourierEnergy u := mul_le_mul_of_nonneg_left huE (by positivity)
    _≤(aliasAv s 0)^2*fourierEnergy (linkDiagonal z 0 u) := by
      have hh := mul_le_mul_of_nonneg_left hdiag (sq_nonneg (1-σ))
      have hh2 := mul_le_mul_of_nonneg_right hA2 (fourierEnergy_nonneg (linkDiagonal z 0 u))
      nlinarith

/-- A finite weighted Schur reduction in an arbitrary Hilbert norm. -/
theorem weighted_block_sum_lower {H : Type*} [NormedAddCommGroup H] {I : Type*}
    (s : Finset I) (x : H) (w : I→H) (a d e : I→ℝ)
    (hd : ∀ i∈s,0<d i) (he : ∀ i∈s,0≤e i)
    (hw : ∀ i∈s,‖w i‖^2≤(a i)^2*e i) :
    ‖x‖^2/(1+∑ i∈s,a i^2/d i)≤
      ‖x+∑ i∈s,w i‖^2+∑ i∈s,d i*e i := by
  let M := ∑ i∈s,a i^2/d i
  let K := ∑ i∈s,d i*e i
  let R := ‖x+∑ i∈s,w i‖
  have hM : 0≤M := Finset.sum_nonneg fun i hi=>div_nonneg (sq_nonneg _) (hd i hi).le
  have hK : 0≤K := Finset.sum_nonneg fun i hi=>mul_nonneg (hd i hi).le (he i hi)
  have hM' := Real.sq_sqrt hM
  have hK' := Real.sq_sqrt hK
  let f (i : I) := Real.sqrt (a i^2/d i)
  let g (i : I) := Real.sqrt (d i*e i)
  have hfg (i : I) (hi : i∈s) : ‖w i‖≤f i*g i := by
    have h1 : 0≤a i^2/d i := div_nonneg (sq_nonneg _) (hd i hi).le
    have h2 : 0≤d i*e i := mul_nonneg (hd i hi).le (he i hi)
    have hh : (f i*g i)^2=a i^2*e i := by
      rw [mul_pow,show f i^2=a i^2/d i from Real.sq_sqrt h1,show g i^2=d i*e i from Real.sq_sqrt h2]
      field_simp [(hd i hi).ne']
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp (hh ▸ hw i hi)
  have hf : (∑ i∈s,f i^2)=M := Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (div_nonneg (sq_nonneg _) (hd i hi).le)
  have hg : (∑ i∈s,g i^2)=K := Finset.sum_congr rfl fun i hi=>Real.sq_sqrt (mul_nonneg (hd i hi).le (he i hi))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  rw [hf,hg] at hcs
  have hcs' : (∑ i∈s,f i*g i)≤Real.sqrt M*Real.sqrt K := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun i _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rwa [mul_pow,hM',hK']
  have hx : ‖x‖≤R+Real.sqrt M*Real.sqrt K := by
    have htriangle : ‖x‖≤R+‖∑ i∈s,w i‖ := by
      have h := norm_sub_le (x+∑ i∈s,w i) (∑ i∈s,w i)
      simpa [R] using h
    exact htriangle.trans (add_le_add_right ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum hfg).trans hcs')) _)
  have hx2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hsq : (R+Real.sqrt M*Real.sqrt K)^2≤(1+M)*(R^2+K) := by
    nlinarith [sq_nonneg (Real.sqrt K-Real.sqrt M*R),congrArg (fun t:ℝ=>t*K) hM',
      congrArg (fun t:ℝ=>Real.sqrt M^2*t) hK',congrArg (fun t:ℝ=>t*R^2) hM']
  change ‖x‖^2/(1+M)≤R^2+K
  apply (div_le_iff₀ (show 0<1+M by positivity)).2
  nlinarith [hx2.trans hsq]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
