/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStaticCircularCurvature
import all TruthMines.Results.KerrDeSitterUniqueness.NativeStaticCircularCurvature
public import TruthMines.Results.KerrDeSitterUniqueness.LinearizedBulkIdentity
import TruthMines.Results.KerrDeSitterUniqueness.HorizonDragging
import Mathlib.Tactic

/-! # Local static Einstein reconstruction

For the positive circular static metric the three scalar equations and
the two polynomial trace-free equations imply the actual four
coordinate Einstein equation. The diagonal cyclic entries are ordered
as the lapse exponent, followed by the axial exponent. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter Matrix
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticCircular

theorem bulkLaplacian_one_eq_staticFlatLap (f : OrbitPlane→ℝ) (z : OrbitPlane) :
    BulkVariation.laplacian 1 f z=staticFlatLap f z := by
  have hd (i : OrbitSlot) (g : OrbitPlane→ℝ) : BulkVariation.d 1 i g=orbD i g := by
    funext y
    unfold BulkVariation.d
    change fderiv ℝ g y (if i=0 then ((1:ℝ)⁻¹,0) else (0,1)) =
      fderiv ℝ g y (planarBasis i)
    fin_cases i <;> simp [planarBasis]
  simp only [BulkVariation.laplacian,BulkVariation.divergence,hd,staticFlatLap]

def staticWarpExponents (q p : OrbitPlane→ℝ) : OrbitSlot→OrbitPlane→ℝ :=
  ![fun z=>Real.log (q z)-p z,p]

def staticMetric (q p σ : OrbitPlane→ℝ) : Sym2Field4 :=
  blockLift (staticBase σ) (staticCyclic (staticWarpExponents q p))

private theorem D_log {q : OrbitPlane→ℝ} {z : OrbitPlane}
    (hq : DifferentiableAt ℝ q z) (h : q z≠0) (i : OrbitSlot) :
    orbD i (fun y=>Real.log (q y)) z = orbD i q z/q z := by
  unfold orbD
  rw [(hq.hasFDerivAt.log h).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem warp_smooth {q p : OrbitPlane→ℝ} {U : Set OrbitPlane}
    (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U) (hp : ContDiffOn ℝ ∞ p U)
    (hpos : ∀z∈U,0<q z) (i : OrbitSlot) :
    ContDiffOn ℝ ∞ (staticWarpExponents q p i) U := by
  fin_cases i
  · intro z hz
    exact (((hq.contDiffAt (hU.mem_nhds hz)).log (hpos z hz).ne').sub
      (hp.contDiffAt (hU.mem_nhds hz))).contDiffWithinAt
  · exact hp

private theorem warp_D0 {q p : OrbitPlane→ℝ} {z : OrbitPlane}
    (hq : DifferentiableAt ℝ q z) (hp : DifferentiableAt ℝ p z) (h : q z≠0)
    (i : OrbitSlot) :
    orbD i (staticWarpExponents q p 0) z = orbD i q z/q z-orbD i p z := by
  change orbD i (fun y=>Real.log (q y)-p y) z=_
  rw [D_sub (hq.log h) hp,D_log hq h]

private theorem warp_DD0 {q p : OrbitPlane→ℝ} {U : Set OrbitPlane}
    (hU : IsOpen U) (hq : ContDiffOn ℝ ∞ q U) (hp : ContDiffOn ℝ ∞ p U)
    (hpos : ∀z∈U,0<q z) {z : OrbitPlane} (hz : z∈U) (i j : OrbitSlot) :
    orbD j (orbD i (staticWarpExponents q p 0)) z =
      orbD j (orbD i q) z/q z-orbD i q z*orbD j q z/q z^2-orbD j (orbD i p) z := by
  have qs := hq.contDiffAt (hU.mem_nhds hz)
  have ps := hp.contDiffAt (hU.mem_nhds hz)
  have E : orbD i (staticWarpExponents q p 0) =ᶠ[𝓝 z]
      fun y=>orbD i q y/q y-orbD i p y := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact warp_D0 ((hq.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hp.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) (hpos y hy).ne' i
  have qd := qs.differentiableAt (by simp)
  have qdd := (D_smooth qs i).differentiableAt (by simp)
  have pdd := (D_smooth ps i).differentiableAt (by simp)
  change fderiv ℝ (orbD i (staticWarpExponents q p 0)) z (planarBasis j)=_
  rw [E.fderiv_eq]
  change orbD j (fun y=>orbD i q y/q y-orbD i p y) z=_
  have hi : DifferentiableAt ℝ (fun y=>(q y)⁻¹) z :=
    (hasDerivAt_inv (hpos z hz).ne').differentiableAt.comp z qd
  have hquo : DifferentiableAt ℝ (fun y=>orbD i q y/q y) z := by
    simp only [div_eq_mul_inv]
    exact qdd.mul hi
  rw [D_sub hquo pdd,orbD_div_at qdd qd (hpos z hz).ne']
  field_simp [(hpos z hz).ne']

private theorem metric_in_slots (q p σ : OrbitPlane→ℝ) (x : Vec4)
    (i j : CircularSlot) :
    staticMetric q p σ x (slotIndex i) (slotIndex j)=
      match i,j with
      | .inl i,.inl j=>delta i j*Real.exp (2*σ (orbitProj x))
      | .inr i,.inr j=>delta i j*Real.exp (2*staticWarpExponents q p i (orbitProj x))
      | _,_=>0 := by
  cases i <;> cases j <;> rename_i i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [staticMetric,blockLift,Matrix.submatrix_apply,staticBase,staticCyclic,Ernst.CircularNative.sym2,delta]

/-- The actual diagonal static circular metric is Einstein wherever the
scalar equations and both independent trace-free equations hold. No
extension across a vanishing density or any global topology is used. -/
theorem staticCircular_einstein_of_scalar_traceless
    {U : Set OrbitPlane} (hU : IsOpen U) (q p σ : OrbitPlane→ℝ) (κ : ℝ)
    (hq : ContDiffOn ℝ ∞ q U) (hp : ContDiffOn ℝ ∞ p U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hpos : ∀z∈U,0<q z)
    (hQ : ∀z∈U,staticFlatLap q z= -(2*κ*Real.exp (2*σ z))*q z)
    (hP : ∀z∈U,staticFlatLap p z=
        -(∑ i : OrbitSlot,orbD i q z/q z*orbD i p z)-κ*Real.exp (2*σ z))
    (hS : ∀z∈U,staticFlatLap σ z=
        (∑ i : OrbitSlot,orbD i q z/q z*orbD i p z)-
          ∑ i : OrbitSlot,(orbD i p z)^2)
    (hXX : ∀z∈U,orbD 0 (orbD 0 q) z-orbD 1 (orbD 1 q) z=
      2*(orbD 0 σ z*orbD 0 q z-orbD 1 σ z*orbD 1 q z)+
      2*(orbD 0 q z*orbD 0 p z-orbD 1 q z*orbD 1 p z)-
      2*q z*((orbD 0 p z)^2-(orbD 1 p z)^2))
    (hXY : ∀z∈U,orbD 0 (orbD 1 q) z=
      orbD 0 σ z*orbD 1 q z+orbD 1 σ z*orbD 0 q z+
      orbD 0 q z*orbD 1 p z+orbD 1 q z*orbD 0 p z-
      2*q z*orbD 0 p z*orbD 1 p z)
    (x : Vec4) (hx : orbitProj x∈U) (i j : Fin 4) :
    ricci4 (staticMetric q p σ) x i j = κ*staticMetric q p σ x i j := by
  let z:=orbitProj x
  let u:=staticWarpExponents q p
  have qn : q z≠0 := (hpos z hx).ne'
  have qs:=hq.contDiffAt (hU.mem_nhds hx)
  have ps:=hp.contDiffAt (hU.mem_nhds hx)
  have d0 (i : OrbitSlot) : orbD i (u 0) z=orbD i q z/q z-orbD i p z :=
    warp_D0 (qs.differentiableAt (by simp)) (ps.differentiableAt (by simp)) qn i
  have dd0 (i j : OrbitSlot) : orbD j (orbD i (u 0)) z=
      orbD j (orbD i q) z/q z-orbD i q z*orbD j q z/q z^2-orbD j (orbD i p) z :=
    warp_DD0 hU hq hp hpos hx i j
  have d1 (i : OrbitSlot) : orbD i (u 1) z=orbD i p z := rfl
  have dd1 (i j : OrbitSlot) : orbD j (orbD i (u 1)) z=orbD j (orbD i p) z := rfl
  have hqsum : orbD 0 (orbD 0 q) z/q z+orbD 1 (orbD 1 q) z/q z=
      -(2*κ*Real.exp (2*σ z)) := by
    have H := hQ z hx
    rw [staticFlatLap,Fin.sum_univ_two] at H
    field_simp [qn]
    linarith only [H]
  have hpEq:=hP z hx
  simp only [staticFlatLap,Fin.sum_univ_two] at hpEq
  have hsEq:=hS z hx
  simp only [Fin.sum_univ_two] at hsEq
  have hXXdiv : orbD 0 (orbD 0 q) z/q z-orbD 1 (orbD 1 q) z/q z=
      2*(orbD 0 σ z*orbD 0 q z/q z-orbD 1 σ z*orbD 1 q z/q z)+
      2*(orbD 0 q z/q z*orbD 0 p z-orbD 1 q z/q z*orbD 1 p z)-
      2*((orbD 0 p z)^2-(orbD 1 p z)^2) := by
    have H := hXX z hx
    field_simp [qn]
    linarith only [H]
  have hXYdiv : orbD 0 (orbD 1 q) z/q z=
      orbD 0 σ z*orbD 1 q z/q z+orbD 1 σ z*orbD 0 q z/q z+
      orbD 0 q z/q z*orbD 1 p z+orbD 1 q z/q z*orbD 0 p z-
      2*orbD 0 p z*orbD 1 p z := by
    have H := hXY z hx
    field_simp [qn]
    linarith only [H]
  have hcomm:=D_second_comm qs 0 1
  have hr (k l : CircularSlot) : staticRicciSlot σ u z k l=
    κ*(match k,l with
      | .inl i,.inl j=>delta i j*Real.exp (2*σ z)
      | .inr i,.inr j=>delta i j*Real.exp (2*u i z)
      | _,_=>0) := by
    have hbase (k l : OrbitSlot) :
        staticRicciSlot σ u z (.inl k) (.inl l)=
        -delta k l*staticFlatLap σ z-
          (orbD l (orbD k q) z/q z-
            orbD k σ z*(orbD l q z/q z)-orbD l σ z*(orbD k q z/q z)+
            delta k l*(∑ b : OrbitSlot,orbD b σ z*(orbD b q z/q z))-
            (orbD k q z/q z*orbD l p z+orbD l q z/q z*orbD k p z)+
            2*orbD k p z*orbD l p z) := by
      simp only [staticRicciSlot,Fin.sum_univ_two,d0,d1,dd0,dd1]
      field_simp [qn]
      ring
    have huLap (k : OrbitSlot) :
      staticFlatLap (u k) z + ∑ b : OrbitSlot,
        orbD b (u k) z*(orbD b (u 0) z+orbD b (u 1) z)=
        -κ*Real.exp (2*σ z) := by
      fin_cases k
      · change staticFlatLap (u 0) z+∑ b : OrbitSlot,
          orbD b (u 0) z*(orbD b (u 0) z+orbD b (u 1) z)=_
        simp only [staticFlatLap,Fin.sum_univ_two,d0,d1,dd0]
        calc
          _ = (orbD 0 (orbD 0 q) z/q z+orbD 1 (orbD 1 q) z/q z)-
                (orbD 0 (orbD 0 p) z+orbD 1 (orbD 1 p) z+
                  (orbD 0 q z/q z*orbD 0 p z+orbD 1 q z/q z*orbD 1 p z)) := by
                    field_simp [qn]
                    ring
          _ = _ := by rw [hqsum]; linarith only [hpEq]
      · change staticFlatLap (u 1) z+∑ b : OrbitSlot,
          orbD b (u 1) z*(orbD b (u 0) z+orbD b (u 1) z)=_
        simp only [staticFlatLap,Fin.sum_univ_two,d0,d1,dd1]
        linarith only [hpEq]
    cases k <;> cases l
    · rename_i k l
      rw [hbase]
      fin_cases k <;> fin_cases l <;> simp [delta,Fin.sum_univ_two]
      · linear_combination -hsEq-hqsum/2-hXXdiv/2
      · rw [←hcomm]
        linear_combination -hXYdiv
      · linear_combination -hXYdiv
      · linear_combination -hsEq-hqsum/2+hXXdiv/2
    · simp [staticRicciSlot]
    · simp [staticRicciSlot]
    · rename_i k l
      by_cases h:k=l
      · subst l
        simp only [staticRicciSlot,delta,ite_true,one_mul]
        rw [huLap,warpRatio,mul_sub,Real.exp_sub]
        field_simp [(Real.exp_pos (2*σ z)).ne']
      · simp [staticRicciSlot,delta,h]
  obtain ⟨k,rfl⟩:=slotIndex.surjective i
  obtain ⟨l,rfl⟩:=slotIndex.surjective j
  rw [metric_in_slots]
  unfold staticMetric
  rw [staticCircular_ricci hU hσ (warp_smooth hU hq hp hpos) x hx]
  exact hr k l

end TruthMines.Results.KerrDeSitterUniqueness.StaticCircular
