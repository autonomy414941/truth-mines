/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicWeightedTransportPoincare
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicLeadingCommutator
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quantitative principal-energy comparison

The true angular inverse metric has a uniform positive
quadratic lower bound on a compact chart strip. A tangential
matrix error measured in the scaled basis is then controlled
by the actual generator and angular energies. The leading
principal commutator and multiplier give exactly the signed
drift defect in the paper's completion of squares.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix MeasureTheory
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/-- Compact uniform coercivity of an actual positive definite
finite matrix field. -/
theorem compact_angular_posDef_bound {K:Set E} (hK:IsCompact K)
    {Q:E→Matrix (Fin 3) (Fin 3) ℝ}
    (hQ:∀ i j,ContinuousOn (fun z=>Q z i j) K)
    (hpos:∀ z∈K,(Q z).PosDef) :
    ∃ c>0,∀ z∈K,∀ ξ:Fin 3→ℝ,c*(∑ a:Fin 3,(ξ a)^2)≤ξ⬝ᵥ(Q z*ᵥξ) := by
  let Sp:=Metric.sphere (0:Fin 3→ℝ) 1
  have hSp:IsCompact Sp:=isCompact_sphere _ _
  let F:E×(Fin 3→ℝ)→ℝ:=fun p=>p.2⬝ᵥ(Q p.1*ᵥp.2)
  have hF:ContinuousOn F (K×ˢ Sp) := by
    unfold F dotProduct Matrix.mulVec
    exact continuousOn_finset_sum univ fun i _=>
      ((ContinuousLinearMap.proj i : (Fin 3→ℝ)→L[ℝ]ℝ).continuous.continuousOn.comp
        continuous_snd.continuousOn (fun _ h=>h.2)).mul
      (continuousOn_finset_sum univ fun j _=>
        ((hQ i j).comp continuous_fst.continuousOn (fun _ h=>h.1)).mul
          ((ContinuousLinearMap.proj j : (Fin 3→ℝ)→L[ℝ]ℝ).continuous.continuousOn.comp
            continuous_snd.continuousOn (fun _ h=>h.2)))
  by_cases hne:K.Nonempty
  · have hSpne:Sp.Nonempty := ⟨fun _=>1,by
      change dist (fun _ :Fin 3=>(1:ℝ)) 0=1
      rw [dist_zero_right]
      norm_num⟩
    obtain ⟨p,hp,hmin⟩:=(hK.prod hSp).exists_isMinOn (hne.prod hSpne) hF
    have hpN:‖p.2‖=1 := by simpa [Sp,Metric.mem_sphere,dist_zero_right] using hp.2
    have hp0:p.2≠0:=by intro h;rw [h,norm_zero] at hpN;norm_num at hpN
    have hminp:0<F p:=by
      unfold F
      simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp (hpos _ hp.1)).2 hp0
    refine ⟨F p/3,by positivity,?_⟩
    intro z hz ξ
    by_cases hx:ξ=0
    · subst ξ;simp
    let n:=‖ξ‖
    have hn:0<n:=norm_pos_iff.mpr hx
    let v:Fin 3→ℝ:=n⁻¹ • ξ
    have hv:v∈Sp := by
      change dist v 0=1
      rw [dist_zero_right,show v=n⁻¹ • ξ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn]
      exact inv_mul_cancel₀ hn.ne'
    have hm:F p≤F (z,v):=hmin ⟨hz,hv⟩
    have hvEq:F (z,v)=n⁻¹^2*(ξ⬝ᵥ(Q z*ᵥξ)) := by
      change (∑ i:Fin 3,(n⁻¹*ξ i)*(∑ j:Fin 3,Q z i j*(n⁻¹*ξ j))) =
        n⁻¹^2*(∑ i:Fin 3,ξ i*(∑ j:Fin 3,Q z i j*ξ j))
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
    have hm' : F p*n^2≤ξ⬝ᵥ(Q z*ᵥξ) := by
      rw [hvEq] at hm
      have he:=mul_le_mul_of_nonneg_right hm (sq_nonneg n)
      calc
        F p*n^2 ≤ (n⁻¹^2*(ξ⬝ᵥ(Q z*ᵥξ)))*n^2 := he
        _ = _ := by field_simp
    have hξ:∑ a:Fin 3,(ξ a)^2≤3*n^2 := by
      calc
        _≤∑ _ :Fin 3,n^2 := Finset.sum_le_sum fun a _=>by
          have ha:|ξ a|≤n:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ξ a
          nlinarith only [ha,sq_abs (ξ a),mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hn.le (abs_nonneg (ξ a)))]
        _=3*n^2:=by simp
    exact (mul_le_mul_of_nonneg_left hξ (show 0≤F p/3 by positivity)).trans
      (by nlinarith only [hm'])
  · refine ⟨1,by norm_num,?_⟩
    intro z hz
    exact (hne ⟨z,hz⟩).elim

/-- In the scaled basis, all mixed matrix errors are bounded by
a finite diagonal sum of squares. -/
theorem scaled_matrix_error_bound {M:Matrix I I ℝ} {s v:I→ℝ} {ε:ℝ} (hε:0≤ε)
    (hs:∀ i,0≤s i) (hM:∀ i j,|M i j|≤ε*s i*s j) :
    |∑ i:I,∑ j:I,M i j*v j*v i|≤
      5*ε*(∑ i:I,(s i*v i)^2) := by
  have hterm (i j:I):|M i j*v j*v i|≤ε*((s j*v j)^2+(s i*v i)^2)/2 := by
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i j) (abs_nonneg (v j)))
      (abs_nonneg (v i))
    rw [abs_mul,abs_mul]
    have hh:=sq_nonneg (s i* |v i|-s j* |v j|)
    have hmul:=mul_nonneg hε hh
    have hi:s i* |v i|=|s i*v i| := by rw [abs_mul,abs_of_nonneg (hs i)]
    have hj:s j* |v j|=|s j*v j| := by rw [abs_mul,abs_of_nonneg (hs j)]
    rw [hi,hj] at hmul
    have he : ε*s i*s j* |v j| * |v i| = ε* |s i*v i| * |s j*v j| := by
      rw [←hi,←hj]
      ring
    rw [he] at h
    have hmul' : 0 ≤ ε*((s i*v i)^2 + (s j*v j)^2 -
      2* |s i*v i| * |s j*v j|) := by
      convert hmul using 1
      rw [←sq_abs (s i*v i),←sq_abs (s j*v j)]
      ring
    nlinarith only [h,hmul']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh: (∑ i:I,|∑ j:I,M i j*v j*v i|)≤
      ∑ i:I,∑ j:I,ε*((s j*v j)^2+(s i*v i)^2)/2 :=
    Finset.sum_le_sum fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _=>hterm i j)
  refine hh.trans_eq ?_
  simp only [mul_add,add_div,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,
    Finset.sum_const,Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  ring

lemma cylPrincipalEnergy_outer (P:ℝ) (μ a:E→ℝ) (Y Z:E→E) (u:E→ℝ) :
    cylPrincipalEnergy P μ a (cylMixedOuter Y Z) u=
      cylIntegral P (fun z=>μ z*a z*cylDirection Y u z*cylDirection Z u z) := by
  unfold cylPrincipalEnergy
  congr 1
  funext z
  unfold cylMixedOuter cylDirection
  calc
    _ = μ z*a z*(∑ i:I,∑ j:I,(Y z i*D i u z)*(Z z j*D j u z)) := by
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = μ z*a z*(∑ i:I,(Y z i*D i u z)*(∑ j:I,Z z j*D j u z)) := by
      congr 1
      simp only [Finset.mul_sum]
    _ = _ := by rw [←Finset.sum_mul];ring

/-- Pointwise leading quadratic identity. The full mixed matrix
terms, not a diagonal surrogate, give the exact signed drift
defect after the multiplier. -/
theorem subsonicLeading_principal_energy_pointwise (Q:Matrix I I ℝ) (K V v:E) :
    let B:=K-V
    let J:Matrix I I ℝ:=Q-Matrix.of (fun i j=>B i*B j)
    let Jlie:Matrix I I ℝ:=fun i j=>V i*B j+B i*V j
    (-2*(∑ i:I,∑ j:I,Jlie i j*v j*v i)+2*(∑ i:I,∑ j:I,J i j*v j*v i))=
      2*((∑ i:I,∑ j:I,Q i j*v j*v i)+(∑ i:I,V i*v i)^2-(∑ i:I,K i*v i)^2) := by
  intro B J Jlie
  have houter (Y Z:E) :
      (∑ i:I,∑ j:I,Y i*Z j*v j*v i)=(∑ i:I,Y i*v i)*(∑ i:I,Z i*v i) := by
    calc
      _ = ∑ i:I,(Y i*v i)*(∑ j:I,Z j*v j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
      _ = _ := by rw [Finset.sum_mul]
  have hB : (∑ i:I,B i*v i) = (∑ i:I,K i*v i)-(∑ i:I,V i*v i) := by
    simp only [B,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  simp only [J,Jlie,Matrix.sub_apply,Matrix.of_apply,mul_sub,add_mul,sub_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [houter V B,houter B V,houter B B,hB]
  ring

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
