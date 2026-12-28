module

public import TruthMines.Results.FewDistances.ThreeDistance64.CentralShape

/-! # Real consecutive central rays satisfy the certified recurrences -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

theorem tiltedTurn_scale_rays (q x y : ℝ × ℝ) (a b z z' : ℝ) :
    tiltedTurn q (a • x) (b • y) (a*z) (b*z')=a*b*tiltedTurn q x y z z' := by
  unfold tiltedTurn tiltedVector projectedArea
  change (a*x.1-a*z*q.1)*(b*y.2-b*z'*q.2)-(a*x.2-a*z*q.2)*(b*y.1-b*z'*q.1)=_
  ring

theorem normalized_gap_ge_min {d e v w : E} {a b : ℝ}
    (ha : 0<a) (hb : 0<b) (hd : d=a • v) (he : e=b • w)
    (hu : ‖d+e‖≤max ‖d‖ ‖e‖) :
    min ‖v‖ ‖w‖≤‖w-v‖ := by
  have hn (a : ℝ) (ha : 0<a) (d v : E) (hd : d=a • v) :
      a⁻¹ * ‖d‖ = ‖v‖ ∧ a⁻¹ • d=v := by
    rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul,
      smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
    exact ⟨rfl,rfl⟩
  obtain ⟨h₁,h₂⟩ := hn a ha d v hd
  obtain ⟨h₃,h₄⟩ := hn b hb e w he
  by_cases h : ‖d‖≤‖e‖
  · rw [max_eq_right h,add_comm] at hu
    have H := normalized_longer_step_gap (a := b⁻¹) (b := a⁻¹) (inv_nonneg.mpr ha.le) hu
    rw [h₂,h₃,h₄] at H
    exact (min_le_right _ _).trans H
  · rw [max_eq_left (le_of_not_ge h)] at hu
    have H := normalized_longer_step_gap (a := a⁻¹) (b := b⁻¹) (inv_nonneg.mpr hb.le) hu
    rw [h₁,h₂,h₄,norm_sub_rev] at H
    exact (min_le_left _ _).trans H

theorem AxialChart.central_pair_growth (C : AxialChart P U D)
    (B : BipyramidBalance P U D lam α β) (M : EquilateralBipyramid P U D r)
    (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤)
    {η σ : ℝ} (hη : η=1 ∨ η= -1) (hσ : σ=1 ∨ σ= -1) {d e : E}
    (hd : inCentralCone η σ (C.hexProjected (fun _ => 0) d))
    (he : inCentralCone η σ (C.hexProjected (fun _ => 0) e))
    (hu : ‖d+e‖≤max ‖d‖ ‖e‖)
    (ht : ∀ δ : ℝ,|δ|≤lam 1/max α β →
      0≤(-η*σ)*projectedArea (C.hexProjected (baseEdgeTilt 1 2 δ) d) (C.hexProjected (baseEdgeTilt 1 2 δ) e)) :
    let x := C.centralSlope η σ d
    let y := C.centralSlope η σ e
    x+(41/100)*max (1/2) (x/2+1/4)≤y ∧
      (LocalSilhouette P U D d → LocalSilhouette P U D e →
        x+(41/100)*min (2*x-1) (19/5)≤y) := by
  let a := C.centralCoeff σ d
  let b := C.centralCoeff σ e
  let x := C.centralSlope η σ d
  let y := C.centralSlope η σ e
  let z := C.centralHeight σ d
  let z' := C.centralHeight σ e
  let p := centralXY η σ x
  let q := centralXY η σ y
  let v := physicalHexLift P U D p z
  let w := physicalHexLift P U D q z'
  obtain ⟨ha,hx,_,hp,hde⟩ := C.central_shape hη hσ hd
  obtain ⟨hb,hy,_,hq,hee⟩ := C.central_shape hη hσ he
  change C.hexProjected (fun _ => 0) d=a • p at hp
  change C.hexProjected (fun _ => 0) e=b • q at hq
  change d=a • v at hde
  change e=b • w at hee
  have hCancel (l t : ℝ) (hl : l≠0) : t=l*(t/l) := by
    symm
    calc
      _ = t*(l*l⁻¹) := by rw [div_eq_mul_inv]; ring
      _ = t := by rw [mul_inv_cancel₀ hl,mul_one]
  have hz : C.height d=a*z := hCancel a _ ha.ne'
  have hz' : C.height e=b*z' := hCancel b _ hb.ne'
  have hT (δ : ℝ) (hδ : |δ|≤lam 1/max α β) :
      0≤(-η*σ)*tiltedTurn (2*δ,0) p q z z' := by
    have H := ht δ hδ
    let γ := baseEdgeTilt 1 2 δ
    have hG := baseEdgeTilt_sum 1 2 δ
    have hγ : (γ 1-γ 2,γ 0)=(2*δ,0) := by
      change ((if (1:Fin 3)=1 then δ else 0)-(if (1:Fin 3)=2 then δ else 0)-
        ((if (2:Fin 3)=1 then δ else 0)-(if (2:Fin 3)=2 then δ else 0)),
        (if (0:Fin 3)=1 then δ else 0)-(if (0:Fin 3)=2 then δ else 0))=_
      norm_num
      ring
    change 0≤(-η*σ)*projectedArea (C.hexProjected γ d) (C.hexProjected γ e) at H
    rw [C.hexProjected_as_tiltedVector γ hG,C.hexProjected_as_tiltedVector γ hG,hγ,hp,hq,hz,hz'] at H
    change 0≤(-η*σ)*tiltedTurn (2*δ,0) (a • p) (b • q) (a*z) (b*z') at H
    rw [tiltedTurn_scale_rays,show -η*σ*(a*b*tiltedTurn (2*δ,0) p q z z')=
      (a*b)*(-η*σ*tiltedTurn (2*δ,0) p q z z') by ring] at H
    exact nonneg_of_mul_nonneg_right H (mul_pos ha hb)
  have hδ := B.small_epsilon_tilt_ratio h12 hε
  have δp : 0<lam 1/max α β := (by norm_num : (0:ℝ)<23/33).trans_le hδ
  have h₁ := hT (lam 1/max α β) (by rw [abs_of_pos δp])
  have h₂ := hT (-(lam 1/max α β)) (by rw [abs_neg,abs_of_pos δp])
  have hxy : x≤y := by
    have H := hT 0 (by simpa only [abs_zero] using δp.le)
    change 0≤(-η*σ)*tiltedTurn (2*0,0) (centralXY η σ x) (centralXY η σ y) z z' at H
    rw [signed_central_tiltedTurn hη hσ] at H
    linarith only [H]
  have hgap : min ‖v‖ ‖w‖≤‖w-v‖ := normalized_gap_ge_min ha hb hde hee hu
  have step {g : ℝ} (hV : g≤‖v‖/r) (hW : g≤‖w‖/r) :
      x+(41/100)*g≤y := by
    have h' : g≤‖w-v‖/r := by
      apply (le_div_iff₀ M.pos).2
      exact (le_min ((le_div_iff₀ M.pos).1 hV) ((le_div_iff₀ M.pos).1 hW)).trans hgap
    rw [show 2*(-(lam 1/max α β))= -2*(lam 1/max α β) by ring] at h₂
    exact central_growth_from_same_sector_gap M hη hσ hδ hxy h₁ h₂ h'
  refine ⟨step (M.centralXY_weak_norm B hη hσ hx) (?_ : max (1/2) (x/2+1/4)≤‖w‖/r),?_⟩
  · exact (max_le_max le_rfl (by linarith only [hxy])).trans (M.centralXY_weak_norm B hη hσ hy)
  · intro L L'
    rw [hde] at L
    rw [hee] at L'
    exact step ((L.of_pos_smul ha).centralXY_strong_norm M B h12 hε hη hσ hx hU hD)
      ((min_le_min (by linarith only [hxy]) le_rfl).trans
        ((L'.of_pos_smul hb).centralXY_strong_norm M B h12 hε hη hσ hy hU hD))

end TruthMines.FewDistances.ThreeDistance64
