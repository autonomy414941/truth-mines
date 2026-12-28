/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianAxisNumerator5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma orbitGenerator4_mutual_orth (q : Vec4) :
    @inner ℝ Vec4 _ (orbitGenerator4 0 q) (orbitGenerator4 1 q)=0 := by
  rw [orbitGenerator4_coord,orbitGenerator4_coord]
  simp [PiLp.inner_apply,Fin.sum_univ_four,mkVec4]

/-- Conversion from the chart derivative in the two angular coordinates
to the genuine ambient infinitesimal action. -/
lemma chartTorus_derivative_eq (S : CompactT2HorizonShell3) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ) (i : Fin 2) :
    (WithLp.equiv 2 (Fin 4→ℝ)).symm
      (fun k => pderiv3 i.succ (fun z => S.chart (z 0) (z 1) (z 2) k) (mkVec3 y a b))=
    orbitGenerator4 i (S.chart y a b) := by
  obtain ⟨h1,h2⟩ := chart_pderiv3_one_two_eq_torusGen S hy a b 0
  have he (v : Vec4) : proj4 (embed4_5 0 v)=v := proj4_embed4_5 _ _
  fin_cases i
  · have h := congr_arg proj4 h1
    rw [he] at h
    rw [orbitGenerator4_coord]
    simpa [proj4,torusGen1_5,mkVec5,mkVec4,embed4_5] using h
  · have h := congr_arg proj4 h2
    rw [he] at h
    rw [orbitGenerator4_coord]
    simpa [proj4,torusGen2_5,mkVec5,mkVec4,embed4_5] using h

lemma chartDy_orbit_orth (S : CompactT2HorizonShell3) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ) (i : Fin 2) :
    @inner ℝ Vec4 _ (S.chartDy y a b) (orbitGenerator4 i (S.chart y a b))=0 := by
  let q := S.chart y a b
  let ω₁ : ℝ := if i=0 then 1 else 0
  let ω₂ : ℝ := if i=1 then 1 else 0
  have hq := S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ a b
  have hd : DifferentiableAt ℝ S.y_fn (rotT2_4 ((0:ℝ)*ω₁) ((0:ℝ)*ω₂) q) := by
    simpa [rotT2_4_zero] using
      (S.smooth_y.contDiffAt (S.isOpen_shell.mem_nhds hq.1)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_rotT2_4_path ω₁ ω₂ q 0)
  simp only [zero_mul,rotT2_4_zero] at hh
  have he : (fun t : ℝ => S.y_fn (rotT2_4 (t*ω₁) (t*ω₂) q))=fun _ => S.y_fn q :=
    funext fun _ => S.rot_invariant_y _ _ q hq.1
  change HasDerivAt (fun t : ℝ => S.y_fn (rotT2_4 (t*ω₁) (t*ω₂) q)) _ 0 at hh
  rw [he] at hh
  have hz : fderiv ℝ S.y_fn q (orbitGenerator4 i q)=0 :=
    hh.unique (hasDerivAt_const (0:ℝ) (S.y_fn q))
  let Y : Vec4 := (WithLp.equiv 2 (Fin 4→ℝ)).symm (fun i => pderiv4 i S.y_fn q)
  have hfd (v : Vec4) : fderiv ℝ S.y_fn q v=@inner ℝ Vec4 _ Y v := by
    conv_lhs => rw [vec4_eq_sum_basis v]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
      Y,pderiv4,Coordinate.partialAlong]
    exact sum_congr rfl fun _ _ => rfl
  have hdy : S.chartDy y a b=(1/(S.c_mer*(1-y^2))) • Y :=
    S.chartDy_eq_gradY y hy a b
  rw [hdy]
  change @inner ℝ Vec4 _ ((1/(S.c_mer*(1-y^2))) • Y) (orbitGenerator4 i q)=0
  rw [real_inner_smul_left,←hfd,hz,mul_zero]

lemma chartDy_normSq (S : CompactT2HorizonShell3) {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1)
    (a b : ℝ) :
    @inner ℝ Vec4 _ (S.chartDy y a b) (S.chartDy y a b)=1/(S.c_mer*(1-y^2)) := by
  have hq := S.chart_mem_section y ⟨hy.1.le,hy.2.le⟩ a b
  have hg := S.gradY_norm_sq _ hq.1 hq.2
  rw [S.chart_y_fn _ ⟨hy.1.le,hy.2.le⟩] at hg
  have hdy : S.chartDy y a b=(1/(S.c_mer*(1-y^2))) •
      ((WithLp.equiv 2 (Fin 4→ℝ)).symm fun j => pderiv4 j S.y_fn (S.chart y a b)) :=
    S.chartDy_eq_gradY y hy a b
  rw [hdy,real_inner_smul_left,real_inner_smul_right]
  have he : @inner ℝ Vec4 _
      ((WithLp.equiv 2 (Fin 4→ℝ)).symm fun j => pderiv4 j S.y_fn (S.chart y a b))
      ((WithLp.equiv 2 (Fin 4→ℝ)).symm fun j => pderiv4 j S.y_fn (S.chart y a b))=
      S.c_mer*(1-y^2) := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    convert hg using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change pderiv4 i S.y_fn (S.chart y a b)*pderiv4 i S.y_fn (S.chart y a b)=_
    ring
  rw [he]
  have hpos : 0<S.c_mer*(1-y^2) := mul_pos S.hc_mer (by nlinarith [mul_pos (show 0<1+y by linarith [hy.1]) (show 0<1-y by linarith [hy.2])])
  field_simp

/-- Euclidean area factor: the exact product of the two circle radii
vanishes to order two in the signed meridian angle. -/
lemma orbitNormProduct_eq_surfaceJac (S : CompactT2HorizonShell3) {y : ℝ}
    (hy : y∈Ioo (-1:ℝ) 1) (a b : ℝ) :
    ‖orbitGenerator4 0 (S.chart y a b)‖^2*‖orbitGenerator4 1 (S.chart y a b)‖^2=
      S.c_mer*(1-y^2)*(S.surfJac y)^2 := by
  let q := S.chart y a b
  let d : Fin 3→Vec4 := fun i => (WithLp.equiv 2 (Fin 4→ℝ)).symm
    (fun k => pderiv3 i (fun z => S.chart (z 0) (z 1) (z 2) k) (mkVec3 y a b))
  let E : Matrix (Fin 3) (Fin 3) ℝ := fun i j => @inner ℝ Vec4 _ (d i) (d j)
  have hdet : E.det=(S.surfJac y)^2 := by
    have hd := S.surfJac_belt_eq y hy a b
    change Matrix.det ((fun i j : Fin 3 => @inner ℝ Vec4 _ (![d 0,d 1,d 2] i) (![d 0,d 1,d 2] j)) :
      Matrix (Fin 3) (Fin 3) ℝ)=(S.surfJac y)^2 at hd
    have he : (![d 0,d 1,d 2] : Fin 3→Vec4)=d := by ext i; fin_cases i <;> rfl
    simpa [he,E] using hd
  have hd0 : d 0=S.chartDy y a b := rfl
  have hd1 : d 1=orbitGenerator4 0 q := chartTorus_derivative_eq S hy a b 0
  have hd2 : d 2=orbitGenerator4 1 q := chartTorus_derivative_eq S hy a b 1
  have h01 : @inner ℝ Vec4 _ (d 0) (d 1)=0 := by rw [hd0,hd1,chartDy_orbit_orth S hy]
  have h02 : @inner ℝ Vec4 _ (d 0) (d 2)=0 := by rw [hd0,hd2,chartDy_orbit_orth S hy]
  have h12 : @inner ℝ Vec4 _ (d 1) (d 2)=0 := by rw [hd1,hd2,orbitGenerator4_mutual_orth]
  have h10 : @inner ℝ Vec4 _ (d 1) (d 0)=0 := by rw [real_inner_comm,h01]
  have h20 : @inner ℝ Vec4 _ (d 2) (d 0)=0 := by rw [real_inner_comm,h02]
  have h21 : @inner ℝ Vec4 _ (d 2) (d 1)=0 := by rw [real_inner_comm,h12]
  rw [Matrix.det_fin_three] at hdet
  simp only [E,h01,h02,h12,h10,h20,h21,zero_mul,mul_zero,add_zero,sub_zero] at hdet
  rw [hd0,hd1,hd2,chartDy_normSq S hy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hdet
  have hpos : 0<S.c_mer*(1-y^2) := mul_pos S.hc_mer (by nlinarith [mul_pos (show 0<1+y by linarith [hy.1]) (show 0<1-y by linarith [hy.2])])
  have he : 1/(S.c_mer*(1-y^2))*‖orbitGenerator4 0 q‖^2*‖orbitGenerator4 1 q‖^2=
      (‖orbitGenerator4 0 q‖^2*‖orbitGenerator4 1 q‖^2)/(S.c_mer*(1-y^2)) := by ring
  rw [he] at hdet
  have hdet' := (div_eq_iff hpos.ne').mp hdet
  simpa [q,mul_comm,mul_left_comm,mul_assoc] using hdet'

lemma orbitNormProduct_meridian (S : CompactT2HorizonShell3) {α : ℝ}
    (hα : α∈Icc (0:ℝ) Real.pi) :
    ‖orbitGenerator4 0 (S.meridianArc α)‖^2*‖orbitGenerator4 1 (S.meridianArc α)‖^2 =
      S.c_mer*(Real.sin α)^2*(S.surfJac (Real.cos α))^2 := by
  have h : Set.EqOn
      (fun α => ‖orbitGenerator4 0 (S.meridianArc α)‖^2*‖orbitGenerator4 1 (S.meridianArc α)‖^2)
      (fun α => S.c_mer*(Real.sin α)^2*(S.surfJac (Real.cos α))^2) (Ioo 0 Real.pi) := by
    intro t ht
    change ‖orbitGenerator4 0 (S.meridianArc t)‖^2*‖orbitGenerator4 1 (S.meridianArc t)‖^2 =
      S.c_mer*(Real.sin t)^2*(S.surfJac (Real.cos t))^2
    rw [S.meridianArc_eq_chart t ⟨ht.1.le,ht.2.le⟩]
    have hcos : Real.cos t∈Ioo (-1:ℝ) 1 := by
      constructor
      · simpa [Real.cos_pi] using Real.strictAntiOn_cos ⟨ht.1.le,ht.2.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ ht.2
      · simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨ht.1.le,ht.2.le⟩ ht.1
    rw [orbitNormProduct_eq_surfaceJac S hcos,show 1-Real.cos t^2=Real.sin t^2 by linarith [Real.sin_sq_add_cos_sq t]]
  have hL : Continuous (fun α => ‖orbitGenerator4 0 (S.meridianArc α)‖^2*‖orbitGenerator4 1 (S.meridianArc α)‖^2) :=
    (((orbitGenerator4_smooth 0).continuous.comp S.smooth_meridianArc.continuous).norm.pow 2).mul
      (((orbitGenerator4_smooth 1).continuous.comp S.smooth_meridianArc.continuous).norm.pow 2)
  have hR : Continuous (fun α => S.c_mer*(Real.sin α)^2*(S.surfJac (Real.cos α))^2) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).mul ((S.cont_surfJac.comp Real.continuous_cos).pow 2)
  have hh := h.closure hL hR
  rw [closure_Ioo Real.pi_pos.ne] at hh
  exact hh hα

lemma orbitGenerator_collapsed_at_endpoint (S : CompactT2HorizonShell3) {α : ℝ}
    (hα : α∈Icc (0:ℝ) Real.pi) (hs : Real.sin α=0) :
    orbitGenerator4 0 (S.meridianArc α)=0 ∨ orbitGenerator4 1 (S.meridianArc α)=0 := by
  have h := orbitNormProduct_meridian S hα
  rw [hs,zero_pow (by decide : 2≠0),mul_zero,zero_mul] at h
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
