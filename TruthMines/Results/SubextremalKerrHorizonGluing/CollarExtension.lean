module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAreaJunction
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseClip

/-!
# Extending a small positive collar without changing its germ

All data are composed with a common smooth scalar map that is the
identity near the cut and remains inside that collar. This gives
globally defined time profiles for the expanding-area junction.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P Q : Patch} {s : ℕ} {f : Field X}

def collarClamp (a δ v : ℝ) :=
  a+(v-a)*(leftCut a δ v*rightCut a δ v)

lemma collarClamp_smooth (a δ : ℝ) : ContDiff ℝ ∞ (collarClamp a δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    ((leftCut_smooth a δ).mul (rightCut_smooth a δ)))

lemma collarClamp_eq {a δ v : ℝ} (hδ : 0<δ) (hv : |v-a|≤δ) :
    collarClamp a δ v=v := by
  have h := abs_le.mp hv
  unfold collarClamp
  rw [leftCut_one hδ (by linarith),rightCut_one hδ (by linarith)]
  ring

lemma collarClamp_range {a δ : ℝ} (hδ : 0<δ) (v : ℝ) :
    |collarClamp a δ v-a|≤2*δ := by
  by_cases hlo : v≤a-2*δ
  · simp [collarClamp,rightCut_zero hδ hlo,hδ.le]
  by_cases hhi : a+2*δ≤v
  · simp [collarClamp,leftCut_zero hδ hhi,hδ.le]
  have hv : |v-a|≤2*δ := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₁ : 0≤rightCut a δ v := leftCut_nonneg _ _ _
  have h₂ : rightCut a δ v≤1 := leftCut_le_one _ _ _
  have h₃ := mul_nonneg (leftCut_nonneg a δ v) h₁
  have h₄ := mul_le_mul (leftCut_le_one a δ v) h₂ h₁ zero_le_one
  unfold collarClamp
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg h₃]
  have h₅ : leftCut a δ v*rightCut a δ v≤1 := by simpa using h₄
  exact (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)).trans (by simpa using hv)

lemma collarClamp_maps {a δ : ℝ} (hδ : 0<δ) (hlo : P.lo<a-2*δ) (hhi : a+2*δ<P.hi) :
    MapsTo (collarClamp a δ) (Ioo Q.lo Q.hi) (Ioo P.lo P.hi) := by
  intro v _
  have h := abs_le.mp (collarClamp_range (a:=a) hδ v)
  exact ⟨by linarith,by linarith⟩

lemma Rep.extendCollar (h : Rep P s f) (hc : P.chart=Q.chart)
    {a δ : ℝ} (hδ : 0<δ) (hlo : P.lo<a-2*δ) (hhi : a+2*δ<P.hi) :
    Rep Q s (fun x z=>f x (generatorChange (collarClamp a δ) z)) :=
  h.timeCompose hc (collarClamp_smooth a δ) (collarClamp_maps hδ hlo hhi)

theorem Rep.positiveNearCut (hf : Rep P s f) {a : ℝ} (ha : a∈Ioo P.lo P.hi)
    (hbase : CutLower P.chart (onCut (fun _=>a) f)) :
    ∃ δ>0, P.lo<a-2*δ ∧ a+2*δ<P.hi ∧
      ∃ d>0,∀ᶠ x in 𝓝 0,∀ z∈P.face,|z 1-a|≤2*δ→d≤f x z := by
  obtain ⟨d,hd,hcut⟩ := hbase
  obtain ⟨U,hU,he⟩ := hf
  let η := d/(2*(sphereSupConst+1))
  have hη : 0<η := div_pos hd (by linarith [sphereSupConst_nonneg])
  have ht : ∀ᶠ q : X×ℝ in 𝓝 (0,a),‖U q-U (0,a)‖<η := by
    have hcont : Continuous (fun q=>‖U q-U (0,a)‖) := (hU.continuous.sub continuous_const).norm
    have hh : ‖U (0,a)-U (0,a)‖=0 := by simp
    exact hcont.continuousAt.eventually (hh.symm ▸ gt_mem_nhds hη)
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp ht
  let δ := min (ρ/8) (min ((a-P.lo)/8) ((P.hi-a)/8))
  have hδ : 0<δ := lt_min (by positivity) (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hδρ : δ≤ρ/8 := min_le_left _ _
  have hδL : δ≤(a-P.lo)/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδR : δ≤(P.hi-a)/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,by linarith,by linarith,d/2,half_pos hd,?_⟩
  have hnx : ∀ᶠ x : X in 𝓝 0,‖x‖<ρ/2 := by
    have hc : Continuous (fun x:X=>‖x‖) := continuous_norm
    have ht : Tendsto (fun x:X=>‖x‖) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using hc.continuousAt (x:=0)
    exact ht.eventually (gt_mem_nhds (half_pos hρ))
  filter_upwards [hnx,near_iff.mp he] with x hx hrep z hz hv
  let p:=angle z
  let z₀:=mkVec4 0 a p.1 p.2
  have hz₀ : z₀∈P.face := ⟨⟨by simpa [z₀] using ha,by simpa [z₀,p,angle,normSq2] using hz.1.2⟩,by simp [z₀]⟩
  have hdist : (x,z 1)∈Metric.ball (0,a) ρ := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_zero_right,Real.dist_eq,max_lt_iff]
    exact ⟨by linarith,by linarith⟩
  have hnorm := hball hdist
  have hval : f 0 z₀=eval (by omega) P.chart p (U (0,a)) := by
    simpa [z₀,p,angle,read] using (near_iff.mp he).self_of_nhds z₀ hz₀
  have hs : f 0 z₀-f x z=eval (by omega) P.chart p (U (0,a)-U (x,z 1)) := by
    rw [hval,hrep z hz,read,map_sub]
  have heval : |f 0 z₀-f x z|≤sphereSupConst*‖U (0,a)-U (x,z 1)‖ := by
    rw [hs,eval_apply]
    exact abs_evalChartH_le_sphereSupConst (by omega) _ _ _
  rw [norm_sub_rev] at heval
  have hbound : sphereSupConst*‖U (x,z 1)-U (0,a)‖<d/2 := by
    calc
      _ ≤ (sphereSupConst+1)*‖U (x,z 1)-U (0,a)‖ := by gcongr; linarith
      _ < (sphereSupConst+1)*η := mul_lt_mul_of_pos_left hnorm (by linarith [sphereSupConst_nonneg])
      _ = d/2 := by unfold η; field_simp [show sphereSupConst+1≠0 by linarith [sphereSupConst_nonneg]]
  have hcut' : d≤f 0 z₀ := hcut.self_of_nhds p hz.1.2
  linarith [(abs_lt.mp (heval.trans_lt hbound)).2]

end TruthMines.SubextremalKerrHorizonGluing.Collar
