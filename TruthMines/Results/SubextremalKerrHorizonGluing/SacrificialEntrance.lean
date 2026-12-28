module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialRadiusCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.ParameterPullback

/-!
# Uniform strict expansion on the whole entrance sphere
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

lemma sac_continuous_cut (v : ℝ) : Continuous (fun p:Pt2=>mkVec4 0 v p.1 p.2) := by
  have he : (fun p:Pt2=>mkVec4 0 v p.1 p.2)=
      fun p:Pt2=>mkVec4 0 v 0 0+p.1•basisVec4 2+p.2•basisVec4 3 := by
    funext p; ext j; fin_cases j <;> simp [basisVec4_apply]
  rw [he]
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (continuous_snd.smul continuous_const)

lemma sac_cut_margin {f : Pt2→ℝ}
    (hf : ContinuousOn f {p | normSq2 p<4}) (hp : ∀ p,normSq2 p<4→0<f p) :
    ∃ d>0,∀ p,normSq2 p≤1→2*d≤f p := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
  have hn : K.Nonempty := ⟨(0,0),by norm_num [K]⟩
  have hK : K⊆{p | normSq2 p<4} := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := hp
    have hx : p.1^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) ((show 0≤p.1+1 by linarith [h₁.1]))]
    have hy : p.2^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₂.2) ((show 0≤p.2+1 by linarith [h₂.1]))]
    exact show p.1^2+p.2^2<4 by linarith
  obtain ⟨p,hpK,hmin⟩ := ((isCompact_Icc : IsCompact (Icc (-1:ℝ) 1)).prod
    (isCompact_Icc : IsCompact (Icc (-1:ℝ) 1))).exists_isMinOn hn (hf.mono hK)
  refine ⟨f p/2,half_pos (hp p (hK hpK)),?_⟩
  intro q hq
  have hx : q.1^2≤1 := by unfold normSq2 at hq; nlinarith [sq_nonneg q.2]
  have hy : q.2^2≤1 := by unfold normSq2 at hq; nlinarith [sq_nonneg q.1]
  have hm : q∈K := ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  linarith [show f p≤f q from hmin hm]

theorem sacRadius_entrance {κ : ℝ} (hκ : 0≤κ) {W : Bool→SphereWindow ℝ s}
    (h : ∀ c,(W c).source=c ∧ (W c).center=sacCenter c ∧
      (W c).f=sacrificialWave ∧ (W c).g=sacrificialWave ∧ (W c).EvenAmplitudes ∧
      (W c).A 0=0 ∧ (W c).B 0=0)
    (hamp : ∀ ε c p,normSq2 p<4→
      (W c).amplitude c ε p=ε*psiStereo2 p ∧ (W c).quadrature c ε p=0)
    (hpack : pack=sacrificialPack W (fun c=>(h c).2.1)) :
    ∀ᶠ ε : ℝ in 𝓝 0,0<ε→ ∃ d>0,∀ c p,normSq2 p<4→
      2*d≤sacRadius pack b κ c ε (mkVec4 0 (35/2) p.1 p.2) 1 := by
  have hbase (i : Fin 2) : (pack.W i).A 0=0 ∧ (pack.W i).B 0=0 := by
    rw [hpack]
    exact (h (i=1)).2.2.2.2.2
  have hs (c : Bool) := sacRadius_solution pack b hbase hκ c
  have hr (c : Bool) := sacRegular pack b hbase hκ c (k:=1) (by omega)
  have hp (c : Bool) := sacPositive pack b hbase hκ c
  have hy (c : Bool) := near_iff.mp (sacRadius_lower pack b hbase hκ c).pos
  have ht (c : Bool) := sacAngular_det_deriv pack b hbase c (sacLapse_rep (s:=s) κ c) (sacLapse_lower hκ c)
  have hcov (c : Bool) := sacRadius_stereo pack b hbase hκ c
  filter_upwards [eventually_all.mpr hs,eventually_all.mpr hr,eventually_all.mpr hp,
    eventually_all.mpr hy,eventually_all.mpr ht,eventually_all.mpr hcov] with ε hY hReg hPos hR hDet hCov hε
  have hstrict (c : Bool) (p : Pt2) (hp : normSq2 p<4) :
      0<sacRadius pack b κ c ε (mkVec4 0 (35/2) p.1 p.2) 1 := by
    apply sacRadius_strict_speed pack b hκ c (hY c) (hReg c).2
      (fun z hz=>by rw [← (hY c).projected z]; exact hR c _ (Patch.project (P:=sacPatch c) hz))
      (hPos c).1 (hPos c).2 (hDet c) p hp
    obtain ⟨d,hd,hframe⟩ := sacWindow_coverage W (fun c=>(h c).1) hε (hamp ε) c p hp
    let i : Fin 2 := if d then 1 else 0
    have hi : pack.W i=W d := by rw [hpack]; cases d <;> rfl
    let z:=mkVec4 0 (sacCenter d) p.1 p.2
    have hz : z 1=(pack.W i).center := by rw [hi,(h d).2.1]; simp [z]
    have hρ := sacWindow_center (pack.W i) (c:=c) (ε:=ε) (z:=z)
      (by rw [hi]; exact (h d).2.2.1) (by rw [hi]; exact (h d).2.2.2.1) hz
    refine ⟨sacCenter d,by cases d <;> norm_num [sacCenter],?_⟩
    apply sacAngular_shearAtCenter pack b c ε i (by simpa [z,angle] using hp) hz hρ.1
    · rw [hρ.2,hi]
      exact (show 0<(W d).amplitude c ε (angle z)+(W d).quadrature c ε (angle z)
        by simpa [z,angle] using hd).ne'
    · rw [hi]
      simpa [z,angle] using hframe
  let f (c : Bool) (p : Pt2) := sacRadius pack b κ c ε (mkVec4 0 (35/2) p.1 p.2) 1
  have hc (c : Bool) : ContinuousOn (f c) {p | normSq2 p<4} := by
    apply ((contDiffOn_pi.mp (hY c).regular 1).continuousOn).comp
      (sac_continuous_cut (35/2)).continuousOn
    intro p hp
    exact ⟨by norm_num [sacPatch],by simpa [normSq2] using hp⟩
  choose d hd hd' using fun c=>sac_cut_margin (hc c) (hstrict c)
  let D := min (d true) (d false)
  have hD : 0<D := lt_min (hd _) (hd _)
  have hD' (c : Bool) : D≤d c := by cases c; exact min_le_right _ _; exact min_le_left _ _
  refine ⟨D,hD,fun c p hp=>?_⟩
  by_cases hn : normSq2 p≤1
  · linarith [hd' c p hn,hD' c]
  · have hpos : 0<normSq2 p := by linarith
    have hτ : normSq2 (stereoTransition2 p)≤1 := by
      rw [normSq2_stereoTransition2 hpos.ne',div_le_iff₀ hpos]; linarith
    let z:=mkVec4 0 (35/2) p.1 p.2
    have hz : z∈annulusCylH4 17 21 (1/4) := by
      exact ⟨⟨by norm_num [z],by simpa [z,normSq2] using hp⟩,by simpa [z,normSq2] using
        (show 1/4<normSq2 p by linarith)⟩
    have he : f c p=f (!c) (stereoTransition2 p) := by
      have h' := congrFun (hCov c z hz) 1
      have hT : stereoTransition4 z=mkVec4 0 (35/2) (stereoTransition2 p).1 (stereoTransition2 p).2 := by
        ext j; fin_cases j <;> simp [z,stereoTransition4,stereoTransition2,normSq2]
      rw [hT] at h'
      exact h'
    change 2*D≤f c p
    rw [he]
    linarith [hd' (!c) _ hτ,hD' (!c)]

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
