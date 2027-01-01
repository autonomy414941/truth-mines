/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFields5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

lemma nativeZeroTime_flat_family_bound5 {ι : Type*} [Fintype ι]
    (S : CompactT2HorizonShell3) {f : ι→Vec5→ℝ}
    (hf : ∀ i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (f i)) (m : ℕ) :
    ∃ C≥1,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→∀ i,|f i x|≤C*|S.r_fn (proj4 x)|^m := by
  classical
  choose C hC hb using fun i=>nativeZeroTime_flat_bound5 S (hf i) m
  let K:=1+∑ i,C i
  refine ⟨K,by unfold K; linarith [show 0≤∑ i,C i from Finset.sum_nonneg fun i _=>hC i],?_⟩
  intro x hx ht i
  have hi : C i≤K:=(Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)).trans
    (by unfold K; linarith)
  exact (hb i x hx ht).trans (mul_le_mul_of_nonneg_right hi (by positivity))

def nativeScaledReferenceBase4 (S : CompactT2HorizonShell3) (g : Sym2Field5) (a b : ℝ)
    (i : Fin 5) (X : Vec4) : Vec4 :=
  Fin.cases (-(collingFactor4 S g X) • stationaryTorusGen4 a b X)
    (fun j=>S.r_fn X • nativeReferenceSpatialDirection4 S g (basisVec4 j) X) i

lemma nativeScaledReferenceBase_eq4 {X : Vec4} (hx : X∈nativeSignedShell4 S) (i : Fin 5) :
    nativeScaledReferenceBase4 S g Ω₁ Ω₂ i X=S.r_fn X • nativeReferenceBase4 S g Ω₁ Ω₂ i X := by
  refine Fin.cases ?_ (fun j=>?_) i
  · rw [nativeReferenceBase_zero4]
    unfold nativeScaledReferenceBase4
    simp only [Fin.cases_zero,smul_smul]
    congr 1
    unfold calR4
    field_simp [hx.2,(collingFactor4_pos S g X).ne']
  · rw [nativeReferenceBase_succ4]
    rfl

lemma nativeScaledReferenceBase_smooth4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i : Fin 5) :
    ContDiffOn ℝ ∞ (nativeScaledReferenceBase4 S g Ω₁ Ω₂ i) S.U_shell := by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact ((contDiffOn_collingFactor4 D).neg.smul (stationaryTorusGen4_smooth5 Ω₁ Ω₂).contDiffOn)
  · exact S.smooth_r.smul (nativeReferenceSpatialDirection_smooth4 D (basisVec4 j))

lemma nativeTensorFibre_norm_le_of_components5 {n : ℕ} (u : NativeTensorFibre5 n) {C : ℝ}
    (hC : 0≤C) (h : ∀ p,|u p|≤C) : ‖u‖≤Real.sqrt (5*5^n)*C := by
  let T:=fun k i=>u (k,i)
  have he : packNativeTensor5 T=u:=by ext p; rfl
  rw [←he]
  exact nativePackedTensor_norm_abs_le5 T hC (fun k i=>h (k,i))

/-- The full singular reference derivative of any ambient-flat
mixed tensor remains flat in every power of the radius. This uses
actual rescaled temporal/spatial vector fields and the actual
zero-order spin, not assumed decay of an unbounded frame. -/
theorem nativeFlat_frame_jet_decay4 {n : ℕ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun z=>T z k i)) (m : ℕ) :
    ∃ C≥0,∀ X∈nativeSignedShell4 S,|S.r_fn X|<min 1 (S.r₀/2)→
      let u:=fun X=>packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X)) (T (embed4_5 0 X)))
      ‖u X‖≤C*|S.r_fn X|^m ∧
      ∀ i : Fin 5,‖nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
        (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) u X‖≤C*|S.r_fn X|^m := by
  classical
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let u:=fun X=>packNativeTensor5 (frameTensor (F (embed4_5 0 X)) (T (embed4_5 0 X)))
  choose Q hQ hEq using fun p : NativeTensorIndex5 n=>nativeStationaryBoostFlat_extension5 D hT p.1 p.2
  obtain ⟨C₀,hC₀,h0⟩:=nativeZeroTime_flat_family_bound5 S hQ (m+1)
  obtain ⟨C₁,hC₁,h1⟩:=nativeZeroTime_flat_family_bound5 S
    (f:=fun pj : NativeTensorIndex5 n×Fin 4=>pderiv5 pj.2.succ (Q pj.1))
    (fun pj=>(hQ pj.1).pderiv S.isOpen_collarDomain5 pj.2.succ) (m+1)
  let V:=nativeScaledReferenceBase4 S g Ω₁ Ω₂
  obtain ⟨C₂,hC₂,h2⟩:=nativeSliceFamily_compact_bound4 S
    (f:=fun ij : Fin 5×Fin 4=>fun X=>V ij.1 X ij.2)
    (fun ij=>((proj4CLM ij.2).contDiff.comp_contDiffOn (nativeScaledReferenceBase_smooth4 D ij.1)).continuousOn)
  obtain ⟨C₃,hC₃,h3⟩:=nativeZeroTime_slice_compact_bound4 S (contDiffOn_collingFactor4 D).continuousOn
  let d := Real.sqrt (5*5^n)
  let K:=nativeTensorSlotCLM5 (n:=n) (nativeRotationGenerator5 Ω₁ Ω₂)
  let C:=d*C₀+d*(4*C₂*C₁)+C₃*‖K‖*(d*C₀)
  have hd:0≤d:=Real.sqrt_nonneg _
  have hC:0≤C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro X hx hr
  change ‖u X‖≤_∧_
  let x:=embed4_5 0 X
  let r:=|S.r_fn X|
  have hr0:0<r:=abs_pos.mpr hx.2
  have hr1:r≤1:=(hr.trans_le (min_le_left _ _)).le
  have hr2:r<S.r₀/2:=hr.trans_le (min_le_right _ _)
  have hxsub:x∈S.subcollarSet5 (S.r₀/2):=by
    exact ⟨(nativeSignedShell_embed_nonzero5 S g hx).1,by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact hr2⟩
  have hx0:x 0=0:=embed4_5_zero _ _
  have hb0 (p : NativeTensorIndex5 n) : |Q p x|≤C₀*r^(m+1):=by
    simpa only [x,proj4_embed4_5] using h0 x hxsub hx0 p
  have hb1 (p : NativeTensorIndex5 n) (j : Fin 4) : |pderiv5 j.succ (Q p) x|≤C₁*r^(m+1):=by
    simpa only [x,proj4_embed4_5] using h1 x hxsub hx0 (p,j)
  have heq (p : NativeTensorIndex5 n) : u X p=Q p x:=(hEq p x (nativeSignedShell_embed_nonzero5 S g hx)).symm
  have hu0 : ‖u X‖≤d*(C₀*r^(m+1)):=
    nativeTensorFibre_norm_le_of_components5 (u X) (by positivity) (fun p=>by rw [heq p]; exact hb0 p)
  have hpwr : r^(m+1)≤r^m:=by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1
  have hu_m : ‖u X‖≤d*C₀*r^m:=by
    exact hu0.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left hpwr (by positivity))
  constructor
  · exact hu_m.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [show 0≤d*(4*C₂*C₁) by positivity,show 0≤C₃*‖K‖*(d*C₀) by positivity]) (by positivity))
  · intro i
    let z:=nativeBundleDirectional4 (nativeReferenceBase4 S g Ω₁ Ω₂ i)
      (nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i) u X
    have huS : ContDiffOn ℝ ∞ u (nativeSignedShell4 S):=
      (nativePackedTensor_smooth5 (frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
        (fun _ hy=>nativeStationaryBoost_det_ne5 D hy) (fun k i=>(hT k i).1.mono fun _ hy=>hy.1))).comp
          embedSection_smooth.contDiffOn (fun _ hy=>nativeSignedShell_embed_nonzero5 S g hy)
    have huD: DifferentiableAt ℝ u X:=((huS.contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))
    have hdEq (p : NativeTensorIndex5 n) (v : Vec4) :
        fderiv ℝ u X v p=∑ j : Fin 4,v j*pderiv5 j.succ (Q p) x := by
      rw [nativeTensorFibre_fderiv_apply5 huD]
      have hev : (fun Y=>u Y p)=ᶠ[𝓝 X] (fun Y=>Q p (embed4_5 0 Y)) := by
        filter_upwards [(nativeSignedShell_open4 S).mem_nhds hx] with Y hY
        exact (hEq p _ (nativeSignedShell_embed_nonzero5 S g hY)).symm
      rw [hev.fderiv_eq,nativeReferenceSlice_fderiv5 (((hQ p).1.contDiffAt
        (S.isOpen_collarDomain5.mem_nhds hxsub.1)).differentiableAt (by simp))]
    have hDnorm : ‖fderiv ℝ u X (V i X)‖≤d*(4*C₂*C₁*r^(m+1)) := by
      apply nativeTensorFibre_norm_le_of_components5 _ (by positivity)
      intro p
      rw [hdEq]
      have hs:=nativeAbs_sum_small (ι:=Fin 4) (C:=C₂) (r:=C₁*r^(m+1))
        (x:=fun j=>V i X j*pderiv5 j.succ (Q p) x)
        (fun j=>by simpa only [mul_assoc] using nativeAbs_mul_small (by linarith : 0≤C₂) (h2 X hx.1 hr2 (i,j)) (hb1 p j))
      norm_num at hs
      exact hs.trans_eq (by ring)
    have hSpin : ‖S.r_fn X • nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i X (u X)‖≤
        C₃*‖K‖*(d*C₀*r^(m+1)) := by
      refine Fin.cases ?_ (fun j=>?_) i
      · rw [nativeReferenceSpin_zero4,_root_.smul_apply,smul_smul,
          show S.r_fn X*(calR4 S g X)⁻¹=collingFactor4 S g X by
            unfold calR4; field_simp [hx.2,(collingFactor4_pos S g X).ne'],norm_smul,Real.norm_eq_abs]
        change |collingFactor4 S g X| *‖K (u X)‖≤_
        have hk:=K.le_opNorm (u X)
        have hku := hk.trans (mul_le_mul_of_nonneg_left hu0 (norm_nonneg K))
        have h:=mul_le_mul (h3 X hx.1 hr2) hku (norm_nonneg _) (by linarith : 0≤C₃)
        exact h.trans_eq (by ring)
      · rw [nativeReferenceSpin_succ4]
        simp only [Pi.zero_apply,_root_.zero_apply,smul_zero,norm_zero]
        positivity
    have he : S.r_fn X • z=fderiv ℝ u X (V i X)+S.r_fn X •
        nativeReferenceSpin4 (n:=n) S g Ω₁ Ω₂ i X (u X) := by
      unfold z nativeBundleDirectional4
      rw [smul_add,←map_smul]
      change _=fderiv ℝ u X (nativeScaledReferenceBase4 S g Ω₁ Ω₂ i X)+_
      rw [nativeScaledReferenceBase_eq4 hx i]
    have hs: r*‖z‖≤(d*(4*C₂*C₁)+C₃*‖K‖*(d*C₀))*r^(m+1):=by
      have hn : ‖S.r_fn X • z‖=r*‖z‖:=by rw [norm_smul,Real.norm_eq_abs]
      rw [←hn,he]
      exact (norm_add_le _ _).trans ((add_le_add hDnorm hSpin).trans_eq (by ring))
    have hs' : r*‖z‖≤r*(C*r^m) := hs.trans (by
      rw [pow_succ]
      have h:=mul_le_mul_of_nonneg_right
        (show d*(4*C₂*C₁)+C₃*‖K‖*(d*C₀)≤C by unfold C; linarith [show 0≤d*C₀ by positivity])
        (show 0≤r^m*r by positivity)
      nlinarith only [h])
    by_contra h
    exact (not_lt_of_ge hs') (mul_lt_mul_of_pos_left (lt_of_not_ge h) hr0)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

