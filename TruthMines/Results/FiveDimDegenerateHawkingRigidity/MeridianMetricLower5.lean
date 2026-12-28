/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.MeridianOrbitVolume5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- Uniform lower bound of the genuine spatial metric on the compact
unit tangent bundle. No chart inverse or nonvanishing angular radius
is used at an axis. -/
lemma sectionMetric_uniform_lower {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂) :
    ∃ c>0, ∀ q∈S.crossSectionSet3, ∀ v : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) v=0 →
      c*‖v‖^2≤quadForm5 (g (embed4_5 0 q)) (embed4_5 0 v) := by
  let B := S.crossSectionSet3 ×ˢ Metric.sphere (0:Vec4) 1
  let tangent := fun p : Vec4×Vec4 => @inner ℝ Vec4 _ (S.gradR4 p.1) p.2
  let K := B ∩ tangent ⁻¹' {0}
  have hB : IsCompact B := (compact_crossSection S).prod (isCompact_sphere _ _)
  have ht : ContinuousOn tangent B :=
    ((S.contDiffOn_gradR4.continuousOn.comp continuousOn_fst fun _ h => h.1.1).inner continuousOn_snd)
  have hK : IsCompact K := by
    have hc := ht.preimage_isClosed_of_isClosed (t:={0}) hB.isClosed isClosed_singleton
    exact hB.of_isClosed_subset hc (fun _ h => h.1)
  let F := fun p : Vec4×Vec4 => quadForm5 (g (embed4_5 0 p.1)) (embed4_5 0 p.2)
  have hF : ContinuousOn F K := by
    have hB' : ContinuousOn F B := by
      unfold F quadForm5
      simp_rw [spatialG4_pair_eq]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      exact (((spatialG4_smooth D.vacuum i j).continuousOn.comp continuousOn_fst
        (fun _ h => h.1.1)).mul ((proj4CLM i).continuous.comp continuous_snd).continuousOn).mul
        ((proj4CLM j).continuous.comp continuous_snd).continuousOn
    exact hB'.mono fun _ h => h.1
  have hPos (p : Vec4×Vec4) (hp : p∈K) : 0<F p := by
    have hn : ‖p.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hp.1.2
    exact D.section_spacelike p.1 hp.1.1 p.2 hp.2
      (by intro he; rw [he,norm_zero] at hn; norm_num at hn)
  obtain ⟨c,hc,hmin⟩ : ∃ c>0,∀ p∈K,c≤F p := by
    by_cases hn : K.Nonempty
    · obtain ⟨p,hp,hpmin⟩ := hK.exists_isMinOn hn hF
      exact ⟨F p,hPos p hp,fun _ h => hpmin h⟩
    · exact ⟨1,one_pos,fun p hp => False.elim (hn ⟨p,hp⟩)⟩
  refine ⟨c,hc,?_⟩
  intro q hq v hv
  by_cases hz : v=0
  · have h0 : embed4_5 0 (0:Vec4)=0 := by ext i; fin_cases i <;> rfl
    rw [hz,h0,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    simp [quadForm5,bilinForm5]
  let w := ‖v‖⁻¹ • v
  have hn : 0<‖v‖ := norm_pos_iff.mpr hz
  have hw : ‖w‖=1 := by
    rw [show w=‖v‖⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hwt : @inner ℝ Vec4 _ (S.gradR4 q) w=0 := by
    simp [w,real_inner_smul_right,hv]
  have hp : (q,w)∈K := ⟨⟨hq,by simpa [Metric.mem_sphere,dist_zero_right] using hw⟩,hwt⟩
  have he : v=‖v‖ • w := by simp [w,smul_smul,mul_inv_cancel₀ hn.ne']
  have hemp : embed4_5 0 v=‖v‖ • embed4_5 0 w := by
    calc
      embed4_5 0 v=embed4_5 0 (‖v‖ • w) := congrArg (embed4_5 0) he
      _=‖v‖ • embed4_5 0 w := by ext i; fin_cases i <;> simp [embed4_5,mkVec5]
  have hqf :
      quadForm5 (g (embed4_5 0 q)) (embed4_5 0 v)=‖v‖^2*F (q,w) := by
    unfold quadForm5 F
    change bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 v) (embed4_5 0 v)=
      ‖v‖^2*bilinForm5 (g (embed4_5 0 q)) (embed4_5 0 w) (embed4_5 0 w)
    have hsym := (D.vacuum.lorentzian _ (embedSection_maps S hq.1)).isSymm
    rw [hemp,bilinForm5_smul_left,
      bilinForm5_symm hsym (embed4_5 0 w) (‖v‖ • embed4_5 0 w),bilinForm5_smul_left]
    ring
  rw [hqf,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hmin _ hp) (sq_nonneg _)

/-- Lower bound on the actual angular Gram determinant by the Euclidean
orbit-area factor; derived by a Schur complement in the genuine metric. -/
lemma angular_det_lower {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ c : ℝ}
    (D : FiveDimJetHorizonCollarData S g Ω₁ Ω₂)
    (hc : 0<c)
    (hbound : ∀ q∈S.crossSectionSet3, ∀ v : Vec4,
      @inner ℝ Vec4 _ (S.gradR4 q) v=0 →
      c*‖v‖^2≤quadForm5 (g (embed4_5 0 q)) (embed4_5 0 v)) (α : ℝ) :
    c^2*(‖orbitGenerator4 0 (S.meridianArc α)‖^2*‖orbitGenerator4 1 (S.meridianArc α)‖^2) ≤
      (meridianOrbitGram5 S g α).det := by
  let q := S.meridianArc α
  let u := orbitGenerator4 0 q
  let v := orbitGenerator4 1 q
  let M := g (embed4_5 0 q)
  let H := meridianOrbitGram5 S g α
  have hq := meridianArc_mem_crossSectionSet3 S α
  have hu := orbitGenerator4_tangent S hq 0
  have hv := orbitGenerator4_tangent S hq 1
  have hs : M.IsSymm := (D.vacuum.lorentzian _ (embedSection_maps S hq.1)).isSymm
  have hsym : H 1 0=H 0 1 := bilinForm5_symm hs _ _
  have hdet : H.det=H 0 0*H 1 1-H 0 1^2 := by rw [Matrix.det_fin_two,hsym]; ring
  have hu0 := hbound q hq u hu
  have hv0 := hbound q hq v hv
  change c*‖u‖^2≤H 0 0 at hu0
  change c*‖v‖^2≤H 1 1 at hv0
  change c^2*(‖u‖^2*‖v‖^2)≤H.det
  by_cases huz : u=0
  · have h0 : H 0 0=0 ∧ H 0 1=0 := by
      change quadForm5 M (embed4_5 0 u)=0 ∧ bilinForm5 M (embed4_5 0 u) (embed4_5 0 v)=0
      have h0 : embed4_5 0 (0:Vec4)=0 := by ext i; fin_cases i <;> rfl
      rw [huz,h0]
      simp [quadForm5,bilinForm5]
    rw [huz,norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_zero,hdet,h0.1,h0.2]
    norm_num
  have huP : 0<H 0 0 := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr huz))).trans_le hu0
  let a := H 0 1/H 0 0
  let w := v-a • u
  have hwt : @inner ℝ Vec4 _ (S.gradR4 q) w=0 := by
    change @inner ℝ Vec4 _ (S.gradR4 q) u=0 at hu
    change @inner ℝ Vec4 _ (S.gradR4 q) v=0 at hv
    unfold w
    rw [inner_sub_right,real_inner_smul_right,hv,hu,mul_zero,sub_zero]
  have hw := hbound q hq w hwt
  have huv : @inner ℝ Vec4 _ u v=0 := orbitGenerator4_mutual_orth q
  have hnorm : ‖w‖^2=‖v‖^2+a^2*‖u‖^2 := by
    rw [←real_inner_self_eq_norm_sq w]
    unfold w
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,huv,
      show @inner ℝ Vec4 _ v u=0 by rwa [real_inner_comm],mul_zero,sub_zero,
      real_inner_self_eq_norm_sq]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  have hemb : embed4_5 0 w=embed4_5 0 v-a • embed4_5 0 u := by
    ext i; fin_cases i <;> simp [w,embed4_5,mkVec5]
  have hsq : quadForm5 M (embed4_5 0 w)=H 1 1-2*a*H 0 1+a^2*H 0 0 := by
    have he : quadForm5 M (embed4_5 0 w)=H 1 1-a*H 1 0-a*H 0 1+a^2*H 0 0 := by
      rw [hemb]
      simp only [quadForm5,bilinForm5,Fin.sum_univ_five,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,
        H,meridianOrbitGram5,q,u,v,M]
      ring
    rw [he,hsym]
    ring
  change c*‖w‖^2≤quadForm5 M (embed4_5 0 w) at hw
  rw [hsq,hnorm] at hw
  have hsmall : c*‖v‖^2≤H 1 1-2*a*H 0 1+a^2*H 0 0 := by
    linarith [mul_nonneg hc.le (mul_nonneg (sq_nonneg a) (sq_nonneg ‖u‖))]
  have hmul := mul_le_mul_of_nonneg_left hsmall huP.le
  have hright : H 0 0*(H 1 1-2*a*H 0 1+a^2*H 0 0)=H.det := by
    rw [hdet]
    unfold a
    field_simp [huP.ne']
    ring
  rw [hright] at hmul
  calc
    c^2*(‖u‖^2*‖v‖^2)=(c*‖u‖^2)*(c*‖v‖^2) := by ring
    _≤H 0 0*(c*‖v‖^2) := mul_le_mul_of_nonneg_right hu0 (by positivity)
    _≤H.det := hmul

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
