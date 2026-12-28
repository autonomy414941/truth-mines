module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftUniqueness
public import TruthMines.Results.SubextremalKerrHorizonGluing.DiagonalNormalCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.ClassicalFlow
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarDilation

/-! The actual vacuum constraint and its first normal derivative under exact constant gauges. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {P Q : Patch} {r : ℕ} {J K : DoubleNullJetData4}

theorem Einstein.restrict (h : Einstein P r J) (hsub : cylH4 Q.lo Q.hi⊆cylH4 P.lo P.hi) :
    Einstein Q r J where
  cd := ⟨h.cd.hΩ₀.mono hsub,
    h.cd.hg22.mono hsub,
    h.cd.hg23.mono hsub,
    h.cd.hg33.mono hsub,
    h.cd.hb12.mono hsub,
    h.cd.hb13.mono hsub,
    h.cd.hk22.mono hsub,
    h.cd.hk23.mono hsub,
    h.cd.hk33.mono hsub,
    h.cd.hw1.mono hsub,
    h.cd.hb22.mono hsub,
    h.cd.hb23.mono hsub,
    h.cd.hh22.mono hsub,
    h.cd.hh23.mono hsub,
    h.cd.hh33.mono hsub,
    h.cd.hw2.mono hsub,
    h.cd.hb32.mono hsub,
    h.cd.hb33.mono hsub,
    h.cd.htau3.mono hsub⟩
  proj := fun z hz=>h.proj z (hsub hz)
  lapse := fun z hz=>h.lapse z (hsub hz)
  xx := fun z hz=>h.xx z (hsub hz)
  det := fun z hz=>h.det z (hsub hz)
  ricci := fun z hz=>h.ricci z (hsub hz)
  cov := fun z hz=>h.cov z (hsub hz)

theorem Einstein.shift_unique (hJ : Einstein P r J) (hK : Einstein P r K) (hr : 3≤r)
    {a : ℝ} (ha : a∈Ioo P.lo P.hi)
    (hstage : ∀ z∈cylH4 P.lo P.hi,J.Ω₀ z=K.Ω₀ z ∧ J.g22 z=K.g22 z ∧ J.g23 z=K.g23 z ∧ J.g33 z=K.g33 z)
    (hcut : ∀ z∈P.face,z 1=a→J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z) :
    ∀ z∈cylH4 P.lo P.hi,J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z :=
  unique_stage1_from_seed (W:=cylH4 P.lo P.hi) (v₀:=a)
    (isOpen_cylH4 _ _) Subset.rfl (fun _ hz=>projH4_mem_cylH4.mpr hz)
    (fun _ hz _ ht=>rayToZ4_mem_cylH4 ha ht hz)
    (hJ.cd.of_le hr) (hK.cd.of_le hr) hJ.lapse hJ.xx hJ.det hK.lapse hK.xx hK.det hJ.proj hK.proj
    hstage (fun z hz h0 h1=>hcut z ⟨hz,h0⟩ h1) hJ.ricci hK.ricci

theorem Einstein.scaleU (h : Einstein P r J) (hr : 3≤r) {μ : ℝ} (hμ : 0<μ) :
    Einstein P r (scaleUJetData4 μ J) := by
  let K:=scaleUJetData4 μ J
  let U:=jetDoubleNullDomain4 P.lo P.hi K
  let V:=jetDoubleNullDomain4 P.lo P.hi J
  let d : Fin 4→ℝ := ![μ,1,1,1]
  have hcd : JetDataContDiffOn4 r P.lo P.hi K := contDiffOn_scaleUJetData4 μ h.cd
  have hΩ (z : Vec4) (hz : z∈cylH4 P.lo P.hi) : 0<K.Ω₀ z := mul_pos (Real.sqrt_pos.mpr hμ) (h.lapse z hz)
  have hL : ∀ z∈cylH4 P.lo P.hi,0<K.g22 z := h.xx
  have hD : ∀ z∈cylH4 P.lo P.hi,0<K.g22 z*K.g33 z-(K.g23 z)^2 := h.det
  have hmap : MapsTo (uDilation4 μ) U V := fun z hz=>(mem_jetDoubleNullDomain4_scaleUJetData4 μ J z).mp hz
  have hJ' : ∀ w∈U,(jacobianMat4 (uDilation4 μ) w).det=μ := fun w _=>det_jacobianMat4_uDilation4 μ w
  have hdiag (w : Vec4) (_ : w∈U) : jacobianMat4 (uDilation4 μ) w=Matrix.diagonal d := by
    rw [jacobianMat4_uDilation4]; ext i j; fin_cases i <;> fin_cases j <;> simp [d,Matrix.diagonal]
  have hPull : EqOn (jetDoubleNullMetric4 K) (pullbackSym2_4 (uDilation4 μ) (jetDoubleNullMetric4 J)) U :=
    fun z _=>(pullback_uDilation4_jetDoubleNullMetric4 hμ.le J z).symm
  have hg (i j : Fin 4) : ContDiffOn ℝ 3 (fun w=>jetDoubleNullMetric4 J w i j) V :=
    (contDiffOn_jetDoubleNullMetric4 (h.cd.of_le hr) i j).mono fun _ hw=>hw.1
  have hh (i j : Fin 4) : ContDiffOn ℝ 3 (fun w=>jetDoubleNullMetric4 K w i j) U :=
    (contDiffOn_jetDoubleNullMetric4 (hcd.of_le hr) i j).mono fun _ hw=>hw.1
  have hsym (w : Vec4) (_ : w∈V) : (jetDoubleNullMetric4 J w).IsSymm :=
    isSymm_doubleNullMetric4 _ _ _ _ _ _ _
  have hG (w : Vec4) (hw : w∈V) : IsUnit (jetDoubleNullMetric4 J w).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero h.lapse hw)
  have hH (w : Vec4) (hw : w∈U) : IsUnit (jetDoubleNullMetric4 K w).det :=
    isUnit_iff_ne_zero.mpr (det_jetDoubleNullMetric4_ne_zero hΩ hw)
  have hΦ : ContDiffOn ℝ 3 (uDilation4 μ) U := (contDiff_uDilation4 μ).contDiffOn
  have hdetJ (w : Vec4) (hw : w∈U) : IsUnit (jacobianMat4 (uDilation4 μ) w).det := by
    rw [hJ' w hw]; exact isUnit_iff_ne_zero.mpr hμ.ne'
  have hRic (z : Vec4) (hz : z∈cylH4 P.lo P.hi) (h0 : z 0=0) (i j : Fin 4) :
      ricci4 (jetDoubleNullMetric4 K) z i j=0 := by
    have hzU : z∈U:=mem_jetDoubleNullDomain4_of_zero hz h0 (hL z hz) (hD z hz)
    rw [ricci_diagonal_pullback (isOpen_jetDoubleNullDomain4 hcd) (isOpen_jetDoubleNullDomain4 h.cd)
      hmap hΦ (fun a b=>(hg a b).of_le (by norm_num)) hsym hG hPull (fun _=>d) hdiag hdetJ hzU,
      uDilation4_at_zero μ h0,h.ricci z hz h0,mul_zero]
  refine ⟨hcd,projInvOn_scaleUJetData4 μ h.proj,hΩ,hL,hD,hRic,?_⟩
  intro z hz h0 a i j
  have hzero := covDerivRicci4_tangential_zero_on_H (isOpen_cylH4 _ _) hRic hz h0
  by_cases ha : a=0
  · subst a
    rw [hzero.1]
    have hzU : z∈U:=mem_jetDoubleNullDomain4_of_zero hz h0 (hL z hz) (hD z hz)
    have hline (t : ℝ) : uDilation4 μ (z+t•basisVec4 0)=uDilation4 μ z+(μ*t)•basisVec4 0 := by
      ext i; fin_cases i <;> simp [uDilation4,basisVec4_apply]; ring
    rw [normal_ricci_diagonal_pullback (isOpen_jetDoubleNullDomain4 hcd) (isOpen_jetDoubleNullDomain4 h.cd)
      hmap hΦ hg hh hsym hG hH hPull (fun _=>d) μ hdiag hdetJ hzU hline (fun _=>rfl),
      uDilation4_at_zero μ h0,h.normal z hz h0,mul_zero]
  · exact hzero.2 a ha i j

end TruthMines.SubextremalKerrHorizonGluing.Collar
