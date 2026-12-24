module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativeCut

/-! The common positive regulator and the true reflected diagonal
estimates give precisely the uniform next-stage envelope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

private theorem independentCutTime_diagonal_sum {m : ℕ} (l : Fin m→ℂ) (c : ℝ) :
    (1+∑ i,independentCutTime l (c:ℂ) l i) =
      ((1+2*(∑ i,(l i).re)+c:ℝ):ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re,Complex.one_re,independentCutTime_sumRe]
    simp only [Complex.ofReal_re]
    ring
  · rw [Complex.add_im,Complex.one_im,show (∑ i,independentCutTime l (c:ℂ) l i).im =
      ∑ i,(independentCutTime l (c:ℂ) l i).im from map_sum Complex.imCLM _ _,Fin.sum_univ_add]
    simp only [independentCutTime,Fin.append_left,Fin.append_right,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,Complex.star_def,Complex.conj_im,Complex.ofReal_im,Finset.sum_neg_distrib]
    rw [show (∑ i : Fin m,(l i.rev).im)=∑ i,(l i).im from Equiv.sum_comp Fin.revPerm (fun i : Fin m => (l i).im)]
    ring

private def diagonalSize {m : ℕ} (z : Fin m→ℂ) (c : ℝ) :=
  1+2*(∑ i,(z i).re)+c

private theorem regulated_native_diagonal_bound {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {M B N : ℕ} {C : ℝ} (hC : 0≤C)
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → StageArityData h A M B C N k (J k))
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W)
    {m : ℕ} (p : PacketSpace m) {z : Fin m→ℂ} (hz : z∈rightArgumentDomain (stateBase A m))
    {c e : ℝ} (hc : 0<c) (he : 0<e) {a : ℝ≥0} (ha : 0<a) (haE : 2*(a:ℝ)=c+e)
    {R : ℝ} (hR : 1+‖independentCutSpace p.2 0 p.2‖≤R) :
    ‖W m a p (addCommonRealGap e z)‖^2 ≤ stageEnvelope C B (m+(m+1)) N*
      (diagonalSize (addCommonRealGap e z) (c+e)/((m+(m+1):ℕ):ℝ)*
        regulator (m+(m+1)) e*R)^((m+(m+1))*M) := by
  let k := m+(m+1)
  have hk : 0<k := by omega
  let Z := addCommonRealGap e z
  have hZ : Z∈rightArgumentDomain (stateBase A m) :=
    rightArgumentDomain_shift (state_props hA m).solid he.le hz
  have hzd : z∈packetStateAngleDomain (A k) c := by
    rw [stateAngle_eq (A:=A) (m:=m) hc]; exact hz
  have hDiag : independentCutTime z (c:ℂ) z∈rightArgumentDomain (A k) :=
    by simpa only [insertPhysicalPacketCut_reflected] using hzd.2
  have hSame := congrArg norm (hW.gram m a p Z ha hZ)
  rw [haE,Complex.ofReal_add,independentCutTime_shift,inner_self_eq_norm_sq_to_K (𝕜:=ℂ),norm_pow] at hSame
  change ‖((‖W m a p Z‖:ℝ):ℂ)‖^2 = _ at hSame
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hSame
  have hh := (hJ k hk).bound (independentCutSpace p.2 0 p.2) e he _ hDiag
  rw [←hSame,←independentCutTime_shift,←Complex.ofReal_add,independentCutTime_diagonal_sum] at hh
  have hSize : 0≤diagonalSize Z (c+e) := by
    unfold diagonalSize
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ => (hZ.1 i).le))) (add_nonneg hc.le he.le)
  rw [show ((k:ℕ):ℂ)=((k:ℝ):ℂ) from by norm_cast,
    ←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs] at hh
  change ‖W m a p Z‖^2≤stageEnvelope C B k N*
    (|diagonalSize Z (c+e)/(k:ℝ)| * regulator k e*(1+‖independentCutSpace p.2 0 p.2‖))^(M*k) at hh
  rw [abs_of_nonneg (div_nonneg hSize (Nat.cast_nonneg _))] at hh
  rw [Nat.mul_comm k M]
  refine hh.trans ?_
  have hReg : 0≤regulator k e := by unfold regulator; positivity
  have hEnv : 0≤stageEnvelope C B k N := by unfold stageEnvelope; positivity
  gcongr

/-- The cost of a genuine complex cut is exactly the next-stage factor.
The two diagonal scalar bounds are from the old angular stage and the
same Hilbert norm; the central imaginary part is not discarded in the
new denominator's modulus. -/
theorem nativeCut_bound {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {M B N : ℕ} {C : ℝ} (hC : 0≤C)
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → StageArityData h A M B C N k (J k))
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W)
    {k : ℕ} (j : TimeCut k) (x : Fin k→SpatialGap) {z : Fin k→ℂ}
    (hz : z∈rightArgumentDomain (cutBase A j)) {e : ℝ} (he : 0<e) :
    ‖nativeCut h W j x (addCommonRealGap e z)‖≤stageEnvelope C B k (N+1)*
      (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k) := by
  rcases j with ⟨m,n,hk⟩
  subst k
  let k := m+(n+1)
  let j : TimeCut k := ⟨m,n,rfl⟩
  obtain ⟨⟨hl,hr⟩,hc⟩ := (cutAngle_iff j).mp hz
  let l := star (j.leftCLM z)
  let r := j.rightCLM z
  let c := j.centerCLM z
  let L := addCommonRealGap e l
  let R := addCommonRealGap e r
  let c' := c+(e:ℂ)
  let p := m+(m+1)
  let q := n+(n+1)
  let X := diagonalSize L c'.re
  let Y := diagonalSize R c'.re
  let Z := addCommonRealGap e z
  have hLc : L∈rightArgumentDomain (stateBase A m) :=
    rightArgumentDomain_shift (state_props hA m).solid he.le hl
  have hRc : R∈rightArgumentDomain (stateBase A n) :=
    rightArgumentDomain_shift (state_props hA n).solid he.le hr
  have hc' : 0<c'.re := by simpa [c'] using add_pos hc he
  let a : ℝ≥0 := ⟨c'.re/2,by positivity⟩
  have ha : 0<a := div_pos hc' (by norm_num)
  have haE : 2*(a:ℝ)=c'.re := by change 2*(c'.re/2)=_; ring
  have hca : 2*(a:ℝ)=c.re+e := by simpa [c'] using haE
  have hXZ : 0≤X := by
    unfold X diagonalSize
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ => (hLc.1 i).le))) hc'.le
  have hYZ : 0≤Y := by
    unfold Y diagonalSize
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun i _ => (hRc.1 i).le))) hc'.le
  have hLC : star (j.leftCLM Z)=L := by
    funext i
    change (starRingEnd ℂ) (z _+(e:ℂ))=(starRingEnd ℂ) (z _)+(e:ℂ)
    rw [map_add,Complex.conj_ofReal]
  have hRC : j.rightCLM Z=R := rfl
  have hCC : j.centerCLM Z=c' := rfl
  have hZ : independentCutTime L c' R=Z := by
    rw [independentCutTime_shift]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [independentCutTime,l,j,TimeCut.leftCLM,Fin.rev_rev,k]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [independentCutTime,c,j,TimeCut.centerCLM,axisMiddle,k]
      · simp [independentCutTime,r,j,TimeCut.rightCLM,k]
  have hSum : X+Y=2*(1+∑ i,Z i:ℂ).re := by
    rw [←hZ,Complex.add_re,Complex.one_re,independentCutTime_sumRe]
    unfold X Y diagonalSize
    ring
  obtain ⟨hsp,hsq⟩ := reflected_cut_spatial_diagonal_norms (j.leftSpace x) (j.middleSpace x) (j.rightSpace x)
  rw [physical_space_cut_assemble x] at hsp hsq
  have h₁ := regulated_native_diagonal_bound h hA hC hJ hW (m:=m) (0,j.leftSpace x) (z:=l) hl (c:=c.re) hc he ha hca
    (show 1+‖independentCutSpace (j.leftSpace x) 0 (j.leftSpace x)‖≤1+‖x‖ by linarith)
  have h₂ := regulated_native_diagonal_bound h hA hC hJ hW (m:=n) (j.middleSpace x,j.rightSpace x) (z:=r) hr (c:=c.re) hc he ha hca
    (show 1+‖independentCutSpace (j.rightSpace x) 0 (j.rightSpace x)‖≤1+‖x‖ by linarith)
  have h₁' : ‖W m a (0,j.leftSpace x) L‖^2≤stageEnvelope C B p N*
      (X/(p:ℝ)*regulator p e*(1+‖x‖))^(p*M) := by
    rw [show c.re+e=c'.re by simp [c']] at h₁
    exact h₁
  have h₂' : ‖W n a (j.middleSpace x,j.rightSpace x) R‖^2≤stageEnvelope C B q N*
      (Y/(q:ℝ)*regulator q e*(1+‖x‖))^(q*M) := by
    rw [show c.re+e=c'.re by simp [c']] at h₂
    exact h₂
  have hGap : ‖nativeCut h W j x Z‖≤‖W m a (0,j.leftSpace x) L‖*
      ‖W n a (j.middleSpace x,j.rightSpace x) R‖ := by
    rw [nativeCut,hLC,hRC,hCC]
    exact fullGap_bound h.reflectedTimeData _ _
      (fun b s hb => hW.advance _ b s _ _ hb hLc)
      (fun b s hb => hW.advance _ b s _ _ hb hRc) ha hc' haE.le
  rw [Nat.mul_comm M k]
  exact reflected_cut_stage _ _ _ hGap (by dsimp [p]; omega) (by dsimp [q]; omega)
    (by dsimp [p,q,k]; omega) hC hXZ hYZ he (by positivity) B N M _ hSum h₁' h₂'

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
