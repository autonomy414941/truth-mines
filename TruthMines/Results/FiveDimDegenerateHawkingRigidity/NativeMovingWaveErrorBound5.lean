/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceLogWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostConnection5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

/-- A uniform first-order estimate for the true connection
correction in the mixed tensor wave, with the explicit finite
number of actual tensor slots. -/
theorem frameTensorWaveError_abs_le5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5)
    {c d : ℝ} (hc : 1≤c) (hd : 0≤d)
    (hC : ∀ a k j,|movingFrameConnection5 g B x a k j|≤c)
    (hC' : ∀ a b k j,|frameConnectionDirectional5 g B x a b k j|≤c)
    (ht : ∀ k i,|t x k i|≤d)
    (ht' : ∀ a k i,|frameDirectionalTensor5 B t x a k i|≤d)
    (a b k : Fin 5) (i : Fin n→Fin 5) :
    |frameTensorWaveError5 g B t x a b k i|≤
      ((5:ℝ)*(n+1))*(8+(5:ℝ)*(n+1))*c^2*d := by
  let L:ℝ:=(5:ℝ)*(n+1)
  have hL : 0≤L:=by positivity
  let C:=movingFrameConnection5 g B x
  let f:=t x
  let v:=frameDirectionalTensor5 B t x
  have h1 : |frameSlotAction5 (frameConnectionDirectional5 g B x a b) f k i|≤L*c*d :=
    frameSlotAction_bound5 _ _ (by linarith) (hC' a b) ht k i
  have h2 : |frameSlotAction5 (C b) (v a) k i|≤L*c*d :=
    frameSlotAction_bound5 _ _ (by linarith) (hC b) (ht' a) k i
  have h3 : |frameSlotAction5 (C a) (v b) k i|≤L*c*d :=
    frameSlotAction_bound5 _ _ (by linarith) (hC a) (ht' b) k i
  have ht1 (r : Fin 5) (j : Fin n→Fin 5) : |frameSlotAction5 (C b) f r j|≤L*c*d :=
    frameSlotAction_bound5 _ _ (by linarith) (hC b) ht r j
  have h4 : |frameSlotAction5 (C a) (frameSlotAction5 (C b) f) k i|≤L*c*(L*c*d) :=
    frameSlotAction_bound5 _ _ (by linarith) (hC a) ht1 k i
  have h5 : |∑ s : Fin 5,C a s b*frameSlotAction5 (C s) f k i|≤5*c*(L*c*d) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑ _ : Fin 5,c*(L*c*d) := by
        refine Finset.sum_le_sum fun s _=>?_
        rw [abs_mul]
        exact mul_le_mul (hC a s b) (frameSlotAction_bound5 _ _ (by linarith) (hC s) ht k i) (abs_nonneg _) (by linarith)
      _=_ := by simp [mul_assoc]
  have htriangle : |frameTensorWaveError5 g B t x a b k i|≤
      |frameSlotAction5 (frameConnectionDirectional5 g B x a b) f k i|+
      |frameSlotAction5 (C b) (v a) k i|+|frameSlotAction5 (C a) (v b) k i|+
      |frameSlotAction5 (C a) (frameSlotAction5 (C b) f) k i|+
      |∑ s : Fin 5,C a s b*frameSlotAction5 (C s) f k i| := by
    let a1:=frameSlotAction5 (frameConnectionDirectional5 g B x a b) f k i
    let a2:=frameSlotAction5 (C b) (v a) k i
    let a3:=frameSlotAction5 (C a) (v b) k i
    let a4:=frameSlotAction5 (C a) (frameSlotAction5 (C b) f) k i
    let a5:=∑ s : Fin 5,C a s b*frameSlotAction5 (C s) f k i
    change |a1+a2+a3+a4-a5|≤|a1|+|a2|+|a3|+|a4|+|a5|
    calc
      _≤|a1+a2+a3+a4|+|a5|:=abs_sub _ _
      _≤(|a1+a2+a3|+|a4|)+|a5|:=by linarith only [abs_add_le (a1+a2+a3) a4]
      _≤(|a1+a2|+|a3|+|a4|)+|a5|:=by linarith only [abs_add_le (a1+a2) a3]
      _≤_:=by linarith only [abs_add_le a1 a2]
  have hh : L*c*d≤L*c^2*d := by
    have hp : c≤c^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL) hd
  change _≤L*(8+L)*c^2*d
  calc
    _≤L*c*d+L*c*d+L*c*d+L*c*(L*c*d)+5*c*(L*c*d) := htriangle.trans (by linarith only [h1,h2,h3,h4,h5])
    _≤L*(8+L)*c^2*d := by
      have he: L*c*d+L*c*d+L*c*d≤3*(L*c^2*d):=by linarith only [hh]
      nlinarith only [he]

theorem frameTensorWaveContraction_abs_le5 {n : ℕ} (g B : Sym2Field5)
    (t : Vec5→Fin 5→(Fin n→Fin 5)→ℝ) (x : Vec5)
    {c d : ℝ} (hc : 1≤c) (hd : 0≤d)
    (hG : ∀ a b,|(nativeFrameMetric5 g B x)⁻¹ a b|≤c)
    (hC : ∀ a k j,|movingFrameConnection5 g B x a k j|≤c)
    (hC' : ∀ a b k j,|frameConnectionDirectional5 g B x a b k j|≤c)
    (ht : ∀ k i,|t x k i|≤d) (ht' : ∀ a k i,|frameDirectionalTensor5 B t x a k i|≤d)
    (k : Fin 5) (i : Fin n→Fin 5) :
    |∑ a : Fin 5,∑ b : Fin 5,(nativeFrameMetric5 g B x)⁻¹ a b*frameTensorWaveError5 g B t x a b k i|≤
      25*((5:ℝ)*(n+1))*(8+(5:ℝ)*(n+1))*c^3*d := by
  let L:ℝ:=(5:ℝ)*(n+1)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑ _ : Fin 5,5*c*(L*(8+L)*c^2*d) := by
      refine Finset.sum_le_sum fun a _=>(Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _≤∑ _ : Fin 5,c*(L*(8+L)*c^2*d) := by
          refine Finset.sum_le_sum fun b _=>?_
          rw [abs_mul]
          exact mul_le_mul (hG a b) (frameTensorWaveError_abs_le5 g B t x hc hd hC hC' ht ht' a b k i)
            (abs_nonneg _) (by linarith)
        _=_ := by simp [mul_assoc]
    _=_ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

/-- The inverse frame metric, connection coefficients, and their
true frame derivatives have common finite bounds on the same
punctured compact collar. This uses the verified smooth metric
extension and genuine dilation comparison, not an assumed
bounded coefficient array. -/
theorem nativeStationaryWaveCoefficients_uniform5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    let G:=stationaryChartMetric5 Ω₁ Ω₂ g
    let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
    ∃ δ c:ℝ,0<δ∧1≤c∧∀ X∈nativeSignedShell4 S,|S.r_fn X|<δ→
      (∀ a b,|(nativeFrameMetric5 G F (embed4_5 0 X))⁻¹ a b|≤c) ∧
      (∀ a k j,|movingFrameConnection5 G F (embed4_5 0 X) a k j|≤c) ∧
      (∀ a b k j,|frameConnectionDirectional5 G F (embed4_5 0 X) a b k j|≤c) := by
  intro G F
  let M:=nativeBoostMetricExtension5 S g A B
  obtain ⟨δ₁,c₁,hδ₁,hc₁,h1⟩:=nativeBoost_uniform_connection5 D hAs hBs hA hB
  obtain ⟨δ₂,c₂,hδ₂,hc₂,h2⟩:=nativeStationaryBoost_uniform_connection_derivative5 D hAs hBs hA hB
  have hm : ∀ a b,ContDiffOn ℝ ∞ (fun z=>(M z)⁻¹ a b) S.collarDomain5 :=
    nativeBoostMetricExtensionInv_smooth5 D hAs hBs hA hB
  have hbound (ab : Fin 5×Fin 5) : ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→|(M x)⁻¹ ab.1 ab.2|≤C :=
    nativeZeroTime_compact_bound5 S (hm ab.1 ab.2).continuousOn
  choose C hC h3 using hbound
  let c:=1+c₁+c₂+∑ ab,C ab
  refine ⟨min (S.r₀/2) (min δ₁ δ₂),c,lt_min (by linarith [S.hr₀]) (lt_min hδ₁ hδ₂),?_,?_⟩
  · unfold c
    linarith [Finset.sum_nonneg (fun ab (_ : ab∈Finset.univ)=>hC ab)]
  intro X hx hr
  let x:=embed4_5 0 X
  have hX:=nativeSignedShell_embed_nonzero5 S g hx
  have ht : x 0=0 := embed4_5_zero 0 X
  have hsub : x∈S.subcollarSet5 (S.r₀/2) := by
    change proj4 x∈S.U_shell∧|S.r_fn (proj4 x)|<_
    rw [show proj4 x=X from proj4_embed4_5 _ _]
    exact ⟨hx.1,(lt_min_iff.mp hr).1⟩
  have hr0 : 0 < |S.r_fn (proj4 x)| := by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact abs_pos.mpr hx.2
  have hδa : |S.r_fn (proj4 x)|≤δ₁ := by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact (lt_min_iff.mp (lt_min_iff.mp hr).2).1.le
  have hδb : |S.r_fn (proj4 x)|≤δ₂ := by rw [show proj4 x=X from proj4_embed4_5 _ _]; exact (lt_min_iff.mp (lt_min_iff.mp hr).2).2.le
  have hG : nativeFrameMetric5 G F x=M x := by
    unfold nativeFrameMetric5
    have he:=nativeStationaryBoost_metric5 D hX.1
    rw [stationaryChart_time_zero5 Ω₁ Ω₂ ht] at he
    exact he.trans (nativeBoostMetricExtension_eq5 D hA hB hX.1 hX.2).symm
  have hcsum:0≤∑ ab,C ab:=Finset.sum_nonneg fun ab _=>hC ab
  refine ⟨fun a b=>?_,fun a k j=>?_,fun a b k j=>?_⟩
  · rw [hG]
    exact (h3 (a,b) x hsub ht).trans ((Finset.single_le_sum (fun ab _=>hC ab) (Finset.mem_univ (a,b))).trans (by unfold c; linarith))
  · rw [nativeStationaryBoost_connection5 D hX,stationaryChart_time_zero5 Ω₁ Ω₂ ht]
    exact (h1 x hX.1 ht hr0 hδa a k j).trans (by unfold c; linarith)
  · exact (h2 x hX.1 ht hr0 hδb a b k j).trans (by unfold c; linarith)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
