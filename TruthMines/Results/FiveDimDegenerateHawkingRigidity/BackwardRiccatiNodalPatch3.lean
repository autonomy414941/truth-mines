/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiWave3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- Smoothness of the actual degenerate model operator on a region
where its coefficient functions are smooth. -/
theorem native_applyP0_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {f : Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (M.applyP0 f) U := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffOn
  have hA := M.smooth_a.comp hR hr
  have hB₁ := M.smooth_b₁.comp hR hr
  have hB₂ := M.smooth_b₂.comp hR hr
  have hc := M.smooth_c₀.comp hR hr
  have hG (i j : Fin 2) := (M.smooth_γInv i j).comp hR hr
  have hD (i : Fin 3) := contDiffOn_pderiv3 hU hf i
  have hDD (i j : Fin 3) := contDiffOn_pderiv3 hU (hD j) i
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ (pderiv3 j.succ f) z) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hG i j).mul (hDD i.succ j.succ)
  unfold DegenerateHorizonModelOpData.applyP0
  exact (((((hA.mul (hR.pow 2)).mul (hDD 0 0)).add
    ((contDiffOn_const.mul (contDiffOn_const.add (hR.mul hB₁))).mul (hDD 1 0))).add
    ((contDiffOn_const.mul (contDiffOn_const.add (hR.mul hB₂))).mul (hDD 2 0))).add
    ((hc.mul hR).mul (hD 0))).add hsum

theorem native_carre_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {f g : Vec3 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (M.carreDuChamp f g) U := by
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec3 => z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffOn
  have hA := M.smooth_a.comp hR hr
  have hB₁ := M.smooth_b₁.comp hR hr
  have hB₂ := M.smooth_b₂.comp hR hr
  have hG (i j : Fin 2) := (M.smooth_γInv i j).comp hR hr
  have hD (i : Fin 3) := contDiffOn_pderiv3 hU hf i
  have hE (i : Fin 3) := contDiffOn_pderiv3 hU hg i
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Vec3 => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ f z*pderiv3 j.succ g z) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ((hG i j).mul (hD i.succ)).mul (hE j.succ)
  unfold DegenerateHorizonModelOpData.carreDuChamp
  have h00 := ((hA.mul (hR.pow 2)).mul (hD 0)).mul (hE 0)
  have h01 := ((contDiffOn_const (c := M.Ω₁)).add (hR.mul hB₁)).mul (((hD 0).mul (hE 1)).add ((hD 1).mul (hE 0)))
  have h02 := ((contDiffOn_const (c := M.Ω₂)).add (hR.mul hB₂)).mul (((hD 0).mul (hE 2)).add ((hD 2).mul (hE 0)))
  exact ((h00.add h01).add h02).add hsum

def nodalCut (x : ℝ) : ℝ := 1-Real.smoothTransition ((16*x^2-1)/3)

theorem nodalCut_smooth : ContDiff ℝ (⊤ : ℕ∞) nodalCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _))

theorem nodalCut_val (x : ℝ) : nodalCut x∈Icc (0:ℝ) 1 := by
  unfold nodalCut
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),by linarith [Real.smoothTransition.nonneg ((16*x^2-1)/3)]⟩

theorem nodalCut_one {x : ℝ} (hx : |x|≤1/4) : nodalCut x=1 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  unfold nodalCut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]

theorem nodalCut_zero {x : ℝ} (hx : 1/2≤|x|) : nodalCut x=0 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hx 2
  rw [sq_abs] at h
  unfold nodalCut
  rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

def outerQuot (x : ℝ) : ℝ := (1-nodalCut x)/x

theorem outerQuot_mul (x : ℝ) : outerQuot x*x=1-nodalCut x := by
  by_cases hx : x=0
  · subst x
    simp [outerQuot,nodalCut_one (by norm_num : |(0:ℝ)|≤1/4)]
  · unfold outerQuot
    field_simp [hx]

theorem outerQuot_smooth : ContDiff ℝ (⊤ : ℕ∞) outerQuot := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ y : ℝ in 𝓝 0, |y|<1/4 := by
      have h := (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.eventually_lt_const
        (show |(0:ℝ)|<1/4 by norm_num)
      exact h
    filter_upwards [h] with y hy
    simp [outerQuot,nodalCut_one hy.le]
  · exact (contDiffAt_const.sub nodalCut_smooth.contDiffAt).div contDiffAt_id hx

/-- The completely division-by-node-free correction of the frozen real
operator. Division at a zero of the principal symbol is harmless because
the nodal cutoff vanishes on an entire neighborhood of such a point. -/
def nodalH (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  -(nodalCut (F z)*M.applyP0 (fun y => A y*F y) z)/
    (2*A z*M.carreDuChamp F F z)

def nodalU (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  A z*F z*(1+nodalH M A F z*F z)

def nodalW (M : DegenerateHorizonModelOpData) (A F : Vec3 → ℝ) (z : Vec3) : ℝ :=
  let H := nodalH M A F;
  -(outerQuot (F z)*M.applyP0 (fun y => A y*F y) z+
    2*A z*H z*M.applyP0 F z+
    F z*M.applyP0 (fun y => A y*H y) z+
    4*M.carreDuChamp (fun y => A y*H y) F z)/(A z*(1+H z*F z))

theorem nodalH_smooth (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {A F : Vec3 → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hApos : ∀ z∈U, 0<A z)
    (hP : ∀ z∈U, |F z|≤1/2 → 0<M.carreDuChamp F F z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nodalH M A F) U := by
  intro z hz
  by_cases h : |F z|≤1/2
  · have hE := native_applyP0_smooth M hU hr (hA.mul hF)
    have hp := native_carre_smooth M hU hr hF hF
    apply ContDiffAt.contDiffWithinAt
    unfold nodalH
    exact (((nodalCut_smooth.contDiffAt.comp z (hF.contDiffAt (hU.mem_nhds hz))).mul
      (hE.contDiffAt (hU.mem_nhds hz))).neg).div
      ((contDiffAt_const.mul (hA.contDiffAt (hU.mem_nhds hz))).mul (hp.contDiffAt (hU.mem_nhds hz)))
      (mul_ne_zero (mul_ne_zero (by norm_num) (hApos z hz).ne') (hP z hz h).ne')
  · apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hc : Tendsto (fun w => |F w|) (𝓝 z) (𝓝 |F z|) :=
      (hF.contDiffAt (hU.mem_nhds hz)).continuousAt.abs
    filter_upwards [hc.eventually (lt_mem_nhds (lt_of_not_ge h))] with w hw
    simp [nodalH,nodalCut_zero hw.le]

theorem nodalH_identity (M : DegenerateHorizonModelOpData) {A F : Vec3 → ℝ} {z : Vec3}
    (hA : 0<A z) (hP : |F z|≤1/2 → 0<M.carreDuChamp F F z) :
    nodalCut (F z)*M.applyP0 (fun y => A y*F y) z+
      2*A z*nodalH M A F z*M.carreDuChamp F F z=0 := by
  by_cases hz : |F z|≤1/2
  · unfold nodalH
    field_simp [hA.ne',(hP hz).ne']
    ring
  · simp [nodalH,nodalCut_zero (lt_of_not_ge hz).le]

theorem nodalH_small (M : DegenerateHorizonModelOpData) {A F : Vec3 → ℝ} {z : Vec3}
    (hA : 0<A z) (hP : |F z|≤1/2 → 0<M.carreDuChamp F F z)
    (hE : |F z|≤1/2 → |M.applyP0 (fun y => A y*F y) z|≤A z*M.carreDuChamp F F z) :
    |nodalH M A F z*F z|≤1/4 := by
  by_cases hz : |F z|≤1/2
  · have hp := hP hz
    have hb : |nodalH M A F z|≤1/2 := by
      unfold nodalH
      have hp2 : 0<2*A z*M.carreDuChamp F F z := by positivity
      rw [abs_div,abs_neg,abs_mul,abs_of_nonneg (nodalCut_val _).1,abs_of_pos hp2,
        div_le_iff₀ hp2]
      have h1 := mul_le_of_le_one_left (abs_nonneg (M.applyP0 (fun y => A y*F y) z)) (nodalCut_val (F z)).2
      linarith [h1,hE hz]
    rw [abs_mul]
    exact (mul_le_mul hb hz (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · simp [nodalH,nodalCut_zero (lt_of_not_ge hz).le]

/-- Exact smooth local real nodal patch, with the small denominator
certified strictly positive throughout the region. -/
theorem native_nodal_patch (M : DegenerateHorizonModelOpData) {U : Set Vec3}
    (hU : IsOpen U) (hr : ∀ z∈U, z 0∈Ioo (-M.r₀) M.r₀)
    {A F : Vec3 → ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (hApos : ∀ z∈U, 0<A z)
    (hP : ∀ z∈U, |F z|≤1/2 → 0<M.carreDuChamp F F z)
    (hE : ∀ z∈U, |F z|≤1/2 → |M.applyP0 (fun y => A y*F y) z|≤A z*M.carreDuChamp F F z) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nodalU M A F) U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (nodalW M A F) U ∧
    (∀ z∈U, M.applyP0 (nodalU M A F) z+nodalW M A F z*nodalU M A F z=0) ∧
    (∀ z∈U, 3/4≤1+nodalH M A F z*F z) := by
  have hH := nodalH_smooth M hU hr hA hF hApos hP
  have hsmall (z : Vec3) (hz : z∈U) : 3/4≤1+nodalH M A F z*F z := by
    have h := (abs_le.mp (nodalH_small M (hApos z hz) (hP z hz) (hE z hz))).1
    linarith
  have hne (z : Vec3) (hz : z∈U) : 1+nodalH M A F z*F z≠0 := by linarith [hsmall z hz]
  have hAH := hA.mul hH
  have hQE := (outerQuot_smooth.contDiffOn.comp hF (mapsTo_univ _ _)).mul
    (native_applyP0_smooth M hU hr (hA.mul hF))
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => 1+nodalH M A F z*F z) U :=
    contDiffOn_const.add (hH.mul hF)
  refine ⟨(hA.mul hF).mul hprod,?_,?_,hsmall⟩
  · unfold nodalW
    refine ((((hQE.add (((contDiffOn_const.mul hA).mul hH).mul
      (native_applyP0_smooth M hU hr hF))).add
      (hF.mul (native_applyP0_smooth M hU hr hAH))).add
      (contDiffOn_const.mul (native_carre_smooth M hU hr hAH hF))).neg).div
      (hA.mul hprod) (fun z hz => mul_ne_zero (hApos z hz).ne' (hne z hz))
  · exact M.nodal_singularity_removal_applyP0_identity hU hr hA hF hH
      (fun z hz => (hApos z hz).ne') hne
      (fun z hz => nodalH_identity M (hApos z hz) (hP z hz))
      (fun z _ => (outerQuot_mul (F z)).symm)

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
