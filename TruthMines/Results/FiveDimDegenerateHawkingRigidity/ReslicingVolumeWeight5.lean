/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientScalars5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma sectionGramMat4_posDef {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q ∈ S.crossSectionSet3) :
    (S.sectionGramMat4 g (embed4_5 0 q)).PosDef := by
  let x := embed4_5 0 q
  have hx : x ∈ S.collarDomain5 := by simpa [CompactT2HorizonShell3.collarDomain5, x] using hq.1
  have hSymm_g : (g x).IsSymm := (D.vacuum.lorentzian x hx).isSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    change star (S.sectionGramMat4 g x j i) = S.sectionGramMat4 g x i j
    simp only [star_trivial, CompactT2HorizonShell3.sectionGramMat4]
    rw [mul_comm ((S.gradR4 (proj4 x)).ofLp j), bilinForm5_symm hSymm_g]
  · intro c hc
    let w : Vec4 := ∑ i : Fin 4, c i • basisVec4 i
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hc
      ext i
      have hi := congr_arg (fun v : Vec4 => v i) hw0
      rw [piLp_sum_apply] at hi
      fin_cases i <;>
        simpa [basisVec4, EuclideanSpace.single, Fin.sum_univ_four] using hi
    have hproj_sum : S.tangentProj4 q w = ∑ i : Fin 4, c i • S.tangentProj4 q (basisVec4 i) := by
      ext k
      rw [piLp_sum_apply]
      unfold CompactT2HorizonShell3.tangentProj4
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, w, inner_sum, inner_smul_right]
      rw [piLp_sum_apply]
      simp [Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc]
    have hembed_sum :
        embed4_5 0 (S.tangentProj4 q w) =
          ∑ i : Fin 4, c i • embed4_5 0 (S.tangentProj4 q (basisVec4 i)) := by
      ext μ
      rw [piLp_sum_apply, hproj_sum]
      fin_cases μ
      · simp [embed4_5]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
      · simp [embed4_5, piLp_sum_apply, smul_eq_mul]
    have hdot_eq :
        star c ⬝ᵥ (S.sectionGramMat4 g x).mulVec c =
          (@inner ℝ Vec4 _ (S.gradR4 q) w) ^ 2 +
            quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) := by
      have hν_dot : @inner ℝ Vec4 _ (S.gradR4 q) w = ∑ i : Fin 4, c i * S.gradR4 q i := by
        simp only [w, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp [PiLp.inner_apply, basisVec4, EuclideanSpace.single]
      have hquad_eq :
          quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) =
            ∑ i : Fin 4, ∑ j : Fin 4, c i * c j *
              bilinForm5 (g x)
                (embed4_5 0 (S.tangentProj4 q (basisVec4 i)))
                (embed4_5 0 (S.tangentProj4 q (basisVec4 j))) := by
        unfold quadForm5
        rw [hembed_sum, bilinForm5_linear_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bilinForm5_linear_sum_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hν_dot, hquad_eq]
      simp only [dotProduct, Matrix.mulVec, star_trivial,
        CompactT2HorizonShell3.sectionGramMat4, proj4_embed4_5, x]
      simp [Fin.sum_univ_four]
      ring
    rw [hdot_eq]
    by_cases htan0 : S.tangentProj4 q w = 0
    · have hν_ne : @inner ℝ Vec4 _ (S.gradR4 q) w ≠ 0 := by
        intro h0
        apply hw_ne
        have : S.tangentProj4 q w = w := by
          simp [CompactT2HorizonShell3.tangentProj4, h0]
        rwa [← this]
      have hq0 : quadForm5 (g x) (embed4_5 0 (S.tangentProj4 q w)) = 0 := by
        rw [htan0]
        unfold quadForm5 bilinForm5
        simp [Fin.sum_univ_five, embed4_5]
      rw [hq0, add_zero]
      exact sq_pos_of_ne_zero hν_ne
    · have hpos := D.section_spacelike q hq (S.tangentProj4 q w)
        (S.inner_gradR4_tangentProj4 hq.1 w) htan0
      linarith [sq_nonneg (@inner ℝ Vec4 _ (S.gradR4 q) w)]

lemma sectionVolDensity4_pos {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {q : Vec4} (hq : q ∈ S.crossSectionSet3) :
    0 < S.sectionVolDensity4 g (embed4_5 0 q) :=
  Real.sqrt_pos.mpr (sectionGramMat4_posDef D hq).det_pos

lemma sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (θ₁ θ₂ : ℝ) :
    Real.sqrt (S.sectionChartMetric3 g (mkVec3 y θ₁ θ₂)).det =
      S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) * S.surfJac y := by
  let z3 := mkVec3 y θ₁ θ₂
  let q := S.chart y θ₁ θ₂
  have hq_sec : q ∈ S.crossSectionSet3 := S.chart_mem_section y ⟨hy.1.le, hy.2.le⟩ θ₁ θ₂
  let d : Fin 3 → Vec4 := fun a =>
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
      pderiv3 a (fun w => S.chart (w 0) (w 1) (w 2) i) z3
  let V4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    if hj : j = 0 then S.gradR4 q i else d (j.pred hj) i
  let EMat : Matrix (Fin 3) (Fin 3) ℝ := fun a b => @inner ℝ Vec4 _ (d a) (d b)
  have hEdet : EMat.det = (S.surfJac y) ^ 2 := by
    have hs := S.surfJac_belt_eq y hy θ₁ θ₂
    have hmat_eq : EMat = fun a b : Fin 3 =>
        @inner ℝ Vec4 _ (![d 0, d 1, d 2] a) (![d 0, d 1, d 2] b) := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hmat_eq]; exact hs
  have hVtV_det : (V4.transpose * V4).det = EMat.det := by
    have hmat : V4.transpose * V4 = blockDiag13Mat4 EMat := by
      refine Matrix.ext fun i j => ?_
      have hdot : (V4.transpose * V4) i j =
          @inner ℝ Vec4 _ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k i)
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k j) := by
        simp [Matrix.mul_apply, Matrix.transpose_apply, PiLp.inner_apply, mul_comm]
      rw [hdot]
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj
        simpa [V4, blockDiag13Mat4, q] using S.inner_gradR4_self hq_sec.1
      · subst hi
        simpa [V4, blockDiag13Mat4, hj, q, d, z3] using
          chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ (j.pred hj)
      · subst hj
        rw [real_inner_comm]
        simpa [V4, blockDiag13Mat4, hi, q, d, z3] using
          chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ (i.pred hi)
      · simp [V4, blockDiag13Mat4, hi, hj, EMat]
    rw [hmat, blockDiag13Mat4_det]
  have hVdet_sq : (V4.det) ^ 2 = (S.surfJac y) ^ 2 := by
    rw [← hEdet, ← hVtV_det, Matrix.det_mul, Matrix.det_transpose]; ring
  have hP_ν : S.tangentProj4 q (S.gradR4 q) = 0 := by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [S.inner_gradR4_self hq_sec.1, one_smul, sub_self]
  have hP_d : ∀ a : Fin 3, S.tangentProj4 q (d a) = d a := fun a => by
    unfold CompactT2HorizonShell3.tangentProj4
    rw [chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ a, zero_smul, sub_zero]
  have hem0 : embed4_5 0 (0 : Vec4) = 0 := by
    ext μ; fin_cases μ <;> simp [embed4_5, mkVec5]
  have hbf_zero_left : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (v : Vec5), bilinForm5 M 0 v = 0 := by
    intro M v; simp [bilinForm5]
  have hbf_zero_right : ∀ (M : Matrix (Fin 5) (Fin 5) ℝ) (u : Vec5), bilinForm5 M u 0 = 0 := by
    intro M u; simp [bilinForm5]
  have hP_lin : ∀ w : Vec4,
      ∑ k : Fin 4, w k • embed4_5 0 (S.tangentProj4 q (basisVec4 k)) =
        embed4_5 0 (S.tangentProj4 q w) := by
    intro w
    have hw_sum : w = ∑ k : Fin 4, w k • basisVec4 k := vec4_eq_sum_basis w
    have hP_w : S.tangentProj4 q w = ∑ k : Fin 4, w k • S.tangentProj4 q (basisVec4 k) := by
      conv_lhs => rw [hw_sum]
      unfold CompactT2HorizonShell3.tangentProj4
      rw [inner_sum]
      simp only [inner_smul_right, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib, mul_smul]
    rw [hP_w]
    ext μ; fin_cases μ <;> simp [embed4_5, mkVec5, Fin.sum_univ_four]
  have hbilin_col : ∀ u v : Vec4,
      (∑ i : Fin 4, ∑ j : Fin 4, u i * S.sectionGramMat4 g (embed4_5 0 q) i j * v j) =
        (@inner ℝ Vec4 _ (S.gradR4 q) u) * (@inner ℝ Vec4 _ (S.gradR4 q) v) +
        bilinForm5 (g (embed4_5 0 q))
          (embed4_5 0 (S.tangentProj4 q u)) (embed4_5 0 (S.tangentProj4 q v)) := by
    intro u v
    have hcoord : ∀ (w : Vec4) (μ : Fin 5),
        embed4_5 0 (S.tangentProj4 q w) μ =
          ∑ k : Fin 4, w k * embed4_5 0 (S.tangentProj4 q (basisVec4 k)) μ := by
      intro w μ
      rw [← hP_lin w]
      simp [Fin.sum_univ_four]
    unfold CompactT2HorizonShell3.sectionGramMat4 bilinForm5
    rw [proj4_embed4_5]
    simp_rw [hcoord u, hcoord v]
    simp only [Fin.sum_univ_four, Fin.sum_univ_five, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    ring
  have hVtGV : V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4 =
      blockDiag13Mat4 (S.sectionChartMetric3 g z3) := by
    refine Matrix.ext fun i j => ?_
    have hentry : (V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4) i j =
        ∑ k : Fin 4, ∑ l : Fin 4,
          V4 k i * S.sectionGramMat4 g (embed4_5 0 q) k l * V4 l j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hentry]
    let colV : Fin 4 → Vec4 := fun m => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun k => V4 k m
    have hcol_eq : ∀ m k : Fin 4, V4 k m = colV m k := fun _ _ => rfl
    simp_rw [hcol_eq]
    rw [hbilin_col (colV i) (colV j)]
    have hc0 : colV 0 = S.gradR4 q := by ext k; simp [colV, V4]
    have hcd : ∀ (m : Fin 4) (hm : m ≠ 0), colV m = d (m.pred hm) := by
      intro m hm; ext k; simp [colV, V4, hm]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [hc0, S.inner_gradR4_self hq_sec.1, hP_ν, hem0, hbf_zero_left]
      simp [blockDiag13Mat4]
    · subst hi
      rw [hc0, hcd j hj, chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ (j.pred hj), hP_ν, hem0, hbf_zero_left]
      simp [blockDiag13Mat4, hj]
    · subst hj
      rw [hcd i hi, hc0, chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ (i.pred hi), hP_ν, hem0, hbf_zero_right]
      simp [blockDiag13Mat4, hi]
    · rw [hcd i hi, hcd j hj, chart_pderiv3_orth_gradR4 S hy θ₁ θ₂ (i.pred hi),
          hP_d (i.pred hi), hP_d (j.pred hj)]
      simp [blockDiag13Mat4, hi, hj, CompactT2HorizonShell3.sectionChartMetric3, d, q, z3]
  have hdet_eq : (S.sectionChartMetric3 g z3).det =
      (S.sectionGramMat4 g (embed4_5 0 q)).det * (S.surfJac y) ^ 2 := by
    have hd1 : (V4.transpose * S.sectionGramMat4 g (embed4_5 0 q) * V4).det =
        (S.sectionChartMetric3 g z3).det := by
      rw [hVtGV, blockDiag13Mat4_det]
    rw [← hd1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hr : V4.det * (S.sectionGramMat4 g (embed4_5 0 q)).det * V4.det =
        (S.sectionGramMat4 g (embed4_5 0 q)).det * (V4.det) ^ 2 := by ring
    rw [hr, hVdet_sq]
  have hJ_pos : 0 < S.surfJac y := S.surfJac_pos y ⟨hy.1.le, hy.2.le⟩
  have hG_pos : 0 < (S.sectionGramMat4 g (embed4_5 0 q)).det :=
    (sectionGramMat4_posDef D hq_sec).det_pos
  rw [hdet_eq, Real.sqrt_mul hG_pos.le, Real.sqrt_sq hJ_pos.le]
  rfl

/-- The native horizon volume weight, without assuming angular invariance
under the full two-torus in the rational-frequency case. -/
def volumeWeight (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (y θ₁ θ₂ : ℝ) : ℝ :=
  S.sectionVolDensity4 g (embed4_5 0 (S.chart y θ₁ θ₂)) * S.surfJac y

lemma collarBeltMetric5_horizon_time_constant {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) (θ₁ θ₂ u : ℝ) (μ ν : Fin 5) :
    collarBeltMetric5 S g (mkVec5 u 0 y θ₁ θ₂) μ ν =
      collarBeltMetric5 S g (mkVec5 0 0 y θ₁ θ₂) μ ν := by
  let z := mkVec5 0 0 y θ₁ θ₂
  let f : Vec5→ℝ := fun w => collarBeltMetric5 S g w μ ν
  let φ : ℝ→ℝ := fun t => f (z+t • basisVec5 0)
  have hmk (t : ℝ) : z+t • basisVec5 0=mkVec5 t 0 y θ₁ θ₂ := by
    ext i
    fin_cases i <;> simp [z,mkVec5,basisVec5,EuclideanSpace.single]
  have hm (t : ℝ) : z+t • basisVec5 0∈collarBeltBox5 S := by
    rw [hmk]
    exact ⟨by simpa [mkVec5] using (show (0:ℝ)∈Ioo (-S.r₀) S.r₀ from ⟨neg_lt_zero.mpr S.hr₀,S.hr₀⟩),
      by simpa [mkVec5] using hy⟩
  have hf (t : ℝ) : HasDerivAt φ 0 t := by
    have hγ : HasDerivAt (fun t : ℝ => z+t • basisVec5 0) (basisVec5 0) t := by
      have h := (hasDerivAt_id t).smul_const (basisVec5 0)
      rw [one_smul] at h
      exact h.const_add z
    have hd := ((contDiffOn_collarBeltMetric5 S D.vacuum.smooth μ ν).contDiffAt
      ((isOpen_collarBeltBox5 S).mem_nhds (hm t))).differentiableAt (by simp)
    have hh := hd.hasFDerivAt.comp_hasDerivAt t hγ
    change HasDerivAt φ (pderiv5 0 f (z+t • basisVec5 0)) t at hh
    rw [pderiv5_zero_collarBeltMetric5_horizon D (hm t) (by rw [hmk]; simp [mkVec5]) μ ν] at hh
    exact hh
  have hh := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) u 0
  change f (z+u • basisVec5 0)=f (z+(0:ℝ) • basisVec5 0) at hh
  simpa only [hmk] using hh

lemma sectionMetric_helixInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) (θ₁ θ₂ t : ℝ) :
    S.sectionChartMetric3 g (mkVec3 y (θ₁+t*Ω₁) (θ₂+t*Ω₂)) =
      S.sectionChartMetric3 g (mkVec3 y θ₁ θ₂) := by
  ext a b
  have hx : mkVec3 y θ₁ θ₂∈beltDomain3 := hy
  have hx' : mkVec3 y (θ₁+t*Ω₁) (θ₂+t*Ω₂)∈beltDomain3 := hy
  rw [sectionChartMetric3_eq_collarBeltMetric5 S g hx',
    sectionChartMetric3_eq_collarBeltMetric5 S g hx]
  simp only [embedBelt3_5CLM_eq_mkVec5,mkVec3_apply_zero,mkVec3_apply_one,mkVec3_apply_two]
  rw [← collarBeltMetric5_horizon_time_constant D hy (θ₁+t*Ω₁) (θ₂+t*Ω₂) t]
  have heq : mkVec5 t 0 y (θ₁+t*Ω₁) (θ₂+t*Ω₂) =
      mkVec5 0 0 y θ₁ θ₂+helixShift5 Ω₁ Ω₂ t := by
    ext i
    fin_cases i <;> simp [mkVec5,helixShift5]
  rw [heq,collarBeltMetric5_helixShift5 D t]
  exact ⟨by simpa [mkVec5] using (show (0:ℝ)∈Ioo (-S.r₀) S.r₀ from ⟨neg_lt_zero.mpr S.hr₀,S.hr₀⟩),
    by simpa [mkVec5] using hy⟩

lemma volumeWeight_helixInvariant {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {y : ℝ} (hy : y∈Ioo (-1:ℝ) 1) (θ₁ θ₂ t : ℝ) :
    volumeWeight S g y (θ₁+t*Ω₁) (θ₂+t*Ω₂)=volumeWeight S g y θ₁ θ₂ := by
  unfold volumeWeight
  rw [← sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac D hy,
    ← sqrt_sectionChartMetric3_det_eq_volDensity_mul_surfJac D hy,
    sectionMetric_helixInvariant D hy]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
