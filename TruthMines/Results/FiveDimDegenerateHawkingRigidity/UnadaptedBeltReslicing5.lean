/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

/-! The genuine belt metric of the frozen unadapted data.
The adapted-belt coordinate proofs are specialized here to their
strictly weaker hypotheses; nonexpansion is used directly for the
time derivative rather than assumed torus invariance. -/

lemma collarBeltMetric5_helixShift5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) (s : ℝ)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g (w + helixShift5 Ω₁ Ω₂ s) = collarBeltMetric5 S g w := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hw' : w + helixShift5 Ω₁ Ω₂ s ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift (by simp [helixShift5]) (by simp [helixShift5])).mpr hw
  have hΦs_sm : ContDiffOn ℝ (⊤ : ℕ∞) (stationaryFlow5 Ω₁ Ω₂ s) S.collarDomain5 := by
    have hr : ContDiff ℝ (⊤ : ℕ∞) (rotT2_5 (s * Ω₁) (s * Ω₂)) :=
      contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hfn : stationaryFlow5 Ω₁ Ω₂ s =
        fun x => rotT2_5 (s * Ω₁) (s * Ω₂) x + s • basisVec5 0 := by
      ext x μ; fin_cases μ <;>
        simp [stationaryFlow5, rotT2_5, embed4_5, basisVec5, EuclideanSpace.single]
    rw [hfn]; exact (hr.add contDiff_const).contDiffOn
  have hev : (fun u => collarBeltChart5 S (u + helixShift5 Ω₁ Ω₂ s)) =ᶠ[𝓝 w]
      fun u => stationaryFlow5 Ω₁ Ω₂ s (collarBeltChart5 S u) := by
    filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu
    exact collarBeltChart5_helixShift5 S Ω₁ Ω₂ s hu
  have hJ : jacobianMat5 (collarBeltChart5 S) (w + helixShift5 Ω₁ Ω₂ s) =
      jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w) *
        jacobianMat5 (collarBeltChart5 S) w := by
    rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) (helixShift5 Ω₁ Ω₂ s)
      (contDiffOn_collarBeltChart5 S) hw']
    have hcongr : jacobianMat5 (fun u => collarBeltChart5 S (u + helixShift5 Ω₁ Ω₂ s)) w =
        jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s ∘ collarBeltChart5 S) w := by
      ext σ α
      exact partialAlong_congr_nhds basisVec5 (hev.fun_comp (proj5CLM σ)) α
    rw [hcongr]
    exact jacobianMat5_comp (isOpen_collarBeltBox5 S) hOpenDom
      (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S) hΦs_sm hw
  have hpb_s : pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ s) g (collarBeltChart5 S w) =
      g (collarBeltChart5 S w) :=
    pullbackSym2_5_stationaryFlow5_eq S hOpenDom D.vacuum.smooth D.killing_T s
      (collarBeltChart5 S w) (mapsTo_collarBeltChart5 S hw)
  unfold collarBeltMetric5 pullbackSym2_5
  rw [collarBeltChart5_helixShift5 S Ω₁ Ω₂ s hw, hJ, Matrix.transpose_mul]
  calc
    (jacobianMat5 (collarBeltChart5 S) w).transpose *
        (jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w)).transpose *
        g (stationaryFlow5 Ω₁ Ω₂ s (collarBeltChart5 S w)) *
        (jacobianMat5 (stationaryFlow5 Ω₁ Ω₂ s) (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w)
      = (jacobianMat5 (collarBeltChart5 S) w).transpose *
          pullbackSym2_5 (stationaryFlow5 Ω₁ Ω₂ s) g (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w := by
        unfold pullbackSym2_5; simp only [Matrix.mul_assoc]
    _ = (jacobianMat5 (collarBeltChart5 S) w).transpose *
          g (collarBeltChart5 S w) *
          jacobianMat5 (collarBeltChart5 S) w := by rw [hpb_s]

lemma collarBeltMetric5_one_entries {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g w 1 0 = 1 ∧
    collarBeltMetric5 S g w 0 1 = 1 ∧
    collarBeltMetric5 S g w 1 1 = 0 ∧
    (∀ a : Fin 3, collarBeltMetric5 S g w 1 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, collarBeltMetric5 S g w (spatialIdx5 a) 1 = 0) := by
  have hx : collarBeltChart5 S w ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hw
  have hSymm : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hw
  have h10 : collarBeltMetric5 S g w 1 0 = 1 := by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        colJ5_collarBeltChart5_zero S hw, D.gaussian_null_gauge _ hx]
    simp [basisVec5, EuclideanSpace.single]
  have h01 : collarBeltMetric5 S g w 0 1 = 1 := by
    have hs : collarBeltMetric5 S g w 0 1 = collarBeltMetric5 S g w 1 0 :=
      congr_fun (congr_fun hSymm 1) 0
    exact hs.trans h10
  have h11 : collarBeltMetric5 S g w 1 1 = 0 := by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        D.gaussian_null_gauge _ hx]
    simp [CompactT2HorizonShell3.radialDir5, embed4_5]
  have h1a : ∀ a : Fin 3, collarBeltMetric5 S g w 1 (spatialIdx5 a) = 0 := fun a => by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_one S hw,
        D.gaussian_null_gauge _ hx]
    exact colJ5_collarBeltChart5_spatial_zero_coord S hw a
  have ha1 : ∀ a : Fin 3, collarBeltMetric5 S g w (spatialIdx5 a) 1 = 0 := fun a => by
    have hs : collarBeltMetric5 S g w (spatialIdx5 a) 1 = collarBeltMetric5 S g w 1 (spatialIdx5 a) :=
      congr_fun (congr_fun hSymm 1) (spatialIdx5 a)
    exact hs.trans (h1a a)
  exact ⟨h10, h01, h11, h1a, ha1⟩

lemma collarBeltMetric5_eq_gncBlockMat5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) :
    collarBeltMetric5 S g w =
      gncBlockMat5 (collarBeltMetric5 S g w 0 0)
        (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a))
        (fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b)) := by
  obtain ⟨h10, h01, h11, h1a, ha1⟩ := collarBeltMetric5_one_entries D hw
  have hSymm : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hw
  ext α β
  fin_cases α <;> fin_cases β
  · rfl
  · exact h01
  · rfl
  · rfl
  · rfl
  · exact h10
  · exact h11
  · exact h1a 0
  · exact h1a 1
  · exact h1a 2
  · exact congr_fun (congr_fun hSymm 0) 2
  · exact ha1 0
  · rfl
  · rfl
  · rfl
  · exact congr_fun (congr_fun hSymm 0) 3
  · exact ha1 1
  · rfl
  · rfl
  · rfl
  · exact congr_fun (congr_fun hSymm 0) 4
  · exact ha1 2
  · rfl
  · rfl
  · rfl

theorem ricci5_collarBeltMetric5_eq_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (b a : Fin 5) :
    ricci5 (collarBeltMetric5 S g) w b a = 0 := by
  have hOpenDom : IsOpen S.collarDomain5 :=
    S.isOpen_shell.preimage contDiff_proj4.continuous
  have hOpenReg : IsOpen (collarBeltRegSet5 S g) :=
    isOpen_collarBeltRegSet5 S D.vacuum.smooth
  have hsub : collarBeltRegSet5 S g ⊆ collarBeltBox5 S := fun _ h => h.1
  have hpb := ricci_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis
    hOpenReg hOpenDom
    ((contDiffOn_collarBeltChart5 S).mono hsub)
    ((mapsTo_collarBeltChart5 S).mono_left hsub)
    D.vacuum.smooth
    (fun y hy => (D.vacuum.lorentzian y hy).isSymm)
    (fun α β => (contDiffOn_collarBeltMetric5 S D.vacuum.smooth α β).mono hsub)
    (fun _ _ => rfl)
    (fun _ hz => hz.2)
    (fun y hy => ne_of_lt (D.vacuum.lorentzian y hy).det_neg)
    hw b a
  change Coordinate.ricci
      (Coordinate.riemann (Coordinate.partialAlong basisVec5)
        (Coordinate.christoffel (Coordinate.partialAlong basisVec5) (collarBeltMetric5 S g))) w b a = 0
  rw [hpb]
  have hx : collarBeltChart5 S w ∈ S.collarDomain5 := mapsTo_collarBeltChart5 S hw.1
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun i _ => ?_
  have hr0 : ricci5 g (collarBeltChart5 S w) q i = 0 := D.vacuum.ricci_zero _ hx q i
  change ricci5 g (collarBeltChart5 S w) q i * _ * _ = 0
  rw [hr0]; ring

lemma collarBeltMetric5_inv_eq {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) :
    (collarBeltMetric5 S g w)⁻¹ =
      gncBlockInvMat5 (collarBeltMetric5 S g w 0 0)
        (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a))
        (fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b))⁻¹ := by
  let γ3 : Matrix (Fin 3) (Fin 3) ℝ :=
    fun a b => collarBeltMetric5 S g w (spatialIdx5 a) (spatialIdx5 b)
  have hG_eq := collarBeltMetric5_eq_gncBlockMat5 D hw.1
  have hSymm_G : (collarBeltMetric5 S g w).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx => (D.vacuum.lorentzian x hx).isSymm) hw.1
  have hSymm_γ : γ3.IsSymm := by
    ext a b
    exact congr_fun (congr_fun hSymm_G (spatialIdx5 a)) (spatialIdx5 b)
  have hdet_γ : γ3.det ≠ 0 := by
    intro h0
    apply hw.2
    have hdet_eq : (collarBeltMetric5 S g w).det =
        (gncBlockMat5 (collarBeltMetric5 S g w 0 0)
          (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a)) γ3).det :=
      congr_arg Matrix.det hG_eq
    have hdet_gnc := gncBlockMat5_det (collarBeltMetric5 S g w 0 0)
      (fun a => collarBeltMetric5 S g w 0 (spatialIdx5 a)) γ3
    rw [hdet_eq, hdet_gnc, h0, neg_zero]
  conv_lhs => rw [hG_eq]
  exact gncBlockMat5_inv_eq _ _ γ3 hSymm_γ hdet_γ

lemma ambient_horizon_row_eq_radialDir5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {x : Vec5} (hx : x ∈ S.horizonSet5) (ν : Fin 5) :
    g x 0 ν = S.radialDir5 x ν := by
  have hSymm : (g x).IsSymm := (D.vacuum.lorentzian x hx.1).isSymm
  have hL0K : bilinForm5 (g x) (horizonNullGen5 x) (S.radialDir5 x) = 1 := by
    rw [bilinForm5_symm hSymm, D.gaussian_null_gauge x hx.1 (horizonNullGen5 x)]
    simp [horizonNullGen5, basisVec5, EuclideanSpace.single]
  have hrow : ∀ i : Fin 4, g x 0 ⟨i.1 + 1, by omega⟩ = S.gradR4 (proj4 x) i := by
    intro i
    let W := embed4_5 0 (S.tangentProj4 (proj4 x) (basisVec4 i))
    have hW0 : W 0 = 0 := by simp [W, embed4_5]
    have hWorth : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (proj4 W) = 0 := by
      simpa [W, proj4_embed4_5] using S.inner_gradR4_tangentProj4 hx.1 (basisVec4 i)
    have h0 := D.horizon_null_normal x hx W hW0 hWorth
    have hWeq : W = basisVec5 ⟨i.1 + 1, by omega⟩ + (- S.gradR4 (proj4 x) i) • S.radialDir5 x := by
      ext σ
      fin_cases σ <;> fin_cases i <;>
        simp [W, CompactT2HorizonShell3.tangentProj4, CompactT2HorizonShell3.radialDir5,
          PiLp.inner_apply, basisVec4, basisVec5, embed4_5, EuclideanSpace.single] <;> ring
    have hexp : bilinForm5 (g x) (horizonNullGen5 x) W =
        g x 0 ⟨i.1 + 1, by omega⟩ - S.gradR4 (proj4 x) i := by
      rw [hWeq]
      have hb : ∀ u v : Vec5, bilinForm5 (g x) u v = bilinForm5 (g x) v u :=
        fun u v => bilinForm5_symm hSymm u v
      rw [hb, bilinForm5_add_left, bilinForm5_smul_left,
          hb (basisVec5 ⟨i.1 + 1, by omega⟩) (horizonNullGen5 x),
          hb (S.radialDir5 x) (horizonNullGen5 x), hL0K]
      fin_cases i <;>
        simp [bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single] <;>
        ring
    linarith
  fin_cases ν
  · have h := D.horizon_generator_null x hx
    have h00 : g x 0 0 = 0 := by
      simpa [quadForm5, bilinForm5, horizonNullGen5, basisVec5, EuclideanSpace.single,
        Fin.sum_univ_five] using h
    simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using h00
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 0
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 1
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 2
  · simpa [CompactT2HorizonShell3.radialDir5, embed4_5] using hrow 3

lemma collarBeltMetric5_horizon_zero_entries {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) :
    collarBeltMetric5 S g z 0 0 = 0 ∧
    (∀ a : Fin 3, collarBeltMetric5 S g z 0 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, collarBeltMetric5 S g z (spatialIdx5 a) 0 = 0) := by
  have hx : collarBeltChart5 S z ∈ S.horizonSet5 := collarBeltChart5_mem_horizonSet5 S hz hz1
  have hSymm : (collarBeltMetric5 S g z).IsSymm :=
    collarBeltMetric5_isSymm S (fun x hx' => (D.vacuum.lorentzian x hx').isSymm) hz
  have h00 : collarBeltMetric5 S g z 0 0 = 0 := by
    rw [collarBeltMetric5_zero_zero_eq hz, ambient_horizon_row_eq_radialDir5 D hx 0]
    simp [CompactT2HorizonShell3.radialDir5, embed4_5]
  have h0a : ∀ a : Fin 3, collarBeltMetric5 S g z 0 (spatialIdx5 a) = 0 := fun a => by
    unfold collarBeltMetric5
    rw [pullbackSym2_5_eq_bilinForm5_colJ5, colJ5_collarBeltChart5_zero S hz]
    have hproj_z : proj4 (collarBeltChart5 S z) = S.chart (z 2) (z 3) (z 4) := by
      simp [collarBeltChart5, hz1, proj4_embed4_5]
    have horth : @inner ℝ Vec4 _ (S.gradR4 (proj4 (collarBeltChart5 S z)))
        (proj4 (colJ5 (collarBeltChart5 S) z (spatialIdx5 a))) = 0 := by
      rw [hproj_z, colJ5_collarBeltChart5_horizon_spatial S hz hz1 a, proj4_embed4_5]
      exact chart_pderiv3_orth_gradR4 S hz.2 (z 3) (z 4) a
    simpa [horizonNullGen5] using D.horizon_null_normal _ hx
      (colJ5 (collarBeltChart5 S) z (spatialIdx5 a))
      (colJ5_collarBeltChart5_spatial_zero_coord S hz a) horth
  have ha0 : ∀ a : Fin 3, collarBeltMetric5 S g z (spatialIdx5 a) 0 = 0 := fun a => by
    have hs : collarBeltMetric5 S g z (spatialIdx5 a) 0 = collarBeltMetric5 S g z 0 (spatialIdx5 a) :=
      congr_fun (congr_fun hSymm 0) (spatialIdx5 a)
    exact hs.trans (h0a a)
  exact ⟨h00, h0a, ha0⟩

lemma pderiv5_collarBeltMetric5_one_eq_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (μ α : Fin 5) :
    pderiv5 μ (fun u => collarBeltMetric5 S g u 1 α) w = 0 ∧
    pderiv5 μ (fun u => collarBeltMetric5 S g u α 1) w = 0 := by
  have hc1 : ∃ c : ℝ, ∀ u ∈ collarBeltBox5 S, collarBeltMetric5 S g u 1 α = c := by
    fin_cases α
    · exact ⟨1, fun u hu => (collarBeltMetric5_one_entries D hu).1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 0⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.1 2⟩
  have hc2 : ∃ c : ℝ, ∀ u ∈ collarBeltBox5 S, collarBeltMetric5 S g u α 1 = c := by
    fin_cases α
    · exact ⟨1, fun u hu => (collarBeltMetric5_one_entries D hu).2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 0⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 1⟩
    · exact ⟨0, fun u hu => (collarBeltMetric5_one_entries D hu).2.2.2.2 2⟩
  obtain ⟨c₁, hc₁⟩ := hc1
  obtain ⟨c₂, hc₂⟩ := hc2
  constructor
  · have hev : (fun u => collarBeltMetric5 S g u 1 α) =ᶠ[𝓝 w] fun _ => c₁ := by
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu using hc₁ u hu
    rw [show pderiv5 μ (fun u => collarBeltMetric5 S g u 1 α) w =
        pderiv5 μ (fun _ => c₁) w from partialAlong_congr_nhds basisVec5 hev μ]
    exact partialAlong_const basisVec5 μ c₁ w
  · have hev : (fun u => collarBeltMetric5 S g u α 1) =ᶠ[𝓝 w] fun _ => c₂ := by
      filter_upwards [(isOpen_collarBeltBox5 S).mem_nhds hw] with u hu using hc₂ u hu
    rw [show pderiv5 μ (fun u => collarBeltMetric5 S g u α 1) w =
        pderiv5 μ (fun _ => c₂) w from partialAlong_congr_nhds basisVec5 hev μ]
    exact partialAlong_const basisVec5 μ c₂ w

lemma christoffel5_collarBeltMetric5_zero {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (μ ν : Fin 5) :
    christoffel5 (collarBeltMetric5 S g) w 0 μ ν =
      -(1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u μ ν) w := by
  have hinv := collarBeltMetric5_inv_eq D hw
  unfold christoffel5 Coordinate.christoffel
  rw [hinv, Fin.sum_univ_five]
  simp only [gncBlockInvMat5, Fin.isValue, zero_mul, one_mul, zero_add, add_zero]
  change (1 / 2 : ℝ) * (pderiv5 μ (fun u => collarBeltMetric5 S g u ν 1) w +
      pderiv5 ν (fun u => collarBeltMetric5 S g u μ 1) w -
      pderiv5 1 (fun u => collarBeltMetric5 S g u μ ν) w) = _
  rw [(pderiv5_collarBeltMetric5_one_eq_zero D hw.1 μ ν).2,
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 ν μ).2]
  ring

lemma christoffel5_collarBeltMetric5_one_one {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec5} (hw : w ∈ collarBeltRegSet5 S g) (σ : Fin 5) :
    christoffel5 (collarBeltMetric5 S g) w σ 1 1 = 0 := by
  unfold christoffel5 Coordinate.christoffel
  suffices h0 : ∑ k : Fin 5, (collarBeltMetric5 S g w)⁻¹ σ k *
      (pderiv5 1 (fun u => collarBeltMetric5 S g u 1 k) w +
        pderiv5 1 (fun u => collarBeltMetric5 S g u 1 k) w -
        pderiv5 k (fun u => collarBeltMetric5 S g u 1 1) w) = 0 by
    change (1 / 2 : ℝ) * _ = 0; rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [(pderiv5_collarBeltMetric5_one_eq_zero D hw.1 1 k).1,
      (pderiv5_collarBeltMetric5_one_eq_zero D hw.1 k 1).1]
  ring

lemma pderiv5_tangential_collarBeltMetric5_zero_row_col
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0)
    {τ : Fin 5} (hτ : τ ≠ 1) (ν : Fin 5) :
    pderiv5 τ (fun u => collarBeltMetric5 S g u 0 ν) z = 0 ∧
    pderiv5 τ (fun u => collarBeltMetric5 S g u ν 0) z = 0 := by
  have hOpen : IsOpen (collarBeltBox5 S) := isOpen_collarBeltBox5 S
  have hsm := contDiffOn_collarBeltMetric5 S D.vacuum.smooth
  fin_cases ν
  · have h := pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).1) hz hz1 hτ
    exact ⟨h, h⟩
  · exact ⟨(pderiv5_collarBeltMetric5_one_eq_zero D hz τ 0).2,
           (pderiv5_collarBeltMetric5_one_eq_zero D hz τ 0).1⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 2)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 0) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 2 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 0) hz hz1 hτ⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 3)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 1) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 3 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 1) hz hz1 hτ⟩
  · exact ⟨pderiv5_eq_zero_of_horizon_const hOpen (hsm 0 4)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.1 2) hz hz1 hτ,
      pderiv5_eq_zero_of_horizon_const hOpen (hsm 4 0)
      (fun w hw hw1 => (collarBeltMetric5_horizon_zero_entries D hw hw1).2.2 2) hz hz1 hτ⟩

/-- The ambient pullback chart has exactly constant differential under
translations along the horizon-coordinate direction. -/
lemma jacobianMat5_collarBeltChart5_shift_u (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w ∈ collarBeltBox5 S) (t : ℝ) (μ α : Fin 5) :
    jacobianMat5 (collarBeltChart5 S) (w+t • basisVec5 0) μ α =
      jacobianMat5 (collarBeltChart5 S) w μ α := by
  have hwt : w + t • basisVec5 0 ∈ collarBeltBox5 S :=
    (collarBeltBox5_add_shift
      (by simp [basisVec5, EuclideanSpace.single])
      (by simp [basisVec5, EuclideanSpace.single])).mpr hw
  rw [← jacobianMat5_comp_translate (isOpen_collarBeltBox5 S) (t • basisVec5 0)
    (contDiffOn_collarBeltChart5 S) hwt]
  change pderiv5 α (fun u => proj5CLM μ (collarBeltChart5 S (u + t • basisVec5 0))) w =
    pderiv5 α (fun u => proj5CLM μ (collarBeltChart5 S u)) w
  have hfn : (fun u => proj5CLM μ (collarBeltChart5 S (u + t • basisVec5 0))) =
      fun u => proj5CLM μ (collarBeltChart5 S u) + proj5CLM μ (t • basisVec5 0) := by
    ext u
    rw [collarBeltChart5_add_u,map_add]
  have hd_u : DifferentiableAt ℝ (fun u => proj5CLM μ (collarBeltChart5 S u)) w :=
    (((proj5CLM μ).contDiff.comp_contDiffOn (contDiffOn_collarBeltChart5 S)).contDiffAt
      ((isOpen_collarBeltBox5 S).mem_nhds hw)).differentiableAt (by simp)
  rw [hfn,pderiv5_add hd_u (differentiableAt_const _) α,pderiv5_const,add_zero]

lemma colJ5_collarBeltChart5_shift_u (S : CompactT2HorizonShell3)
    {w : Vec5} (hw : w∈collarBeltBox5 S) (t : ℝ) (α : Fin 5) :
    colJ5 (collarBeltChart5 S) (w+t • basisVec5 0) α=colJ5 (collarBeltChart5 S) w α := by
  ext μ
  exact jacobianMat5_collarBeltChart5_shift_u S hw t μ α

/-- Nonexpansion in the real frozen unadapted data implies the full
first tangential time derivative vanishes at the horizon before any
torus-invariance, affine, or meridian-orthogonality assumptions. -/
lemma pderiv5_zero_collarBeltMetric5_horizon
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltBox5 S) (hz1 : z 1 = 0) (μ ν : Fin 5) :
    pderiv5 0 (fun u => collarBeltMetric5 S g u μ ν) z = 0 := by
  have hsp (a b : Fin 3) :
      pderiv5 0 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) (spatialIdx5 b)) z=0 := by
    let x := collarBeltChart5 S z
    let V (a : Fin 3) := colJ5 (collarBeltChart5 S) z (spatialIdx5 a)
    let W (a : Fin 3) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun i =>
        pderiv3 a (fun u => S.chart (u 0) (u 1) (u 2) i) (mkVec3 (z 2) (z 3) (z 4))
    have hV (a : Fin 3) : V a=embed4_5 0 (W a) := colJ5_collarBeltChart5_horizon_spatial S hz hz1 a
    have hx : x∈S.horizonSet5 := collarBeltChart5_mem_horizonSet5 S hz hz1
    have hproj : proj4 x=S.chart (z 2) (z 3) (z 4) := by
      simp [x,collarBeltChart5,hz1,proj4_embed4_5]
    have hW (a : Fin 3) : @inner ℝ Vec4 _ (S.gradR4 (proj4 x)) (W a)=0 := by
      rw [hproj]
      exact chart_pderiv3_orth_gradR4 S hz.2 (z 3) (z 4) a
    let f := fun w => bilinForm5 (g w) (V a) (V b)
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5 := by
      unfold f bilinForm5
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        ((D.vacuum.smooth i j).mul contDiffOn_const).mul contDiffOn_const
    have hd : pderiv5 0 f x=0 := by
      dsimp [f]
      rw [hV a,hV b]
      exact D.non_expanding x hx (W a) (W b) (hW a) (hW b)
    have hG := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S)
      (contDiffOn_collarBeltMetric5 S D.vacuum.smooth (spatialIdx5 a) (spatialIdx5 b)) hz 0
    have hF := hasDerivAt_along_basis5 (isOpen_collarBeltBox5 S)
      (hf.comp (contDiffOn_collarBeltChart5 S) (mapsTo_collarBeltChart5 S)) hz 0
    have heq : (fun t : ℝ => collarBeltMetric5 S g (z+t • basisVec5 0) (spatialIdx5 a) (spatialIdx5 b)) =
        fun t => f (collarBeltChart5 S (z+t • basisVec5 0)) := by
      funext t
      unfold collarBeltMetric5
      rw [pullbackSym2_5_eq_bilinForm5_colJ5,colJ5_collarBeltChart5_shift_u S hz t,
        colJ5_collarBeltChart5_shift_u S hz t]
    rw [heq] at hG
    exact (hG.unique hF).trans ((pderiv5_zero_comp_collarBeltChart5 S hf hz).trans hd)
  have h01 : (0:Fin 5)≠1 := by decide
  fin_cases μ
  · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 ν).1
  · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 ν).1
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 2).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 2).2
    · exact hsp 0 0
    · exact hsp 0 1
    · exact hsp 0 2
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 3).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 3).2
    · exact hsp 1 0
    · exact hsp 1 1
    · exact hsp 1 2
  · fin_cases ν
    · exact (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz hz1 h01 4).2
    · exact (pderiv5_collarBeltMetric5_one_eq_zero D hz 0 4).2
    · exact hsp 2 0
    · exact hsp 2 1
    · exact hsp 2 2

lemma collarBeltMetric5_inv_horizon_entries
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    (collarBeltMetric5 S g z)⁻¹ 1 0 = 1 ∧
    (collarBeltMetric5 S g z)⁻¹ 1 1 = 0 ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ 1 (spatialIdx5 a) = 0) ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) 1 = 0) ∧
    (∀ a : Fin 3, (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 a) 0 = 0) := by
  have hinv := collarBeltMetric5_inv_eq D hz
  obtain ⟨h00, h0a, _⟩ := collarBeltMetric5_horizon_zero_entries D hz.1 hz1
  have hb0 : (fun a : Fin 3 => collarBeltMetric5 S g z 0 (spatialIdx5 a)) = fun _ => 0 :=
    funext h0a
  rw [hinv, h00, hb0]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [gncBlockInvMat5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]
  · intro a; fin_cases a <;> simp [gncBlockInvMat5, spatialIdx5]

lemma christoffel5_collarBeltMetric5_horizon_eval
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {z : Vec5} (hz : z ∈ collarBeltRegSet5 S g) (hz1 : z 1 = 0) :
    christoffel5 (collarBeltMetric5 S g) z 1 0 0 = 0 ∧
    christoffel5 (collarBeltMetric5 S g) z 1 1 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z ∧
    (∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 0 = 0) ∧
    (∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 1 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z) ∧
    (∀ a b : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) (spatialIdx5 b) = 0) ∧
    (∀ b : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) 0 0 = 0) ∧
    (∀ b a : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) 0 = 0) ∧
    (∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0) = 0 := by
  obtain ⟨hi10, hi11, hi1a, hia1, hia0⟩ := collarBeltMetric5_inv_horizon_entries D hz hz1
  have hrow1 : ∀ μ ν : Fin 5,
      christoffel5 (collarBeltMetric5 S g) z 1 μ ν =
        (1 / 2 : ℝ) * (pderiv5 μ (fun u => collarBeltMetric5 S g u ν 0) z +
          pderiv5 ν (fun u => collarBeltMetric5 S g u μ 0) z -
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ ν) z) := by
    intro μ ν
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five]
    have h2 : (collarBeltMetric5 S g z)⁻¹ 1 2 = 0 := hi1a 0
    have h3 : (collarBeltMetric5 S g z)⁻¹ 1 3 = 0 := hi1a 1
    have h4 : (collarBeltMetric5 S g z)⁻¹ 1 4 = 0 := hi1a 2
    rw [hi10, hi11, h2, h3, h4]
    ring
  have h01_ne : (0 : Fin 5) ≠ 1 := by decide
  have hsp_ne : ∀ a : Fin 3, spatialIdx5 a ≠ 1 := fun a => by fin_cases a <;> decide
  have hc100 : christoffel5 (collarBeltMetric5 S g) z 1 0 0 = 0 := by
    rw [hrow1 0 0, pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 0 0]; ring
  have hc110 : christoffel5 (collarBeltMetric5 S g) z 1 1 0 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u 0 0) z := by
    rw [hrow1 1 0]; ring
  have hc1a0 : ∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 0 = 0 :=
    fun a => by
      rw [hrow1 (spatialIdx5 a) 0,
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne a) 0).1]
      ring
  have hc1a1 : ∀ a : Fin 3, christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) 1 =
      (1 / 2 : ℝ) * pderiv5 1 (fun u => collarBeltMetric5 S g u (spatialIdx5 a) 0) z :=
    fun a => by
      rw [hrow1 (spatialIdx5 a) 1,
          (pderiv5_collarBeltMetric5_one_eq_zero D hz.1 (spatialIdx5 a) 0).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) 1]
      ring
  have hc1ab : ∀ a b : Fin 3,
      christoffel5 (collarBeltMetric5 S g) z 1 (spatialIdx5 a) (spatialIdx5 b) = 0 :=
    fun a b => by
      rw [hrow1 (spatialIdx5 a) (spatialIdx5 b),
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne a) (spatialIdx5 b)).2,
          (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (hsp_ne b) (spatialIdx5 a)).2,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 (spatialIdx5 a) (spatialIdx5 b)]
      ring
  have hcba_gen : ∀ (b : Fin 3) {μ : Fin 5}, μ ≠ 1 →
      christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) μ 0 = 0 := by
    intro b μ hμ
    unfold christoffel5 Coordinate.christoffel
    rw [Fin.sum_univ_five, hia0 b, hia1 b]
    have hp2 : pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have hp3 : pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have hp4 : pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z = 0 :=
      (pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 (by decide) μ).2
    have h2 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 2) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 2) z -
        pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 2).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 2, hp2]
      ring
    have h3 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 3) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 3) z -
        pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 3).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 3, hp3]
      ring
    have h4 : pderiv5 μ (fun u => collarBeltMetric5 S g u 0 4) z +
        pderiv5 0 (fun u => collarBeltMetric5 S g u μ 4) z -
        pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z = 0 := by
      rw [(pderiv5_tangential_collarBeltMetric5_zero_row_col D hz.1 hz1 hμ 4).1,
          pderiv5_zero_collarBeltMetric5_horizon D hz.1 hz1 μ 4, hp4]
      ring
    change (1 / 2 : ℝ) * (0 * _ + 0 * _ +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 2 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 2) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 2) z -
          pderiv5 2 (fun u => collarBeltMetric5 S g u μ 0) z) +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 3 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 3) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 3) z -
          pderiv5 3 (fun u => collarBeltMetric5 S g u μ 0) z) +
      (collarBeltMetric5 S g z)⁻¹ (spatialIdx5 b) 4 *
        (pderiv5 μ (fun u => collarBeltMetric5 S g u 0 4) z +
          pderiv5 0 (fun u => collarBeltMetric5 S g u μ 4) z -
          pderiv5 4 (fun u => collarBeltMetric5 S g u μ 0) z)) = 0
    rw [h2, h3, h4]; ring
  have hcb00 : ∀ b : Fin 3, christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) 0 0 = 0 :=
    fun b => hcba_gen b h01_ne
  have hcbA0 : ∀ b a : Fin 3,
      christoffel5 (collarBeltMetric5 S g) z (spatialIdx5 b) (spatialIdx5 a) 0 = 0 :=
    fun b a => hcba_gen b (hsp_ne a)
  have htr : ∑ σ : Fin 5, christoffel5 (collarBeltMetric5 S g) z σ σ 0 = 0 := by
    rw [Fin.sum_univ_five, christoffel5_collarBeltMetric5_zero D hz 0 0, hc110]
    have h2 : christoffel5 (collarBeltMetric5 S g) z 2 2 0 = 0 := hcbA0 0 0
    have h3 : christoffel5 (collarBeltMetric5 S g) z 3 3 0 = 0 := hcbA0 1 1
    have h4 : christoffel5 (collarBeltMetric5 S g) z 4 4 0 = 0 := hcbA0 2 2
    rw [h2, h3, h4]; ring
  exact ⟨hc100, hc110, hc1a0, hc1a1, hc1ab, hcb00, hcbA0, htr⟩

end UnadaptedReslicing

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
