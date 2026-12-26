module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarTubularChart4
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonBoundary4
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarQuotients
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.BoostedCollarWaveCoeffs
public import TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension.PolygonalErgoregionSweep

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff Real Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension

/-! ### 3B. Quotient Optical Flowboxes, Quasi-Horizon Non-Collapse, and Deep Polygonal Sweep -/

/-- Pure `4 × 4` Lorentzian linear algebra: any `M`-isometry `J` with `0 < J.det` fixing
`e₀ = ![1, 0, 0, 0]` (`M 0 0 < 0`) whose transpose fixes two spatially linearly independent
covectors `dX, dY` with `dX 0 = dY 0 = 0` equals `1`. -/
lemma matrix4_eq_one_of_iso_fix_three_pes
    {M J : Matrix (Fin 4) (Fin 4) ℝ}
    (hlor : IsLorentzianMatrix4 M)
    (hM00 : M 0 0 < 0)
    (hiso : J.transpose * M * J = M)
    (hdet_pos : 0 < J.det)
    (hJe0 : J.mulVec (toLeg4 (basisVec4 0)) = toLeg4 (basisVec4 0))
    {dX dY : Fin 4 → ℝ}
    (hdX0 : dX 0 = 0) (hdY0 : dY 0 = 0)
    (hJdX : J.transpose.mulVec dX = dX)
    (hJdY : J.transpose.mulVec dY = dY)
    (hlin : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → ∃ i : Fin 3, a * dX i.succ + b * dY i.succ ≠ 0) :
    J = 1 := by
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hM_symm : ∀ a b : Fin 4, M a b = M b a := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm b) a
    simpa only [Matrix.transpose_apply] using this
  have hsym_dot : ∀ x y : Fin 4 → ℝ, dotProduct (M.mulVec x) y = dotProduct x (M.mulVec y) := by
    intro x y
    change (∑ a : Fin 4, (∑ b : Fin 4, M a b * x b) * y a) =
      ∑ a : Fin 4, x a * (∑ b : Fin 4, M a b * y b)
    simp only [Fin.sum_univ_four]
    rw [hM_symm 1 0, hM_symm 2 0, hM_symm 3 0, hM_symm 2 1, hM_symm 3 1, hM_symm 3 2]
    ring
  let v₀ : Fin 4 → ℝ := toLeg4 (basisVec4 0)
  let v₁ : Fin 4 → ℝ := M⁻¹.mulVec dX
  let v₂ : Fin 4 → ℝ := M⁻¹.mulVec dY
  have hv₀_val : v₀ 0 = 1 ∧ v₀ 1 = 0 ∧ v₀ 2 = 0 ∧ v₀ 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hJ_grad : ∀ ξ : Fin 4 → ℝ, J.transpose.mulVec ξ = ξ →
      J.mulVec (M⁻¹.mulVec ξ) = M⁻¹.mulVec ξ := by
    intro ξ hξ
    have hJtM_unit : IsUnit (J.transpose * M).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact (isUnit_iff_ne_zero.mpr hdet_pos.ne').mul hM_unit
    have h1 : (J.transpose * M).mulVec (J.mulVec (M⁻¹.mulVec ξ)) = ξ := by
      rw [Matrix.mulVec_mulVec, hiso, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have h2 : (J.transpose * M).mulVec (M⁻¹.mulVec ξ) = ξ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit,
        Matrix.mul_one, hξ]
    calc J.mulVec (M⁻¹.mulVec ξ)
        = ((J.transpose * M)⁻¹ * (J.transpose * M)).mulVec (J.mulVec (M⁻¹.mulVec ξ)) := by
            rw [Matrix.nonsing_inv_mul _ hJtM_unit, Matrix.one_mulVec]
      _ = (J.transpose * M)⁻¹.mulVec ((J.transpose * M).mulVec (J.mulVec (M⁻¹.mulVec ξ))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (J.transpose * M)⁻¹.mulVec ((J.transpose * M).mulVec (M⁻¹.mulVec ξ)) := by
            rw [h1, h2]
      _ = ((J.transpose * M)⁻¹ * (J.transpose * M)).mulVec (M⁻¹.mulVec ξ) := by
            rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec ξ := by
            rw [Matrix.nonsing_inv_mul _ hJtM_unit, Matrix.one_mulVec]
  have hJv₁ : J.mulVec v₁ = v₁ := hJ_grad dX hJdX
  have hJv₂ : J.mulVec v₂ = v₂ := hJ_grad dY hJdY
  let c₀ : ℝ := dX 2 * dY 3 - dX 3 * dY 2
  let c₁ : ℝ := dX 3 * dY 1 - dX 1 * dY 3
  let c₂ : ℝ := dX 1 * dY 2 - dX 2 * dY 1
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0 := by
    by_contra hcz; push Not at hcz
    rcases hcz with ⟨h0, h1, h2⟩
    dsimp only [c₀, c₁, c₂] at h0 h1 h2
    obtain ⟨i₀, hi₀⟩ := hlin 1 0 (Or.inl one_ne_zero)
    simp only [one_mul, zero_mul, add_zero] at hi₀
    obtain ⟨j₀, hj₀⟩ := hlin (-dY i₀.succ) (dX i₀.succ) (Or.inr hi₀)
    apply hj₀
    have hs0 : (0 : Fin 3).succ = 1 := rfl
    have hs1 : (1 : Fin 3).succ = 2 := rfl
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    fin_cases i₀ <;> fin_cases j₀ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs0, hs1, hs2] <;>
      linarith
  let t₃ : ℝ := -(M 0 1 * c₀ + M 0 2 * c₁ + M 0 3 * c₂) / M 0 0
  let v₃ : Fin 4 → ℝ := fun μ =>
    if μ = 0 then t₃ else if μ = 1 then c₀ else if μ = 2 then c₁ else c₂
  have hv₃_val : v₃ 0 = t₃ ∧ v₃ 1 = c₀ ∧ v₃ 2 = c₁ ∧ v₃ 3 = c₂ := ⟨rfl, rfl, rfl, rfl⟩
  have hv₃_ne : v₃ ≠ 0 := by
    intro h0
    have h1 : c₀ = 0 := by rw [← hv₃_val.2.1, h0]; rfl
    have h2 : c₁ = 0 := by rw [← hv₃_val.2.2.1, h0]; rfl
    have h3 : c₂ = 0 := by rw [← hv₃_val.2.2.2, h0]; rfl
    tauto
  have hMv0 : M.mulVec v₀ = fun μ => M μ 0 := by
    ext μ; unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1, hv₀_val.2.2.1, hv₀_val.2.2.2]; ring
  have hMv1 : M.mulVec v₁ = dX := by
    dsimp only [v₁]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hMv2 : M.mulVec v₂ = dY := by
    dsimp only [v₂]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hv₃_orth0 : dotProduct (M.mulVec v₀) v₃ = 0 := by
    rw [hMv0]; change (∑ μ : Fin 4, M μ 0 * v₃ μ) = 0
    rw [Fin.sum_univ_four, hv₃_val.1, hv₃_val.2.1, hv₃_val.2.2.1, hv₃_val.2.2.2,
      hM_symm 1 0, hM_symm 2 0, hM_symm 3 0]
    dsimp only [t₃]; field_simp [hM00.ne]; ring
  have hv₃_orth1 : dotProduct (M.mulVec v₁) v₃ = 0 := by
    rw [hMv1]; unfold dotProduct
    rw [Fin.sum_univ_four, hdX0, hv₃_val.1, hv₃_val.2.1, hv₃_val.2.2.1, hv₃_val.2.2.2]
    dsimp only [c₀, c₁, c₂]; ring
  have hv₃_orth2 : dotProduct (M.mulVec v₂) v₃ = 0 := by
    rw [hMv2]; unfold dotProduct
    rw [Fin.sum_univ_four, hdY0, hv₃_val.1, hv₃_val.2.1, hv₃_val.2.2.1, hv₃_val.2.2.2]
    dsimp only [c₀, c₁, c₂]; ring
  have hv₃_pos : 0 < dotProduct v₃ (M.mulVec v₃) := by
    have hb0 : ∀ μ : Fin 4, basisVec4 0 μ = v₀ μ := fun _ => rfl
    have hq0 : killingNorm4 stationaryVec4 (fun _ => M) 0 < 0 := by
      unfold killingNorm4 quadForm4 bilinForm4 stationaryVec4
      simp only [hb0, Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1, hv₀_val.2.2.1, hv₀_val.2.2.2]
      linarith only [hM00]
    have hbil : bilinForm4 M (basisVec4 0) (toLeg4.symm v₃) = 0 := by
      rw [← hv₃_orth0, hMv0]; unfold bilinForm4
      change (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * (basisVec4 0) μ * (toLeg4.symm v₃) ν) =
        ∑ μ : Fin 4, M μ 0 * v₃ μ
      simp only [hb0, toLeg4_symm_apply, Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1,
        hv₀_val.2.2.1, hv₀_val.2.2.2]
      rw [hM_symm 1 0, hM_symm 2 0, hM_symm 3 0]; ring
    have hsp := spacelike_of_lorentzian_orth_timelike_ci hlor hq0 hbil
      (fun h0 => hv₃_ne (by ext μ; exact congr_arg (fun w : Vec4 => w μ) h0))
    have hq_eq : quadForm4 M (toLeg4.symm v₃) = dotProduct v₃ (M.mulVec v₃) := by
      change (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * v₃ μ * v₃ ν) =
        ∑ μ : Fin 4, v₃ μ * (∑ ν : Fin 4, M μ ν * v₃ ν)
      simp only [Fin.sum_univ_four]; ring
    rwa [← hq_eq]
  let colVec : Fin 4 → Fin 4 → ℝ := fun k =>
    if k = 0 then v₀ else if k = 1 then v₁ else if k = 2 then v₂ else v₃
  have hcol_val : colVec 0 = v₀ ∧ colVec 1 = v₁ ∧ colVec 2 = v₂ ∧ colVec 3 = v₃ :=
    ⟨rfl, rfl, rfl, rfl⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ k => colVec k μ
  have hB_ker : ∀ α : Fin 4 → ℝ, B.mulVec α = 0 → α = 0 := by
    intro α hα
    have hcomb : α 0 • v₀ + α 1 • v₁ + α 2 • v₂ + α 3 • v₃ = 0 := by
      ext μ; have hμ := congr_fun hα μ
      change (∑ k : Fin 4, colVec k μ * α k) = 0 at hμ
      rw [Fin.sum_univ_four, hcol_val.1, hcol_val.2.1, hcol_val.2.2.1, hcol_val.2.2.2] at hμ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith only [hμ]
    have h3 : dotProduct (α 0 • v₀ + α 1 • v₁ + α 2 • v₂ + α 3 • v₃) (M.mulVec v₃) = 0 := by
      rw [hcomb, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← hsym_dot v₀ v₃, ← hsym_dot v₁ v₃, ← hsym_dot v₂ v₃,
      hv₃_orth0, hv₃_orth1, hv₃_orth2, mul_zero, zero_add] at h3
    have hα3 : α 3 = 0 := (mul_eq_zero.mp h3).resolve_right hv₃_pos.ne'
    rw [hα3, zero_smul, add_zero] at hcomb
    have hMc : M.mulVec (α 0 • v₀ + α 1 • v₁ + α 2 • v₂) = 0 := by
      rw [hcomb, Matrix.mulVec_zero]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hMv0, hMv1, hMv2] at hMc
    have h0c := congr_fun hMc 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdX0, hdY0, mul_zero, add_zero,
      Pi.zero_apply] at h0c
    have hα0 : α 0 = 0 := (mul_eq_zero.mp h0c).resolve_right hM00.ne
    rw [hα0, zero_smul, zero_add] at hMc
    have h12 : α 1 = 0 ∧ α 2 = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := hlin (α 1) (α 2) (by tauto)
      exact hi (by simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congr_fun hMc i.succ)
    ext k; fin_cases k
    · exact hα0
    · exact h12.1
    · exact h12.2
    · exact hα3
  have hB_unit : IsUnit B.det := by
    apply (Matrix.isUnit_iff_isUnit_det B).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : B.mulVec g = 0 := by
      ext μ; have := congr_fun hg μ
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, mul_comm (g _), Pi.zero_apply] using this
    exact fun k => congr_fun (hB_ker g hmul) k
  let β : Fin 4 → ℝ := B⁻¹.mulVec (J.mulVec v₃)
  have hJv₃_eq : J.mulVec v₃ = β 0 • v₀ + β 1 • v₁ + β 2 • v₂ + β 3 • v₃ := by
    have hBB : B.mulVec β = J.mulVec v₃ := by
      dsimp only [β]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
    ext μ; have hμ := congr_fun hBB.symm μ
    change (J.mulVec v₃) μ = ∑ k : Fin 4, colVec k μ * β k at hμ
    rw [Fin.sum_univ_four, hcol_val.1, hcol_val.2.1, hcol_val.2.2.1, hcol_val.2.2.2] at hμ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hμ]
  have hJ_iso_bilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (M.mulVec (J.mulVec x)) (J.mulVec y) = dotProduct (M.mulVec x) y := by
    intro x y
    calc
      dotProduct (M.mulVec (J.mulVec x)) (J.mulVec y)
          = dotProduct (J.mulVec x) (M.mulVec (J.mulVec y)) := hsym_dot _ _
      _ = dotProduct x ((J.transpose * M * J).mulVec y) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
      _ = dotProduct (M.mulVec x) y := by rw [hiso, hsym_dot]
  let w_diff : Fin 4 → ℝ := β 0 • v₀ + β 1 • v₁ + β 2 • v₂
  have hw_eq : w_diff = J.mulVec v₃ - β 3 • v₃ := by
    ext μ; have := congr_fun hJv₃_eq μ
    simp only [w_diff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at this ⊢; linarith only [this]
  have hw_M_zero : M.mulVec w_diff = 0 := by
    have hBt : B.transpose.mulVec (M.mulVec w_diff) = 0 := by
      ext k
      have hk : (B.transpose.mulVec (M.mulVec w_diff)) k =
          dotProduct (M.mulVec (colVec k)) w_diff := by
        rw [hsym_dot (colVec k) w_diff]
        change (∑ μ : Fin 4, colVec k μ * (M.mulVec w_diff) μ) =
          ∑ μ : Fin 4, colVec k μ * (M.mulVec w_diff) μ
        rfl
      rw [hk]; simp only [Pi.zero_apply]
      fin_cases k
      · change dotProduct (M.mulVec (colVec 0)) w_diff = 0
        have hJv₀ : J.mulVec v₀ = v₀ := hJe0
        rw [hcol_val.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth0, smul_zero, sub_zero,
          ← hJv₀, hJ_iso_bilin, hv₃_orth0]
      · change dotProduct (M.mulVec (colVec 1)) w_diff = 0
        rw [hcol_val.2.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth1, smul_zero, sub_zero,
          ← hJv₁, hJ_iso_bilin, hv₃_orth1]
      · change dotProduct (M.mulVec (colVec 2)) w_diff = 0
        rw [hcol_val.2.2.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth2, smul_zero, sub_zero,
          ← hJv₂, hJ_iso_bilin, hv₃_orth2]
      · change dotProduct (M.mulVec (colVec 3)) w_diff = 0
        rw [hcol_val.2.2.2]; dsimp only [w_diff]
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          hsym_dot v₃ v₀, dotProduct_comm v₃, hv₃_orth0,
          hsym_dot v₃ v₁, dotProduct_comm v₃, hv₃_orth1,
          hsym_dot v₃ v₂, dotProduct_comm v₃, hv₃_orth2]
        simp only [smul_zero, add_zero]
    have hBt_unit : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
    have hinv := congr_arg (fun u => (B.transpose)⁻¹.mulVec u) hBt
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBt_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hw_zero : w_diff = 0 := by
    have hinv := congr_arg (fun u => M⁻¹.mulVec u) hw_M_zero
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hJv₃_smul : J.mulVec v₃ = β 3 • v₃ := sub_eq_zero.mp (hw_eq.symm.trans hw_zero)
  let diagVec : Fin 4 → ℝ := fun k => if k = 3 then β 3 else 1
  have hJB_eq : J * B = B * Matrix.diagonal diagVec := by
    ext μ k
    have hcol_J : (J * B) μ k = (J.mulVec (colVec k)) μ := by
      unfold Matrix.mulVec dotProduct; rw [Matrix.mul_apply]; rfl
    have hcol_B : (B * Matrix.diagonal diagVec) μ k = colVec k μ * diagVec k := by
      rw [Matrix.mul_apply]; unfold Matrix.diagonal
      simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hcol_J, hcol_B]
    fin_cases k
    · change (J.mulVec (colVec 0)) μ = colVec 0 μ * diagVec 0
      rw [hcol_val.1, hJe0]; change v₀ μ = v₀ μ * 1; ring
    · change (J.mulVec (colVec 1)) μ = colVec 1 μ * diagVec 1
      rw [hcol_val.2.1, hJv₁]; change v₁ μ = v₁ μ * 1; ring
    · change (J.mulVec (colVec 2)) μ = colVec 2 μ * diagVec 2
      rw [hcol_val.2.2.1, hJv₂]; change v₂ μ = v₂ μ * 1; ring
    · change (J.mulVec (colVec 3)) μ = colVec 3 μ * diagVec 3
      rw [hcol_val.2.2.2, hJv₃_smul]; change (β 3 • v₃) μ = v₃ μ * β 3
      dsimp only [Pi.smul_apply, smul_eq_mul]; ring
  have hdet_JB := congr_arg Matrix.det hJB_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four] at hdet_JB
  have hd_prod : diagVec 0 * diagVec 1 * diagVec 2 * diagVec 3 = β 3 := by
    change (1 : ℝ) * 1 * 1 * β 3 = β 3; ring
  rw [hd_prod] at hdet_JB
  have hdet_J_eq : J.det = β 3 :=
    mul_right_cancel₀ (isUnit_iff_ne_zero.mp hB_unit) (by linarith only [hdet_JB])
  have hβ3_pos : 0 < β 3 := by rwa [← hdet_J_eq]
  have hβ3_sq : (β 3) ^ 2 = 1 := by
    have hnorm := hJ_iso_bilin v₃ v₃
    rw [hJv₃_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hsym_dot v₃ v₃] at hnorm
    simp only [smul_eq_mul] at hnorm
    exact mul_right_cancel₀ hv₃_pos.ne' (by linarith only [hnorm])
  have hβ3_one : β 3 = 1 := (sq_eq_one_iff.mp hβ3_sq).resolve_right (by linarith only [hβ3_pos])
  have hdiag1 : Matrix.diagonal diagVec = 1 := by
    ext a b
    dsimp only [Matrix.diagonal, Matrix.of_apply, diagVec, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, hβ3_one]
  rw [hdiag1, Matrix.mul_one] at hJB_eq
  have := congr_arg (· * B⁻¹) hJB_eq
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_unit, Matrix.mul_one,
    Matrix.one_mul] using this


/-- If `W ⊆ S.Q` is open and connected and `(Z, Φ)` is an effective `2π`-periodic stationary
Killing flow on `stationaryCylinder4 W` with `0 < W[T, Z](0, q)` on `W ∩ {0 ≤ X₃}` and vanishing
twist contraction `Z · ω_T = 0`, then `spatialProj4 (Z (0, q)) ≠ 0` at every `q ∈ W` where either
`0 ≤ X₃ q` or `(dX, dY)` are spatially linearly independent at `(0, q)`. -/
lemma periodic_flow_spatial_Z_ne_zero_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ)
    {W : Set Vec3} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_sub_Q : W ⊆ S.Q)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hFlow : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
    (hZ_twist : ∀ x ∈ stationaryCylinder4 W,
      ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0)
    (hOrb : ∀ q ∈ W, 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
    {q : Vec3} (hq_W : q ∈ W)
    (hq_cond : 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) ∨
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        ∃ i : Fin 3,
          a * pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) +
            b * pderiv4 i.succ (fun z => Y₃ (spatialProj4 z)) (spacetimePoint4 0 q) ≠ 0) :
    spatialProj4 (Z (spacetimePoint4 0 q)) ≠ 0 := by
  intro hsp_zero
  let x₀ : Vec4 := spacetimePoint4 0 q
  have hx₀_W : x₀ ∈ stationaryCylinder4 W := hq_W
  have hZ_time := stationaryEffectivePeriodicFlow4_time_indep hW_open hFlow
  have hZq_succ : ∀ i : Fin 3, Z x₀ i.succ = 0 := fun i => by
    change spatialProj4 (Z x₀) i = 0; rw [hsp_zero]; rfl
  have hZq_col : Z x₀ = (Z x₀ 0) • basisVec4 0 := by
    ext μ; refine Fin.cases ?_ ?_ μ
    · change Z x₀ 0 = Z x₀ 0 * basisVec4 0 0
      have h00 : basisVec4 0 0 = 1 := rfl
      rw [h00, mul_one]
    · intro i
      change Z x₀ i.succ = Z x₀ 0 * basisVec4 0 i.succ
      have h0i : basisVec4 0 i.succ = 0 := by fin_cases i <;> rfl
      rw [hZq_succ i, h0i, mul_zero]
  rcases hq_cond with hX_nn | hlin
  · have hpos := hOrb q hq_W hX_nn
    have hzero : orbitAreaInvariant4 stationaryVec4 Z S.g x₀ = 0 := by
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      change (bilinForm4 (S.g x₀) (basisVec4 0) (Z x₀)) ^ 2 -
        bilinForm4 (S.g x₀) (basisVec4 0) (basisVec4 0) * bilinForm4 (S.g x₀) (Z x₀) (Z x₀) = 0
      rw [hZq_col, bilinForm4_smul_right_qh, bilinForm4_smul_left_qh, bilinForm4_smul_right_qh]
      ring
    linarith only [hpos, hzero]
  · let c₀ : ℝ := Z x₀ 0
    have hΦ_eq : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        Φ θ x₀ = spacetimePoint4 (θ * c₀) q := by
      refine ode_unique_on_Icc_normed (isOpen_stationaryCylinder4_e4 hW_open)
        (hFlow.smooth_Z.of_le (by simp))
        ⟨le_rfl, (mul_pos two_pos Real.pi_pos).le⟩
        (fun θ _ => hFlow.flow_maps θ hx₀_W)
        (fun _ _ => hq_W)
        (fun θ _ => hasDerivAt_statPeriodicFlow4 hFlow hx₀_W θ)
        (fun θ _ => ?_)
        (by rw [hFlow.flow_zero x₀ hx₀_W, zero_mul])
      rw [vec4_hasDerivAt_iff_coords]
      intro μ
      rw [hZ_time q hq_W (θ * c₀)]
      refine Fin.cases ?_ ?_ μ
      · have hhd := (hasDerivAt_id θ).mul_const c₀
        rw [one_mul] at hhd
        exact hhd
      · intro i
        rw [hZq_succ i]; exact hasDerivAt_const θ (q i)
    have h2pi := hΦ_eq (2 * Real.pi) ⟨(mul_pos two_pos Real.pi_pos).le, le_rfl⟩
    rw [hFlow.flow_period x₀ hx₀_W] at h2pi
    have hc₀_zero : c₀ = 0 := by
      have h0 := congr_arg (fun v : Vec4 => v 0) h2pi
      change (0 : ℝ) = 2 * Real.pi * c₀ at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (mul_pos two_pos Real.pi_pos).ne'
    have hZ_zero : Z x₀ = 0 := by
      rw [hZq_col]; change c₀ • basisVec4 0 = 0; rw [hc₀_zero, zero_smul]
    have hΦ_fix : ∀ θ : ℝ, Φ θ x₀ = x₀ := by
      intro θ
      let a := min 0 θ; let b := max 0 θ
      exact ode_unique_on_Icc_normed (isOpen_stationaryCylinder4_e4 hW_open)
        (hFlow.smooth_Z.of_le (by simp))
        (t₀ := 0) ⟨min_le_left 0 θ, le_max_left 0 θ⟩
        (fun s _ => hFlow.flow_maps s hx₀_W) (fun _ _ => hx₀_W)
        (fun s _ => hasDerivAt_statPeriodicFlow4 hFlow hx₀_W s)
        (fun s _ => by rw [hZ_zero]; exact hasDerivAt_const s x₀)
        (hFlow.flow_zero x₀ hx₀_W) θ ⟨min_le_right 0 θ, le_max_right 0 θ⟩
    let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
    let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
    have hU_open : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4_e4 hW_open
    have hW_sub_Ω : W ⊆ S.Ω₃ := hW_sub_Q.trans S.Q_sub_Ω₃
    have hx₀_Ω : x₀ ∈ stationaryCylinder4 S.Ω₃ := hW_sub_Ω hx₀_W
    have hg_sm := S.horizon_data.vacuum.smooth
    have hg_lor := S.horizon_data.vacuum.lorentzian
    have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
      have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
      rw [hfn]; exact hg_sm 0 0
    have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
      hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
    have hX_neg : X x₀ < 0 := by
      by_contra hnn; push Not at hnn
      have hpos := hOrb q hq_W hnn
      have h0 : orbitAreaInvariant4 stationaryVec4 Z S.g x₀ = 0 := by
        unfold orbitAreaInvariant4 killingNorm4 quadForm4
        rw [hZ_zero]
        have hz0 : ∀ v : Vec4, bilinForm4 (S.g x₀) v 0 = 0 := fun v => by
          unfold bilinForm4; simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero,
            Finset.sum_const_zero]
        rw [hz0 (stationaryVec4 x₀), hz0 0]; ring
      linarith only [hpos, h0]
    have hXY_inv : ∀ θ : ℝ, ∀ z ∈ stationaryCylinder4 W,
        X (Φ θ z) = X z ∧ Y (Φ θ z) = Y z := by
      intro θ z hz
      refine ⟨?_, ?_⟩
      · obtain ⟨hq_θ, _, hX_orb, _⟩ :=
          S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hW_open hW_sub_Q hFlow hz θ
        have hΦ_sp : Φ θ z = spacetimePoint4 ((Φ θ z) 0) (spatialProj4 (Φ θ z)) :=
          (spacetimePoint4_spatialProj4_e4 (Φ θ z)).symm
        dsimp only [X]
        conv_lhs => rw [hΦ_sp]
        rw [S.killingNorm_stationary_spacetimePoint4_eq (hW_sub_Ω hq_θ) ((Φ θ z) 0)]
        exact hX_orb
      · let a := min 0 θ; let b := max 0 θ
        have hY_const : ∀ s ∈ Icc a b, HasDerivAt (fun u => Y (Φ u z)) 0 s := by
          intro s _
          have hΦs_W : Φ s z ∈ stationaryCylinder4 W := hFlow.flow_maps s hz
          have hYd : DifferentiableAt ℝ Y (Φ s z) :=
            (hY_cd.contDiffAt ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds
              (hW_sub_Ω hΦs_W))).differentiableAt (by simp)
          have hcomp := hYd.hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_statPeriodicFlow4 hFlow hz s)
          have hval : fderiv ℝ Y (Φ s z) (Z (Φ s z)) = 0 := by
            conv_lhs => rw [vec4_eq_sum_basisVec4 (Z (Φ s z))]
            rw [map_sum]
            simp only [map_smul, smul_eq_mul]
            have hsum : ∑ μ : Fin 4, Z (Φ s z) μ * (fderiv ℝ Y (Φ s z)) (basisVec4 μ) =
                ∑ μ : Fin 4, Z (Φ s z) μ * twistOneForm4 S.g stationaryVec4 (Φ s z) μ :=
              Finset.sum_congr rfl fun μ _ => by
                rw [← hY_pd (Φ s z) (hW_sub_Ω hΦs_W) μ]; rfl
            rw [hsum, hZ_twist (Φ s z) hΦs_W]
          rwa [hval] at hcomp
        rcases eq_or_lt_of_le (min_le_max (a := 0) (b := θ)) with hab | hlt_ab
        · have hθ0 : θ = 0 := by
            linarith [hab, min_le_left 0 θ, le_max_left 0 θ, min_le_right 0 θ, le_max_right 0 θ]
          rw [hθ0, hFlow.flow_zero z hz]
        · have hY_eq := Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
            (fun s hs => (hY_const s hs).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hY_const s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
                (uniqueDiffOn_Icc hlt_ab s hs)]
              ext1
              simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero, _root_.zero_apply])
            ⟨min_le_right 0 θ, le_max_right 0 θ⟩ ⟨min_le_left 0 θ, le_max_left 0 θ⟩
          simpa only [hFlow.flow_zero z hz] using hY_eq
    have hΦ_cd_θ : ∀ θ : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ θ) (stationaryCylinder4 W) := fun θ =>
      hFlow.smooth_flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y hy => ⟨Set.mem_univ θ, hy⟩
    have hdet_cont : Continuous (fun θ : ℝ => (jacobianMat4 (Φ θ) x₀).det) := by
      have hentry_cont : ∀ μ ν : Fin 4, Continuous (fun θ : ℝ => jacobianMat4 (Φ θ) x₀ μ ν) := by
        intro μ ν
        let f_un : ℝ × Vec4 → ℝ := fun p => Φ p.1 p.2 μ
        have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_un (Set.univ ×ˢ stationaryCylinder4 W) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.contDiffOn (s := Set.univ)).comp
            hFlow.smooth_flow (fun _ _ => Set.mem_univ _)
        have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 W) :=
          isOpen_univ.prod hU_open
        let ev_ν : ((ℝ × Vec4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 ν)
        have hfd_cont : ContinuousOn (fun p : ℝ × Vec4 => fderiv ℝ f_un p (0, basisVec4 ν))
            (Set.univ ×ˢ stationaryCylinder4 W) :=
          ((ev_ν.contDiff.contDiffOn (s := Set.univ)).comp
            (hf_cd.fderivWithin hopen_prod.uniqueDiffOn (m := 1) (by norm_num))
            (fun _ _ => Set.mem_univ _)).continuousOn.congr fun p hp => by
              simp only [Function.comp_apply, ev_ν, ContinuousLinearMap.apply_apply,
                fderivWithin_eq_fderiv (hopen_prod.uniqueDiffWithinAt hp)
                  ((hf_cd.contDiffAt (hopen_prod.mem_nhds hp)).differentiableAt (by simp))]
        have hslice : ∀ θ : ℝ,
            jacobianMat4 (Φ θ) x₀ μ ν = fderiv ℝ f_un (θ, x₀) (0, basisVec4 ν) := by
          intro θ
          have hd_un : DifferentiableAt ℝ f_un (θ, x₀) :=
            (hf_cd.contDiffAt (hopen_prod.mem_nhds ⟨Set.mem_univ θ, hx₀_W⟩)).differentiableAt
              (by simp)
          have hcomp := hd_un.hasFDerivAt.comp x₀
            ((hasFDerivAt_const θ x₀).prodMk (hasFDerivAt_id x₀))
          unfold jacobianMat4 pderiv4
          change fderiv ℝ (f_un ∘ fun y => (θ, y)) x₀ (basisVec4 ν) = _
          rw [hcomp.fderiv]; rfl
        simp_rw [hslice]
        exact hfd_cont.comp_continuous (continuous_id.prodMk continuous_const)
          fun θ => ⟨Set.mem_univ θ, hx₀_W⟩
      have hfn : (fun θ : ℝ => (jacobianMat4 (Φ θ) x₀).det) =
          fun θ => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ μ : Fin 4, jacobianMat4 (Φ θ) x₀ (σ μ) μ := by
        ext θ; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
      rw [hfn]
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun μ _ => hentry_cont (σ μ) μ)
    have hjac_zero : jacobianMat4 (Φ 0) x₀ = 1 := by
      have hev : Φ 0 =ᶠ[𝓝 x₀] id := by
        filter_upwards [hU_open.mem_nhds hx₀_W] with z hz
        exact hFlow.flow_zero z hz
      ext μ ν; unfold jacobianMat4 pderiv4
      change fderiv ℝ (fun z : Vec4 => (Φ 0 z) μ) x₀ (basisVec4 ν) = if μ = ν then (1 : ℝ) else 0
      have hev_μ : (fun z : Vec4 => (Φ 0 z) μ) =ᶠ[𝓝 x₀] (EuclideanSpace.proj (𝕜 := ℝ) μ) :=
        hev.fun_comp (EuclideanSpace.proj (𝕜 := ℝ) μ)
      rw [hev_μ.fderiv_eq, ((EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt).fderiv]
      change basisVec4 ν μ = if μ = ν then 1 else 0
      rw [basisVec4_coord_ite ν μ]
    have hdet0 : (jacobianMat4 (Φ 0) x₀).det = 1 := by rw [hjac_zero, Matrix.det_one]
    obtain ⟨δ_θ, hδ_θ_pos, hdet_pos_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hdet_cont.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (by rw [hdet0]; exact zero_lt_one)))
    let θ_star : ℝ := min (δ_θ / 2) Real.pi
    have hθ_pos : 0 < θ_star := lt_min (half_pos hδ_θ_pos) Real.pi_pos
    have hθ_lt : θ_star < 2 * Real.pi :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hdet_pos : 0 < (jacobianMat4 (Φ θ_star) x₀).det := by
      apply hdet_pos_ball
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_θ_pos)
    have hΦ_d0 : DifferentiableAt ℝ (Φ θ_star) x₀ :=
      ((hΦ_cd_θ θ_star).contDiffAt (hU_open.mem_nhds hx₀_W)).differentiableAt (by simp)
    have hfd_mulVec : ∀ v : Vec4,
        toLeg4 (fderiv ℝ (Φ θ_star) x₀ v) = (jacobianMat4 (Φ θ_star) x₀).mulVec (toLeg4 v) := by
      intro v; ext μ
      have hcμ : HasFDerivAt (fun z => Φ θ_star z μ)
          ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp (fderiv ℝ (Φ θ_star) x₀)) x₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) μ).hasFDerivAt).comp x₀ hΦ_d0.hasFDerivAt
      conv_lhs => rw [vec4_eq_sum_basisVec4 v]
      rw [map_sum, map_sum, Finset.sum_apply]
      unfold Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      unfold jacobianMat4 pderiv4; simp only [toLeg4_apply]
      rw [hcμ.fderiv]
      change v ν * ((fderiv ℝ (Φ θ_star) x₀) (basisVec4 ν)) μ =
        ((fderiv ℝ (Φ θ_star) x₀) (basisVec4 ν)) μ * v ν
      ring
    have hJe0 : (jacobianMat4 (Φ θ_star) x₀).mulVec (toLeg4 (basisVec4 0)) =
        toLeg4 (basisVec4 0) := by
      have hfl0 : stationaryFlow4 0 x₀ = x₀ := by
        dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4, add_zero]
      have hhd1 : HasDerivAt (fun s : ℝ => stationaryFlow4 s x₀) (basisVec4 0) 0 := by
        rw [vec4_hasDerivAt_iff_coords]; intro μ; refine Fin.cases ?_ ?_ μ
        · have hfn : (fun s : ℝ => (stationaryFlow4 s x₀) 0) = fun s : ℝ => s := by
            ext s; dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4, zero_add]; rfl
          rw [hfn]; exact hasDerivAt_id (0 : ℝ)
        · intro i
          have hfn : (fun s : ℝ => (stationaryFlow4 s x₀) i.succ) = fun _ : ℝ => q i := by
            ext s; dsimp only [x₀]; rw [stationaryFlow4_spacetimePoint4_e4]; rfl
          have hb : (basisVec4 0) i.succ = 0 := by fin_cases i <;> rfl
          rw [hfn, hb]; exact hasDerivAt_const (0 : ℝ) (q i)
      have hΦ_hd0 : HasFDerivAt (Φ θ_star) (fderiv ℝ (Φ θ_star) x₀) (stationaryFlow4 0 x₀) := by
        rw [hfl0]; exact hΦ_d0.hasFDerivAt
      have hcomp1 := hΦ_hd0.comp_hasDerivAt 0 hhd1
      have hev_fl : (fun s : ℝ => Φ θ_star (stationaryFlow4 s x₀)) =ᶠ[𝓝 0]
          fun s : ℝ => stationaryFlow4 s x₀ := by
        filter_upwards [univ_mem] with s _
        rw [hFlow.flow_stationary θ_star s x₀ hx₀_W, hΦ_fix θ_star]
      have hEq_d := (hev_fl.hasDerivAt_iff.mp hcomp1).unique hhd1
      rw [← hfd_mulVec (basisVec4 0), hEq_d]
    have hJt_fix : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) F (stationaryCylinder4 S.Ω₃) →
        (∀ z ∈ stationaryCylinder4 W, F (Φ θ_star z) = F z) →
        (jacobianMat4 (Φ θ_star) x₀).transpose.mulVec (fun μ => pderiv4 μ F x₀) =
          (fun μ => pderiv4 μ F x₀) := by
      intro F hF_cd hF_inv
      have hF_d : DifferentiableAt ℝ F x₀ :=
        (hF_cd.contDiffAt ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds
          hx₀_Ω)).differentiableAt (by simp)
      have hevF : (F ∘ Φ θ_star) =ᶠ[𝓝 x₀] F := by
        filter_upwards [hU_open.mem_nhds hx₀_W] with z hz; exact hF_inv z hz
      have hF_hd : HasFDerivAt F (fderiv ℝ F x₀) (Φ θ_star x₀) := by
        rw [hΦ_fix θ_star]; exact hF_d.hasFDerivAt
      have hcompF := hF_hd.comp x₀ hΦ_d0.hasFDerivAt
      ext ν
      have h1 : fderiv ℝ F x₀ (basisVec4 ν) =
          fderiv ℝ F x₀ (fderiv ℝ (Φ θ_star) x₀ (basisVec4 ν)) := by
        have hfeq := hevF.fderiv_eq.symm.trans hcompF.fderiv
        exact congr_arg (fun L => L (basisVec4 ν)) hfeq
      have h2 : fderiv ℝ F x₀ (fderiv ℝ (Φ θ_star) x₀ (basisVec4 ν)) =
          ((jacobianMat4 (Φ θ_star) x₀).transpose.mulVec (fun μ => pderiv4 μ F x₀)) ν := by
        conv_lhs => rw [vec4_eq_sum_basisVec4 (fderiv ℝ (Φ θ_star) x₀ (basisVec4 ν))]
        rw [map_sum]; unfold Matrix.mulVec dotProduct
        simp only [map_smul, smul_eq_mul, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hmul := congr_fun (hfd_mulVec (basisVec4 ν)) μ
        have hmul' : (fderiv ℝ (Φ θ_star) x₀ (basisVec4 ν)) μ =
            jacobianMat4 (Φ θ_star) x₀ μ ν := by
          change toLeg4 (fderiv ℝ (Φ θ_star) x₀ (basisVec4 ν)) μ = _
          rw [hmul]; unfold Matrix.mulVec dotProduct
          have hb : ∀ σ : Fin 4, toLeg4 (basisVec4 ν) σ = if σ = ν then 1 else 0 :=
            fun σ => basisVec4_coord_ite ν σ
          simp only [hb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hmul']; unfold pderiv4; ring
      exact (h1.trans h2).symm
    have hdX0 : pderiv4 0 X x₀ = 0 := by
      have hconst : (fun t : ℝ => X (spacetimePoint4 t q)) = fun _ => X x₀ := by
        ext t; exact S.killingNorm_stationary_spacetimePoint4_eq (hW_sub_Ω hq_W) t
      have hXd : DifferentiableAt ℝ X x₀ :=
        (hX_cd.contDiffAt ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds
          hx₀_Ω)).differentiableAt (by simp)
      have hsp_hd : HasDerivAt (fun t : ℝ => spacetimePoint4 t q) (basisVec4 0) 0 := by
        rw [vec4_hasDerivAt_iff_coords]; intro μ; refine Fin.cases ?_ ?_ μ
        · exact hasDerivAt_id (0 : ℝ)
        · intro i; have hb : (basisVec4 0) i.succ = 0 := by fin_cases i <;> rfl
          rw [hb]; exact hasDerivAt_const (0 : ℝ) (q i)
      have hc := hXd.hasFDerivAt.comp_hasDerivAt 0 hsp_hd
      change HasDerivAt (fun t => X (spacetimePoint4 t q)) (pderiv4 0 X x₀) 0 at hc
      rw [hconst] at hc
      exact hc.unique (hasDerivAt_const (0 : ℝ) (X x₀))
    have hdY0 : pderiv4 0 Y x₀ = 0 := by
      rw [hY_pd x₀ hx₀_Ω 0]; exact S.twistOneForm4_stationary_zero_comp hx₀_Ω
    have hiso0 : (jacobianMat4 (Φ θ_star) x₀).transpose * S.g x₀ *
        jacobianMat4 (Φ θ_star) x₀ = S.g x₀ := by
      have hpb := pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW_open
        (fun μ ν => (hg_sm μ ν).mono fun _ hz => hW_sub_Ω hz)
        (fun z hz => hg_lor z (hW_sub_Ω hz)) hFlow θ_star x₀ hx₀_W
      unfold pullbackSym2_4 at hpb; rwa [hΦ_fix θ_star] at hpb
    have hM00_neg : S.g x₀ 0 0 < 0 := by
      have := hX_neg; dsimp only [X] at this; rwa [S.killingNorm_stationary_eq_g00] at this
    have hjac_one : jacobianMat4 (Φ θ_star) x₀ = 1 :=
      matrix4_eq_one_of_iso_fix_three_pes (hg_lor x₀ hx₀_Ω) hM00_neg hiso0 hdet_pos hJe0
        hdX0 hdY0
        (hJt_fix hX_cd fun z hz => (hXY_inv θ_star z hz).1)
        (hJt_fix hY_cd fun z hz => (hXY_inv θ_star z hz).2)
        hlin
    have hId : ∀ z ∈ stationaryCylinder4 W, Φ θ_star z = z :=
      isometry_eq_id_on_connected_e4
        (isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃) hg_sm hg_lor
        hU_open (isConnected_stationaryCylinder4_e4 hW_conn).isPreconnected
        (fun _ hz => hW_sub_Ω hz) (hΦ_cd_θ θ_star)
        (fun z hz => hW_sub_Ω (hFlow.flow_maps θ_star hz))
        (fun z hz => pullbackSym2_4_eq_of_stationaryEffectivePeriodicFlow4 hW_open
          (fun μ ν => (hg_sm μ ν).mono fun _ hw => hW_sub_Ω hw)
          (fun w hw => hg_lor w (hW_sub_Ω hw)) hFlow θ_star z hz)
        hx₀_W (hΦ_fix θ_star) hjac_one
    obtain ⟨y_eff, hy_eff, hne_eff⟩ := hFlow.effective_period θ_star ⟨hθ_pos, hθ_lt⟩
    exact hne_eff (hId y_eff hy_eff)


/-- Geroch's division-free rescaled quotient `3`-metric `h` on `LegVec3 = Fin 3 → ℝ`:
`h_{ij}(q) = g_{00}(0, q) g_{i+1, j+1}(0, q) - g_{0, i+1}(0, q) g_{0, j+1}(0, q)`. -/
def quotientMetric3_pes (S : NontrappingFreeRotatingDegenerateVacuumExterior4) :
    TruthMines.DegenerateErgoregionKillingExtension.Sym2Field3 :=
  fun q_leg =>
    let x := spacetimePoint4 0 (toLeg3.symm q_leg)
    Matrix.of fun i j =>
      S.g x 0 0 * S.g x i.succ j.succ - S.g x 0 i.succ * S.g x 0 j.succ

lemma contDiffOn_quotientMetric3_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) (i j : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q_leg => quotientMetric3_pes S q_leg i j)
      (toLeg3 '' S.Ω₃) := by
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (fun q_leg : LegVec3 => spacetimePoint4 0 (toLeg3.symm q_leg)) :=
    (contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)).comp
      toLeg3.symm.contDiff
  have hmaps : MapsTo (fun q_leg : LegVec3 => spacetimePoint4 0 (toLeg3.symm q_leg))
      (toLeg3 '' S.Ω₃) (stationaryCylinder4 S.Ω₃) := by
    rintro _ ⟨q, hq, rfl⟩
    dsimp only
    rw [toLeg3.symm_apply_apply]
    exact hq
  have hg : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q_leg => S.g (spacetimePoint4 0 (toLeg3.symm q_leg)) μ ν)
        (toLeg3 '' S.Ω₃) :=
    fun μ ν => (S.horizon_data.vacuum.smooth μ ν).comp hpt.contDiffOn hmaps
  exact ((hg 0 0).mul (hg i.succ j.succ)).sub ((hg 0 i.succ).mul (hg 0 j.succ))

lemma det_quotientMetric3_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.Ω₃) :
    (quotientMetric3_pes S (toLeg3 q)).det =
      (S.g (spacetimePoint4 0 q) 0 0) ^ 2 * (S.g (spacetimePoint4 0 q)).det := by
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hq
  have hgs : ∀ a b : Fin 4,
      S.g (spacetimePoint4 0 q) a b = S.g (spacetimePoint4 0 q) b a := fun a b => by
    have := congr_fun (congr_fun (S.horizon_data.vacuum.lorentzian _ hx).isSymm b) a
    simpa only [Matrix.transpose_apply] using this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  unfold quotientMetric3_pes
  rw [toLeg3.symm_apply_apply, Matrix.det_fin_three,
    TruthMines.DegenerateErgoregionKillingExtension.det_fin4_expand]
  simp only [Matrix.of_apply, Fin.isValue, h1, h2, h3]
  rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
  ring

lemma quadForm3_quotientMetric3_Z_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.Ω₃) (Z : VecField4) :
    TruthMines.DegenerateErgoregionKillingExtension.quadForm3
      (quotientMetric3_pes S (toLeg3 q))
      (toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q)))) =
      -orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q) := by
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hq
  have hgs : ∀ a b : Fin 4,
      S.g (spacetimePoint4 0 q) a b = S.g (spacetimePoint4 0 q) b a := fun a b => by
    have := congr_fun (congr_fun (S.horizon_data.vacuum.lorentzian _ hx).isSymm b) a
    simpa only [Matrix.transpose_apply] using this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
    TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
    quotientMetric3_pes orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4 stationaryVec4
  rw [toLeg3.symm_apply_apply]
  have hb0 : ∀ μ : Fin 4, basisVec4 0 μ = if μ = 0 then 1 else 0 :=
    fun μ => basisVec4_coord_ite 0 μ
  have hz0 : toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q))) 0 = Z (spacetimePoint4 0 q) 1 := rfl
  have hz1 : toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q))) 1 = Z (spacetimePoint4 0 q) 2 := rfl
  have hz2 : toLeg3 (spatialProj4 (Z (spacetimePoint4 0 q))) 2 = Z (spacetimePoint4 0 q) 3 := rfl
  simp only [Matrix.of_apply, hb0, Fin.sum_univ_three, Fin.sum_univ_four,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, h1, h2, h3, hz0, hz1, hz2]
  rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
  ring

lemma quotientMetric3_pullback_eq_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.Ω₃) (X Y : Vec4) :
    TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
      (quotientMetric3_pes S (toLeg3 q))
      (toLeg3 (spatialProj4 X)) (toLeg3 (spatialProj4 Y)) =
      killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) *
        bilinForm4 (S.g (spacetimePoint4 0 q)) X Y -
      bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q)) X *
        bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 (spacetimePoint4 0 q)) Y := by
  have hx : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hq
  have hgs : ∀ a b : Fin 4,
      S.g (spacetimePoint4 0 q) a b = S.g (spacetimePoint4 0 q) b a := fun a b => by
    have := congr_fun (congr_fun (S.horizon_data.vacuum.lorentzian _ hx).isSymm b) a
    simpa only [Matrix.transpose_apply] using this
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [S.killingNorm_stationary_eq_g00]
  have hb0 : ∀ μ : Fin 4, basisVec4 0 μ = if μ = 0 then 1 else 0 :=
    fun μ => basisVec4_coord_ite 0 μ
  have hx0 : toLeg3 (spatialProj4 X) 0 = X 1 := rfl
  have hx1 : toLeg3 (spatialProj4 X) 1 = X 2 := rfl
  have hx2 : toLeg3 (spatialProj4 X) 2 = X 3 := rfl
  have hy0 : toLeg3 (spatialProj4 Y) 0 = Y 1 := rfl
  have hy1 : toLeg3 (spatialProj4 Y) 1 = Y 2 := rfl
  have hy2 : toLeg3 (spatialProj4 Y) 2 = Y 3 := rfl
  unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
    quotientMetric3_pes bilinForm4 stationaryVec4
  rw [toLeg3.symm_apply_apply]
  simp only [Matrix.of_apply, hb0, Fin.sum_univ_three, Fin.sum_univ_four,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, h1, h2, h3, hx0, hx1, hx2, hy0, hy1, hy2]
  rw [hgs 1 0, hgs 2 0, hgs 3 0]
  ring

lemma isLorentzianMatrix3_quotientMetric3_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.Ω₃)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) :
    TruthMines.DegenerateErgoregionKillingExtension.IsLorentzianMatrix3
      (quotientMetric3_pes S (toLeg3 q)) := by
  let x := spacetimePoint4 0 q
  have hx : x ∈ stationaryCylinder4 S.Ω₃ := hq
  have hlor4 := toLeg_isLorentzianMatrix4 (S.horizon_data.vacuum.lorentzian x hx)
  have hg00_pos : 0 < S.g x 0 0 := by rwa [S.killingNorm_stationary_eq_g00] at hX_pos
  have hgs : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
    have := congr_fun (congr_fun hlor4.symm b) a
    simpa only [Matrix.transpose_apply] using this
  have hsymm3 : (quotientMetric3_pes S (toLeg3 q)).IsSymm := by
    ext i j
    simp only [quotientMetric3_pes, toLeg3.symm_apply_apply, Matrix.transpose_apply, Matrix.of_apply]
    change S.g x 0 0 * S.g x j.succ i.succ - S.g x 0 j.succ * S.g x 0 i.succ =
      S.g x 0 0 * S.g x i.succ j.succ - S.g x 0 i.succ * S.g x 0 j.succ
    rw [hgs j.succ i.succ]; ring
  have hdet_neg3 : (quotientMetric3_pes S (toLeg3 q)).det < 0 := by
    rw [det_quotientMetric3_pes S hq]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hg00_pos) hlor4.det_neg
  refine ⟨hsymm3, hdet_neg3, ?_⟩
  obtain ⟨t₄_leg, ht₄_norm_leg, ht₄_pos_leg⟩ := hlor4.timelike_split
  let t₄ : Vec4 := toLeg4.symm t₄_leg
  have ht₄_norm : quadForm4 (S.g x) t₄ = -1 := by
    rw [← leg_quadForm4_eq, toLeg4.apply_symm_apply]; exact ht₄_norm_leg
  let c : ℝ := bilinForm4 (S.g x) (stationaryVec4 x) t₄ / killingNorm4 stationaryVec4 S.g x
  let w₄ : Vec4 := t₄ - c • stationaryVec4 x
  have hw₄_orthT : bilinForm4 (S.g x) (stationaryVec4 x) w₄ = 0 := by
    have hsub : w₄ = t₄ + (-c) • stationaryVec4 x := by
      dsimp only [w₄]; rw [sub_eq_add_neg, neg_smul]
    rw [hsub, bilinForm4_add_right_qh, bilinForm4_smul_right_qh]
    change bilinForm4 (S.g x) (stationaryVec4 x) t₄ +
      -c * killingNorm4 stationaryVec4 S.g x = 0
    dsimp only [c]; rw [neg_mul, div_mul_cancel₀ _ hX_pos.ne']; ring
  have hw₄_quad : quadForm4 (S.g x) w₄ < 0 := by
    have hsym_b : ∀ u v : Vec4, bilinForm4 (S.g x) u v = bilinForm4 (S.g x) v u :=
      fun u v => bilinForm4_symm_of_isSymm (S.horizon_data.vacuum.lorentzian x hx).isSymm u v
    have hq_exp : quadForm4 (S.g x) w₄ =
        quadForm4 (S.g x) t₄ -
          (bilinForm4 (S.g x) (stationaryVec4 x) t₄) ^ 2 / killingNorm4 stationaryVec4 S.g x := by
      have h1 : quadForm4 (S.g x) w₄ = bilinForm4 (S.g x) w₄ w₄ := rfl
      rw [h1]
      nth_rw 1 [show w₄ = t₄ - c • stationaryVec4 x from rfl]
      rw [bilinForm4_sub_left_qh, bilinForm4_smul_left_qh, hw₄_orthT, mul_zero, sub_zero,
        hsym_b t₄, show w₄ = t₄ - c • stationaryVec4 x from rfl,
        bilinForm4_sub_left_qh, bilinForm4_smul_left_qh]
      change quadForm4 (S.g x) t₄ - c * bilinForm4 (S.g x) (stationaryVec4 x) t₄ = _
      dsimp only [c]; field_simp [hX_pos.ne']
    have hnn := div_nonneg (sq_nonneg (bilinForm4 (S.g x) (stationaryVec4 x) t₄)) hX_pos.le
    linarith only [hq_exp, ht₄_norm, hnn]
  let w₃ : LegVec3 := toLeg3 (spatialProj4 w₄)
  have hw₃_quad :
      TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 q)) w₃ < 0 := by
    unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
    rw [quotientMetric3_pullback_eq_pes S hq w₄ w₄, hw₄_orthT, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hX_pos hw₄_quad
  let r : ℝ :=
    Real.sqrt (-TruthMines.DegenerateErgoregionKillingExtension.quadForm3
      (quotientMetric3_pes S (toLeg3 q)) w₃)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr hw₃_quad)
  let t₃ : LegVec3 := r⁻¹ • w₃
  have ht₃_norm :
      TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 q)) t₃ = -1 := by
    dsimp only [t₃]
    have hsmul :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm3
          (quotientMetric3_pes S (toLeg3 q)) (r⁻¹ • w₃) =
        (r⁻¹) ^ 2 * TruthMines.DegenerateErgoregionKillingExtension.quadForm3
          (quotientMetric3_pes S (toLeg3 q)) w₃ := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsmul]
    have hr2 : r ^ 2 = -TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 q)) w₃ :=
      Real.sq_sqrt (neg_pos.mpr hw₃_quad).le
    field_simp [hr_pos.ne']; linarith only [hr2]
  refine ⟨t₃, ht₃_norm, fun u hu_orth hu_ne => ?_⟩
  have hw₃_u :
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
        (quotientMetric3_pes S (toLeg3 q)) w₃ u = 0 := by
    have hsmul :
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
          (quotientMetric3_pes S (toLeg3 q)) t₃ u =
        r⁻¹ * TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
          (quotientMetric3_pes S (toLeg3 q)) w₃ u := by
      dsimp only [t₃]; unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hsmul] at hu_orth
    exact (mul_eq_zero.mp hu_orth).resolve_left (inv_ne_zero hr_pos.ne')
  let u₄ : Vec4 :=
    spacetimePoint4 (-(∑ i : Fin 3, S.g x 0 i.succ * u i) / S.g x 0 0) (toLeg3.symm u)
  have hsp_u₄ : toLeg3 (spatialProj4 u₄) = u := by
    dsimp only [u₄]; rw [spatialProj4_spacetimePoint4_e4, toLeg3.apply_symm_apply]
  have hu₄_ne : toLeg4 u₄ ≠ 0 := fun h0 => hu_ne (by
    rw [← hsp_u₄]; ext i; exact congr_fun h0 i.succ)
  have hu₄_orthT : bilinForm4 (S.g x) (stationaryVec4 x) u₄ = 0 := by
    have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 :=
      fun μ => basisVec4_coord_ite 0 μ
    have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    unfold bilinForm4
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    dsimp only [u₄]
    have hc0 : ∀ a : ℝ, ∀ v : Vec3, spacetimePoint4 a v 0 = a := fun _ _ => rfl
    have hcs : ∀ a : ℝ, ∀ v : Vec3, ∀ i : Fin 3, spacetimePoint4 a v i.succ = v i :=
      fun _ _ _ => rfl
    rw [hc0, ← h1, ← h2, ← h3, hcs, hcs, hcs]
    simp only [toLeg3_symm_apply, Fin.sum_univ_three, Fin.isValue]
    field_simp [hg00_pos.ne']; ring
  have hwu₄ : bilinForm4 (S.g x) w₄ u₄ = 0 := by
    have hp := quotientMetric3_pullback_eq_pes S hq w₄ u₄
    rw [hsp_u₄, hw₃_u, hw₄_orthT, zero_mul, sub_zero] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left hX_pos.ne'
  have ht₄_u₄ :
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
        (S.g x) t₄_leg (toLeg4 u₄) = 0 := by
    have h1 : bilinForm4 (S.g x) t₄ u₄ = 0 := by
      have ht_eq : t₄ = w₄ + c • stationaryVec4 x := by dsimp only [w₄]; abel
      rw [ht_eq, bilinForm4_add_left_qh, bilinForm4_smul_left_qh, hwu₄, hu₄_orthT,
        mul_zero, add_zero]
    have h2 := leg_bilinForm4_eq (S.g x) t₄ u₄
    dsimp only [t₄] at h1 h2; rw [toLeg4.apply_symm_apply] at h2
    exact h2.trans h1
  have hu₄_pos : 0 < quadForm4 (S.g x) u₄ := by
    have hp := ht₄_pos_leg (toLeg4 u₄) ht₄_u₄ hu₄_ne
    rwa [leg_quadForm4_eq] at hp
  unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
  have hp := quotientMetric3_pullback_eq_pes S hq u₄ u₄
  rw [hsp_u₄, hu₄_orthT, mul_zero, sub_zero] at hp
  rw [hp]; exact mul_pos hX_pos hu₄_pos

lemma quotientMetric3_christoffel_quad_eq_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {q : Vec3} (hqΩ : q ∈ S.Ω₃)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q))
    {X : LegVec4}
    (hnull : TruthMines.DegenerateErgoregionKillingExtension.quadForm4
      (toLegMetric4 S.g (toLeg4 (spacetimePoint4 0 q))) X = 0)
    (horthT : TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
      (toLegMetric4 S.g (toLeg4 (spacetimePoint4 0 q)))
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4
        (toLeg4 (spacetimePoint4 0 q))) X = 0)
    (k : Fin 3) :
    let x_leg := toLeg4 (spacetimePoint4 0 q)
    let q_leg := toLeg3 q
    let gL := toLegMetric4 S.g
    let u := TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 X
    (∑ i : Fin 3, ∑ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel3
        (quotientMetric3_pes S) q_leg k i j * u i * u j) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x_leg k.succ μ ν *
          X μ * X ν) +
      (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
        (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
        q_leg u / gL x_leg 0 0) * u k := by
  intro x_leg q_leg gL u
  let x := spacetimePoint4 0 q
  have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := hqΩ
  have hOpen_leg : IsOpen (TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4
      (toLeg3 '' S.Ω₃)) :=
    TruthMines.DegenerateErgoregionKillingExtension.isOpen_stationaryCylinder4
      (toLeg3.toHomeomorph.isOpenMap _ S.isOpen_Ω₃)
  have hx_leg_mem : x_leg ∈
      TruthMines.DegenerateErgoregionKillingExtension.stationaryCylinder4 (toLeg3 '' S.Ω₃) := by
    rw [← stationaryCylinder4_image_toLeg4]; exact ⟨x, hxΩ, rfl⟩
  have hsm_leg := (toLeg_isSmoothLorentzianMetric4 S.horizon_data.vacuum.isOpen_domain
    S.horizon_data.vacuum.smooth S.horizon_data.vacuum.lorentzian)
  have hlor4 := toLeg_isLorentzianMatrix4 (S.horizon_data.vacuum.lorentzian x hxΩ)
  have hlor3 := isLorentzianMatrix3_quotientMetric3_pes S hqΩ hX_pos
  have hu4 : IsUnit (gL x_leg).det := by
    dsimp only [gL, toLegMetric4, x_leg]; rw [toLeg4.symm_apply_apply]
    exact isUnit_iff_ne_zero.mpr hlor4.det_neg.ne
  have hu3 : IsUnit (quotientMetric3_pes S q_leg).det :=
    isUnit_iff_ne_zero.mpr hlor3.det_neg.ne
  have hgL_x : gL x_leg = S.g x := by
    dsimp only [gL, toLegMetric4, x_leg]; rw [toLeg4.symm_apply_apply]
  have hg00_pos : 0 < gL x_leg 0 0 := by
    rw [hgL_x, ← S.killingNorm_stationary_eq_g00]; exact hX_pos
  have hg00_ne : gL x_leg 0 0 ≠ 0 := hg00_pos.ne'
  have hg_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y => gL y a b) x_leg := fun a b => by
    have hmem : x_leg ∈ toLeg4 '' stationaryCylinder4 S.Ω₃ := ⟨x, hxΩ, rfl⟩
    have hopen : IsOpen (toLeg4 '' stationaryCylinder4 S.Ω₃) := by
      rw [stationaryCylinder4_image_toLeg4]; exact hOpen_leg
    exact ((hsm_leg.smooth a b).contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hg3_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ
        (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) a b)
        q_leg := fun a b => by
    have hin : DifferentiableAt ℝ
        (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0) q_leg :=
      ((TruthMines.DegenerateErgoregionKillingExtension.contDiff_spacetimePoint4.comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q_leg
    have hpt_eq : TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg = x_leg :=
      (toLeg4_spacetimePoint4 0 q).symm
    have hgd' : DifferentiableAt ℝ (fun y => gL y a b)
        (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg) := by
      rw [hpt_eq]; exact hg_diff a b
    exact hgd'.comp q_leg hin
  have hgs : ∀ a b : Fin 4, gL x_leg a b = gL x_leg b a := fun a b => by
    rw [hgL_x]; have := congr_fun (congr_fun hlor4.symm b) a
    simpa only [Matrix.transpose_apply] using this
  have hpg0 : ∀ a b : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 (fun y => gL y a b) x_leg = 0 := by
    intro a b
    have h1 := leg_pderiv4_comp 0 (fun z => S.g z a b) x
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 0 (fun y => gL y a b) x_leg =
      pderiv4 0 (fun z => S.g z a b) x at h1
    rw [h1]; exact S.pderiv4_zero_metric hxΩ a b
  have hp3_g : ∀ m : Fin 3, ∀ a b : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
        (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) a b)
        q_leg =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m.succ (fun y => gL y a b) x_leg :=
    fun m a b =>
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3_slice0_eq_pderiv4_succ
        hOpen_leg hx_leg_mem (hg_diff a b) m
  have hq_fn : ∀ y : LegVec3, ∀ a b : Fin 3,
      quotientMetric3_pes S y a b =
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0 *
          gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) a.succ b.succ -
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 a.succ *
          gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 b.succ := by
    intro y a b
    dsimp only [quotientMetric3_pes, gL, toLegMetric4]
    rw [spacetimePoint4_toLeg3_symm]; rfl
  have hp3_h : ∀ m a b : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
        (fun y => quotientMetric3_pes S y a b) q_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m.succ (fun y => gL y 0 0) x_leg *
          gL x_leg a.succ b.succ +
        gL x_leg 0 0 *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m.succ
            (fun y => gL y a.succ b.succ) x_leg -
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m.succ
          (fun y => gL y 0 a.succ) x_leg * gL x_leg 0 b.succ -
        gL x_leg 0 a.succ *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 m.succ
            (fun y => gL y 0 b.succ) x_leg := by
    intro m a b
    have hfn : (fun y => quotientMetric3_pes S y a b) = fun y =>
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0 *
          gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) a.succ b.succ -
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 a.succ *
          gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 b.succ :=
      funext fun y => hq_fn y a b
    rw [hfn]
    have hd1 := (hg3_diff 0 0).hasFDerivAt.fun_mul (hg3_diff a.succ b.succ).hasFDerivAt
    have hd2 := (hg3_diff 0 a.succ).hasFDerivAt.fun_mul (hg3_diff 0 b.succ).hasFDerivAt
    have hd := hd1.fun_sub hd2
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
    rw [hd.fderiv]
    have hpt_eq : TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg = x_leg :=
      (toLeg4_spacetimePoint4 0 q).symm
    change (gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg) 0 0 *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y)
              a.succ b.succ) q_leg +
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg) a.succ b.succ *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y)
              0 0) q_leg) -
      (gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg) 0 a.succ *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y)
              0 b.succ) q_leg +
        gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg) 0 b.succ *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y)
              0 a.succ) q_leg) = _
    rw [hpt_eq, hp3_g m a.succ b.succ, hp3_g m 0 0, hp3_g m 0 b.succ, hp3_g m 0 a.succ]
    ring
  let Γ3 : LegVec3 := fun m =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel3
        (quotientMetric3_pes S) q_leg m i j * u i * u j
  let Γ4 : LegVec4 := fun σ =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x_leg σ μ ν * X μ * X ν
  let rhs : LegVec3 := fun m =>
    Γ4 m.succ +
      (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
        (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
        q_leg u / gL x_leg 0 0) * u m
  suffices hlow_eq : ∀ m : Fin 3,
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * Γ3 r) =
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * rhs r) by
    have hinv_mul : (quotientMetric3_pes S q_leg)⁻¹ * quotientMetric3_pes S q_leg = 1 :=
      Matrix.nonsing_inv_mul _ hu3
    have hrec : ∀ v : LegVec3,
        v k = ∑ m : Fin 3, (quotientMetric3_pes S q_leg)⁻¹ k m *
          (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * v r) := by
      intro v
      calc v k = ∑ r : Fin 3, ((quotientMetric3_pes S q_leg)⁻¹ * quotientMetric3_pes S q_leg) k r * v r := by
            rw [hinv_mul]; simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = ∑ m : Fin 3, (quotientMetric3_pes S q_leg)⁻¹ k m *
              (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * v r) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_three]; ring
    change Γ3 k = rhs k
    rw [hrec Γ3, hrec rhs]
    exact Finset.sum_congr rfl fun m _ => by rw [hlow_eq m]
  intro m
  have hHinv : ∀ s : Fin 3,
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * (quotientMetric3_pes S q_leg)⁻¹ r s) =
        if m = s then 1 else 0 := fun s => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hu3) m) s
    simpa only [Matrix.mul_apply, Matrix.one_apply] using this
  have hGinv : ∀ α τ : Fin 4,
      (∑ σ : Fin 4, gL x_leg α σ * (gL x_leg)⁻¹ σ τ) = if α = τ then 1 else 0 := fun α τ => by
    have := congr_fun (congr_fun (Matrix.mul_nonsing_inv _ hu4) α) τ
    simpa only [Matrix.mul_apply, Matrix.one_apply] using this
  have hΓ3_low :
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * Γ3 r) =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
              (fun y => quotientMetric3_pes S y j m) q_leg +
           TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j
              (fun y => quotientMetric3_pes S y i m) q_leg -
           TruthMines.DegenerateErgoregionKillingExtension.pderiv3 m
              (fun y => quotientMetric3_pes S y i j) q_leg) * u i * u j := by
    dsimp only [Γ3]
    unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel3
    have hpull :
        (∑ r : Fin 3, quotientMetric3_pes S q_leg m r *
          ∑ i : Fin 3, ∑ j : Fin 3,
            ((1 / 2 : ℝ) * ∑ s : Fin 3, (quotientMetric3_pes S q_leg)⁻¹ r s *
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
                  (fun y => quotientMetric3_pes S y j s) q_leg +
               TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j
                  (fun y => quotientMetric3_pes S y i s) q_leg -
               TruthMines.DegenerateErgoregionKillingExtension.pderiv3 s
                  (fun y => quotientMetric3_pes S y i j) q_leg)) * u i * u j) =
        (1 / 2 : ℝ) * ∑ s : Fin 3,
          (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * (quotientMetric3_pes S q_leg)⁻¹ r s) *
            (∑ i : Fin 3, ∑ j : Fin 3,
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
                  (fun y => quotientMetric3_pes S y j s) q_leg +
               TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j
                  (fun y => quotientMetric3_pes S y i s) q_leg -
               TruthMines.DegenerateErgoregionKillingExtension.pderiv3 s
                  (fun y => quotientMetric3_pes S y i j) q_leg) * u i * u j) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hpull]; simp_rw [hHinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hΓ4_low : ∀ α : Fin 4,
      (∑ σ : Fin 4, gL x_leg α σ * Γ4 σ) =
        (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y ν α) x_leg +
           TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun y => gL y μ α) x_leg -
           TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun y => gL y μ ν) x_leg) *
            X μ * X ν := by
    intro α
    dsimp only [Γ4]
    unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel4
    have hpull :
        (∑ σ : Fin 4, gL x_leg α σ *
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((1 / 2 : ℝ) * ∑ τ : Fin 4, (gL x_leg)⁻¹ σ τ *
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y ν τ) x_leg +
               TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun y => gL y μ τ) x_leg -
               TruthMines.DegenerateErgoregionKillingExtension.pderiv4 τ (fun y => gL y μ ν) x_leg)) *
              X μ * X ν) =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (∑ σ : Fin 4, gL x_leg α σ * (gL x_leg)⁻¹ σ τ) *
            (∑ μ : Fin 4, ∑ ν : Fin 4,
              (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y ν τ) x_leg +
               TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν (fun y => gL y μ τ) x_leg -
               TruthMines.DegenerateErgoregionKillingExtension.pderiv4 τ (fun y => gL y μ ν) x_leg) *
                X μ * X ν) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hpull]; simp_rw [hGinv α]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hT_eq : gL x_leg 0 0 * X 0 + gL x_leg 0 1 * X 1 + gL x_leg 0 2 * X 2 +
      gL x_leg 0 3 * X 3 = 0 := by
    have h0 := horthT
    unfold TruthMines.DegenerateErgoregionKillingExtension.bilinForm4
      TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 at h0
    simp only [TruthMines.DegenerateErgoregionKillingExtension.basisVec4_apply,
      Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
    linarith only [h0]
  have hgs10 : gL x_leg 1 0 = gL x_leg 0 1 := hgs 1 0
  have hgs20 : gL x_leg 2 0 = gL x_leg 0 2 := hgs 2 0
  have hgs30 : gL x_leg 3 0 = gL x_leg 0 3 := hgs 3 0
  have hgs21 : gL x_leg 2 1 = gL x_leg 1 2 := hgs 2 1
  have hgs31 : gL x_leg 3 1 = gL x_leg 1 3 := hgs 3 1
  have hgs32 : gL x_leg 3 2 = gL x_leg 2 3 := hgs 3 2
  have hpt_eq : TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 q_leg = x_leg :=
    (toLeg4_spacetimePoint4 0 q).symm
  have hqh_entry : ∀ a b : Fin 3,
      quotientMetric3_pes S q_leg a b =
        gL x_leg 0 0 * gL x_leg a.succ b.succ - gL x_leg 0 a.succ * gL x_leg 0 b.succ := by
    intro a b; rw [hq_fn q_leg a b, hpt_eq]
  have hrhs_split :
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * rhs r) =
        (gL x_leg 0 0 * (∑ σ : Fin 4, gL x_leg m.succ σ * Γ4 σ) -
         gL x_leg 0 m.succ * (∑ σ : Fin 4, gL x_leg 0 σ * Γ4 σ)) +
        (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
          (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
          q_leg u / gL x_leg 0 0) *
          (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * u r) := by
    dsimp only [rhs]
    simp_rw [hqh_entry]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, h1, h2, h3]
    fin_cases m <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h1, h2, h3]
      try rw [hgs10]
      try rw [hgs20]
      try rw [hgs30]
      ring
  have hu_apply : ∀ i : Fin 3, u i = X i.succ := fun _ => rfl
  have hhu :
      (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * u r) =
        gL x_leg 0 0 * (gL x_leg m.succ 1 * X 1 + gL x_leg m.succ 2 * X 2 + gL x_leg m.succ 3 * X 3) -
        gL x_leg 0 m.succ * (gL x_leg 0 1 * X 1 + gL x_leg 0 2 * X 2 + gL x_leg 0 3 * X 3) := by
    simp_rw [hqh_entry, hu_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3]; ring
  have hnull_eq' :
      X 0 * gL x_leg 0 0 * X 0 + X 0 * gL x_leg 0 1 * X 1 + X 0 * gL x_leg 0 2 * X 2 +
        X 0 * gL x_leg 0 3 * X 3 +
      (X 1 * gL x_leg 1 0 * X 0 + X 1 * gL x_leg 1 1 * X 1 + X 1 * gL x_leg 1 2 * X 2 +
        X 1 * gL x_leg 1 3 * X 3) +
      (X 2 * gL x_leg 2 0 * X 0 + X 2 * gL x_leg 2 1 * X 1 + X 2 * gL x_leg 2 2 * X 2 +
        X 2 * gL x_leg 2 3 * X 3) +
      (X 3 * gL x_leg 3 0 * X 0 + X 3 * gL x_leg 3 1 * X 1 + X 3 * gL x_leg 3 2 * X 2 +
        X 3 * gL x_leg 3 3 * X 3) = 0 := by
    have h0 := hnull
    unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm4
      TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 at h0
    simpa only [Fin.sum_univ_four, Fin.isValue] using h0
  rw [hgs10, hgs20, hgs30, hgs21, hgs31, hgs32] at hnull_eq'
  have hX0_val : X 0 =
      -(gL x_leg 0 1 * X 1 + gL x_leg 0 2 * X 2 + gL x_leg 0 3 * X 3) / gL x_leg 0 0 := by
    rw [eq_div_iff hg00_ne]; linarith only [hT_eq]
  have hnull_sub :
      gL x_leg 0 0 * (X 1 * gL x_leg 1 1 * X 1 + 2 * (X 1 * gL x_leg 1 2 * X 2) +
        2 * (X 1 * gL x_leg 1 3 * X 3) + X 2 * gL x_leg 2 2 * X 2 +
        2 * (X 2 * gL x_leg 2 3 * X 3) + X 3 * gL x_leg 3 3 * X 3) -
      (gL x_leg 0 1 * X 1 + gL x_leg 0 2 * X 2 + gL x_leg 0 3 * X 3) ^ 2 = 0 := by
    have h0 := hnull_eq'
    rw [hX0_val] at h0; field_simp [hg00_ne] at h0; linarith only [h0]
  have hpg_symm : ∀ μ a b : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y b a) x_leg =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y a b) x_leg := by
    intro μ a b
    have hev : (fun y => gL y b a) =ᶠ[𝓝 x_leg] (fun y => gL y a b) := by
      have hopen : IsOpen (toLeg4 '' stationaryCylinder4 S.Ω₃) := by
        rw [stationaryCylinder4_image_toLeg4]; exact hOpen_leg
      filter_upwards [hopen.mem_nhds ⟨x, hxΩ, rfl⟩] with y hy
      have := congr_fun (congr_fun (hsm_leg.lorentzian y hy).symm a) b
      simpa only [Matrix.transpose_apply] using this
    exact TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev μ
  have hpgs : ∀ μ : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 1 0) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 0 1) x_leg ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 2 0) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 0 2) x_leg ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 3 0) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 0 3) x_leg ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 2 1) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 1 2) x_leg ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 3 1) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 1 3) x_leg ∧
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 3 2) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun y => gL y 2 3) x_leg :=
    fun μ => ⟨hpg_symm μ 0 1, hpg_symm μ 0 2, hpg_symm μ 0 3,
      hpg_symm μ 1 2, hpg_symm μ 1 3, hpg_symm μ 2 3⟩
  have hGoal_mul :
      2 * gL x_leg 0 0 ^ 2 * (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * Γ3 r) =
      2 * gL x_leg 0 0 ^ 2 * (∑ r : Fin 3, quotientMetric3_pes S q_leg m r * rhs r) := by
    rw [hΓ3_low, hrhs_split, hhu, hΓ4_low m.succ, hΓ4_low 0]
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
    simp_rw [hp3_h, hp3_g, hu_apply]
    simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, h1, h2, h3, hpg0]
    fin_cases m
    · simp only [Fin.zero_eta, Fin.isValue, h1, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 1).2.2.2.1, (hpgs 1).2.2.2.2.1, (hpgs 1).2.2.2.2.2,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1, (hpgs 2).2.2.2.1,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1, (hpgs 3).2.2.2.2.1]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (gL x_leg 0 0) *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 1 (fun y => gL y 0 0) x_leg *
        (-hnull_sub)
    · simp only [Fin.mk_one, Fin.isValue, h2, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1,
        (hpgs 2).2.2.2.1, (hpgs 2).2.2.2.2.1, (hpgs 2).2.2.2.2.2,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1, (hpgs 3).2.2.2.2.2]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (gL x_leg 0 0) *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 2 (fun y => gL y 0 0) x_leg *
        (-hnull_sub)
    · simp only [Fin.reduceFinMk, Fin.isValue, h3, hgs21, hgs31, hgs32]
      simp only [(hpgs 1).1, (hpgs 1).2.1, (hpgs 1).2.2.1,
        (hpgs 2).1, (hpgs 2).2.1, (hpgs 2).2.2.1,
        (hpgs 3).1, (hpgs 3).2.1, (hpgs 3).2.2.1,
        (hpgs 3).2.2.2.1, (hpgs 3).2.2.2.2.1, (hpgs 3).2.2.2.2.2]
      rw [hX0_val]; field_simp [hg00_ne]
      linear_combination (gL x_leg 0 0) *
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 3 (fun y => gL y 0 0) x_leg *
        (-hnull_sub)
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hg00_ne)) hGoal_mul

lemma covHessian4_stationary_eq_covHessian3_quotientMetric3_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {f₃ : LegVec3 → ℝ} {x : Vec4}
    (hqΩ : spatialProj4 x ∈ S.Ω₃)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 x)))
    (hf₃ : ContDiffAt ℝ 2 f₃ (toLeg3 (spatialProj4 x)))
    {X : Vec4}
    (htan : dirDeriv4 (fun y => f₃ (toLeg3 (spatialProj4 y))) x X = 0)
    (hnull : quadForm4 (S.g x) X = 0)
    (horthT : bilinForm4 (S.g x) (stationaryVec4 x) X = 0) :
    covHessian4 S.g (fun y => f₃ (toLeg3 (spatialProj4 y))) x X X =
      TruthMines.DegenerateErgoregionKillingExtension.covHessian3
        (quotientMetric3_pes S) f₃ (toLeg3 (spatialProj4 x))
        (toLeg3 (spatialProj4 X)) (toLeg3 (spatialProj4 X)) := by
  let q := spatialProj4 x
  let q_leg := toLeg3 q
  let x_leg := toLeg4 x
  let x0_leg := toLeg4 (spacetimePoint4 0 q)
  let XL := toLeg4 X
  let u := TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 XL
  let gL := toLegMetric4 S.g
  have hu_eq : u = toLeg3 (spatialProj4 X) := (toLeg3_spatialProj4 X).symm
  have hq_leg_eq : TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 x_leg = q_leg :=
    (toLeg3_spatialProj4 x).symm
  have hfn_leg :
      (fun y : LegVec4 => (fun z : Vec4 => f₃ (toLeg3 (spatialProj4 z))) (toLeg4.symm y)) =
      (fun y : LegVec4 => f₃ (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y)) := by
    ext y; dsimp only; rw [spatialProj4_toLeg4_symm, toLeg3.apply_symm_apply]
  rw [← leg_covHessian4_comp S.g (fun y => f₃ (toLeg3 (spatialProj4 y))) x X X, hfn_leg, ← hu_eq]
  let fL : LegVec4 → ℝ :=
    fun y => f₃ (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y)
  have hgx : S.g x = S.g (spacetimePoint4 0 q) := by
    have h1 := S.g_spacetimePoint4_eq hqΩ (x 0)
    rwa [spacetimePoint4_spatialProj4_e4 x] at h1
  have hgLx : gL x_leg = gL x0_leg := by
    dsimp only [gL, toLegMetric4, x_leg, x0_leg]
    rw [toLeg4.symm_apply_apply, toLeg4.symm_apply_apply, hgx]
  have hchris_x : ∀ σ μ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x_leg σ μ ν =
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg σ μ ν := by
    intro σ μ ν
    have hsh_eq : stationaryFlow4 (x 0) (spacetimePoint4 0 q) = x := by
      rw [stationaryFlow4_spacetimePoint4_e4, zero_add, spacetimePoint4_spatialProj4_e4]
    have hpd_eq : ∀ α a b : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun y => gL y a b) x_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv4 α (fun y => gL y a b) x0_leg := by
      intro α a b
      dsimp only [gL, toLegMetric4, x_leg, x0_leg]
      rw [leg_pderiv4_comp α (fun z => S.g z a b) x,
          leg_pderiv4_comp α (fun z => S.g z a b) (spacetimePoint4 0 q)]
      have hev : (fun z : Vec4 => S.g (stationaryFlow4 (x 0) z) a b) =ᶠ[𝓝 (spacetimePoint4 0 q)]
          (fun z : Vec4 => S.g z a b) := by
        filter_upwards [(isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds hqΩ] with z hz
        have h1 := S.g_spacetimePoint4_eq (q := spatialProj4 z) hz (z 0 + x 0)
        have h2 := S.g_spacetimePoint4_eq (q := spatialProj4 z) hz (z 0)
        have hfl : stationaryFlow4 (x 0) z = spacetimePoint4 (z 0 + x 0) (spatialProj4 z) := by
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 z]
          rw [stationaryFlow4_spacetimePoint4_e4, add_comm]
        rw [hfl, h1, ← h2, spacetimePoint4_spatialProj4_e4]
      have hgd : DifferentiableAt ℝ (fun z => S.g z a b) x :=
        ((S.horizon_data.vacuum.smooth a b).contDiffAt
          ((isOpen_stationaryCylinder4_e4 S.isOpen_Ω₃).mem_nhds hqΩ)).differentiableAt (by simp)
      have hfl_hd : HasFDerivAt (stationaryFlow4 (x 0)) (ContinuousLinearMap.id ℝ Vec4)
          (spacetimePoint4 0 q) := by
        have hfn : stationaryFlow4 (x 0) = fun z : Vec4 => z + (x 0) • basisVec4 0 := by
          ext z m; refine Fin.cases ?_ ?_ m
          · conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 z]
            rw [stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_zero_coord_e4]
            have hb : basisVec4 0 0 = (1 : ℝ) := rfl
            change z 0 + x 0 = z 0 + x 0 * basisVec4 0 0
            rw [hb]; ring
          · intro i
            conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 z]
            rw [stationaryFlow4_spacetimePoint4_e4, spacetimePoint4_succ_coord_e4]
            have hb : basisVec4 0 i.succ = (0 : ℝ) := by fin_cases i <;> rfl
            change z i.succ = z i.succ + x 0 * basisVec4 0 i.succ
            rw [hb]; ring
        rw [hfn]
        exact (hasFDerivAt_id (spacetimePoint4 0 q)).add_const ((x 0) • basisVec4 0)
      have hgd' : HasFDerivAt (fun z => S.g z a b) (fderiv ℝ (fun z => S.g z a b) x)
          (stationaryFlow4 (x 0) (spacetimePoint4 0 q)) := by
        rw [hsh_eq]; exact hgd.hasFDerivAt
      have hcomp := hgd'.comp (spacetimePoint4 0 q) hfl_hd
      unfold pderiv4
      rw [← hev.fderiv_eq]
      change (fderiv ℝ (fun z => S.g z a b) x) (basisVec4 α) =
        (fderiv ℝ ((fun z => S.g z a b) ∘ stationaryFlow4 (x 0)) (spacetimePoint4 0 q)) (basisVec4 α)
      rw [hcomp.fderiv]; rfl
    unfold TruthMines.DegenerateErgoregionKillingExtension.christoffel4
    rw [hgLx]
    congr 1; refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hpd_eq μ ν τ, hpd_eq ν μ τ, hpd_eq τ μ ν]
  have hf₃_cd1 : ContDiffAt ℝ 1 f₃ q_leg := hf₃.of_le one_le_two
  have hf₃_diff : DifferentiableAt ℝ f₃ q_leg := hf₃_cd1.differentiableAt one_ne_zero
  have hf₃_diff' : DifferentiableAt ℝ f₃
      (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 x_leg) := by
    rwa [hq_leg_eq]
  have hp1_x : ∀ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν fL x_leg =
        Fin.cases 0 (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃ q_leg) ν := by
    intro ν
    have h := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_spatialProj4
      (x := x_leg) hf₃_diff' ν
    rwa [hq_leg_eq] at h
  have hp3_diff : ∀ j : Fin 3,
      DifferentiableAt ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg := by
    intro j
    let evj : (LegVec3 →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (TruthMines.DegenerateErgoregionKillingExtension.basisVec3 j)
    have hcd1 : ContDiffAt ℝ 1 (evj ∘ fderiv ℝ f₃) q_leg :=
      evj.contDiff.contDiffAt.comp q_leg (hf₃.fderiv_right (m := 1) (by norm_num))
    exact hcd1.differentiableAt one_ne_zero
  have hev_diff : ∀ᶠ z : LegVec3 in 𝓝 q_leg, DifferentiableAt ℝ f₃ z := by
    filter_upwards [hf₃_cd1.eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  have hp2_x : ∀ μ ν : Fin 4,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν fL) x_leg =
        Fin.cases 0 (fun i => Fin.cases 0
          (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg) ν) μ := by
    intro μ ν
    have hev_p1 : TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν fL =ᶠ[𝓝 x_leg]
        fun y => Fin.cases (0 : ℝ)
          (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃
            (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y)) ν := by
      have hev_q' : {z : LegVec3 | DifferentiableAt ℝ f₃ z} ∈
          𝓝 (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 x_leg) := by
        rw [hq_leg_eq]; exact hev_diff
      have hev_x : ∀ᶠ y : LegVec4 in 𝓝 x_leg,
          DifferentiableAt ℝ f₃ (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y) :=
        TruthMines.DegenerateErgoregionKillingExtension.continuous_spatialProj4.continuousAt.preimage_mem_nhds
          hev_q'
      filter_upwards [hev_x] with y hy
      exact TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_spatialProj4 hy ν
    rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_eq_of_eventuallyEq hev_p1 μ]
    refine Fin.cases ?_ ?_ ν
    · change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ (fun _ => (0 : ℝ)) x_leg = _
      rw [TruthMines.DegenerateErgoregionKillingExtension.pderiv4_const]
      exact Fin.cases rfl (fun _ => rfl) μ
    · intro j
      change TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
        (fun y => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃
          (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 y)) x_leg = _
      have hpj' : DifferentiableAt ℝ (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃)
          (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 x_leg) := by
        rw [hq_leg_eq]; exact hp3_diff j
      have h := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_spatialProj4
        (x := x_leg) hpj' μ
      rw [h, hq_leg_eq]
      exact Fin.cases rfl (fun _ => rfl) μ
  have hu_apply : ∀ k : Fin 3, u k = XL k.succ := fun _ => rfl
  have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have hfc0 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 0 = 0 := fun _ => rfl
  have hfc1 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 1 = g 0 := fun _ => rfl
  have hfc2 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 2 = g 1 := fun _ => rfl
  have hfc3 : ∀ (g : Fin 3 → ℝ), @Fin.cases 3 (fun _ => ℝ) 0 g 3 = g 2 := fun _ => rfl
  have htanL : TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 fL x_leg XL = 0 := by
    have h0 := leg_dirDeriv4_comp (fun y => f₃ (toLeg3 (spatialProj4 y))) x X
    rw [hfn_leg] at h0; exact h0.trans htan
  have htan3 : (∑ k : Fin 3, u k *
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg) = 0 := by
    have h0 := htanL
    unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv4 at h0
    simp_rw [hp1_x] at h0
    simp only [Fin.sum_univ_four, Fin.isValue, hfc0, hfc1, hfc2, hfc3] at h0
    simp_rw [hu_apply]
    simp only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3]
    linarith only [h0]
  have hnull0 : TruthMines.DegenerateErgoregionKillingExtension.quadForm4 (gL x0_leg) XL = 0 := by
    rw [← hgLx]; dsimp only [gL, toLegMetric4, x_leg]
    rw [toLeg4.symm_apply_apply, leg_quadForm4_eq]; exact hnull
  have horth0 : TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (gL x0_leg)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 x0_leg) XL = 0 := by
    change TruthMines.DegenerateErgoregionKillingExtension.bilinForm4 (gL x0_leg)
      (TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 x_leg) XL = 0
    rw [← hgLx]; dsimp only [gL, toLegMetric4, x_leg]
    rw [toLeg4.symm_apply_apply]
    have hst : TruthMines.DegenerateErgoregionKillingExtension.stationaryVec4 (toLeg4 x) =
        toLeg4 (stationaryVec4 x) := by
      have := congr_fun toLegVecField4_stationaryVec4 (toLeg4 x)
      dsimp only [toLegVecField4] at this; rw [toLeg4.symm_apply_apply] at this; exact this.symm
    rw [hst, leg_bilinForm4_eq]; exact horthT
  have hquad_rel := fun k : Fin 3 =>
    quotientMetric3_christoffel_quad_eq_pes S hqΩ hX_pos hnull0 horth0 k
  unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian4
    TruthMines.DegenerateErgoregionKillingExtension.covHessian3
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 μ
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv4 ν fL) x_leg -
       ∑ σ : Fin 4,
        TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x_leg σ μ ν *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv4 σ fL x_leg) *
        XL μ * XL ν) =
    ∑ i : Fin 3, ∑ j : Fin 3,
      (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg -
       ∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.christoffel3
          (quotientMetric3_pes S) q_leg k i j *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg) *
        u i * u j
  simp_rw [hp2_x, hp1_x, hchris_x]
  have hlhs :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (Fin.cases (0 : ℝ) (fun i => Fin.cases (0 : ℝ)
          (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
            (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg) ν) μ -
         ∑ σ : Fin 4,
          TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg σ μ ν *
            Fin.cases (0 : ℝ)
              (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃ q_leg) σ) *
          XL μ * XL ν) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg * u i * u j) -
      ∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg k.succ μ ν *
              XL μ * XL ν) := by
    simp_rw [hu_apply]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, hfc0, hfc1, hfc2, hfc3,
      h1, h2, h3]
    ring
  have hrhs :
      (∑ i : Fin 3, ∑ j : Fin 3,
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg -
         ∑ k : Fin 3,
          TruthMines.DegenerateErgoregionKillingExtension.christoffel3
            (quotientMetric3_pes S) q_leg k i j *
            TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg) *
          u i * u j) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
          (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg * u i * u j) -
      ∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          (∑ i : Fin 3, ∑ j : Fin 3,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel3
              (quotientMetric3_pes S) q_leg k i j * u i * u j) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hlhs, hrhs]
  have hsum_rel :
      (∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          (∑ i : Fin 3, ∑ j : Fin 3,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel3
              (quotientMetric3_pes S) q_leg k i j * u i * u j)) =
      ∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          ((∑ μ : Fin 4, ∑ ν : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg k.succ μ ν *
              XL μ * XL ν) +
           (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
            q_leg u / gL x0_leg 0 0) * u k) :=
    Finset.sum_congr rfl fun k _ => by rw [hquad_rel k]
  rw [hsum_rel]
  have hcancel :
      (∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          ((∑ μ : Fin 4, ∑ ν : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg k.succ μ ν *
              XL μ * XL ν) +
           (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
            (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
            q_leg u / gL x0_leg 0 0) * u k)) =
      (∑ k : Fin 3,
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            TruthMines.DegenerateErgoregionKillingExtension.christoffel4 gL x0_leg k.succ μ ν *
              XL μ * XL ν)) +
      (TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
        (fun y => gL (TruthMines.DegenerateErgoregionKillingExtension.spacetimePoint4 0 y) 0 0)
        q_leg u / gL x0_leg 0 0) *
        (∑ k : Fin 3, u k *
          TruthMines.DegenerateErgoregionKillingExtension.pderiv3 k f₃ q_leg) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hcancel, htan3, mul_zero, add_zero]

/-- `3D`-to-`4D` strict `T`-null convexity bridge via `quotientMetric3_pes S`. -/
lemma isStrictlyTNullConvexAt4_of_quotientMetric3_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {f₃ : LegVec3 → ℝ} {x : Vec4} (c₀ : ℝ)
    (hqΩ : spatialProj4 x ∈ S.Ω₃)
    (hX_pos : 0 < killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 x)))
    (hf₃ : ContDiffAt ℝ 2 f₃ (toLeg3 (spatialProj4 x)))
    (hgrad : ∃ i : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃ (toLeg3 (spatialProj4 x)) ≠ 0)
    (hhess : ∀ u : LegVec3, u ≠ 0 →
      TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3 f₃ (toLeg3 (spatialProj4 x)) u = 0 →
      TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 (spatialProj4 x))) u = 0 →
      TruthMines.DegenerateErgoregionKillingExtension.covHessian3
        (quotientMetric3_pes S) f₃ (toLeg3 (spatialProj4 x)) u u < 0) :
    IsStrictlyTNullConvexAt4 S.g stationaryVec4
      (fun y => f₃ (toLeg3 (spatialProj4 y)) - c₀) x := by
  let q := spatialProj4 x
  let q_leg := toLeg3 q
  let f₃_c : LegVec3 → ℝ := fun z => f₃ z - c₀
  have hf₃_c_cd : ContDiffAt ℝ 2 f₃_c q_leg := hf₃.sub contDiffAt_const
  have hf₃_cd1 : ContDiffAt ℝ 1 f₃ q_leg := hf₃.of_le one_le_two
  have hf₃_d_nhds : ∀ᶠ z : LegVec3 in 𝓝 q_leg, DifferentiableAt ℝ f₃ z := by
    filter_upwards [hf₃_cd1.eventually (by simp)] with z hz
    exact hz.differentiableAt one_ne_zero
  have hp_eq_nhds : ∀ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃_c =ᶠ[𝓝 q_leg]
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃ := by
    intro j
    filter_upwards [hf₃_d_nhds] with z hz
    unfold TruthMines.DegenerateErgoregionKillingExtension.pderiv3
    have hd : HasFDerivAt f₃_c (fderiv ℝ f₃ z - (0 : LegVec3 →L[ℝ] ℝ)) z :=
      hz.hasFDerivAt.sub (hasFDerivAt_const c₀ z)
    rw [sub_zero] at hd; rw [hd.fderiv]
  have hp_eq : ∀ j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃_c q_leg =
        TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃ q_leg :=
    fun j => (hp_eq_nhds j).self_of_nhds
  have hpp_eq : ∀ i j : Fin 3,
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃_c) q_leg =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i
        (TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃) q_leg :=
    fun i j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3_eq_of_eventuallyEq
      (hp_eq_nhds j) i
  have hf₃_c_d : DifferentiableAt ℝ f₃_c q_leg :=
    (hf₃_c_cd.of_le one_le_two).differentiableAt one_ne_zero
  have hq_leg_eq : TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (toLeg4 x) = q_leg :=
    (toLeg3_spatialProj4 x).symm
  have hp4_c : ∀ ν : Fin 4,
      pderiv4 ν (fun y => f₃_c (toLeg3 (spatialProj4 y))) x =
        Fin.cases 0 (fun j => TruthMines.DegenerateErgoregionKillingExtension.pderiv3 j f₃_c q_leg) ν := by
    intro ν
    rw [← leg_pderiv4_comp]
    have hfn : (fun z : LegVec4 => f₃_c (toLeg3 (spatialProj4 (toLeg4.symm z)))) =
        fun z => f₃_c (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 z) := by
      ext z; rw [spatialProj4_toLeg4_symm, toLeg3.apply_symm_apply]
    rw [hfn]
    have hfd' : DifferentiableAt ℝ f₃_c
        (TruthMines.DegenerateErgoregionKillingExtension.spatialProj4 (toLeg4 x)) := by
      rwa [hq_leg_eq]
    have h := TruthMines.DegenerateErgoregionKillingExtension.pderiv4_comp_spatialProj4
      (x := toLeg4 x) hfd' ν
    rwa [hq_leg_eq] at h
  change IsStrictlyTNullConvexAt4 S.g stationaryVec4
    (fun y => f₃_c (toLeg3 (spatialProj4 y))) x
  refine ⟨?_, ?_, ?_⟩
  · unfold dirDeriv4 stationaryVec4
    have hb0 : ∀ μ : Fin 4, basisVec4 0 μ = if μ = 0 then 1 else 0 :=
      fun μ => basisVec4_coord_ite 0 μ
    simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      one_mul, zero_mul, add_zero]
    exact hp4_c 0
  · obtain ⟨i, hi⟩ := hgrad
    refine ⟨i.succ, ?_⟩
    rw [hp4_c i.succ]
    change TruthMines.DegenerateErgoregionKillingExtension.pderiv3 i f₃_c q_leg ≠ 0
    rwa [hp_eq i]
  · intro X hX_ne htan hnull horth
    let u : LegVec3 := toLeg3 (spatialProj4 X)
    have hgx : S.g x = S.g (spacetimePoint4 0 q) := by
      have h1 := S.g_spacetimePoint4_eq hqΩ (x 0)
      rwa [spacetimePoint4_spatialProj4_e4 x] at h1
    have hg00_pos : 0 < S.g (spacetimePoint4 0 q) 0 0 := by
      rwa [S.killingNorm_stationary_eq_g00] at hX_pos
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hX_succ : ∀ i : Fin 3, X i.succ = 0 := fun i => congr_fun hu0 i
      have horth0 : S.g x 0 0 * X 0 = 0 := by
        have h0 := horth
        have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 :=
          fun μ => basisVec4_coord_ite 0 μ
        have hX1 : X 1 = 0 := hX_succ 0
        have hX2 : X 2 = 0 := hX_succ 1
        have hX3 : X 3 = 0 := hX_succ 2
        unfold bilinForm4 at h0
        simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          hX1, hX2, hX3] at h0
        linarith only [h0]
      rw [hgx] at horth0
      have hX0 : X 0 = 0 := (mul_eq_zero.mp horth0).resolve_left hg00_pos.ne'
      apply hX_ne; ext μ; refine Fin.cases hX0 hX_succ μ
    have htan3 : TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3 f₃ q_leg u = 0 := by
      have h0 := htan
      unfold dirDeriv4 at h0
      simp_rw [hp4_c] at h0
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.cases_zero, mul_zero, zero_add,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
        Fin.cases_succ, hp_eq] at h0
      unfold TruthMines.DegenerateErgoregionKillingExtension.dirDeriv3
      have hu_c : ∀ i : Fin 3, u i = X i.succ := fun _ => rfl
      simp only [hu_c, Fin.sum_univ_three]
      exact h0
    have hnull3 :
        TruthMines.DegenerateErgoregionKillingExtension.quadForm3
          (quotientMetric3_pes S q_leg) u = 0 := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
      rw [quotientMetric3_pullback_eq_pes S hqΩ X X]
      have hn0 : bilinForm4 (S.g (spacetimePoint4 0 q)) X X = 0 := by
        rw [← hgx]; exact hnull
      have ho0 : bilinForm4 (S.g (spacetimePoint4 0 q))
          (stationaryVec4 (spacetimePoint4 0 q)) X = 0 := by
        change bilinForm4 (S.g (spacetimePoint4 0 q)) (stationaryVec4 x) X = 0
        rw [← hgx]; exact horth
      rw [hn0, ho0]; ring
    rw [covHessian4_stationary_eq_covHessian3_quotientMetric3_pes S hqΩ hX_pos
      hf₃_c_cd htan hnull horth]
    have hhess_eq :
        TruthMines.DegenerateErgoregionKillingExtension.covHessian3
          (quotientMetric3_pes S) f₃_c q_leg u u =
        TruthMines.DegenerateErgoregionKillingExtension.covHessian3
          (quotientMetric3_pes S) f₃ q_leg u u := by
      unfold TruthMines.DegenerateErgoregionKillingExtension.covHessian3
      simp_rw [hpp_eq, hp_eq]
    rw [hhess_eq]
    exact hhess u hu_ne htan3 hnull3

/-- Pure `4 × 4` Lorentzian linear algebra inside the ergoregion: any `M`-isometry `J` with
`0 < J.det` fixing `v₀ = ![1, 0, 0, 0]` (`0 < M 0 0`), fixing `v₁` with
`0 < (M *ᵥ v₀ ⬝ᵥ v₁) ^ 2 - M 0 0 * (v₁ ⬝ᵥ M *ᵥ v₁)`, and whose transpose fixes a nonzero covector
`dF` orthogonal to `v₀` and `v₁` (`dF 0 = 0`, `dF ⬝ᵥ v₁ = 0`) equals `1`. -/
lemma matrix4_eq_one_of_iso_fix_plane_and_orth_pes
    {M J : Matrix (Fin 4) (Fin 4) ℝ}
    (hlor : IsLorentzianMatrix4 M)
    (hM00 : 0 < M 0 0)
    (hiso : J.transpose * M * J = M)
    (hdet_pos : 0 < J.det)
    (hJe0 : J.mulVec (toLeg4 (basisVec4 0)) = toLeg4 (basisVec4 0))
    {v₁ dF : Fin 4 → ℝ}
    (hJv₁ : J.mulVec v₁ = v₁)
    (hW_pos : 0 < (dotProduct (M.mulVec (toLeg4 (basisVec4 0))) v₁) ^ 2 -
      M 0 0 * dotProduct v₁ (M.mulVec v₁))
    (hdF0 : dF 0 = 0)
    (hdFv₁ : dotProduct dF v₁ = 0)
    (hdF_ne : ∃ i : Fin 3, dF i.succ ≠ 0)
    (hJdF : J.transpose.mulVec dF = dF) :
    J = 1 := by
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hlor.det_neg.ne
  have hM_symm : ∀ a b : Fin 4, M a b = M b a := fun a b => by
    have := congr_fun (congr_fun hlor.isSymm b) a
    simpa only [Matrix.transpose_apply] using this
  have hsym_dot : ∀ x y : Fin 4 → ℝ, dotProduct (M.mulVec x) y = dotProduct x (M.mulVec y) := by
    intro x y
    change (∑ a : Fin 4, (∑ b : Fin 4, M a b * x b) * y a) =
      ∑ a : Fin 4, x a * (∑ b : Fin 4, M a b * y b)
    simp only [Fin.sum_univ_four]
    rw [hM_symm 1 0, hM_symm 2 0, hM_symm 3 0, hM_symm 2 1, hM_symm 3 1, hM_symm 3 2]
    ring
  let v₀ : Fin 4 → ℝ := toLeg4 (basisVec4 0)
  have hv₀_val : v₀ 0 = 1 ∧ v₀ 1 = 0 ∧ v₀ 2 = 0 ∧ v₀ 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hMv0 : M.mulVec v₀ = fun μ => M μ 0 := by
    ext μ; unfold Matrix.mulVec dotProduct
    rw [Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1, hv₀_val.2.2.1, hv₀_val.2.2.2]; ring
  have hv₀_M_v₀ : dotProduct v₀ (M.mulVec v₀) = M 0 0 := by
    rw [hMv0]; unfold dotProduct
    rw [Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1, hv₀_val.2.2.1, hv₀_val.2.2.2]; ring
  let v₂ : Fin 4 → ℝ := M⁻¹.mulVec dF
  have hMv2 : M.mulVec v₂ = dF := by
    dsimp only [v₂]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hJv₂ : J.mulVec v₂ = v₂ := by
    have hJtM_unit : IsUnit (J.transpose * M).det := by
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact (isUnit_iff_ne_zero.mpr hdet_pos.ne').mul hM_unit
    have h1 : (J.transpose * M).mulVec (J.mulVec v₂) = dF := by
      dsimp only [v₂]
      rw [Matrix.mulVec_mulVec, hiso, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
    have h2 : (J.transpose * M).mulVec v₂ = dF := by
      dsimp only [v₂]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv M hM_unit,
        Matrix.mul_one, hJdF]
    calc J.mulVec v₂
        = ((J.transpose * M)⁻¹ * (J.transpose * M)).mulVec (J.mulVec v₂) := by
            rw [Matrix.nonsing_inv_mul _ hJtM_unit, Matrix.one_mulVec]
      _ = (J.transpose * M)⁻¹.mulVec ((J.transpose * M).mulVec (J.mulVec v₂)) := by
            rw [← Matrix.mulVec_mulVec]
      _ = (J.transpose * M)⁻¹.mulVec ((J.transpose * M).mulVec v₂) := by rw [h1, h2]
      _ = ((J.transpose * M)⁻¹ * (J.transpose * M)).mulVec v₂ := by rw [Matrix.mulVec_mulVec]
      _ = v₂ := by rw [Matrix.nonsing_inv_mul _ hJtM_unit, Matrix.one_mulVec]
  -- Timelike combination `u_tl` in `span(v₀, v₁)` ensures every nonzero vector `M`-orthogonal to
  -- `(v₀, v₁)` is strictly `M`-spacelike
  let a_tl : ℝ := dotProduct (M.mulVec v₀) v₁
  let u_tl : Fin 4 → ℝ := a_tl • v₀ - (M 0 0) • v₁
  have hu_tl_neg : dotProduct u_tl (M.mulVec u_tl) < 0 := by
    dsimp only [u_tl]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      hv₀_M_v₀, ← hsym_dot v₀ v₁, dotProduct_comm v₁ (M.mulVec v₀)]
    simp only [smul_eq_mul]
    have hEq : a_tl * (a_tl * M 0 0) - a_tl * (M 0 0 * a_tl) -
        (M 0 0 * (a_tl * a_tl) - M 0 0 * (M 0 0 * dotProduct v₁ (M.mulVec v₁))) =
        -(M 0 0 * (a_tl ^ 2 - M 0 0 * dotProduct v₁ (M.mulVec v₁))) := by ring
    rw [hEq]
    exact neg_neg_of_pos (mul_pos hM00 hW_pos)
  have hu_tl_ne : toLeg4.symm u_tl ≠ 0 := fun h0 => by
    have hu0 : u_tl = 0 := by
      have := congr_arg toLeg4 h0; rwa [toLeg4.apply_symm_apply, map_zero] at this
    rw [hu0, zero_dotProduct] at hu_tl_neg
    exact lt_irrefl 0 hu_tl_neg
  have hq_eq : ∀ w : Fin 4 → ℝ, quadForm4 M (toLeg4.symm w) = dotProduct w (M.mulVec w) := by
    intro w
    change (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * w μ * w ν) =
      ∑ μ : Fin 4, w μ * (∑ ν : Fin 4, M μ ν * w ν)
    simp only [Fin.sum_univ_four]; ring
  have hb_eq : ∀ w₁ w₂ : Fin 4 → ℝ,
      bilinForm4 M (toLeg4.symm w₁) (toLeg4.symm w₂) = dotProduct (M.mulVec w₁) w₂ := by
    intro w₁ w₂
    change (∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * w₁ μ * w₂ ν) =
      ∑ ν : Fin 4, (∑ μ : Fin 4, M ν μ * w₁ μ) * w₂ ν
    simp only [Fin.sum_univ_four]
    rw [hM_symm 1 0, hM_symm 2 0, hM_symm 3 0, hM_symm 2 1, hM_symm 3 1, hM_symm 3 2]
    ring
  have hsp_orth : ∀ w : Fin 4 → ℝ, w ≠ 0 →
      dotProduct (M.mulVec v₀) w = 0 → dotProduct (M.mulVec v₁) w = 0 →
      0 < dotProduct w (M.mulVec w) := by
    intro w hw h0w h1w
    have hut_q : killingNorm4 (fun _ => toLeg4.symm u_tl) (fun _ => M) 0 < 0 := by
      unfold killingNorm4; rwa [hq_eq]
    have hut_b : bilinForm4 M (toLeg4.symm u_tl) (toLeg4.symm w) = 0 := by
      rw [hb_eq]; dsimp only [u_tl]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
        sub_dotProduct, smul_dotProduct, smul_dotProduct, h0w, h1w,
        smul_zero, smul_zero, sub_self]
    have hw_ne' : toLeg4.symm w ≠ 0 := fun h0 => hw (by
      have := congr_arg toLeg4 h0; rwa [toLeg4.apply_symm_apply, map_zero] at this)
    have hsp := spacelike_of_lorentzian_orth_timelike_ci hlor hut_q hut_b hw_ne'
    rwa [← hq_eq]
  have hv₂_ne : v₂ ≠ 0 := by
    obtain ⟨i, hi⟩ := hdF_ne
    intro h0; apply hi; rw [← hMv2, h0, Matrix.mulVec_zero]; rfl
  have hv₂_orth0 : dotProduct (M.mulVec v₀) v₂ = 0 := by
    rw [hsym_dot, hMv2]; unfold dotProduct
    rw [Fin.sum_univ_four, hv₀_val.1, hv₀_val.2.1, hv₀_val.2.2.1, hv₀_val.2.2.2, hdF0]; ring
  have hv₂_orth1 : dotProduct (M.mulVec v₁) v₂ = 0 := by
    rw [hsym_dot, hMv2, dotProduct_comm]; exact hdFv₁
  have hv₂_pos : 0 < dotProduct v₂ (M.mulVec v₂) := hsp_orth v₂ hv₂_ne hv₂_orth0 hv₂_orth1
  -- Cofactor `4`-vector `v₃` orthogonal to `ξ₀ = M *ᵥ v₀`, `ξ₁ = M *ᵥ v₁`, `ξ₂ = dF`
  let ξ₀ : Fin 4 → ℝ := M.mulVec v₀
  let ξ₁ : Fin 4 → ℝ := M.mulVec v₁
  let ξ₂ : Fin 4 → ℝ := dF
  have hξ_indep : ∀ a b c : ℝ, a • ξ₀ + b • ξ₁ + c • ξ₂ = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c hlin
    have hMinv : a • v₀ + b • v₁ + c • v₂ = 0 := by
      have hm := congr_arg (fun u => M⁻¹.mulVec u) hlin
      dsimp only [ξ₀, ξ₁, ξ₂] at hm
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec, Matrix.one_mulVec] at hm
      exact hm
    have hc2 : dotProduct (a • v₀ + b • v₁ + c • v₂) (M.mulVec v₂) = 0 := by
      rw [hMinv, zero_dotProduct]
    rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      ← hsym_dot v₀ v₂, ← hsym_dot v₁ v₂, hv₂_orth0, hv₂_orth1] at hc2
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add] at hc2
    have hc0 : c = 0 := (mul_eq_zero.mp hc2).resolve_right hv₂_pos.ne'
    rw [hc0, zero_smul, add_zero] at hMinv
    have hd0 : dotProduct (a • v₀ + b • v₁) (M.mulVec v₀) = 0 := by rw [hMinv, zero_dotProduct]
    have hd1 : dotProduct (a • v₀ + b • v₁) (M.mulVec v₁) = 0 := by rw [hMinv, zero_dotProduct]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, hv₀_M_v₀,
      dotProduct_comm v₁ (M.mulVec v₀)] at hd0
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, ← hsym_dot v₀ v₁] at hd1
    simp only [smul_eq_mul] at hd0 hd1
    have hdet_ab : (a_tl ^ 2 - M 0 0 * dotProduct v₁ (M.mulVec v₁)) * b = 0 := by
      dsimp only [a_tl]; linear_combination a_tl * hd0 - (M 0 0) * hd1
    have hb0 : b = 0 := (mul_eq_zero.mp hdet_ab).resolve_left hW_pos.ne'
    rw [hb0, zero_mul, add_zero] at hd0
    exact ⟨(mul_eq_zero.mp hd0).resolve_right hM00.ne', hb0, hc0⟩
  let det3 : Fin 4 → ℝ := fun μ =>
    ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (if σ 0 = μ then 1 else 0) * ξ₀ (σ 1) * ξ₁ (σ 2) * ξ₂ (σ 3)
  let v₃ : Fin 4 → ℝ := det3
  have hv₃_dot : ∀ w : Fin 4 → ℝ,
      dotProduct w v₃ =
        (Matrix.of fun (r : Fin 4) (c : Fin 4) =>
          if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r).det := by
    intro w
    rw [Matrix.det_apply]
    unfold dotProduct
    dsimp only [v₃, det3]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Fin.prod_univ_four]
    have h0 : (Matrix.of fun (r : Fin 4) (c : Fin 4) =>
        if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r) (σ 0) 0 =
        w (σ 0) := rfl
    have h1 : (Matrix.of fun (r : Fin 4) (c : Fin 4) =>
        if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r) (σ 1) 1 =
        ξ₀ (σ 1) := rfl
    have h2 : (Matrix.of fun (r : Fin 4) (c : Fin 4) =>
        if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r) (σ 2) 2 =
        ξ₁ (σ 2) := rfl
    have h3 : (Matrix.of fun (r : Fin 4) (c : Fin 4) =>
        if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r) (σ 3) 3 =
        ξ₂ (σ 3) := rfl
    rw [h0, h1, h2, h3]
    have hrw : ∀ μ : Fin 4,
        w μ * (((Equiv.Perm.sign σ : ℤ) : ℝ) * (if σ 0 = μ then 1 else 0) *
          ξ₀ (σ 1) * ξ₁ (σ 2) * ξ₂ (σ 3)) =
        if μ = σ 0 then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (w (σ 0) * ξ₀ (σ 1) * ξ₁ (σ 2) * ξ₂ (σ 3))
        else 0 := by
      intro μ; by_cases hμ : μ = σ 0
      · subst hμ; simp only [↓reduceIte]; ring
      · have hne : σ 0 ≠ μ := fun h => hμ h.symm
        simp only [hμ, hne, ↓reduceIte]; ring
    simp_rw [hrw]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h => False.elim (h (Finset.mem_univ _))]
  have hv₃_orth0 : dotProduct (M.mulVec v₀) v₃ = 0 := by
    change dotProduct ξ₀ v₃ = 0; rw [hv₃_dot]
    exact Matrix.det_zero_of_column_eq (i := 0) (j := 1) (by decide) (fun _ => rfl)
  have hv₃_orth1 : dotProduct (M.mulVec v₁) v₃ = 0 := by
    change dotProduct ξ₁ v₃ = 0; rw [hv₃_dot]
    exact Matrix.det_zero_of_column_eq (i := 0) (j := 2) (by decide) (fun _ => rfl)
  have hv₃_orth2 : dotProduct (M.mulVec v₂) v₃ = 0 := by
    rw [hMv2]; change dotProduct ξ₂ v₃ = 0; rw [hv₃_dot]
    exact Matrix.det_zero_of_column_eq (i := 0) (j := 3) (by decide) (fun _ => rfl)
  have hv₃_ne : v₃ ≠ 0 := by
    intro hv0
    have hex_w : ∃ k : Fin 4, ∀ a b c : ℝ,
        (fun μ : Fin 4 => if μ = k then (1 : ℝ) else 0) ≠ a • ξ₀ + b • ξ₁ + c • ξ₂ := by
      by_contra h_all
      push Not at h_all
      choose a_fn b_fn c_fn h_basis using h_all
      let A₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k j =>
        if j = 0 then a_fn k else if j = 1 then b_fn k else if j = 2 then c_fn k else 0
      let C₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun j μ =>
        if j = 0 then ξ₀ μ else if j = 1 then ξ₁ μ else if j = 2 then ξ₂ μ else 0
      have hAC : A₄ * C₄ = 1 := by
        ext k μ
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        have hA0 : A₄ k 0 = a_fn k := rfl
        have hA1 : A₄ k 1 = b_fn k := rfl
        have hA2 : A₄ k 2 = c_fn k := rfl
        have hA3 : A₄ k 3 = 0 := rfl
        have hC0 : C₄ 0 μ = ξ₀ μ := rfl
        have hC1 : C₄ 1 μ = ξ₁ μ := rfl
        have hC2 : C₄ 2 μ = ξ₂ μ := rfl
        have hC3 : C₄ 3 μ = 0 := rfl
        rw [hA0, hA1, hA2, hA3, hC0, hC1, hC2, hC3]
        have hb_μ := congr_fun (h_basis k) μ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hb_μ
        rw [Matrix.one_apply]
        by_cases hkμ : k = μ
        · subst hkμ; simp only [↓reduceIte] at hb_μ ⊢; linarith only [hb_μ]
        · have hμk : μ ≠ k := fun h => hkμ h.symm
          simp only [hkμ, hμk, ↓reduceIte] at hb_μ ⊢; linarith only [hb_μ]
      have hdet1 : (A₄ * C₄).det = 1 := by rw [hAC, Matrix.det_one]
      have hC0_det : C₄.det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero 3 (fun _ => rfl)
      rw [Matrix.det_mul, hC0_det, mul_zero] at hdet1
      exact zero_ne_one hdet1
    obtain ⟨k_w, hk_w⟩ := hex_w
    let w : Fin 4 → ℝ := fun μ => if μ = k_w then 1 else 0
    let Mw : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c =>
      if c = 0 then w r else if c = 1 then ξ₀ r else if c = 2 then ξ₁ r else ξ₂ r
    have hdet_Mw : Mw.det = 0 := by
      rw [← hv₃_dot w, hv0, dotProduct_zero]
    have hnot_unit : ¬ IsUnit Mw := fun hu =>
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Mw).mp hu)) hdet_Mw
    have hnot_li : ¬ LinearIndependent ℝ Mw.col := fun hcol =>
      hnot_unit (Matrix.linearIndependent_col_iff_isUnit.mp hcol)
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨g, hg_zero, k₀, hk₀⟩ := hnot_li
    have hg_sum : g 0 • w + (g 1 • ξ₀ + g 2 • ξ₁ + g 3 • ξ₂) = 0 := by
      ext r
      have hr := congr_fun hg_zero r
      rw [Fin.sum_univ_four] at hr
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      have hc0 : Mw.col 0 r = w r := rfl
      have hc1 : Mw.col 1 r = ξ₀ r := rfl
      have hc2 : Mw.col 2 r = ξ₁ r := rfl
      have hc3 : Mw.col 3 r = ξ₂ r := rfl
      rw [hc0, hc1, hc2, hc3] at hr
      linarith only [hr]
    by_cases hg0 : g 0 = 0
    · rw [hg0, zero_smul, zero_add] at hg_sum
      obtain ⟨h1, h2, h3⟩ := hξ_indep (g 1) (g 2) (g 3) (by
        ext r; simpa only [Pi.add_apply, add_assoc] using congr_fun hg_sum r)
      fin_cases k₀
      · exact hk₀ hg0
      · exact hk₀ h1
      · exact hk₀ h2
      · exact hk₀ h3
    · refine hk_w (-(g 0)⁻¹ * g 1) (-(g 0)⁻¹ * g 2) (-(g 0)⁻¹ * g 3) ?_
      ext r
      have hr := congr_fun hg_sum r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
      field_simp [hg0]; linarith only [hr]
  have hv₃_pos : 0 < dotProduct v₃ (M.mulVec v₃) := hsp_orth v₃ hv₃_ne hv₃_orth0 hv₃_orth1
  let colVec : Fin 4 → Fin 4 → ℝ := fun k =>
    if k = 0 then v₀ else if k = 1 then v₁ else if k = 2 then v₂ else v₃
  have hcol_val : colVec 0 = v₀ ∧ colVec 1 = v₁ ∧ colVec 2 = v₂ ∧ colVec 3 = v₃ :=
    ⟨rfl, rfl, rfl, rfl⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ k => colVec k μ
  have hB_ker : ∀ α : Fin 4 → ℝ, B.mulVec α = 0 → α = 0 := by
    intro α hα
    have hcomb : α 0 • v₀ + α 1 • v₁ + α 2 • v₂ + α 3 • v₃ = 0 := by
      ext μ; have hμ := congr_fun hα μ
      change (∑ k : Fin 4, colVec k μ * α k) = 0 at hμ
      rw [Fin.sum_univ_four, hcol_val.1, hcol_val.2.1, hcol_val.2.2.1, hcol_val.2.2.2] at hμ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith only [hμ]
    have h3 : dotProduct (α 0 • v₀ + α 1 • v₁ + α 2 • v₂ + α 3 • v₃) (M.mulVec v₃) = 0 := by
      rw [hcomb, zero_dotProduct]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← hsym_dot v₀ v₃, ← hsym_dot v₁ v₃, ← hsym_dot v₂ v₃,
      hv₃_orth0, hv₃_orth1, hv₃_orth2, mul_zero, zero_add] at h3
    have hα3 : α 3 = 0 := (mul_eq_zero.mp h3).resolve_right hv₃_pos.ne'
    rw [hα3, zero_smul, add_zero] at hcomb
    have hMc : α 0 • ξ₀ + α 1 • ξ₁ + α 2 • ξ₂ = 0 := by
      have hm := congr_arg (fun u => M.mulVec u) hcomb
      rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hMv2] at hm
      exact hm
    obtain ⟨h0, h1, h2⟩ := hξ_indep (α 0) (α 1) (α 2) hMc
    ext k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact hα3
  have hB_unit : IsUnit B.det := by
    apply (Matrix.isUnit_iff_isUnit_det B).mp
    apply Matrix.linearIndependent_col_iff_isUnit.mp
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmul : B.mulVec g = 0 := by
      ext μ; have := congr_fun hg μ
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, mul_comm (g _), Pi.zero_apply] using this
    exact fun k => congr_fun (hB_ker g hmul) k
  let β : Fin 4 → ℝ := B⁻¹.mulVec (J.mulVec v₃)
  have hJv₃_eq : J.mulVec v₃ = β 0 • v₀ + β 1 • v₁ + β 2 • v₂ + β 3 • v₃ := by
    have hBB : B.mulVec β = J.mulVec v₃ := by
      dsimp only [β]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_unit, Matrix.one_mulVec]
    ext μ; have hμ := congr_fun hBB.symm μ
    change (J.mulVec v₃) μ = ∑ k : Fin 4, colVec k μ * β k at hμ
    rw [Fin.sum_univ_four, hcol_val.1, hcol_val.2.1, hcol_val.2.2.1, hcol_val.2.2.2] at hμ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hμ]
  have hJ_iso_bilin : ∀ x y : Fin 4 → ℝ,
      dotProduct (M.mulVec (J.mulVec x)) (J.mulVec y) = dotProduct (M.mulVec x) y := by
    intro x y
    calc dotProduct (M.mulVec (J.mulVec x)) (J.mulVec y)
        = dotProduct (J.mulVec x) (M.mulVec (J.mulVec y)) := hsym_dot _ _
      _ = dotProduct x ((J.transpose * M * J).mulVec y) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
              Matrix.mulVec_mulVec]
      _ = dotProduct (M.mulVec x) y := by rw [hiso, hsym_dot]
  let w_diff : Fin 4 → ℝ := β 0 • v₀ + β 1 • v₁ + β 2 • v₂
  have hw_eq : w_diff = J.mulVec v₃ - β 3 • v₃ := by
    ext μ; have := congr_fun hJv₃_eq μ
    simp only [w_diff, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at this ⊢; linarith only [this]
  have hw_M_zero : M.mulVec w_diff = 0 := by
    have hBt : B.transpose.mulVec (M.mulVec w_diff) = 0 := by
      ext k
      have hk : (B.transpose.mulVec (M.mulVec w_diff)) k =
          dotProduct (M.mulVec (colVec k)) w_diff := by
        rw [hsym_dot (colVec k) w_diff]; rfl
      rw [hk]; simp only [Pi.zero_apply]
      fin_cases k
      · change dotProduct (M.mulVec (colVec 0)) w_diff = 0
        have hJv₀ : J.mulVec v₀ = v₀ := hJe0
        rw [hcol_val.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth0, smul_zero, sub_zero,
          ← hJv₀, hJ_iso_bilin, hv₃_orth0]
      · change dotProduct (M.mulVec (colVec 1)) w_diff = 0
        rw [hcol_val.2.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth1, smul_zero, sub_zero,
          ← hJv₁, hJ_iso_bilin, hv₃_orth1]
      · change dotProduct (M.mulVec (colVec 2)) w_diff = 0
        rw [hcol_val.2.2.1, hw_eq, dotProduct_sub, dotProduct_smul, hv₃_orth2, smul_zero, sub_zero,
          ← hJv₂, hJ_iso_bilin, hv₃_orth2]
      · change dotProduct (M.mulVec (colVec 3)) w_diff = 0
        rw [hcol_val.2.2.2]; dsimp only [w_diff]
        rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
          hsym_dot v₃ v₀, dotProduct_comm v₃, hv₃_orth0,
          hsym_dot v₃ v₁, dotProduct_comm v₃, hv₃_orth1,
          hsym_dot v₃ v₂, dotProduct_comm v₃, hv₃_orth2]
        simp only [smul_zero, add_zero]
    have hBt_unit : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
    have hinv := congr_arg (fun u => (B.transpose)⁻¹.mulVec u) hBt
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBt_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hw_zero : w_diff = 0 := by
    have hinv := congr_arg (fun u => M⁻¹.mulVec u) hw_M_zero
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  have hJv₃_smul : J.mulVec v₃ = β 3 • v₃ := sub_eq_zero.mp (hw_eq.symm.trans hw_zero)
  let diagVec : Fin 4 → ℝ := fun k => if k = 3 then β 3 else 1
  have hJB_eq : J * B = B * Matrix.diagonal diagVec := by
    ext μ k
    have hcol_J : (J * B) μ k = (J.mulVec (colVec k)) μ := by
      unfold Matrix.mulVec dotProduct; rw [Matrix.mul_apply]; rfl
    have hcol_B : (B * Matrix.diagonal diagVec) μ k = colVec k μ * diagVec k := by
      rw [Matrix.mul_apply]; unfold Matrix.diagonal
      simp only [Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [hcol_J, hcol_B]
    fin_cases k
    · change (J.mulVec (colVec 0)) μ = colVec 0 μ * diagVec 0
      rw [hcol_val.1, hJe0]; change v₀ μ = v₀ μ * 1; ring
    · change (J.mulVec (colVec 1)) μ = colVec 1 μ * diagVec 1
      rw [hcol_val.2.1, hJv₁]; change v₁ μ = v₁ μ * 1; ring
    · change (J.mulVec (colVec 2)) μ = colVec 2 μ * diagVec 2
      rw [hcol_val.2.2.1, hJv₂]; change v₂ μ = v₂ μ * 1; ring
    · change (J.mulVec (colVec 3)) μ = colVec 3 μ * diagVec 3
      rw [hcol_val.2.2.2, hJv₃_smul]; change (β 3 • v₃) μ = v₃ μ * β 3
      dsimp only [Pi.smul_apply, smul_eq_mul]; ring
  have hdet_JB := congr_arg Matrix.det hJB_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four] at hdet_JB
  have hd_prod : diagVec 0 * diagVec 1 * diagVec 2 * diagVec 3 = β 3 := by
    change (1 : ℝ) * 1 * 1 * β 3 = β 3; ring
  rw [hd_prod] at hdet_JB
  have hdet_J_eq : J.det = β 3 :=
    mul_right_cancel₀ (isUnit_iff_ne_zero.mp hB_unit) (by linarith only [hdet_JB])
  have hβ3_pos : 0 < β 3 := by rwa [← hdet_J_eq]
  have hβ3_sq : (β 3) ^ 2 = 1 := by
    have hnorm := hJ_iso_bilin v₃ v₃
    rw [hJv₃_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hsym_dot v₃ v₃] at hnorm
    simp only [smul_eq_mul] at hnorm
    exact mul_right_cancel₀ hv₃_pos.ne' (by linarith only [hnorm])
  have hβ3_one : β 3 = 1 := (sq_eq_one_iff.mp hβ3_sq).resolve_right (by linarith only [hβ3_pos])
  have hdiag1 : Matrix.diagonal diagVec = 1 := by
    ext a b
    dsimp only [Matrix.diagonal, Matrix.of_apply, diagVec, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, hβ3_one]
  rw [hdiag1, Matrix.mul_one] at hJB_eq
  have := congr_arg (· * B⁻¹) hJB_eq
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_unit, Matrix.mul_one,
    Matrix.one_mul] using this


/-- **Universal Ernst-Band Orbit-Area Non-Collapse (`ernst_band_uniform_orbitArea_lower_bound_pes`)**:
outside any open neighborhood `W₁` of `S.horizonSection3`, there exists `δ_ernst ∈ (0, 1/4]` such
that for every `δ_low ∈ (0, δ_ernst]` and every open `W_inv` (`W₁ ⊆ W_inv`), there exists a
strictly positive constant `w_min > 0` depending **only on `(S, W₁, W_inv, Y₃, δ_low)`** such that
for EVERY open connected `W ⊆ S.Q`, EVERY effective `2π`-periodic stationary Killing flow `(Z, Φ)`
on `stationaryCylinder4 W` with `Z · ω_T = 0`, `0 < W[T, Z](0, q)` on `W ∩ {0 ≤ X₃}`, and
`Φ`-invariance of `W ∩ W_inv`, we have `w_min ≤ W[T, Z](0, q)` at every `q ∈ W \ W_inv` with
`δ_low ≤ X₃ q ≤ δ_ernst`. -/
theorem ernst_band_uniform_orbitArea_lower_bound_pes
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4)
    {W₁ : Set Vec3} (hW₁_open : IsOpen W₁) (hH_sub : S.horizonSection3 ⊆ W₁)
    {Y₃ : Vec3 → ℝ} (hY₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y₃ S.Ω₃)
    (hY_pd : ∀ x ∈ stationaryCylinder4 S.Ω₃, ∀ μ : Fin 4,
      pderiv4 μ (fun z => Y₃ (spatialProj4 z)) x = twistOneForm4 S.g stationaryVec4 x μ) :
    ∃ δ_ernst : ℝ, 0 < δ_ernst ∧ δ_ernst ≤ 1 / 4 ∧
      ∀ {δ_low : ℝ}, 0 < δ_low → δ_low ≤ δ_ernst →
        ∀ {W_inv : Set Vec3}, IsOpen W_inv → W₁ ⊆ W_inv →
          ∃ w_min > 0,
            ∀ {W : Set Vec3}, IsOpen W → W ⊆ S.Q →
              ∀ {Z : VecField4} {Φ : ℝ → Vec4 → Vec4},
                IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W) →
                (∀ x ∈ stationaryCylinder4 W,
                  ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0) →
                (∀ q ∈ W, 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
                  0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q)) →
                (∀ θ : ℝ, ∀ q ∈ W ∩ W_inv,
                  spatialProj4 (Φ θ (spacetimePoint4 0 q)) ∈ W_inv) →
                ∀ q₀ ∈ W \ W_inv,
                  δ_low ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) →
                  killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) ≤ δ_ernst →
                  w_min ≤ orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q₀) := by
  classical
  let X : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let X₃ : Vec3 → ℝ := fun q => X (spacetimePoint4 0 q)
  let Y : Vec4 → ℝ := fun z => Y₃ (spatialProj4 z)
  have hpt0_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => spacetimePoint4 0 q) :=
    contDiff_spacetimePoint4_e4.comp (contDiff_const.prodMk contDiff_id)
  have hX_cd : ContDiffOn ℝ (⊤ : ℕ∞) X (stationaryCylinder4 S.Ω₃) := by
    have hfn : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.horizon_data.vacuum.smooth 0 0
  have hX₃_cont : ContinuousOn X₃ S.Ω₃ :=
    hX_cd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => hq
  have hY_cd : ContDiffOn ℝ (⊤ : ℕ∞) Y (stationaryCylinder4 S.Ω₃) :=
    hY₃_cd.comp contDiff_spatialProj4_e4.contDiffOn fun _ hz => hz
  have hpdX_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ X (spacetimePoint4 0 q)) S.Ω₃ := by
    intro μ
    have hpd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ X) (stationaryCylinder4 S.Ω₃) := by
      intro x hx
      have hfat := hX_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
        (hfat.fderiv_right (by simp))).contDiffWithinAt
    exact hpd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => hq
  have hpdY_cont : ∀ μ : Fin 4,
      ContinuousOn (fun q : Vec3 => pderiv4 μ Y (spacetimePoint4 0 q)) S.Ω₃ := by
    intro μ
    have hpd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ Y) (stationaryCylinder4 S.Ω₃) := by
      intro x hx
      have hfat := hY_cd.contDiffAt (S.horizon_data.vacuum.isOpen_domain.mem_nhds hx)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.contDiffAt.comp x
        (hfat.fderiv_right (by simp))).contDiffWithinAt
    exact hpd.continuousOn.comp hpt0_cd.continuous.continuousOn fun q hq => hq
  let gramXX : Vec3 → ℝ := fun q => gradNormSq4 S.g X (spacetimePoint4 0 q)
  let gramYY : Vec3 → ℝ := fun q => gradNormSq4 S.g Y (spacetimePoint4 0 q)
  let gramXY : Vec3 → ℝ := fun q =>
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
        pderiv4 μ X (spacetimePoint4 0 q) * pderiv4 ν Y (spacetimePoint4 0 q)
  let gramDet : Vec3 → ℝ := fun q => gramXX q * gramYY q - (gramXY q) ^ 2
  have hXX_cont : ContinuousOn gramXX S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdX_cont μ)).mul (hpdX_cont ν)
  have hYY_cont : ContinuousOn gramYY S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdY_cont μ)).mul (hpdY_cont ν)
  have hXY_cont : ContinuousOn gramXY S.Ω₃ :=
    continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ =>
      ((S.continuousOn_inv_metric_slice0 μ ν).mul (hpdX_cont μ)).mul (hpdY_cont ν)
  have hDet_cont : ContinuousOn gramDet S.Ω₃ := (hXX_cont.mul hYY_cont).sub (hXY_cont.pow 2)
  let U_gram : Set Vec3 := {q ∈ S.Ω₃ | 0 < gramXX q ∧ 0 < gramDet q}
  have hU_gram_open : IsOpen U_gram := by
    have h1 : IsOpen {q ∈ S.Ω₃ | 0 < gramXX q} :=
      hXX_cont.isOpen_inter_preimage S.isOpen_Ω₃ isOpen_Ioi
    have h2 : IsOpen {q ∈ S.Ω₃ | 0 < gramDet q} :=
      hDet_cont.isOpen_inter_preimage S.isOpen_Ω₃ isOpen_Ioi
    have heq : U_gram = {q ∈ S.Ω₃ | 0 < gramXX q} ∩ {q ∈ S.Ω₃ | 0 < gramDet q} := by
      ext q; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    rw [heq]; exact h1.inter h2
  have hergo_gram : ∀ q ∈ S.Q, X₃ q = 0 → q ∈ U_gram := by
    intro q hq h0
    have hqΩ : q ∈ S.Ω₃ := S.Q_sub_Ω₃ hq
    have hx0_E : spacetimePoint4 0 q ∈ S.exteriorDomain := hq
    have hx0_Ω : spacetimePoint4 0 q ∈ stationaryCylinder4 S.Ω₃ := hqΩ
    have hXX_pos : 0 < gramXX q := S.ergosurface_gradNormSq_pos hx0_E h0
    obtain ⟨h_orth, h_norm⟩ := S.ernst_grad_orth_and_norm_eq hx0_Ω
    have h0' : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) = 0 := h0
    have hXY_eq : gramXY q = 0 := by
      have hrew : gramXY q = invBilinForm4 (S.g (spacetimePoint4 0 q))
          (toLeg4.symm fun μ => pderiv4 μ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q))
          (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν) := by
        unfold invBilinForm4; dsimp only [gramXY, X]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change _ = (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
          pderiv4 μ (killingNorm4 stationaryVec4 S.g) (spacetimePoint4 0 q) *
          twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν
        rw [hY_pd _ hx0_Ω ν]
      rw [hrew, h_orth, h0', mul_zero]
    have hYY_eq : gramYY q = gramXX q := by
      have hrew : gramYY q = invBilinForm4 (S.g (spacetimePoint4 0 q))
          (toLeg4.symm fun μ => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) μ)
          (toLeg4.symm fun ν => twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν) := by
        unfold invBilinForm4; dsimp only [gramYY, gradNormSq4, Y]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        change _ = (S.g (spacetimePoint4 0 q))⁻¹ μ ν *
          twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) μ *
          twistOneForm4 S.g stationaryVec4 (spacetimePoint4 0 q) ν
        rw [hY_pd _ hx0_Ω μ, hY_pd _ hx0_Ω ν]
      rw [hrew, h_norm, h0', mul_zero, add_zero]
    refine ⟨hqΩ, hXX_pos, ?_⟩
    dsimp only [gramDet]; rw [hYY_eq, hXY_eq]; nlinarith [sq_pos_of_pos hXX_pos]
  -- Extract `δ_ernst ∈ (0, 1/4]` on `S.Q \ W₁`
  have hband_cpt : IsCompact {q ∈ S.Q \ W₁ | -(1 / 4 : ℝ) ≤ X₃ q} :=
    S.isCompact_ergoregionBand3_diff_open hW₁_open hH_sub le_rfl
  let K_bad : Set Vec3 := {q ∈ S.Q \ W₁ | -(1 / 4 : ℝ) ≤ X₃ q} ∩ U_gramᶜ
  have hK_bad_cpt : IsCompact K_bad := hband_cpt.inter_right hU_gram_open.isClosed_compl
  have hδ_ex : ∃ δ_ernst : ℝ, 0 < δ_ernst ∧ δ_ernst ≤ 1 / 4 ∧
      ∀ q ∈ S.Q \ W₁, |X₃ q| ≤ δ_ernst → q ∈ U_gram := by
    rcases Set.eq_empty_or_nonempty K_bad with hemp | hne
    · refine ⟨1 / 4, by norm_num, le_rfl, fun q hq hle => ?_⟩
      by_contra hnot
      have hm : q ∈ K_bad := ⟨⟨hq, by linarith [(abs_le.mp hle).1]⟩, hnot⟩
      rw [hemp] at hm; exact hm
    · have hcont_abs : ContinuousOn (fun q : Vec3 => |X₃ q|) K_bad :=
        continuous_abs.comp_continuousOn (hX₃_cont.mono fun _ hq => S.Q_sub_Ω₃ hq.1.1.1)
      obtain ⟨q_min, hq_min, hmin⟩ := hK_bad_cpt.exists_isMinOn hne hcont_abs
      have hpos : 0 < |X₃ q_min| :=
        abs_pos.mpr fun h0 => hq_min.2 (hergo_gram q_min hq_min.1.1.1 h0)
      refine ⟨min (1 / 4) (|X₃ q_min| / 2), lt_min (by norm_num) (half_pos hpos),
        min_le_left _ _, fun q hq hle => ?_⟩
      by_contra hnot
      have hm : q ∈ K_bad :=
        ⟨⟨hq, by linarith [(abs_le.mp (hle.trans (min_le_left _ _))).1]⟩, hnot⟩
      have hle_min : |X₃ q_min| ≤ |X₃ q| := hmin hm
      linarith [hle.trans (min_le_right _ _), hpos]
  obtain ⟨δ_ernst, hδ_pos, hδ_le, hU_band⟩ := hδ_ex
  refine ⟨δ_ernst, hδ_pos, hδ_le, fun {δ_low} hδ_low_pos hδ_low_le {W_inv} hWinv_open hW₁_sub => ?_⟩
  let K_ernst : Set Vec3 := {q ∈ S.Q \ W_inv | δ_low ≤ X₃ q ∧ X₃ q ≤ δ_ernst}
  have hK_ernst_cpt : IsCompact K_ernst := by
    have hbase : IsCompact {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} :=
      S.isCompact_ergoregionBand3_diff_open hWinv_open (hH_sub.trans hW₁_sub)
        (show δ_low ≤ 1 / 4 by linarith)
    have hsub : K_ernst ⊆ {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} :=
      fun q ⟨hq, h1, _⟩ => ⟨hq, by linarith⟩
    have hcont_K : ContinuousOn X₃ {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} :=
      hX₃_cont.mono fun _ hq => S.Q_sub_Ω₃ hq.1.1
    obtain ⟨C_cl, hC_cl, hEq_cl⟩ :=
      continuousOn_iff_isClosed.mp hcont_K (Icc δ_low δ_ernst) isClosed_Icc
    have hK_eq : K_ernst = C_cl ∩ {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} := by
      ext q; constructor
      · intro hq
        have hb : q ∈ {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} := hsub hq
        have hmem : q ∈ X₃ ⁻¹' Icc δ_low δ_ernst ∩ {q ∈ S.Q \ W_inv | -δ_low ≤ X₃ q} :=
          ⟨hq.2, hb⟩
        rwa [hEq_cl] at hmem
      · intro hmem
        rw [← hEq_cl] at hmem
        exact ⟨hmem.2.1, hmem.1⟩
    rw [hK_eq]; exact hbase.inter_left hC_cl
  rcases Set.eq_empty_or_nonempty K_ernst with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun {W} _ hWQ {_} {_} _ _ _ _ q₀ hq₀ hlo hhi => ?_⟩
    have hm : q₀ ∈ K_ernst := ⟨⟨hWQ hq₀.1, hq₀.2⟩, hlo, hhi⟩
    rw [hK_emp] at hm; exact False.elim hm
  -- Step 1: Uniform velocity supremum lower bound `v_min > 0` across `K_ernst`
  have hcover_ex : ∀ p ∈ K_ernst, ∃ r_p > 0,
      ∀ {W : Set Vec3}, IsOpen W → W ⊆ S.Q →
        ∀ {Z : VecField4} {Φ : ℝ → Vec4 → Vec4},
          IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W) →
          ∀ {q₀ : Vec3}, q₀ ∈ W ∩ Metric.ball p r_p →
            0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q₀) →
            ∃ θ_max ∈ Icc (0 : ℝ) (2 * Real.pi),
              r_p / (2 * Real.pi) <
                ‖spatialProj4 (Z (spacetimePoint4 0
                  (spatialProj4 (Φ θ_max (spacetimePoint4 0 q₀)))))‖ := by
    intro p hp
    obtain ⟨r_p, hr_p_pos, _, hprops⟩ :=
      S.periodic_ergoregion_orbit_exit_and_sup_lower_bound hp.1.1 (lt_of_lt_of_le hδ_low_pos hp.2.1)
    exact ⟨r_p, hr_p_pos, fun {W} hWo hWQ {Z} {Φ} hFl {q₀} hq₀ hOrb =>
      (hprops hWo hWQ hFl hq₀.1 hOrb).2 hq₀.2⟩
  choose r_fn hr_fn_pos hr_fn_bound using fun p : K_ernst => hcover_ex p.1 p.2
  obtain ⟨F_cov, hF_cov⟩ := hK_ernst_cpt.elim_finite_subcover
    (fun p : K_ernst => Metric.ball p.1 (r_fn p))
    (fun _ => Metric.isOpen_ball)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr_fn_pos ⟨q, hq⟩)⟩)
  have hF_ne : F_cov.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨q₀, hq₀⟩ := hK_ne
    have hm := hF_cov hq₀; simp only [hemp, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false] at hm
  let v_min : ℝ := (F_cov.inf' hF_ne fun p => r_fn p) / (2 * Real.pi)
  have hv_min_pos : 0 < v_min := by
    apply div_pos _ (mul_pos two_pos Real.pi_pos)
    obtain ⟨p_m, hp_m, hmin_eq⟩ := Finset.exists_mem_eq_inf' hF_ne (fun p => r_fn p)
    rw [hmin_eq]; exact hr_fn_pos p_m
  -- Step 2: Uniform quotient timelikeness `c_orb > 0` on unit spatial kernel of `(dX₃, dY₃)`
  let B_ker : Set (Vec3 × Vec3) :=
    {z : Vec3 × Vec3 |
      z.1 ∈ K_ernst ∧ z.2 ∈ Metric.sphere (0 : Vec3) 1 ∧
      (∑ i : Fin 3, z.2 i * pderiv4 i.succ X (spacetimePoint4 0 z.1) = 0) ∧
      (∑ i : Fin 3, z.2 i * pderiv4 i.succ Y (spacetimePoint4 0 z.1) = 0)}
  have hB_ker_cpt : IsCompact B_ker := by
    let K_prod : Set (Vec3 × Vec3) := K_ernst ×ˢ Metric.sphere (0 : Vec3) 1
    have hKp_cpt : IsCompact K_prod := hK_ernst_cpt.prod (isCompact_sphere 0 1)
    have hp_Ω : ∀ z ∈ K_prod, z.1 ∈ S.Ω₃ := fun z hz => S.Q_sub_Ω₃ hz.1.1.1
    have hc1 : ContinuousOn
        (fun z : Vec3 × Vec3 => ∑ i : Fin 3, z.2 i * pderiv4 i.succ X (spacetimePoint4 0 z.1))
        K_prod :=
      continuousOn_finsetSum _ fun i _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn).mul
          ((hpdX_cont i.succ).comp continuous_fst.continuousOn hp_Ω)
    have hc2 : ContinuousOn
        (fun z : Vec3 × Vec3 => ∑ i : Fin 3, z.2 i * pderiv4 i.succ Y (spacetimePoint4 0 z.1))
        K_prod :=
      continuousOn_finsetSum _ fun i _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn).mul
          ((hpdY_cont i.succ).comp continuous_fst.continuousOn hp_Ω)
    obtain ⟨C₁, hC₁, hEq₁⟩ := continuousOn_iff_isClosed.mp hc1 {0} isClosed_singleton
    obtain ⟨C₂, hC₂, hEq₂⟩ := continuousOn_iff_isClosed.mp hc2 {0} isClosed_singleton
    have hEq_B : B_ker = K_prod ∩ (C₁ ∩ C₂) := by
      ext z; constructor
      · rintro ⟨hz1, hz2, hd1, hd2⟩
        have hkp : z ∈ K_prod := ⟨hz1, hz2⟩
        have hm1 : z ∈ (fun z : Vec3 × Vec3 =>
            ∑ i : Fin 3, z.2 i * pderiv4 i.succ X (spacetimePoint4 0 z.1)) ⁻¹' {0} ∩ K_prod :=
          ⟨hd1, hkp⟩
        rw [hEq₁] at hm1
        have hm2 : z ∈ (fun z : Vec3 × Vec3 =>
            ∑ i : Fin 3, z.2 i * pderiv4 i.succ Y (spacetimePoint4 0 z.1)) ⁻¹' {0} ∩ K_prod :=
          ⟨hd2, hkp⟩
        rw [hEq₂] at hm2
        exact ⟨hkp, hm1.1, hm2.1⟩
      · rintro ⟨hkp, hc1_m, hc2_m⟩
        have hm1 : z ∈ C₁ ∩ K_prod := ⟨hc1_m, hkp⟩; rw [← hEq₁] at hm1
        have hm2 : z ∈ C₂ ∩ K_prod := ⟨hc2_m, hkp⟩; rw [← hEq₂] at hm2
        exact ⟨hkp.1, hkp.2, hm1.1, hm2.1⟩
    rw [hEq_B]; exact hKp_cpt.inter_right (hC₁.inter hC₂)
  have hquad_pos_on_B : ∀ z ∈ B_ker,
      0 < -TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 z.1)) (toLeg3 z.2) := by
    rintro ⟨q, u⟩ ⟨hqK, hu_sph, huX, huY⟩
    dsimp only at hqK hu_sph huX huY ⊢
    have hq_W1 : q ∈ S.Q \ W₁ := ⟨hqK.1.1, fun h => hqK.1.2 (hW₁_sub h)⟩
    have hq_abs : |X₃ q| ≤ δ_ernst := by
      rw [abs_of_pos (lt_of_lt_of_le hδ_low_pos hqK.2.1)]; exact hqK.2.2
    obtain ⟨hqΩ, hXX_pos, hDet_pos⟩ := hU_band q hq_W1 hq_abs
    let x := spacetimePoint4 0 q
    have hxΩ : x ∈ stationaryCylinder4 S.Ω₃ := hqΩ
    have hlor4 := S.horizon_data.vacuum.lorentzian x hxΩ
    have hX_pos : 0 < X₃ q := lt_of_lt_of_le hδ_low_pos hqK.2.1
    have hg00_pos : 0 < S.g x 0 0 := by
      have := hX_pos; dsimp only [X₃, X] at this; rwa [S.killingNorm_stationary_eq_g00] at this
    have hM_unit : IsUnit (S.g x).det := isUnit_iff_ne_zero.mpr hlor4.det_neg.ne
    have hsym_g : ∀ a b : Fin 4, S.g x a b = S.g x b a := fun a b => by
      have := congr_fun (congr_fun hlor4.isSymm b) a
      simpa only [Matrix.transpose_apply] using this
    have hsym_b : ∀ v w : Vec4, bilinForm4 (S.g x) v w = bilinForm4 (S.g x) w v :=
      fun v w => bilinForm4_symm_of_isSymm hlor4.isSymm v w
    let dX_v : Fin 4 → ℝ := fun μ => pderiv4 μ X x
    let dY_v : Fin 4 → ℝ := fun μ => pderiv4 μ Y x
    have hdX0 : dX_v 0 = 0 := S.pderiv4_zero_killingNorm_stationary hxΩ
    have hdY0 : dY_v 0 = 0 := by
      dsimp only [dY_v]; rw [hY_pd x hxΩ 0]; exact S.twistOneForm4_stationary_zero_comp hxΩ
    let vX : Vec4 := toLeg4.symm ((S.g x)⁻¹.mulVec dX_v)
    let vY : Vec4 := toLeg4.symm ((S.g x)⁻¹.mulVec dY_v)
    have hbil_grad : ∀ (ξ : Fin 4 → ℝ) (w : Vec4),
        bilinForm4 (S.g x) (toLeg4.symm ((S.g x)⁻¹.mulVec ξ)) w =
          ∑ μ : Fin 4, ξ μ * w μ := by
      intro ξ w
      have hmul : (S.g x).mulVec ((S.g x)⁻¹.mulVec ξ) = ξ := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_unit, Matrix.one_mulVec]
      unfold bilinForm4
      have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
          S.g x μ ν * (toLeg4.symm ((S.g x)⁻¹.mulVec ξ)) μ * w ν) =
          ∑ ν : Fin 4, ((S.g x).mulVec ((S.g x)⁻¹.mulVec ξ)) ν * w ν := by
        unfold Matrix.mulVec dotProduct
        simp only [toLeg4_symm_apply, Fin.sum_univ_four]
        rw [hsym_g 1 0, hsym_g 2 0, hsym_g 3 0, hsym_g 2 1, hsym_g 3 1, hsym_g 3 2]; ring
      rw [h1, hmul]
    let u₄ : Vec4 :=
      spacetimePoint4 (-(∑ i : Fin 3, S.g x 0 i.succ * u i) / S.g x 0 0) u
    have hsp_u₄ : spatialProj4 u₄ = u := spatialProj4_spacetimePoint4_e4 _ u
    have hu_ne : u ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu_sph
      exact zero_ne_one hu_sph
    have hu₄_orthT : bilinForm4 (S.g x) (stationaryVec4 x) u₄ = 0 := by
      have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 :=
        fun μ => basisVec4_coord_ite 0 μ
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      unfold bilinForm4
      simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      dsimp only [u₄]
      rw [spacetimePoint4_zero_coord_e4, ← h1, ← h2, ← h3,
        spacetimePoint4_succ_coord_e4, spacetimePoint4_succ_coord_e4, spacetimePoint4_succ_coord_e4]
      simp only [Fin.sum_univ_three, Fin.isValue]
      field_simp [hg00_pos.ne']; ring
    have hvX_orthT : bilinForm4 (S.g x) vX (stationaryVec4 x) = 0 := by
      rw [hbil_grad]; have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 :=
        fun μ => basisVec4_coord_ite 0 μ
      simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, hdX0]; ring
    have hvY_orthT : bilinForm4 (S.g x) vY (stationaryVec4 x) = 0 := by
      rw [hbil_grad]; have hb0 : ∀ μ : Fin 4, stationaryVec4 x μ = if μ = 0 then 1 else 0 :=
        fun μ => basisVec4_coord_ite 0 μ
      simp only [hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte, hdY0]; ring
    have hvX_u₄ : bilinForm4 (S.g x) vX u₄ = 0 := by
      rw [hbil_grad, Fin.sum_univ_four, hdX0, zero_mul, zero_add]
      have hcs : ∀ i : Fin 3, u₄ i.succ = u i := fun i => spacetimePoint4_succ_coord_e4 _ u i
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      rw [← h1, ← h2, ← h3, hcs, hcs, hcs]
      simpa only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3, mul_comm] using huX
    have hvY_u₄ : bilinForm4 (S.g x) vY u₄ = 0 := by
      rw [hbil_grad, Fin.sum_univ_four, hdY0, zero_mul, zero_add]
      have hcs : ∀ i : Fin 3, u₄ i.succ = u i := fun i => spacetimePoint4_succ_coord_e4 _ u i
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      rw [← h1, ← h2, ← h3, hcs, hcs, hcs]
      simpa only [Fin.sum_univ_three, Fin.isValue, h1, h2, h3, mul_comm] using huY
    have hsym_inv : ∀ a b : Fin 4, (S.g x)⁻¹ a b = (S.g x)⁻¹ b a := fun a b => by
      have hIs : (S.g x)⁻¹.IsSymm := by
        change (S.g x)⁻¹ᵀ = (S.g x)⁻¹; rw [Matrix.transpose_nonsing_inv, hlor4.isSymm]
      have := congr_fun (congr_fun hIs b) a; simpa only [Matrix.transpose_apply] using this
    have hvX_c : ∀ μ : Fin 4, vX μ = ∑ ν : Fin 4, (S.g x)⁻¹ μ ν * dX_v ν := fun _ => rfl
    have hvY_c : ∀ μ : Fin 4, vY μ = ∑ ν : Fin 4, (S.g x)⁻¹ μ ν * dY_v ν := fun _ => rfl
    have hvX_vX : bilinForm4 (S.g x) vX vX = gramXX q := by
      rw [hbil_grad]; simp_rw [hvX_c]
      dsimp only [gramXX, gradNormSq4, dX_v]; simp only [Fin.sum_univ_four]
      rw [hsym_inv 1 0, hsym_inv 2 0, hsym_inv 3 0, hsym_inv 2 1, hsym_inv 3 1, hsym_inv 3 2]; ring
    have hvY_vY : bilinForm4 (S.g x) vY vY = gramYY q := by
      rw [hbil_grad]; simp_rw [hvY_c]
      dsimp only [gramYY, gradNormSq4, dY_v]; simp only [Fin.sum_univ_four]
      rw [hsym_inv 1 0, hsym_inv 2 0, hsym_inv 3 0, hsym_inv 2 1, hsym_inv 3 1, hsym_inv 3 2]; ring
    have hvX_vY : bilinForm4 (S.g x) vX vY = gramXY q := by
      rw [hbil_grad]; simp_rw [hvY_c]
      dsimp only [gramXY, dX_v, dY_v]; simp only [Fin.sum_univ_four]
      rw [hsym_inv 1 0, hsym_inv 2 0, hsym_inv 3 0, hsym_inv 2 1, hsym_inv 3 1, hsym_inv 3 2]; ring
    have hpos_3 : ∀ a b c : ℝ,
        0 ≤ quadForm4 (S.g x) (a • vX + b • vY + c • stationaryVec4 x) ∧
        (quadForm4 (S.g x) (a • vX + b • vY + c • stationaryVec4 x) = 0 →
          a = 0 ∧ b = 0 ∧ c = 0) := by
      intro a b c
      have hq_val : quadForm4 (S.g x) (a • vX + b • vY + c • stationaryVec4 x) =
          (a * gramXX q + b * gramXY q) ^ 2 / gramXX q +
            (gramDet q / gramXX q) * b ^ 2 + c ^ 2 * X₃ q := by
        unfold quadForm4
        simp only [bilinForm4_add_left_qh, bilinForm4_add_right_qh,
          bilinForm4_smul_left_qh, bilinForm4_smul_right_qh,
          hvX_vX, hvY_vY, hvX_vY, hsym_b vY vX,
          hvX_orthT, hvY_orthT, hsym_b (stationaryVec4 x) vX, hsym_b (stationaryVec4 x) vY]
        change a * (a * gramXX q + b * gramXY q + c * 0) +
            b * (a * gramXY q + b * gramYY q + c * 0) +
            c * (a * 0 + b * 0 + c * X₃ q) = _
        dsimp only [gramDet]; field_simp [hXX_pos.ne']; ring
      rw [hq_val]
      have ht1 : 0 ≤ (a * gramXX q + b * gramXY q) ^ 2 / gramXX q :=
        div_nonneg (sq_nonneg _) hXX_pos.le
      have ht2 : 0 ≤ (gramDet q / gramXX q) * b ^ 2 :=
        mul_nonneg (div_nonneg hDet_pos.le hXX_pos.le) (sq_nonneg b)
      have ht3 : 0 ≤ c ^ 2 * X₃ q := mul_nonneg (sq_nonneg c) hX_pos.le
      refine ⟨by linarith, fun h0 => ?_⟩
      have hc2 : c ^ 2 * X₃ q = 0 := by linarith
      have hc0 : c = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hc2).resolve_right hX_pos.ne')
      have hb2 : (gramDet q / gramXX q) * b ^ 2 = 0 := by linarith
      have hb0 : b = 0 := sq_eq_zero_iff.mp
        ((mul_eq_zero.mp hb2).resolve_left (div_pos hDet_pos hXX_pos).ne')
      have ha2 : (a * gramXX q + b * gramXY q) ^ 2 / gramXX q = 0 := by linarith
      rw [hb0, zero_mul, add_zero, div_eq_zero_iff] at ha2
      have ha0 : a = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp
        (ha2.resolve_right hXX_pos.ne'))).resolve_right hXX_pos.ne'
      exact ⟨ha0, hb0, hc0⟩
    let col4 : Fin 4 → Vec4 := fun k =>
      if k = 0 then vX else if k = 1 then vY else if k = 2 then stationaryVec4 x else u₄
    have hcol4_val : col4 0 = vX ∧ col4 1 = vY ∧ col4 2 = stationaryVec4 x ∧ col4 3 = u₄ :=
      ⟨rfl, rfl, rfl, rfl⟩
    let B₄ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ k => col4 k μ
    have hB₄_unit : IsUnit B₄.det := by
      apply (Matrix.isUnit_iff_isUnit_det B₄).mp
      apply Matrix.linearIndependent_col_iff_isUnit.mp
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • vX + g 1 • vY + g 2 • stationaryVec4 x + g 3 • u₄ = 0 := by
        ext μ; have hμ := congr_fun hg μ
        rw [Fin.sum_univ_four] at hμ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero] at hμ ⊢
        have hc0 : B₄.col 0 μ = vX μ := rfl
        have hc1 : B₄.col 1 μ = vY μ := rfl
        have hc2 : B₄.col 2 μ = stationaryVec4 x μ := rfl
        have hc3 : B₄.col 3 μ = u₄ μ := rfl
        rw [hc0, hc1, hc2, hc3] at hμ
        linarith only [hμ]
      let w₃ := g 0 • vX + g 1 • vY + g 2 • stationaryVec4 x
      have hw₃_u₄ : bilinForm4 (S.g x) w₃ u₄ = 0 := by
        dsimp only [w₃]
        rw [bilinForm4_add_left_qh, bilinForm4_add_left_qh,
          bilinForm4_smul_left_qh, bilinForm4_smul_left_qh, bilinForm4_smul_left_qh,
          hvX_u₄, hvY_u₄, hu₄_orthT, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
      have hq3 : quadForm4 (S.g x) w₃ = 0 := by
        have hb0 : bilinForm4 (S.g x) w₃ (w₃ + g 3 • u₄) = 0 := by
          change bilinForm4 (S.g x) w₃ (g 0 • vX + g 1 • vY + g 2 • stationaryVec4 x + g 3 • u₄) = 0
          rw [hsum]; unfold bilinForm4
          simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        rw [bilinForm4_add_right_qh, bilinForm4_smul_right_qh, hw₃_u₄, mul_zero, add_zero] at hb0
        exact hb0
      obtain ⟨h0, h1, h2⟩ := (hpos_3 (g 0) (g 1) (g 2)).2 hq3
      have hg3_u : g 3 • u₄ = 0 := by
        rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add] at hsum
        exact hsum
      have h3 : g 3 = 0 := (smul_eq_zero.mp hg3_u).resolve_right
        (fun hu0 => hu_ne (by rw [← hsp_u₄, hu0]; rfl))
      intro k; fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    obtain ⟨t₄_leg, ht₄_norm_leg, _⟩ := (toLeg_isLorentzianMatrix4 hlor4).timelike_split
    let t₄ : Vec4 := toLeg4.symm t₄_leg
    have ht₄_norm : quadForm4 (S.g x) t₄ = -1 := by
      rw [← leg_quadForm4_eq, toLeg4.apply_symm_apply]; exact ht₄_norm_leg
    let c_fn : Fin 4 → ℝ := B₄⁻¹.mulVec (toLeg4 t₄)
    let w₃ := c_fn 0 • vX + c_fn 1 • vY + c_fn 2 • stationaryVec4 x
    have ht₄_eq : t₄ = w₃ + c_fn 3 • u₄ := by
      have hBB : B₄.mulVec c_fn = toLeg4 t₄ := by
        dsimp only [c_fn]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B₄ hB₄_unit,
          Matrix.one_mulVec]
      ext μ; have hμ := congr_fun hBB.symm μ
      change t₄ μ = ∑ k : Fin 4, col4 k μ * c_fn k at hμ
      rw [Fin.sum_univ_four, hcol4_val.1, hcol4_val.2.1, hcol4_val.2.2.1, hcol4_val.2.2.2] at hμ
      simp only [w₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith only [hμ]
    have hw₃_u₄ : bilinForm4 (S.g x) w₃ u₄ = 0 := by
      dsimp only [w₃]
      rw [bilinForm4_add_left_qh, bilinForm4_add_left_qh,
        bilinForm4_smul_left_qh, bilinForm4_smul_left_qh, bilinForm4_smul_left_qh,
        hvX_u₄, hvY_u₄, hu₄_orthT, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    have ht₄_q_split : quadForm4 (S.g x) t₄ =
        quadForm4 (S.g x) w₃ + (c_fn 3) ^ 2 * quadForm4 (S.g x) u₄ := by
      rw [ht₄_eq]
      calc quadForm4 (S.g x) (w₃ + c_fn 3 • u₄)
          = bilinForm4 (S.g x) w₃ (w₃ + c_fn 3 • u₄) +
              bilinForm4 (S.g x) (c_fn 3 • u₄) (w₃ + c_fn 3 • u₄) :=
            bilinForm4_add_left_qh (S.g x) w₃ (c_fn 3 • u₄) (w₃ + c_fn 3 • u₄)
        _ = (bilinForm4 (S.g x) w₃ w₃ + bilinForm4 (S.g x) w₃ (c_fn 3 • u₄)) +
              (bilinForm4 (S.g x) (c_fn 3 • u₄) w₃ +
                bilinForm4 (S.g x) (c_fn 3 • u₄) (c_fn 3 • u₄)) := by
            rw [bilinForm4_add_right_qh (S.g x) w₃ w₃ (c_fn 3 • u₄),
              bilinForm4_add_right_qh (S.g x) (c_fn 3 • u₄) w₃ (c_fn 3 • u₄)]
        _ = quadForm4 (S.g x) w₃ + (c_fn 3) ^ 2 * quadForm4 (S.g x) u₄ := by
            rw [bilinForm4_smul_right_qh, bilinForm4_smul_left_qh,
              bilinForm4_smul_right_qh, bilinForm4_smul_left_qh, hsym_b u₄ w₃, hw₃_u₄]
            unfold quadForm4; ring
    have hu₄_neg : quadForm4 (S.g x) u₄ < 0 := by
      by_contra hnn; push Not at hnn
      have h1 := (hpos_3 (c_fn 0) (c_fn 1) (c_fn 2)).1
      have h2 := mul_nonneg (sq_nonneg (c_fn 3)) hnn
      linarith only [ht₄_norm, ht₄_q_split, h1, h2]
    unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
    have hp := quotientMetric3_pullback_eq_pes S hqΩ u₄ u₄
    rw [hsp_u₄, hu₄_orthT, mul_zero, sub_zero] at hp
    rw [hp, neg_pos]; exact mul_neg_of_pos_of_neg hX_pos hu₄_neg
  -- Build a common helper extracting `(q', u') ∈ B_ker` with `v_min ≤ ‖spatialProj4 (Z(0, q'))‖`
  have hex_B : ∀ {W : Set Vec3} (hWo : IsOpen W) (hWQ : W ⊆ S.Q)
      {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
      (hFl : IsStationaryEffectivePeriodicFlow4 Z Φ S.g (stationaryCylinder4 W))
      (hZtw : ∀ x ∈ stationaryCylinder4 W,
        ∑ σ : Fin 4, Z x σ * twistOneForm4 S.g stationaryVec4 x σ = 0)
      (hOrb : ∀ q ∈ W, 0 ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q) →
        0 < orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q))
      (hInv : ∀ θ : ℝ, ∀ q ∈ W ∩ W_inv,
        spatialProj4 (Φ θ (spacetimePoint4 0 q)) ∈ W_inv)
      {q₀ : Vec3} (hq₀ : q₀ ∈ W \ W_inv)
      (hlo : δ_low ≤ killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀))
      (hhi : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q₀) ≤ δ_ernst),
      ∃ (q' : Vec3) (u' : Vec3),
        q' ∈ W ∧ (q', u') ∈ B_ker ∧
        orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q') =
          orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q₀) ∧
        v_min ≤ ‖spatialProj4 (Z (spacetimePoint4 0 q'))‖ ∧
        spatialProj4 (Z (spacetimePoint4 0 q')) =
          ‖spatialProj4 (Z (spacetimePoint4 0 q'))‖ • u' := by
    intro W hWo hWQ Z Φ hFl hZtw hOrb hInv q₀ hq₀ hlo hhi
    have hq₀_K : q₀ ∈ K_ernst := ⟨⟨hWQ hq₀.1, hq₀.2⟩, hlo, hhi⟩
    obtain ⟨p_cov, hp_F, hq₀_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hq₀_K)
    obtain ⟨θ_m, _, hnorm_gt⟩ := hr_fn_bound p_cov hWo hWQ hFl ⟨hq₀.1, hq₀_ball⟩
      (hOrb q₀ hq₀.1 (le_trans hδ_low_pos.le hlo))
    let q' : Vec3 := spatialProj4 (Φ θ_m (spacetimePoint4 0 q₀))
    have hx₀_W : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 0 q₀) ∈ W
      rw [spatialProj4_spacetimePoint4_e4]; exact hq₀.1
    obtain ⟨hq'_W, _, hX_eq, hOrb_eq⟩ :=
      S.orbitArea_and_killingNorm_along_stationaryPeriodicFlow hWo hWQ hFl hx₀_W θ_m
    have hx'_W : spacetimePoint4 0 q' ∈ stationaryCylinder4 W := by
      change spatialProj4 (spacetimePoint4 0 q') ∈ W
      rw [spatialProj4_spacetimePoint4_e4]; exact hq'_W
    have hx'Ω : spacetimePoint4 0 q' ∈ stationaryCylinder4 S.Ω₃ :=
      S.Q_sub_Ω₃ (hWQ hx'_W)
    have hq'_not_inv : q' ∉ W_inv := fun hinv => by
      have hback : spatialProj4 (Φ (-θ_m) (spacetimePoint4 0 q')) ∈ W_inv :=
        hInv (-θ_m) q' ⟨hq'_W, hinv⟩
      have hΦ_sp : Φ (-θ_m) (spacetimePoint4 0 q') =
          stationaryFlow4 (-(Φ θ_m (spacetimePoint4 0 q₀)) 0) (spacetimePoint4 0 q₀) := by
        have h1 : Φ θ_m (spacetimePoint4 0 q₀) =
            stationaryFlow4 ((Φ θ_m (spacetimePoint4 0 q₀)) 0) (spacetimePoint4 0 q') := by
          conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 (Φ θ_m (spacetimePoint4 0 q₀))]
          rw [stationaryFlow4_spacetimePoint4_e4, zero_add]
        have h2 := hFl.flow_add (-θ_m) θ_m (spacetimePoint4 0 q₀) hx₀_W
        rw [neg_add_cancel, hFl.flow_zero _ hx₀_W, h1,
          hFl.flow_stationary (-θ_m) _ _ hx'_W] at h2
        have h3 := congr_arg (stationaryFlow4 (-(Φ θ_m (spacetimePoint4 0 q₀)) 0)) h2.symm
        have hst_cancel : ∀ s : ℝ, ∀ y : Vec4,
            stationaryFlow4 (-s) (stationaryFlow4 s y) = y := by
          intro s y; conv_lhs => rw [← spacetimePoint4_spatialProj4_e4 y]
          rw [stationaryFlow4_spacetimePoint4_e4, stationaryFlow4_spacetimePoint4_e4,
            add_neg_cancel_right, spacetimePoint4_spatialProj4_e4]
        rwa [hst_cancel] at h3
      rw [hΦ_sp, stationaryFlow4_spacetimePoint4_e4, spatialProj4_spacetimePoint4_e4] at hback
      exact hq₀.2 hback
    have hq'_K : q' ∈ K_ernst := ⟨⟨hWQ hq'_W, hq'_not_inv⟩,
      by dsimp only [X₃, X]; rw [hX_eq]; exact hlo,
      by dsimp only [X₃, X]; rw [hX_eq]; exact hhi⟩
    let v_sp := spatialProj4 (Z (spacetimePoint4 0 q'))
    have hv_ge : v_min ≤ ‖v_sp‖ := by
      have h1 : F_cov.inf' hF_ne (fun p => r_fn p) ≤ r_fn p_cov := Finset.inf'_le _ hp_F
      have h2 : v_min ≤ r_fn p_cov / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h1 (mul_pos two_pos Real.pi_pos).le
      exact le_of_lt (lt_of_le_of_lt h2 hnorm_gt)
    have hv_pos : 0 < ‖v_sp‖ := lt_of_lt_of_le hv_min_pos hv_ge
    let u' : Vec3 := ‖v_sp‖⁻¹ • v_sp
    have hu'_sph : u' ∈ Metric.sphere (0 : Vec3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
    have hZ_X0 : ∑ i : Fin 3, u' i * pderiv4 i.succ X (spacetimePoint4 0 q') = 0 := by
      have hlie := hFl.killing_Z (spacetimePoint4 0 q') hx'_W 0 0
      unfold lieDerivMetric4 at hlie
      have hpg0 : pderiv4 0 X (spacetimePoint4 0 q') = 0 :=
        S.pderiv4_zero_killingNorm_stationary hx'Ω
      have hpZ0 : ∀ σ : Fin 4, pderiv4 0 (fun w => Z w σ) (spacetimePoint4 0 q') = 0 := by
        intro σ
        have hc := congr_arg (fun w : Vec4 => w σ)
          (hFl.commutes_stationary (spacetimePoint4 0 q') hx'_W)
        unfold lieBracket4 stationaryVec4 at hc
        have hb0 : ∀ μ : Fin 4, (basisVec4 0 : Vec4) μ = if μ = 0 then 1 else 0 :=
          fun μ => basisVec4_coord_ite 0 μ
        have hpc : ∀ (μ : Fin 4) (c : ℝ),
            pderiv4 μ (fun _ : Vec4 => c) (spacetimePoint4 0 q') = 0 := fun μ c => by
          unfold pderiv4; rw [(hasFDerivAt_const _ _).fderiv]; rfl
        change (∑ μ : Fin 4, ((basisVec4 0 : Vec4) μ *
            pderiv4 μ (fun z => Z z σ) (spacetimePoint4 0 q') -
            Z (spacetimePoint4 0 q') μ *
            pderiv4 μ (fun _ : Vec4 => (basisVec4 0 : Vec4) σ) (spacetimePoint4 0 q'))) = 0 at hc
        simp only [hpc, hb0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc
        linarith only [hc]
      have hfnX : X = fun z => S.g z 0 0 := funext S.killingNorm_stationary_eq_g00
      simp only [Fin.sum_univ_four, hpZ0, mul_zero, add_zero, ← hfnX, hpg0, zero_add] at hlie
      dsimp only [u', v_sp]
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      simp only [Fin.sum_univ_three, Fin.isValue, PiLp.smul_apply, smul_eq_mul, h1, h2, h3]
      change ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 1 * pderiv4 1 X (spacetimePoint4 0 q') +
        ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 2 * pderiv4 2 X (spacetimePoint4 0 q') +
        ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 3 * pderiv4 3 X (spacetimePoint4 0 q') = 0
      linear_combination ‖v_sp‖⁻¹ * hlie
    have hZ_Y0 : ∑ i : Fin 3, u' i * pderiv4 i.succ Y (spacetimePoint4 0 q') = 0 := by
      have htw := hZtw (spacetimePoint4 0 q') hx'_W
      simp_rw [← hY_pd _ hx'Ω] at htw
      have hdY0 : pderiv4 0 Y (spacetimePoint4 0 q') = 0 := by
        rw [hY_pd _ hx'Ω 0]; exact S.twistOneForm4_stationary_zero_comp hx'Ω
      rw [Fin.sum_univ_four, hdY0, mul_zero, zero_add] at htw
      dsimp only [u', v_sp]
      have h1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
      have h2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
      have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
      simp only [Fin.sum_univ_three, Fin.isValue, PiLp.smul_apply, smul_eq_mul, h1, h2, h3]
      change ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 1 * pderiv4 1 Y (spacetimePoint4 0 q') +
        ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 2 * pderiv4 2 Y (spacetimePoint4 0 q') +
        ‖v_sp‖⁻¹ * Z (spacetimePoint4 0 q') 3 * pderiv4 3 Y (spacetimePoint4 0 q') = 0
      linear_combination ‖v_sp‖⁻¹ * htw
    refine ⟨q', u', hq'_W, ⟨hq'_K, hu'_sph, hZ_X0, hZ_Y0⟩, hOrb_eq, hv_ge, ?_⟩
    dsimp only [u', v_sp]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  rcases Set.eq_empty_or_nonempty B_ker with hB_emp | hB_ne
  · refine ⟨1, zero_lt_one,
      fun {W} hWo hWQ {Z} {Φ} hFl hZtw hOrb hInv q₀ hq₀ hlo hhi => ?_⟩
    obtain ⟨q', u', _, hmem_B, _, _, _⟩ :=
      hex_B hWo hWQ hFl hZtw hOrb hInv hq₀ hlo hhi
    rw [hB_emp] at hmem_B; exact False.elim hmem_B
  · let f_q3 : Vec3 × Vec3 → ℝ := fun z =>
      -TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        (quotientMetric3_pes S (toLeg3 z.1)) (toLeg3 z.2)
    have hq3_cont : ContinuousOn f_q3 B_ker := by
      dsimp only [f_q3]
      unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
        TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
      refine ContinuousOn.neg (continuousOn_finsetSum _ fun i _ =>
        continuousOn_finsetSum _ fun j _ => ?_)
      have hq_c : ContinuousOn (fun z : Vec3 × Vec3 => quotientMetric3_pes S (toLeg3 z.1) i j) B_ker :=
        (contDiffOn_quotientMetric3_pes S i j).continuousOn.comp
          (toLeg3.continuous.comp continuous_fst).continuousOn
          fun z hz => ⟨z.1, S.Q_sub_Ω₃ hz.1.1.1, rfl⟩
      have hui : Continuous (fun z : Vec3 × Vec3 => toLeg3 z.2 i) :=
        (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
          (toLeg3.continuous.comp continuous_snd)
      have huj : Continuous (fun z : Vec3 × Vec3 => toLeg3 z.2 j) :=
        (ContinuousLinearMap.proj (R := ℝ) j).continuous.comp
          (toLeg3.continuous.comp continuous_snd)
      exact (hui.continuousOn.mul hq_c).mul huj.continuousOn
    obtain ⟨z_min, hz_min, hmin_B⟩ := hB_ker_cpt.exists_isMinOn hB_ne hq3_cont
    let c_orb : ℝ := f_q3 z_min
    have hc_orb_pos : 0 < c_orb := hquad_pos_on_B z_min hz_min
    refine ⟨v_min ^ 2 * c_orb, mul_pos (sq_pos_of_pos hv_min_pos) hc_orb_pos,
      fun {W} hWo hWQ {Z} {Φ} hFl hZtw hOrb hInv q₀ hq₀ hlo hhi => ?_⟩
    obtain ⟨q', u', hq'_W, hmem_B, hOrb_eq, hv_ge, hsp_eq⟩ :=
      hex_B hWo hWQ hFl hZtw hOrb hInv hq₀ hlo hhi
    let v_sp := spatialProj4 (Z (spacetimePoint4 0 q'))
    have hq3_ge : c_orb ≤ f_q3 (q', u') := isMinOn_iff.mp hmin_B (q', u') hmem_B
    have hOrb_q' : orbitAreaInvariant4 stationaryVec4 Z S.g (spacetimePoint4 0 q') =
        ‖v_sp‖ ^ 2 * f_q3 (q', u') := by
      have hqZ := quadForm3_quotientMetric3_Z_pes S (S.Q_sub_Ω₃ (hWQ hq'_W)) Z
      have hscale :
          TruthMines.DegenerateErgoregionKillingExtension.quadForm3
            (quotientMetric3_pes S (toLeg3 q')) (toLeg3 v_sp) =
          ‖v_sp‖ ^ 2 *
            TruthMines.DegenerateErgoregionKillingExtension.quadForm3
              (quotientMetric3_pes S (toLeg3 q')) (toLeg3 u') := by
        conv_lhs => dsimp only [v_sp]; rw [hsp_eq, map_smul]
        unfold TruthMines.DegenerateErgoregionKillingExtension.quadForm3
          TruthMines.DegenerateErgoregionKillingExtension.bilinForm3
        simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      dsimp only [v_sp, f_q3] at hscale ⊢
      linarith only [hqZ, hscale]
    rw [← hOrb_eq, hOrb_q']
    have hv_sq : v_min ^ 2 ≤ ‖v_sp‖ ^ 2 := sq_le_sq' (by linarith [hv_min_pos, hv_ge]) hv_ge
    exact mul_le_mul hv_sq hq3_ge hc_orb_pos.le (sq_nonneg _)

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension


