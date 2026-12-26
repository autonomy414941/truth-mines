module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNullConvexity
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionOpticalBounds4
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonSurface4

/-!
# Adapted flat-fiber charts and the normal geodesic dichotomy at the ergosurface
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.DegenerateErgoregionKillingExtension

open RotatingDegenerateVacuumExterior4

/-- Outcome of global smooth (`C^∞`) rotational Killing continuation across the closed ergoregion
`{x ∈ E | g_x(T, T) ≥ 0}` of `S : RotatingDegenerateVacuumExterior4`. -/
structure GlobalErgoregionKillingExtension4 (S : RotatingDegenerateVacuumExterior4) where
  W_col' : Set Vec3
  W_ext : Set Vec3
  Z : VecField4
  Φ : ℝ → Vec4 → Vec4
  W_col'_open : IsOpen W_col'
  W_col'_sub : W_col' ⊆ S.W_col
  horizon_sub_W_col' : S.horizonSection3 ⊆ W_col'
  W_ext_open : IsOpen W_ext
  W_ext_connected : IsConnected W_ext
  W_ext_sub_Q : W_ext ⊆ S.Q
  collar_sub_ext : W_col' ∩ S.Q ⊆ W_ext
  closed_ergoregion_sub_ext :
    S.closedErgoregion ⊆ stationaryCylinder4 W_ext
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_ext)
  agrees_on_collar :
    ∀ x ∈ stationaryCylinder4 (W_col' ∩ S.Q), Z x = S.Z_col x
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z S.g (stationaryCylinder4 W_ext)
  spacelike_and_orbit_area_pos_on_open_ergoregion :
    ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g x ∧
      Z x ≠ 0
  everywhere_locally_timelike_killing :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0

/-! ### 1. Flat-fiber `(g(T, T), ψ)` chart and ergosurface reflection (Radu §5.1, Lemma 5.1) -/

/-- In a `4D` Lorentzian inner product space `(ℝ⁴, M)`, if `T₀ ≠ 0` is `M`-null and `v₁, v₂` are
two mutually `M`-orthogonal strictly spacelike vectors (`0 < quadForm4 M v_i`) both `M`-orthogonal
to `T₀`, then any vector `u` that is `M`-orthogonal to `T₀`, `v₁`, and `v₂` is a scalar multiple
of `T₀`. -/
lemma null_orth_spacelike_pair_orth_collinear4
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    {T₀ v₁ v₂ u : Vec4}
    (hT_ne : T₀ ≠ 0) (hT_null : quadForm4 M T₀ = 0)
    (hv₁_pos : 0 < quadForm4 M v₁) (hv₂_pos : 0 < quadForm4 M v₂)
    (hv12 : bilinForm4 M v₁ v₂ = 0)
    (hTv₁ : bilinForm4 M T₀ v₁ = 0) (hTv₂ : bilinForm4 M T₀ v₂ = 0)
    (hTu : bilinForm4 M T₀ u = 0)
    (huv₁ : bilinForm4 M u v₁ = 0) (huv₂ : bilinForm4 M u v₂ = 0) :
    ∃ c : ℝ, u = c • T₀ := by
  obtain ⟨_, hcol⟩ := lorentzian_null_orth_nonneg_iff_collinear hM hT_ne hT_null hTu
  refine hcol.mp ?_
  by_contra hqu_ne
  have hqu_pos : 0 < quadForm4 M u :=
    lt_of_le_of_ne (lorentzian_null_orth_nonneg_iff_collinear hM hT_ne hT_null hTu).1
      (Ne.symm hqu_ne)
  -- `B` with columns `(T₀, v₁, v₂, u)` is invertible, yet `M.mulVec T₀` is orthogonal to all 4 columns
  let colVec : Fin 4 → Vec4 := ![T₀, v₁, v₂, u]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ j => colVec j μ
  have hB_ker : ∀ c : Vec4, B.mulVec c = 0 → c = 0 := by
    intro c hc
    have hsum0 : c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • u = 0 := by
      ext μ
      have hμ := congr_fun hc μ
      simp only [B, colVec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hμ
      change T₀ μ * c 0 + v₁ μ * c 1 + v₂ μ * c 2 + u μ * c 3 = 0 at hμ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith only [hμ]
    have hbil_zero : ∀ w : Vec4,
        c 0 * bilinForm4 M T₀ w + c 1 * bilinForm4 M v₁ w +
        c 2 * bilinForm4 M v₂ w + c 3 * bilinForm4 M u w = 0 := by
      intro w
      have h0 : bilinForm4 M (c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • u) w = 0 := by
        rw [hsum0]; unfold bilinForm4; simp
      rw [bilinForm4_add_left, bilinForm4_add_left, bilinForm4_add_left,
          bilinForm4_smul_left, bilinForm4_smul_left,
          bilinForm4_smul_left, bilinForm4_smul_left] at h0
      exact h0
    have hc1 : c 1 = 0 := by
      have h1 := hbil_zero v₁
      rw [hTv₁, bilinForm4_symm hM.symm v₂ v₁, hv12, huv₁] at h1
      change c 0 * 0 + c 1 * quadForm4 M v₁ + c 2 * 0 + c 3 * 0 = 0 at h1
      have hne : quadForm4 M v₁ ≠ 0 := ne_of_gt hv₁_pos
      exact (mul_eq_zero.mp (by linarith only [h1])).resolve_right hne
    have hc2 : c 2 = 0 := by
      have h2 := hbil_zero v₂
      rw [hTv₂, hv12, huv₂] at h2
      change c 0 * 0 + c 1 * 0 + c 2 * quadForm4 M v₂ + c 3 * 0 = 0 at h2
      have hne : quadForm4 M v₂ ≠ 0 := ne_of_gt hv₂_pos
      exact (mul_eq_zero.mp (by linarith only [h2])).resolve_right hne
    have hc3 : c 3 = 0 := by
      have h3 := hbil_zero u
      rw [hTu, bilinForm4_symm hM.symm v₁ u, huv₁, bilinForm4_symm hM.symm v₂ u, huv₂] at h3
      change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * quadForm4 M u = 0 at h3
      have hne : quadForm4 M u ≠ 0 := ne_of_gt hqu_pos
      exact (mul_eq_zero.mp (by linarith only [h3])).resolve_right hne
    have hc0 : c 0 = 0 := by
      rw [hc1, hc2, hc3, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hsum0
      exact (smul_eq_zero.mp hsum0).resolve_right hT_ne
    ext j; fin_cases j <;> assumption
  have huB : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc_ne (hB_ker c hmul)
  have hBT_MT : B.transpose.mulVec (M.mulVec T₀) = 0 := by
    ext j
    have hbil : (B.transpose.mulVec (M.mulVec T₀)) j = bilinForm4 M T₀ (colVec j) := by
      unfold bilinForm4
      simp only [B, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hsym : M α β = M β α := by
        have := congr_fun (congr_fun hM.symm β) α
        simpa [Matrix.transpose_apply] using this
      rw [hsym]; ring
    rw [hbil]
    fin_cases j
    · exact hT_null
    · exact hTv₁
    · exact hTv₂
    · exact hTu
  have huBT : IsUnit B.transpose.det := by rwa [Matrix.det_transpose]
  have hMT0 : M.mulVec T₀ = 0 := by
    have h := congr_arg B.transpose⁻¹.mulVec hBT_MT
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huBT, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
    exact h
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hT0 : T₀ = 0 := by
    have h := congr_arg M⁻¹.mulVec hMT0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huM, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h
    exact h
  exact hT_ne hT0

/-- **Radu `(5.6)`**: at any ergosurface contact point `p₀ = γ_ext s₀ ∈ S.ergosurface` of a
Euclidean-arclength `T`-orthogonal null geodesic `(γ_ext, v_ext)` on `Ioo a (s₀ + ε)` (`a < s₀`,
`0 < ε`), `v_ext s₀ = lam₀ • stationaryVec4 p₀` with `lam₀ ^ 2 = 1` (`lam₀ ≠ 0`), and there exists
`δ_pos ∈ Ioo 0 (min ε (s₀ - a))` such that `0 < killingNorm4 stationaryVec4 S.g (γ_ext s)` for
all `s ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos)` with `s ≠ s₀`. -/
lemma ergosurface_geod_collinear_and_strict_pos_near
    (S : RotatingDegenerateVacuumExterior4)
    {a s₀ ε : ℝ} (has₀ : a < s₀) (hε_pos : 0 < ε)
    {γ_ext v_ext : ℝ → Vec4}
    (hext_Q : ∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q)
    (hext_γ_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s)
    (hext_v_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s)
    (hext_constr : ∀ s ∈ Ioo a (s₀ + ε),
      euclidSq4 (v_ext s) = 1 ∧
      quadForm4 (S.g (γ_ext s)) (v_ext s) = 0 ∧
      bilinForm4 (S.g (γ_ext s)) (stationaryVec4 (γ_ext s)) (v_ext s) = 0)
    (hp₀_null : killingNorm4 stationaryVec4 S.g (γ_ext s₀) = 0) :
    ∃ (lam₀ δ_pos : ℝ),
      lam₀ ^ 2 = 1 ∧ lam₀ ≠ 0 ∧
      v_ext s₀ = lam₀ • stationaryVec4 (γ_ext s₀) ∧
      0 < δ_pos ∧ δ_pos < ε ∧ a < s₀ - δ_pos ∧
      ∀ s ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos), s ≠ s₀ →
        0 < killingNorm4 stationaryVec4 S.g (γ_ext s) := by
  have hs₀_Ioo : s₀ ∈ Ioo a (s₀ + ε) := ⟨has₀, lt_add_of_pos_right s₀ hε_pos⟩
  let p₀ : Vec4 := γ_ext s₀
  let v₀ : Vec4 := v_ext s₀
  have hp₀_Q : p₀ ∈ stationaryCylinder4 S.Q := hext_Q s₀ hs₀_Ioo
  have hp₀_Ω : p₀ ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ hp₀_Q
  have hp₀_ergo : p₀ ∈ S.ergosurface := ⟨hp₀_Q, hp₀_null⟩
  obtain ⟨hv₀_unit, hv₀_null, hv₀_orth⟩ := hext_constr s₀ hs₀_Ioo
  have hlor₀ : IsLorentzianMatrix4 (S.g p₀) := S.vacuum.lorentzian p₀ hp₀_Ω
  have hT_ne : stationaryVec4 p₀ ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num [stationaryVec4, basisVec4] at this
  obtain ⟨lam₀, hlam₀_eq⟩ :=
    (lorentzian_null_orth_nonneg_iff_collinear hlor₀ hT_ne hp₀_null hv₀_orth).2.mp hv₀_null
  have hlam₀_sq : lam₀ ^ 2 = 1 := by
    have hu := hv₀_unit
    rw [hlam₀_eq] at hu
    have hT0 : stationaryVec4 p₀ 0 = 1 := rfl
    have hT1 : stationaryVec4 p₀ 1 = 0 := rfl
    have hT2 : stationaryVec4 p₀ 2 = 0 := rfl
    have hT3 : stationaryVec4 p₀ 3 = 0 := rfl
    unfold euclidSq4 euclidSqFin at hu
    simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hT0, hT1, hT2, hT3] at hu
    linarith only [hu]
  have hlam₀_ne : lam₀ ≠ 0 := by intro h; rw [h] at hlam₀_sq; norm_num at hlam₀_sq
  -- Second derivative of `φ(s) = g(T, T)(γ_ext s)` at `s₀` is strictly positive
  let f : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 S.Ω₃) := by
    have hfn : f = fun x => S.g x 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.vacuum.smooth 0 0
  have hpf_cd : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 ν f) (stationaryCylinder4 S.Ω₃) :=
    fun ν => contDiffOn_pderiv4_top ν hUΩ_open hf_cd
  have hppf_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (pderiv4 ν f)) (stationaryCylinder4 S.Ω₃) :=
    fun μ ν => contDiffOn_pderiv4_top μ hUΩ_open (hpf_cd ν)
  let φ : ℝ → ℝ := fun s => f (γ_ext s)
  let dφ : ℝ → ℝ := fun s => dirDeriv4 f (γ_ext s) (v_ext s)
  let ddφ : ℝ → ℝ := fun s =>
    (∑ μ : Fin 4, ∑ ν : Fin 4, pderiv4 μ (pderiv4 ν f) (γ_ext s) * v_ext s μ * v_ext s ν) +
    (∑ σ : Fin 4, euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) σ * pderiv4 σ f (γ_ext s))
  have hγ_Ω : ∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Ω₃ :=
    fun s hs => S.Q_sub_Ω₃ (hext_Q s hs)
  have hφ_hd : ∀ s ∈ Ioo a (s₀ + ε), HasDerivAt φ (dφ s) s := by
    intro s hs
    have hfd : DifferentiableAt ℝ f (γ_ext s) :=
      ((hf_cd.contDiffAt (hUΩ_open.mem_nhds (hγ_Ω s hs))).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hfd (hext_γ_hd s hs)
  have hdφ_hd : ∀ s ∈ Ioo a (s₀ + ε), HasDerivAt dφ (ddφ s) s := by
    intro s hs
    dsimp only [dφ, dirDeriv4]
    have hsum : HasDerivAt (fun r => ∑ ν : Fin 4, v_ext r ν * pderiv4 ν f (γ_ext r))
        (∑ ν : Fin 4,
          (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) ν * pderiv4 ν f (γ_ext s) +
           v_ext s ν * dirDeriv4 (pderiv4 ν f) (γ_ext s) (v_ext s))) s := by
      refine HasDerivAt.fun_sum fun ν _ => ?_
      have hp_d : DifferentiableAt ℝ (pderiv4 ν f) (γ_ext s) :=
        (((hpf_cd ν).contDiffAt (hUΩ_open.mem_nhds (hγ_Ω s hs))).of_le
          (by simp)).differentiableAt one_ne_zero
      exact (hext_v_hd s hs ν).fun_mul
        (hasDerivAt_comp_vec4 hp_d (hext_γ_hd s hs))
    refine hsum.congr_deriv ?_
    dsimp only [ddφ, dirDeriv4]
    simp only [Fin.sum_univ_four]; ring
  have hdφ_s₀ : dφ s₀ = 0 := by
    dsimp only [dφ]
    rw [hlam₀_eq]
    have hT0 : stationaryVec4 p₀ 0 = 1 := rfl
    have hT1 : stationaryVec4 p₀ 1 = 0 := rfl
    have hT2 : stationaryVec4 p₀ 2 = 0 := rfl
    have hT3 : stationaryVec4 p₀ 3 = 0 := rfl
    have hp0 : pderiv4 0 f (γ_ext s₀) = 0 := S.pderiv4_zero_killingNorm_stationary hp₀_Ω
    unfold dirDeriv4
    simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, hT0, hT1, hT2, hT3, hp0]
    ring
  have hddφ_pos : 0 < ddφ s₀ := by
    have hconv := S.neg_killingNorm_strict_T_null_convex_on_ergosurface hp₀_ergo
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hu : euclidSq4 v₀ = 1 := hv₀_unit
      rw [h0] at hu; unfold euclidSq4 euclidSqFin at hu; simp at hu
    have hdir_neg : dirDeriv4 (fun y => -f y) p₀ v₀ = 0 := by
      unfold dirDeriv4
      simp_rw [pderiv4_neg]
      have : (∑ μ : Fin 4, v₀ μ * -pderiv4 μ f p₀) = -dφ s₀ := by
        dsimp only [dφ, v₀, p₀]; unfold dirDeriv4; simp only [Fin.sum_univ_four]; ring
      rw [this, hdφ_s₀, neg_zero]
    have hhess_neg : covHessian4 S.g (fun y => -f y) p₀ v₀ v₀ < 0 :=
      hconv.2.2 v₀ hv₀_ne hdir_neg hv₀_null hv₀_orth
    have hppf_neg : ∀ μ ν : Fin 4,
        pderiv4 μ (pderiv4 ν (fun y => -f y)) p₀ = -pderiv4 μ (pderiv4 ν f) p₀ := by
      intro μ ν
      have hev : pderiv4 ν (fun y => -f y) =ᶠ[𝓝 p₀] fun y => -pderiv4 ν f y :=
        Filter.Eventually.of_forall fun y => pderiv4_neg ν
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_neg μ]
    have hddφ_eq : ddφ s₀ = -covHessian4 S.g (fun y => -f y) p₀ v₀ v₀ := by
      change (∑ μ : Fin 4, ∑ ν : Fin 4, pderiv4 μ (pderiv4 ν f) p₀ * v₀ μ * v₀ ν) +
        (∑ σ : Fin 4, euclidGeodAccelVec4 S.g p₀ v₀ σ * pderiv4 σ f p₀) = _
      unfold euclidGeodAccelVec4 covHessian4
      simp_rw [hppf_neg, pderiv4_neg]
      have hdir0 : (∑ σ : Fin 4, v₀ σ * pderiv4 σ f p₀) = 0 := hdφ_s₀
      have hsplit :
          (∑ σ : Fin 4,
            (euclidGeodScale4 S.g p₀ v₀ * v₀ σ -
              ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 S.g p₀ σ μ ν * v₀ μ * v₀ ν) *
            pderiv4 σ f p₀) =
          euclidGeodScale4 S.g p₀ v₀ * (∑ σ : Fin 4, v₀ σ * pderiv4 σ f p₀) -
          ∑ σ : Fin 4, (∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g p₀ σ μ ν * v₀ μ * v₀ ν) * pderiv4 σ f p₀ := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit, hdir0, mul_zero, zero_sub]
      simp only [Fin.sum_univ_four]; ring
    linarith only [hddφ_eq, hhess_neg]
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  have hddφ_cont : ContinuousAt ddφ s₀ := by
    have hγ_c : ContinuousAt γ_ext s₀ :=
      continuousAt_pi.mpr fun μ => (hext_γ_hd s₀ hs₀_Ioo μ).continuousAt
    have hv_c : ∀ μ : Fin 4, ContinuousAt (fun s => v_ext s μ) s₀ :=
      fun μ => (hext_v_hd s₀ hs₀_Ioo μ).continuousAt
    have hpf_c : ∀ σ : Fin 4, ContinuousAt (fun s => pderiv4 σ f (γ_ext s)) s₀ :=
      fun σ => (((hpf_cd σ).contDiffAt (hUΩ_open.mem_nhds hp₀_Ω)).continuousAt).comp hγ_c
    have hppf_c : ∀ μ ν : Fin 4, ContinuousAt (fun s => pderiv4 μ (pderiv4 ν f) (γ_ext s)) s₀ :=
      fun μ ν => (((hppf_cd μ ν).contDiffAt (hUΩ_open.mem_nhds hp₀_Ω)).continuousAt).comp hγ_c
    have hchr_c : ∀ σ μ ν : Fin 4, ContinuousAt (fun s => christoffel4 S.g (γ_ext s) σ μ ν) s₀ :=
      fun σ μ ν => (((contDiffOn_christoffel4 hUΩ_open S.vacuum.smooth hdet σ μ ν).contDiffAt
        (hUΩ_open.mem_nhds hp₀_Ω)).continuousAt).comp hγ_c
    have hscale_c : ContinuousAt (fun s => euclidGeodScale4 S.g (γ_ext s) (v_ext s)) s₀ := by
      rw [ContinuousAt]; dsimp only [euclidGeodScale4]
      exact tendsto_finsetSum univ fun σ _ => tendsto_finsetSum univ fun μ _ =>
        tendsto_finsetSum univ fun ν _ =>
          ((((hv_c σ).mul (hchr_c σ μ ν)).mul (hv_c μ)).mul (hv_c ν)).tendsto
    have hacc_c : ∀ σ : Fin 4,
        ContinuousAt (fun s => euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) σ) s₀ := by
      intro σ; rw [ContinuousAt]; dsimp only [euclidGeodAccelVec4]
      exact (hscale_c.mul (hv_c σ)).tendsto.sub
        (tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
          (((hchr_c σ μ ν).mul (hv_c μ)).mul (hv_c ν)).tendsto)
    rw [ContinuousAt]; dsimp only [ddφ]
    exact (tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ =>
      (((hppf_c μ ν).mul (hv_c μ)).mul (hv_c ν)).tendsto).add
      (tendsto_finsetSum univ fun σ _ => ((hacc_c σ).mul (hpf_c σ)).tendsto)
  obtain ⟨r_dd, hr_dd_pos, hball_dd⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.mp hddφ_cont.tendsto).1 0 hddφ_pos)
  let δ_pos : ℝ := min (r_dd / 2) (min (ε / 2) ((s₀ - a) / 2))
  have hδ_pos : 0 < δ_pos :=
    lt_min (half_pos hr_dd_pos) (lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr has₀)))
  have hδ_lt_ε : δ_pos < ε :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε_pos)
  have ha_lt : a < s₀ - δ_pos := by
    have hle : δ_pos ≤ (s₀ - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hle, has₀]
  have hsub_Ioo : Icc (s₀ - δ_pos) (s₀ + δ_pos) ⊆ Ioo a (s₀ + ε) := fun s hs =>
    ⟨lt_of_lt_of_le ha_lt hs.1, lt_of_le_of_lt hs.2 (by linarith only [hδ_lt_ε])⟩
  have hdφ_mono : StrictMonoOn dφ (Icc (s₀ - δ_pos) (s₀ + δ_pos)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hdφ_hd s (hsub_Ioo hs)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [(hdφ_hd s (hsub_Ioo hs_cc)).deriv]
    apply hball_dd
    rw [Real.dist_eq, abs_lt]
    have hle : δ_pos ≤ r_dd / 2 := min_le_left _ _
    exact ⟨by linarith only [hs_cc.1, hle, hr_dd_pos],
           by linarith only [hs_cc.2, hle, hr_dd_pos]⟩
  have hs₀_cc : s₀ ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos) :=
    ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩
  have hφ_anti : StrictAntiOn φ (Icc (s₀ - δ_pos) s₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs => (hφ_hd s (hsub_Ioo ⟨hs.1, hs.2.trans hs₀_cc.2⟩)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos) :=
      ⟨le_of_lt hs.1, (le_of_lt hs.2).trans hs₀_cc.2⟩
    rw [(hφ_hd s (hsub_Ioo hs_cc)).deriv]
    have hlt := hdφ_mono hs_cc hs₀_cc hs.2
    rwa [hdφ_s₀] at hlt
  have hφ_mono : StrictMonoOn φ (Icc s₀ (s₀ + δ_pos)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hφ_hd s (hsub_Ioo ⟨hs₀_cc.1.trans hs.1, hs.2⟩)).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc (s₀ - δ_pos) (s₀ + δ_pos) :=
      ⟨hs₀_cc.1.trans (le_of_lt hs.1), le_of_lt hs.2⟩
    rw [(hφ_hd s (hsub_Ioo hs_cc)).deriv]
    have hgt := hdφ_mono hs₀_cc hs_cc hs.1
    rwa [hdφ_s₀] at hgt
  refine ⟨lam₀, δ_pos, hlam₀_sq, hlam₀_ne, hlam₀_eq, hδ_pos, hδ_lt_ε, ha_lt, fun s hs hne => ?_⟩
  have hφ0 : φ s₀ = 0 := hp₀_null
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h := hφ_anti ⟨hs.1, le_of_lt hlt⟩ ⟨by linarith only [hδ_pos], le_rfl⟩ hlt
    rwa [hφ0] at h
  · have h := hφ_mono ⟨le_rfl, by linarith only [hδ_pos]⟩ ⟨le_of_lt hgt, hs.2⟩ hgt
    rwa [hφ0] at h

/-- Open coordinate box `{z : Vec4 | |z 0| < δ_x ∧ |z 1| < δ_x ∧ |z 3| < δ_ϕ}` (unbounded in
`θ = z 2`) for the flat-fiber ergosurface chart. -/
def flatChartBox4 (δ_x δ_ϕ : ℝ) : Set Vec4 :=
  {z : Vec4 | |z 0| < δ_x ∧ |z 1| < δ_x ∧ |z 3| < δ_ϕ}

lemma isOpen_flatChartBox4 (δ_x δ_ϕ : ℝ) : IsOpen (flatChartBox4 δ_x δ_ϕ) := by
  have heq : flatChartBox4 δ_x δ_ϕ =
      {z : Vec4 | |z 0| < δ_x} ∩ ({z : Vec4 | |z 1| < δ_x} ∩ {z : Vec4 | |z 3| < δ_ϕ}) := by
    ext z; simp [flatChartBox4]
  rw [heq]
  exact (isOpen_lt (continuous_abs.comp (coordCLM4 0).continuous) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (coordCLM4 1).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 3).continuous) continuous_const))

private lemma isOpen_box3 {r₀ r₁ r₂ : ℝ} :
    IsOpen {w : Vec3 | |w 0| < r₀ ∧ |w 1| < r₁ ∧ |w 2| < r₂} := by
  have heq : {w : Vec3 | |w 0| < r₀ ∧ |w 1| < r₁ ∧ |w 2| < r₂} =
      {w : Vec3 | |w 0| < r₀} ∩ ({w : Vec3 | |w 1| < r₁} ∩ {w : Vec3 | |w 2| < r₂}) := by
    ext w; simp
  rw [heq]
  exact (isOpen_lt (continuous_abs.comp (coordCLM3 0).continuous) continuous_const).inter
    ((isOpen_lt (continuous_abs.comp (coordCLM3 1).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (coordCLM3 2).continuous) continuous_const))

private lemma pderiv3_coord_apply (i j : Fin 3) (q : Vec3) :
    pderiv3 i (fun w : Vec3 => w j) q = if j = i then 1 else 0 := by
  unfold pderiv3
  have hd : HasFDerivAt (fun w : Vec3 => w j) (coordCLM3 j) q := (coordCLM3 j).hasFDerivAt
  rw [hd.fderiv]
  exact basisVec3_apply i j

private lemma pderiv3_eq_of_hasDerivAt_shift {f : Vec3 → ℝ} {q : Vec3} {i : Fin 3} {d : ℝ}
    (hf : DifferentiableAt ℝ f q)
    (hd : HasDerivAt (fun s : ℝ => f (q + s • basisVec3 i)) d 0) :
    pderiv3 i f q = d := by
  have hγ : ∀ j : Fin 3,
      HasDerivAt (fun s : ℝ => (q + s • basisVec3 i) j) (basisVec3 i j) 0 := by
    intro j
    have hfn : (fun s : ℝ => (q + s • basisVec3 i) j) =
        fun s : ℝ => q j + s * basisVec3 i j := by
      ext s; simp [smul_eq_mul]
    rw [hfn]
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec3 i j)).const_add (q j)
  have hf0 : DifferentiableAt ℝ f (q + (0 : ℝ) • basisVec3 i) := by simpa using hf
  have hc := hasDerivAt_comp_vec3 hf0 hγ
  simp only [zero_smul, add_zero] at hc
  have hdir : dirDeriv3 f q (basisVec3 i) = pderiv3 i f q := by
    unfold dirDeriv3
    simp only [Fin.sum_univ_three, basisVec3_apply]
    fin_cases i <;> simp
  rw [hdir] at hc
  exact hc.unique hd

/-- Smooth integration of two `C^∞` functions `F_K, F_Φ` along the third coordinate `w 2` on a cube
`{w : Vec3 | |w 0| < r_w ∧ |w 1| < r_w ∧ |w 2| < r_w}`, producing global `C^∞` primitives
`K_fn, Φ_fn : Vec3 → ℝ` with `K_fn 0 = Φ_fn 0 = 0`, `pderiv3 2 K_fn = F_K`, and
`pderiv3 2 Φ_fn = F_Φ` on a smaller subcube of radius `r_w1 > 0`. -/
private lemma exists_flat_fiber_primitives3
    {r_w : ℝ} (hr_w_pos : 0 < r_w)
    {F_K F_Φ : Vec3 → ℝ}
    (hF_K_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_K {w : Vec3 | |w 0| < r_w ∧ |w 1| < r_w ∧ |w 2| < r_w})
    (hF_Φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_Φ {w : Vec3 | |w 0| < r_w ∧ |w 1| < r_w ∧ |w 2| < r_w}) :
    ∃ (r_w1 : ℝ) (K_fn Φ_fn : Vec3 → ℝ),
      0 < r_w1 ∧ r_w1 ≤ r_w / 2 ∧
      ContDiff ℝ (⊤ : ℕ∞) K_fn ∧ ContDiff ℝ (⊤ : ℕ∞) Φ_fn ∧
      K_fn 0 = 0 ∧ Φ_fn 0 = 0 ∧
      ∀ w : Vec3, |w 0| < r_w1 ∧ |w 1| < r_w1 ∧ |w 2| < r_w1 →
        pderiv3 2 K_fn w = F_K w ∧ pderiv3 2 Φ_fn w = F_Φ w := by
  let U_w : Set Vec3 := {w : Vec3 | |w 0| < r_w ∧ |w 1| < r_w ∧ |w 2| < r_w}
  have hUw_open : IsOpen U_w := isOpen_box3
  have h0_Uw : (0 : Vec3) ∈ U_w := by simp [U_w, hr_w_pos]
  let proj53 : (Fin 5 → ℝ) → Vec3 := fun y => ![y 0, y 1, y 2]
  have hproj53_cd : ContDiff ℝ (⊤ : ℕ∞) proj53 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 0).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 1).contDiff
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 2).contDiff
  let U5 : Set (Fin 5 → ℝ) := proj53 ⁻¹' U_w
  have hU5_open : IsOpen U5 := hUw_open.preimage hproj53_cd.continuous
  have h0_U5 : (0 : Fin 5 → ℝ) ∈ U5 := by
    show proj53 0 ∈ U_w
    have : proj53 0 = 0 := by ext i; fin_cases i <;> rfl
    rw [this]; exact h0_Uw
  let F5 : (Fin 5 → ℝ) → (Fin 5 → ℝ) :=
    fun y => ![0, 0, 1, F_K (proj53 y), F_Φ (proj53 y)]
  have hF5_cd : ContDiffOn ℝ (⊤ : ℕ∞) F5 U5 := by
    rw [contDiffOn_pi]; intro k; fin_cases k
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hF_K_cd.comp hproj53_cd.contDiffOn (fun _ hy => hy)
    · exact hF_Φ_cd.comp hproj53_cd.contDiffOn (fun _ hy => hy)
  obtain ⟨V5, F5_cut, Φ5_cut, hV5_open, hK5_V5, _, _, hF5_eq, hΦ5_cd, hΦ5_0, _, hΦ5_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU5_open (isCompact_singleton (x := (0 : Fin 5 → ℝ)))
      (singleton_subset_iff.mpr h0_U5) hF5_cd
  have h0_V5 : (0 : Fin 5 → ℝ) ∈ V5 := hK5_V5 (mem_singleton _)
  let init5 : Vec3 → (Fin 5 → ℝ) := fun w => ![w 0, w 1, 0, 0, 0]
  have hinit5_cd : ContDiff ℝ (⊤ : ℕ∞) init5 := by
    rw [contDiff_pi]; intro k; fin_cases k
    · exact (coordCLM3 0).contDiff
    · exact (coordCLM3 1).contDiff
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_const
  let evalFlow5 : ℝ × Vec3 → (Fin 5 → ℝ) := fun p => Φ5_cut p.1 (init5 p.2)
  have heval5_cd : ContDiff ℝ (⊤ : ℕ∞) evalFlow5 :=
    hΦ5_cd.comp (contDiff_fst.prodMk (hinit5_cd.comp contDiff_snd))
  have heval5_0 : evalFlow5 (0, 0) = 0 := by
    dsimp [evalFlow5]; rw [hΦ5_0]; ext k; fin_cases k <;> rfl
  obtain ⟨r_ev, hr_ev_pos, hball_V5⟩ :=
    Metric.isOpen_iff.mp (hV5_open.preimage heval5_cd.continuous) (0, 0)
      (by show evalFlow5 (0, 0) ∈ V5; rw [heval5_0]; exact h0_V5)
  let r_w1 : ℝ := min (r_w / 2) (r_ev / 2)
  have hr_w1_pos : 0 < r_w1 := lt_min (half_pos hr_w_pos) (half_pos hr_ev_pos)
  let B_w1 : Set Vec3 := {w : Vec3 | |w 0| < r_w1 ∧ |w 1| < r_w1 ∧ |w 2| < r_w1}
  have hflow_in_V5 : ∀ w ∈ B_w1, ∀ τ : ℝ, |τ| < r_w1 → Φ5_cut τ (init5 w) ∈ V5 := by
    intro w hw τ hτ
    have hmem : (τ, w) ∈ Metric.ball ((0 : ℝ), (0 : Vec3)) r_ev := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      have hle : r_w1 ≤ r_ev / 2 := min_le_right _ _
      refine ⟨?_, ?_⟩
      · change dist τ 0 < r_ev
        rw [Real.dist_eq, sub_zero]; linarith only [hτ, hle, hr_ev_pos]
      · change dist w 0 < r_ev
        rw [dist_zero_right, pi_norm_lt_iff hr_ev_pos]
        intro i; rw [Real.norm_eq_abs]; fin_cases i <;> dsimp
        · linarith only [hw.1, hle, hr_ev_pos]
        · linarith only [hw.2.1, hle, hr_ev_pos]
        · linarith only [hw.2.2, hle, hr_ev_pos]
    exact hball_V5 hmem
  have hflow_coords012 : ∀ w ∈ B_w1, ∀ τ : ℝ, |τ| < r_w1 →
      proj53 (Φ5_cut τ (init5 w)) = ![w 0, w 1, τ] := by
    intro w hw τ hτ
    have h_iv : ∀ r ∈ uIcc 0 τ, |r| < r_w1 := by
      intro r hr
      rw [Set.mem_uIcc] at hr
      rw [abs_lt] at hτ ⊢
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    have hs0_mem : (0 : ℝ) ∈ Icc (min 0 τ) (max 0 τ) := ⟨min_le_left 0 τ, le_max_left 0 τ⟩
    have h0_eq : ∀ r ∈ Icc (min 0 τ) (max 0 τ), Φ5_cut r (init5 w) 0 = w 0 := by
      have hd0 : ∀ r ∈ Icc (min 0 τ) (max 0 τ),
          HasDerivAt (fun s => Φ5_cut s (init5 w) 0 - w 0) 0 r := by
        intro r hr
        have hv : Φ5_cut r (init5 w) ∈ V5 := hflow_in_V5 w hw r (h_iv r hr)
        have hode := hΦ5_ode r (init5 w) 0
        rw [hF5_eq _ hv] at hode
        simpa [F5] using hode.sub_const (w 0)
      intro r hr
      have hz := linear_ode_zero_on_Icc (df := fun _ => 0) (c := fun _ => 0)
        hs0_mem continuousOn_const hd0 (fun _ _ => by ring)
        (by rw [hΦ5_0]; simp [init5]) r hr
      linarith only [hz]
    have h1_eq : ∀ r ∈ Icc (min 0 τ) (max 0 τ), Φ5_cut r (init5 w) 1 = w 1 := by
      have hd1 : ∀ r ∈ Icc (min 0 τ) (max 0 τ),
          HasDerivAt (fun s => Φ5_cut s (init5 w) 1 - w 1) 0 r := by
        intro r hr
        have hv : Φ5_cut r (init5 w) ∈ V5 := hflow_in_V5 w hw r (h_iv r hr)
        have hode := hΦ5_ode r (init5 w) 1
        rw [hF5_eq _ hv] at hode
        simpa [F5] using hode.sub_const (w 1)
      intro r hr
      have hz := linear_ode_zero_on_Icc (df := fun _ => 0) (c := fun _ => 0)
        hs0_mem continuousOn_const hd1 (fun _ _ => by ring)
        (by rw [hΦ5_0]; simp [init5]) r hr
      linarith only [hz]
    have h2_eq : ∀ r ∈ Icc (min 0 τ) (max 0 τ), Φ5_cut r (init5 w) 2 = r := by
      have hd2 : ∀ r ∈ Icc (min 0 τ) (max 0 τ),
          HasDerivAt (fun s => Φ5_cut s (init5 w) 2 - s) 0 r := by
        intro r hr
        have hv : Φ5_cut r (init5 w) ∈ V5 := hflow_in_V5 w hw r (h_iv r hr)
        have hode := hΦ5_ode r (init5 w) 2
        rw [hF5_eq _ hv] at hode
        have hsub := hode.fun_sub (hasDerivAt_id' r)
        simpa [F5] using hsub
      intro r hr
      have hz := linear_ode_zero_on_Icc (df := fun _ => 0) (c := fun _ => 0)
        hs0_mem continuousOn_const hd2 (fun _ _ => by ring)
        (by rw [hΦ5_0]; simp [init5]) r hr
      linarith only [hz]
    have hτ_mem : τ ∈ Icc (min 0 τ) (max 0 τ) := ⟨min_le_right 0 τ, le_max_right 0 τ⟩
    ext i; fin_cases i
    · exact h0_eq τ hτ_mem
    · exact h1_eq τ hτ_mem
    · exact h2_eq τ hτ_mem
  let K_fn : Vec3 → ℝ := fun w => Φ5_cut (w 2) (init5 w) 3
  let Φ_fn : Vec3 → ℝ := fun w => Φ5_cut (w 2) (init5 w) 4
  have hK_fn_cd : ContDiff ℝ (⊤ : ℕ∞) K_fn :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 3).contDiff.comp
      (heval5_cd.comp ((coordCLM3 2).contDiff.prodMk contDiff_id))
  have hΦ_fn_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_fn :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) 4).contDiff.comp
      (heval5_cd.comp ((coordCLM3 2).contDiff.prodMk contDiff_id))
  have hK_fn_0 : K_fn 0 = 0 := by dsimp [K_fn]; rw [hΦ5_0]; rfl
  have hΦ_fn_0 : Φ_fn 0 = 0 := by dsimp [Φ_fn]; rw [hΦ5_0]; rfl
  refine ⟨r_w1, K_fn, Φ_fn, hr_w1_pos, min_le_left _ _, hK_fn_cd, hΦ_fn_cd, hK_fn_0, hΦ_fn_0,
    fun w hw => ⟨?_, ?_⟩⟩
  · refine pderiv3_eq_of_hasDerivAt_shift
      ((hK_fn_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero) ?_
    have hfn : (fun s : ℝ => K_fn (w + s • basisVec3 2)) =
        fun s : ℝ => Φ5_cut (w 2 + s) (init5 w) 3 := by
      ext s
      have hinit_eq : init5 (w + s • basisVec3 2) = init5 w := by
        ext k; fin_cases k <;> simp [init5, basisVec3_apply]
      dsimp [K_fn]
      rw [hinit_eq]
      simp
    rw [hfn]
    have hsh : HasDerivAt (fun s : ℝ => w 2 + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (w 2)
    have hv : Φ5_cut (w 2) (init5 w) ∈ V5 := hflow_in_V5 w hw (w 2) hw.2.2
    have hode := hΦ5_ode (w 2) (init5 w) 3
    rw [hF5_eq _ hv] at hode
    have hpr := hflow_coords012 w hw (w 2) hw.2.2
    have hw_eta : (![w 0, w 1, w 2] : Vec3) = w := by ext i; fin_cases i <;> rfl
    rw [hw_eta] at hpr
    dsimp [F5] at hode
    rw [hpr] at hode
    have hode0 : HasDerivAt (fun τ => Φ5_cut τ (init5 w) 3) (F_K w) (w 2 + 0) := by
      simpa only [add_zero] using hode
    exact (hode0.scomp (0 : ℝ) hsh).congr_deriv (one_smul ℝ (F_K w))
  · refine pderiv3_eq_of_hasDerivAt_shift
      ((hΦ_fn_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero) ?_
    have hfn : (fun s : ℝ => Φ_fn (w + s • basisVec3 2)) =
        fun s : ℝ => Φ5_cut (w 2 + s) (init5 w) 4 := by
      ext s
      have hinit_eq : init5 (w + s • basisVec3 2) = init5 w := by
        ext k; fin_cases k <;> simp [init5, basisVec3_apply]
      dsimp [Φ_fn]
      rw [hinit_eq]
      simp
    rw [hfn]
    have hsh : HasDerivAt (fun s : ℝ => w 2 + s) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (w 2)
    have hv : Φ5_cut (w 2) (init5 w) ∈ V5 := hflow_in_V5 w hw (w 2) hw.2.2
    have hode := hΦ5_ode (w 2) (init5 w) 4
    rw [hF5_eq _ hv] at hode
    have hpr := hflow_coords012 w hw (w 2) hw.2.2
    have hw_eta : (![w 0, w 1, w 2] : Vec3) = w := by ext i; fin_cases i <;> rfl
    rw [hw_eta] at hpr
    dsimp [F5] at hode
    rw [hpr] at hode
    have hode0 : HasDerivAt (fun τ => Φ5_cut τ (init5 w) 4) (F_Φ w) (w 2 + 0) := by
      simpa only [add_zero] using hode
    exact (hode0.scomp (0 : ℝ) hsh).congr_deriv (one_smul ℝ (F_Φ w))

/-- Oriented local `3D` spatial diffeomorphism `Ξ₃ : V_q0 ↔ V_z1` around `q₀ = spatialProj4 p₀`
(`p₀ ∈ S.ergosurface`) whose first two components are `g(T, T)` and `ψ - ψ(q₀)` and whose third
coordinate `u = w 2` satisfies `g_{p₀}(T, ∂_u Ψ₃_loc(0)) > 0`. -/
private lemma exists_oriented_ergosurface_spatial_chart3
    (S : RotatingDegenerateVacuumExterior4)
    {W_open_sub : Set Vec3} (hW_sub_open : IsOpen W_open_sub) (hW_sub_Q : W_open_sub ⊆ S.Q)
    {p₀ : Vec4} (hp₀_ergo : p₀ ∈ S.ergosurface) (hq₀_sub : spatialProj4 p₀ ∈ W_open_sub) :
    ∃ (V_q0 V_z1 : Set Vec3) (Ξ₃ Ψ₃_loc : Vec3 → Vec3),
      IsOpen V_q0 ∧ V_q0 ⊆ W_open_sub ∧ spatialProj4 p₀ ∈ V_q0 ∧
      IsOpen V_z1 ∧ (0 : Vec3) ∈ V_z1 ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ξ₃ q i) V_q0) ∧
      (∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Ψ₃_loc w i) V_z1) ∧
      MapsTo Ξ₃ V_q0 V_z1 ∧ MapsTo Ψ₃_loc V_z1 V_q0 ∧
      (∀ q ∈ V_q0, Ψ₃_loc (Ξ₃ q) = q) ∧
      (∀ w ∈ V_z1, Ξ₃ (Ψ₃_loc w) = w) ∧
      Ξ₃ (spatialProj4 p₀) = 0 ∧ Ψ₃_loc 0 = spatialProj4 p₀ ∧
      (∀ q ∈ V_q0, Ξ₃ q 0 = killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 q)) ∧
      (∀ p ∈ stationaryCylinder4 V_q0, ∀ μ : Fin 4,
        pderiv4 μ (fun y => Ξ₃ (spatialProj4 y) 1) p = twistOneForm4 S.g stationaryVec4 p μ) ∧
      0 < bilinForm4 (S.g (spacetimePoint4 0 (Ψ₃_loc 0)))
            (stationaryVec4 (spacetimePoint4 0 (Ψ₃_loc 0)))
            (spacetimePoint4 0 (fun i => pderiv3 2 (fun y => Ψ₃_loc y i) 0)) := by
  let q₀ : Vec3 := spatialProj4 p₀
  let t₀ : ℝ := p₀ 0
  have hp₀_eta : spacetimePoint4 t₀ q₀ = p₀ := spacetimePoint4_eta p₀
  have hq₀_Q : q₀ ∈ S.Q := hW_sub_Q hq₀_sub
  have hq₀_Ω : q₀ ∈ S.Ω₃ := S.Q_sub_Ω₃ hq₀_Q
  have hp₀_Ω : p₀ ∈ stationaryCylinder4 S.Ω₃ := hq₀_Ω
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  obtain ⟨ψ₃, hψ₃_cd, _, hp3_ψ, hp4_ψ⟩ := S.exists_global_twist_potential
  let f₄ : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  let f₃ : Vec3 → ℝ := fun q => f₄ (spacetimePoint4 0 q)
  let h₃ : Vec3 → ℝ := fun q => ψ₃ q - ψ₃ q₀
  have hf₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₄ (stationaryCylinder4 S.Ω₃) := by
    have hfn : f₄ = fun x => S.g x 0 0 := funext S.killingNorm_stationary_eq_g00
    rw [hfn]; exact S.vacuum.smooth 0 0
  have hf₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) f₃ S.Ω₃ :=
    hf₄_cd.comp S.contDiffOn_spacetimePoint4_zero fun q hq => by
      show spatialProj4 (spacetimePoint4 0 q) ∈ S.Ω₃
      have hsp : spatialProj4 (spacetimePoint4 0 q) = q := by ext i; simp [spatialProj4]
      rw [hsp]; exact hq
  have hh₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) h₃ S.Ω₃ := hψ₃_cd.sub contDiffOn_const
  have hf₃_q₀ : f₃ q₀ = 0 := by
    dsimp [f₃, f₄]
    rw [← S.killingNorm_stationary_spacetimePoint4_eq hq₀_Ω t₀, hp₀_eta]
    exact hp₀_ergo.2
  have hh₃_q₀ : h₃ q₀ = 0 := sub_self (ψ₃ q₀)
  have hph₃ : ∀ q ∈ S.Ω₃, ∀ i : Fin 3, pderiv3 i h₃ q = S.stationaryTwist3 q i := by
    intro q hq i
    have hd : DifferentiableAt ℝ ψ₃ q :=
      ((hψ₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv3_sub hd (differentiableAt_const _) i, pderiv3_const, sub_zero, hp3_ψ q hq i]
  let gf₀ : Vec3 := fun i => pderiv3 i f₃ q₀
  let gh₀ : Vec3 := fun i => pderiv3 i h₃ q₀
  let v_cr : Vec3 := crossVec3 gf₀ gh₀
  have hv_cr_pos : 0 < euclidSqFin 3 v_cr := by
    by_contra hnot
    have hv0 : euclidSqFin 3 v_cr = 0 := le_antisymm (not_lt.mp hnot) (euclidSqFin_nonneg 3 v_cr)
    have hgf_ne : gf₀ ≠ 0 := by
      intro h0
      have hind := S.ergosurface3_grad_and_twist_linIndep hq₀_Q hf₃_q₀ (c₁ := 1) (c₂ := 0)
        (fun i => by
          have hi : gf₀ i = 0 := congr_fun h0 i
          dsimp [gf₀] at hi; rw [hi]; ring)
      exact one_ne_zero hind.1
    have hgf_pos : 0 < euclidSqFin 3 gf₀ := by
      by_contra hle
      have hsq0 : euclidSqFin 3 gf₀ = 0 := le_antisymm (not_lt.mp hle) (euclidSqFin_nonneg 3 gf₀)
      apply hgf_ne; ext i
      have hi2 : (gf₀ i) ^ 2 ≤ 0 := by
        rw [← hsq0]
        exact Finset.single_le_sum (f := fun j : Fin 3 => (gf₀ j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi2 (sq_nonneg _))
    let c₁ : ℝ := -euclidDot3 gf₀ gh₀ / euclidSqFin 3 gf₀
    have hcomb_sq : euclidSqFin 3 (c₁ • gf₀ + gh₀) = 0 := by
      have hlag := euclidSq3_crossVec3 gf₀ gh₀
      change euclidSqFin 3 v_cr = _ at hlag
      rw [hv0] at hlag
      have hne : euclidSqFin 3 gf₀ ≠ 0 := ne_of_gt hgf_pos
      dsimp only [c₁]
      unfold euclidSqFin at hlag hne ⊢
      unfold euclidDot3 at hlag ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hlag hne ⊢
      field_simp [hne]
      nlinarith [hlag]
    have hlin0 : ∀ i : Fin 3, c₁ * pderiv3 i f₃ q₀ + (1 : ℝ) * S.stationaryTwist3 q₀ i = 0 := by
      intro i
      have hi2 : ((c₁ • gf₀ + gh₀) i) ^ 2 ≤ 0 := by
        rw [← hcomb_sq]
        exact Finset.single_le_sum (f := fun j : Fin 3 => ((c₁ • gf₀ + gh₀) j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hi0 : (c₁ • gf₀ + gh₀) i = 0 := sq_eq_zero_iff.mp (le_antisymm hi2 (sq_nonneg _))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gf₀, gh₀, hph₃ q₀ hq₀_Ω i] at hi0
      linarith only [hi0]
    exact one_ne_zero (S.ergosurface3_grad_and_twist_linIndep hq₀_Q hf₃_q₀ hlin0).2
  let l₃ : Vec3 → ℝ := fun q => euclidDot3 v_cr (q - q₀)
  have hl₃_cd : ContDiff ℝ (⊤ : ℕ∞) l₃ := by
    unfold l₃ euclidDot3
    exact ContDiff.sum fun j _ =>
      contDiff_const.mul ((coordCLM3 j).contDiff.sub contDiff_const)
  have hpl₃ : ∀ q : Vec3, ∀ i : Fin 3, pderiv3 i l₃ q = v_cr i := by
    intro q i
    unfold pderiv3
    have hd : HasFDerivAt l₃ (∑ j : Fin 3, v_cr j • coordCLM3 j) q := by
      unfold l₃ euclidDot3
      simpa using HasFDerivAt.fun_sum fun j _ =>
        (((coordCLM3 j).hasFDerivAt.sub (hasFDerivAt_const (q₀ j) q)).const_mul (v_cr j))
    rw [hd.fderiv]
    simp [coordCLM3, basisVec3_apply]
  let Ξ₃_raw : Vec3 → Vec3 := fun q => ![f₃ q, h₃ q, l₃ q]
  have hΞ₃_raw_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ξ₃_raw q i) W_open_sub := by
    intro i; fin_cases i
    · exact hf₃_cd.mono (hW_sub_Q.trans S.Q_sub_Ω₃)
    · exact hh₃_cd.mono (hW_sub_Q.trans S.Q_sub_Ω₃)
    · exact hl₃_cd.contDiffOn
  have hΞ₃_raw_q₀ : Ξ₃_raw q₀ = 0 := by
    ext i; fin_cases i
    · exact hf₃_q₀
    · exact hh₃_q₀
    · dsimp [Ξ₃_raw, l₃, euclidDot3]; simp
  have hdet_raw : IsUnit (jacMatrix3 Ξ₃_raw q₀).det := by
    rw [isUnit_iff_ne_zero]
    have hjeq : (jacMatrix3 Ξ₃_raw q₀).det = euclidSqFin 3 v_cr := by
      have hr0 : ∀ j : Fin 3, jacMatrix3 Ξ₃_raw q₀ 0 j = gf₀ j := fun _ => rfl
      have hr1 : ∀ j : Fin 3, jacMatrix3 Ξ₃_raw q₀ 1 j = gh₀ j := fun _ => rfl
      have hr2 : ∀ j : Fin 3, jacMatrix3 Ξ₃_raw q₀ 2 j = v_cr j := fun j => hpl₃ q₀ j
      have hv0 : v_cr 0 = gf₀ 1 * gh₀ 2 - gf₀ 2 * gh₀ 1 := rfl
      have hv1 : v_cr 1 = gf₀ 2 * gh₀ 0 - gf₀ 0 * gh₀ 2 := rfl
      have hv2 : v_cr 2 = gf₀ 0 * gh₀ 1 - gf₀ 1 * gh₀ 0 := rfl
      rw [Matrix.det_fin_three]
      unfold euclidSqFin
      simp only [Fin.sum_univ_three, hr0, hr1, hr2, hv0, hv1, hv2]
      ring
    rw [hjeq]; exact ne_of_gt hv_cr_pos
  obtain ⟨V_q0, V_z0, Ψ₃_raw, hVq0_open, hq₀_Vq0, hVq0_sub,
    hVz0_open, h0_Vz0, hmaps_Ξ_raw, hmaps_Ψ_raw, hleft_raw, hright_raw, _, hΨ₃_raw_cd⟩ :=
    exists_smooth_local_diffeo3 hW_sub_open hΞ₃_raw_cd hq₀_sub hdet_raw
  rw [hΞ₃_raw_q₀] at h0_Vz0
  have hΨ₃_raw_0 : Ψ₃_raw 0 = q₀ := by
    have hl := hleft_raw q₀ hq₀_Vq0
    rwa [hΞ₃_raw_q₀] at hl
  let u_vec₀ : Vec3 := fun i => pderiv3 2 (fun w => Ψ₃_raw w i) 0
  have hΨ₃_raw_d0 : ∀ i : Fin 3, DifferentiableAt ℝ (fun w => Ψ₃_raw w i) 0 := fun i =>
    (((hΨ₃_raw_cd i).contDiffAt (hVz0_open.mem_nhds h0_Vz0)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΞ₃_raw_dq₀ : ∀ k : Fin 3, DifferentiableAt ℝ (fun q => Ξ₃_raw q k) q₀ := fun k =>
    (((hΞ₃_raw_cd k).contDiffAt (hW_sub_open.mem_nhds hq₀_sub)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hcomp_id : ∀ k : Fin 3,
      (∑ i : Fin 3, u_vec₀ i * pderiv3 i (fun q => Ξ₃_raw q k) q₀) = if k = 2 then 1 else 0 := by
    intro k
    have hev : (fun w => Ξ₃_raw (Ψ₃_raw w) k) =ᶠ[𝓝 (0 : Vec3)] fun w => w k := by
      filter_upwards [hVz0_open.mem_nhds h0_Vz0] with w hw
      rw [hright_raw w hw]
    have hp_rhs : pderiv3 2 (fun w : Vec3 => w k) 0 = if k = 2 then 1 else 0 :=
      pderiv3_coord_apply 2 k 0
    have hp_lhs := pderiv3_comp_vec3 (F := fun q => Ξ₃_raw q k) (Ψ := Ψ₃_raw) (z := 0)
      (by rw [hΨ₃_raw_0]; exact hΞ₃_raw_dq₀ k) hΨ₃_raw_d0 2
    rw [hΨ₃_raw_0] at hp_lhs
    have hpeq : pderiv3 2 (fun w => Ξ₃_raw (Ψ₃_raw w) k) 0 = pderiv3 2 (fun w : Vec3 => w k) 0 :=
      pderiv3_eq_of_eventuallyEq hev 2
    rw [hpeq, hp_rhs] at hp_lhs
    simpa [u_vec₀, jacMatrix3] using hp_lhs.symm
  let u₄ : Vec4 := spacetimePoint4 0 u_vec₀
  have hu₄_ne : u₄ ≠ 0 := by
    intro h0
    have hu0 : u_vec₀ = 0 := by
      ext i
      have hi := congr_fun h0 i.succ
      simpa [u₄, spacetimePoint4] using hi
    have hk2 := hcomp_id 2
    rw [hu0] at hk2
    simp at hk2
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ := S.g p₀
  have hlor₀ : IsLorentzianMatrix4 M₀ := S.vacuum.lorentzian p₀ hp₀_Ω
  have huM₀ : IsUnit M₀.det := isUnit_iff_ne_zero.mpr (ne_of_lt hlor₀.det_neg)
  let β₀ : ℝ := bilinForm4 M₀ (stationaryVec4 p₀) u₄
  have hβ₀_ne : β₀ ≠ 0 := by
    intro hβ₀
    let df₀ : Vec4 := fun μ => pderiv4 μ f₄ p₀
    let om₀ : Vec4 := twistOneForm4 S.g stationaryVec4 p₀
    let v₁ : Vec4 := raiseCovec4 M₀ df₀
    let v₂ : Vec4 := raiseCovec4 M₀ om₀
    obtain ⟨horth_12, hnorm_eq, hnorm_pos⟩ := S.ergosurface_twist_orth_and_norm_eq hp₀_ergo
    have hT_ne : stationaryVec4 p₀ ≠ 0 := by
      intro h0; have := congr_fun h0 0; norm_num [stationaryVec4, basisVec4] at this
    have hv₁_pos : 0 < quadForm4 M₀ v₁ := by
      rw [quadForm4_raiseCovec4 hlor₀.symm huM₀, ← hnorm_eq]; exact hnorm_pos
    have hv₂_pos : 0 < quadForm4 M₀ v₂ := by
      rw [quadForm4_raiseCovec4 hlor₀.symm huM₀]; exact hnorm_pos
    have hv12 : bilinForm4 M₀ v₁ v₂ = 0 := by
      rw [bilinForm4_raiseCovec4_both hlor₀.symm huM₀]; exact horth_12
    have hdf₀_0 : df₀ 0 = 0 := S.pderiv4_zero_killingNorm_stationary hp₀_Ω
    have hom₀_0 : om₀ 0 = 0 := twistOneForm4_stationary_zero_comp hlor₀.symm
    have hdf₀_succ : ∀ i : Fin 3, df₀ i.succ = pderiv3 i f₃ q₀ := by
      intro i
      have hev : f₄ =ᶠ[𝓝 p₀] fun y => f₃ (spatialProj4 y) := by
        filter_upwards [hUΩ_open.mem_nhds hp₀_Ω] with y hy
        dsimp [f₃, f₄]
        have hy_eta : y = spacetimePoint4 (y 0) (spatialProj4 y) := (spacetimePoint4_eta y).symm
        conv_lhs => rw [hy_eta]
        exact S.killingNorm_stationary_spacetimePoint4_eq hy (y 0)
      rw [show df₀ i.succ = pderiv4 i.succ f₄ p₀ from rfl,
          pderiv4_eq_of_eventuallyEq hev i.succ,
          pderiv4_comp_spatialProj4
            (((hf₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq₀_Ω)).of_le
              (by simp)).differentiableAt one_ne_zero) i.succ]
      rfl
    have hom₀_succ : ∀ i : Fin 3, om₀ i.succ = pderiv3 i h₃ q₀ := by
      intro i
      rw [show om₀ i.succ = twistOneForm4 S.g stationaryVec4 p₀ i.succ from rfl,
          ← hp4_ψ p₀ hp₀_Ω i.succ,
          pderiv4_comp_spatialProj4
            (((hψ₃_cd.contDiffAt (S.isOpen_Ω₃.mem_nhds hq₀_Ω)).of_le
              (by simp)).differentiableAt one_ne_zero) i.succ]
      change pderiv3 i ψ₃ q₀ = pderiv3 i h₃ q₀
      rw [hp3_ψ q₀ hq₀_Ω i, hph₃ q₀ hq₀_Ω i]
    have hTv₁ : bilinForm4 M₀ (stationaryVec4 p₀) v₁ = 0 := by
      rw [bilinForm4_symm hlor₀.symm, bilinForm4_raiseCovec4_left hlor₀.symm huM₀]
      simp [stationaryVec4, basisVec4_apply, hdf₀_0]
    have hTv₂ : bilinForm4 M₀ (stationaryVec4 p₀) v₂ = 0 := by
      rw [bilinForm4_symm hlor₀.symm, bilinForm4_raiseCovec4_left hlor₀.symm huM₀]
      simp [stationaryVec4, basisVec4_apply, hom₀_0]
    have huv₁ : bilinForm4 M₀ u₄ v₁ = 0 := by
      rw [bilinForm4_symm hlor₀.symm, bilinForm4_raiseCovec4_left hlor₀.symm huM₀,
          Fin.sum_univ_succ]
      have hu4_0 : u₄ 0 = 0 := rfl
      have hu4_s : ∀ i : Fin 3, u₄ i.succ = u_vec₀ i := fun _ => rfl
      simp_rw [hu4_0, mul_zero, zero_add, hdf₀_succ, hu4_s, mul_comm (pderiv3 _ f₃ q₀)]
      exact hcomp_id 0
    have huv₂ : bilinForm4 M₀ u₄ v₂ = 0 := by
      rw [bilinForm4_symm hlor₀.symm, bilinForm4_raiseCovec4_left hlor₀.symm huM₀,
          Fin.sum_univ_succ]
      have hu4_0 : u₄ 0 = 0 := rfl
      have hu4_s : ∀ i : Fin 3, u₄ i.succ = u_vec₀ i := fun _ => rfl
      simp_rw [hu4_0, mul_zero, zero_add, hom₀_succ, hu4_s, mul_comm (pderiv3 _ h₃ q₀)]
      exact hcomp_id 1
    obtain ⟨c, hc⟩ := null_orth_spacelike_pair_orth_collinear4 hlor₀ hT_ne hp₀_ergo.2
      hv₁_pos hv₂_pos hv12 hTv₁ hTv₂ hβ₀ huv₁ huv₂
    have hc0 : c = 0 := by
      have h0 := congr_fun hc 0
      simpa [u₄, spacetimePoint4, stationaryVec4, basisVec4_apply] using h0.symm
    rw [hc0, zero_smul] at hc
    exact hu₄_ne hc
  let s_β : ℝ := if 0 < β₀ then 1 else -1
  have hs_β_sq : s_β * s_β = 1 := by dsimp [s_β]; split_ifs <;> norm_num
  have hs_β_pos : 0 < s_β * β₀ := by
    dsimp [s_β]
    split_ifs with hpos
    · linarith
    · have hlt : β₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hβ₀_ne
      linarith
  let flip₃ : Vec3 → Vec3 := fun w => ![w 0, w 1, s_β * w 2]
  have hflip_cd : ContDiff ℝ (⊤ : ℕ∞) flip₃ := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact (coordCLM3 0).contDiff
    · exact (coordCLM3 1).contDiff
    · exact contDiff_const.mul (coordCLM3 2).contDiff
  have hflip_inv : ∀ w : Vec3, flip₃ (flip₃ w) = w := by
    intro w; ext i; fin_cases i
    · rfl
    · rfl
    · change s_β * (s_β * w 2) = w 2
      rw [← mul_assoc, hs_β_sq, one_mul]
  have hflip_0 : flip₃ 0 = 0 := by ext i; fin_cases i <;> simp [flip₃]
  let V_z1 : Set Vec3 := flip₃ ⁻¹' V_z0
  have hVz1_open : IsOpen V_z1 := hVz0_open.preimage hflip_cd.continuous
  have h0_Vz1 : (0 : Vec3) ∈ V_z1 := by show flip₃ 0 ∈ V_z0; rw [hflip_0]; exact h0_Vz0
  let Ξ₃ : Vec3 → Vec3 := fun q => flip₃ (Ξ₃_raw q)
  let Ψ₃_loc : Vec3 → Vec3 := fun w => Ψ₃_raw (flip₃ w)
  have hΞ₃_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ξ₃ q i) V_q0 := by
    intro i; fin_cases i
    · exact (hΞ₃_raw_cd 0).mono hVq0_sub
    · exact (hΞ₃_raw_cd 1).mono hVq0_sub
    · exact contDiffOn_const.mul ((hΞ₃_raw_cd 2).mono hVq0_sub)
  have hΨ₃_loc_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Ψ₃_loc w i) V_z1 :=
    fun i => (hΨ₃_raw_cd i).comp hflip_cd.contDiffOn (fun _ hw => hw)
  have hmaps_Ξ₃ : MapsTo Ξ₃ V_q0 V_z1 := by
    intro q hq; show flip₃ (flip₃ (Ξ₃_raw q)) ∈ V_z0
    rw [hflip_inv]; exact hmaps_Ξ_raw hq
  have hmaps_Ψ₃_loc : MapsTo Ψ₃_loc V_z1 V_q0 := fun _ hw => hmaps_Ψ_raw hw
  have hleft_loc : ∀ q ∈ V_q0, Ψ₃_loc (Ξ₃ q) = q := by
    intro q hq; dsimp [Ψ₃_loc, Ξ₃]; rw [hflip_inv]; exact hleft_raw q hq
  have hright_loc : ∀ w ∈ V_z1, Ξ₃ (Ψ₃_loc w) = w := by
    intro w hw; dsimp [Ψ₃_loc, Ξ₃]; rw [hright_raw (flip₃ w) hw, hflip_inv]
  have hΞ₃_q₀ : Ξ₃ q₀ = 0 := by dsimp [Ξ₃]; rw [hΞ₃_raw_q₀, hflip_0]
  have hΨ₃_loc_0 : Ψ₃_loc 0 = q₀ := by dsimp [Ψ₃_loc]; rw [hflip_0, hΨ₃_raw_0]
  have hΞ₃_1_pderiv : ∀ p ∈ stationaryCylinder4 V_q0, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Ξ₃ (spatialProj4 y) 1) p = twistOneForm4 S.g stationaryVec4 p μ := by
    intro p hp μ
    have hpΩ : p ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q (hVq0_sub hp))
    change pderiv4 μ (fun y => ψ₃ (spatialProj4 y) - ψ₃ q₀) p = _
    have hd : DifferentiableAt ℝ (fun y => ψ₃ (spatialProj4 y)) p :=
      (((hψ₃_cd.comp contDiff_spatialProj4.contDiffOn (fun _ hy => hy)).contDiffAt
        (hUΩ_open.mem_nhds hpΩ)).of_le (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_sub hd (differentiableAt_const _) μ, pderiv4_const, sub_zero]
    exact hp4_ψ p hpΩ μ
  have hdu_Ψ_0 :
      (spacetimePoint4 0 (fun i => pderiv3 2 (fun y => Ψ₃_loc y i) 0) : Vec4) = s_β • u₄ := by
    ext μ; refine Fin.cases ?_ ?_ μ
    · simp [u₄, spacetimePoint4]
    · intro i
      change pderiv3 2 (fun y => Ψ₃_raw (flip₃ y) i) 0 = s_β * u_vec₀ i
      have hfl_d : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => flip₃ y j) 0 := fun j =>
        ((((coordCLM3 j).contDiff.comp hflip_cd).contDiffAt.of_le
          (by simp)).differentiableAt one_ne_zero)
      have hc := pderiv3_comp_vec3 (F := fun w => Ψ₃_raw w i) (Ψ := flip₃) (z := 0)
        (by rw [hflip_0]; exact hΨ₃_raw_d0 i) hfl_d 2
      rw [hflip_0] at hc
      have hj0 : jacMatrix3 flip₃ 0 0 2 = 0 := pderiv3_coord_apply 2 0 0
      have hj1 : jacMatrix3 flip₃ 0 1 2 = 0 := pderiv3_coord_apply 2 1 0
      have hj2 : jacMatrix3 flip₃ 0 2 2 = s_β := by
        unfold jacMatrix3
        simp only [Matrix.of_apply]
        refine pderiv3_eq_of_hasDerivAt_shift
          ((contDiff_const.mul (coordCLM3 2).contDiff).differentiable one_ne_zero 0) ?_
        have hfn : (fun s : ℝ => flip₃ (0 + s • basisVec3 2) 2) = fun s : ℝ => s_β * s := by
          ext s; simp [flip₃, basisVec3_apply]
        rw [hfn]
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul s_β
      rw [hc]
      simp only [Fin.sum_univ_three, hj0, hj1, hj2, zero_mul, add_zero, zero_add]
      rfl
  have hβ_pos :
      0 < bilinForm4 (S.g (spacetimePoint4 0 (Ψ₃_loc 0)))
            (stationaryVec4 (spacetimePoint4 0 (Ψ₃_loc 0)))
            (spacetimePoint4 0 (fun i => pderiv3 2 (fun y => Ψ₃_loc y i) 0)) := by
    rw [hΨ₃_loc_0, hdu_Ψ_0, ← S.metric_spacetimePoint4_eq hq₀_Ω t₀, hp₀_eta,
        show stationaryVec4 (spacetimePoint4 0 q₀) = stationaryVec4 p₀ from rfl,
        bilinForm4_smul_right]
    exact hs_β_pos
  exact ⟨V_q0, V_z1, Ξ₃, Ψ₃_loc, hVq0_open, hVq0_sub, hq₀_Vq0, hVz1_open, h0_Vz1,
    hΞ₃_cd, hΨ₃_loc_cd, hmaps_Ξ₃, hmaps_Ψ₃_loc, hleft_loc, hright_loc, hΞ₃_q₀, hΨ₃_loc_0,
    fun _ _ => rfl, hΞ₃_1_pderiv, hβ_pos⟩

/-- **Local Flat-Fiber `(g(T, T), ψ, θ, ϕ)` Coordinate Chart on the Ergosurface**
(Radu `arXiv:2609.23872v3`, Lemma 5.1, eqs. `(5.8)–(5.9)` and `(5.13)`):
around any `p₀ ∈ S.ergosurface` with `spatialProj4 p₀ ∈ W_open_sub` (`W_open_sub ⊆ S.Q` open),
there exists a global-in-`θ` smooth diffeomorphism
`Ψ_chart : flatChartBox4 δ_x δ_ϕ ↔ stationaryCylinder4 V_q` (`V_q ⊆ W_open_sub`, `Ψ_chart 0 = p₀`)
such that `z 0 = g(T, T)`, `dz¹ = ω^T`, `∂_θ = T`, and the pulled-back metric
`g̃ = pullbackSym2_4 Ψ_chart S.g` is independent of `θ = z 2` with canonical null-normalized fiber
block `g̃_{22} = z 0`, `g̃_{23} = g̃_{32} = 1`, `g̃_{33} = 0` (`W[T, ∂_ϕ] ≡ 1`). -/
lemma exists_ergosurface_flat_fiber_chart4
    (S : RotatingDegenerateVacuumExterior4)
    {W_open_sub : Set Vec3} (hW_sub_open : IsOpen W_open_sub) (hW_sub_Q : W_open_sub ⊆ S.Q)
    {p₀ : Vec4} (hp₀_ergo : p₀ ∈ S.ergosurface) (hq₀_sub : spatialProj4 p₀ ∈ W_open_sub) :
    ∃ (δ_x δ_ϕ : ℝ) (V_q : Set Vec3) (Ψ_chart Ξ_chart : Vec4 → Vec4),
      0 < δ_x ∧ 0 < δ_ϕ ∧
      IsOpen V_q ∧ V_q ⊆ W_open_sub ∧ spatialProj4 p₀ ∈ V_q ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart (flatChartBox4 δ_x δ_ϕ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart (stationaryCylinder4 V_q) ∧
      MapsTo Ψ_chart (flatChartBox4 δ_x δ_ϕ) (stationaryCylinder4 V_q) ∧
      MapsTo Ξ_chart (stationaryCylinder4 V_q) (flatChartBox4 δ_x δ_ϕ) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ, Ξ_chart (Ψ_chart z) = z) ∧
      (∀ p ∈ stationaryCylinder4 V_q, Ψ_chart (Ξ_chart p) = p) ∧
      Ψ_chart 0 = p₀ ∧ Ξ_chart p₀ = 0 ∧
      (∀ p ∈ stationaryCylinder4 V_q, Ξ_chart p 0 = killingNorm4 stationaryVec4 S.g p) ∧
      (∀ p ∈ stationaryCylinder4 V_q, ∀ μ : Fin 4,
        pderiv4 μ (fun y => Ξ_chart y 1) p = twistOneForm4 S.g stationaryVec4 p μ) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ s : ℝ,
        Ψ_chart ![z 0, z 1, z 2 + s, z 3] = stationaryFlow4 s (Ψ_chart z)) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ μ : Fin 4,
        jacobianMat4 Ψ_chart z μ 2 = stationaryVec4 (Ψ_chart z) μ) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ,
        IsUnit (jacobianMat4 Ψ_chart z).det ∧
        (pullbackSym2_4 Ψ_chart S.g z).IsSymm ∧
        (pullbackSym2_4 Ψ_chart S.g z).det < 0) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ θ : ℝ,
        pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, θ, z 3] =
          pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, 0, z 3]) ∧
      (∀ z ∈ flatChartBox4 δ_x δ_ϕ,
        pullbackSym2_4 Ψ_chart S.g z 2 2 = z 0 ∧
        pullbackSym2_4 Ψ_chart S.g z 2 3 = 1 ∧
        pullbackSym2_4 Ψ_chart S.g z 3 2 = 1 ∧
        pullbackSym2_4 Ψ_chart S.g z 3 3 = 0) := by
  let q₀ : Vec3 := spatialProj4 p₀
  let t₀ : ℝ := p₀ 0
  have hp₀_eta : spacetimePoint4 t₀ q₀ = p₀ := spacetimePoint4_eta p₀
  obtain ⟨V_q0, V_z1, Ξ₃, Ψ₃_loc, hVq0_open, hVq0_sub, hq₀_Vq0, hVz1_open, h0_Vz1,
    hΞ₃_cd, hΨ₃_loc_cd, hmaps_Ξ₃, hmaps_Ψ₃_loc, hleft_loc, hright_loc,
    hΞ₃_q₀, hΨ₃_loc_0, hΞ₃_0_eq, hΞ₃_1_pderiv, hβ_raw_0⟩ :=
    exists_oriented_ergosurface_spatial_chart3 S hW_sub_open hW_sub_Q hp₀_ergo hq₀_sub
  let du_Ψ : Vec3 → Vec4 := fun w =>
    spacetimePoint4 0 (fun i => pderiv3 2 (fun y => Ψ₃_loc y i) w)
  let p_w : Vec3 → Vec4 := fun w => spacetimePoint4 0 (Ψ₃_loc w)
  let β_raw : Vec3 → ℝ := fun w => bilinForm4 (S.g (p_w w)) (stationaryVec4 (p_w w)) (du_Ψ w)
  let γ_raw : Vec3 → ℝ := fun w => quadForm4 (S.g (p_w w)) (du_Ψ w)
  let W_raw : Vec3 → ℝ := fun w => (β_raw w) ^ 2 - w 0 * γ_raw w
  have hdu_Ψ_cd : ContDiffOn ℝ (⊤ : ℕ∞) du_Ψ V_z1 := by
    rw [contDiffOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
    · exact contDiffOn_const
    · intro i; exact contDiffOn_pderiv3_top 2 hVz1_open (hΨ₃_loc_cd i)
  have hp_w_cd : ContDiffOn ℝ (⊤ : ℕ∞) p_w V_z1 :=
    contDiff_spacetimePoint4.comp_contDiffOn
      (contDiffOn_const.prodMk (contDiffOn_pi.mpr hΨ₃_loc_cd))
  have hp_w_maps : MapsTo p_w V_z1 (stationaryCylinder4 S.Ω₃) := fun w hw => by
    show spatialProj4 (spacetimePoint4 0 (Ψ₃_loc w)) ∈ S.Ω₃
    have hsp : spatialProj4 (spacetimePoint4 0 (Ψ₃_loc w)) = Ψ₃_loc w := by
      ext i; simp [spatialProj4]
    rw [hsp]; exact S.Q_sub_Ω₃ (hW_sub_Q (hVq0_sub (hmaps_Ψ₃_loc hw)))
  have hβ_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_raw V_z1 := by
    unfold β_raw bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_const.mul ((S.vacuum.smooth μ ν).comp hp_w_cd hp_w_maps)).mul
        (((coordCLM4 ν).contDiff).comp_contDiffOn hdu_Ψ_cd)
  have hγ_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) γ_raw V_z1 := by
    unfold γ_raw quadForm4 bilinForm4
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((((coordCLM4 μ).contDiff).comp_contDiffOn hdu_Ψ_cd).mul
        ((S.vacuum.smooth μ ν).comp hp_w_cd hp_w_maps)).mul
        (((coordCLM4 ν).contDiff).comp_contDiffOn hdu_Ψ_cd)
  have hW_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) W_raw V_z1 :=
    (hβ_raw_cd.pow 2).sub ((coordCLM3 0).contDiff.contDiffOn.mul hγ_raw_cd)
  have hW_raw_0 : 0 < W_raw 0 := by
    dsimp [W_raw]
    rw [zero_mul, sub_zero]; exact sq_pos_of_pos hβ_raw_0
  have hev_pos : ∀ᶠ w in 𝓝 (0 : Vec3), w ∈ V_z1 ∧ 0 < β_raw w ∧ 0 < W_raw w :=
    Filter.inter_mem (hVz1_open.mem_nhds h0_Vz1)
      (Filter.inter_mem
        (((hβ_raw_cd.continuousOn.continuousAt (hVz1_open.mem_nhds h0_Vz1)).tendsto |>
          tendsto_order.mp).1 0 hβ_raw_0)
        (((hW_raw_cd.continuousOn.continuousAt (hVz1_open.mem_nhds h0_Vz1)).tendsto |>
          tendsto_order.mp).1 0 hW_raw_0))
  obtain ⟨r_w, hr_w_pos, hball_w⟩ := Metric.eventually_nhds_iff.mp hev_pos
  let U_w : Set Vec3 := {w : Vec3 | |w 0| < r_w ∧ |w 1| < r_w ∧ |w 2| < r_w}
  have hUw_open : IsOpen U_w := isOpen_box3
  have h0_Uw : (0 : Vec3) ∈ U_w := by simp [U_w, hr_w_pos]
  have hUw_ball : ∀ w ∈ U_w, dist w 0 < r_w := by
    intro w hw
    rw [dist_zero_right, pi_norm_lt_iff hr_w_pos]
    intro i; rw [Real.norm_eq_abs]; fin_cases i
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
  have hUw_sub : U_w ⊆ V_z1 := fun w hw => (hball_w (hUw_ball w hw)).1
  have hβ_Uw_pos : ∀ w ∈ U_w, 0 < β_raw w := fun w hw => (hball_w (hUw_ball w hw)).2.1
  have hW_Uw_pos : ∀ w ∈ U_w, 0 < W_raw w := fun w hw => (hball_w (hUw_ball w hw)).2.2
  let F_Φ : Vec3 → ℝ := fun w => Real.sqrt (W_raw w)
  let F_K : Vec3 → ℝ := fun w => γ_raw w / (β_raw w + F_Φ w)
  have hF_Φ_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_Φ U_w := fun w hw =>
    (((hW_raw_cd.mono hUw_sub).contDiffAt (hUw_open.mem_nhds hw)).sqrt
      (ne_of_gt (hW_Uw_pos w hw))).contDiffWithinAt
  have hF_Φ_pos : ∀ w ∈ U_w, 0 < F_Φ w := fun w hw => Real.sqrt_pos.mpr (hW_Uw_pos w hw)
  have hF_K_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_K U_w :=
    (hγ_raw_cd.mono hUw_sub).div ((hβ_raw_cd.mono hUw_sub).add hF_Φ_cd)
      (fun w hw => ne_of_gt (add_pos (hβ_Uw_pos w hw) (hF_Φ_pos w hw)))
  obtain ⟨r_w1, K_fn, Φ_fn, hr_w1_pos, hr_w1_le, hK_fn_cd, hΦ_fn_cd, hK_fn_0, hΦ_fn_0, hp2_KΦ⟩ :=
    exists_flat_fiber_primitives3 hr_w_pos hF_K_cd hF_Φ_cd
  let B_w1 : Set Vec3 := {w : Vec3 | |w 0| < r_w1 ∧ |w 1| < r_w1 ∧ |w 2| < r_w1}
  have hBw1_open : IsOpen B_w1 := isOpen_box3
  have h0_Bw1 : (0 : Vec3) ∈ B_w1 := by simp [B_w1, hr_w1_pos]
  have hBw1_Uw : B_w1 ⊆ U_w := fun w hw =>
    ⟨by linarith only [hw.1, hr_w1_le, hr_w_pos],
     by linarith only [hw.2.1, hr_w1_le, hr_w_pos],
     by linarith only [hw.2.2, hr_w1_le, hr_w_pos]⟩
  have hp2_K_fn : ∀ w ∈ B_w1, pderiv3 2 K_fn w = F_K w := fun w hw => (hp2_KΦ w hw).1
  have hp2_Φ_fn : ∀ w ∈ B_w1, pderiv3 2 Φ_fn w = F_Φ w := fun w hw => (hp2_KΦ w hw).2
  -- Step 4: Invert `Θ₃(w) = ![w 0, w 1, Φ_fn w]` and assemble the global-in-`θ` 4D chart
  let Θ₃ : Vec3 → Vec3 := fun w => ![w 0, w 1, Φ_fn w]
  have hΘ₃_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Θ₃ w i) B_w1 := by
    intro i; fin_cases i
    · exact (coordCLM3 0).contDiff.contDiffOn
    · exact (coordCLM3 1).contDiff.contDiffOn
    · exact hΦ_fn_cd.contDiffOn
  have hΘ₃_0 : Θ₃ 0 = 0 := by
    ext i; fin_cases i
    · rfl
    · rfl
    · exact hΦ_fn_0
  have hdet_Θ₃ : IsUnit (jacMatrix3 Θ₃ 0).det := by
    rw [isUnit_iff_ne_zero]
    have h00 : jacMatrix3 Θ₃ 0 0 0 = 1 := pderiv3_coord_apply 0 0 0
    have h01 : jacMatrix3 Θ₃ 0 0 1 = 0 := pderiv3_coord_apply 1 0 0
    have h02 : jacMatrix3 Θ₃ 0 0 2 = 0 := pderiv3_coord_apply 2 0 0
    have h10 : jacMatrix3 Θ₃ 0 1 0 = 0 := pderiv3_coord_apply 0 1 0
    have h11 : jacMatrix3 Θ₃ 0 1 1 = 1 := pderiv3_coord_apply 1 1 0
    have h12 : jacMatrix3 Θ₃ 0 1 2 = 0 := pderiv3_coord_apply 2 1 0
    have h22 : jacMatrix3 Θ₃ 0 2 2 = F_Φ 0 := hp2_Φ_fn 0 h0_Bw1
    rw [Matrix.det_fin_three]
    simp only [h00, h01, h02, h10, h11, h12, h22]
    have hpos : 0 < F_Φ 0 := hF_Φ_pos 0 h0_Uw
    linarith only [hpos]
  obtain ⟨V_w2, V_y2, Θ₃_inv, hVw2_open, h0_Vw2, hVw2_sub,
    hVy2_open, h0_Vy2, hmaps_Θ, hmaps_Θ_inv, hleft_Θ, hright_Θ, _, hΘ₃_inv_cd⟩ :=
    exists_smooth_local_diffeo3 hBw1_open hΘ₃_cd h0_Bw1 hdet_Θ₃
  rw [hΘ₃_0] at h0_Vy2
  have hΘ_inv_0 : Θ₃_inv 0 = 0 := by
    have hl := hleft_Θ 0 h0_Vw2
    rwa [hΘ₃_0] at hl
  have hΘ_inv_coords01 : ∀ y ∈ V_y2, Θ₃_inv y 0 = y 0 ∧ Θ₃_inv y 1 = y 1 ∧
      Φ_fn (Θ₃_inv y) = y 2 := by
    intro y hy
    have hr := hright_Θ y hy
    exact ⟨congr_fun hr 0, congr_fun hr 1, congr_fun hr 2⟩
  obtain ⟨r_y2, hr_y2_pos, hball_Vy2⟩ := Metric.isOpen_iff.mp hVy2_open 0 h0_Vy2
  let δ_x : ℝ := r_y2 / 2
  let δ_ϕ : ℝ := r_y2 / 2
  have hδ_x_pos : 0 < δ_x := half_pos hr_y2_pos
  have hδ_ϕ_pos : 0 < δ_ϕ := half_pos hr_y2_pos
  let B_y : Set Vec3 := {y : Vec3 | |y 0| < δ_x ∧ |y 1| < δ_x ∧ |y 2| < δ_ϕ}
  have hBy_open : IsOpen B_y := isOpen_box3
  have h0_By : (0 : Vec3) ∈ B_y := by simp [B_y, hδ_x_pos, hδ_ϕ_pos]
  have hBy_sub : B_y ⊆ V_y2 := by
    intro y hy
    apply hball_Vy2
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff hr_y2_pos]
    intro i; rw [Real.norm_eq_abs]; fin_cases i
    · exact lt_trans hy.1 (half_lt_self hr_y2_pos)
    · exact lt_trans hy.2.1 (half_lt_self hr_y2_pos)
    · exact lt_trans hy.2.2 (half_lt_self hr_y2_pos)
  let V_q : Set Vec3 := {q ∈ V_q0 | Ξ₃ q ∈ V_w2 ∧ Θ₃ (Ξ₃ q) ∈ B_y}
  have hΞ₃_cont : ContinuousOn Ξ₃ V_q0 := continuousOn_pi.mpr fun i => (hΞ₃_cd i).continuousOn
  have hΘ₃_cont : Continuous Θ₃ := by
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (coordCLM3 0).continuous
    · exact (coordCLM3 1).continuous
    · exact hΦ_fn_cd.continuous
  have hVq_open : IsOpen V_q := by
    have h1 : IsOpen {q ∈ V_q0 | Ξ₃ q ∈ V_w2} := hΞ₃_cont.isOpen_inter_preimage hVq0_open hVw2_open
    have h2 : IsOpen {q ∈ V_q0 | Θ₃ (Ξ₃ q) ∈ B_y} :=
      (hΘ₃_cont.comp_continuousOn hΞ₃_cont).isOpen_inter_preimage hVq0_open hBy_open
    have hrw : V_q = {q ∈ V_q0 | Ξ₃ q ∈ V_w2} ∩ {q ∈ V_q0 | Θ₃ (Ξ₃ q) ∈ B_y} := by
      ext q; simp [V_q]
    rw [hrw]; exact h1.inter h2
  have hVq_sub : V_q ⊆ W_open_sub := fun _ hq => hVq0_sub hq.1
  have hq₀_Vq : q₀ ∈ V_q := by
    refine ⟨hq₀_Vq0, ?_, ?_⟩
    · rw [hΞ₃_q₀]; exact h0_Vw2
    · rw [hΞ₃_q₀, hΘ₃_0]; exact h0_By
  let U_z : Set Vec4 := flatChartBox4 δ_x δ_ϕ
  let U_p : Set Vec4 := stationaryCylinder4 V_q
  have hUz_open : IsOpen U_z := isOpen_flatChartBox4 δ_x δ_ϕ
  have hUp_open : IsOpen U_p := isOpen_stationaryCylinder4 hVq_open
  let proj43 : Vec4 → Vec3 := fun z => ![z 0, z 1, z 3]
  have hproj43_cd : ContDiff ℝ (⊤ : ℕ∞) proj43 := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_coord4 0
    · exact contDiff_coord4 1
    · exact contDiff_coord4 3
  have hmaps_proj43 : MapsTo proj43 U_z B_y := fun z hz => hz
  let w_of_z : Vec4 → Vec3 := fun z => Θ₃_inv (proj43 z)
  have hw_of_z_cd : ContDiffOn ℝ (⊤ : ℕ∞) w_of_z U_z :=
    (contDiffOn_pi.mpr hΘ₃_inv_cd).comp hproj43_cd.contDiffOn
      (fun z hz => hBy_sub (hmaps_proj43 hz))
  have hw_of_z_maps : MapsTo w_of_z U_z V_w2 :=
    fun z hz => hmaps_Θ_inv (hBy_sub (hmaps_proj43 hz))
  let Ψ_chart : Vec4 → Vec4 := fun z =>
    spacetimePoint4 (t₀ + z 2 - K_fn (w_of_z z)) (Ψ₃_loc (w_of_z z))
  let Ξ_chart : Vec4 → Vec4 := fun p =>
    let w := Ξ₃ (spatialProj4 p)
    ![w 0, w 1, (p 0 - t₀) + K_fn w, Φ_fn w]
  have hΨ_chart_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z := by
    have ht_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => t₀ + z 2 - K_fn (w_of_z z)) U_z :=
      (contDiffOn_const.add (contDiffOn_coord4 2 U_z)).sub (hK_fn_cd.comp_contDiffOn hw_of_z_cd)
    have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => Ψ₃_loc (w_of_z z)) U_z :=
      (contDiffOn_pi.mpr hΨ₃_loc_cd).comp hw_of_z_cd
        (fun z hz => hUw_sub (hBw1_Uw (hVw2_sub (hw_of_z_maps hz))))
    exact contDiff_spacetimePoint4.comp_contDiffOn (ht_cd.prodMk hq_cd)
  have hΞ_chart_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart U_p := by
    have hw_p_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4 => Ξ₃ (spatialProj4 p)) U_p :=
      (contDiffOn_pi.mpr hΞ₃_cd).comp contDiff_spatialProj4.contDiffOn (fun _ hp => hp.1)
    rw [contDiffOn_pi]; intro μ; fin_cases μ
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff).comp_contDiffOn hw_p_cd
    · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff).comp_contDiffOn hw_p_cd
    · exact ((contDiffOn_coord4 0 U_p).sub contDiffOn_const).add (hK_fn_cd.comp_contDiffOn hw_p_cd)
    · exact hΦ_fn_cd.comp_contDiffOn hw_p_cd
  have hmaps_Ψ_chart : MapsTo Ψ_chart U_z U_p := by
    intro z hz
    show spatialProj4 (Ψ_chart z) ∈ V_q
    have hsp : spatialProj4 (Ψ_chart z) = Ψ₃_loc (w_of_z z) := by
      ext i; simp [Ψ_chart, spatialProj4]
    rw [hsp]
    have hw2 : w_of_z z ∈ V_w2 := hw_of_z_maps hz
    have hw1 : w_of_z z ∈ V_z1 := hUw_sub (hBw1_Uw (hVw2_sub hw2))
    refine ⟨hmaps_Ψ₃_loc hw1, ?_, ?_⟩
    · rw [hright_loc _ hw1]; exact hw2
    · rw [hright_loc _ hw1, hright_Θ _ (hBy_sub (hmaps_proj43 hz))]
      exact hmaps_proj43 hz
  have hmaps_Ξ_chart : MapsTo Ξ_chart U_p U_z := by
    intro p hp
    have hby : Θ₃ (Ξ₃ (spatialProj4 p)) ∈ B_y := hp.2.2
    exact ⟨hby.1, hby.2.1, hby.2.2⟩
  have hleft_chart : ∀ z ∈ U_z, Ξ_chart (Ψ_chart z) = z := by
    intro z hz
    have hw2 : w_of_z z ∈ V_w2 := hw_of_z_maps hz
    have hw1 : w_of_z z ∈ V_z1 := hUw_sub (hBw1_Uw (hVw2_sub hw2))
    have hsp : spatialProj4 (Ψ_chart z) = Ψ₃_loc (w_of_z z) := by
      ext i; simp [Ψ_chart, spatialProj4]
    have hc01 := hΘ_inv_coords01 (proj43 z) (hBy_sub (hmaps_proj43 hz))
    dsimp [Ξ_chart]
    rw [hsp, hright_loc _ hw1]
    have hp0 : (Ψ_chart z) 0 = t₀ + z 2 - K_fn (w_of_z z) := rfl
    rw [hp0]
    ext μ; fin_cases μ
    · exact hc01.1
    · exact hc01.2.1
    · dsimp; ring
    · exact hc01.2.2
  have hright_chart : ∀ p ∈ U_p, Ψ_chart (Ξ_chart p) = p := by
    intro p hp
    have hw_eq : w_of_z (Ξ_chart p) = Ξ₃ (spatialProj4 p) := by
      have hpr : proj43 (Ξ_chart p) = Θ₃ (Ξ₃ (spatialProj4 p)) := by
        ext i; fin_cases i <;> rfl
      dsimp [w_of_z]
      rw [hpr, hleft_Θ _ hp.2.1]
    dsimp [Ψ_chart]
    rw [hw_eq, hleft_loc _ hp.1]
    have h2 : (Ξ_chart p) 2 = (p 0 - t₀) + K_fn (Ξ₃ (spatialProj4 p)) := rfl
    rw [h2]
    have ht_eq : t₀ + (p 0 - t₀ + K_fn (Ξ₃ (spatialProj4 p))) - K_fn (Ξ₃ (spatialProj4 p)) = p 0 := by
      ring
    rw [ht_eq, spacetimePoint4_eta]
  have hΨ_chart_0 : Ψ_chart 0 = p₀ := by
    have hpr0 : proj43 0 = 0 := by ext i; fin_cases i <;> rfl
    have hw0 : w_of_z 0 = 0 := by dsimp [w_of_z]; rw [hpr0, hΘ_inv_0]
    dsimp [Ψ_chart]
    rw [hw0, hK_fn_0, hΨ₃_loc_0]
    simpa using hp₀_eta
  have hΞ_chart_p₀ : Ξ_chart p₀ = 0 := by
    have h0_Uz : (0 : Vec4) ∈ U_z := by simp [U_z, flatChartBox4, hδ_x_pos, hδ_ϕ_pos]
    have hl := hleft_chart 0 h0_Uz
    rwa [hΨ_chart_0] at hl
  have hΞ0_eq : ∀ p ∈ U_p, Ξ_chart p 0 = killingNorm4 stationaryVec4 S.g p := by
    intro p hp
    have hqΩ : spatialProj4 p ∈ S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q (hVq_sub hp))
    change Ξ₃ (spatialProj4 p) 0 = killingNorm4 stationaryVec4 S.g p
    rw [hΞ₃_0_eq (spatialProj4 p) hp.1]
    have hp_eta : p = spacetimePoint4 (p 0) (spatialProj4 p) := (spacetimePoint4_eta p).symm
    conv_rhs => rw [hp_eta]
    exact (S.killingNorm_stationary_spacetimePoint4_eq hqΩ (p 0)).symm
  have hΞ1_pderiv : ∀ p ∈ U_p, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Ξ_chart y 1) p = twistOneForm4 S.g stationaryVec4 p μ := by
    intro p hp μ
    exact hΞ₃_1_pderiv p hp.1 μ
  have hΨ_shift : ∀ _z ∈ U_z, ∀ s : ℝ,
      Ψ_chart ![_z 0, _z 1, _z 2 + s, _z 3] = stationaryFlow4 s (Ψ_chart _z) := by
    intro z _ s
    have hpr : proj43 ![z 0, z 1, z 2 + s, z 3] = proj43 z := by ext i; fin_cases i <;> rfl
    have hw : w_of_z ![z 0, z 1, z 2 + s, z 3] = w_of_z z := by dsimp [w_of_z]; rw [hpr]
    ext μ; refine Fin.cases ?_ ?_ μ
    · dsimp [Ψ_chart, stationaryFlow4, spacetimePoint4]; rw [hw]; ring
    · intro i; simp [Ψ_chart, stationaryFlow4, spacetimePoint4, hw]
  have hjac_col2 : ∀ z ∈ U_z, ∀ μ : Fin 4,
      jacobianMat4 Ψ_chart z μ 2 = stationaryVec4 (Ψ_chart z) μ := by
    intro z hz μ
    unfold jacobianMat4
    simp only [Matrix.of_apply]
    have hΨ_d : DifferentiableAt ℝ (fun y => Ψ_chart y μ) z :=
      ((((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_chart_cd).contDiffAt
        (hUz_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    refine pderiv4_eq_of_hasDerivAt hΨ_d ?_
    have hfn : (fun s : ℝ => Ψ_chart (z + s • basisVec4 2) μ) =
        fun s : ℝ => stationaryFlow4 s (Ψ_chart z) μ := by
      ext s
      have hvec : z + s • basisVec4 2 = ![z 0, z 1, z 2 + s, z 3] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      rw [hvec, hΨ_shift z hz s]
    rw [hfn]
    refine Fin.cases ?_ ?_ μ
    · change HasDerivAt (fun s : ℝ => Ψ_chart z 0 + s) 1 0
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Ψ_chart z 0)
    · intro i
      change HasDerivAt (fun _ : ℝ => Ψ_chart z i.succ) 0 0
      exact hasDerivAt_const (0 : ℝ) (Ψ_chart z i.succ)
  have hdet_symm_neg : ∀ z ∈ U_z,
      IsUnit (jacobianMat4 Ψ_chart z).det ∧
      (pullbackSym2_4 Ψ_chart S.g z).IsSymm ∧
      (pullbackSym2_4 Ψ_chart S.g z).det < 0 := by
    intro z hz
    have hp : Ψ_chart z ∈ U_p := hmaps_Ψ_chart hz
    have hpΩ : Ψ_chart z ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q (hVq_sub hp))
    have hlor : IsLorentzianMatrix4 (S.g (Ψ_chart z)) := S.vacuum.lorentzian (Ψ_chart z) hpΩ
    have hΨ_dz : DifferentiableAt ℝ Ψ_chart z :=
      ((hΨ_chart_cd.contDiffAt (hUz_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hΞ_dp : DifferentiableAt ℝ Ξ_chart (Ψ_chart z) :=
      ((hΞ_chart_cd.contDiffAt (hUp_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hJ_mul : jacobianMat4 Ξ_chart (Ψ_chart z) * jacobianMat4 Ψ_chart z = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hΞa_dp : DifferentiableAt ℝ (fun y => Ξ_chart y a) (Ψ_chart z) :=
        ((coordCLM4 a).hasFDerivAt.comp (Ψ_chart z) hΞ_dp.hasFDerivAt).differentiableAt
      have hc := pderiv4_comp_vec4 hΞa_dp hΨ_dz b
      have hev : (fun y => Ξ_chart (Ψ_chart y) a) =ᶠ[𝓝 z] fun y => y a := by
        filter_upwards [hUz_open.mem_nhds hz] with y hy
        rw [hleft_chart y hy]
      rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_coord b a z] at hc
      simpa [jacobianMat4, eq_comm] using hc.symm
    have hdet_prod : (jacobianMat4 Ξ_chart (Ψ_chart z)).det * (jacobianMat4 Ψ_chart z).det = 1 := by
      rw [← Matrix.det_mul, hJ_mul, Matrix.det_one]
    have hJ_ne : (jacobianMat4 Ψ_chart z).det ≠ 0 :=
      right_ne_zero_of_mul_eq_one hdet_prod
    refine ⟨isUnit_iff_ne_zero.mpr hJ_ne, ?_, ?_⟩
    · unfold pullbackSym2_4 Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hlor.symm]
      simp [Matrix.mul_assoc]
    · unfold pullbackSym2_4
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hJ2 : 0 < (jacobianMat4 Ψ_chart z).det ^ 2 := sq_pos_of_ne_zero hJ_ne
      nlinarith [hlor.det_neg, hJ2]
  have hg_theta_indep : ∀ z ∈ U_z, ∀ θ : ℝ,
      pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, θ, z 3] =
        pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, 0, z 3] := by
    intro z hz θ
    let zθ : Vec4 := ![z 0, z 1, θ, z 3]
    let z0 : Vec4 := ![z 0, z 1, 0, z 3]
    have hz0_Uz : z0 ∈ U_z := hz
    have hzθ_Uz : zθ ∈ U_z := hz
    have hJ_eq : jacobianMat4 Ψ_chart zθ = jacobianMat4 Ψ_chart z0 := by
      let sh : Vec4 → Vec4 := fun y => ![y 0, y 1, y 2 - θ, y 3]
      have hsh_cd : ContDiff ℝ (⊤ : ℕ∞) sh := by
        rw [contDiff_pi]; intro ν; fin_cases ν
        · exact contDiff_coord4 0
        · exact contDiff_coord4 1
        · exact (contDiff_coord4 2).sub contDiff_const
        · exact contDiff_coord4 3
      have hsh_d : DifferentiableAt ℝ sh zθ :=
        (hsh_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
      have hsh_zθ : sh zθ = z0 := by
        ext ν; fin_cases ν <;> simp [sh, zθ, z0]
      have hJ_sh : ∀ c b : Fin 4, jacobianMat4 sh zθ c b = if c = b then 1 else 0 := by
        intro c b
        unfold jacobianMat4; simp only [Matrix.of_apply]
        fin_cases c
        · exact pderiv4_coord b 0 zθ
        · exact pderiv4_coord b 1 zθ
        · change pderiv4 b (fun y : Vec4 => y 2 - θ) zθ = if (2 : Fin 4) = b then 1 else 0
          rw [pderiv4_sub (differentiableAt_coord4 2 zθ) (differentiableAt_const θ) b,
              pderiv4_const, sub_zero]
          exact pderiv4_coord b 2 zθ
        · exact pderiv4_coord b 3 zθ
      have hΨ0_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun y => Ψ_chart y μ) (sh zθ) := by
        rw [hsh_zθ]
        exact fun μ =>
          ((((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_chart_cd).contDiffAt
            (hUz_open.mem_nhds hz0_Uz)).of_le (by simp)).differentiableAt one_ne_zero
      have hcomp_pderiv : ∀ μ a : Fin 4,
          pderiv4 a (fun y => Ψ_chart (sh y) μ) zθ = pderiv4 a (fun y => Ψ_chart y μ) z0 := by
        intro μ a
        rw [pderiv4_comp_vec4 (hΨ0_d μ) hsh_d a, hsh_zθ]
        simp [hJ_sh]
      ext m a
      unfold jacobianMat4; simp only [Matrix.of_apply]
      have hsh_ev : (fun y : Vec4 => Ψ_chart y m) =ᶠ[𝓝 zθ]
          fun y : Vec4 => stationaryFlow4 θ (Ψ_chart (sh y)) m := by
        filter_upwards [hUz_open.mem_nhds hzθ_Uz] with y hy
        have hy_sub : sh y ∈ U_z := hy
        have h1 := hΨ_shift (sh y) hy_sub θ
        have hy_eta : (![(sh y) 0, (sh y) 1, (sh y) 2 + θ, (sh y) 3] : Vec4) = y := by
          ext ν; fin_cases ν <;> simp [sh]
        rw [hy_eta] at h1
        exact congr_fun h1 m
      rw [pderiv4_eq_of_eventuallyEq hsh_ev a]
      refine Fin.cases ?_ ?_ m
      · change pderiv4 a (fun y : Vec4 => Ψ_chart (sh y) 0 + θ) zθ = _
        have hd0 : DifferentiableAt ℝ (fun y : Vec4 => Ψ_chart (sh y) 0) zθ :=
          ((hΨ0_d 0).hasFDerivAt.comp zθ hsh_d.hasFDerivAt).differentiableAt
        rw [pderiv4_add hd0 (differentiableAt_const θ) a, pderiv4_const, add_zero]
        exact hcomp_pderiv 0 a
      · intro i
        change pderiv4 a (fun y : Vec4 => Ψ_chart (sh y) i.succ) zθ = _
        exact hcomp_pderiv i.succ a
    have hmet_eq : S.g (Ψ_chart zθ) = S.g (Ψ_chart z0) := by
      have hsh : zθ = ![z0 0, z0 1, z0 2 + θ, z0 3] := by
        ext ν; fin_cases ν <;> simp [zθ, z0]
      rw [hsh, hΨ_shift z0 hz0_Uz θ]
      have hp0_Ω : Ψ_chart z0 ∈ stationaryCylinder4 S.Ω₃ :=
        S.Q_sub_Ω₃ (hW_sub_Q (hVq_sub (hmaps_Ψ_chart hz0_Uz)))
      exact S.metric_stationaryFlow4_eq hp0_Ω θ
    unfold pullbackSym2_4
    rw [hJ_eq, hmet_eq]
  have hfiber_block : ∀ z ∈ U_z,
      pullbackSym2_4 Ψ_chart S.g z 2 2 = z 0 ∧
      pullbackSym2_4 Ψ_chart S.g z 2 3 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 2 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 3 = 0 := by
    intro z hz
    let y : Vec3 := proj43 z
    have hy_By : y ∈ B_y := hmaps_proj43 hz
    have hy_Vy2 : y ∈ V_y2 := hBy_sub hy_By
    let w : Vec3 := w_of_z z
    have hw_Vw2 : w ∈ V_w2 := hw_of_z_maps hz
    have hw_Bw1 : w ∈ B_w1 := hVw2_sub hw_Vw2
    have hw_Uw : w ∈ U_w := hBw1_Uw hw_Bw1
    have hw_Vz1 : w ∈ V_z1 := hUw_sub hw_Uw
    have hc01 := hΘ_inv_coords01 y hy_Vy2
    have hw0_eq : w 0 = z 0 := hc01.1
    have hp_z : Ψ_chart z ∈ U_p := hmaps_Ψ_chart hz
    have hq_w_Ω : Ψ₃_loc w ∈ S.Ω₃ :=
      S.Q_sub_Ω₃ (hW_sub_Q (hVq0_sub (hmaps_Ψ₃_loc hw_Vz1)))
    have hmet_pw : S.g (Ψ_chart z) = S.g (p_w w) := by
      dsimp [Ψ_chart, p_w]
      exact S.metric_spacetimePoint4_eq hq_w_Ω (t₀ + z 2 - K_fn w)
    have hcol2_vec : (fun μ => jacobianMat4 Ψ_chart z μ 2) = stationaryVec4 (p_w w) := by
      ext μ; rw [hjac_col2 z hz μ]; rfl
    -- Compute `u_ϕ = pderiv3 2 (fun v => Θ₃_inv v 2) y = (F_Φ w)⁻¹`
    let u_ϕ : ℝ := pderiv3 2 (fun v => Θ₃_inv v 2) y
    have hu_ϕ_eq : u_ϕ = (F_Φ w)⁻¹ := by
      have hΘ_inv_dy : ∀ j : Fin 3, DifferentiableAt ℝ (fun v => Θ₃_inv v j) y := fun j =>
        (((hΘ₃_inv_cd j).contDiffAt (hVy2_open.mem_nhds hy_Vy2)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hΦ_dw : DifferentiableAt ℝ Φ_fn w :=
        ((hΦ_fn_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero)
      have hc := pderiv3_comp_vec3 (F := Φ_fn) (Ψ := Θ₃_inv) (z := y) hΦ_dw hΘ_inv_dy 2
      have hev0 : (fun v => Θ₃_inv v 0) =ᶠ[𝓝 y] fun v => v 0 := by
        filter_upwards [hVy2_open.mem_nhds hy_Vy2] with v hv
        exact (hΘ_inv_coords01 v hv).1
      have hev1 : (fun v => Θ₃_inv v 1) =ᶠ[𝓝 y] fun v => v 1 := by
        filter_upwards [hVy2_open.mem_nhds hy_Vy2] with v hv
        exact (hΘ_inv_coords01 v hv).2.1
      have hev_Φ : (fun v => Φ_fn (Θ₃_inv v)) =ᶠ[𝓝 y] fun v => v 2 := by
        filter_upwards [hVy2_open.mem_nhds hy_Vy2] with v hv
        exact (hΘ_inv_coords01 v hv).2.2
      have hj02 : jacMatrix3 Θ₃_inv y 0 2 = 0 := by
        unfold jacMatrix3; simp only [Matrix.of_apply]
        rw [pderiv3_eq_of_eventuallyEq hev0 2, pderiv3_coord_apply 2 0 y]
        simp
      have hj12 : jacMatrix3 Θ₃_inv y 1 2 = 0 := by
        unfold jacMatrix3; simp only [Matrix.of_apply]
        rw [pderiv3_eq_of_eventuallyEq hev1 2, pderiv3_coord_apply 2 1 y]
        simp
      have hp_rhs : pderiv3 2 (fun v : Vec3 => v 2) y = 1 := by
        rw [pderiv3_coord_apply 2 2 y]; simp
      rw [pderiv3_eq_of_eventuallyEq hev_Φ 2, hp_rhs] at hc
      change (1 : ℝ) = ∑ i : Fin 3, jacMatrix3 Θ₃_inv y i 2 * pderiv3 i Φ_fn w at hc
      simp only [Fin.sum_univ_three, hj02, hj12, zero_mul, zero_add] at hc
      change (1 : ℝ) = u_ϕ * pderiv3 2 Φ_fn w at hc
      rw [hp2_Φ_fn w hw_Bw1] at hc
      have hne : F_Φ w ≠ 0 := ne_of_gt (hF_Φ_pos w hw_Uw)
      exact eq_inv_of_mul_eq_one_left hc.symm
    -- Compute column `3` of `jacobianMat4 Ψ_chart z`: `u_ϕ • (-F_K w • T + du_Ψ w)`
    have hcol3_vec : (fun μ => jacobianMat4 Ψ_chart z μ 3) =
        u_ϕ • (-(F_K w) • stationaryVec4 (p_w w) + du_Ψ w) := by
      have hw_d3 : ∀ j : Fin 3,
          HasDerivAt (fun s : ℝ => w_of_z (z + s • basisVec4 3) j)
            (if j = 2 then u_ϕ else 0) 0 := by
        intro j
        have hfn : (fun s : ℝ => w_of_z (z + s • basisVec4 3) j) =
            fun s : ℝ => Θ₃_inv (y + s • basisVec3 2) j := by
          ext s; dsimp [w_of_z]
          have hpr : proj43 (z + s • basisVec4 3) = y + s • basisVec3 2 := by
            ext k; fin_cases k <;> simp [proj43, y, basisVec4_apply, basisVec3_apply]
          rw [hpr]
        rw [hfn]
        have hγ_y : ∀ k : Fin 3,
            HasDerivAt (fun s : ℝ => (y + s • basisVec3 2) k) (basisVec3 2 k) 0 := by
          intro k
          have hfnk : (fun s : ℝ => (y + s • basisVec3 2) k) =
              fun s : ℝ => y k + s * basisVec3 2 k := by
            ext s; simp [smul_eq_mul]
          rw [hfnk]
          simpa only [one_mul] using
            ((hasDerivAt_id' (0 : ℝ)).mul_const (basisVec3 2 k)).const_add (y k)
        have hΘj_d : DifferentiableAt ℝ (fun v => Θ₃_inv v j) (y + (0 : ℝ) • basisVec3 2) := by
          rw [zero_smul, add_zero]
          exact (((hΘ₃_inv_cd j).contDiffAt (hVy2_open.mem_nhds hy_Vy2)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hc := hasDerivAt_comp_vec3 hΘj_d hγ_y
        simp only [zero_smul, add_zero] at hc
        have hdir : dirDeriv3 (fun v => Θ₃_inv v j) y (basisVec3 2) =
            pderiv3 2 (fun v => Θ₃_inv v j) y := by
          unfold dirDeriv3
          rw [Fin.sum_univ_three]
          simp [basisVec3_apply]
        rw [hdir] at hc
        fin_cases j
        · have hev0 : (fun v => Θ₃_inv v 0) =ᶠ[𝓝 y] fun v => v 0 := by
            filter_upwards [hVy2_open.mem_nhds hy_Vy2] with v hv
            exact (hΘ_inv_coords01 v hv).1
          have hp0 : pderiv3 2 (fun v => Θ₃_inv v 0) y = 0 := by
            rw [pderiv3_eq_of_eventuallyEq hev0 2, pderiv3_coord_apply 2 0 y]; simp
          simpa [hp0] using hc
        · have hev1 : (fun v => Θ₃_inv v 1) =ᶠ[𝓝 y] fun v => v 1 := by
            filter_upwards [hVy2_open.mem_nhds hy_Vy2] with v hv
            exact (hΘ_inv_coords01 v hv).2.1
          have hp1 : pderiv3 2 (fun v => Θ₃_inv v 1) y = 0 := by
            rw [pderiv3_eq_of_eventuallyEq hev1 2, pderiv3_coord_apply 2 1 y]; simp
          simpa [hp1] using hc
        · simpa [u_ϕ] using hc
      ext μ
      unfold jacobianMat4; simp only [Matrix.of_apply]
      have hΨμ_d : DifferentiableAt ℝ (fun v => Ψ_chart v μ) z :=
        ((((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_chart_cd).contDiffAt
          (hUz_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      refine pderiv4_eq_of_hasDerivAt hΨμ_d ?_
      refine Fin.cases ?_ ?_ μ
      · have hK_dw : DifferentiableAt ℝ K_fn (w_of_z (z + (0 : ℝ) • basisVec4 3)) := by
          rw [zero_smul, add_zero]
          exact (hK_fn_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
        have hcK := hasDerivAt_comp_vec3 hK_dw hw_d3
        simp only [zero_smul, add_zero] at hcK
        have hfn0 : (fun s : ℝ => Ψ_chart (z + s • basisVec4 3) 0) =
            fun s : ℝ => (t₀ + z 2) - K_fn (w_of_z (z + s • basisVec4 3)) := by
          ext s; dsimp [Ψ_chart, spacetimePoint4]; ring
        rw [hfn0]
        refine (hcK.const_sub (t₀ + z 2)).congr_deriv ?_
        unfold dirDeriv3
        change -(∑ j : Fin 3, (if j = 2 then u_ϕ else 0) * pderiv3 j K_fn w) =
          u_ϕ * (-F_K w * 1 + 0)
        rw [Fin.sum_univ_three, hp2_K_fn w hw_Bw1]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp only [h02, h12, ↓reduceIte, zero_mul, zero_add]
        ring
      · intro i
        have hΨi_dw : DifferentiableAt ℝ (fun v => Ψ₃_loc v i)
            (w_of_z (z + (0 : ℝ) • basisVec4 3)) := by
          rw [zero_smul, add_zero]
          exact (((hΨ₃_loc_cd i).contDiffAt (hVz1_open.mem_nhds hw_Vz1)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hcΨ := hasDerivAt_comp_vec3 hΨi_dw hw_d3
        simp only [zero_smul, add_zero] at hcΨ
        refine hcΨ.congr_deriv ?_
        unfold dirDeriv3
        change (∑ j : Fin 3, (if j = 2 then u_ϕ else 0) * pderiv3 j (fun v => Ψ₃_loc v i) w) =
          u_ϕ * (-F_K w * 0 + pderiv3 2 (fun v => Ψ₃_loc v i) w)
        rw [Fin.sum_univ_three]
        have h02 : (0 : Fin 3) ≠ 2 := by decide
        have h12 : (1 : Fin 3) ≠ 2 := by decide
        simp only [h02, h12, ↓reduceIte, zero_mul, zero_add]
        ring
    have hpb_bilin : ∀ a b : Fin 4,
        pullbackSym2_4 Ψ_chart S.g z a b =
          bilinForm4 (S.g (p_w w))
            (fun μ => jacobianMat4 Ψ_chart z μ a)
            (fun ν => jacobianMat4 Ψ_chart z ν b) := by
      intro a b
      rw [pullbackSym2_4_apply, hmet_pw]
      rfl
    have hgTT_w : bilinForm4 (S.g (p_w w)) (stationaryVec4 (p_w w)) (stationaryVec4 (p_w w)) = z 0 := by
      change killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (Ψ₃_loc w)) = z 0
      rw [← hΞ₃_0_eq (Ψ₃_loc w) (hmaps_Ψ₃_loc hw_Vz1), hright_loc w hw_Vz1, hw0_eq]
    have h22 : pullbackSym2_4 Ψ_chart S.g z 2 2 = z 0 := by
      rw [hpb_bilin 2 2, hcol2_vec, hgTT_w]
    have hF_Φ_ne : F_Φ w ≠ 0 := ne_of_gt (hF_Φ_pos w hw_Uw)
    have hden_ne : β_raw w + F_Φ w ≠ 0 :=
      ne_of_gt (add_pos (hβ_Uw_pos w hw_Uw) (hF_Φ_pos w hw_Uw))
    have hsq_Φ : (F_Φ w) ^ 2 = (β_raw w) ^ 2 - z 0 * γ_raw w := by
      dsimp [F_Φ]
      rw [Real.sq_sqrt (le_of_lt (hW_Uw_pos w hw_Uw))]
      dsimp [W_raw]; rw [hw0_eq]
    have h23 : pullbackSym2_4 Ψ_chart S.g z 2 3 = 1 := by
      rw [hpb_bilin 2 3, hcol2_vec, hcol3_vec, bilinForm4_smul_right,
          bilinForm4_add_right, bilinForm4_smul_right, hgTT_w]
      change u_ϕ * (-F_K w * z 0 + β_raw w) = 1
      rw [hu_ϕ_eq]
      dsimp [F_K]
      field_simp [hF_Φ_ne, hden_ne]
      nlinarith [hsq_Φ]
    have h32 : pullbackSym2_4 Ψ_chart S.g z 3 2 = 1 := by
      have hsym := (hdet_symm_neg z hz).2.1
      have h := congr_fun (congr_fun hsym 2) 3
      simpa [Matrix.transpose_apply, h23] using h
    have h33 : pullbackSym2_4 Ψ_chart S.g z 3 3 = 0 := by
      have hlor_pw : IsLorentzianMatrix4 (S.g (p_w w)) :=
        S.vacuum.lorentzian (p_w w) (hp_w_maps hw_Vz1)
      rw [hpb_bilin 3 3, hcol3_vec, bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_add_left, bilinForm4_add_right, bilinForm4_add_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_smul_left, bilinForm4_smul_right,
          bilinForm4_symm hlor_pw.symm (du_Ψ w) (stationaryVec4 (p_w w)), hgTT_w]
      change u_ϕ * (u_ϕ * ((-F_K w * (-F_K w * z 0) + -F_K w * β_raw w) +
        (-F_K w * β_raw w + γ_raw w))) = 0
      suffices hnum0 : (-F_K w * (-F_K w * z 0) + -F_K w * β_raw w) +
          (-F_K w * β_raw w + γ_raw w) = 0 by
        rw [hnum0, mul_zero, mul_zero]
      dsimp [F_K]
      field_simp [hden_ne]
      rw [show γ_raw w * (γ_raw w * z 0 + -(β_raw w * (β_raw w + F_Φ w)) +
            (β_raw w + F_Φ w) * (-β_raw w + (β_raw w + F_Φ w))) =
          γ_raw w * (F_Φ w ^ 2 - (β_raw w ^ 2 - z 0 * γ_raw w)) by ring,
          hsq_Φ]
      ring
    exact ⟨h22, h23, h32, h33⟩
  exact ⟨δ_x, δ_ϕ, V_q, Ψ_chart, Ξ_chart, hδ_x_pos, hδ_ϕ_pos, hVq_open, hVq_sub, hq₀_Vq,
    hΨ_chart_cd, hΞ_chart_cd, hmaps_Ψ_chart, hmaps_Ξ_chart, hleft_chart, hright_chart,
    hΨ_chart_0, hΞ_chart_p₀, hΞ0_eq, hΞ1_pderiv, hΨ_shift, hjac_col2,
    hdet_symm_neg, hg_theta_indep, hfiber_block⟩

end TruthMines.DegenerateErgoregionKillingExtension
