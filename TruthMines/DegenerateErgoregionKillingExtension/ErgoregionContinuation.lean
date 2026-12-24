module

public import TruthMines.DegenerateErgoregionKillingExtension.CollarNullConvexity
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionOpticalBounds4
public import TruthMines.DegenerateErgoregionKillingExtension.ErgoregionPhotonSurface4

/-!
# Global Smooth (`C^∞`) Ergoregion and Ergosurface Rotational Killing Extension under `NT`

Adapts Subsection 5.1 (Theorem 1.2) and the ergosurface-crossing first step of Proposition 5.2 of
Radu (`arXiv:2609.23872v3`, pages 48–53) to rotating degenerate (`κ = 0`) horizons for any smooth
(`C^∞`, non-analytic) 4D stationary pure-vacuum exterior `S : RotatingDegenerateVacuumExterior4`
equipped with a validated degenerate (`κ = 0`) collar convexity package
`P : DegenerateCollarConvexityPackage4 S`:

* **Flat-Fiber `(g(T, T), ψ)` Ergosurface Reflection (`ergosurface_boundary_null_geodesic_reflection4`,
  Radu Lemma 5.1)**:
  Constructs local flat-fiber coordinates `(x⁰, x¹, θ, ϕ)` around any contact point
  `p₀ ∈ π⁻¹(∂H) ∩ E₀` in which `x⁰ = g(T, T)`, `x¹ = ψ - ψ(p₀)`, `T = ∂_θ`, and the `2D` fiber
  metric takes the canonical null-normalized form `G(x) = !![x⁰, 1; 1, 0]` (`W[T, ∂_ϕ] ≡ 1`);
  proves product invariance `U_H ∩ {x⁰ > 0} = O × P` and the boundary closure identities
  `∂_ϕ σ = 0`, `∂_ϕ ω^ϕ = -α(x)`, `Ω^ϕ_{01} = 0` from Killing invariance and Papapetrou–Carter
  circularity; and reflects the reduced `5`-component geodesic ODE `(x(τ), -v(-τ), ℓ(-τ))` across
  `τ = 0` to continue `(γ, v)` inside `π⁻¹(∂H)` past `s₀`.
* **Vacuity of `H ∩ {g(T, T) > 0}` and `2π`-Periodic Ergosurface Extension**:
  Combines Proposition 4.2, Lemma 5.1, and Lemma 3.3(ii) (`NT` compact length bound) to prove
  `H ∩ S.openErgoregion3 = ∅` (`P.C_plus ∪ S.openErgoregion3 = extDomain3 S P H`), then applies
  strict `T`-null convexity of `-g(T, T)` across `E₀ \ C₊` and `compact_slice_periodic_killing_extension`
  to extend `(Z, Φ)` across a connected stationary open neighborhood of `S.closedErgoregion`,
  yielding global local-timelike Killing coverage on `S.exteriorDomain`.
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
private lemma null_orth_spacelike_pair_orth_collinear4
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
private lemma ergosurface_geod_collinear_and_strict_pos_near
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
private def flatChartBox4 (δ_x δ_ϕ : ℝ) : Set Vec4 :=
  {z : Vec4 | |z 0| < δ_x ∧ |z 1| < δ_x ∧ |z 3| < δ_ϕ}

private lemma isOpen_flatChartBox4 (δ_x δ_ϕ : ℝ) : IsOpen (flatChartBox4 δ_x δ_ϕ) := by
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
private lemma exists_ergosurface_flat_fiber_chart4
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

/-- `8D` first-order affine geodesic ODE vector field `(x, v) ↦ (v, -Γ(x)(v, v))`. -/
private def affGeodVec8 (g : Sym2Field4) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  pack44 (unpackV44 z)
    (fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 g (unpackX44 z) σ μ ν * unpackV44 z μ * unpackV44 z ν)

private lemma contDiffOn_affGeodVec8 (S : RotatingDegenerateVacuumExterior4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (affGeodVec8 S.g)
      {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Ω₃} := by
  let U8 : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  have hΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hdet : ∀ x ∈ stationaryCylinder4 S.Ω₃, (S.g x).det ≠ 0 :=
    fun x hx => ne_of_lt (S.vacuum.lorentzian x hx).det_neg
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) unpackX44 U8 := contDiff_unpackX44.contDiffOn
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) unpackV44 U8 := contDiff_unpackV44.contDiffOn
  have hmapsX : MapsTo unpackX44 U8 (stationaryCylinder4 S.Ω₃) := fun _ hz => hz
  have hchris : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => christoffel4 S.g (unpackX44 z) σ μ ν) U8 :=
    fun σ μ ν => (contDiffOn_christoffel4 hΩ_open S.vacuum.smooth hdet σ μ ν).comp hX hmapsX
  have hvc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Fin 8 → ℝ => unpackV44 z μ) U8 :=
    fun μ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff.comp
      contDiff_unpackV44).contDiffOn
  have hacc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : Fin 8 → ℝ => fun σ : Fin 4 =>
        -∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (unpackX44 z) σ μ ν * unpackV44 z μ * unpackV44 z ν) U8 := by
    refine contDiffOn_pi.mpr fun σ => ?_
    exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      ((hchris σ μ ν).mul (hvc μ)).mul (hvc ν)).neg
  exact contDiff_pack44.comp_contDiffOn (hV.prodMk hacc)

/-- Local smooth (`C^∞`) affine geodesic reparametrization of a Euclidean-arclength geodesic
`(γ_ext, v_ext)` around `s₀ ∈ (a, s₀ + ε)`. -/
private lemma exists_affine_reparam_of_euclidGeod_near
    (S : RotatingDegenerateVacuumExterior4)
    {a s₀ ε : ℝ} (has₀ : a < s₀) (hε_pos : 0 < ε)
    {γ_ext v_ext : ℝ → Vec4}
    (hext_Q : ∀ s ∈ Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q)
    (hext_γ_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4, HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s)
    (hext_v_hd : ∀ s ∈ Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s)
    (hv₀_unit : euclidSq4 (v_ext s₀) = 1) :
    ∃ (τ₁ δ₁ : ℝ) (γ_aff X_aff : ℝ → Vec4) (τ_of_s : ℝ → ℝ),
      0 < τ₁ ∧ 0 < δ₁ ∧ δ₁ < ε ∧ a < s₀ - δ₁ ∧
      ContDiff ℝ (⊤ : ℕ∞) γ_aff ∧
      ContDiff ℝ (⊤ : ℕ∞) X_aff ∧
      ContDiff ℝ (⊤ : ℕ∞) τ_of_s ∧
      γ_aff 0 = γ_ext s₀ ∧ X_aff 0 = v_ext s₀ ∧ τ_of_s s₀ = 0 ∧
      StrictMonoOn τ_of_s (Icc (s₀ - δ₁) (s₀ + δ₁)) ∧
      (∀ τ ∈ Icc (-τ₁) τ₁,
        γ_aff τ ∈ stationaryCylinder4 S.Q ∧
        (∀ μ : Fin 4, HasDerivAt (fun r => γ_aff r μ) (X_aff τ μ) τ) ∧
        (∀ σ : Fin 4, HasDerivAt (fun r => X_aff r σ)
          (-∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) τ)) ∧
      (∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
        γ_ext s = γ_aff (τ_of_s s) ∧
        ∃ c : ℝ, 0 < c ∧ X_aff (τ_of_s s) = c • v_ext s) ∧
      (∀ τ ∈ Icc (-τ₁) 0, ∃ s ∈ Icc (s₀ - δ₁) s₀,
        τ_of_s s = τ ∧ (τ < 0 → s < s₀)) ∧
      (∃ δ_out ∈ Ioo 0 δ₁, ∀ s ∈ Ioo s₀ (s₀ + δ_out), τ_of_s s ∈ Ioo 0 τ₁) ∧
      (∀ {τ₂ : ℝ}, 0 ≤ τ₂ → τ₂ ≤ τ₁ →
        ∀ (γ₂ X₂ : ℝ → Vec4),
          (∀ τ ∈ Icc 0 τ₂, γ₂ τ ∈ stationaryCylinder4 S.Ω₃) →
          (∀ τ ∈ Icc 0 τ₂, ∀ μ : Fin 4, HasDerivAt (fun r => γ₂ r μ) (X₂ τ μ) τ) →
          (∀ τ ∈ Icc 0 τ₂, ∀ σ : Fin 4, HasDerivAt (fun r => X₂ r σ)
            (-∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ₂ τ) σ μ ν * X₂ τ μ * X₂ τ ν) τ) →
          γ₂ 0 = γ_ext s₀ → X₂ 0 = v_ext s₀ →
          ∀ τ ∈ Icc 0 τ₂, γ_aff τ = γ₂ τ) := by
  have hs₀_Ioo : s₀ ∈ Ioo a (s₀ + ε) := ⟨has₀, lt_add_of_pos_right s₀ hε_pos⟩
  let p₀ : Vec4 := γ_ext s₀
  let v₀ : Vec4 := v_ext s₀
  have hp₀_Q : p₀ ∈ stationaryCylinder4 S.Q := hext_Q s₀ hs₀_Ioo
  let U8_Ω : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Ω₃}
  let U8_Q : Set (Fin 8 → ℝ) := {z | unpackX44 z ∈ stationaryCylinder4 S.Q}
  have hU8Ω_open : IsOpen U8_Ω :=
    (isOpen_stationaryCylinder4 S.isOpen_Ω₃).preimage contDiff_unpackX44.continuous
  have hU8Q_open : IsOpen U8_Q :=
    (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
  have hU8Q_sub : U8_Q ⊆ U8_Ω := fun _ hz => S.Q_sub_Ω₃ hz
  have hz₀_U8Q : pack44 p₀ v₀ ∈ U8_Q := by
    show unpackX44 (pack44 p₀ v₀) ∈ stationaryCylinder4 S.Q
    rw [unpackX44_pack44]; exact hp₀_Q
  obtain ⟨V8, F8_cut, Φ8_cut, hV8_open, hK8_V8, hV8_sub, _, hF8_eq, hΦ8_cd, hΦ8_0, _, hΦ8_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU8Q_open (isCompact_singleton (x := pack44 p₀ v₀))
      (singleton_subset_iff.mpr hz₀_U8Q) ((contDiffOn_affGeodVec8 S).mono hU8Q_sub)
  have hz₀_V8 : pack44 p₀ v₀ ∈ V8 := hK8_V8 (mem_singleton _)
  let γ8 : ℝ → Fin 8 → ℝ := fun τ => Φ8_cut τ (pack44 p₀ v₀)
  have hγ8_cd : ContDiff ℝ (⊤ : ℕ∞) γ8 := hΦ8_cd.comp (contDiff_id.prodMk contDiff_const)
  let γ_aff : ℝ → Vec4 := fun τ => unpackX44 (γ8 τ)
  let X_aff : ℝ → Vec4 := fun τ => unpackV44 (γ8 τ)
  have hγ_aff_cd : ContDiff ℝ (⊤ : ℕ∞) γ_aff := contDiff_unpackX44.comp hγ8_cd
  have hX_aff_cd : ContDiff ℝ (⊤ : ℕ∞) X_aff := contDiff_unpackV44.comp hγ8_cd
  have hγ_aff_0 : γ_aff 0 = p₀ := by dsimp [γ_aff, γ8]; rw [hΦ8_0, unpackX44_pack44]
  have hX_aff_0 : X_aff 0 = v₀ := by dsimp [X_aff, γ8]; rw [hΦ8_0, unpackV44_pack44]
  have haff_ode : ∀ τ : ℝ, γ8 τ ∈ V8 →
      γ_aff τ ∈ stationaryCylinder4 S.Q ∧
      (∀ μ : Fin 4, HasDerivAt (fun r => γ_aff r μ) (X_aff τ μ) τ) ∧
      (∀ σ : Fin 4, HasDerivAt (fun r => X_aff r σ)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) τ) := by
    intro τ hτV
    have hQ : γ_aff τ ∈ stationaryCylinder4 S.Q := hV8_sub hτV
    have h8 : ∀ k : Fin 8,
        HasDerivAt (fun r => pack44 (γ_aff r) (X_aff r) k) (affGeodVec8 S.g (γ8 τ) k) τ := by
      intro k
      have hfn : (fun r => pack44 (γ_aff r) (X_aff r) k) = fun r => γ8 r k := by
        ext r; dsimp [γ_aff, X_aff, pack44, unpackX44, unpackV44]
        split_ifs with hk
        · rfl
        · congr 1; ext; dsimp; omega
      rw [hfn, ← hF8_eq (γ8 τ) hτV]
      exact hΦ8_ode τ (pack44 p₀ v₀) k
    obtain ⟨hdγ, hdX⟩ := (hasDerivAt_pack44_iff (γ := γ_aff) (v := X_aff)
      (dγ := X_aff τ)
      (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 S.g (γ_aff τ) σ μ ν * X_aff τ μ * X_aff τ ν) (s := τ)).mp h8
    exact ⟨hQ, hdγ, hdX⟩
  have hX_sq_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ => euclidSq4 (X_aff τ)) := by
    unfold euclidSq4 euclidSqFin
    exact ContDiff.sum fun μ _ => (((coordCLM4 μ).contDiff.comp hX_aff_cd).pow 2)
  have hX_sq_0 : euclidSq4 (X_aff 0) = 1 := by rw [hX_aff_0]; exact hv₀_unit
  have h0_pre_V8 : (0 : ℝ) ∈ γ8 ⁻¹' V8 := by
    show γ8 0 ∈ V8; dsimp [γ8]; rw [hΦ8_0]; exact hz₀_V8
  have hev_τ : ∀ᶠ τ in 𝓝 (0 : ℝ), γ8 τ ∈ V8 ∧ 0 < euclidSq4 (X_aff τ) :=
    Filter.inter_mem
      ((hV8_open.preimage hγ8_cd.continuous).mem_nhds h0_pre_V8)
      (((hX_sq_cd.continuous.tendsto 0 |> tendsto_order.mp).1 0 (by rw [hX_sq_0]; norm_num)))
  obtain ⟨τ₀, hτ₀_pos, hball_τ₀⟩ := Metric.eventually_nhds_iff.mp hev_τ
  have hτ₀_prop : ∀ τ : ℝ, |τ| < τ₀ → γ8 τ ∈ V8 ∧ 0 < euclidSq4 (X_aff τ) := by
    intro τ hτ
    apply hball_τ₀
    rwa [Real.dist_eq, sub_zero]
  let n₄ : ℝ → ℝ := fun τ => Real.sqrt (euclidSq4 (X_aff τ))
  have hn₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) n₄ (Ioo (-τ₀) τ₀) := by
    intro τ hτ
    have habs : |τ| < τ₀ := abs_lt.mpr hτ
    exact ((hX_sq_cd.contDiffAt.sqrt
      (ne_of_gt (hτ₀_prop τ habs).2)).of_le (by simp)).contDiffWithinAt
  have hn₄_pos : ∀ τ : ℝ, |τ| < τ₀ → 0 < n₄ τ :=
    fun τ hτ => Real.sqrt_pos.mpr (hτ₀_prop τ hτ).2
  have hn₄_0 : n₄ 0 = 1 := by dsimp [n₄]; rw [hX_sq_0, Real.sqrt_one]
  -- 1D autonomous ODE `τ'(s) = (n₄ (τ s))⁻¹`, `τ(s₀) = 0`
  let U1 : Set (Fin 1 → ℝ) := {y | |y 0| < τ₀}
  have hU1_open : IsOpen U1 :=
    isOpen_lt (continuous_abs.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).continuous) continuous_const
  have h0_U1 : (0 : Fin 1 → ℝ) ∈ U1 := by simp [U1, hτ₀_pos]
  let F1 : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y => fun _ => (n₄ (y 0))⁻¹
  have hF1_cd : ContDiffOn ℝ (⊤ : ℕ∞) F1 U1 := by
    rw [contDiffOn_pi]; intro _
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 1 → ℝ => n₄ (y 0)) U1 :=
      hn₄_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.contDiffOn
        (fun y hy => abs_lt.mp hy)
    exact hcomp.inv fun y hy => ne_of_gt (hn₄_pos (y 0) hy)
  obtain ⟨V1, F1_cut, Φ1_cut, hV1_open, hK1_V1, hV1_sub, _, hF1_eq, hΦ1_cd, hΦ1_0, _, hΦ1_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU1_open (isCompact_singleton (x := (0 : Fin 1 → ℝ)))
      (singleton_subset_iff.mpr h0_U1) hF1_cd
  have h0_V1 : (0 : Fin 1 → ℝ) ∈ V1 := hK1_V1 (mem_singleton _)
  let y1_of_s : ℝ → Fin 1 → ℝ := fun s => Φ1_cut (s - s₀) 0
  have hy1_cd : ContDiff ℝ (⊤ : ℕ∞) y1_of_s :=
    hΦ1_cd.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  let τ_of_s : ℝ → ℝ := fun s => y1_of_s s 0
  have hτ_of_s_cd : ContDiff ℝ (⊤ : ℕ∞) τ_of_s :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp hy1_cd
  have hτ_of_s_s₀ : τ_of_s s₀ = 0 := by
    dsimp [τ_of_s, y1_of_s]; rw [sub_self, hΦ1_0]; rfl
  obtain ⟨r_s1, hr_s1_pos, hball_V1⟩ :=
    Metric.isOpen_iff.mp (hV1_open.preimage hy1_cd.continuous) s₀
      (by show y1_of_s s₀ ∈ V1; dsimp [y1_of_s]; rw [sub_self, hΦ1_0]; exact h0_V1)
  let δ₁ : ℝ := min (r_s1 / 2) (min (ε / 2) ((s₀ - a) / 2))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (half_pos hr_s1_pos) (lt_min (half_pos hε_pos) (half_pos (sub_pos.mpr has₀)))
  have hδ₁_lt_ε : δ₁ < ε :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hε_pos)
  have ha_lt_δ₁ : a < s₀ - δ₁ := by
    have hle : δ₁ ≤ (s₀ - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hle, has₀]
  have hIcc_sub_Ioo : Icc (s₀ - δ₁) (s₀ + δ₁) ⊆ Ioo a (s₀ + ε) := fun s hs =>
    ⟨lt_of_lt_of_le ha_lt_δ₁ hs.1, lt_of_le_of_lt hs.2 (by linarith only [hδ₁_lt_ε])⟩
  have hy1_in_V1 : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁), y1_of_s s ∈ V1 := by
    intro s hs
    apply hball_V1
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hle : δ₁ ≤ r_s1 / 2 := min_le_left _ _
    exact ⟨by linarith only [hs.1, hle, hr_s1_pos],
           by linarith only [hs.2, hle, hr_s1_pos]⟩
  have hτ_abs_lt : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁), |τ_of_s s| < τ₀ :=
    fun s hs => hV1_sub (hy1_in_V1 s hs)
  have hτ_of_s_hd : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
      HasDerivAt τ_of_s ((n₄ (τ_of_s s))⁻¹) s := by
    intro s hs
    have hsh : HasDerivAt (fun r : ℝ => r - s₀) 1 s := by
      simpa using (hasDerivAt_id' s).sub_const s₀
    have hode := hΦ1_ode (s - s₀) 0 0
    rw [hF1_eq _ (hy1_in_V1 s hs)] at hode
    exact (hode.scomp s hsh).congr_deriv (one_smul ℝ _)
  have hτ_mono : StrictMonoOn τ_of_s (Icc (s₀ - δ₁) (s₀ + δ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hτ_of_s_cd.continuous.continuousOn) ?_
    intro s hs
    rw [interior_Icc] at hs
    have hs_cc : s ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    rw [(hτ_of_s_hd s hs_cc).deriv]
    exact inv_pos.mpr (hn₄_pos (τ_of_s s) (hτ_abs_lt s hs_cc))
  -- Compare `(γ_ext, v_ext)` with `(γ_aff ∘ τ_of_s, (n₄ ∘ τ_of_s)⁻¹ • (X_aff ∘ τ_of_s))`
  let v_raw : ℝ → Vec4 := fun τ => (n₄ τ)⁻¹ • X_aff τ
  have hv_raw_tau_hd : ∀ τ : ℝ, |τ| < τ₀ → ∀ μ : Fin 4,
      HasDerivAt (fun r => v_raw r μ)
        (n₄ τ * euclidGeodAccelVec4 S.g (γ_aff τ) (v_raw τ) μ) τ := by
    intro τ hτ μ
    obtain ⟨_, _, hdX⟩ := haff_ode τ (hτ₀_prop τ hτ).1
    let W₄ : Vec4 := fun σ => -∑ α : Fin 4, ∑ β : Fin 4,
      christoffel4 S.g (γ_aff τ) σ α β * X_aff τ α * X_aff τ β
    have hsq_hd : HasDerivAt (fun r => euclidSq4 (X_aff r))
        (2 * ∑ α : Fin 4, X_aff τ α * W₄ α) τ := by
      have hsum : HasDerivAt (fun r => ∑ α : Fin 4, X_aff r α * X_aff r α)
          (∑ α : Fin 4, (W₄ α * X_aff τ α + X_aff τ α * W₄ α)) τ :=
        HasDerivAt.fun_sum fun α _ => (hdX α).fun_mul (hdX α)
      have hfn : (fun r => euclidSq4 (X_aff r)) = fun r => ∑ α : Fin 4, X_aff r α * X_aff r α := by
        ext r; unfold euclidSq4 euclidSqFin; simp [sq]
      rw [hfn]
      exact hsum.congr_deriv (by simp only [Fin.sum_univ_four]; ring)
    have hn_hd : HasDerivAt n₄ ((∑ α : Fin 4, X_aff τ α * W₄ α) / n₄ τ) τ := by
      have hs := hsq_hd.sqrt (ne_of_gt (hτ₀_prop τ hτ).2)
      exact hs.congr_deriv (by dsimp [n₄]; ring)
    have hn_ne : n₄ τ ≠ 0 := ne_of_gt (hn₄_pos τ hτ)
    have hnsq : (n₄ τ) ^ 2 = euclidSq4 (X_aff τ) :=
      Real.sq_sqrt (le_of_lt (hτ₀_prop τ hτ).2)
    have hv_unit : (∑ α : Fin 4, (v_raw τ α) ^ 2) = 1 := by
      have hsc : (∑ α : Fin 4, (v_raw τ α) ^ 2) = ((n₄ τ)⁻¹) ^ 2 * euclidSq4 (X_aff τ) := by
        dsimp [v_raw]; unfold euclidSq4 euclidSqFin
        simp only [Fin.sum_univ_four]; ring
      rw [hsc, ← hnsq]; field_simp [hn_ne]
    have hX_eq : ∀ α : Fin 4, X_aff τ α = n₄ τ * v_raw τ α := by
      intro α; dsimp [v_raw]; field_simp [hn_ne]
    have hW_eq : ∀ α : Fin 4,
        W₄ α = -(n₄ τ) ^ 2 * ∑ β : Fin 4, ∑ δ : Fin 4,
          christoffel4 S.g (γ_aff τ) α β δ * v_raw τ β * v_raw τ δ := by
      intro α
      dsimp only [W₄]
      simp_rw [hX_eq]
      simp only [Fin.sum_univ_four]; ring
    have hdot_XW :
        (∑ α : Fin 4, X_aff τ α * W₄ α) =
          -(n₄ τ) ^ 3 * euclidGeodScale4 S.g (γ_aff τ) (v_raw τ) := by
      simp_rw [hW_eq, hX_eq]
      unfold euclidGeodScale4
      simp only [Fin.sum_univ_four]; ring
    have hd_prod := (hn_hd.inv hn_ne).fun_mul (hdX μ)
    change HasDerivAt (fun r => (n₄ r)⁻¹ * X_aff r μ) _ τ
    refine hd_prod.congr_deriv ?_
    change -((∑ α : Fin 4, X_aff τ α * W₄ α) / n₄ τ) / (n₄ τ) ^ 2 * X_aff τ μ +
        (n₄ τ)⁻¹ * W₄ μ = n₄ τ * euclidGeodAccelVec4 S.g (γ_aff τ) (v_raw τ) μ
    rw [hdot_XW, hW_eq μ, hX_eq μ]
    unfold euclidGeodAccelVec4
    field_simp [hn_ne]; ring
  let γ_euc2 : ℝ → Vec4 := fun s => γ_aff (τ_of_s s)
  let v_euc2 : ℝ → Vec4 := fun s => v_raw (τ_of_s s)
  have heuc_eq : ∀ s ∈ Icc (s₀ - δ₁) (s₀ + δ₁),
      pack44 (γ_ext s) (v_ext s) = pack44 (γ_euc2 s) (v_euc2 s) := by
    have hs₀_cc : s₀ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith only [hδ₁_pos], by linarith only [hδ₁_pos]⟩
    refine ode_unique_on_Icc hU8Ω_open ((contDiffOn_euclidGeodVec8 S).of_le (by simp)) hs₀_cc
      (fun s hs => by
        show unpackX44 (pack44 (γ_ext s) (v_ext s)) ∈ stationaryCylinder4 S.Ω₃
        rw [unpackX44_pack44]; exact S.Q_sub_Ω₃ (hext_Q s (hIcc_sub_Ioo hs)))
      (fun s hs => by
        show unpackX44 (pack44 (γ_euc2 s) (v_euc2 s)) ∈ stationaryCylinder4 S.Ω₃
        rw [unpackX44_pack44]
        exact S.Q_sub_Ω₃ (haff_ode (τ_of_s s) (hτ₀_prop _ (hτ_abs_lt s hs)).1).1)
      (fun s hs => by
        have h1 := (hasDerivAt_pack44_iff (γ := γ_ext) (v := v_ext)
          (dγ := v_ext s) (dv := euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s)) (s := s)).mpr
          ⟨hext_γ_hd s (hIcc_sub_Ioo hs), hext_v_hd s (hIcc_sub_Ioo hs)⟩
        intro k
        simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using h1 k)
      (fun s hs => by
        have hτs := hτ_abs_lt s hs
        have hn_ne : n₄ (τ_of_s s) ≠ 0 := ne_of_gt (hn₄_pos _ hτs)
        have hdγ : ∀ μ : Fin 4, HasDerivAt (fun r => γ_euc2 r μ) (v_euc2 s μ) s := by
          intro μ
          have h1 := ((haff_ode (τ_of_s s) (hτ₀_prop _ hτs).1).2.1 μ).scomp s (hτ_of_s_hd s hs)
          exact h1.congr_deriv (by dsimp [v_euc2, v_raw])
        have hdv : ∀ μ : Fin 4,
            HasDerivAt (fun r => v_euc2 r μ)
              (euclidGeodAccelVec4 S.g (γ_euc2 s) (v_euc2 s) μ) s := by
          intro μ
          have h1 := (hv_raw_tau_hd (τ_of_s s) hτs μ).scomp s (hτ_of_s_hd s hs)
          refine h1.congr_deriv ?_
          dsimp [γ_euc2, v_euc2]
          field_simp [hn_ne]
        have h2 := (hasDerivAt_pack44_iff (γ := γ_euc2) (v := v_euc2)
          (dγ := v_euc2 s) (dv := euclidGeodAccelVec4 S.g (γ_euc2 s) (v_euc2 s)) (s := s)).mpr
          ⟨hdγ, hdv⟩
        intro k
        simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using h2 k)
      (by
        dsimp [γ_euc2, v_euc2, v_raw]
        rw [hτ_of_s_s₀, hγ_aff_0, hn₄_0, inv_one, one_smul, hX_aff_0])
  let τ₁ : ℝ := min (-τ_of_s (s₀ - δ₁)) (τ_of_s (s₀ + δ₁))
  have h_left_cc : s₀ - δ₁ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨le_rfl, by linarith only [hδ₁_pos]⟩
  have h_mid_cc : s₀ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
    ⟨by linarith only [hδ₁_pos], by linarith only [hδ₁_pos]⟩
  have h_right_cc : s₀ + δ₁ ∈ Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨by linarith only [hδ₁_pos], le_rfl⟩
  have hτ_left_neg : τ_of_s (s₀ - δ₁) < 0 := by
    rw [← hτ_of_s_s₀]; exact hτ_mono h_left_cc h_mid_cc (by linarith only [hδ₁_pos])
  have hτ_right_pos : 0 < τ_of_s (s₀ + δ₁) := by
    rw [← hτ_of_s_s₀]; exact hτ_mono h_mid_cc h_right_cc (by linarith only [hδ₁_pos])
  have hτ₁_pos : 0 < τ₁ := lt_min (neg_pos.mpr hτ_left_neg) hτ_right_pos
  have hτ₁_lt_τ₀ : τ₁ < τ₀ := by
    have hle : τ₁ ≤ τ_of_s (s₀ + δ₁) := min_le_right _ _
    have habs : |τ_of_s (s₀ + δ₁)| < τ₀ := hτ_abs_lt (s₀ + δ₁) h_right_cc
    rw [abs_of_pos hτ_right_pos] at habs
    exact lt_of_le_of_lt hle habs
  refine ⟨τ₁, δ₁, γ_aff, X_aff, τ_of_s, hτ₁_pos, hδ₁_pos, hδ₁_lt_ε, ha_lt_δ₁,
    hγ_aff_cd, hX_aff_cd, hτ_of_s_cd, hγ_aff_0, hX_aff_0, hτ_of_s_s₀, hτ_mono,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    have habs : |τ| < τ₀ := by
      rw [abs_lt]
      exact ⟨by linarith only [hτ.1, hτ₁_lt_τ₀], by linarith only [hτ.2, hτ₁_lt_τ₀]⟩
    exact haff_ode τ (hτ₀_prop τ habs).1
  · intro s hs
    have hp := heuc_eq s hs
    have hγs : γ_ext s = γ_aff (τ_of_s s) := by
      have h := congr_arg unpackX44 hp
      simpa only [unpackX44_pack44, γ_euc2] using h
    have hvs : v_ext s = v_raw (τ_of_s s) := by
      have h := congr_arg unpackV44 hp
      simpa only [unpackV44_pack44, v_euc2] using h
    have hnpos : 0 < n₄ (τ_of_s s) := hn₄_pos _ (hτ_abs_lt s hs)
    refine ⟨hγs, n₄ (τ_of_s s), hnpos, ?_⟩
    rw [hvs]
    dsimp [v_raw]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnpos), one_smul]
  · intro τ hτ
    have hle_neg : τ_of_s (s₀ - δ₁) ≤ -τ₁ := by
      have : τ₁ ≤ -τ_of_s (s₀ - δ₁) := min_le_left _ _
      linarith only [this]
    have hτ_iv : τ ∈ Icc (τ_of_s (s₀ - δ₁)) (τ_of_s s₀) := by
      rw [hτ_of_s_s₀]; exact ⟨hle_neg.trans hτ.1, hτ.2⟩
    obtain ⟨s, hs_iv, hs_eq⟩ := intermediate_value_Icc (by linarith only [hδ₁_pos])
      hτ_of_s_cd.continuous.continuousOn hτ_iv
    refine ⟨s, hs_iv, hs_eq, fun hτ_neg => ?_⟩
    by_contra hnot_lt
    have hs_eq_s₀ : s = s₀ := le_antisymm hs_iv.2 (not_lt.mp hnot_lt)
    rw [hs_eq_s₀, hτ_of_s_s₀] at hs_eq
    linarith only [hs_eq, hτ_neg]
  · have hev_out : ∀ᶠ s in 𝓝 s₀, τ_of_s s < τ₁ :=
      (hτ_of_s_cd.continuous.tendsto s₀ |> tendsto_order.mp).2 τ₁
        (by rw [hτ_of_s_s₀]; exact hτ₁_pos)
    obtain ⟨r_out, hr_out_pos, hball_out⟩ := Metric.eventually_nhds_iff.mp hev_out
    let δ_out : ℝ := min (δ₁ / 2) (r_out / 2)
    have hδ_out_pos : 0 < δ_out := lt_min (half_pos hδ₁_pos) (half_pos hr_out_pos)
    have hδ_out_lt : δ_out < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
    refine ⟨δ_out, ⟨hδ_out_pos, hδ_out_lt⟩, fun s hs => ⟨?_, ?_⟩⟩
    · have hs_cc : s ∈ Icc (s₀ - δ₁) (s₀ + δ₁) :=
        ⟨by linarith only [hs.1, hδ₁_pos], by linarith only [hs.2, hδ_out_lt]⟩
      rw [← hτ_of_s_s₀]
      exact hτ_mono h_mid_cc hs_cc hs.1
    · apply hball_out
      rw [Real.dist_eq, abs_lt]
      have hle : δ_out ≤ r_out / 2 := min_le_right _ _
      exact ⟨by linarith only [hs.1, hle, hr_out_pos],
             by linarith only [hs.2, hle, hr_out_pos]⟩
  · intro τ₂ h0_τ₂ hτ₂_le γ₂ X₂ hγ₂_Ω hγ₂_hd hX₂_hd hγ₂_0 hX₂_0 τ hτ
    have h8_eq : pack44 (γ_aff τ) (X_aff τ) = pack44 (γ₂ τ) (X₂ τ) := by
      refine ode_unique_on_Icc hU8Ω_open ((contDiffOn_affGeodVec8 S).of_le (by simp))
        (t₀ := 0) ⟨le_rfl, h0_τ₂⟩
        (fun r hr => by
          have habs : |r| < τ₀ := by
            rw [abs_lt]
            exact ⟨by linarith only [hr.1, hτ₀_pos],
                   by linarith only [hr.2, hτ₂_le, hτ₁_lt_τ₀]⟩
          show unpackX44 (pack44 (γ_aff r) (X_aff r)) ∈ stationaryCylinder4 S.Ω₃
          rw [unpackX44_pack44]
          exact S.Q_sub_Ω₃ (haff_ode r (hτ₀_prop r habs).1).1)
        (fun r hr => by
          show unpackX44 (pack44 (γ₂ r) (X₂ r)) ∈ stationaryCylinder4 S.Ω₃
          rw [unpackX44_pack44]; exact hγ₂_Ω r hr)
        (fun r hr => by
          have habs : |r| < τ₀ := by
            rw [abs_lt]
            exact ⟨by linarith only [hr.1, hτ₀_pos],
                   by linarith only [hr.2, hτ₂_le, hτ₁_lt_τ₀]⟩
          obtain ⟨_, hd1, hd2⟩ := haff_ode r (hτ₀_prop r habs).1
          have hp := (hasDerivAt_pack44_iff (γ := γ_aff) (v := X_aff)
            (dγ := X_aff r)
            (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ_aff r) σ μ ν * X_aff r μ * X_aff r ν) (s := r)).mpr ⟨hd1, hd2⟩
          intro k
          simpa only [affGeodVec8, unpackX44_pack44, unpackV44_pack44] using hp k)
        (fun r hr => by
          have hp := (hasDerivAt_pack44_iff (γ := γ₂) (v := X₂)
            (dγ := X₂ r)
            (dv := fun σ => -∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 S.g (γ₂ r) σ μ ν * X₂ r μ * X₂ r ν) (s := r)).mpr
            ⟨hγ₂_hd r hr, hX₂_hd r hr⟩
          intro k
          simpa only [affGeodVec8, unpackX44_pack44, unpackV44_pack44] using hp k)
        (by rw [hγ_aff_0, hX_aff_0, hγ₂_0, hX₂_0])
        τ hτ
    have h := congr_arg unpackX44 h8_eq
    simpa only [unpackX44_pack44] using h

/-- Pullback of a Killing vector field whose flow preserves `S.g` (`pullbackSym2_4 (Φ t) S.g = S.g`)
under a local smooth chart `(Ψ_chart, Ξ_chart)` satisfies `lieDerivMetric4 Z̃ g̃ = 0`. -/
private lemma lieDerivMetric4_pullback_eq_zero_of_isometry_flow
    (S : RotatingDegenerateVacuumExterior4)
    {U_z U_p U_H : Set Vec4}
    (hUz_open : IsOpen U_z) (hUp_open : IsOpen U_p) (hUH_open : IsOpen U_H)
    (hUp_sub_Ω : U_p ⊆ stationaryCylinder4 S.Ω₃)
    {Ψ_chart Ξ_chart : Vec4 → Vec4}
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hΞ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart U_p)
    (hmaps_Ψ : MapsTo Ψ_chart U_z U_p)
    (hmaps_Ξ : MapsTo Ξ_chart U_p U_z)
    (hleft : ∀ z ∈ U_z, Ξ_chart (Ψ_chart z) = z)
    (hright : ∀ p ∈ U_p, Ψ_chart (Ξ_chart p) = p)
    {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hflow : IsPeriodicKillingFlow4 Z Φ S.g U_H)
    (hpb_Φ : ∀ t : ℝ, ∀ p ∈ U_H, pullbackSym2_4 (Φ t) S.g p = S.g p) :
    let Z_pb : VecField4 := fun z μ =>
      dirDeriv4 (fun y => Ξ_chart y μ) (Ψ_chart z) (Z (Ψ_chart z))
    let U_sub : Set Vec4 := {z ∈ U_z | Ψ_chart z ∈ U_H}
    (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub) ∧
    (∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z)) ∧
    (∀ z ∈ U_sub, ∀ μ ν : Fin 4,
      lieDerivMetric4 Z_pb (pullbackSym2_4 Ψ_chart S.g) z μ ν = 0) := by
  intro Z_pb U_sub
  have hUsub_open : IsOpen U_sub := hΨ_cd.continuousOn.isOpen_inter_preimage hUz_open hUH_open
  have hZ_pb_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub := by
    intro μ
    dsimp only [Z_pb, dirDeriv4]
    refine ContDiffOn.sum fun ρ _ => ?_
    have hZρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z (Ψ_chart z) ρ) U_sub :=
      (hflow.killing.smooth ρ).comp (hΨ_cd.mono fun _ hz => hz.1) (fun _ hz => hz.2)
    have hΞ_μ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Ξ_chart y μ) U_p :=
      (coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd
    have hpΞ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) U_sub :=
      (contDiffOn_pderiv4_top ρ hUp_open hΞ_μ).comp
        (hΨ_cd.mono fun _ hz => hz.1) (fun _ hz => hmaps_Ψ hz.1)
    exact hZρ.mul hpΞ
  have hZ_push : ∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z) := by
    intro z hz
    have hp : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hΨ_dz : DifferentiableAt ℝ Ψ_chart z :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz.1)).of_le (by simp)).differentiableAt one_ne_zero
    have hΞ_dp : DifferentiableAt ℝ Ξ_chart (Ψ_chart z) :=
      ((hΞ_cd.contDiffAt (hUp_open.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hJ_mul : ∀ a b : Fin 4,
        (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
          pderiv4 b (fun y => Ξ_chart y μ) (Ψ_chart z)) = if a = b then 1 else 0 := by
      intro a b
      have hΨa_dz : DifferentiableAt ℝ (fun y => Ψ_chart y a) z :=
        ((coordCLM4 a).hasFDerivAt.comp z hΨ_dz.hasFDerivAt).differentiableAt
      have h1 : Ξ_chart (Ψ_chart z) = z := hleft z hz.1
      have hc := pderiv4_comp_vec4 (by rw [h1]; exact hΨa_dz) hΞ_dp b
      rw [h1] at hc
      have hev : (fun y => Ψ_chart (Ξ_chart y) a) =ᶠ[𝓝 (Ψ_chart z)] fun y => y a := by
        filter_upwards [hUp_open.mem_nhds hp] with y hy
        rw [hright y hy]
      rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_coord b a (Ψ_chart z)] at hc
      simpa only [jacobianMat4, Matrix.of_apply, mul_comm] using hc.symm
    ext a
    simp only [Matrix.mulVec, dotProduct, Z_pb, dirDeriv4]
    have hrw :
        (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
          ∑ ρ : Fin 4, Z (Ψ_chart z) ρ * pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) =
        ∑ ρ : Fin 4, Z (Ψ_chart z) ρ *
          (∑ μ : Fin 4, jacobianMat4 Ψ_chart z a μ *
            pderiv4 ρ (fun y => Ξ_chart y μ) (Ψ_chart z)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrw]
    simp_rw [hJ_mul a]
    simp
  refine ⟨hZ_pb_cd, hZ_push, fun z₀ hz₀ μ ν => ?_⟩
  let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
  have hg_pb_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z a b) U_z := by
    intro a b
    have hfn : (fun z => g_pb z a b) = fun z =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun y => Ψ_chart y α) z *
          S.g (Ψ_chart z) α β *
          pderiv4 b (fun y => Ψ_chart y β) z := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z a b
    rw [hfn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hp_a : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a (fun y => Ψ_chart y α)) U_z :=
      contDiffOn_pderiv4_top a hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)
    have hp_b : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 b (fun y => Ψ_chart y β)) U_z :=
      contDiffOn_pderiv4_top b hUz_open ((coordCLM4 β).contDiff.comp_contDiffOn hΨ_cd)
    have hg_ab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g (Ψ_chart z) α β) U_z :=
      (S.vacuum.smooth α β).comp hΨ_cd (fun z hz => hUp_sub_Ω (hmaps_Ψ hz))
    exact (hp_a.mul hg_ab).mul hp_b
  let χ : ℝ → Vec4 → Vec4 := fun τ z => Ξ_chart (Φ τ (Ψ_chart z))
  let Φ_eval : ℝ × Vec4 → Vec4 := fun q => Φ q.1 (Ψ_chart q.2)
  have hΦ_eval_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_eval (Set.univ ×ˢ U_sub) := by
    rw [contDiffOn_pi]; intro α
    exact (hflow.flow_smooth α).comp
      (contDiffOn_fst.prodMk ((hΨ_cd.mono fun _ hz => hz.1).comp contDiffOn_snd
        (fun _ hq => hq.2)))
      (fun _ hq => ⟨ trivial, hq.2.2⟩)
  have hp₀_inter : Φ_eval (0, z₀) ∈ U_p ∩ U_H := by
    dsimp [Φ_eval]; rw [hflow.flow_zero _ hz₀.2]
    exact ⟨hmaps_Ψ hz₀.1, hz₀.2⟩
  have hpre_open : IsOpen ((Set.univ ×ˢ U_sub) ∩ Φ_eval ⁻¹' (U_p ∩ U_H)) :=
    hΦ_eval_cd.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod hUsub_open) (hUp_open.inter hUH_open)
  obtain ⟨r_χ, hr_χ_pos, hball_χ⟩ :=
    Metric.isOpen_iff.mp hpre_open (0, z₀) ⟨⟨trivial, hz₀⟩, hp₀_inter⟩
  have hχ_mem : ∀ τ : ℝ, |τ| < r_χ → ∀ z : Vec4, dist z z₀ < r_χ →
      z ∈ U_sub ∧ Φ τ (Ψ_chart z) ∈ U_p ∩ U_H := by
    intro τ hτ z hz
    have hm : (τ, z) ∈ Metric.ball ((0 : ℝ), z₀) r_χ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hz⟩
      change dist τ 0 < r_χ
      rwa [Real.dist_eq, sub_zero]
    have h := hball_χ hm
    exact ⟨h.1.2, h.2⟩
  have hχ_cd_at : ∀ τ : ℝ, |τ| < r_χ → ∀ z : Vec4, dist z z₀ < r_χ →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => χ q.1 q.2) (τ, z) := by
    intro τ hτ z hz
    have hm : (τ, z) ∈ Metric.ball ((0 : ℝ), z₀) r_χ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by change dist τ 0 < r_χ; rwa [Real.dist_eq, sub_zero], hz⟩
    have hΦ_at : ContDiffAt ℝ (⊤ : ℕ∞) Φ_eval (τ, z) :=
      hΦ_eval_cd.contDiffAt ((isOpen_univ.prod hUsub_open).mem_nhds (hball_χ hm).1)
    have hΞ_at : ContDiffAt ℝ (⊤ : ℕ∞) Ξ_chart (Φ_eval (τ, z)) :=
      hΞ_cd.contDiffAt (hUp_open.mem_nhds (hball_χ hm).2.1)
    exact hΞ_at.comp (τ, z) hΦ_at
  have habs0_χ : |(0 : ℝ)| < r_χ := by simpa using hr_χ_pos
  have hdist0_χ : dist z₀ z₀ < r_χ := by simpa using hr_χ_pos
  have hχ_0_id : ∀ z : Vec4, dist z z₀ < r_χ → χ 0 z = z := by
    intro z hz
    have hsub : z ∈ U_sub := (hχ_mem 0 habs0_χ z hz).1
    dsimp [χ]; rw [hflow.flow_zero _ hsub.2, hleft z hsub.1]
  have hχ_z₀_0 : χ 0 z₀ = z₀ := hχ_0_id z₀ hdist0_χ
  have hχ_gen : ∀ z : Vec4, dist z z₀ < r_χ → ∀ ρ : Fin 4,
      HasDerivAt (fun τ => χ τ z ρ) (Z_pb z ρ) 0 := by
    intro z hz ρ
    have hsub : z ∈ U_sub := (hχ_mem 0 habs0_χ z hz).1
    have hΞρ_d : DifferentiableAt ℝ (fun y => Ξ_chart y ρ) (Φ 0 (Ψ_chart z)) := by
      rw [hflow.flow_zero _ hsub.2]
      exact (((coordCLM4 ρ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds (hmaps_Ψ hsub.1)) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hfl_d : ∀ α : Fin 4,
        HasDerivAt (fun τ => Φ τ (Ψ_chart z) α) (Z (Φ 0 (Ψ_chart z)) α) 0 :=
      fun α => hflow.hasDerivAt_flow hUH_open hsub.2 0 α
    have hc := hasDerivAt_comp_vec4 hΞρ_d hfl_d
    rw [hflow.flow_zero _ hsub.2] at hc
    exact hc
  have hJ_χ_0 : ∀ α a : Fin 4, jacobianMat4 (χ 0) z₀ α a = if α = a then 1 else 0 := by
    intro α a
    unfold jacobianMat4; simp only [Matrix.of_apply]
    have hev : (fun z => χ 0 z α) =ᶠ[𝓝 z₀] fun z => z α := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with z hz
      rw [hχ_0_id z hz]
    rw [pderiv4_eq_of_eventuallyEq hev a, pderiv4_coord a α z₀]
  have hJ_χ_gen : ∀ α a : Fin 4,
      HasDerivAt (fun τ => jacobianMat4 (χ τ) z₀ α a) (pderiv4 a (fun y => Z_pb y α) z₀) 0 := by
    intro α a
    let H2 : Vec4 → ℝ := fun u => χ (u 0) (z₀ + (u 1) • basisVec4 a) α
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun u : Vec4 => (u 0, z₀ + (u 1) • basisVec4 a)) := by
      refine (contDiff_coord4 0).prodMk (contDiff_const.add ?_)
      rw [contDiff_pi]; intro β
      exact (contDiff_coord4 1).mul contDiff_const
    have hH2_cd_at : ∀ u : Vec4, |u 0| < r_χ → |u 1| < r_χ → ContDiffAt ℝ (⊤ : ℕ∞) H2 u := by
      intro u hu0 hu1
      have hdist_u : dist (z₀ + (u 1) • basisVec4 a) z₀ < r_χ := by
        rw [dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr_χ_pos]
        intro k
        simp only [Pi.smul_apply, basisVec4_apply, smul_eq_mul, Real.norm_eq_abs]
        split_ifs <;> simp [hu1, hr_χ_pos]
      have hχ_u : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => χ q.1 q.2 α)
          (u 0, z₀ + (u 1) • basisVec4 a) :=
        (coordCLM4 α).contDiff.contDiffAt.comp _ (hχ_cd_at (u 0) hu0 _ hdist_u)
      exact hχ_u.comp u harg_cd.contDiffAt
    have hH2_cd : ContDiffAt ℝ (⊤ : ℕ∞) H2 0 := hH2_cd_at 0 habs0_χ habs0_χ
    have hcomm := pderiv4_comm 0 1 (hH2_cd.of_le (by simp))
    have hp1_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 1 H2) 0 :=
      contDiffAt_pderiv4 1 hH2_cd (by simp)
    have hp0_cd : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 0 H2) 0 :=
      contDiffAt_pderiv4 0 hH2_cd (by simp)
    have hp1_eq_near : ∀ τ : ℝ, |τ| < r_χ →
        pderiv4 1 H2 ((0 : Vec4) + τ • basisVec4 0) = jacobianMat4 (χ τ) z₀ α a := by
      intro τ hτ
      have hu_τ : (0 : Vec4) + τ • basisVec4 0 = ![τ, 0, 0, 0] := by
        ext k; fin_cases k <;> simp [basisVec4_apply]
      rw [hu_τ]
      have hH2_d_u : DifferentiableAt ℝ H2 ![τ, 0, 0, 0] :=
        ((hH2_cd_at ![τ, 0, 0, 0] hτ habs0_χ).of_le (by simp)).differentiableAt one_ne_zero
      have hχ_d_z₀ : DifferentiableAt ℝ (fun y => χ τ y α) z₀ := by
        have h1 := ((hχ_cd_at τ hτ z₀ hdist0_χ).comp z₀
          (contDiffAt_const.prodMk contDiffAt_id))
        exact (((coordCLM4 α).contDiff.contDiffAt.comp z₀ h1).of_le
          (by simp)).differentiableAt one_ne_zero
      have hfn_s : (fun s : ℝ => H2 (![τ, 0, 0, 0] + s • basisVec4 1)) =
          fun s : ℝ => χ τ (z₀ + s • basisVec4 a) α := by
        ext s
        have h0s : (![τ, 0, 0, 0] + s • basisVec4 1) 0 = τ := by
          change (![τ, 0, 0, 0] : Vec4) 0 + s * basisVec4 1 0 = τ
          simp [basisVec4_apply]
        have h1s : (![τ, 0, 0, 0] + s • basisVec4 1) 1 = s := by
          change (![τ, 0, 0, 0] : Vec4) 1 + s * basisVec4 1 1 = s
          simp [basisVec4_apply]
        change χ ((![τ, 0, 0, 0] + s • basisVec4 1) 0)
            (z₀ + ((![τ, 0, 0, 0] + s • basisVec4 1) 1) • basisVec4 a) α = _
        rw [h0s, h1s]
      have hd_rhs : HasDerivAt (fun s : ℝ => χ τ (z₀ + s • basisVec4 a) α)
          (pderiv4 a (fun y => χ τ y α) z₀) (0 : ℝ) := by
        have hat : HasFDerivAt (fun y => χ τ y α) (fderiv ℝ (fun y => χ τ y α) z₀)
            (z₀ + (0 : ℝ) • basisVec4 a) := by
          rw [zero_smul, add_zero]; exact hχ_d_z₀.hasFDerivAt
        exact hat.comp_hasDerivAt (0 : ℝ) (hasDerivAt_shift_basisVec4 z₀ a (0 : ℝ))
      rw [← hfn_s] at hd_rhs
      exact pderiv4_eq_of_hasDerivAt hH2_d_u hd_rhs
    have hp0_eq_near : ∀ s : ℝ, |s| < r_χ →
        pderiv4 0 H2 ((0 : Vec4) + s • basisVec4 1) = Z_pb (z₀ + s • basisVec4 a) α := by
      intro s hs
      have hu_s : (0 : Vec4) + s • basisVec4 1 = ![0, s, 0, 0] := by
        ext k; fin_cases k <;> simp [basisVec4_apply]
      rw [hu_s]
      have hdist_s : dist (z₀ + s • basisVec4 a) z₀ < r_χ := by
        rw [dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hr_χ_pos]
        intro k
        simp only [Pi.smul_apply, basisVec4_apply, smul_eq_mul, Real.norm_eq_abs]
        split_ifs <;> simp [hs, hr_χ_pos]
      have hH2_d_u : DifferentiableAt ℝ H2 ![0, s, 0, 0] :=
        ((hH2_cd_at ![0, s, 0, 0] habs0_χ hs).of_le (by simp)).differentiableAt one_ne_zero
      have hfn_τ : (fun τ : ℝ => H2 (![0, s, 0, 0] + τ • basisVec4 0)) =
          fun τ : ℝ => χ τ (z₀ + s • basisVec4 a) α := by
        ext τ
        have h0τ : (![0, s, 0, 0] + τ • basisVec4 0) 0 = τ := by
          change (![0, s, 0, 0] : Vec4) 0 + τ * basisVec4 0 0 = τ
          simp [basisVec4_apply]
        have h1τ : (![0, s, 0, 0] + τ • basisVec4 0) 1 = s := by
          change (![0, s, 0, 0] : Vec4) 1 + τ * basisVec4 0 1 = s
          simp [basisVec4_apply]
        change χ ((![0, s, 0, 0] + τ • basisVec4 0) 0)
            (z₀ + ((![0, s, 0, 0] + τ • basisVec4 0) 1) • basisVec4 a) α = _
        rw [h0τ, h1τ]
      have hd_rhs := hχ_gen (z₀ + s • basisVec4 a) hdist_s α
      rw [← hfn_τ] at hd_rhs
      exact pderiv4_eq_of_hasDerivAt hH2_d_u hd_rhs
    have hd_lhs : HasDerivAt (fun τ : ℝ => pderiv4 1 H2 ((0 : Vec4) + τ • basisVec4 0))
        (pderiv4 0 (pderiv4 1 H2) 0) (0 : ℝ) := by
      have hat : HasFDerivAt (pderiv4 1 H2) (fderiv ℝ (pderiv4 1 H2) 0)
          ((0 : Vec4) + (0 : ℝ) • basisVec4 0) := by
        rw [zero_smul, add_zero]
        exact ((hp1_cd.of_le (by simp)).differentiableAt one_ne_zero).hasFDerivAt
      exact hat.comp_hasDerivAt (0 : ℝ) (hasDerivAt_shift_basisVec4 (0 : Vec4) 0 (0 : ℝ))
    have hev_lhs : (fun τ : ℝ => pderiv4 1 H2 ((0 : Vec4) + τ • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)]
        fun τ : ℝ => jacobianMat4 (χ τ) z₀ α a := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with τ hτ
      exact hp1_eq_near τ (by simpa [Real.dist_eq] using hτ)
    have hd_rhs_p : HasDerivAt (fun s : ℝ => pderiv4 0 H2 ((0 : Vec4) + s • basisVec4 1))
        (pderiv4 1 (pderiv4 0 H2) 0) (0 : ℝ) := by
      have hat : HasFDerivAt (pderiv4 0 H2) (fderiv ℝ (pderiv4 0 H2) 0)
          ((0 : Vec4) + (0 : ℝ) • basisVec4 1) := by
        rw [zero_smul, add_zero]
        exact ((hp0_cd.of_le (by simp)).differentiableAt one_ne_zero).hasFDerivAt
      exact hat.comp_hasDerivAt (0 : ℝ) (hasDerivAt_shift_basisVec4 (0 : Vec4) 1 (0 : ℝ))
    have hev_rhs : (fun s : ℝ => pderiv4 0 H2 ((0 : Vec4) + s • basisVec4 1)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => Z_pb (z₀ + s • basisVec4 a) α := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with s hs
      exact hp0_eq_near s (by simpa [Real.dist_eq] using hs)
    have hZ_d : DifferentiableAt ℝ (fun y => Z_pb y α) z₀ :=
      (((hZ_pb_cd α).contDiffAt (hUsub_open.mem_nhds hz₀)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp10_eq : pderiv4 1 (pderiv4 0 H2) 0 = pderiv4 a (fun y => Z_pb y α) z₀ :=
      (pderiv4_eq_of_hasDerivAt hZ_d (hd_rhs_p.congr_of_eventuallyEq hev_rhs.symm)).symm
    rw [← hp10_eq, ← hcomm]
    exact hd_lhs.congr_of_eventuallyEq hev_lhs.symm
  -- `pullbackSym2_4 (χ τ) g_pb z₀ = g_pb z₀` for `|τ| < r_χ`
  have hpb_χ : ∀ τ : ℝ, |τ| < r_χ → pullbackSym2_4 (χ τ) g_pb z₀ = g_pb z₀ := by
    intro τ hτ
    have hm0 := hχ_mem τ hτ z₀ (by simpa using hr_χ_pos)
    have hχ_dz₀ : DifferentiableAt ℝ (χ τ) z₀ := by
      have h1 := (hχ_cd_at τ hτ z₀ (by simpa using hr_χ_pos)).comp z₀
        (contDiffAt_const.prodMk contDiffAt_id)
      exact (h1.of_le (by simp)).differentiableAt one_ne_zero
    have hχ_in_Uz : χ τ z₀ ∈ U_z := hmaps_Ξ hm0.2.1
    have hΨ_dχ : DifferentiableAt ℝ Ψ_chart (χ τ z₀) :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hχ_in_Uz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨ_dz₀ : DifferentiableAt ℝ Ψ_chart z₀ :=
      ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz₀.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΦ_dp : DifferentiableAt ℝ (Φ τ) (Ψ_chart z₀) := by
      have hΦ_cd_p : ContDiffAt ℝ (⊤ : ℕ∞) (Φ τ) (Ψ_chart z₀) := by
        rw [contDiffAt_pi]; intro α
        exact ((hflow.flow_smooth α).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hz₀.2⟩)).comp (Ψ_chart z₀)
          (contDiffAt_const.prodMk contDiffAt_id)
      exact (hΦ_cd_p.of_le (by simp)).differentiableAt one_ne_zero
    have hJ_chain :
        jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀ =
        jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀ := by
      ext α a
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hΨα_dχ : DifferentiableAt ℝ (fun y => Ψ_chart y α) (χ τ z₀) :=
        ((coordCLM4 α).hasFDerivAt.comp (χ τ z₀) hΨ_dχ.hasFDerivAt).differentiableAt
      have hΦα_dp : DifferentiableAt ℝ (fun y => Φ τ y α) (Ψ_chart z₀) :=
        ((coordCLM4 α).hasFDerivAt.comp (Ψ_chart z₀) hΦ_dp.hasFDerivAt).differentiableAt
      have hc1 := pderiv4_comp_vec4 hΨα_dχ hχ_dz₀ a
      have hc2 := pderiv4_comp_vec4 hΦα_dp hΨ_dz₀ a
      have hev : (fun y => Ψ_chart (χ τ y) α) =ᶠ[𝓝 z₀] fun y => Φ τ (Ψ_chart y) α := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with y hy
        dsimp [χ]; rw [hright _ (hχ_mem τ hτ y hy).2.1]
      have heq_p := pderiv4_eq_of_eventuallyEq hev a
      rw [hc1, hc2] at heq_p
      simpa only [jacobianMat4, Matrix.of_apply, mul_comm] using heq_p
    have hpt_eq : Ψ_chart (χ τ z₀) = Φ τ (Ψ_chart z₀) := hright _ hm0.2.1
    calc
      pullbackSym2_4 (χ τ) g_pb z₀
          = (jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀).transpose *
              S.g (Ψ_chart (χ τ z₀)) *
              (jacobianMat4 Ψ_chart (χ τ z₀) * jacobianMat4 (χ τ) z₀) := by
            dsimp only [g_pb]; unfold pullbackSym2_4
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀).transpose *
              S.g (Φ τ (Ψ_chart z₀)) *
              (jacobianMat4 (Φ τ) (Ψ_chart z₀) * jacobianMat4 Ψ_chart z₀) := by
            rw [hJ_chain, hpt_eq]
      _ = (jacobianMat4 Ψ_chart z₀).transpose *
              (pullbackSym2_4 (Φ τ) S.g (Ψ_chart z₀)) *
              jacobianMat4 Ψ_chart z₀ := by
            unfold pullbackSym2_4
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = g_pb z₀ := by
            rw [hpb_Φ τ (Ψ_chart z₀) hz₀.2]; rfl
  -- Differentiate `τ ↦ pullbackSym2_4 (χ τ) g_pb z₀ μ ν` at `τ = 0`
  have hg_pb_dz₀ : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) (χ 0 z₀) := by
    rw [hχ_z₀_0]
    exact fun α β => (((hg_pb_cd α β).contDiffAt (hUz_open.mem_nhds hz₀.1)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hterm : ∀ α β : Fin 4,
      HasDerivAt
        (fun τ => jacobianMat4 (χ τ) z₀ α μ * g_pb (χ τ z₀) α β * jacobianMat4 (χ τ) z₀ β ν)
        ((pderiv4 μ (fun y => Z_pb y α) z₀ * g_pb z₀ α β +
          (if α = μ then 1 else 0) * (∑ ρ : Fin 4, Z_pb z₀ ρ * pderiv4 ρ (fun y => g_pb y α β) z₀)) *
            (if β = ν then 1 else 0) +
         ((if α = μ then 1 else 0) * g_pb z₀ α β) * pderiv4 ν (fun y => Z_pb y β) z₀) 0 := by
    intro α β
    have hg_τ : HasDerivAt (fun τ => g_pb (χ τ z₀) α β)
        (∑ ρ : Fin 4, Z_pb z₀ ρ * pderiv4 ρ (fun y => g_pb y α β) z₀) 0 := by
      have h1 := hasDerivAt_comp_vec4 (hg_pb_dz₀ α β) (hχ_gen z₀ (by simpa using hr_χ_pos))
      rwa [hχ_z₀_0] at h1
    have hprod := ((hJ_χ_gen α μ).fun_mul hg_τ).fun_mul (hJ_χ_gen β ν)
    simpa only [hχ_z₀_0, hJ_χ_0 α μ, hJ_χ_0 β ν] using hprod
  have hsum_hd :
      HasDerivAt (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν)
        (lieDerivMetric4 Z_pb g_pb z₀ μ ν) 0 := by
    have heq_pb : (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν) =
        fun τ => ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (χ τ) z₀ α μ * g_pb (χ τ z₀) α β * jacobianMat4 (χ τ) z₀ β ν := by
      ext τ; exact pullbackSym2_4_apply (χ τ) g_pb z₀ μ ν
    rw [heq_pb]
    refine (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm α β).congr_deriv ?_
    unfold lieDerivMetric4
    simp only [Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      ring
  have hconst_hd : HasDerivAt (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν) 0 0 := by
    have hev : (fun τ => pullbackSym2_4 (χ τ) g_pb z₀ μ ν) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => g_pb z₀ μ ν := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_χ_pos)] with τ hτ
      exact congr_fun (congr_fun (hpb_χ τ (by simpa [Real.dist_eq] using hτ)) μ) ν
    exact (hasDerivAt_const (0 : ℝ) (g_pb z₀ μ ν)).congr_of_eventuallyEq hev
  exact hsum_hd.unique hconst_hd

/-- Pointwise Euler–Lagrange diffeomorphism pullback identity: along any `C²` curve `z_c` in `U_z`,
the Euler–Lagrange derivative `(d/dτ)(∑_β g̃_{μβ}(z_c) z_c'^β) - (1/2) ∑_{α,β} ∂_μ g̃_{αβ}(z_c) z_c'^α z_c'^β`
equals `∑_{κ,ρ} J_{κμ}(z_c) g_{κρ}(Ψ(z_c)) (γ_c''^ρ + ∑_{σ,ν} Γ^ρ_{σν}(γ_c) γ_c'^σ γ_c'^ν)`. -/
private lemma euler_lagrange_pullback_at4
    (S : RotatingDegenerateVacuumExterior4)
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    {Ψ_chart : Vec4 → Vec4} (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hmaps_Ω : MapsTo Ψ_chart U_z (stationaryCylinder4 S.Ω₃))
    {z_c dz_c : ℝ → Vec4} {ddz_τ : Vec4} {τ : ℝ}
    (hz_τ : z_c τ ∈ U_z)
    (hz_hd : ∀ α : Fin 4, HasDerivAt (fun r => z_c r α) (dz_c τ α) τ)
    (hdz_hd : ∀ α : Fin 4, HasDerivAt (fun r => dz_c r α) (ddz_τ α) τ) :
    let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
    let γ_c : ℝ → Vec4 := fun r => Ψ_chart (z_c r)
    let dγ_c : ℝ → Vec4 := fun r => (jacobianMat4 Ψ_chart (z_c r)).mulVec (dz_c r)
    let ddγ_τ : Vec4 := fun ρ =>
      (∑ α : Fin 4, jacobianMat4 Ψ_chart (z_c τ) ρ α * ddz_τ α) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_c τ) * dz_c τ α * dz_c τ β)
    (∀ σ : Fin 4, HasDerivAt (fun r => γ_c r σ) (dγ_c τ σ) τ) ∧
    (∀ σ : Fin 4, HasDerivAt (fun r => dγ_c r σ) (ddγ_τ σ) τ) ∧
    (∀ μ : Fin 4,
      HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β)
        ((1 / 2 : ℝ) *
            (∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β) +
          ∑ κ : Fin 4, ∑ ρ : Fin 4,
            jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ *
              (ddγ_τ ρ + ∑ σ : Fin 4, ∑ ν : Fin 4,
                christoffel4 S.g (γ_c τ) ρ σ ν * dγ_c τ σ * dγ_c τ ν)) τ) := by
  intro g_pb γ_c dγ_c ddγ_τ
  have hUΩ_open : IsOpen (stationaryCylinder4 S.Ω₃) := isOpen_stationaryCylinder4 S.isOpen_Ω₃
  have hp_Ω : γ_c τ ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω hz_τ
  have hlor : IsLorentzianMatrix4 (S.g (γ_c τ)) := S.vacuum.lorentzian (γ_c τ) hp_Ω
  have hgs : ∀ a b : Fin 4, S.g (γ_c τ) a b = S.g (γ_c τ) b a := fun a b => by
    have := congr_fun (congr_fun hlor.symm b) a
    simpa [Matrix.transpose_apply] using this
  have hΨ_comp_cd : ∀ σ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Ψ_chart y σ) U_z :=
    fun σ => (coordCLM4 σ).contDiff.comp_contDiffOn hΨ_cd
  have hJ_cd : ∀ σ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacobianMat4 Ψ_chart y σ α) U_z :=
    fun σ α => contDiffOn_pderiv4_top α hUz_open (hΨ_comp_cd σ)
  have hdγ_hd_0 : ∀ σ : Fin 4, HasDerivAt (fun r => γ_c r σ) (dγ_c τ σ) τ := by
    intro σ
    have hd : DifferentiableAt ℝ (fun y => Ψ_chart y σ) (z_c τ) :=
      (((hΨ_comp_cd σ).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
        (by simp)).differentiableAt one_ne_zero
    refine (hasDerivAt_comp_vec4 hd hz_hd).congr_deriv ?_
    unfold dirDeriv4
    simp only [dγ_c, Matrix.mulVec, dotProduct, jacobianMat4, Matrix.of_apply, mul_comm]
  have hJ_r_hd : ∀ σ α : Fin 4,
      HasDerivAt (fun r => jacobianMat4 Ψ_chart (z_c r) σ α)
        (∑ β : Fin 4, dz_c τ β * pderiv4 β (pderiv4 α (fun y => Ψ_chart y σ)) (z_c τ)) τ := by
    intro σ α
    have hd : DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) :=
      (((hJ_cd σ α).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hd hz_hd
  have hddγ_hd_0 : ∀ σ : Fin 4, HasDerivAt (fun r => dγ_c r σ) (ddγ_τ σ) τ := by
    intro σ
    have hfn : (fun r => dγ_c r σ) =
        fun r => ∑ α : Fin 4, jacobianMat4 Ψ_chart (z_c r) σ α * dz_c r α := by
      ext r; simp [dγ_c, Matrix.mulVec, dotProduct]
    rw [hfn]
    refine (HasDerivAt.fun_sum fun α _ => (hJ_r_hd σ α).fun_mul (hdz_hd α)).congr_deriv ?_
    dsimp only [ddγ_τ]
    simp only [Fin.sum_univ_four]; ring
  refine ⟨hdγ_hd_0, hddγ_hd_0, fun μ => ?_⟩
  -- Rewrite `∑_β g_pb (z_c r) μ β * dz_c r β = ∑_κ ∑_ρ J_{κμ}(z_c r) * g_{κρ}(γ_c r) * dγ_c r ρ`
  have hmom_fn :
      (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) =
      fun r => ∑ κ : Fin 4, ∑ ρ : Fin 4,
        jacobianMat4 Ψ_chart (z_c r) κ μ * S.g (γ_c r) κ ρ * dγ_c r ρ := by
    ext r
    simp_rw [show ∀ β, g_pb (z_c r) μ β = pullbackSym2_4 Ψ_chart S.g (z_c r) μ β from fun _ => rfl,
      pullbackSym2_4_apply]
    simp only [dγ_c, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  rw [hmom_fn]
  have hg_r_hd : ∀ κ ρ : Fin 4,
      HasDerivAt (fun r => S.g (γ_c r) κ ρ)
        (∑ σ : Fin 4, dγ_c τ σ * pderiv4 σ (fun p => S.g p κ ρ) (γ_c τ)) τ := by
    intro κ ρ
    have hd : DifferentiableAt ℝ (fun p => S.g p κ ρ) (γ_c τ) :=
      (((S.vacuum.smooth κ ρ).contDiffAt (hUΩ_open.mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hd hdγ_hd_0
  have hmom_hd :
      HasDerivAt
        (fun r => ∑ κ : Fin 4, ∑ ρ : Fin 4,
          jacobianMat4 Ψ_chart (z_c r) κ μ * S.g (γ_c r) κ ρ * dγ_c r ρ)
        (∑ κ : Fin 4, ∑ ρ : Fin 4,
          (((∑ α : Fin 4, dz_c τ α * pderiv4 α (pderiv4 μ (fun y => Ψ_chart y κ)) (z_c τ)) *
              S.g (γ_c τ) κ ρ +
            jacobianMat4 Ψ_chart (z_c τ) κ μ *
              (∑ σ : Fin 4, dγ_c τ σ * pderiv4 σ (fun p => S.g p κ ρ) (γ_c τ))) *
            dγ_c τ ρ +
          (jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ) * ddγ_τ ρ)) τ :=
    HasDerivAt.fun_sum fun κ _ => HasDerivAt.fun_sum fun ρ _ =>
      (((hJ_r_hd κ μ).fun_mul (hg_r_hd κ ρ)).fun_mul (hddγ_hd_0 ρ))
  refine hmom_hd.congr_deriv ?_
  -- Expand `pderiv4 μ (fun y => g_pb y α β) (z_c τ)` using product rule + Schwarz symmetry
  have hΨ_dz : DifferentiableAt ℝ Ψ_chart (z_c τ) :=
    ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero
  have hp_g_pb : ∀ α β : Fin 4,
      pderiv4 μ (fun y => g_pb y α β) (z_c τ) =
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          ((pderiv4 α (pderiv4 μ (fun y => Ψ_chart y σ)) (z_c τ) * S.g (γ_c τ) σ ν +
            jacobianMat4 Ψ_chart (z_c τ) σ α *
              (∑ κ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ *
                pderiv4 κ (fun p => S.g p σ ν) (γ_c τ))) *
              jacobianMat4 Ψ_chart (z_c τ) ν β +
            jacobianMat4 Ψ_chart (z_c τ) σ α * S.g (γ_c τ) σ ν *
              pderiv4 β (pderiv4 μ (fun y => Ψ_chart y ν)) (z_c τ)) := by
    intro α β
    have hfn : (fun y => g_pb y α β) =
        fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β := by
      ext y; exact pullbackSym2_4_apply Ψ_chart S.g y α β
    rw [hfn]
    have hterm_d : ∀ σ ν : Fin 4,
        DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) ∧
        DifferentiableAt ℝ (fun y => S.g (Ψ_chart y) σ ν) (z_c τ) ∧
        DifferentiableAt ℝ (fun y => jacobianMat4 Ψ_chart y ν β) (z_c τ) := by
      intro σ ν
      refine ⟨(((hJ_cd σ α).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
          (by simp)).differentiableAt one_ne_zero,
        ((((S.vacuum.smooth σ ν).comp hΨ_cd hmaps_Ω).contDiffAt
          (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero,
        (((hJ_cd ν β).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le
          (by simp)).differentiableAt one_ne_zero⟩
    have hsum1 :
        pderiv4 μ (fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ) =
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          pderiv4 μ (fun y =>
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ) := by
      have hd_each : ∀ σ ν : Fin 4,
          HasDerivAt
            (fun s : ℝ =>
              jacobianMat4 Ψ_chart (z_c τ + s • basisVec4 μ) σ α *
              S.g (Ψ_chart (z_c τ + s • basisVec4 μ)) σ ν *
              jacobianMat4 Ψ_chart (z_c τ + s • basisVec4 μ) ν β)
            (pderiv4 μ (fun y =>
              jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
              (z_c τ)) 0 := by
        intro σ ν
        have hdf : DifferentiableAt ℝ
            (fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
            (z_c τ) :=
          (((hterm_d σ ν).1.mul (hterm_d σ ν).2.1).mul (hterm_d σ ν).2.2)
        have hat : HasFDerivAt
            (fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
            (fderiv ℝ (fun y =>
              jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β) (z_c τ))
            (z_c τ + (0 : ℝ) • basisVec4 μ) := by
          rw [zero_smul, add_zero]; exact hdf.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (z_c τ) μ 0)
      have hd_tot : DifferentiableAt ℝ
          (fun y => ∑ σ : Fin 4, ∑ ν : Fin 4,
            jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν * jacobianMat4 Ψ_chart y ν β)
          (z_c τ) :=
        DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun ν _ =>
          (((hterm_d σ ν).1.mul (hterm_d σ ν).2.1).mul (hterm_d σ ν).2.2)
      exact pderiv4_eq_of_hasDerivAt hd_tot
        (HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun ν _ => hd_each σ ν)
    rw [hsum1]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
    obtain ⟨hd1, hd2, hd3⟩ := hterm_d σ ν
    have hmul1 := pderiv4_mul (f₁ := fun y => jacobianMat4 Ψ_chart y σ α * S.g (Ψ_chart y) σ ν)
      (f₂ := fun y => jacobianMat4 Ψ_chart y ν β) (hd1.mul hd2) hd3 μ
    have hmul2 := pderiv4_mul (f₁ := fun y => jacobianMat4 Ψ_chart y σ α)
      (f₂ := fun y => S.g (Ψ_chart y) σ ν) hd1 hd2 μ
    rw [hmul1, hmul2]
    have hcomm1 : pderiv4 μ (fun y => jacobianMat4 Ψ_chart y σ α) (z_c τ) =
        pderiv4 α (pderiv4 μ (fun y => Ψ_chart y σ)) (z_c τ) :=
      pderiv4_comm μ α (((hΨ_comp_cd σ).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp))
    have hcomm2 : pderiv4 μ (fun y => jacobianMat4 Ψ_chart y ν β) (z_c τ) =
        pderiv4 β (pderiv4 μ (fun y => Ψ_chart y ν)) (z_c τ) :=
      pderiv4_comm μ β (((hΨ_comp_cd ν).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp))
    have hg_dp : DifferentiableAt ℝ (fun p => S.g p σ ν) (γ_c τ) :=
      (((S.vacuum.smooth σ ν).contDiffAt (hUΩ_open.mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := pderiv4_comp_vec4 hg_dp hΨ_dz μ
    rw [hcomm1, hcomm2, hchain]
    dsimp [γ_c]
    simp only [Fin.sum_univ_four]; ring
  -- Combine via metric-Christoffel identity `∑_ρ g_{κρ} Γ^ρ_{σν} = (1/2)(∂_σ g_{νκ} + ∂_ν g_{σκ} - ∂_κ g_{σν})`
  have hg_chr : ∀ κ σ ν : Fin 4,
      (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * christoffel4 S.g (γ_c τ) ρ σ ν) =
        (1 / 2 : ℝ) * (pderiv4 σ (fun p => S.g p κ ν) (γ_c τ) +
                       pderiv4 ν (fun p => S.g p κ σ) (γ_c τ) -
                       pderiv4 κ (fun p => S.g p σ ν) (γ_c τ)) := by
    intro κ σ ν
    have hu_g : IsUnit (S.g (γ_c τ)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt hlor.det_neg)
    have hmul_inv : ∀ l : Fin 4,
        (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * (S.g (γ_c τ))⁻¹ ρ l) = if κ = l then 1 else 0 := by
      intro l
      have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv (S.g (γ_c τ)) hu_g) κ) l
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have hdg_sym : ∀ u a b : Fin 4,
        pderiv4 u (fun p => S.g p a b) (γ_c τ) = pderiv4 u (fun p => S.g p b a) (γ_c τ) := by
      intro u a b
      have hev : (fun p => S.g p a b) =ᶠ[𝓝 (γ_c τ)] fun p => S.g p b a := by
        filter_upwards [hUΩ_open.mem_nhds hp_Ω] with p hp
        have := congr_fun (congr_fun (S.vacuum.lorentzian p hp).symm b) a
        simpa [Matrix.transpose_apply] using this
      exact pderiv4_eq_of_eventuallyEq hev u
    unfold christoffel4
    have hrw :
        (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ *
          ((1 / 2 : ℝ) * ∑ l : Fin 4, (S.g (γ_c τ))⁻¹ ρ l *
            (pderiv4 σ (fun p => S.g p ν l) (γ_c τ) +
             pderiv4 ν (fun p => S.g p σ l) (γ_c τ) -
             pderiv4 l (fun p => S.g p σ ν) (γ_c τ)))) =
        (1 / 2 : ℝ) * ∑ l : Fin 4,
          (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * (S.g (γ_c τ))⁻¹ ρ l) *
            (pderiv4 σ (fun p => S.g p ν l) (γ_c τ) +
             pderiv4 ν (fun p => S.g p σ l) (γ_c τ) -
             pderiv4 l (fun p => S.g p σ ν) (γ_c τ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hrw]
    simp_rw [hmul_inv]
    simp only [Fin.sum_univ_four, Fin.isValue]
    fin_cases κ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        zero_mul, one_mul, add_zero, zero_add] <;>
      rw [hdg_sym σ, hdg_sym ν]
  simp_rw [hp_g_pb]
  have hchr_expand : ∀ κ : Fin 4,
      (∑ ρ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ *
        (ddγ_τ ρ + ∑ σ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_c τ) ρ σ ν * dγ_c τ σ * dγ_c τ ν)) =
      (∑ ρ : Fin 4, jacobianMat4 Ψ_chart (z_c τ) κ μ * S.g (γ_c τ) κ ρ * ddγ_τ ρ) +
      jacobianMat4 Ψ_chart (z_c τ) κ μ *
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          (∑ ρ : Fin 4, S.g (γ_c τ) κ ρ * christoffel4 S.g (γ_c τ) ρ σ ν) *
            dγ_c τ σ * dγ_c τ ν := by
    intro κ; simp only [Fin.sum_univ_four]; ring
  simp_rw [hchr_expand, hg_chr]
  simp only [dγ_c, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp_rw [hgs 1 0, hgs 2 0, hgs 3 0, hgs 2 1, hgs 3 1, hgs 3 2]
  ring

/-- `2D` base coordinate square `{x : Vec2 | |x 0| < δ_x ∧ |x 1| < δ_x}` of a flat-fiber chart. -/
private def flatBox2 (δ_x : ℝ) : Set Vec2 :=
  {x : Vec2 | |x 0| < δ_x ∧ |x 1| < δ_x}

/-- Embedding of horizontal indices `Fin 2 → Fin 4` (`0 ↦ 0`, `1 ↦ 1`). -/
private def horizIdx4 (i : Fin 2) : Fin 4 :=
  ⟨i.1, by omega⟩

@[simp] private lemma horizIdx4_zero : horizIdx4 0 = 0 := rfl
@[simp] private lemma horizIdx4_one : horizIdx4 1 = 1 := rfl

private def flatOmegaTheta4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : ℝ :=
  g_pb z 3 (horizIdx4 i)

private def flatOmegaPhi4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : ℝ :=
  g_pb z 2 (horizIdx4 i) - z 0 * g_pb z 3 (horizIdx4 i)

private def flatHorizVec4 (g_pb : Sym2Field4) (z : Vec4) (i : Fin 2) : Vec4 :=
  basisVec4 (horizIdx4 i) -
    (flatOmegaTheta4 g_pb z i) • basisVec4 2 -
    (flatOmegaPhi4 g_pb z i) • basisVec4 3

private def flatSigmaMat2 (g_pb : Sym2Field4) (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    g_pb z (horizIdx4 i) (horizIdx4 j) -
      z 0 * flatOmegaTheta4 g_pb z i * flatOmegaTheta4 g_pb z j -
      flatOmegaTheta4 g_pb z i * flatOmegaPhi4 g_pb z j -
      flatOmegaPhi4 g_pb z i * flatOmegaTheta4 g_pb z j

/-- Algebraic horizontal/vertical block decomposition of any symmetric `4 × 4` matrix field `g_pb`
satisfying `g_pb z 2 2 = z 0`, `g_pb z 2 3 = g_pb z 3 2 = 1`, `g_pb z 3 3 = 0`:
`(flatSigmaMat2 g_pb z)` is symmetric with `(flatSigmaMat2 g_pb z).det = -(g_pb z).det`, and
`quadForm4 (g_pb z) w` splits into `flatSigmaMat2` plus the null-normalized `2D` fiber quadratic
form. -/
private lemma flat_fiber_algebraic_decomp4
    {g_pb : Sym2Field4} {z : Vec4}
    (hsym : (g_pb z).IsSymm)
    (h22 : g_pb z 2 2 = z 0) (h23 : g_pb z 2 3 = 1)
    (h32 : g_pb z 3 2 = 1) (h33 : g_pb z 3 3 = 0) :
    (flatSigmaMat2 g_pb z).IsSymm ∧
    (flatSigmaMat2 g_pb z).det = -(g_pb z).det ∧
    (∀ w : Vec4,
      quadForm4 (g_pb z) w =
        (∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb z i j * w (horizIdx4 i) * w (horizIdx4 j)) +
        z 0 * (flatOmegaTheta4 g_pb z 0 * w 0 + flatOmegaTheta4 g_pb z 1 * w 1 + w 2) ^ 2 +
        2 * (flatOmegaTheta4 g_pb z 0 * w 0 + flatOmegaTheta4 g_pb z 1 * w 1 + w 2) *
            (flatOmegaPhi4 g_pb z 0 * w 0 + flatOmegaPhi4 g_pb z 1 * w 1 + w 3)) ∧
    (∀ i : Fin 2, ∀ w : Vec4,
      (∑ β : Fin 4, g_pb z (horizIdx4 i) β * w β) =
        (∑ j : Fin 2, flatSigmaMat2 g_pb z i j * w (horizIdx4 j)) +
        flatOmegaTheta4 g_pb z i * (∑ β : Fin 4, g_pb z 2 β * w β) +
        flatOmegaPhi4 g_pb z i * (∑ β : Fin 4, g_pb z 3 β * w β)) := by
  have hgs : ∀ a b : Fin 4, g_pb z a b = g_pb z b a := fun a b => by
    have := congr_fun (congr_fun hsym b) a
    simpa [Matrix.transpose_apply] using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, flatSigmaMat2, Matrix.of_apply]
    rw [hgs (horizIdx4 j) (horizIdx4 i)]; ring
  · let colL : Fin 4 → Vec4 :=
      ![flatHorizVec4 g_pb z 0, flatHorizVec4 g_pb z 1, basisVec4 2, basisVec4 3]
    let L : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ a => colL a μ
    have hL_det : L.det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      have h00 : L 0 0 = 1 := by simp [L, colL, flatHorizVec4, basisVec4_apply]
      have h01 : L 0 1 = 0 := by simp [L, colL, flatHorizVec4, basisVec4_apply]
      have h02 : L 0 2 = 0 := by simp [L, colL, basisVec4_apply]
      have h03 : L 0 3 = 0 := by simp [L, colL, basisVec4_apply]
      rw [h00, h01, h02, h03]
      simp [L, colL, flatHorizVec4, basisVec4_apply, Matrix.det_fin_three,
        Matrix.submatrix_apply, Fin.succAbove]
    let B : Matrix (Fin 4) (Fin 4) ℝ := L.transpose * g_pb z * L
    have hB_eq :
        B = !![flatSigmaMat2 g_pb z 0 0, flatSigmaMat2 g_pb z 0 1, 0, 0;
               flatSigmaMat2 g_pb z 1 0, flatSigmaMat2 g_pb z 1 1, 0, 0;
               0, 0, z 0, 1;
               0, 0, 1, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        (simp [B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, L, colL,
           flatHorizVec4, flatSigmaMat2, flatOmegaTheta4, flatOmegaPhi4,
           basisVec4_apply, h22, h23, h32, h33,
           hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 0 1]
         try ring)
    have hB_det1 : B.det = (g_pb z).det := by
      dsimp [B]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det]
      ring
    have hB_det2 : B.det = -(flatSigmaMat2 g_pb z).det := by
      rw [hB_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [Fin.isValue,
        Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succAbove,
        Matrix.det_fin_two]
      norm_num
      ring
    linarith only [hB_det1, hB_det2]
  · intro w
    unfold quadForm4 bilinForm4 flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
      horizIdx4_zero, horizIdx4_one]
    rw [h22, h23, h32, h33, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 0 1]
    ring
  · intro i w
    fin_cases i
    · unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Fin.zero_eta, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, horizIdx4_zero, horizIdx4_one]
      rw [h22, h23, h32, h33, hgs 0 2, hgs 0 3]
      ring
    · unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Fin.mk_one, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Fin.isValue, horizIdx4_zero, horizIdx4_one]
      rw [h22, h23, h32, h33, hgs 1 2, hgs 1 3, hgs 1 0]
      ring

/-- Diffeomorphism pullback of `papapetrouFourForm4 T Z X g (Ψ_chart z) = 0`: if `T`, `Z`, `X`
push forward from `T_pb`, `Z_pb`, `X_pb` via `jacobianMat4 Ψ_chart` on an open subset `U_sub ⊆ U_z`
mapping into `U_X` (where `g` is smooth Lorentzian and `X` is a smooth Killing vector field), then
the pulled-back coordinate 4-form `T_pb♭ ∧ Z_pb♭ ∧ d(X_pb♭)` vanishes at `z`. -/
private lemma papapetrouFourForm4_pullback_zero
    {g g_pb : Sym2Field4} {U_z U_sub U_X : Set Vec4}
    (hUz_open : IsOpen U_z) (hUsub_open : IsOpen U_sub) (hUsub_sub : U_sub ⊆ U_z)
    (hg_UX : IsSmoothLorentzianMetric4 g U_X)
    {Ψ_chart : Vec4 → Vec4} (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart U_z)
    (hg_pb : g_pb = pullbackSym2_4 Ψ_chart g)
    (hmaps_sub : MapsTo Ψ_chart U_sub U_X)
    {T Z X T_pb Z_pb X_pb : VecField4}
    (hX_kill : IsKillingField4 X g U_X)
    (hT_push : ∀ y ∈ U_sub, T (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (T_pb y))
    (hZ_push : ∀ y ∈ U_sub, Z (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (Z_pb y))
    (hX_push : ∀ y ∈ U_sub, X (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (X_pb y))
    {z : Vec4} (hz : z ∈ U_sub)
    (hpap0 : papapetrouFourForm4 T Z X g (Ψ_chart z) = 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d *
        covectorLower4 g_pb T_pb z a *
        covectorLower4 g_pb Z_pb z b *
        (pderiv4 c (fun y => covectorLower4 g_pb X_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb X_pb y c) z)) = 0 := by
  have hz_Uz : z ∈ U_z := hUsub_sub hz
  let p : Vec4 := Ψ_chart z
  have hp_UX : p ∈ U_X := hmaps_sub hz
  let J_fn : Fin 4 → Fin 4 → ℝ := fun α a => jacobianMat4 Ψ_chart z α a
  have hlow_pb : ∀ (V V_pb : VecField4),
      (∀ y ∈ U_sub, V (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (V_pb y)) →
      ∀ y ∈ U_sub, ∀ a : Fin 4,
        covectorLower4 g_pb V_pb y a =
          ∑ α : Fin 4, pderiv4 a (fun w => Ψ_chart w α) y * covectorLower4 g V (Ψ_chart y) α := by
    intro V V_pb hpush y hy a
    unfold covectorLower4
    simp_rw [hg_pb, pullbackSym2_4_apply, hpush y hy]
    unfold jacobianMat4
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]
    ring
  have hT_low_z : ∀ a : Fin 4,
      covectorLower4 g_pb T_pb z a = ∑ α : Fin 4, J_fn α a * covectorLower4 g T p α :=
    fun a => hlow_pb T T_pb hT_push z hz a
  have hZ_low_z : ∀ b : Fin 4,
      covectorLower4 g_pb Z_pb z b = ∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β :=
    fun b => hlow_pb Z Z_pb hZ_push z hz b
  have hX_low_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => covectorLower4 g X w α) U_X :=
    fun α => ContDiffOn.sum fun ρ _ => (hg_UX.smooth α ρ).mul (hX_kill.smooth ρ)
  have hX_low_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun w => covectorLower4 g X w α) p :=
    fun α => (((hX_low_cd α).contDiffAt (hg_UX.open_domain.mem_nhds hp_UX)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hΨ_d : DifferentiableAt ℝ Ψ_chart z :=
    ((hΨ_cd.contDiffAt (hUz_open.mem_nhds hz_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hpΨ_d : ∀ d α : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun w => Ψ_chart w α)) z :=
    fun d α =>
      (((contDiffOn_pderiv4_top d hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)).contDiffAt
        (hUz_open.mem_nhds hz_Uz)).of_le (by simp)).differentiableAt one_ne_zero
  have hXcomp_d : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => covectorLower4 g X (Ψ_chart y) α) z :=
    fun α => (hX_low_d α).comp z hΨ_d
  have hcurl_pb : ∀ c d : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb X_pb y d) z -
      pderiv4 d (fun y => covectorLower4 g_pb X_pb y c) z =
        2 * ∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ := by
    intro c d
    have hev_d : (fun y => covectorLower4 g_pb X_pb y d) =ᶠ[𝓝 z]
        fun y => ∑ α : Fin 4,
          pderiv4 d (fun w => Ψ_chart w α) y * covectorLower4 g X (Ψ_chart y) α := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy
      exact hlow_pb X X_pb hX_push y hy d
    have hev_c : (fun y => covectorLower4 g_pb X_pb y c) =ᶠ[𝓝 z]
        fun y => ∑ α : Fin 4,
          pderiv4 c (fun w => Ψ_chart w α) y * covectorLower4 g X (Ψ_chart y) α := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy
      exact hlow_pb X X_pb hX_push y hy c
    rw [pderiv4_eq_of_eventuallyEq hev_d c, pderiv4_eq_of_eventuallyEq hev_c d,
        pderiv4_sum univ (fun α _ => (hpΨ_d d α).fun_mul (hXcomp_d α)) c,
        pderiv4_sum univ (fun α _ => (hpΨ_d c α).fun_mul (hXcomp_d α)) d]
    have hstep1 : ∀ m n : Fin 4,
        (∑ α : Fin 4,
          pderiv4 m (fun y => pderiv4 n (fun w => Ψ_chart w α) y *
            covectorLower4 g X (Ψ_chart y) α) z) =
        (∑ α : Fin 4,
          pderiv4 m (pderiv4 n (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α n * J_fn γ m * pderiv4 γ (fun w => covectorLower4 g X w α) p) := by
      intro m n
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pderiv4_mul (hpΨ_d n α) (hXcomp_d α) m,
          pderiv4_comp_vec4 (hX_low_d α) hΨ_d m]
      dsimp [J_fn, p, jacobianMat4]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ => by ring
    rw [hstep1 c d, hstep1 d c]
    have hcomm_sum :
        (∑ α : Fin 4,
          pderiv4 c (pderiv4 d (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) =
        (∑ α : Fin 4,
          pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      have hΨα_cd2 : ContDiffAt ℝ 2 (fun w => Ψ_chart w α) z :=
        (((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd).contDiffAt
          (hUz_open.mem_nhds hz_Uz)).of_le (by simp)
      rw [pderiv4_comm c d hΨα_cd2]
    rw [hcomm_sum]
    have hswap :
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α d * J_fn γ c * pderiv4 γ (fun w => covectorLower4 g X w α) p) =
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * pderiv4 γ (fun w => covectorLower4 g X w δ) p) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    have hswap2 :
        (∑ α : Fin 4, ∑ γ : Fin 4,
          J_fn α c * J_fn γ d * pderiv4 γ (fun w => covectorLower4 g X w α) p) =
        (∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d * pderiv4 δ (fun w => covectorLower4 g X w γ) p) := by
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hswap, hswap2]
    have hdiff_sum :
        ((∑ α : Fin 4,
            pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            J_fn γ c * J_fn δ d * pderiv4 γ (fun w => covectorLower4 g X w δ) p) -
        ((∑ α : Fin 4,
            pderiv4 d (pderiv4 c (fun w => Ψ_chart w α)) z * covectorLower4 g X p α) +
          ∑ γ : Fin 4, ∑ δ : Fin 4,
            J_fn γ c * J_fn δ d * pderiv4 δ (fun w => covectorLower4 g X w γ) p) =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J_fn γ c * J_fn δ d *
            (pderiv4 γ (fun w => covectorLower4 g X w δ) p -
             pderiv4 δ (fun w => covectorLower4 g X w γ) p) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun δ _ => by ring
    rw [hdiff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [covDerivCovec4_killing_eq_half_curl hg_UX hX_kill hp_UX γ δ]
    ring
  simp_rw [hT_low_z, hZ_low_z, hcurl_pb]
  -- Factor `a ↔ α`, `b ↔ β`, `(c, d) ↔ (γ, δ)` and apply `sum_leviCivita4_mul_four_eq_det`
  have hcomm4 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, F a b c d α β γ δ) =
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, F a b c d α β γ δ) := by
    intro F
    have h1 : ∀ (G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ x : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, G x α β γ δ) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ x : Fin 4, G x α β γ δ) := by
      intro G
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => h1 _,
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h1 _,
        Finset.sum_congr rfl fun a _ => h1 _,
        h1 _]
  have hfactor :
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        leviCivita4 a b c d * (∑ α : Fin 4, J_fn α a * covectorLower4 g T p α) *
          (∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β) *
          (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ)) =
      2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
          (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d) := by
    have h1 : ∀ a b c d : Fin 4,
        leviCivita4 a b c d * (∑ α : Fin 4, J_fn α a * covectorLower4 g T p α) *
          (∑ β : Fin 4, J_fn β b * covectorLower4 g Z p β) *
          (2 * ∑ γ : Fin 4, ∑ δ : Fin 4, J_fn γ c * J_fn δ d * covDerivCovec4 g X p γ δ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          2 * (covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
            (J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) := by
      intro a b c d
      rw [Finset.mul_sum (a := leviCivita4 a b c d), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum (a := leviCivita4 a b c d * (J_fn α a * covectorLower4 g T p α)),
          Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum (a := (2 : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.mul_sum (a := (2 : ℝ)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ => by ring
    have h2 :
        2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
            (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            2 * (covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
              (J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d)) := by
      simp_rw [Finset.mul_sum]
    simp_rw [h1]
    rw [h2, hcomm4]
  rw [hfactor]
  have hdet_J : ∀ α β γ δ : Fin 4,
      (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        J_fn α a * J_fn β b * J_fn γ c * J_fn δ d * leviCivita4 a b c d) =
      leviCivita4 α β γ δ * (jacobianMat4 Ψ_chart z).det :=
    fun α β γ δ => sum_leviCivita4_mul_four_eq_det (jacobianMat4 Ψ_chart z) α β γ δ
  simp_rw [hdet_J]
  have hdet_out :
      2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        covectorLower4 g T p α * covectorLower4 g Z p β * covDerivCovec4 g X p γ δ *
          (leviCivita4 α β γ δ * (jacobianMat4 Ψ_chart z).det)) =
      2 * (jacobianMat4 Ψ_chart z).det * papapetrouFourForm4 T Z X g p := by
    unfold papapetrouFourForm4
    simp_rw [mul_assoc]
    rw [sum_perm_fin4_eq_sum_leviCivita4
      (fun α β γ δ => covectorLower4 g T p α *
        (covectorLower4 g Z p β * covDerivCovec4 g X p γ δ))]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
  rw [hdet_out, hpap0, mul_zero]

/-- Explicit 6-term expansion of the 4D Levi-Civita contraction against a skew-symmetric 2-form. -/
private lemma sum_leviCivita4_wedge_curl4
    (T_l Z_l : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a b c d * T_l a * Z_l b * (F c d - F d c)) =
    2 * ((T_l 0 * Z_l 1 - T_l 1 * Z_l 0) * (F 2 3 - F 3 2) -
         (T_l 0 * Z_l 2 - T_l 2 * Z_l 0) * (F 1 3 - F 3 1) +
         (T_l 0 * Z_l 3 - T_l 3 * Z_l 0) * (F 1 2 - F 2 1) +
         (T_l 1 * Z_l 2 - T_l 2 * Z_l 1) * (F 0 3 - F 3 0) -
         (T_l 1 * Z_l 3 - T_l 3 * Z_l 1) * (F 0 2 - F 2 0) +
         (T_l 2 * Z_l 3 - T_l 3 * Z_l 2) * (F 0 1 - F 1 0)) := by
  have hv3 : ((3 : Fin 4).1 : ℝ) = 3 := rfl
  let S2 : Fin 4 → Fin 4 → ℝ := fun a b =>
    ∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * (F c d - F d c)
  have hpull : ∀ a b : Fin 4,
      (∑ c : Fin 4, ∑ d : Fin 4, leviCivita4 a b c d * T_l a * Z_l b * (F c d - F d c)) =
      T_l a * Z_l b * S2 a b := by
    intro a b
    dsimp [S2]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hpull]
  have hdiag : ∀ a : Fin 4, S2 a a = 0 := by
    intro a
    dsimp [S2]
    have h0 : ∀ c d : Fin 4, leviCivita4 a a c d = 0 := fun _ _ => by unfold leviCivita4; ring
    simp [h0]
  have hswap : ∀ a b : Fin 4, S2 b a = -S2 a b := by
    intro a b
    dsimp [S2]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => by rw [leviCivita4_swap12]; ring
  have h01 : S2 0 1 = 2 * (F 2 3 - F 3 2) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h02 : S2 0 2 = -2 * (F 1 3 - F 3 1) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h03 : S2 0 3 = 2 * (F 1 2 - F 2 1) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h12 : S2 1 2 = 2 * (F 0 3 - F 3 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h13 : S2 1 3 = -2 * (F 0 2 - F 2 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  have h23 : S2 2 3 = 2 * (F 0 1 - F 1 0) := by
    dsimp [S2]; simp only [Fin.sum_univ_four, leviCivita4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3]; ring
  simp only [Fin.sum_univ_four, hdiag,
    hswap 0 1, hswap 0 2, hswap 0 3, hswap 1 2, hswap 1 3, hswap 2 3,
    h01, h02, h03, h12, h13, h23]
  ring

/-- Pure `4 × 4` exterior-algebra identity extracting `Ω^ϕ_{01} = 0` from the pulled-back
Papapetrou–Carter circularity equations `T♭ ∧ Z♭ ∧ dT♭ = 0` and `T♭ ∧ Z♭ ∧ dZ♭ = 0` in a
flat-fiber chart. -/
private lemma flat_fiber_circularity_wedge_algebra4
    (T_l Z_l : Fin 4 → ℝ) (dT dZ : Fin 4 → Fin 4 → ℝ)
    (x0 a b ωθ0 ωθ1 ωϕ0 ωϕ1 : ℝ)
    (dωθ0 dωθ1 dωϕ0 dωϕ1 db da : Fin 4 → ℝ)
    (hT : T_l 0 = ωϕ0 + x0 * ωθ0 ∧ T_l 1 = ωϕ1 + x0 * ωθ1 ∧ T_l 2 = x0 ∧ T_l 3 = 1)
    (hZ : Z_l 0 = (ωϕ0 + x0 * ωθ0) * b + ωθ0 * a ∧
          Z_l 1 = (ωϕ1 + x0 * ωθ1) * b + ωθ1 * a ∧
          Z_l 2 = x0 * b + a ∧ Z_l 3 = b)
    (hdT : ∀ c : Fin 4,
      dT c 0 = dωϕ0 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 + x0 * dωθ0 c ∧
      dT c 1 = dωϕ1 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 + x0 * dωθ1 c ∧
      dT c 2 = (if (0 : Fin 4) = c then 1 else 0) ∧
      dT c 3 = 0)
    (hdZ : ∀ c : Fin 4,
      dZ c 0 = (dωϕ0 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 + x0 * dωθ0 c) * b +
               (ωϕ0 + x0 * ωθ0) * db c + dωθ0 c * a + ωθ0 * da c ∧
      dZ c 1 = (dωϕ1 c + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 + x0 * dωθ1 c) * b +
               (ωϕ1 + x0 * ωθ1) * db c + dωθ1 c * a + ωθ1 * da c ∧
      dZ c 2 = (if (0 : Fin 4) = c then 1 else 0) * b + x0 * db c + da c ∧
      dZ c 3 = db c)
    (hd2 : dωθ0 2 = 0 ∧ dωθ1 2 = 0 ∧ dωϕ0 2 = 0 ∧ dωϕ1 2 = 0 ∧
           db 2 = 0 ∧ da 2 = 0 ∧ db 3 = 0 ∧ da 3 = 0)
    (hcT : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * T_l a' * Z_l b' * (dT c d - dT d c)) = 0)
    (hcZ : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * T_l a' * Z_l b' * (dZ c d - dZ d c)) = 0) :
    a ^ 2 * (dωϕ1 0 - dωϕ0 1 - ωϕ0 * dωϕ1 3 + ωϕ1 * dωϕ0 3) = 0 := by
  rw [sum_leviCivita4_wedge_curl4] at hcT hcZ
  simp only [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2,
    hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2,
    (hdT 0).2.1, (hdT 0).2.2.1, (hdT 0).2.2.2,
    (hdT 1).1, (hdT 1).2.2.1, (hdT 1).2.2.2,
    (hdT 2).1, (hdT 2).2.1, (hdT 2).2.2.2,
    (hdT 3).1, (hdT 3).2.1, (hdT 3).2.2.1,
    (hdZ 0).2.1, (hdZ 0).2.2.1, (hdZ 0).2.2.2,
    (hdZ 1).1, (hdZ 1).2.2.1, (hdZ 1).2.2.2,
    (hdZ 2).1, (hdZ 2).2.1, (hdZ 2).2.2.2,
    (hdZ 3).1, (hdZ 3).2.1, (hdZ 3).2.2.1,
    hd2.1, hd2.2.1, hd2.2.2.1, hd2.2.2.2.1,
    hd2.2.2.2.2.1, hd2.2.2.2.2.2.1, hd2.2.2.2.2.2.2.1, hd2.2.2.2.2.2.2.2,
    Fin.isValue, Fin.reduceEq, ↓reduceIte] at hcT hcZ
  linear_combination (-1 / 2 : ℝ) * (a + x0 * b) * hcT + (1 / 2 : ℝ) * x0 * hcZ

/-- Pointwise evaluation of `Ω^ϕ_{01} = 0` in a flat-fiber chart from the pulled-back
Papapetrou–Carter circularity 4-forms, factored out with opaque coefficient functions so
partial-derivative rewrites remain small. -/
private lemma flat_fiber_circularity_curv_pt4
    {g_pb : Sym2Field4} {T_pb Z_pb : VecField4}
    {U_z U_sub : Set Vec4} (hUz_open : IsOpen U_z) (hUsub_open : IsOpen U_sub)
    {ωθ0 ωθ1 ωϕ0 ωϕ1 b_fn a_fn : Vec4 → ℝ} {α0 α1 : ℝ}
    {z : Vec4} (hz_Uz : z ∈ U_z) (hz_sub : z ∈ U_sub)
    (hT_low_eq : ∀ y ∈ U_z,
      covectorLower4 g_pb T_pb y 0 = ωϕ0 y + y 0 * ωθ0 y ∧
      covectorLower4 g_pb T_pb y 1 = ωϕ1 y + y 0 * ωθ1 y ∧
      covectorLower4 g_pb T_pb y 2 = y 0 ∧
      covectorLower4 g_pb T_pb y 3 = 1)
    (hZ_low_eq : ∀ y ∈ U_sub,
      covectorLower4 g_pb Z_pb y 0 = (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y ∧
      covectorLower4 g_pb Z_pb y 1 = (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y ∧
      covectorLower4 g_pb Z_pb y 2 = y 0 * b_fn y + a_fn y ∧
      covectorLower4 g_pb Z_pb y 3 = b_fn y)
    (hd_θ0 : DifferentiableAt ℝ ωθ0 z) (hd_θ1 : DifferentiableAt ℝ ωθ1 z)
    (hd_ϕ0 : DifferentiableAt ℝ ωϕ0 z) (hd_ϕ1 : DifferentiableAt ℝ ωϕ1 z)
    (hd_b : DifferentiableAt ℝ b_fn z) (hd_a : DifferentiableAt ℝ a_fn z)
    (hp2 : pderiv4 2 ωθ0 z = 0 ∧ pderiv4 2 ωθ1 z = 0 ∧
           pderiv4 2 ωϕ0 z = 0 ∧ pderiv4 2 ωϕ1 z = 0 ∧
           pderiv4 2 b_fn z = 0 ∧ pderiv4 2 a_fn z = 0 ∧
           pderiv4 3 b_fn z = 0 ∧ pderiv4 3 a_fn z = 0)
    (hcT : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * covectorLower4 g_pb T_pb z a' * covectorLower4 g_pb Z_pb z b' *
        (pderiv4 c (fun y => covectorLower4 g_pb T_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb T_pb y c) z)) = 0)
    (hcZ : (∑ a' : Fin 4, ∑ b' : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      leviCivita4 a' b' c d * covectorLower4 g_pb T_pb z a' * covectorLower4 g_pb Z_pb z b' *
        (pderiv4 c (fun y => covectorLower4 g_pb Z_pb y d) z -
         pderiv4 d (fun y => covectorLower4 g_pb Z_pb y c) z)) = 0)
    (ha_ne : a_fn z ≠ 0)
    (hp3_0 : pderiv4 3 ωϕ0 z = -α0) (hp3_1 : pderiv4 3 ωϕ1 z = -α1) :
    (pderiv4 0 ωϕ1 z + ωϕ0 z * α1) - (pderiv4 1 ωϕ0 z + ωϕ1 z * α0) = 0 := by
  have hd_y0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
  have hpT : ∀ c : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 0) z =
        pderiv4 c ωϕ0 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 z + z 0 * pderiv4 c ωθ0 z ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 1) z =
        pderiv4 c ωϕ1 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 z + z 0 * pderiv4 c ωθ1 z ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 2) z =
        (if (0 : Fin 4) = c then 1 else 0) ∧
      pderiv4 c (fun y => covectorLower4 g_pb T_pb y 3) z = 0 := by
    intro c
    have hev0 : (fun y => covectorLower4 g_pb T_pb y 0) =ᶠ[𝓝 z] fun y => ωϕ0 y + y 0 * ωθ0 y := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).1
    have hev1 : (fun y => covectorLower4 g_pb T_pb y 1) =ᶠ[𝓝 z] fun y => ωϕ1 y + y 0 * ωθ1 y := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.1
    have hev2 : (fun y => covectorLower4 g_pb T_pb y 2) =ᶠ[𝓝 z] fun y => y 0 := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.2.1
    have hev3 : (fun y => covectorLower4 g_pb T_pb y 3) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz_Uz] with y hy; exact (hT_low_eq y hy).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pderiv4_eq_of_eventuallyEq hev0 c, pderiv4_add hd_ϕ0 (hd_y0.fun_mul hd_θ0) c,
          pderiv4_mul hd_y0 hd_θ0 c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev1 c, pderiv4_add hd_ϕ1 (hd_y0.fun_mul hd_θ1) c,
          pderiv4_mul hd_y0 hd_θ1 c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev2 c, pderiv4_coord c 0 z]
    · rw [pderiv4_eq_of_eventuallyEq hev3 c, pderiv4_const]
  have hpZ : ∀ c : Fin 4,
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 0) z =
        (pderiv4 c ωϕ0 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ0 z + z 0 * pderiv4 c ωθ0 z) *
          b_fn z +
        (ωϕ0 z + z 0 * ωθ0 z) * pderiv4 c b_fn z +
        pderiv4 c ωθ0 z * a_fn z + ωθ0 z * pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 1) z =
        (pderiv4 c ωϕ1 z + (if (0 : Fin 4) = c then 1 else 0) * ωθ1 z + z 0 * pderiv4 c ωθ1 z) *
          b_fn z +
        (ωϕ1 z + z 0 * ωθ1 z) * pderiv4 c b_fn z +
        pderiv4 c ωθ1 z * a_fn z + ωθ1 z * pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 2) z =
        (if (0 : Fin 4) = c then 1 else 0) * b_fn z + z 0 * pderiv4 c b_fn z + pderiv4 c a_fn z ∧
      pderiv4 c (fun y => covectorLower4 g_pb Z_pb y 3) z = pderiv4 c b_fn z := by
    intro c
    have hev0 : (fun y => covectorLower4 g_pb Z_pb y 0) =ᶠ[𝓝 z]
        fun y => (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).1
    have hev1 : (fun y => covectorLower4 g_pb Z_pb y 1) =ᶠ[𝓝 z]
        fun y => (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.1
    have hev2 : (fun y => covectorLower4 g_pb Z_pb y 2) =ᶠ[𝓝 z]
        fun y => y 0 * b_fn y + a_fn y := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.2.1
    have hev3 : (fun y => covectorLower4 g_pb Z_pb y 3) =ᶠ[𝓝 z] b_fn := by
      filter_upwards [hUsub_open.mem_nhds hz_sub] with y hy; exact (hZ_low_eq y hy).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pderiv4_eq_of_eventuallyEq hev0 c,
          pderiv4_add ((hd_ϕ0.fun_add (hd_y0.fun_mul hd_θ0)).fun_mul hd_b) (hd_θ0.fun_mul hd_a) c,
          pderiv4_mul (hd_ϕ0.fun_add (hd_y0.fun_mul hd_θ0)) hd_b c,
          pderiv4_add hd_ϕ0 (hd_y0.fun_mul hd_θ0) c,
          pderiv4_mul hd_y0 hd_θ0 c, pderiv4_mul hd_θ0 hd_a c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev1 c,
          pderiv4_add ((hd_ϕ1.fun_add (hd_y0.fun_mul hd_θ1)).fun_mul hd_b) (hd_θ1.fun_mul hd_a) c,
          pderiv4_mul (hd_ϕ1.fun_add (hd_y0.fun_mul hd_θ1)) hd_b c,
          pderiv4_add hd_ϕ1 (hd_y0.fun_mul hd_θ1) c,
          pderiv4_mul hd_y0 hd_θ1 c, pderiv4_mul hd_θ1 hd_a c, pderiv4_coord c 0 z]; ring
    · rw [pderiv4_eq_of_eventuallyEq hev2 c, pderiv4_add (hd_y0.fun_mul hd_b) hd_a c,
          pderiv4_mul hd_y0 hd_b c, pderiv4_coord c 0 z]
    · rw [pderiv4_eq_of_eventuallyEq hev3 c]
  have hcomb :
      (a_fn z) ^ 2 *
        (pderiv4 0 ωϕ1 z - pderiv4 1 ωϕ0 z -
          ωϕ0 z * pderiv4 3 ωϕ1 z + ωϕ1 z * pderiv4 3 ωϕ0 z) = 0 :=
    flat_fiber_circularity_wedge_algebra4
      (fun a' => covectorLower4 g_pb T_pb z a')
      (fun b' => covectorLower4 g_pb Z_pb z b')
      (fun c d => pderiv4 c (fun y => covectorLower4 g_pb T_pb y d) z)
      (fun c d => pderiv4 c (fun y => covectorLower4 g_pb Z_pb y d) z)
      (z 0) (a_fn z) (b_fn z) (ωθ0 z) (ωθ1 z) (ωϕ0 z) (ωϕ1 z)
      (fun c => pderiv4 c ωθ0 z) (fun c => pderiv4 c ωθ1 z)
      (fun c => pderiv4 c ωϕ0 z) (fun c => pderiv4 c ωϕ1 z)
      (fun c => pderiv4 c b_fn z) (fun c => pderiv4 c a_fn z)
      (hT_low_eq z hz_Uz) (hZ_low_eq z hz_sub) hpT hpZ hp2 hcT hcZ
  have hcurv0 := (mul_eq_zero.mp hcomb).resolve_left (pow_ne_zero 2 ha_ne)
  rw [hp3_0, hp3_1] at hcurv0
  linarith only [hcurv0]

/-- **Radu `(5.12)–(5.16)`**: in a flat-fiber ergosurface chart `(Ψ_chart, Ξ_chart)` on
`U_z = flatChartBox4 δ_x δ_ϕ ↔ stationaryCylinder4 V_q` with `V_q ⊆ S.Q \ closure P.C_minus`,
for any `(H, Z, Φ)` satisfying `IsMaximalFamilyExt4 S P ε₀ H Z Φ`:
1. `Ψ_chart z ∈ stationaryCylinder4 (extDomain3 S P H) ↔ ![z 0, z 1] ∈ O` for `z ∈ U_z`, `0 < z 0`,
   where `O = {x ∈ flatBox2 δ_x | 0 < x 0 ∧ Ψ_chart ![x 0, x 1, 0, 0] ∈ stationaryCylinder4 (extDomain3 S P H)}`;
2. `spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O` for `z ∈ U_z`, `0 < z 0`;
3. At every `z ∈ U_z` with `![z 0, z 1] ∈ closure O`, the horizontal metric `flatSigmaMat2 g_pb`,
   all its first partial derivatives, `∂_ϕ ω_ϕ = -α`, and `Ω^ϕ_{01} = 0` agree with their
   `(θ, ϕ)`-independent boundary closures `(σ₀, α_fn)`. -/
private lemma flat_fiber_product_domain_and_closure_identities4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {δ_x δ_ϕ : ℝ} (hδ_ϕ_pos : 0 < δ_ϕ)
    {V_q : Set Vec3} (hVq_open : IsOpen V_q)
    (hVq_sub : V_q ⊆ S.Q \ closure P.C_minus)
    {Ψ_chart Ξ_chart : Vec4 → Vec4}
    (hΨ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_chart (flatChartBox4 δ_x δ_ϕ))
    (hΞ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ξ_chart (stationaryCylinder4 V_q))
    (hmaps_Ψ : MapsTo Ψ_chart (flatChartBox4 δ_x δ_ϕ) (stationaryCylinder4 V_q))
    (hmaps_Ξ : MapsTo Ξ_chart (stationaryCylinder4 V_q) (flatChartBox4 δ_x δ_ϕ))
    (hleft : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, Ξ_chart (Ψ_chart z) = z)
    (hright : ∀ p ∈ stationaryCylinder4 V_q, Ψ_chart (Ξ_chart p) = p)
    (hΞ0_eq : ∀ p ∈ stationaryCylinder4 V_q,
      Ξ_chart p 0 = killingNorm4 stationaryVec4 S.g p)
    (hΞ1_pderiv : ∀ p ∈ stationaryCylinder4 V_q, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Ξ_chart y 1) p = twistOneForm4 S.g stationaryVec4 p μ)
    (hΨ_shift : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ s : ℝ,
      Ψ_chart ![z 0, z 1, z 2 + s, z 3] = stationaryFlow4 s (Ψ_chart z))
    (hjac_col2 : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ μ : Fin 4,
      jacobianMat4 Ψ_chart z μ 2 = stationaryVec4 (Ψ_chart z) μ)
    (hdet_symm_neg : ∀ z ∈ flatChartBox4 δ_x δ_ϕ,
      IsUnit (jacobianMat4 Ψ_chart z).det ∧
      (pullbackSym2_4 Ψ_chart S.g z).IsSymm ∧
      (pullbackSym2_4 Ψ_chart S.g z).det < 0)
    (hg_theta_indep : ∀ z ∈ flatChartBox4 δ_x δ_ϕ, ∀ θ : ℝ,
      pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, θ, z 3] =
        pullbackSym2_4 Ψ_chart S.g ![z 0, z 1, 0, z 3])
    (hfiber_block : ∀ z ∈ flatChartBox4 δ_x δ_ϕ,
      pullbackSym2_4 Ψ_chart S.g z 2 2 = z 0 ∧
      pullbackSym2_4 Ψ_chart S.g z 2 3 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 2 = 1 ∧
      pullbackSym2_4 Ψ_chart S.g z 3 3 = 0) :
    let U_z : Set Vec4 := flatChartBox4 δ_x δ_ϕ
    let U_H : Set Vec4 := stationaryCylinder4 (extDomain3 S P H)
    let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
    let O : Set Vec2 :=
      {x ∈ flatBox2 δ_x | 0 < x 0 ∧ Ψ_chart ![x 0, x 1, 0, 0] ∈ U_H}
    let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun z => flatSigmaMat2 g_pb ![z 0, z 1, 0, 0]
    let α_fn : Vec4 → Fin 2 → ℝ :=
      fun z i => -pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) ![z 0, z 1, 0, 0]
    IsOpen O ∧
    (∀ z ∈ U_z, 0 < z 0 → (Ψ_chart z ∈ U_H ↔ ![z 0, z 1] ∈ O)) ∧
    (∀ z ∈ U_z, 0 < z 0 →
      (spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O)) ∧
    (∀ z ∈ U_z, ![z 0, z 1] ∈ closure O →
      (∀ i j : Fin 2, flatSigmaMat2 g_pb z i j = σ₀ z i j) ∧
      (∀ μ : Fin 4, ∀ i j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z =
          pderiv4 μ (fun y => σ₀ y i j) z) ∧
      (∀ i : Fin 2,
        pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -α_fn z i) ∧
      (pderiv4 0 (fun y => flatOmegaPhi4 g_pb y 1) z +
        flatOmegaPhi4 g_pb z 0 * α_fn z 1) -
      (pderiv4 1 (fun y => flatOmegaPhi4 g_pb y 0) z +
        flatOmegaPhi4 g_pb z 1 * α_fn z 0) = 0) := by
  intro U_z U_H g_pb O σ₀ α_fn
  have hfiber_g : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0 :=
    hfiber_block
  have hg_theta_g : ∀ y ∈ U_z, ∀ θ : ℝ,
      g_pb ![y 0, y 1, θ, y 3] = g_pb ![y 0, y 1, 0, y 3] :=
    hg_theta_indep
  have hUz_open : IsOpen U_z := isOpen_flatChartBox4 δ_x δ_ϕ
  let U_p : Set Vec4 := stationaryCylinder4 V_q
  have hUp_open : IsOpen U_p := isOpen_stationaryCylinder4 hVq_open
  have hWH_open : IsOpen (extDomain3 S P H) := isOpen_extDomain3 S P hfam.H_compact
  have hUH_open : IsOpen U_H := isOpen_stationaryCylinder4 hWH_open
  have hVq_Q : V_q ⊆ S.Q := fun _ hq => (hVq_sub hq).1
  have hVq_Ω : V_q ⊆ S.Ω₃ := hVq_Q.trans S.Q_sub_Ω₃
  have hUp_sub_Ω : U_p ⊆ stationaryCylinder4 S.Ω₃ := fun _ hp => hVq_Ω hp
  have hWH_sub_Ω : extDomain3 S P H ⊆ S.Ω₃ := (extDomain3_subset_Q S P H).trans S.Q_sub_Ω₃
  have hpflow : IsPeriodicKillingFlow4 Z Φ S.g U_H :=
    hfam.periodic_flow.toIsPeriodicKillingFlow4
  have hpb_Φ : ∀ t : ℝ, ∀ p ∈ U_H, pullbackSym2_4 (Φ t) S.g p = S.g p :=
    (spatial_flow_pullbackMetric3_and_jac_bound S hWH_open hWH_sub_Ω hpflow).2.2.2.2.1
  have hadm := hfam.toAdmissible
  obtain ⟨hcirc, hZ_twist, _⟩ := admissible_ext_circularity_and_spacelike S P hadm
  obtain ⟨horbit_pos, haxis_excl⟩ := admissible_ext_orbitArea_pos_and_axis_exclusion S P hadm
  let Z_pb : VecField4 := fun z μ =>
    dirDeriv4 (fun y => Ξ_chart y μ) (Ψ_chart z) (Z (Ψ_chart z))
  let U_sub : Set Vec4 := {z ∈ U_z | Ψ_chart z ∈ U_H}
  have hUsub_open : IsOpen U_sub := hΨ_cd.continuousOn.isOpen_inter_preimage hUz_open hUH_open
  have hpull_Z :
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Z_pb z μ) U_sub) ∧
      (∀ z ∈ U_sub, Z (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (Z_pb z)) ∧
      (∀ z ∈ U_sub, ∀ μ ν : Fin 4, lieDerivMetric4 Z_pb g_pb z μ ν = 0) :=
    lieDerivMetric4_pullback_eq_zero_of_isometry_flow S hUz_open hUp_open hUH_open hUp_sub_Ω
      hΨ_cd hΞ_cd hmaps_Ψ hmaps_Ξ hleft hright hpflow hpb_Φ
  obtain ⟨hZ_pb_cd, hZ_push, hZ_pb_kill⟩ := hpull_Z
  -- Smoothness and `θ`-independence of `g_pb`
  have hg_pb_cd : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z a b) U_z := by
    intro a b
    have hfn : (fun z => g_pb z a b) = fun z =>
        ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 a (fun y => Ψ_chart y α) z *
          S.g (Ψ_chart z) α β *
          pderiv4 b (fun y => Ψ_chart y β) z := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z a b
    rw [hfn]
    refine ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ?_
    have hp_a : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 a (fun y => Ψ_chart y α)) U_z :=
      contDiffOn_pderiv4_top a hUz_open ((coordCLM4 α).contDiff.comp_contDiffOn hΨ_cd)
    have hp_b : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 b (fun y => Ψ_chart y β)) U_z :=
      contDiffOn_pderiv4_top b hUz_open ((coordCLM4 β).contDiff.comp_contDiffOn hΨ_cd)
    have hg_ab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S.g (Ψ_chart z) α β) U_z :=
      (S.vacuum.smooth α β).comp hΨ_cd (fun z hz => hUp_sub_Ω (hmaps_Ψ hz))
    exact (hp_a.mul hg_ab).mul hp_b
  have hp2_g_pb : ∀ z ∈ U_z, ∀ a b : Fin 4, pderiv4 2 (fun y => g_pb y a b) z = 0 := by
    intro z hz a b
    refine pderiv4_eq_zero_of_indep
      ((((hg_pb_cd a b).contDiffAt (hUz_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero) ?_
    intro t
    have hsh : z + t • basisVec4 2 = ![z 0, z 1, z 2 + t, z 3] := by
      ext ν; fin_cases ν <;> simp [basisVec4_apply]
    have hz_eta : (![z 0, z 1, z 2, z 3] : Vec4) = z := by ext ν; fin_cases ν <;> rfl
    rw [hsh]
    have h1 := congr_fun (congr_fun (hg_theta_g z hz (z 2 + t)) a) b
    have h2 := congr_fun (congr_fun (hg_theta_g z hz (z 2)) a) b
    rw [hz_eta] at h2
    exact h1.trans h2.symm
  -- `Z` is stationary-invariant (`Z (stationaryFlow4 s p) = Z p` on `U_H`)
  have hZ_stat : ∀ p ∈ U_H, ∀ s : ℝ, Z (stationaryFlow4 s p) = Z p := by
    intro p hp s
    have hsp : stationaryFlow4 s p ∈ U_H := hp
    ext μ
    rw [← hpflow.flow_generator _ hsp μ, ← hpflow.flow_generator _ hp μ]
    have hfn : (fun θ => Φ θ (stationaryFlow4 s p) μ) =
        fun θ => stationaryFlow4 s (Φ θ p) μ := by
      ext θ; rw [hpflow.flow_stationary θ s p hp]
    rw [hfn]
    refine Fin.cases ?_ ?_ μ
    · have hfd : DifferentiableAt ℝ (fun θ => Φ θ p 0) 0 :=
        (((hpflow.flow_smooth 0).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hp⟩)).comp 0
          (contDiffAt_id.prodMk contDiffAt_const) |>.of_le (by simp)).differentiableAt one_ne_zero
      change deriv (fun θ => Φ θ p 0 + s) 0 = deriv (fun θ => Φ θ p 0) 0
      exact (hfd.hasDerivAt.add_const s).deriv
    · intro i; rfl
  -- Structure of `Z_pb` on `U_pos_H := {z ∈ U_sub | 0 < z 0}`: `Z_pb z = ![0, 0, b z, a z]`, `a z ≠ 0`
  have hZ_pb_0 : ∀ z ∈ U_sub, Z_pb z 0 = 0 := by
    intro z hz
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hΞ0_d : DifferentiableAt ℝ (fun y => Ξ_chart y 0) (Φ 0 (Ψ_chart z)) := by
      rw [hpflow.flow_zero _ hz.2]
      exact (((coordCLM4 0).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hfl_d : ∀ α : Fin 4,
        HasDerivAt (fun τ => Φ τ (Ψ_chart z) α) (Z (Φ 0 (Ψ_chart z)) α) 0 :=
      fun α => hpflow.hasDerivAt_flow hUH_open hz.2 0 α
    have hc := hasDerivAt_comp_vec4 hΞ0_d hfl_d
    rw [hpflow.flow_zero _ hz.2] at hc
    -- On small `|τ|`, `Φ τ (Ψ_chart z) ∈ U_p` and `g_{00}(Φ τ p) = g_{00}(p)`
    have hcont_Φp : ContinuousAt (fun τ : ℝ => Φ τ (Ψ_chart z)) 0 := by
      rw [continuousAt_pi]; intro α
      exact (hpflow.hasDerivAt_flow hUH_open hz.2 0 α).continuousAt
    have hev_Up : ∀ᶠ τ : ℝ in 𝓝 0, Φ τ (Ψ_chart z) ∈ U_p :=
      hcont_Φp.preimage_mem_nhds (hUp_open.mem_nhds (by rw [hpflow.flow_zero _ hz.2]; exact hp_Up))
    have hev_const : (fun τ : ℝ => Ξ_chart (Φ τ (Ψ_chart z)) 0) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => killingNorm4 stationaryVec4 S.g (Ψ_chart z) := by
      filter_upwards [hev_Up] with τ hτ_Up
      rw [hΞ0_eq _ hτ_Up]
      have hp_Ω : Ψ_chart z ∈ stationaryCylinder4 S.Ω₃ := hUp_sub_Ω hp_Up
      have hτ_Ω : Φ τ (Ψ_chart z) ∈ stationaryCylinder4 S.Ω₃ := hUp_sub_Ω hτ_Up
      rw [S.killingNorm_stationary_eq_g00, S.killingNorm_stationary_eq_g00]
      -- `jacobianMat4 (Φ τ) (Ψ_chart z) μ 0 = if μ = 0 then 1 else 0`
      have hJ_col0 : ∀ μ : Fin 4,
          jacobianMat4 (Φ τ) (Ψ_chart z) μ 0 = if μ = 0 then 1 else 0 := by
        intro μ
        unfold jacobianMat4; simp only [Matrix.of_apply]
        have hΦμ_d : DifferentiableAt ℝ (fun y => Φ τ y μ) (Ψ_chart z) :=
          ((((hpflow.flow_smooth μ).contDiffAt
            ((isOpen_univ.prod hUH_open).mem_nhds ⟨trivial, hz.2⟩)).comp (Ψ_chart z)
            (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).differentiableAt one_ne_zero
        refine pderiv4_eq_of_hasDerivAt hΦμ_d ?_
        have hfn : (fun s : ℝ => Φ τ (Ψ_chart z + s • basisVec4 0) μ) =
            fun s : ℝ => stationaryFlow4 s (Φ τ (Ψ_chart z)) μ := by
          ext s
          have hsf : Ψ_chart z + s • basisVec4 0 = stationaryFlow4 s (Ψ_chart z) := by
            ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4, basisVec4_apply]
          rw [hsf, hpflow.flow_stationary τ s _ hz.2]
        rw [hfn]
        refine Fin.cases ?_ ?_ μ
        · simp only [↓reduceIte]
          change HasDerivAt (fun s : ℝ => Φ τ (Ψ_chart z) 0 + s) 1 0
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (Φ τ (Ψ_chart z) 0)
        · intro i
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          exact hasDerivAt_const (0 : ℝ) (Φ τ (Ψ_chart z) i.succ)
      have hpb00 := congr_fun (congr_fun (hpb_Φ τ (Ψ_chart z) hz.2) 0) 0
      rw [pullbackSym2_4_apply] at hpb00
      simp only [hJ_col0, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul, zero_mul, mul_one, mul_zero, add_zero] at hpb00
      exact hpb00
    exact hc.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hev_const)
  have hZ_pb_1 : ∀ z ∈ U_sub, Z_pb z 1 = 0 := by
    intro z hz
    dsimp [Z_pb, dirDeriv4]
    simp_rw [hΞ1_pderiv (Ψ_chart z) (hmaps_Ψ hz.1)]
    exact hZ_twist (Ψ_chart z) hz.2
  let b_fn : Vec4 → ℝ := fun z => Z_pb z 2
  let a_fn : Vec4 → ℝ := fun z => Z_pb z 3
  have ha_ne_zero : ∀ z ∈ U_sub, 0 < z 0 → a_fn z ≠ 0 := by
    intro z hz hz0_pos
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hgTT_pos : 0 < killingNorm4 stationaryVec4 S.g (Ψ_chart z) := by
      rw [← hΞ0_eq _ hp_Up, hleft z hz.1]; exact hz0_pos
    have hZ_ne : Z (Ψ_chart z) ≠ 0 := haxis_excl (Ψ_chart z) hz.2 hgTT_pos
    have hW_pos : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g (Ψ_chart z) :=
      horbit_pos (Ψ_chart z) hz.2 hZ_ne
    have hZ_pb_vec : Z_pb z = ![0, 0, b_fn z, a_fn z] := by
      ext μ; fin_cases μ
      · exact hZ_pb_0 z hz
      · exact hZ_pb_1 z hz
      · rfl
      · rfl
    have hT_vec : stationaryVec4 (Ψ_chart z) = (jacobianMat4 Ψ_chart z).mulVec (basisVec4 2) := by
      ext μ
      rw [← hjac_col2 z hz.1 μ]
      simp [Matrix.mulVec, dotProduct, basisVec4_apply]
    have hbil_pb : ∀ u v : Vec4,
        bilinForm4 (S.g (Ψ_chart z))
          ((jacobianMat4 Ψ_chart z).mulVec u) ((jacobianMat4 Ψ_chart z).mulVec v) =
        bilinForm4 (g_pb z) u v := by
      intro u v
      unfold bilinForm4
      simp_rw [show ∀ a b, g_pb z a b = pullbackSym2_4 Ψ_chart S.g z a b from fun _ _ => rfl,
        pullbackSym2_4_apply]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_g z hz.1
    have hW_eq : orbitAreaInvariant4 stationaryVec4 Z S.g (Ψ_chart z) = (a_fn z) ^ 2 := by
      have hZ2 : (![0, 0, b_fn z, a_fn z] : Vec4) 2 = b_fn z := rfl
      have hZ3 : (![0, 0, b_fn z, a_fn z] : Vec4) 3 = a_fn z := rfl
      unfold orbitAreaInvariant4 killingNorm4 quadForm4
      rw [hT_vec, hZ_push z hz, hbil_pb, hbil_pb, hbil_pb, hZ_pb_vec]
      unfold bilinForm4
      simp only [Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, hZ2, hZ3, h22, h23, h32, h33]
      ring
    rw [hW_eq] at hW_pos
    intro ha0; rw [ha0] at hW_pos; norm_num at hW_pos
  -- `θ`-invariance of `U_sub` and `Z_pb`
  have hUsub_shift : ∀ z ∈ U_sub, ∀ s : ℝ, ![z 0, z 1, z 2 + s, z 3] ∈ U_sub := by
    intro z hz s
    refine ⟨hz.1, ?_⟩
    rw [hΨ_shift z hz.1 s]; exact hz.2
  have hZ_pb_shift : ∀ z ∈ U_sub, ∀ s : ℝ, Z_pb ![z 0, z 1, z 2 + s, z 3] = Z_pb z := by
    intro z hz s
    let zs : Vec4 := ![z 0, z 1, z 2 + s, z 3]
    have hzs : zs ∈ U_sub := hUsub_shift z hz s
    have h1 := hZ_push zs hzs
    have h2 := hZ_push z hz
    rw [show Ψ_chart zs = stationaryFlow4 s (Ψ_chart z) from hΨ_shift z hz.1 s,
        hZ_stat (Ψ_chart z) hz.2 s, h2] at h1
    -- `jacobianMat4 Ψ_chart zs = jacobianMat4 Ψ_chart z`? Even simpler: `Ξ_chart (stationaryFlow4 s y) = Ξ_chart y + s • basisVec4 2` on `U_p`!
    have hΞ_shift : ∀ y ∈ U_p,
        Ξ_chart (stationaryFlow4 s y) = ![Ξ_chart y 0, Ξ_chart y 1, Ξ_chart y 2 + s, Ξ_chart y 3] := by
      intro y hy
      let u := Ξ_chart y
      have hu : u ∈ U_z := hmaps_Ξ hy
      have hy_eq : Ψ_chart u = y := hright y hy
      have hsh_u : ![u 0, u 1, u 2 + s, u 3] ∈ U_z := hu
      have hΨ_u := hΨ_shift u hu s
      rw [hy_eq] at hΨ_u
      rw [← hΨ_u, hleft _ hsh_u]
    ext μ
    dsimp only [Z_pb]
    rw [show Ψ_chart zs = stationaryFlow4 s (Ψ_chart z) from hΨ_shift z hz.1 s,
        hZ_stat (Ψ_chart z) hz.2 s]
    unfold dirDeriv4
    refine Finset.sum_congr rfl fun ν _ => congr_arg (Z (Ψ_chart z) ν * ·) ?_
    have hp_Up : Ψ_chart z ∈ U_p := hmaps_Ψ hz.1
    have hsp_Up : stationaryFlow4 s (Ψ_chart z) ∈ U_p := hp_Up
    have hsf_cd : ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 s) := by
      rw [contDiff_pi]; intro α; refine Fin.cases ?_ ?_ α
      · exact (contDiff_coord4 0).add contDiff_const
      · intro i; exact contDiff_coord4 i.succ
    have hsf_d : DifferentiableAt ℝ (stationaryFlow4 s) (Ψ_chart z) :=
      (hsf_cd.contDiffAt.of_le (by simp)).differentiableAt one_ne_zero
    have hJ_sf : ∀ α β : Fin 4,
        jacobianMat4 (stationaryFlow4 s) (Ψ_chart z) α β = if α = β then 1 else 0 := by
      intro α β
      unfold jacobianMat4; simp only [Matrix.of_apply]
      refine Fin.cases ?_ ?_ α
      · change pderiv4 β (fun y : Vec4 => y 0 + s) (Ψ_chart z) = if (0 : Fin 4) = β then 1 else 0
        rw [pderiv4_add (differentiableAt_coord4 0 _) (differentiableAt_const s) β,
            pderiv4_const, add_zero]
        exact pderiv4_coord β 0 (Ψ_chart z)
      · intro i
        exact pderiv4_coord β i.succ (Ψ_chart z)
    have hΞμ_ds : DifferentiableAt ℝ (fun y => Ξ_chart y μ) (stationaryFlow4 s (Ψ_chart z)) :=
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hsp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hΞμ_d0 : DifferentiableAt ℝ (fun y => Ξ_chart y μ) (Ψ_chart z) :=
      (((coordCLM4 μ).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds hp_Up) |>.of_le (by simp)).differentiableAt one_ne_zero
    have hchain := pderiv4_comp_vec4 hΞμ_ds hsf_d ν
    simp only [hJ_sf, Fin.sum_univ_four] at hchain
    have hchain_eq :
        pderiv4 ν (fun y => Ξ_chart (stationaryFlow4 s y) μ) (Ψ_chart z) =
        pderiv4 ν (fun y => Ξ_chart y μ) (stationaryFlow4 s (Ψ_chart z)) := by
      rw [hchain]
      fin_cases ν <;> simp
    rw [← hchain_eq]
    have hev : (fun y => Ξ_chart (stationaryFlow4 s y) μ) =ᶠ[𝓝 (Ψ_chart z)]
        fun y => Ξ_chart y μ + if μ = 2 then s else 0 := by
      filter_upwards [hUp_open.mem_nhds hp_Up] with y hy
      rw [hΞ_shift y hy]
      fin_cases μ <;> simp
    rw [pderiv4_eq_of_eventuallyEq hev ν,
        pderiv4_add hΞμ_d0 (differentiableAt_const _) ν, pderiv4_const, add_zero]
  have hp2_Z_pb : ∀ z ∈ U_sub, ∀ μ : Fin 4, pderiv4 2 (fun y => Z_pb y μ) z = 0 := by
    intro z hz μ
    refine pderiv4_eq_zero_of_indep
      ((((hZ_pb_cd μ).contDiffAt (hUsub_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero) ?_
    intro s
    have hvec : z + s • basisVec4 2 = ![z 0, z 1, z 2 + s, z 3] := by
      ext ν; fin_cases ν <;> simp [basisVec4_apply]
    rw [hvec, hZ_pb_shift z hz s]
  -- Extract Killing consequences on `U_sub` (`0 < z 0`): `∂_3 b = ∂_3 a = 0`, `a * ∂_3 ω_θ = -∂_i b`,
  -- `a * ∂_3 ω_ϕ = -∂_i a`, and `∂_3 σ = 0`
  have hp_g_const : ∀ z ∈ U_z,
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 3 3) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 2 3) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 3 2) z = 0) ∧
      (∀ μ : Fin 4, pderiv4 μ (fun y => g_pb y 2 2) z = if (0 : Fin 4) = μ then 1 else 0) := by
    intro z hz
    have hev33 : (fun y => g_pb y 3 3) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.2.2
    have hev23 : (fun y => g_pb y 2 3) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.1
    have hev32 : (fun y => g_pb y 3 2) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).2.2.1
    have hev22 : (fun y => g_pb y 2 2) =ᶠ[𝓝 z] fun y => y 0 := by
      filter_upwards [hUz_open.mem_nhds hz] with y hy; exact (hfiber_block y hy).1
    refine ⟨fun μ => by rw [pderiv4_eq_of_eventuallyEq hev33 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev23 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev32 μ, pderiv4_const],
      fun μ => by rw [pderiv4_eq_of_eventuallyEq hev22 μ, pderiv4_coord μ 0 z]⟩
  have hp01_Z_pb_zero : ∀ z ∈ U_sub, ∀ μ : Fin 4,
      pderiv4 μ (fun y => Z_pb y 0) z = 0 ∧ pderiv4 μ (fun y => Z_pb y 1) z = 0 := by
    intro z hz μ
    have hev0 : (fun y => Z_pb y 0) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy; exact hZ_pb_0 y hy
    have hev1 : (fun y => Z_pb y 1) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hUsub_open.mem_nhds hz] with y hy; exact hZ_pb_1 y hy
    exact ⟨by rw [pderiv4_eq_of_eventuallyEq hev0 μ, pderiv4_const],
           by rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_const]⟩
  have hp3_b : ∀ z ∈ U_sub, pderiv4 3 b_fn z = 0 := by
    intro z hz
    have hkill := hZ_pb_kill z hz 3 3
    unfold lieDerivMetric4 at hkill
    obtain ⟨hp33, hp23, hp32, _⟩ := hp_g_const z hz.1
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp33,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2, h23, h32, h33] at hkill
    dsimp [b_fn]; linarith only [hkill]
  have hp3_a : ∀ z ∈ U_sub, pderiv4 3 a_fn z = 0 := by
    intro z hz
    have hkill := hZ_pb_kill z hz 2 3
    unfold lieDerivMetric4 at hkill
    obtain ⟨_, hp23, _, _⟩ := hp_g_const z hz.1
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp23,
      (hp01_Z_pb_zero z hz 2).1, (hp01_Z_pb_zero z hz 2).2,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2,
      hp2_Z_pb z hz 2, hp2_Z_pb z hz 3, show pderiv4 3 (fun y => Z_pb y 2) z = 0 from hp3_b z hz,
      h22, h23, h33] at hkill
    dsimp [a_fn]; linarith only [hkill]
  -- Product invariance `(5.12)` via completeness of `(T, Z)`-flows and `ode_unique_on_Icc`
  have hprod_step : ∀ z₀ z₁ : Vec4,
      z₀ ∈ U_z → z₁ ∈ U_z → z₁ 0 = z₀ 0 → z₁ 1 = z₀ 1 → 0 < z₀ 0 →
      Ψ_chart z₀ ∈ U_H → Ψ_chart z₁ ∈ U_H := by
    intro z₀ z₁ hz₀_Uz hz₁_Uz hx0_eq hx1_eq hz₀_pos hp₀_UH
    have hz₀_sub : z₀ ∈ U_sub := ⟨hz₀_Uz, hp₀_UH⟩
    let a₀ : ℝ := a_fn z₀
    let b₀ : ℝ := b_fn z₀
    have ha₀_ne : a₀ ≠ 0 := ha_ne_zero z₀ hz₀_sub hz₀_pos
    let c_ϕ : ℝ := (z₁ 3 - z₀ 3) / a₀
    let c_θ : ℝ := (z₁ 2 - z₀ 2) - b₀ * c_ϕ
    let p₀' : Vec4 := Ψ_chart z₀
    let η : ℝ → Vec4 := fun τ => Φ (τ * c_ϕ) (stationaryFlow4 (τ * c_θ) p₀')
    let z_seg : ℝ → Vec4 := fun τ =>
      ![z₀ 0, z₀ 1, z₀ 2 + τ * (z₁ 2 - z₀ 2), z₀ 3 + τ * (z₁ 3 - z₀ 3)]
    have hz_seg_Uz : ∀ τ ∈ Icc (0 : ℝ) 1, z_seg τ ∈ U_z := by
      intro τ hτ
      refine ⟨hz₀_Uz.1, hz₀_Uz.2.1, ?_⟩
      dsimp [z_seg]
      rw [abs_lt]
      have h03 := abs_lt.mp hz₀_Uz.2.2
      have h13 := abs_lt.mp hz₁_Uz.2.2
      have hconv : z₀ 3 + τ * (z₁ 3 - z₀ 3) = (1 - τ) * z₀ 3 + τ * z₁ 3 := by ring
      rw [hconv]
      rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
      · simpa using h03
      · constructor
        · have h1 : (1 - τ) * (-δ_ϕ) ≤ (1 - τ) * z₀ 3 :=
            mul_le_mul_of_nonneg_left (le_of_lt h03.1) (sub_nonneg.mpr hτ.2)
          have h2 : τ * (-δ_ϕ) < τ * z₁ 3 := mul_lt_mul_of_pos_left h13.1 hτ_pos
          linarith
        · have h1 : (1 - τ) * z₀ 3 ≤ (1 - τ) * δ_ϕ :=
            mul_le_mul_of_nonneg_left (le_of_lt h03.2) (sub_nonneg.mpr hτ.2)
          have h2 : τ * z₁ 3 < τ * δ_ϕ := mul_lt_mul_of_pos_left h13.2 hτ_pos
          linarith
    let ζ : ℝ → Vec4 := fun τ => Ψ_chart (z_seg τ)
    have hη_UH : ∀ τ : ℝ, η τ ∈ U_H := fun τ =>
      hpflow.flow_maps (τ * c_ϕ) _ hp₀_UH
    let X_lin : VecField4 := fun p => c_θ • stationaryVec4 p + c_ϕ • Z p
    have hX_lin_cd : ContDiffOn ℝ (⊤ : ℕ∞) X_lin U_H := by
      rw [contDiffOn_pi]; intro μ
      exact (contDiffOn_const.mul contDiffOn_const).add
        (contDiffOn_const.mul (hpflow.killing.smooth μ))
    have hη_hd : ∀ τ : ℝ, ∀ μ : Fin 4,
        HasDerivAt (fun r => η r μ) (X_lin (η τ) μ) τ := by
      intro τ μ
      -- `η (τ + h) = Φ (h * c_ϕ) (stationaryFlow4 (h * c_θ) (η τ))`
      have hadd_η : ∀ h : ℝ,
          η (τ + h) = Φ (h * c_ϕ) (stationaryFlow4 (h * c_θ) (η τ)) := by
        intro h
        dsimp [η]
        have h1 : (τ + h) * c_ϕ = h * c_ϕ + τ * c_ϕ := by ring
        have h2 : (τ + h) * c_θ = h * c_θ + τ * c_θ := by ring
        have hsf_add : ∀ s₁ s₂ : ℝ, ∀ y : Vec4,
            stationaryFlow4 (s₁ + s₂) y = stationaryFlow4 s₁ (stationaryFlow4 s₂ y) := by
          intro s₁ s₂ y; ext ν; refine Fin.cases ?_ ?_ ν
          · dsimp [stationaryFlow4, spacetimePoint4]; ring
          · intro _; rfl
        have hsf1 : stationaryFlow4 (τ * c_θ) p₀' ∈ U_H := hp₀_UH
        have hsf2 : stationaryFlow4 (h * c_θ) (stationaryFlow4 (τ * c_θ) p₀') ∈ U_H := hp₀_UH
        rw [h1, h2, hsf_add,
            hpflow.flow_add (h * c_ϕ) (τ * c_ϕ) _ hsf2,
            ← hpflow.flow_stationary (τ * c_ϕ) (h * c_θ) _ hsf1]
      let q_τ : Vec4 := η τ
      have hq_UH : q_τ ∈ U_H := hη_UH τ
      -- Compute derivative at `h = 0` via `F_2(u₁, u₂) = Φ u₁ (stationaryFlow4 u₂ q_τ) μ`
      let F2 : ℝ × ℝ → ℝ := fun u => Φ u.1 (stationaryFlow4 u.2 q_τ) μ
      have hF2_d : DifferentiableAt ℝ F2 (0, 0) := by
        have harg2 : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u : ℝ × ℝ => (u.1, stationaryFlow4 u.2 q_τ)) (0, 0) := by
          refine contDiffAt_fst.prodMk ?_
          rw [contDiffAt_pi]; intro α; refine Fin.cases ?_ ?_ α
          · exact contDiffAt_const.add contDiffAt_snd
          · intro _; exact contDiffAt_const
        have hpt0 : (((0 : ℝ), (0 : ℝ)).1, stationaryFlow4 ((0 : ℝ), (0 : ℝ)).2 q_τ) = ((0 : ℝ), q_τ) := by
          have hsf0 : stationaryFlow4 0 q_τ = q_τ := by
            ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
          simp [hsf0]
        have hΦ_at := (hpflow.flow_smooth μ).contDiffAt
          ((isOpen_univ.prod hUH_open).mem_nhds
            (show ((0 : ℝ), q_τ) ∈ Set.univ ×ˢ U_H from ⟨trivial, hq_UH⟩))
        rw [← hpt0] at hΦ_at
        exact ((hΦ_at.comp (0, 0) harg2).of_le (by simp)).differentiableAt one_ne_zero
      have hsf0_q : stationaryFlow4 0 q_τ = q_τ := by
        ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hd1_F2 : HasDerivAt (fun s : ℝ => F2 (s, 0)) (Z q_τ μ) 0 := by
        have hfn : (fun s : ℝ => F2 (s, 0)) = fun s : ℝ => Φ s q_τ μ := by
          ext s; dsimp [F2]; rw [hsf0_q]
        rw [hfn]
        have hd := hpflow.hasDerivAt_flow hUH_open hq_UH 0 μ
        rwa [hpflow.flow_zero _ hq_UH] at hd
      have hd2_F2 : HasDerivAt (fun s : ℝ => F2 (0, s)) (stationaryVec4 q_τ μ) 0 := by
        have hfn : (fun s : ℝ => F2 (0, s)) = fun s : ℝ => stationaryFlow4 s q_τ μ := by
          ext s; dsimp [F2]
          exact congr_fun (hpflow.flow_zero (stationaryFlow4 s q_τ) hq_UH) μ
        rw [hfn]
        refine Fin.cases ?_ ?_ μ
        · change HasDerivAt (fun s : ℝ => q_τ 0 + s) 1 0
          simpa using (hasDerivAt_id' (0 : ℝ)).const_add (q_τ 0)
        · intro i
          exact hasDerivAt_const (0 : ℝ) (q_τ i.succ)
      have hF2_fderiv1 : fderiv ℝ F2 (0, 0) (1, 0) = Z q_τ μ := by
        have hc : HasDerivAt (fun s : ℝ => F2 ((0, 0) + s • ((1 : ℝ), (0 : ℝ))))
            (fderiv ℝ F2 (0, 0) (1, 0)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ)) + s • ((1 : ℝ), (0 : ℝ)))
              (1, 0) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((1 : ℝ), (0 : ℝ))).const_add (0, 0)
          have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0))
              ((0, 0) + (0 : ℝ) • ((1 : ℝ), (0 : ℝ))) := by
            simp [hF2_d.hasFDerivAt]
          exact hat.comp_hasDerivAt (0 : ℝ) hl
        have hfn : (fun s : ℝ => F2 ((0, 0) + s • ((1 : ℝ), (0 : ℝ)))) =
            fun s : ℝ => F2 (s, 0) := by ext s; simp
        rw [hfn] at hc
        exact hc.unique hd1_F2
      have hF2_fderiv2 : fderiv ℝ F2 (0, 0) (0, 1) = stationaryVec4 q_τ μ := by
        have hc : HasDerivAt (fun s : ℝ => F2 ((0, 0) + s • ((0 : ℝ), (1 : ℝ))))
            (fderiv ℝ F2 (0, 0) (0, 1)) 0 := by
          have hl : HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)))
              (0, 1) 0 := by
            simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const ((0 : ℝ), (1 : ℝ))).const_add (0, 0)
          have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0))
              ((0, 0) + (0 : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
            simp [hF2_d.hasFDerivAt]
          exact hat.comp_hasDerivAt (0 : ℝ) hl
        have hfn : (fun s : ℝ => F2 ((0, 0) + s • ((0 : ℝ), (1 : ℝ)))) =
            fun s : ℝ => F2 (0, s) := by ext s; simp
        rw [hfn] at hc
        exact hc.unique hd2_F2
      have hd_h0 : HasDerivAt (fun h : ℝ => F2 (h * c_ϕ, h * c_θ))
          (X_lin q_τ μ) 0 := by
        have hl1 : HasDerivAt (fun h : ℝ => h * c_ϕ) c_ϕ (0 : ℝ) :=
          ((hasDerivAt_id' (0 : ℝ)).mul_const c_ϕ).congr_deriv (one_mul _)
        have hl2 : HasDerivAt (fun h : ℝ => h * c_θ) c_θ (0 : ℝ) :=
          ((hasDerivAt_id' (0 : ℝ)).mul_const c_θ).congr_deriv (one_mul _)
        have hl : HasDerivAt (fun h : ℝ => (h * c_ϕ, h * c_θ)) (c_ϕ, c_θ) (0 : ℝ) :=
          (hl1.hasFDerivAt.prodMk hl2.hasFDerivAt).hasDerivAt.congr_deriv (by ext <;> simp)
        have hat : HasFDerivAt F2 (fderiv ℝ F2 (0, 0)) ((0 : ℝ) * c_ϕ, (0 : ℝ) * c_θ) := by
          simp [hF2_d.hasFDerivAt]
        refine (hat.comp_hasDerivAt (0 : ℝ) hl).congr_deriv ?_
        have hdecomp : ((c_ϕ, c_θ) : ℝ × ℝ) = c_ϕ • (1, 0) + c_θ • (0, 1) := by ext <;> simp
        rw [hdecomp, map_add, map_smul, map_smul, hF2_fderiv1, hF2_fderiv2]
        dsimp [X_lin]; ring
      have hsh : HasDerivAt (fun r : ℝ => r - τ) 1 τ :=
        (hasDerivAt_id' τ).sub_const τ
      have hd_sh : HasDerivAt ((fun h : ℝ => F2 (h * c_ϕ, h * c_θ)) ∘ (fun r : ℝ => r - τ))
          (X_lin q_τ μ) τ := by
        have hcomp := HasDerivAt.scomp τ (by rw [sub_self]; exact hd_h0) hsh
        exact hcomp.congr_deriv (one_smul ℝ _)
      have hfn_r : ((fun h : ℝ => F2 (h * c_ϕ, h * c_θ)) ∘ (fun r : ℝ => r - τ)) =
          fun r : ℝ => η r μ := by
        ext r; dsimp [Function.comp]
        have hrw : r = τ + (r - τ) := by ring
        conv_rhs => rw [hrw, hadd_η (r - τ)]
      rwa [hfn_r] at hd_sh
    -- Connectedness / `sSup` continuation of `η = ζ` on `[0, 1]`
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) :=
      continuousOn_pi.mpr fun μ τ _ => (hη_hd τ μ).continuousAt.continuousWithinAt
    have hζ_cont : ContinuousOn ζ (Set.Icc (0 : ℝ) 1) := by
      have hseg_cont : Continuous z_seg := by
        rw [continuous_pi_iff]; intro ν; fin_cases ν
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.add (continuous_id.mul continuous_const)
        · exact continuous_const.add (continuous_id.mul continuous_const)
      exact hΨ_cd.continuousOn.comp hseg_cont.continuousOn hz_seg_Uz
    let S_τ : Set ℝ := {T ∈ Set.Icc (0 : ℝ) 1 | ∀ τ ∈ Set.Icc (0 : ℝ) T, η τ = ζ τ}
    have h0_Sτ : (0 : ℝ) ∈ S_τ := by
      refine ⟨⟨le_rfl, zero_le_one⟩, fun τ hτ => ?_⟩
      have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0
      have hsf0 : stationaryFlow4 0 p₀' = p₀' := by
        ext ν; refine Fin.cases ?_ ?_ ν <;> simp [stationaryFlow4, spacetimePoint4, spatialProj4]
      have hseg0 : z_seg 0 = z₀ := by ext ν; fin_cases ν <;> simp [z_seg]
      dsimp [η, ζ]
      rw [zero_mul, zero_mul, hsf0, hpflow.flow_zero _ hp₀_UH, hseg0]
    have hSτ_bdd : BddAbove S_τ := ⟨1, fun _ hT => hT.1.2⟩
    let T_star : ℝ := sSup S_τ
    have hT_star_cc : T_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hSτ_bdd h0_Sτ, csSup_le ⟨0, h0_Sτ⟩ fun _ hT => hT.1.2⟩
    have hagree_star : ∀ τ ∈ Set.Icc (0 : ℝ) T_star, η τ = ζ τ := by
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hlt | rfl
      · obtain ⟨T', hT'_S, hτ_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_Sτ⟩ hlt
        exact hT'_S.2 τ ⟨hτ.1, le_of_lt hτ_lt⟩
      · by_cases hpos : T_star = 0
        · have hT0 : T_star = 0 := hpos
          rw [hT0]
          exact h0_Sτ.2 0 ⟨le_rfl, le_rfl⟩
        · have hT_pos : 0 < T_star := lt_of_le_of_ne hT_star_cc.1 (Ne.symm hpos)
          have heq_lt : ∀ r ∈ Set.Ico (0 : ℝ) T_star, η r = ζ r := by
            intro r hr
            obtain ⟨T', hT'_S, hr_lt⟩ := exists_lt_of_lt_csSup ⟨0, h0_Sτ⟩ hr.2
            exact hT'_S.2 r ⟨hr.1, le_of_lt hr_lt⟩
          ext μ
          by_contra hne_μ
          have hε_pos : 0 < |η T_star μ - ζ T_star μ| := abs_pos.mpr (sub_ne_zero.mpr hne_μ)
          have hdiff_cont : ContinuousWithinAt (fun r => η r μ - ζ r μ) (Set.Icc (0 : ℝ) 1) T_star :=
            (((continuous_apply μ).comp_continuousOn hη_cont).sub
              ((continuous_apply μ).comp_continuousOn hζ_cont)) T_star hT_star_cc
          obtain ⟨δ₀, hδ₀_pos, hδ₀_close⟩ := Metric.continuousWithinAt_iff.mp hdiff_cont _ hε_pos
          let r₀ : ℝ := max 0 (T_star - δ₀ / 2)
          have hr₀_Ico : r₀ ∈ Set.Ico (0 : ℝ) T_star := by
            refine ⟨le_max_left 0 _, max_lt hT_pos ?_⟩
            linarith
          have hr₀_Icc : r₀ ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hr₀_Ico.1, le_trans (le_of_lt hr₀_Ico.2) hT_star_cc.2⟩
          have hr₀_dist : dist r₀ T_star < δ₀ := by
            rw [Real.dist_eq, abs_lt]
            constructor
            · have : T_star - δ₀ / 2 ≤ r₀ := le_max_right 0 _
              linarith
            · linarith [hr₀_Ico.2]
          have hcl := hδ₀_close hr₀_Icc hr₀_dist
          rw [Real.dist_eq, heq_lt r₀ hr₀_Ico, sub_self, zero_sub, abs_neg] at hcl
          exact lt_irrefl _ hcl
    have hT_eq_one : T_star = 1 := by
      by_contra hne1
      have hT_lt1 : T_star < 1 := lt_of_le_of_ne hT_star_cc.2 hne1
      have hζ_T_UH : ζ T_star ∈ U_H := by
        rw [← hagree_star T_star ⟨hT_star_cc.1, le_rfl⟩]; exact hη_UH T_star
      obtain ⟨ε_U, hε_U_pos, hball_UH⟩ := Metric.isOpen_iff.mp hUH_open (ζ T_star) hζ_T_UH
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ζ⟩ :=
        Metric.continuousWithinAt_iff.mp (hζ_cont T_star hT_star_cc) ε_U hε_U_pos
      let δ : ℝ := min (1 - T_star) (δ₀ / 2)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hT_lt1) (half_pos hδ₀_pos)
      have hTδ_le1 : T_star + δ ≤ 1 := by
        have : δ ≤ 1 - T_star := min_le_left _ _; linarith
      have hζ_UH_ext : ∀ τ ∈ Icc 0 (T_star + δ), ζ τ ∈ U_H := by
        intro τ hτ
        rcases le_or_gt τ T_star with hle | hgt
        · rw [← hagree_star τ ⟨hτ.1, hle⟩]; exact hη_UH τ
        · refine hball_UH (hδ₀_ζ ⟨hτ.1, hτ.2.trans hTδ_le1⟩ ?_)
          rw [Real.dist_eq, abs_lt]
          have hδ_le : δ ≤ δ₀ / 2 := min_le_right _ _
          constructor <;> linarith [hτ.2]
      have hseg_sub : ∀ τ ∈ Icc 0 (T_star + δ), z_seg τ ∈ U_sub := fun τ hτ =>
        ⟨hz_seg_Uz τ ⟨hτ.1, hτ.2.trans hTδ_le1⟩, hζ_UH_ext τ hτ⟩
      have hseg_hd : ∀ τ : ℝ, ∀ ν : Fin 4,
          HasDerivAt (fun r => z_seg r ν)
            ((![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) ν) τ := by
        intro τ ν
        fin_cases ν
        · exact hasDerivAt_const τ (z₀ 0)
        · exact hasDerivAt_const τ (z₀ 1)
        · change HasDerivAt (fun r => z₀ 2 + r * (z₁ 2 - z₀ 2)) (z₁ 2 - z₀ 2) τ
          simpa using ((hasDerivAt_id' τ).mul_const (z₁ 2 - z₀ 2)).const_add (z₀ 2)
        · change HasDerivAt (fun r => z₀ 3 + r * (z₁ 3 - z₀ 3)) (z₁ 3 - z₀ 3) τ
          simpa using ((hasDerivAt_id' τ).mul_const (z₁ 3 - z₀ 3)).const_add (z₀ 3)
      have hseg0 : z_seg 0 = z₀ := by ext ν; fin_cases ν <;> simp [z_seg]
      have hba_const : ∀ τ ∈ Icc 0 (T_star + δ),
          b_fn (z_seg τ) = b₀ ∧ a_fn (z_seg τ) = a₀ := by
        have hconst_aux : ∀ (g_fn : Vec4 → ℝ),
            ContDiffOn ℝ (⊤ : ℕ∞) g_fn U_sub →
            (∀ y ∈ U_sub, pderiv4 2 g_fn y = 0) →
            (∀ y ∈ U_sub, pderiv4 3 g_fn y = 0) →
            ∀ τ ∈ Icc 0 (T_star + δ), g_fn (z_seg τ) = g_fn z₀ := by
          intro g_fn hg_cd hp2 hp3 τ hτ
          have hgd : ∀ r ∈ Icc 0 (T_star + δ), HasDerivAt (fun s => g_fn (z_seg s)) 0 r := by
            intro r hr
            have hy : z_seg r ∈ U_sub := hseg_sub r hr
            have hd_y : DifferentiableAt ℝ g_fn (z_seg r) :=
              ((hg_cd.contDiffAt (hUsub_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
            refine (hasDerivAt_comp_vec4 hd_y (hseg_hd r)).congr_deriv ?_
            unfold dirDeriv4
            simp [Fin.sum_univ_four, hp2 _ hy, hp3 _ hy]
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · rw [hseg0]
          · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => g_fn (z_seg s))
              (fun _ => (0 : ℝ)) hτ_pos
              (fun r hr => (hgd r ⟨hr.1, hr.2.trans hτ.2⟩).continuousAt.continuousWithinAt)
              (fun r hr => hgd r ⟨le_of_lt hr.1, le_of_lt (hr.2.trans_le hτ.2)⟩)
            rw [sub_zero] at hslope
            have h0 := (div_eq_iff (ne_of_gt hτ_pos)).mp hslope.symm
            rw [zero_mul, sub_eq_zero, hseg0] at h0
            exact h0
        intro τ hτ
        exact ⟨hconst_aux b_fn (hZ_pb_cd 2) (fun y hy => hp2_Z_pb y hy 2) hp3_b τ hτ,
               hconst_aux a_fn (hZ_pb_cd 3) (fun y hy => hp2_Z_pb y hy 3) hp3_a τ hτ⟩
      have hζ_hd : ∀ τ ∈ Icc 0 (T_star + δ), ∀ μ : Fin 4,
          HasDerivAt (fun r => ζ r μ) (X_lin (ζ τ) μ) τ := by
        intro τ hτ μ
        have hy : z_seg τ ∈ U_sub := hseg_sub τ hτ
        have hΨμ_d : DifferentiableAt ℝ (fun w => Ψ_chart w μ) (z_seg τ) :=
          (((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_cd).contDiffAt
            (hUz_open.mem_nhds hy.1) |>.of_le (by simp)).differentiableAt one_ne_zero
        refine (hasDerivAt_comp_vec4 hΨμ_d (hseg_hd τ)).congr_deriv ?_
        obtain ⟨hb_eq, ha_eq⟩ := hba_const τ hτ
        have hcϕ_a : c_ϕ * a₀ = z₁ 3 - z₀ 3 := div_mul_cancel₀ _ ha₀_ne
        have hcθ_b : c_θ + c_ϕ * b₀ = z₁ 2 - z₀ 2 := by dsimp [c_θ]; ring
        have hvel_eq : (![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) =
            c_θ • basisVec4 2 + c_ϕ • Z_pb (z_seg τ) := by
          ext ν
          fin_cases ν
          · simp [basisVec4_apply, hZ_pb_0 _ hy]
          · simp [basisVec4_apply, hZ_pb_1 _ hy]
          · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, ↓reduceIte]
            change z₁ 2 - z₀ 2 = c_θ * 1 + c_ϕ * b_fn (z_seg τ)
            rw [hb_eq]; linarith only [hcθ_b]
          · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
            change z₁ 3 - z₀ 3 = c_θ * 0 + c_ϕ * a_fn (z_seg τ)
            rw [ha_eq]; linarith only [hcϕ_a]
        have hT_col := hjac_col2 (z_seg τ) hy.1 μ
        have hZ_col := congr_fun (hZ_push (z_seg τ) hy) μ
        unfold dirDeriv4
        have hmul_eq :
            (∑ ν : Fin 4, (![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] : Vec4) ν *
              pderiv4 ν (fun w => Ψ_chart w μ) (z_seg τ)) =
            (jacobianMat4 Ψ_chart (z_seg τ)).mulVec ![0, 0, z₁ 2 - z₀ 2, z₁ 3 - z₀ 3] μ := by
          unfold jacobianMat4
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_four]; ring
        rw [hmul_eq, hvel_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have hJb2 : (jacobianMat4 Ψ_chart (z_seg τ)).mulVec (basisVec4 2) μ =
            stationaryVec4 (ζ τ) μ := by
          rw [← hT_col]; simp [Matrix.mulVec, dotProduct, basisVec4_apply]
        simp only [Pi.add_apply, Pi.smul_apply, hJb2, ← hZ_col]
        rfl
      have heq_ext := ode_unique_on_Icc hUH_open (hX_lin_cd.of_le (by simp))
        (a := 0) (b := T_star + δ) (t₀ := 0)
        ⟨le_rfl, by linarith [hT_star_cc.1]⟩
        (fun τ _ => hη_UH τ) hζ_UH_ext
        (fun τ _ μ => hη_hd τ μ) hζ_hd (h0_Sτ.2 0 ⟨le_rfl, le_rfl⟩)
      have hmem_S : T_star + δ ∈ S_τ :=
        ⟨⟨by linarith [hT_star_cc.1], hTδ_le1⟩, heq_ext⟩
      have hle_star : T_star + δ ≤ T_star := le_csSup hSτ_bdd hmem_S
      linarith
    have hseg1 : z_seg 1 = z₁ := by
      ext ν; fin_cases ν <;> simp [z_seg, hx0_eq, hx1_eq]
    have h1_eq := hagree_star 1 ⟨zero_le_one, by rw [hT_eq_one]⟩
    dsimp [ζ] at h1_eq
    rw [hseg1] at h1_eq
    rw [← h1_eq]; exact hη_UH 1
  -- 1. `IsOpen O` and product domain characterization `(5.12)`
  let ι2 : Vec2 → Vec4 := fun x => ![x 0, x 1, 0, 0]
  have hι2_cont : Continuous ι2 := by
    rw [continuous_pi_iff]; intro ν; fin_cases ν
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
    · exact continuous_const
  have hbox2_open : IsOpen (flatBox2 δ_x) :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have hι2_maps : MapsTo ι2 (flatBox2 δ_x) U_z := fun x hx =>
    ⟨hx.1, hx.2, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  have hO_open : IsOpen O := by
    have h1 : IsOpen {x ∈ flatBox2 δ_x | Ψ_chart (ι2 x) ∈ U_H} :=
      (hΨ_cd.continuousOn.comp hι2_cont.continuousOn hι2_maps).isOpen_inter_preimage
        hbox2_open hUH_open
    have h2 : O = {x ∈ flatBox2 δ_x | Ψ_chart (ι2 x) ∈ U_H} ∩ {x : Vec2 | 0 < x 0} := by
      ext x; simp only [O, ι2, Set.mem_inter_iff]; exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    rw [h2]
    exact h1.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hprod_iff : ∀ z ∈ U_z, 0 < z 0 → (Ψ_chart z ∈ U_H ↔ ![z 0, z 1] ∈ O) := by
    intro z hz hz0_pos
    have hz00_Uz : (![z 0, z 1, 0, 0] : Vec4) ∈ U_z :=
      ⟨hz.1, hz.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
    constructor
    · intro hp_UH
      exact ⟨⟨hz.1, hz.2.1⟩, hz0_pos,
        hprod_step z ![z 0, z 1, 0, 0] hz hz00_Uz rfl rfl hz0_pos hp_UH⟩
    · intro hx_O
      exact hprod_step ![z 0, z 1, 0, 0] z hz00_Uz hz rfl rfl hz0_pos hx_O.2.2
  -- 2. Frontier characterization `spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O`
  have hWloc_open : IsOpen (V_q ∩ S.openErgoregion3) :=
    hVq_open.inter S.isOpen_openErgoregion3
  have hWloc_compl : ∀ q' ∈ V_q ∩ S.openErgoregion3, q' ∈ extDomain3 S P H ↔ q' ∉ H := by
    intro q' hq'
    constructor
    · intro hq'_ext hq'_H
      rcases hq'_ext with hcp | ⟨⟨_, hnotH⟩, _⟩
      · exact (hfam.H_sub_H0 hq'_H).2 hcp
      · exact hnotH hq'_H
    · intro hnotH
      exact Or.inr ⟨⟨⟨⟨hq'.2.1, le_of_lt hq'.2.2⟩,
        fun hcm => (hVq_sub hq'.1).2 (subset_closure hcm)⟩, hnotH⟩, hq'.2⟩
  have hUz_pos_erg : ∀ y ∈ U_z, 0 < y 0 →
      spatialProj4 (Ψ_chart y) ∈ V_q ∩ S.openErgoregion3 := by
    intro y hy hy0
    have hp_Up : Ψ_chart y ∈ U_p := hmaps_Ψ hy
    have hq_Vq : spatialProj4 (Ψ_chart y) ∈ V_q := hp_Up
    have hq_Q : spatialProj4 (Ψ_chart y) ∈ S.Q := hVq_Q hq_Vq
    have hq_Ω : spatialProj4 (Ψ_chart y) ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_Q
    refine ⟨hq_Vq, hq_Q, ?_⟩
    rw [← S.killingNorm_stationary_spacetimePoint4_eq hq_Ω (Ψ_chart y 0),
        spacetimePoint4_eta, ← hΞ0_eq _ hp_Up, hleft y hy]
    exact hy0
  have hfrontier_iff : ∀ z ∈ U_z, 0 < z 0 →
      (spatialProj4 (Ψ_chart z) ∈ frontier H ↔ ![z 0, z 1] ∈ closure O \ O) := by
    intro z hz hz0_pos
    let p : Vec4 := Ψ_chart z
    let q : Vec3 := spatialProj4 p
    have hq_Wloc : q ∈ V_q ∩ S.openErgoregion3 := hUz_pos_erg z hz hz0_pos
    have hH_closed : IsClosed H := hfam.H_compact.isClosed
    let π2 : Vec4 → Vec2 := fun y => ![y 0, y 1]
    have hπ2_cont : Continuous π2 := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    constructor
    · intro hq_fr
      have hq_H : q ∈ H := by
        rw [frontier, hH_closed.closure_eq] at hq_fr; exact hq_fr.1
      have hnot_O : ![z 0, z 1] ∉ O := by
        intro hx_O
        have hp_UH : p ∈ U_H := (hprod_iff z hz hz0_pos).mpr hx_O
        exact (hWloc_compl q hq_Wloc).mp hp_UH hq_H
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, hnot_O⟩
      let fq : Vec3 → Vec2 := fun q' => π2 (Ξ_chart (spacetimePoint4 (p 0) q'))
      have hp_Up : p ∈ U_p := hmaps_Ψ hz
      have hsp_cont : Continuous (spacetimePoint4 (p 0)) :=
        contDiff_spacetimePoint4.continuous.comp (continuous_const.prodMk continuous_id)
      have hsp_q : spacetimePoint4 (p 0) q = p := spacetimePoint4_eta p
      have hfq_cont : ContinuousAt fq q := by
        have hΞ_at : ContinuousAt Ξ_chart (spacetimePoint4 (p 0) q) := by
          rw [hsp_q]; exact hΞ_cd.continuousOn.continuousAt (hUp_open.mem_nhds hp_Up)
        exact hπ2_cont.continuousAt.comp (hΞ_at.comp hsp_cont.continuousAt)
      have hfq_q : fq q = ![z 0, z 1] := by
        dsimp [fq, π2]; rw [hsp_q, hleft z hz]
      obtain ⟨δ_q, hδ_q_pos, hδ_q_close⟩ := Metric.continuousAt_iff.mp hfq_cont ε hε
      obtain ⟨δ_w, hδ_w_pos, hball_Wloc⟩ := Metric.isOpen_iff.mp hWloc_open q hq_Wloc
      let r_q : ℝ := min δ_q δ_w
      have hr_q_pos : 0 < r_q := lt_min hδ_q_pos hδ_w_pos
      have hnot_int : q ∉ interior H := hq_fr.2
      have hnot_sub : ¬ (Metric.ball q r_q ⊆ H) := by
        intro hsub
        exact hnot_int (mem_interior_iff_mem_nhds.mpr
          (Filter.mem_of_superset (Metric.ball_mem_nhds q hr_q_pos) hsub))
      obtain ⟨q', hq'_ball, hq'_notH⟩ := Set.not_subset.mp hnot_sub
      have hq'_Wloc : q' ∈ V_q ∩ S.openErgoregion3 :=
        hball_Wloc (Metric.mem_ball.mpr
          (lt_of_lt_of_le (Metric.mem_ball.mp hq'_ball) (min_le_right _ _)))
      have hq'_ext : q' ∈ extDomain3 S P H := (hWloc_compl q' hq'_Wloc).mpr hq'_notH
      let p' : Vec4 := spacetimePoint4 (p 0) q'
      have hp'_Up : p' ∈ U_p := by
        show spatialProj4 p' ∈ V_q; rw [spatialProj4_spacetimePoint4]; exact hq'_Wloc.1
      have hp'_UH : p' ∈ U_H := by
        show spatialProj4 p' ∈ extDomain3 S P H; rw [spatialProj4_spacetimePoint4]; exact hq'_ext
      let z' : Vec4 := Ξ_chart p'
      have hz'_Uz : z' ∈ U_z := hmaps_Ξ hp'_Up
      have hz'0_pos : 0 < z' 0 := by
        dsimp [z', p']
        rw [hΞ0_eq (spacetimePoint4 (p 0) q') hp'_Up]
        have hq'_Ω : q' ∈ S.Ω₃ := S.Q_sub_Ω₃ hq'_Wloc.2.1
        rw [S.killingNorm_stationary_spacetimePoint4_eq hq'_Ω (p 0)]
        exact hq'_Wloc.2.2
      have hp'_eq : Ψ_chart z' = p' := hright p' hp'_Up
      have hx'_O : ![z' 0, z' 1] ∈ O :=
        (hprod_iff z' hz'_Uz hz'0_pos).mp (by rw [hp'_eq]; exact hp'_UH)
      refine ⟨fq q', hx'_O, ?_⟩
      rw [← hfq_q, dist_comm]
      exact hδ_q_close (lt_of_lt_of_le (Metric.mem_ball.mp hq'_ball) (min_le_left _ _))
    · intro hx_cl
      have hq_not_ext : q ∉ extDomain3 S P H := by
        intro hq_ext
        exact hx_cl.2 ((hprod_iff z hz hz0_pos).mp hq_ext)
      have hq_H : q ∈ H := by
        by_contra hnotH
        exact hq_not_ext ((hWloc_compl q hq_Wloc).mpr hnotH)
      refine ⟨subset_closure hq_H, ?_⟩
      intro hq_int
      let ι_z : Vec2 → Vec4 := fun x => ![x 0, x 1, z 2, z 3]
      have hι_z_cont : Continuous ι_z := by
        rw [continuous_pi_iff]; intro ν; fin_cases ν
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
        · exact continuous_const
      have hι_z_maps : MapsTo ι_z (flatBox2 δ_x) U_z := fun x hx =>
        ⟨hx.1, hx.2, hz.2.2⟩
      have hι_z_self : ι_z ![z 0, z 1] = z := by ext ν; fin_cases ν <;> rfl
      let gx : Vec2 → Vec3 := fun x => spatialProj4 (Ψ_chart (ι_z x))
      have hsp4_cont : Continuous spatialProj4 := by
        rw [continuous_pi_iff]; intro i; exact continuous_apply i.succ
      have hgx_cont : ContinuousAt gx ![z 0, z 1] := by
        have hΨ_at : ContinuousAt Ψ_chart (ι_z ![z 0, z 1]) := by
          rw [hι_z_self]; exact hΨ_cd.continuousOn.continuousAt (hUz_open.mem_nhds hz)
        exact hsp4_cont.continuousAt.comp (hΨ_at.comp hι_z_cont.continuousAt)
      have hgx_self : gx ![z 0, z 1] ∈ interior H := by
        dsimp [gx]; rw [hι_z_self]; exact hq_int
      obtain ⟨ε_h, hε_h_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior _ hgx_self
      obtain ⟨δ_x', hδ_x'_pos, hδ_x'_gx⟩ := Metric.continuousAt_iff.mp hgx_cont ε_h hε_h_pos
      obtain ⟨x', hx'_O, hx'_dist⟩ := Metric.mem_closure_iff.mp hx_cl.1 δ_x' hδ_x'_pos
      have hx'_dist' : dist x' ![z 0, z 1] < δ_x' := by rwa [dist_comm]
      have hgx'_H : gx x' ∈ H := interior_subset (hball_int (hδ_x'_gx hx'_dist'))
      have hz'_Uz : ι_z x' ∈ U_z := hι_z_maps hx'_O.1
      have hz'0_pos : 0 < (ι_z x') 0 := hx'_O.2.1
      have hp'_UH : Ψ_chart (ι_z x') ∈ U_H :=
        (hprod_iff (ι_z x') hz'_Uz hz'0_pos).mpr hx'_O
      have hq'_Wloc : gx x' ∈ V_q ∩ S.openErgoregion3 := hUz_pos_erg (ι_z x') hz'_Uz hz'0_pos
      exact (hWloc_compl (gx x') hq'_Wloc).mp hp'_UH hgx'_H
  -- 3. Killing & Papapetrou–Carter circularity identities on `U_O = {z ∈ U_z | ![z 0, z 1] ∈ O}`
  --    and continuous extension to `{z ∈ U_z | ![z 0, z 1] ∈ closure O}`
  let U_O : Set Vec4 := {z ∈ U_z | ![z 0, z 1] ∈ O}
  have hUO_open : IsOpen U_O := by
    have hπ2_c : Continuous (fun z : Vec4 => (![z 0, z 1] : Vec2)) := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact continuous_apply 1
    exact hUz_open.inter (hO_open.preimage hπ2_c)
  have hUO_sub : U_O ⊆ U_sub := fun z hz =>
    ⟨hz.1, (hprod_iff z hz.1 hz.2.2.1).mpr hz.2⟩
  have hUO_fiber : ∀ z ∈ U_O, ∀ θ' ϕ' : ℝ, |ϕ'| < δ_ϕ → ![z 0, z 1, θ', ϕ'] ∈ U_O :=
    fun z hz _ _ hϕ' => ⟨⟨hz.1.1, hz.1.2.1, hϕ'⟩, hz.2⟩
  -- Killing components `(3, horizIdx4 i)`, `(2, horizIdx4 i)`, and `(horizIdx4 i, horizIdx4 j)` on `U_sub`
  have hgs_Uz : ∀ z ∈ U_z, ∀ a b : Fin 4, g_pb z a b = g_pb z b a := fun z hz a b => by
    have := congr_fun (congr_fun (hdet_symm_neg z hz).2.1 b) a
    simpa [Matrix.transpose_apply] using this
  have hω_cd : ∀ i : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatOmegaTheta4 g_pb z i) U_z ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatOmegaPhi4 g_pb z i) U_z := fun i =>
    ⟨hg_pb_cd 3 (horizIdx4 i),
     (hg_pb_cd 2 (horizIdx4 i)).sub ((contDiff_coord4 0).contDiffOn.mul (hg_pb_cd 3 (horizIdx4 i)))⟩
  have hσ_cd : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => flatSigmaMat2 g_pb z i j) U_z := fun i j => by
    unfold flatSigmaMat2
    simp only [Matrix.of_apply]
    exact (((hg_pb_cd (horizIdx4 i) (horizIdx4 j)).sub
      (((contDiff_coord4 0).contDiffOn.mul (hω_cd i).1).mul (hω_cd j).1)).sub
      ((hω_cd i).1.mul (hω_cd j).2)).sub
      ((hω_cd i).2.mul (hω_cd j).1)
  have hkill_3i : ∀ z ∈ U_sub, ∀ i : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z = -pderiv4 (horizIdx4 i) b_fn z := by
    intro z hz i
    have hk := hZ_pb_kill z hz 3 (horizIdx4 i)
    unfold lieDerivMetric4 at hk
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz 3).1, (hp01_Z_pb_zero z hz 3).2,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      show pderiv4 3 (fun y => Z_pb y 2) z = 0 from hp3_b z hz,
      show pderiv4 3 (fun y => Z_pb y 3) z = 0 from hp3_a z hz, h32, h33] at hk
    dsimp [a_fn, b_fn, flatOmegaTheta4] at hk ⊢
    linarith only [hk]
  have hkill_2i : ∀ z ∈ U_sub, ∀ i : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -pderiv4 (horizIdx4 i) a_fn z := by
    intro z hz i
    have hk := hZ_pb_kill z hz 2 (horizIdx4 i)
    unfold lieDerivMetric4 at hk
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_block z hz.1
    change g_pb z 2 2 = z 0 at h22
    change g_pb z 2 3 = 1 at h23
    change g_pb z 3 2 = 1 at h32
    change g_pb z 3 3 = 0 at h33
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz 2).1, (hp01_Z_pb_zero z hz 2).2,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      hp2_Z_pb z hz 2, hp2_Z_pb z hz 3, h22, h23] at hk
    have hp3_ωϕ : pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z =
        pderiv4 3 (fun y => g_pb y 2 (horizIdx4 i)) z -
        z 0 * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z := by
      unfold flatOmegaPhi4
      have hd2 : DifferentiableAt ℝ (fun y => g_pb y 2 (horizIdx4 i)) z :=
        (((hg_pb_cd 2 (horizIdx4 i)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hd3 : DifferentiableAt ℝ (fun y => g_pb y 3 (horizIdx4 i)) z :=
        (((hg_pb_cd 3 (horizIdx4 i)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_sub hd2 ((differentiableAt_coord4 0 z).fun_mul hd3) 3,
          pderiv4_mul (differentiableAt_coord4 0 z) hd3 3, pderiv4_coord 3 0 z]
      simp [flatOmegaTheta4]
    have hk3 := hkill_3i z hz i
    dsimp [a_fn, b_fn] at hk hk3 ⊢
    rw [hp3_ωϕ]
    linear_combination hk - z 0 * hk3
  have hkill_ij : ∀ z ∈ U_sub, ∀ i j : Fin 2,
      a_fn z * pderiv4 3 (fun y => flatSigmaMat2 g_pb y i j) z = 0 := by
    intro z hz i j
    have hk := hZ_pb_kill z hz (horizIdx4 i) (horizIdx4 j)
    unfold lieDerivMetric4 at hk
    simp only [Fin.sum_univ_four, hZ_pb_0 z hz, hZ_pb_1 z hz, hp2_g_pb z hz.1,
      (hp01_Z_pb_zero z hz (horizIdx4 i)).1, (hp01_Z_pb_zero z hz (horizIdx4 i)).2,
      (hp01_Z_pb_zero z hz (horizIdx4 j)).1, (hp01_Z_pb_zero z hz (horizIdx4 j)).2] at hk
    have hd_gij : DifferentiableAt ℝ (fun y => g_pb y (horizIdx4 i) (horizIdx4 j)) z :=
      (((hg_pb_cd (horizIdx4 i) (horizIdx4 j)).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θi : DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) z :=
      ((((hω_cd i).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θj : DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y j) z :=
      ((((hω_cd j).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕi : DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) z :=
      ((((hω_cd i).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕj : DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y j) z :=
      ((((hω_cd j).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp3_σ : pderiv4 3 (fun y => flatSigmaMat2 g_pb y i j) z =
        pderiv4 3 (fun y => g_pb y (horizIdx4 i) (horizIdx4 j)) z -
        z 0 * (pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z * flatOmegaTheta4 g_pb z j +
               flatOmegaTheta4 g_pb z i * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y j) z) -
        (pderiv4 3 (fun y => flatOmegaTheta4 g_pb y i) z * flatOmegaPhi4 g_pb z j +
         flatOmegaTheta4 g_pb z i * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y j) z) -
        (pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z * flatOmegaTheta4 g_pb z j +
         flatOmegaPhi4 g_pb z i * pderiv4 3 (fun y => flatOmegaTheta4 g_pb y j) z) := by
      have hfn : (fun y => flatSigmaMat2 g_pb y i j) = fun y =>
          g_pb y (horizIdx4 i) (horizIdx4 j) -
          y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
          flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
          flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j := rfl
      rw [hfn,
          pderiv4_sub ((hd_gij.fun_sub (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj)).fun_sub
            (hd_θi.fun_mul hd_ϕj)) (hd_ϕi.fun_mul hd_θj) 3,
          pderiv4_sub (hd_gij.fun_sub (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj))
            (hd_θi.fun_mul hd_ϕj) 3,
          pderiv4_sub hd_gij (((differentiableAt_coord4 0 z).fun_mul hd_θi).fun_mul hd_θj) 3,
          pderiv4_mul ((differentiableAt_coord4 0 z).fun_mul hd_θi) hd_θj 3,
          pderiv4_mul (differentiableAt_coord4 0 z) hd_θi 3,
          pderiv4_mul hd_θi hd_ϕj 3, pderiv4_mul hd_ϕi hd_θj 3, pderiv4_coord 3 0 z]
      simp only [Fin.reduceEq, ↓reduceIte]; ring
    have hg_2j : g_pb z 2 (horizIdx4 j) = flatOmegaPhi4 g_pb z j + z 0 * flatOmegaTheta4 g_pb z j := by
      unfold flatOmegaPhi4 flatOmegaTheta4; ring
    have hg_3j : g_pb z 3 (horizIdx4 j) = flatOmegaTheta4 g_pb z j := rfl
    have hg_i2 : g_pb z (horizIdx4 i) 2 = flatOmegaPhi4 g_pb z i + z 0 * flatOmegaTheta4 g_pb z i := by
      rw [hgs_Uz z hz.1 (horizIdx4 i) 2]; unfold flatOmegaPhi4 flatOmegaTheta4; ring
    have hg_i3 : g_pb z (horizIdx4 i) 3 = flatOmegaTheta4 g_pb z i := by
      rw [hgs_Uz z hz.1 (horizIdx4 i) 3]; rfl
    rw [hg_2j, hg_3j, hg_i2, hg_i3] at hk
    have hk3i := hkill_3i z hz i
    have hk3j := hkill_3i z hz j
    have hk2i := hkill_2i z hz i
    have hk2j := hkill_2i z hz j
    dsimp [a_fn, b_fn] at hk hk3i hk3j hk2i hk2j ⊢
    rw [hp3_σ]
    linear_combination hk -
      (flatOmegaPhi4 g_pb z j + z 0 * flatOmegaTheta4 g_pb z j) * hk3i -
      flatOmegaTheta4 g_pb z j * hk2i -
      (flatOmegaPhi4 g_pb z i + z 0 * flatOmegaTheta4 g_pb z i) * hk3j -
      flatOmegaTheta4 g_pb z i * hk2j
  -- Fiber-constancy helper along `(θ, ϕ)` on `U_O`
  have hfiber_const_UO : ∀ (f_fn : Vec4 → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) f_fn U_sub →
      (∀ y ∈ U_O, pderiv4 2 f_fn y = 0) →
      (∀ y ∈ U_O, pderiv4 3 f_fn y = 0) →
      ∀ z ∈ U_O, f_fn z = f_fn ![z 0, z 1, 0, 0] := by
    intro f_fn hf_cd hp2 hp3 z hz
    let γ_f : ℝ → Vec4 := fun τ => ![z 0, z 1, τ * z 2, τ * z 3]
    have hγ_UO : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ_f τ ∈ U_O := by
      intro τ hτ
      refine hUO_fiber z hz (τ * z 2) (τ * z 3) ?_
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hτ.2) hz.1.2.2
    have hγ_hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => f_fn (γ_f r)) 0 τ := by
      intro τ hτ
      have hy_UO : γ_f τ ∈ U_O := hγ_UO τ hτ
      have hy_sub : γ_f τ ∈ U_sub := hUO_sub hy_UO
      have hf_d : DifferentiableAt ℝ f_fn (γ_f τ) :=
        ((hf_cd.contDiffAt (hUsub_open.mem_nhds hy_sub)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hseg_d : ∀ ν : Fin 4,
          HasDerivAt (fun r => γ_f r ν) ((![0, 0, z 2, z 3] : Vec4) ν) τ := by
        intro ν; fin_cases ν
        · exact hasDerivAt_const τ (z 0)
        · exact hasDerivAt_const τ (z 1)
        · change HasDerivAt (fun r : ℝ => r * z 2) (z 2) τ
          exact ((hasDerivAt_id' τ).mul_const (z 2)).congr_deriv (one_mul _)
        · change HasDerivAt (fun r : ℝ => r * z 3) (z 3) τ
          exact ((hasDerivAt_id' τ).mul_const (z 3)).congr_deriv (one_mul _)
      refine (hasDerivAt_comp_vec4 hf_d hseg_d).congr_deriv ?_
      unfold dirDeriv4
      simp [Fin.sum_univ_four, hp2 _ hy_UO, hp3 _ hy_UO]
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r => f_fn (γ_f r))
      (fun _ => (0 : ℝ)) zero_lt_one
      (fun τ hτ => (hγ_hd τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => hγ_hd τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩)
    rw [sub_zero, div_one] at hslope
    have hγ1 : γ_f 1 = z := by ext ν; fin_cases ν <;> simp [γ_f]
    have hγ0 : γ_f 0 = ![z 0, z 1, 0, 0] := by ext ν; fin_cases ν <;> simp [γ_f]
    rw [hγ1, hγ0] at hslope
    linarith only [hslope]
  have hσ_eq_UO : ∀ z ∈ U_O, ∀ i j : Fin 2, flatSigmaMat2 g_pb z i j = σ₀ z i j := by
    intro z hz i j
    refine hfiber_const_UO (fun y => flatSigmaMat2 g_pb y i j)
      ((hσ_cd i j).mono fun _ hy => hy.1) ?_ ?_ z hz
    · intro y hy
      refine pderiv4_eq_zero_of_indep
        ((((hσ_cd i j).contDiffAt (hUz_open.mem_nhds hy.1)).of_le
          (by simp)).differentiableAt one_ne_zero) ?_
      intro s
      have hsh : y + s • basisVec4 2 = ![y 0, y 1, y 2 + s, y 3] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      have hy_eta : (![y 0, y 1, y 2, y 3] : Vec4) = y := by ext ν; fin_cases ν <;> rfl
      have hth_eq : g_pb ![y 0, y 1, y 2 + s, y 3] = g_pb y := by
        rw [hg_theta_g y hy.1 (y 2 + s), ← hg_theta_g y hy.1 (y 2), hy_eta]
      have hentry : ∀ a b : Fin 4, g_pb ![y 0, y 1, y 2 + s, y 3] a b = g_pb y a b :=
        fun a b => congr_fun (congr_fun hth_eq a) b
      rw [hsh]
      unfold flatSigmaMat2 flatOmegaTheta4 flatOmegaPhi4
      simp only [Matrix.of_apply, Matrix.cons_val_zero, hentry]
    · intro y hy
      have ha_ne : a_fn y ≠ 0 := ha_ne_zero y (hUO_sub hy) hy.2.2.1
      exact (mul_eq_zero.mp (hkill_ij y (hUO_sub hy) i j)).resolve_left ha_ne
  have hp_σ_eq_UO : ∀ z ∈ U_O, ∀ μ : Fin 4, ∀ i j : Fin 2,
      pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z = pderiv4 μ (fun y => σ₀ y i j) z := by
    intro z hz μ i j
    have hev : (fun y => flatSigmaMat2 g_pb y i j) =ᶠ[𝓝 z] fun y => σ₀ y i j := by
      filter_upwards [hUO_open.mem_nhds hz] with y hy
      exact hσ_eq_UO y hy i j
    exact pderiv4_eq_of_eventuallyEq hev μ
  have hp3_ωϕ_UO : ∀ z ∈ U_O, ∀ i : Fin 2,
      pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z = -α_fn z i := by
    intro z hz i
    have ha_eq : ∀ y ∈ U_O, a_fn y = a_fn ![y 0, y 1, 0, 0] :=
      hfiber_const_UO a_fn (hZ_pb_cd 3)
        (fun y hy => hp2_Z_pb y (hUO_sub hy) 3)
        (fun y hy => hp3_a y (hUO_sub hy))
    let z00 : Vec4 := ![z 0, z 1, 0, 0]
    have hz00_UO : z00 ∈ U_O := hUO_fiber z hz 0 0 (by simpa using hδ_ϕ_pos)
    have ha_ne : a_fn z ≠ 0 := ha_ne_zero z (hUO_sub hz) hz.2.2.1
    have hpa_eq : pderiv4 (horizIdx4 i) a_fn z = pderiv4 (horizIdx4 i) a_fn z00 := by
      have hev_z : a_fn =ᶠ[𝓝 z] fun y => a_fn ![y 0, y 1, 0, 0] := by
        filter_upwards [hUO_open.mem_nhds hz] with y hy; exact ha_eq y hy
      have hev_0 : a_fn =ᶠ[𝓝 z00] fun y => a_fn ![y 0, y 1, 0, 0] := by
        filter_upwards [hUO_open.mem_nhds hz00_UO] with y hy; exact ha_eq y hy
      rw [pderiv4_eq_of_eventuallyEq hev_z (horizIdx4 i),
          pderiv4_eq_of_eventuallyEq hev_0 (horizIdx4 i)]
      let π00 : Vec4 → Vec4 := fun y => ![y 0, y 1, 0, 0]
      have hπ00_d1 : DifferentiableAt ℝ π00 z := by
        rw [differentiableAt_pi]; intro ν; fin_cases ν
        · exact differentiableAt_coord4 0 z
        · exact differentiableAt_coord4 1 z
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
      have hπ00_d2 : DifferentiableAt ℝ π00 z00 := by
        rw [differentiableAt_pi]; intro ν; fin_cases ν
        · exact differentiableAt_coord4 0 z00
        · exact differentiableAt_coord4 1 z00
        · exact differentiableAt_const 0
        · exact differentiableAt_const 0
      have ha_d0 : DifferentiableAt ℝ a_fn z00 :=
        (((hZ_pb_cd 3).contDiffAt (hUsub_open.mem_nhds (hUO_sub hz00_UO))).of_le
          (by simp)).differentiableAt one_ne_zero
      have hπ_z : π00 z = z00 := rfl
      have hπ_0 : π00 z00 = z00 := by ext ν; fin_cases ν <;> rfl
      have hJ_π : ∀ w : Vec4, jacobianMat4 π00 w = jacobianMat4 π00 z00 := by
        intro w; ext α β; unfold jacobianMat4; simp only [Matrix.of_apply]
        fin_cases α
        · simp [π00, pderiv4_coord]
        · simp [π00, pderiv4_coord]
        · simp [π00, pderiv4_const]
        · simp [π00, pderiv4_const]
      have hc1 := pderiv4_comp_vec4 (by rw [hπ_z]; exact ha_d0) hπ00_d1 (horizIdx4 i)
      have hc2 := pderiv4_comp_vec4 (by rw [hπ_0]; exact ha_d0) hπ00_d2 (horizIdx4 i)
      rw [hc1, hc2, hJ_π z, hπ_z, hπ_0]
    have hk_z := hkill_2i z (hUO_sub hz) i
    have hk_0 := hkill_2i z00 (hUO_sub hz00_UO) i
    rw [← ha_eq z hz, ← hpa_eq, ← hk_z] at hk_0
    have hmul_eq : a_fn z * pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) z =
        a_fn z * (-α_fn z i) := by
      dsimp [α_fn, z00] at hk_0 ⊢
      linarith only [hk_0]
    exact mul_left_cancel₀ ha_ne hmul_eq
  -- Circularity identity `(5.16)` on `U_O`
  have hcurv_UO : ∀ z ∈ U_O,
      (pderiv4 0 (fun y => flatOmegaPhi4 g_pb y 1) z +
        flatOmegaPhi4 g_pb z 0 * α_fn z 1) -
      (pderiv4 1 (fun y => flatOmegaPhi4 g_pb y 0) z +
        flatOmegaPhi4 g_pb z 1 * α_fn z 0) = 0 := by
    intro z hz
    have hz_sub : z ∈ U_sub := hUO_sub hz
    let T_pb : VecField4 := fun _ => basisVec4 2
    have hT_push : ∀ y ∈ U_sub,
        stationaryVec4 (Ψ_chart y) = (jacobianMat4 Ψ_chart y).mulVec (T_pb y) := by
      intro y hy; ext μ
      rw [← hjac_col2 y hy.1 μ]
      simp [T_pb, Matrix.mulVec, dotProduct, basisVec4_apply]
    have hg_UH : IsSmoothLorentzianMetric4 S.g U_H :=
      { open_domain := hUH_open
        smooth := fun μ ν => (S.vacuum.smooth μ ν).mono fun _ hp => hWH_sub_Ω hp
        lorentzian := fun p hp => S.vacuum.lorentzian p (hWH_sub_Ω hp) }
    have hT_kill_UH : IsKillingField4 stationaryVec4 S.g U_H :=
      { smooth := fun μ => (S.stationary_killing.smooth μ).mono fun _ hp => hWH_sub_Ω hp
        killing := fun p hp => S.stationary_killing.killing p (hWH_sub_Ω hp) }
    obtain ⟨hpapT, hpapZ⟩ := hcirc (Ψ_chart z) hz_sub.2
    have hcT := papapetrouFourForm4_pullback_zero hUz_open hUsub_open (fun _ hy => hy.1)
      hg_UH hΨ_cd (g_pb := g_pb) rfl (fun _ hy => hy.2) hT_kill_UH hT_push hZ_push hT_push hz_sub hpapT
    have hcZ := papapetrouFourForm4_pullback_zero hUz_open hUsub_open (fun _ hy => hy.1)
      hg_UH hΨ_cd (g_pb := g_pb) rfl (fun _ hy => hy.2) hpflow.killing hT_push hZ_push hZ_push hz_sub hpapZ
    -- Express `covectorLower4 g_pb T_pb` and `covectorLower4 g_pb Z_pb` around `z`
    let ωθ0 : Vec4 → ℝ := fun y => flatOmegaTheta4 g_pb y 0
    let ωθ1 : Vec4 → ℝ := fun y => flatOmegaTheta4 g_pb y 1
    let ωϕ0 : Vec4 → ℝ := fun y => flatOmegaPhi4 g_pb y 0
    let ωϕ1 : Vec4 → ℝ := fun y => flatOmegaPhi4 g_pb y 1
    have hT_low_eq : ∀ y ∈ U_z,
        covectorLower4 g_pb T_pb y 0 = ωϕ0 y + y 0 * ωθ0 y ∧
        covectorLower4 g_pb T_pb y 1 = ωϕ1 y + y 0 * ωθ1 y ∧
        covectorLower4 g_pb T_pb y 2 = y 0 ∧
        covectorLower4 g_pb T_pb y 3 = 1 := by
      intro y hy
      obtain ⟨h22, _, h32, _⟩ := hfiber_g y hy
      have h02 := hgs_Uz y hy 0 2
      have h12 := hgs_Uz y hy 1 2
      unfold covectorLower4
      simp only [T_pb, Fin.sum_univ_four, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, mul_one, add_zero, zero_add, h02, h12, h22, h32]
      dsimp [ωϕ0, ωϕ1, ωθ0, ωθ1, flatOmegaPhi4, flatOmegaTheta4]
      exact ⟨by ring, by ring, trivial, trivial⟩
    have hZ_low_eq : ∀ y ∈ U_sub,
        covectorLower4 g_pb Z_pb y 0 = (ωϕ0 y + y 0 * ωθ0 y) * b_fn y + ωθ0 y * a_fn y ∧
        covectorLower4 g_pb Z_pb y 1 = (ωϕ1 y + y 0 * ωθ1 y) * b_fn y + ωθ1 y * a_fn y ∧
        covectorLower4 g_pb Z_pb y 2 = y 0 * b_fn y + a_fn y ∧
        covectorLower4 g_pb Z_pb y 3 = b_fn y := by
      intro y hy
      obtain ⟨h22, h23, h32, h33⟩ := hfiber_g y hy.1
      have h02 := hgs_Uz y hy.1 0 2
      have h12 := hgs_Uz y hy.1 1 2
      have h03 := hgs_Uz y hy.1 0 3
      have h13 := hgs_Uz y hy.1 1 3
      unfold covectorLower4
      simp only [Fin.sum_univ_four, hZ_pb_0 y hy, hZ_pb_1 y hy, mul_zero, zero_add,
        h02, h12, h03, h13, h22, h23, h32, h33]
      dsimp [b_fn, a_fn, ωϕ0, ωϕ1, ωθ0, ωθ1, flatOmegaPhi4, flatOmegaTheta4]
      exact ⟨by ring, by ring, by ring, by ring⟩
    have hd_θ0 : DifferentiableAt ℝ ωθ0 z :=
      ((((hω_cd 0).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_θ1 : DifferentiableAt ℝ ωθ1 z :=
      ((((hω_cd 1).1).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕ0 : DifferentiableAt ℝ ωϕ0 z :=
      ((((hω_cd 0).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_ϕ1 : DifferentiableAt ℝ ωϕ1 z :=
      ((((hω_cd 1).2).contDiffAt (hUz_open.mem_nhds hz.1)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_b : DifferentiableAt ℝ b_fn z :=
      (((hZ_pb_cd 2).contDiffAt (hUsub_open.mem_nhds hz_sub)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_a : DifferentiableAt ℝ a_fn z :=
      (((hZ_pb_cd 3).contDiffAt (hUsub_open.mem_nhds hz_sub)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hd_y0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
    have hp2_ω : pderiv4 2 ωθ0 z = 0 ∧ pderiv4 2 ωθ1 z = 0 ∧
        pderiv4 2 ωϕ0 z = 0 ∧ pderiv4 2 ωϕ1 z = 0 := by
      have hθ0 : pderiv4 2 ωθ0 z = 0 := hp2_g_pb z hz.1 3 0
      have hθ1 : pderiv4 2 ωθ1 z = 0 := hp2_g_pb z hz.1 3 1
      have hϕ0 : pderiv4 2 ωϕ0 z = 0 := by
        change pderiv4 2 (fun y => g_pb y 2 0 - y 0 * ωθ0 y) z = 0
        rw [pderiv4_sub (((hg_pb_cd 2 0).contDiffAt (hUz_open.mem_nhds hz.1) |>.of_le (by simp)).differentiableAt one_ne_zero)
              (hd_y0.fun_mul hd_θ0) 2,
            pderiv4_mul hd_y0 hd_θ0 2, hp2_g_pb z hz.1 2 0, hθ0, pderiv4_coord 2 0 z]
        simp
      have hϕ1 : pderiv4 2 ωϕ1 z = 0 := by
        change pderiv4 2 (fun y => g_pb y 2 1 - y 0 * ωθ1 y) z = 0
        rw [pderiv4_sub (((hg_pb_cd 2 1).contDiffAt (hUz_open.mem_nhds hz.1) |>.of_le (by simp)).differentiableAt one_ne_zero)
              (hd_y0.fun_mul hd_θ1) 2,
            pderiv4_mul hd_y0 hd_θ1 2, hp2_g_pb z hz.1 2 1, hθ1, pderiv4_coord 2 0 z]
        simp
      exact ⟨hθ0, hθ1, hϕ0, hϕ1⟩
    exact flat_fiber_circularity_curv_pt4 hUz_open hUsub_open hz.1 hz_sub
      hT_low_eq hZ_low_eq hd_θ0 hd_θ1 hd_ϕ0 hd_ϕ1 hd_b hd_a
      ⟨hp2_ω.1, hp2_ω.2.1, hp2_ω.2.2.1, hp2_ω.2.2.2,
        hp2_Z_pb z hz_sub 2, hp2_Z_pb z hz_sub 3, hp3_b z hz_sub, hp3_a z hz_sub⟩
      hcT hcZ (ha_ne_zero z hz_sub hz.2.2.1) (hp3_ωϕ_UO z hz 0) (hp3_ωϕ_UO z hz 1)
  -- Continuous extension from `U_O` to `{z ∈ U_z | ![z 0, z 1] ∈ closure O}`
  have hext_cl : ∀ (F : Vec4 → ℝ),
      ContinuousOn F U_z →
      (∀ y ∈ U_O, F y = 0) →
      ∀ z ∈ U_z, ![z 0, z 1] ∈ closure O → F z = 0 := by
    intro F hF_cont hF_zero z hz hx_cl
    by_contra hne
    have hε_pos : 0 < |F z| := abs_pos.mpr hne
    obtain ⟨δ₀, hδ₀_pos, hδ₀_F⟩ :=
      Metric.continuousWithinAt_iff.mp (hF_cont z hz) |F z| hε_pos
    obtain ⟨x', hx'_O, hx'_dist⟩ := Metric.mem_closure_iff.mp hx_cl δ₀ hδ₀_pos
    let z' : Vec4 := ![x' 0, x' 1, z 2, z 3]
    have hz'_Uz : z' ∈ U_z := ⟨hx'_O.1.1, hx'_O.1.2, hz.2.2⟩
    have hz'_UO : z' ∈ U_O := ⟨hz'_Uz, hx'_O⟩
    have hz'_dist : dist z' z < δ₀ := by
      rw [dist_pi_lt_iff hδ₀_pos]
      intro ν; fin_cases ν
      · exact lt_of_le_of_lt (dist_le_pi_dist x' ![z 0, z 1] 0) (by rwa [dist_comm])
      · exact lt_of_le_of_lt (dist_le_pi_dist x' ![z 0, z 1] 1) (by rwa [dist_comm])
      · simp [z', hδ₀_pos]
      · simp [z', hδ₀_pos]
    have hcl := hδ₀_F hz'_Uz hz'_dist
    rw [Real.dist_eq, hF_zero z' hz'_UO, zero_sub, abs_neg] at hcl
    exact lt_irrefl _ hcl
  have hπ00_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec4 => (![y 0, y 1, 0, 0] : Vec4)) := by
    rw [contDiff_pi]; intro ν; fin_cases ν
    · exact contDiff_coord4 0
    · exact contDiff_coord4 1
    · exact contDiff_const
    · exact contDiff_const
  have hπ00_maps : MapsTo (fun y : Vec4 => (![y 0, y 1, 0, 0] : Vec4)) U_z U_z :=
    fun y hy => ⟨hy.1, hy.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  have hσ₀_cd : ∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => σ₀ z i j) U_z :=
    fun i j => (hσ_cd i j).comp hπ00_cd.contDiffOn hπ00_maps
  have hα_cd : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => α_fn z i) U_z :=
    fun i => ((contDiffOn_pderiv4_top 3 hUz_open (hω_cd i).2).comp
      hπ00_cd.contDiffOn hπ00_maps).neg
  refine ⟨hO_open, hprod_iff, hfrontier_iff, ?_⟩
  intro z hz hx_cl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    have h0 := hext_cl (fun y => flatSigmaMat2 g_pb y i j - σ₀ y i j)
      (((hσ_cd i j).sub (hσ₀_cd i j)).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hσ_eq_UO y hy i j)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · intro μ i j
    have h0 := hext_cl
      (fun y => pderiv4 μ (fun w => flatSigmaMat2 g_pb w i j) y -
                pderiv4 μ (fun w => σ₀ w i j) y)
      (((contDiffOn_pderiv4_top μ hUz_open (hσ_cd i j)).sub
        (contDiffOn_pderiv4_top μ hUz_open (hσ₀_cd i j))).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hp_σ_eq_UO y hy μ i j)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · intro i
    have h0 := hext_cl
      (fun y => pderiv4 3 (fun w => flatOmegaPhi4 g_pb w i) y - (-α_fn y i))
      (((contDiffOn_pderiv4_top 3 hUz_open (hω_cd i).2).sub (hα_cd i).neg).continuousOn)
      (fun y hy => sub_eq_zero.mpr (hp3_ωϕ_UO y hy i)) z hz hx_cl
    exact sub_eq_zero.mp h0
  · exact hext_cl
      (fun y =>
        (pderiv4 0 (fun w => flatOmegaPhi4 g_pb w 1) y + flatOmegaPhi4 g_pb y 0 * α_fn y 1) -
        (pderiv4 1 (fun w => flatOmegaPhi4 g_pb w 0) y + flatOmegaPhi4 g_pb y 1 * α_fn y 0))
      ((((contDiffOn_pderiv4_top 0 hUz_open (hω_cd 1).2).add
          ((hω_cd 0).2.mul (hα_cd 1))).sub
        ((contDiffOn_pderiv4_top 1 hUz_open (hω_cd 0).2).add
          ((hω_cd 1).2.mul (hα_cd 0)))).continuousOn)
      hcurv_UO z hz hx_cl

/-- Invertibility of `Jᵀ * G` when `IsUnit J.det` and `G.det < 0`: vanishing of all four pulled-back
Euler–Lagrange contractions implies vanishing of the 4-acceleration residual `acc`. -/
private lemma vanishing_acc_of_el_zero4
    {J G : Matrix (Fin 4) (Fin 4) ℝ} (huJ : IsUnit J.det) (hG_det : G.det < 0)
    {acc : Vec4}
    (hzero : ∀ μ : Fin 4, (∑ κ : Fin 4, ∑ ρ : Fin 4, J κ μ * G κ ρ * acc ρ) = 0) :
    acc = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Jᵀ * G
  have huM : IsUnit M.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact huJ.mul (isUnit_iff_ne_zero.mpr (ne_of_lt hG_det))
  have hM_acc : M.mulVec acc = 0 := by
    ext μ
    have hμ := hzero μ
    simp only [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Pi.zero_apply, Fin.sum_univ_four] at hμ ⊢
    linarith only [hμ]
  have hinv := congr_arg M⁻¹.mulVec hM_acc
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M huM, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
  exact hinv

/-- Partial derivative `∂_μ (wᵀ g̃(y) w)` at any `z ∈ U_z` for a fixed `T`-orthogonal tangent vector
`w : Vec4` (`∑_β g̃_{2β}(z) w^β = 0`): all `∂_μ ω_θ` terms cancel identically against `p_2 = 0`. -/
private lemma flat_fiber_pderiv_quadForm_of_orth4
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    {g_pb : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_pb y α β) U_z)
    (hsym : ∀ y ∈ U_z, (g_pb y).IsSymm)
    (hfiber : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0)
    {z : Vec4} (hz : z ∈ U_z) {w : Vec4}
    (horth2 : (∑ β : Fin 4, g_pb z 2 β * w β) = 0)
    (μ : Fin 4) :
    let ℓ : ℝ := ∑ β : Fin 4, g_pb z 3 β * w β
    (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 μ (fun y => g_pb y α β) z * w α * w β) =
      (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
          w (horizIdx4 i) * w (horizIdx4 j)) +
      (if (0 : Fin 4) = μ then 1 else 0) * ℓ ^ 2 +
      2 * ℓ *
        (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
         pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1) := by
  intro ℓ
  have hshift_hd : ∀ (f : Vec4 → ℝ), DifferentiableAt ℝ f z →
      HasDerivAt (fun s : ℝ => f (z + s • basisVec4 μ)) (pderiv4 μ f z) 0 := by
    intro f hf
    have hat : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • basisVec4 μ) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z μ 0)
  have hg_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) z := fun α β =>
    (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hy0_d : DifferentiableAt ℝ (fun y : Vec4 => y 0) z := differentiableAt_coord4 0 z
  have hωθ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) z :=
    fun i => hg_d 3 (horizIdx4 i)
  have hωϕ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) z :=
    fun i => (hg_d 2 (horizIdx4 i)).fun_sub (hy0_d.fun_mul (hωθ_d i))
  have hσ_d : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) z := by
    intro i j
    show DifferentiableAt ℝ
      (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
        y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
        flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
        flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) z
    exact (((hg_d _ _).fun_sub ((hy0_d.fun_mul (hωθ_d i)).fun_mul (hωθ_d j))).fun_sub
      ((hωθ_d i).fun_mul (hωϕ_d j))).fun_sub ((hωϕ_d i).fun_mul (hωθ_d j))
  let A_θ : Vec4 → ℝ := fun y =>
    flatOmegaTheta4 g_pb y 0 * w 0 + flatOmegaTheta4 g_pb y 1 * w 1 + w 2
  let A_ϕ : Vec4 → ℝ := fun y =>
    flatOmegaPhi4 g_pb y 0 * w 0 + flatOmegaPhi4 g_pb y 1 * w 1 + w 3
  have hAθ_z : A_θ z = ℓ := by
    obtain ⟨_, _, h32, h33⟩ := hfiber z hz
    dsimp [A_θ, ℓ, flatOmegaTheta4]
    simp only [Fin.sum_univ_four, h32, h33]
    ring
  have hAϕ_z : A_ϕ z = -z 0 * ℓ := by
    obtain ⟨h22, h23, _, _⟩ := hfiber z hz
    have h2 : (∑ β : Fin 4, g_pb z 2 β * w β) = z 0 * A_θ z + A_ϕ z := by
      dsimp [A_θ, A_ϕ, flatOmegaTheta4, flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23]
      ring
    rw [horth2, hAθ_z] at h2
    linarith only [h2]
  have hLHS : HasDerivAt (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w)
      (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 μ (fun y => g_pb y α β) z * w α * w β) 0 := by
    have hq_eq : (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w) =
        fun s : ℝ => ∑ α : Fin 4, ∑ β : Fin 4, g_pb (z + s • basisVec4 μ) α β * (w α * w β) := by
      ext s; unfold quadForm4 bilinForm4
      simp only [Fin.sum_univ_four]; ring
    rw [hq_eq]
    refine (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ =>
      (hshift_hd (fun y => g_pb y α β) (hg_d α β)).mul_const (w α * w β)).congr_deriv ?_
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  let R_fn : Vec4 → ℝ := fun y =>
    (∑ i : Fin 2, ∑ j : Fin 2, flatSigmaMat2 g_pb y i j * w (horizIdx4 i) * w (horizIdx4 j)) +
    y 0 * (A_θ y) ^ 2 + 2 * A_θ y * A_ϕ y
  have hev : (fun s : ℝ => quadForm4 (g_pb (z + s • basisVec4 μ)) w) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => R_fn (z + s • basisVec4 μ) := by
    have hL_cont : Continuous (fun s : ℝ => z + s • basisVec4 μ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {s : ℝ | z + s • basisVec4 μ ∈ U_z} ∈ 𝓝 (0 : ℝ) :=
      (hUz_open.preimage hL_cont).mem_nhds (by simp [hz])
    filter_upwards [hmem] with s hs
    obtain ⟨h22, h23, h32, h33⟩ := hfiber _ hs
    exact (flat_fiber_algebraic_decomp4 (hsym _ hs) h22 h23 h32 h33).2.2.1 w
  have hd_Aθ : HasDerivAt (fun s : ℝ => A_θ (z + s • basisVec4 μ))
      (pderiv4 μ (fun y => flatOmegaTheta4 g_pb y 0) z * w 0 +
       pderiv4 μ (fun y => flatOmegaTheta4 g_pb y 1) z * w 1) 0 := by
    dsimp [A_θ]
    simpa only [add_zero] using
      (((hshift_hd _ (hωθ_d 0)).mul_const (w 0)).fun_add
        ((hshift_hd _ (hωθ_d 1)).mul_const (w 1))).add_const (w 2)
  have hd_Aϕ : HasDerivAt (fun s : ℝ => A_ϕ (z + s • basisVec4 μ))
      (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
       pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1) 0 := by
    dsimp [A_ϕ]
    simpa only [add_zero] using
      (((hshift_hd _ (hωϕ_d 0)).mul_const (w 0)).fun_add
        ((hshift_hd _ (hωϕ_d 1)).mul_const (w 1))).add_const (w 3)
  have hd_y0 : HasDerivAt (fun s : ℝ => (z + s • basisVec4 μ) 0)
      (if (0 : Fin 4) = μ then 1 else 0) 0 := by
    have h := hshift_hd (fun y : Vec4 => y 0) hy0_d
    rwa [pderiv4_coord μ 0 z] at h
  have hd_σsum : HasDerivAt
      (fun s : ℝ => ∑ i : Fin 2, ∑ j : Fin 2,
        flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j)))
      (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
          (w (horizIdx4 i) * w (horizIdx4 j))) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hshift_hd _ (hσ_d i j)).mul_const _
  have hd_R : HasDerivAt (fun s : ℝ => R_fn (z + s • basisVec4 μ))
      ((∑ i : Fin 2, ∑ j : Fin 2,
          pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z *
            w (horizIdx4 i) * w (horizIdx4 j)) +
        (if (0 : Fin 4) = μ then 1 else 0) * ℓ ^ 2 +
        2 * ℓ *
          (pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 0) z * w 0 +
           pderiv4 μ (fun y => flatOmegaPhi4 g_pb y 1) z * w 1)) 0 := by
    have hfn : (fun s : ℝ => R_fn (z + s • basisVec4 μ)) =
        fun s : ℝ =>
          (∑ i : Fin 2, ∑ j : Fin 2,
            flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j))) +
          (z + s • basisVec4 μ) 0 * (A_θ (z + s • basisVec4 μ) * A_θ (z + s • basisVec4 μ)) +
          2 * A_θ (z + s • basisVec4 μ) * A_ϕ (z + s • basisVec4 μ) := by
      ext s; dsimp [R_fn]
      have hs1 : (∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * w (horizIdx4 i) * w (horizIdx4 j)) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          flatSigmaMat2 g_pb (z + s • basisVec4 μ) i j * (w (horizIdx4 i) * w (horizIdx4 j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hs1]; ring
    rw [hfn]
    have hraw := (hd_σsum.fun_add (hd_y0.fun_mul (hd_Aθ.fun_mul hd_Aθ))).fun_add
      (((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hd_Aθ).fun_mul hd_Aϕ)
    refine hraw.congr_deriv ?_
    simp only [zero_smul, add_zero, hAθ_z, hAϕ_z]
    have hs2 : (∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z * (w (horizIdx4 i) * w (horizIdx4 j))) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        pderiv4 μ (fun y => flatSigmaMat2 g_pb y i j) z * w (horizIdx4 i) * w (horizIdx4 j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hs2]; ring
  exact (hLHS.congr_of_eventuallyEq hev.symm).unique hd_R

/-- Master flat-fiber Euler–Lagrange reduction (Radu `(5.17)–(5.19)`): along any `C²` curve `z_c`
in `U_z` satisfying `p_2 ≡ 0` near `τ` and the boundary closure identities at `z_c τ`, the four
Euler–Lagrange components `el_μ` reduce equivalently to `el_2 = 0`,
`el_3 = ℓ' + ℓ * (α_0 v_0 + α_1 v_1)`, and the horizontal `(x, v, ℓ)` equation for
`el_i - ω_ϕ_i * el_3`. -/
private lemma flat_fiber_reduced_el_identities4
    {U_z : Set Vec4} (hUz_open : IsOpen U_z)
    (hπ00_maps : MapsTo (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) U_z U_z)
    {g_pb : Sym2Field4}
    (hg_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_pb y α β) U_z)
    (hsym : ∀ y ∈ U_z, (g_pb y).IsSymm)
    (hfiber : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0)
    (hp2_g : ∀ y ∈ U_z, ∀ α β : Fin 4, pderiv4 2 (fun u => g_pb u α β) y = 0)
    (α_fn : Vec4 → Fin 2 → ℝ)
    {z_c dz_c : ℝ → Vec4} {ddz_τ : Vec4} {τ : ℝ}
    (hz_ev : ∀ᶠ r in 𝓝 τ, z_c r ∈ U_z)
    (hz_hd : ∀ α : Fin 4, HasDerivAt (fun r => z_c r α) (dz_c τ α) τ)
    (hdz_hd : ∀ α : Fin 4, HasDerivAt (fun r => dz_c r α) (ddz_τ α) τ)
    (hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_c r) 2 β * dz_c r β) =ᶠ[𝓝 τ] fun _ => 0)
    (hσ_eq : ∀ i j : Fin 2,
      flatSigmaMat2 g_pb (z_c τ) i j = flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j)
    (hpσ_eq : ∀ μ : Fin 4, ∀ i j : Fin 2,
      pderiv4 μ (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) =
        pderiv4 μ (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ))
    (hp3_ωϕ : ∀ i : Fin 2,
      pderiv4 3 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) = -α_fn (z_c τ) i)
    (hcurv :
      (pderiv4 0 (fun w => flatOmegaPhi4 g_pb w 1) (z_c τ) +
        flatOmegaPhi4 g_pb (z_c τ) 0 * α_fn (z_c τ) 1) -
      (pderiv4 1 (fun w => flatOmegaPhi4 g_pb w 0) (z_c τ) +
        flatOmegaPhi4 g_pb (z_c τ) 1 * α_fn (z_c τ) 0) = 0) :
    let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ := fun y => flatSigmaMat2 g_pb ![y 0, y 1, 0, 0]
    let ℓ_c : ℝ → ℝ := fun r => ∑ β : Fin 4, g_pb (z_c r) 3 β * dz_c r β
    let dp_τ : Fin 4 → ℝ := fun μ =>
      ∑ β : Fin 4,
        (dirDeriv4 (fun y => g_pb y μ β) (z_c τ) (dz_c τ) * dz_c τ β +
         g_pb (z_c τ) μ β * ddz_τ β)
    let el_τ : Fin 4 → ℝ := fun μ =>
      dp_τ μ -
        (1 / 2 : ℝ) *
          ∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β
    (∀ μ : Fin 4, HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) (dp_τ μ) τ) ∧
    el_τ 2 = 0 ∧
    el_τ 3 = dp_τ 3 + ℓ_c τ * (α_fn (z_c τ) 0 * dz_c τ 0 + α_fn (z_c τ) 1 * dz_c τ 1) ∧
    (∀ i : Fin 2,
      el_τ (horizIdx4 i) - flatOmegaPhi4 g_pb (z_c τ) i * el_τ 3 =
        (∑ j : Fin 2, σ₀ (z_c τ) i j * ddz_τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_c τ) *
            dz_c τ (horizIdx4 k) * dz_c τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_c τ) *
            dz_c τ (horizIdx4 j) * dz_c τ (horizIdx4 k)) +
        (z_c τ 0 * α_fn (z_c τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_c τ) ^ 2) := by
  intro σ₀ ℓ_c dp_τ el_τ
  have hz_τ : z_c τ ∈ U_z := hz_ev.self_of_nhds
  have hp2_τ : (∑ β : Fin 4, g_pb (z_c τ) 2 β * dz_c τ β) = 0 := hp2_ev.self_of_nhds
  have hg_d : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) (z_c τ) := fun α β =>
    (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz_τ)).of_le (by simp)).differentiableAt one_ne_zero
  have hy0_d : DifferentiableAt ℝ (fun y : Vec4 => y 0) (z_c τ) := differentiableAt_coord4 0 (z_c τ)
  have hωθ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y i) (z_c τ) :=
    fun i => hg_d 3 (horizIdx4 i)
  have hωϕ_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y i) (z_c τ) :=
    fun i => (hg_d 2 (horizIdx4 i)).fun_sub (hy0_d.fun_mul (hωθ_d i))
  have hσ_d : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) (z_c τ) := by
    intro i j
    show DifferentiableAt ℝ
      (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
        y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
        flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
        flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) (z_c τ)
    exact (((hg_d _ _).fun_sub ((hy0_d.fun_mul (hωθ_d i)).fun_mul (hωθ_d j))).fun_sub
      ((hωθ_d i).fun_mul (hωϕ_d j))).fun_sub ((hωϕ_d i).fun_mul (hωθ_d j))
  have hdp_hd : ∀ μ : Fin 4,
      HasDerivAt (fun r => ∑ β : Fin 4, g_pb (z_c r) μ β * dz_c r β) (dp_τ μ) τ :=
    fun μ => HasDerivAt.fun_sum fun β _ =>
      (hasDerivAt_comp_vec4 (hg_d μ β) hz_hd).mul (hdz_hd β)
  -- Partial derivatives of `σ₀` in fiber directions `2` and `3` vanish identically
  have hσ₀_d_at : ∀ i j : Fin 2, DifferentiableAt ℝ (fun w => σ₀ w i j) (z_c τ) := by
    intro i j
    have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_c τ) := by
      rw [differentiableAt_pi]; intro ν; fin_cases ν
      · exact differentiableAt_coord4 0 _
      · exact differentiableAt_coord4 1 _
      · exact differentiableAt_const 0
      · exact differentiableAt_const 0
    have hz00 : (![z_c τ 0, z_c τ 1, 0, 0] : Vec4) ∈ U_z := hπ00_maps hz_τ
    have hg0 : ∀ α β : Fin 4, DifferentiableAt ℝ (fun y => g_pb y α β) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun α β => (((hg_cd α β).contDiffAt (hUz_open.mem_nhds hz00)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hy0 : DifferentiableAt ℝ (fun y : Vec4 => y 0) ![z_c τ 0, z_c τ 1, 0, 0] :=
      differentiableAt_coord4 0 _
    have hθ0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaTheta4 g_pb y k) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun k => hg0 3 (horizIdx4 k)
    have hϕ0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun y => flatOmegaPhi4 g_pb y k) ![z_c τ 0, z_c τ 1, 0, 0] :=
      fun k => (hg0 2 (horizIdx4 k)).fun_sub (hy0.fun_mul (hθ0 k))
    have hσ_d00 : DifferentiableAt ℝ (fun y => flatSigmaMat2 g_pb y i j) ![z_c τ 0, z_c τ 1, 0, 0] := by
      show DifferentiableAt ℝ
        (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
          y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
          flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
          flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) _
      exact (((hg0 _ _).fun_sub ((hy0.fun_mul (hθ0 i)).fun_mul (hθ0 j))).fun_sub
        ((hθ0 i).fun_mul (hϕ0 j))).fun_sub ((hϕ0 i).fun_mul (hθ0 j))
    exact hσ_d00.comp (z_c τ) hπ_d
  have hp2_σ₀ : ∀ i j : Fin 2,
      pderiv4 2 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) = 0 := by
    intro i j
    have hfn : (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 2) i j) = fun _ => σ₀ (z_c τ) i j := by
      ext s
      have hv : (![(z_c τ + s • basisVec4 2) 0, (z_c τ + s • basisVec4 2) 1, 0, 0] : Vec4) =
          ![z_c τ 0, z_c τ 1, 0, 0] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      change flatSigmaMat2 g_pb ![(z_c τ + s • basisVec4 2) 0, (z_c τ + s • basisVec4 2) 1, 0, 0] i j =
        flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j
      rw [hv]
    have hc : HasDerivAt (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 2) i j) 0 0 := by
      rw [hfn]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt (hσ₀_d_at i j) hc
  have hp3_σ₀ : ∀ i j : Fin 2,
      pderiv4 3 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) = 0 := by
    intro i j
    have hfn : (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 3) i j) = fun _ => σ₀ (z_c τ) i j := by
      ext s
      have hv : (![(z_c τ + s • basisVec4 3) 0, (z_c τ + s • basisVec4 3) 1, 0, 0] : Vec4) =
          ![z_c τ 0, z_c τ 1, 0, 0] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      change flatSigmaMat2 g_pb ![(z_c τ + s • basisVec4 3) 0, (z_c τ + s • basisVec4 3) 1, 0, 0] i j =
        flatSigmaMat2 g_pb ![z_c τ 0, z_c τ 1, 0, 0] i j
      rw [hv]
    have hc : HasDerivAt (fun s : ℝ => σ₀ (z_c τ + s • basisVec4 3) i j) 0 0 := by
      rw [hfn]; exact hasDerivAt_const 0 _
    exact pderiv4_eq_of_hasDerivAt (hσ₀_d_at i j) hc
  have hp2_ωϕ : ∀ i : Fin 2, pderiv4 2 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) = 0 := by
    intro i
    change pderiv4 2 (fun y => g_pb y 2 (horizIdx4 i) - y 0 * g_pb y 3 (horizIdx4 i)) (z_c τ) = 0
    rw [pderiv4_sub (hg_d 2 (horizIdx4 i)) (hy0_d.fun_mul (hg_d 3 (horizIdx4 i))) 2,
        pderiv4_mul hy0_d (hg_d 3 (horizIdx4 i)) 2,
        hp2_g (z_c τ) hz_τ 2 (horizIdx4 i), hp2_g (z_c τ) hz_τ 3 (horizIdx4 i),
        pderiv4_coord 2 0 (z_c τ)]
    simp
  -- 1. `el_τ 2 = 0`
  have hel2 : el_τ 2 = 0 := by
    have hdp2 : dp_τ 2 = 0 :=
      (hdp_hd 2).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hp2_ev)
    dsimp [el_τ]
    rw [hdp2]
    simp [hp2_g (z_c τ) hz_τ]
  -- 2. `el_τ 3`
  have hel3 : el_τ 3 = dp_τ 3 + ℓ_c τ * (α_fn (z_c τ) 0 * dz_c τ 0 + α_fn (z_c τ) 1 * dz_c τ 1) := by
    have hqf3 := flat_fiber_pderiv_quadForm_of_orth4 hUz_open hg_cd hsym hfiber hz_τ hp2_τ 3
    dsimp at hqf3
    change dp_τ 3 - (1 / 2 : ℝ) *
        (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 3 (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β) = _
    rw [hqf3]
    simp only [Fin.sum_univ_two, hpσ_eq 3, hp3_σ₀, hp3_ωϕ, Fin.isValue, zero_mul, add_zero]
    dsimp [ℓ_c]; ring
  -- 3. `el_τ (horizIdx4 i) - ω_ϕ_i * el_τ 3`
  have hdz3_eq : dz_c τ 3 =
      -z_c τ 0 * ℓ_c τ - flatOmegaPhi4 g_pb (z_c τ) 0 * dz_c τ 0 -
        flatOmegaPhi4 g_pb (z_c τ) 1 * dz_c τ 1 := by
    obtain ⟨h22, h23, h32, h33⟩ := hfiber (z_c τ) hz_τ
    have hp3 : ℓ_c τ =
        flatOmegaTheta4 g_pb (z_c τ) 0 * dz_c τ 0 +
        flatOmegaTheta4 g_pb (z_c τ) 1 * dz_c τ 1 + dz_c τ 2 := by
      dsimp [ℓ_c, flatOmegaTheta4]
      simp only [Fin.sum_univ_four, h32, h33]; ring
    have hp2 : (∑ β : Fin 4, g_pb (z_c τ) 2 β * dz_c τ β) =
        z_c τ 0 * ℓ_c τ +
          (flatOmegaPhi4 g_pb (z_c τ) 0 * dz_c τ 0 +
           flatOmegaPhi4 g_pb (z_c τ) 1 * dz_c τ 1 + dz_c τ 3) := by
      rw [hp3]; dsimp [flatOmegaTheta4, flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23]; ring
    rw [hp2_τ] at hp2
    linarith only [hp2]
  have hel_horiz : ∀ i : Fin 2,
      el_τ (horizIdx4 i) - flatOmegaPhi4 g_pb (z_c τ) i * el_τ 3 =
        (∑ j : Fin 2, σ₀ (z_c τ) i j * ddz_τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_c τ) *
            dz_c τ (horizIdx4 k) * dz_c τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_c τ) *
            dz_c τ (horizIdx4 j) * dz_c τ (horizIdx4 k)) +
        (z_c τ 0 * α_fn (z_c τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_c τ) ^ 2 := by
    intro i
    have hev_pi :
        (fun r => ∑ β : Fin 4, g_pb (z_c r) (horizIdx4 i) β * dz_c r β) =ᶠ[𝓝 τ]
        fun r =>
          (∑ j : Fin 2, flatSigmaMat2 g_pb (z_c r) i j * dz_c r (horizIdx4 j)) +
          flatOmegaPhi4 g_pb (z_c r) i * ℓ_c r := by
      filter_upwards [hz_ev, hp2_ev] with r hr hp2_r
      obtain ⟨h22, h23, h32, h33⟩ := hfiber (z_c r) hr
      have hmom := (flat_fiber_algebraic_decomp4 (hsym (z_c r) hr) h22 h23 h32 h33).2.2.2 i (dz_c r)
      rw [hmom, hp2_r, mul_zero, add_zero]
    have hRHS_hd : HasDerivAt
        (fun r =>
          (∑ j : Fin 2, flatSigmaMat2 g_pb (z_c r) i j * dz_c r (horizIdx4 j)) +
          flatOmegaPhi4 g_pb (z_c r) i * ℓ_c r)
        ((∑ j : Fin 2,
            (dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) * dz_c τ (horizIdx4 j) +
             flatSigmaMat2 g_pb (z_c τ) i j * ddz_τ (horizIdx4 j))) +
          (dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) * ℓ_c τ +
           flatOmegaPhi4 g_pb (z_c τ) i * dp_τ 3)) τ :=
      (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_comp_vec4 (hσ_d i j) hz_hd).mul (hdz_hd (horizIdx4 j))).add
        ((hasDerivAt_comp_vec4 (hωϕ_d i) hz_hd).mul (hdp_hd 3))
    have hdp_i : dp_τ (horizIdx4 i) =
        (∑ j : Fin 2,
          (dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) * dz_c τ (horizIdx4 j) +
           flatSigmaMat2 g_pb (z_c τ) i j * ddz_τ (horizIdx4 j))) +
        (dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) * ℓ_c τ +
         flatOmegaPhi4 g_pb (z_c τ) i * dp_τ 3) :=
      (hdp_hd (horizIdx4 i)).unique (hRHS_hd.congr_of_eventuallyEq hev_pi)
    have hqf_i := flat_fiber_pderiv_quadForm_of_orth4 hUz_open hg_cd hsym hfiber hz_τ hp2_τ (horizIdx4 i)
    dsimp at hqf_i
    have hdir_σ : ∀ j : Fin 2,
        dirDeriv4 (fun w => flatSigmaMat2 g_pb w i j) (z_c τ) (dz_c τ) =
          dz_c τ 0 * pderiv4 0 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) +
          dz_c τ 1 * pderiv4 1 (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] i j) (z_c τ) := by
      intro j; unfold dirDeriv4
      simp only [Fin.sum_univ_four, hpσ_eq, hp2_σ₀, hp3_σ₀, mul_zero, add_zero]
    have hdir_ωϕ :
        dirDeriv4 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) (dz_c τ) =
          dz_c τ 0 * pderiv4 0 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) +
          dz_c τ 1 * pderiv4 1 (fun w => flatOmegaPhi4 g_pb w i) (z_c τ) -
          dz_c τ 3 * α_fn (z_c τ) i := by
      unfold dirDeriv4
      simp only [Fin.sum_univ_four, hp2_ωϕ, hp3_ωϕ, mul_zero, add_zero]
      ring
    have hel_i_def : el_τ (horizIdx4 i) =
        dp_τ (horizIdx4 i) -
          (1 / 2 : ℝ) *
            ∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 (horizIdx4 i) (fun y => g_pb y α β) (z_c τ) * dz_c τ α * dz_c τ β := rfl
    rw [hel_i_def, hdp_i, hqf_i, hel3]
    dsimp [σ₀]
    simp only [Fin.sum_univ_two, horizIdx4_zero, horizIdx4_one, hσ_eq, hpσ_eq,
      hdir_σ 0, hdir_σ 1, hdir_ωϕ, hdz3_eq]
    fin_cases i
    · simp only [horizIdx4_zero, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      dsimp [ℓ_c]
      linear_combination -(dz_c τ 1 * ℓ_c τ) * hcurv
    · simp only [horizIdx4_one, Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      dsimp [ℓ_c]
      linear_combination (dz_c τ 0 * ℓ_c τ) * hcurv
  exact ⟨hdp_hd, hel2, hel3, hel_horiz⟩

/-- **Radu Lemma 5.1 (Ergosurface Boundary Null Geodesic Reflection)**
(`arXiv:2609.23872v3`, §5.1, pages 48–52):
if a Euclidean-arclength `T`-orthogonal null geodesic `(γ_ext, v_ext)` on `(a, s₀ + ε)` (`a < s₀`,
`0 < ε`) remains in `π⁻¹(frontier H)` for `s ∈ (a, s₀)` and touches the ergosurface at `s₀`
(`spatialProj4 (γ_ext s₀) ∈ frontier H` and `killingNorm4 stationaryVec4 S.g (γ_ext s₀) = 0`),
then there exists `δ_ext ∈ (0, ε)` such that `spatialProj4 (γ_ext s) ∈ frontier H` for all
`s ∈ (a, s₀ + δ_ext)`. -/
theorem ergosurface_boundary_null_geodesic_reflection4
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    {a s₀ ε : ℝ} (has₀ : a < s₀) (hε_pos : 0 < ε)
    {γ_ext v_ext : ℝ → Vec4}
    (h_before : ∀ s ∈ Set.Ioo a s₀, spatialProj4 (γ_ext s) ∈ frontier H)
    (hs₀_fr : spatialProj4 (γ_ext s₀) ∈ frontier H)
    (hext_Q : ∀ s ∈ Set.Ioo a (s₀ + ε), γ_ext s ∈ stationaryCylinder4 S.Q)
    (hext_γ_hd : ∀ s ∈ Set.Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => γ_ext t μ) (v_ext s μ) s)
    (hext_v_hd : ∀ s ∈ Set.Ioo a (s₀ + ε), ∀ μ : Fin 4,
      HasDerivAt (fun t => v_ext t μ) (euclidGeodAccelVec4 S.g (γ_ext s) (v_ext s) μ) s)
    (hext_constr : ∀ s ∈ Set.Ioo a (s₀ + ε),
      euclidSq4 (v_ext s) = 1 ∧
      quadForm4 (S.g (γ_ext s)) (v_ext s) = 0 ∧
      bilinForm4 (S.g (γ_ext s)) (stationaryVec4 (γ_ext s)) (v_ext s) = 0)
    (hp₀_null : killingNorm4 stationaryVec4 S.g (γ_ext s₀) = 0) :
    ∃ δ_ext ∈ Set.Ioo 0 ε,
      ∀ s ∈ Set.Ioo a (s₀ + δ_ext), spatialProj4 (γ_ext s) ∈ frontier H := by
  have hs₀_Ioo : s₀ ∈ Set.Ioo a (s₀ + ε) := ⟨has₀, lt_add_of_pos_right s₀ hε_pos⟩
  let p₀ : Vec4 := γ_ext s₀
  let q₀ : Vec3 := spatialProj4 p₀
  have hp₀_Q : p₀ ∈ stationaryCylinder4 S.Q := hext_Q s₀ hs₀_Ioo
  have hp₀_ergo : p₀ ∈ S.ergosurface := ⟨hp₀_Q, hp₀_null⟩
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hq₀_H : q₀ ∈ H := by
    have hfr := hs₀_fr; rw [frontier, hH_closed.closure_eq] at hfr; exact hfr.1
  have hq₀_sub : q₀ ∈ S.Q \ closure P.C_minus := by
    refine ⟨hp₀_Q, fun hcl => ?_⟩
    exact (hfam.H_sub_H0 hq₀_H).2 (P.closure_C_minus_sub ⟨hcl, hp₀_Q⟩)
  -- 1. Collinearity at `s₀`, strict positivity `0 < g(T, T)` on `(s₀ - δ_pos, s₀ + δ_pos) \ {s₀}`,
  --    flat-fiber chart `(Ψ_chart, Ξ_chart)`, and local affine reparametrization `(γ_aff, X_aff)`
  obtain ⟨lam₀, δ_pos, _, _, hv₀_col, hδ_pos_pos, _, _, hpos_near⟩ :=
    ergosurface_geod_collinear_and_strict_pos_near S has₀ hε_pos
      hext_Q hext_γ_hd hext_v_hd hext_constr hp₀_null
  obtain ⟨δ_x, δ_ϕ, V_q, Ψ_chart, Ξ_chart, hδ_x_pos, hδ_ϕ_pos, hVq_open, hVq_sub, hq₀_Vq,
      hΨ_cd, hΞ_cd, hmaps_Ψ, hmaps_Ξ, hleft, hright, hΨ_0, hΞ_p₀, hΞ0_eq, hΞ1_pderiv,
      hΨ_shift, hjac_col2, hdet_symm_neg, hg_theta_indep, hfiber_block⟩ :=
    exists_ergosurface_flat_fiber_chart4 S (S.isOpen_Q.sdiff isClosed_closure)
      (fun _ hq => hq.1) hp₀_ergo hq₀_sub
  obtain ⟨τ₁, δ₁, γ_aff, X_aff, τ_of_s, hτ₁_pos, hδ₁_pos, hδ₁_lt_ε, ha_lt_sδ₁,
      hγ_aff_cd, hX_aff_cd, hτ_cd, hγ_aff_0, hX_aff_0, hτ_s₀, hτ_mono,
      haff_ode, hreparam, hsurj_neg, ⟨δ_out, hδ_out_Ioo, hτ_out⟩, haff_uniq⟩ :=
    exists_affine_reparam_of_euclidGeod_near S has₀ hε_pos
      hext_Q hext_γ_hd hext_v_hd (hext_constr s₀ hs₀_Ioo).1
  let U_z : Set Vec4 := flatChartBox4 δ_x δ_ϕ
  let U_p : Set Vec4 := stationaryCylinder4 V_q
  let g_pb : Sym2Field4 := pullbackSym2_4 Ψ_chart S.g
  let O : Set Vec2 :=
    {x ∈ flatBox2 δ_x | 0 < x 0 ∧
      Ψ_chart ![x 0, x 1, 0, 0] ∈ stationaryCylinder4 (extDomain3 S P H)}
  let σ₀ : Vec4 → Matrix (Fin 2) (Fin 2) ℝ := fun z => flatSigmaMat2 g_pb ![z 0, z 1, 0, 0]
  let α_fn : Vec4 → Fin 2 → ℝ :=
    fun z i => -pderiv4 3 (fun y => flatOmegaPhi4 g_pb y i) ![z 0, z 1, 0, 0]
  obtain ⟨_, _, hfrontier_iff, hclosure_id⟩ :=
    flat_fiber_product_domain_and_closure_identities4 hfam hδ_ϕ_pos hVq_open hVq_sub
      hΨ_cd hΞ_cd hmaps_Ψ hmaps_Ξ hleft hright hΞ0_eq hΞ1_pderiv hΨ_shift hjac_col2
      hdet_symm_neg hg_theta_indep hfiber_block
  have hUz_open : IsOpen U_z :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      ((isOpen_lt (continuous_apply 1).abs continuous_const).inter
        (isOpen_lt (continuous_apply 3).abs continuous_const))
  have hUp_open : IsOpen U_p := isOpen_stationaryCylinder4 hVq_open
  have hmaps_Ω : MapsTo Ψ_chart U_z (stationaryCylinder4 S.Ω₃) :=
    fun _ hz => S.Q_sub_Ω₃ (hVq_sub (hmaps_Ψ hz)).1
  have hg_pb_cd : ∀ α β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g_pb z α β) U_z := by
    intro α β
    have hfn : (fun z => g_pb z α β) =
        fun z => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jacobianMat4 Ψ_chart z μ α * S.g (Ψ_chart z) μ ν * jacobianMat4 Ψ_chart z ν β := by
      ext z; exact pullbackSym2_4_apply Ψ_chart S.g z α β
    rw [hfn]
    exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (((contDiffOn_pderiv4_top α hUz_open ((coordCLM4 μ).contDiff.comp_contDiffOn hΨ_cd)).mul
        ((S.vacuum.smooth μ ν).comp hΨ_cd hmaps_Ω)).mul
        (contDiffOn_pderiv4_top β hUz_open ((coordCLM4 ν).contDiff.comp_contDiffOn hΨ_cd)))
  have hp2_g_pb : ∀ y ∈ U_z, ∀ α β : Fin 4, pderiv4 2 (fun u => g_pb u α β) y = 0 := by
    intro y hy α β
    obtain ⟨r_b, hr_b_pos, hball⟩ := Metric.isOpen_iff.mp hUz_open y hy
    have hev : (fun s : ℝ => g_pb (y + s • basisVec4 2) α β) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => g_pb ![y 0, y 1, 0, y 3] α β := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b_pos)] with s hs
      have hv : y + s • basisVec4 2 = ![y 0, y 1, y 2 + s, y 3] := by
        ext ν; fin_cases ν <;> simp [basisVec4_apply]
      rw [hv]
      exact congr_fun (congr_fun (hg_theta_indep y hy (y 2 + s)) α) β
    exact pderiv4_eq_of_hasDerivAt
      ((((hg_pb_cd α β).contDiffAt (hUz_open.mem_nhds hy)).of_le (by simp)).differentiableAt
        one_ne_zero)
      ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
  have hfiber_g : ∀ y ∈ U_z,
      g_pb y 2 2 = y 0 ∧ g_pb y 2 3 = 1 ∧ g_pb y 3 2 = 1 ∧ g_pb y 3 3 = 0 :=
    hfiber_block
  have hπ00_maps : MapsTo (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) U_z U_z :=
    fun w hw => ⟨hw.1, hw.2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
  -- 2. Choose open affine window `I_open = (-τ₂', τ₂')` around `0` inside `U_p` with `g(T, X_aff) = 0`
  let δ_in : ℝ := min (δ₁ / 2) (δ_pos / 2)
  have hδ_in_pos : 0 < δ_in := lt_min (half_pos hδ₁_pos) (half_pos hδ_pos_pos)
  have hδ_in_le1 : δ_in ≤ δ₁ := le_trans (min_le_left _ _) (half_le_self (le_of_lt hδ₁_pos))
  have hδ_in_lep : δ_in ≤ δ_pos := le_trans (min_le_right _ _) (half_le_self (le_of_lt hδ_pos_pos))
  have hτ_neg_in : τ_of_s (s₀ - δ_in) < 0 := by
    rw [← hτ_s₀]
    exact hτ_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hτ_pos_in : 0 < τ_of_s (s₀ + δ_in) := by
    rw [← hτ_s₀]
    exact hτ_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hpre_Up : IsOpen {τ : ℝ | γ_aff τ ∈ U_p} := hUp_open.preimage hγ_aff_cd.continuous
  have h0_pre_Up : (0 : ℝ) ∈ {τ : ℝ | γ_aff τ ∈ U_p} := by
    show spatialProj4 (γ_aff 0) ∈ V_q; rw [hγ_aff_0]; exact hq₀_Vq
  obtain ⟨r_Up, hr_Up_pos, hball_Up⟩ := Metric.isOpen_iff.mp hpre_Up 0 h0_pre_Up
  let τ₂' : ℝ := min (min τ₁ r_Up) (min (-τ_of_s (s₀ - δ_in)) (τ_of_s (s₀ + δ_in)))
  have hτ₂'_pos : 0 < τ₂' :=
    lt_min (lt_min hτ₁_pos hr_Up_pos) (lt_min (neg_pos.mpr hτ_neg_in) hτ_pos_in)
  let τ₂ : ℝ := τ₂' / 2
  have hτ₂_pos : 0 < τ₂ := half_pos hτ₂'_pos
  have hτ₂_lt : τ₂ < τ₂' := half_lt_self hτ₂'_pos
  let I_open : Set ℝ := Set.Ioo (-τ₂') τ₂'
  have hI_open : IsOpen I_open := isOpen_Ioo
  have hγ_Up_I : ∀ τ ∈ I_open, γ_aff τ ∈ U_p := by
    intro τ hτ
    apply hball_Up
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have hle : τ₂' ≤ r_Up := le_trans (min_le_left _ _) (min_le_right _ _)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hI_sub_τ₁ : ∀ τ ∈ I_open, τ ∈ Set.Icc (-τ₁) τ₁ := by
    intro τ hτ
    have hle : τ₂' ≤ τ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have horth_I : ∀ τ ∈ I_open,
      bilinForm4 (S.g (γ_aff τ)) (stationaryVec4 (γ_aff τ)) (X_aff τ) = 0 := by
    intro τ hτ
    have hle_l : τ_of_s (s₀ - δ_in) ≤ -τ₂' := by
      have : τ₂' ≤ -τ_of_s (s₀ - δ_in) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hle_r : τ₂' ≤ τ_of_s (s₀ + δ_in) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hτ_im : τ ∈ τ_of_s '' Set.Icc (s₀ - δ_in) (s₀ + δ_in) := by
      apply intermediate_value_Icc (by linarith) hτ_cd.continuous.continuousOn
      exact ⟨le_trans hle_l (le_of_lt hτ.1), le_trans (le_of_lt hτ.2) hle_r⟩
    obtain ⟨s, hs_in, rfl⟩ := hτ_im
    have hs_δ₁ : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith [hs_in.1], by linarith [hs_in.2]⟩
    have hs_Ioo : s ∈ Set.Ioo a (s₀ + ε) :=
      ⟨lt_of_lt_of_le ha_lt_sδ₁ hs_δ₁.1, lt_of_le_of_lt hs_δ₁.2 (by linarith)⟩
    obtain ⟨hγ_eq, c, _, hX_eq⟩ := hreparam s hs_δ₁
    have horth_s := (hext_constr s hs_Ioo).2.2
    rw [hX_eq, ← hγ_eq, bilinForm4_smul_right, horth_s, mul_zero]
  -- 3. Pull back `γ_aff` to `z_γ := Ξ_chart ∘ γ_aff` on `I_open`
  let z_γ : ℝ → Vec4 := fun τ => Ξ_chart (γ_aff τ)
  let dz_γ : ℝ → Vec4 := fun τ α => dirDeriv4 (fun p => Ξ_chart p α) (γ_aff τ) (X_aff τ)
  let ddz_γ : ℝ → Vec4 := fun τ α => deriv (fun r => dz_γ r α) τ
  have hz_γ_Uz : ∀ τ ∈ I_open, z_γ τ ∈ U_z := fun τ hτ => hmaps_Ξ (hγ_Up_I τ hτ)
  have hz_γ_0 : z_γ 0 = 0 := by dsimp [z_γ]; rw [hγ_aff_0, hΞ_p₀]
  have hz_γ_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_γ I_open :=
    hΞ_cd.comp hγ_aff_cd.contDiffOn hγ_Up_I
  have hdz_γ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => dz_γ τ α) I_open := by
    intro α
    exact ContDiffOn.sum fun ν _ =>
      (((coordCLM4 ν).contDiff.comp hX_aff_cd).contDiffOn).mul
        ((contDiffOn_pderiv4_top ν hUp_open
          ((coordCLM4 α).contDiff.comp_contDiffOn hΞ_cd)).comp hγ_aff_cd.contDiffOn hγ_Up_I)
  have hz_γ_hd : ∀ τ ∈ I_open, ∀ α : Fin 4,
      HasDerivAt (fun r => z_γ r α) (dz_γ τ α) τ := by
    intro τ hτ α
    have hΞ_d : DifferentiableAt ℝ (fun p => Ξ_chart p α) (γ_aff τ) :=
      ((((coordCLM4 α).contDiff.comp_contDiffOn hΞ_cd).contDiffAt
        (hUp_open.mem_nhds (hγ_Up_I τ hτ))).of_le (by simp)).differentiableAt one_ne_zero
    exact hasDerivAt_comp_vec4 hΞ_d (haff_ode τ (hI_sub_τ₁ τ hτ)).2.1
  have hdz_γ_hd : ∀ τ ∈ I_open, ∀ α : Fin 4,
      HasDerivAt (fun r => dz_γ r α) (ddz_γ τ α) τ := by
    intro τ hτ α
    exact (((hdz_γ_cd α).contDiffAt (hI_open.mem_nhds hτ)).of_le
      (by simp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hJ_dz_γ : ∀ τ ∈ I_open,
      (jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ) = X_aff τ := by
    intro τ hτ
    obtain ⟨hdγ, _, _⟩ := euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
      (hz_γ_Uz τ hτ) (hz_γ_hd τ hτ) (hdz_γ_hd τ hτ)
    have hev_Ψ : ∀ σ : Fin 4, (fun r => γ_aff r σ) =ᶠ[𝓝 τ] fun r => Ψ_chart (z_γ r) σ := by
      intro σ
      filter_upwards [hI_open.mem_nhds hτ] with r hr
      exact (congr_fun (hright (γ_aff r) (hγ_Up_I r hr)) σ).symm
    ext σ
    exact ((hdγ σ).congr_of_eventuallyEq (hev_Ψ σ)).unique ((haff_ode τ (hI_sub_τ₁ τ hτ)).2.1 σ)
  have hdz_γ_0 : dz_γ 0 = lam₀ • basisVec4 2 := by
    have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
    have hJ0 := hJ_dz_γ 0 h0_I
    rw [hz_γ_0, hX_aff_0, hv₀_col] at hJ0
    have hcol2 : (jacobianMat4 Ψ_chart 0).mulVec (lam₀ • basisVec4 2) =
        lam₀ • stationaryVec4 p₀ := by
      ext μ
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
        add_zero, zero_add]
      rw [hjac_col2 0 (by simp [flatChartBox4, hδ_x_pos, hδ_ϕ_pos]) μ, hΨ_0]
      ring
    rw [← hcol2] at hJ0
    have huJ0 : IsUnit (jacobianMat4 Ψ_chart 0).det :=
      (hdet_symm_neg 0 (by simp [flatChartBox4, hδ_x_pos, hδ_ϕ_pos])).1
    have hinv := congr_arg (jacobianMat4 Ψ_chart 0)⁻¹.mulVec hJ0
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huJ0, Matrix.one_mulVec] using hinv
  have hp2_γ_I : ∀ τ ∈ I_open, (∑ β : Fin 4, g_pb (z_γ τ) 2 β * dz_γ τ β) = 0 := by
    intro τ hτ
    have h1 : (∑ β : Fin 4, g_pb (z_γ τ) 2 β * dz_γ τ β) =
        bilinForm4 (S.g (Ψ_chart (z_γ τ)))
          (fun μ => jacobianMat4 Ψ_chart (z_γ τ) μ 2)
          ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) := by
      unfold bilinForm4
      simp only [g_pb, pullbackSym2_4_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hT_col : (fun μ => jacobianMat4 Ψ_chart (z_γ τ) μ 2) =
        stationaryVec4 (Ψ_chart (z_γ τ)) :=
      funext (hjac_col2 (z_γ τ) (hz_γ_Uz τ hτ))
    rw [h1, hT_col, hJ_dz_γ τ hτ, hright (γ_aff τ) (hγ_Up_I τ hτ)]
    exact horth_I τ hτ
  -- Frontier & `closure O \ O` membership on `[-τ₂, 0)` and `closure O` on `[-τ₂, 0]`
  have hneg_fr_pos : ∀ τ ∈ Set.Icc (-τ₂) 0, τ < 0 →
      0 < z_γ τ 0 ∧ ![z_γ τ 0, z_γ τ 1] ∈ closure O \ O := by
    intro τ hτ hτ_lt
    have hτ_I : τ ∈ I_open := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨s, hs_δ₁, hs_eq, hs_lt_fn⟩ := hsurj_neg τ ⟨(hI_sub_τ₁ τ hτ_I).1, hτ.2⟩
    have hs_δ₁' : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) := ⟨hs_δ₁.1, by linarith [hs_δ₁.2, hδ₁_pos]⟩
    have hs_lt : s < s₀ := hs_lt_fn hτ_lt
    have hs_gt_in : s₀ - δ_in < s := by
      by_contra hle; push Not at hle
      have hmono_le : τ_of_s s ≤ τ_of_s (s₀ - δ_in) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hτ_mono hs_δ₁' ⟨by linarith, by linarith⟩ hlt)
      have hle_τ₂' : τ₂' ≤ -τ_of_s (s₀ - δ_in) := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [hτ.1, hs_eq]
    have hs_Ioo_a : s ∈ Set.Ioo a s₀ := ⟨lt_of_lt_of_le (by linarith) (le_of_lt hs_gt_in), hs_lt⟩
    have hγ_eq : γ_ext s = γ_aff τ := by rw [← hs_eq]; exact (hreparam s hs_δ₁').1
    have hpos_s : 0 < killingNorm4 stationaryVec4 S.g (γ_ext s) :=
      hpos_near s ⟨by linarith, by linarith⟩ (ne_of_lt hs_lt)
    have hz0_pos : 0 < z_γ τ 0 := by
      dsimp [z_γ]; rw [hΞ0_eq (γ_aff τ) (hγ_Up_I τ hτ_I), ← hγ_eq]; exact hpos_s
    have hΨz : Ψ_chart (z_γ τ) = γ_ext s := by
      dsimp [z_γ]; rw [hright (γ_aff τ) (hγ_Up_I τ hτ_I), hγ_eq]
    refine ⟨hz0_pos, (hfrontier_iff (z_γ τ) (hz_γ_Uz τ hτ_I) hz0_pos).mp ?_⟩
    rw [hΨz]; exact h_before s hs_Ioo_a
  have hneg_clO : ∀ τ ∈ Set.Icc (-τ₂) 0, ![z_γ τ 0, z_γ τ 1] ∈ closure O := by
    intro τ hτ
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · exact (hneg_fr_pos τ hτ hlt).2.1
    · rw [Metric.mem_closure_iff]
      intro r hr
      have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
      have hc2 : ContinuousAt (fun t : ℝ => (![z_γ t 0, z_γ t 1] : Vec2)) 0 := by
        rw [continuousAt_pi]; intro i; fin_cases i
        · exact (hz_γ_hd 0 h0_I 0).continuousAt
        · exact (hz_γ_hd 0 h0_I 1).continuousAt
      obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.continuousAt_iff.mp hc2 (r / 2) (half_pos hr)
      let t₁ : ℝ := -min (τ₂ / 2) (δ_c / 2)
      have ht₁_neg : t₁ < 0 := neg_lt_zero.mpr (lt_min (half_pos hτ₂_pos) (half_pos hδ_c_pos))
      have ht₁_Icc : t₁ ∈ Set.Icc (-τ₂) 0 := by
        refine ⟨?_, le_of_lt ht₁_neg⟩
        have : min (τ₂ / 2) (δ_c / 2) ≤ τ₂ / 2 := min_le_left _ _
        dsimp [t₁]; linarith
      have ht₁_cl : (![z_γ t₁ 0, z_γ t₁ 1] : Vec2) ∈ closure O :=
        (hneg_fr_pos t₁ ht₁_Icc ht₁_neg).2.1
      obtain ⟨y, hy_O, hy_dist⟩ := Metric.mem_closure_iff.mp ht₁_cl (r / 2) (half_pos hr)
      have hdt₁ : dist t₁ 0 < δ_c := by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht₁_neg]
        have : min (τ₂ / 2) (δ_c / 2) ≤ δ_c / 2 := min_le_right _ _
        dsimp [t₁]; linarith
      have hd_z := hδ_c hdt₁
      refine ⟨y, hy_O, ?_⟩
      have htr := dist_triangle (![z_γ 0 0, z_γ 0 1] : Vec2) (![z_γ t₁ 0, z_γ t₁ 1] : Vec2) y
      rw [dist_comm] at hd_z
      linarith
  -- Reduced equations satisfied by `z_γ` on `[-τ₂, 0]`
  let ℓ_γ : ℝ → ℝ := fun r => ∑ β : Fin 4, g_pb (z_γ r) 3 β * dz_γ r β
  let dp3_γ : ℝ → ℝ := fun τ =>
    ∑ β : Fin 4,
      (dirDeriv4 (fun y => g_pb y 3 β) (z_γ τ) (dz_γ τ) * dz_γ τ β +
       g_pb (z_γ τ) 3 β * ddz_γ τ β)
  have hγ_red_eq : ∀ τ ∈ Set.Icc (-τ₂) 0,
      HasDerivAt ℓ_γ (dp3_γ τ) τ ∧
      dp3_γ τ + ℓ_γ τ * (α_fn (z_γ τ) 0 * dz_γ τ 0 + α_fn (z_γ τ) 1 * dz_γ τ 1) = 0 ∧
      ∀ i : Fin 2,
        (∑ j : Fin 2, σ₀ (z_γ τ) i j * ddz_γ τ (horizIdx4 j)) +
        (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ τ) *
            dz_γ τ (horizIdx4 k) * dz_γ τ (horizIdx4 j)) -
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∑ k : Fin 2,
          pderiv4 (horizIdx4 i) (fun w => σ₀ w j k) (z_γ τ) *
            dz_γ τ (horizIdx4 j) * dz_γ τ (horizIdx4 k)) +
        (z_γ τ 0 * α_fn (z_γ τ) i -
          (1 / 2 : ℝ) * (if (0 : Fin 2) = i then 1 else 0)) * (ℓ_γ τ) ^ 2 = 0 := by
    intro τ hτ
    have hτ_I : τ ∈ I_open := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hz_ev : ∀ᶠ r in 𝓝 τ, z_γ r ∈ U_z := by
      filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact hz_γ_Uz r hr
    have hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_γ r) 2 β * dz_γ r β) =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact hp2_γ_I r hr
    obtain ⟨hσ_c, hpσ_c, hp3_c, hcurv_c⟩ :=
      hclosure_id (z_γ τ) (hz_γ_Uz τ hτ_I) (hneg_clO τ hτ)
    obtain ⟨hdp_hd, _, hel3, hel_h⟩ :=
      flat_fiber_reduced_el_identities4 hUz_open hπ00_maps hg_pb_cd
        (fun y hy => (hdet_symm_neg y hy).2.1) hfiber_g hp2_g_pb α_fn
        hz_ev (hz_γ_hd τ hτ_I) (hdz_γ_hd τ hτ_I) hp2_ev hσ_c hpσ_c hp3_c hcurv_c
    dsimp at hdp_hd hel3 hel_h
    -- Pullback Euler–Lagrange vanishes for `γ_aff`
    obtain ⟨hdγ_el, hddγ_el, hel_pb⟩ :=
      euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
        (hz_γ_Uz τ hτ_I) (hz_γ_hd τ hτ_I) (hdz_γ_hd τ hτ_I)
    have hddγ_eq : ∀ ρ : Fin 4,
        ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_γ τ) ρ α * ddz_γ τ α) +
         (∑ α : Fin 4, ∑ β : Fin 4,
           pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_γ τ) * dz_γ τ α * dz_γ τ β)) =
        -∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_aff τ) ρ μ ν * X_aff τ μ * X_aff τ ν := by
      intro ρ
      have hev_d : (fun r => X_aff r ρ) =ᶠ[𝓝 τ]
          fun r => ((jacobianMat4 Ψ_chart (z_γ r)).mulVec (dz_γ r)) ρ := by
        filter_upwards [hI_open.mem_nhds hτ_I] with r hr; exact (congr_fun (hJ_dz_γ r hr) ρ).symm
      exact ((hddγ_el ρ).congr_of_eventuallyEq hev_d).unique
        ((haff_ode τ (hI_sub_τ₁ τ hτ_I)).2.2 ρ)
    have hel_zero : ∀ μ : Fin 4,
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y μ β) (z_γ τ) (dz_γ τ) * dz_γ τ β +
           g_pb (z_γ τ) μ β * ddz_γ τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 μ (fun y => g_pb y α β) (z_γ τ) * dz_γ τ α * dz_γ τ β) = 0 := by
      intro μ
      have huniq := (hdp_hd μ).unique (hel_pb μ)
      have hacc0 : ∀ ρ : Fin 4,
          ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_γ τ) ρ α * ddz_γ τ α) +
           (∑ α : Fin 4, ∑ β : Fin 4,
             pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_γ τ) * dz_γ τ α * dz_γ τ β)) +
          (∑ σ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (Ψ_chart (z_γ τ)) ρ σ ν *
              ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) σ *
              ((jacobianMat4 Ψ_chart (z_γ τ)).mulVec (dz_γ τ)) ν) = 0 := by
        intro ρ
        rw [hddγ_eq ρ, hJ_dz_γ τ hτ_I, hright (γ_aff τ) (hγ_Up_I τ hτ_I)]
        ring
      simp only [hacc0, mul_zero, Finset.sum_const_zero, add_zero] at huniq
      linarith only [huniq]
    refine ⟨hdp_hd 3, ?_, fun i => ?_⟩
    · rw [← hel3]; exact hel_zero 3
    · rw [← hel_h i, hel_zero (horizIdx4 i), hel_zero 3, mul_zero, sub_zero]
  -- 4. Reflected horizontal/momentum data `(x_r, v_r, ℓ_r)` and `Fin 3 → ℝ` smooth ODE for `(τ, ϕ_r, θ_r)`
  let x_r : ℝ → Vec2 := fun τ => ![z_γ (-τ) 0, z_γ (-τ) 1]
  let v_r : ℝ → Vec2 := fun τ => ![-dz_γ (-τ) 0, -dz_γ (-τ) 1]
  let ℓ_r : ℝ → ℝ := fun τ => ℓ_γ (-τ)
  let U3 : Set (Fin 3 → ℝ) := {y | |y 0| < τ₂' ∧ |y 1| < δ_ϕ}
  have hU3_open : IsOpen U3 :=
    (isOpen_lt (continuous_apply 0).abs continuous_const).inter
      (isOpen_lt (continuous_apply 1).abs continuous_const)
  have h0_U3 : (![0, 0, 0] : Fin 3 → ℝ) ∈ U3 := by
    show |(0 : ℝ)| < τ₂' ∧ |(0 : ℝ)| < δ_ϕ
    simpa using ⟨hτ₂'_pos, hδ_ϕ_pos⟩
  let z_ref : (Fin 3 → ℝ) → Vec4 := fun y => ![x_r (y 0) 0, x_r (y 0) 1, 0, y 1]
  have hz_ref_maps : MapsTo z_ref U3 U_z := by
    intro y hy
    have hneg_I : -(y 0) ∈ I_open := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hy.1
      exact ⟨by linarith, by linarith⟩
    have hz_neg := hz_γ_Uz (-(y 0)) hneg_I
    exact ⟨hz_neg.1, hz_neg.2.1, hy.2⟩
  have hneg_maps3 : MapsTo (fun y : Fin 3 → ℝ => -(y 0)) U3 I_open := by
    intro y hy
    obtain ⟨h1, h2⟩ := abs_lt.mp hy.1
    exact ⟨by linarith, by linarith⟩
  have hy0_neg_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => -(y 0)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.neg
  have hz_ref_cd : ContDiffOn ℝ (⊤ : ℕ∞) z_ref U3 := by
    refine contDiffOn_pi.mpr fun ν => ?_
    fin_cases ν
    · exact ((coordCLM4 0).contDiff.comp_contDiffOn hz_γ_cd).comp
        hy0_neg_cd.contDiffOn hneg_maps3
    · exact ((coordCLM4 1).contDiff.comp_contDiffOn hz_γ_cd).comp
        hy0_neg_cd.contDiffOn hneg_maps3
    · exact contDiffOn_const
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.contDiffOn
  have hℓ_γ_cd : ContDiffOn ℝ (⊤ : ℕ∞) ℓ_γ I_open :=
    ContDiffOn.sum fun β _ =>
      ((hg_pb_cd 3 β).comp hz_γ_cd hz_γ_Uz).mul (hdz_γ_cd β)
  let F3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y =>
    ![1,
      -x_r (y 0) 0 * ℓ_r (y 0) -
        flatOmegaPhi4 g_pb (z_ref y) 0 * v_r (y 0) 0 -
        flatOmegaPhi4 g_pb (z_ref y) 1 * v_r (y 0) 1,
      ℓ_r (y 0) -
        flatOmegaTheta4 g_pb (z_ref y) 0 * v_r (y 0) 0 -
        flatOmegaTheta4 g_pb (z_ref y) 1 * v_r (y 0) 1]
  have hF3_cd : ContDiffOn ℝ (⊤ : ℕ∞) F3 U3 := by
    have hx0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => x_r (y 0) 0) U3 :=
      ((coordCLM4 0).contDiff.comp_contDiffOn hz_γ_cd).comp hy0_neg_cd.contDiffOn hneg_maps3
    have hℓ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => ℓ_r (y 0)) U3 :=
      hℓ_γ_cd.comp hy0_neg_cd.contDiffOn hneg_maps3
    have hv0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => v_r (y 0) 0) U3 :=
      ((hdz_γ_cd 0).comp hy0_neg_cd.contDiffOn hneg_maps3).neg
    have hv1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => v_r (y 0) 1) U3 :=
      ((hdz_γ_cd 1).comp hy0_neg_cd.contDiffOn hneg_maps3).neg
    have hωθ_ref : ∀ i : Fin 2,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => flatOmegaTheta4 g_pb (z_ref y) i) U3 :=
      fun i => (hg_pb_cd 3 (horizIdx4 i)).comp hz_ref_cd hz_ref_maps
    have hωϕ_ref : ∀ i : Fin 2,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => flatOmegaPhi4 g_pb (z_ref y) i) U3 :=
      fun i => ((hg_pb_cd 2 (horizIdx4 i)).comp hz_ref_cd hz_ref_maps).sub
        (hx0_cd.mul (hωθ_ref i))
    refine contDiffOn_pi.mpr fun j => ?_
    fin_cases j
    · exact contDiffOn_const
    · exact ((hx0_cd.neg.mul hℓ_cd).sub ((hωϕ_ref 0).mul hv0_cd)).sub ((hωϕ_ref 1).mul hv1_cd)
    · exact (hℓ_cd.sub ((hωθ_ref 0).mul hv0_cd)).sub ((hωθ_ref 1).mul hv1_cd)
  obtain ⟨V3, F3_cut, Φ3_cut, hV3_open, hK3_V3, hV3_sub, _, hF3_eq, hΦ3_cd, hΦ3_0, _, hΦ3_ode⟩ :=
    exists_global_cutoff_ode_flow_fin hU3_open (isCompact_singleton (x := (![0, 0, 0] : Fin 3 → ℝ)))
      (singleton_subset_iff.mpr h0_U3) hF3_cd
  let y_sol : ℝ → Fin 3 → ℝ := fun τ => Φ3_cut τ ![0, 0, 0]
  have hy_sol_cd : ContDiff ℝ (⊤ : ℕ∞) y_sol :=
    hΦ3_cd.comp (contDiff_id.prodMk contDiff_const)
  have hy_sol_0 : y_sol 0 = ![0, 0, 0] := hΦ3_0 _
  have hpre_V3 : IsOpen {τ : ℝ | y_sol τ ∈ V3} := hV3_open.preimage hy_sol_cd.continuous
  have h0_pre_V3 : (0 : ℝ) ∈ {τ : ℝ | y_sol τ ∈ V3} := by
    show y_sol 0 ∈ V3; rw [hy_sol_0]; exact hK3_V3 (Set.mem_singleton _)
  obtain ⟨r_V3, hr_V3_pos, hball_V3⟩ := Metric.isOpen_iff.mp hpre_V3 0 h0_pre_V3
  let τ₃' : ℝ := min τ₂ r_V3
  have hτ₃'_pos : 0 < τ₃' := lt_min hτ₂_pos hr_V3_pos
  let τ₃ : ℝ := τ₃' / 2
  have hτ₃_pos : 0 < τ₃ := half_pos hτ₃'_pos
  have hτ₃_lt : τ₃ < τ₃' := half_lt_self hτ₃'_pos
  let J_open : Set ℝ := Set.Ioo (-τ₃') τ₃'
  have hJ_open : IsOpen J_open := isOpen_Ioo
  have hy_V3_J : ∀ τ ∈ J_open, y_sol τ ∈ V3 := by
    intro τ hτ
    apply hball_V3
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    have : τ₃' ≤ r_V3 := min_le_right _ _
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hneg_J_in_I : ∀ τ ∈ J_open, -τ ∈ I_open := by
    intro τ hτ
    have : τ₃' ≤ τ₂ := min_le_left _ _
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hy_sol_0_eq : ∀ τ ∈ J_open, y_sol τ 0 = τ := by
    have hdiff0 : ∀ r ∈ J_open, HasDerivAt (fun s => y_sol s 0 - s) 0 r := by
      intro r hr
      have hd1 := hΦ3_ode r ![0, 0, 0] 0
      change HasDerivAt (fun s => y_sol s 0) (F3_cut (y_sol r) 0) r at hd1
      rw [hF3_eq (y_sol r) (hy_V3_J r hr)] at hd1
      have hd1' : HasDerivAt (fun s => y_sol s 0) 1 r := hd1
      simpa only [sub_self] using hd1'.fun_sub (hasDerivAt_id' r)
    intro τ hτ
    have h0_J : (0 : ℝ) ∈ J_open := ⟨neg_lt_zero.mpr hτ₃'_pos, hτ₃'_pos⟩
    have hsub_J : Set.Icc (min 0 τ) (max 0 τ) ⊆ J_open := by
      intro r hr
      exact ⟨lt_of_lt_of_le (lt_min h0_J.1 hτ.1) hr.1,
        lt_of_le_of_lt hr.2 (max_lt h0_J.2 hτ.2)⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => y_sol s 0 - s) (f' := fun _ => (0 : ℝ)) (C := 0)
      (fun r hr => (hdiff0 r (hsub_J hr)).hasDerivWithinAt)
      (fun _ _ => by simp)
      (convex_Icc (min 0 τ) (max 0 τ))
      ⟨min_le_right 0 τ, le_max_right 0 τ⟩
      ⟨min_le_left 0 τ, le_max_left 0 τ⟩
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff] at hmvt
    have h0v : y_sol 0 0 - 0 = 0 := by rw [hy_sol_0]; simp
    linarith [hmvt, h0v]
  -- 5. Assemble reflected curve `z_r` on `J_open` and verify `EL_μ = 0` on `[0, τ₃]`
  let ϕ_r : ℝ → ℝ := fun τ => y_sol τ 1
  let θ_r : ℝ → ℝ := fun τ => y_sol τ 2
  let z_r : ℝ → Vec4 := fun τ => ![x_r τ 0, x_r τ 1, θ_r τ, ϕ_r τ]
  let dz_r : ℝ → Vec4 := fun τ => ![v_r τ 0, v_r τ 1, F3 (y_sol τ) 2, F3 (y_sol τ) 1]
  let ddz_r : ℝ → Vec4 := fun τ α => deriv (fun r => dz_r r α) τ
  have hz_r_Uz : ∀ τ ∈ J_open, z_r τ ∈ U_z := by
    intro τ hτ
    have hyU3 : y_sol τ ∈ U3 := hV3_sub (hy_V3_J τ hτ)
    have hz_neg := hz_γ_Uz (-τ) (hneg_J_in_I τ hτ)
    exact ⟨hz_neg.1, hz_neg.2.1, hyU3.2⟩
  have hg_zr_eq : ∀ τ ∈ J_open, g_pb (z_r τ) = g_pb (z_ref (y_sol τ)) := by
    intro τ hτ
    have h1 := hg_theta_indep (z_r τ) (hz_r_Uz τ hτ) (θ_r τ)
    have hzr_eta : (![z_r τ 0, z_r τ 1, θ_r τ, z_r τ 3] : Vec4) = z_r τ := by
      ext ν; fin_cases ν <;> rfl
    have hzref_eta : (![z_r τ 0, z_r τ 1, 0, z_r τ 3] : Vec4) = z_ref (y_sol τ) := by
      ext ν; fin_cases ν <;> simp [z_r, z_ref, ϕ_r, hy_sol_0_eq τ hτ]
    rw [hzr_eta, hzref_eta] at h1
    exact h1
  have hz_r_hd : ∀ τ ∈ J_open, ∀ α : Fin 4,
      HasDerivAt (fun r => z_r r α) (dz_r τ α) τ := by
    intro τ hτ α
    fin_cases α
    · exact ((hz_γ_hd (-τ) (hneg_J_in_I τ hτ) 0).comp τ (hasDerivAt_neg τ)).congr_deriv
        (by dsimp [dz_r, v_r]; ring)
    · exact ((hz_γ_hd (-τ) (hneg_J_in_I τ hτ) 1).comp τ (hasDerivAt_neg τ)).congr_deriv
        (by dsimp [dz_r, v_r]; ring)
    · have hd := hΦ3_ode τ ![0, 0, 0] 2
      change HasDerivAt θ_r (F3_cut (y_sol τ) 2) τ at hd
      rw [hF3_eq (y_sol τ) (hy_V3_J τ hτ)] at hd
      exact hd
    · have hd := hΦ3_ode τ ![0, 0, 0] 1
      change HasDerivAt ϕ_r (F3_cut (y_sol τ) 1) τ at hd
      rw [hF3_eq (y_sol τ) (hy_V3_J τ hτ)] at hd
      exact hd
  have hdz_r_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => dz_r τ α) J_open := by
    have hF3_y_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => F3 (y_sol τ)) J_open :=
      hF3_cd.comp hy_sol_cd.contDiffOn fun τ hτ => hV3_sub (hy_V3_J τ hτ)
    intro α; fin_cases α
    · exact ((hdz_γ_cd 0).comp contDiff_neg.contDiffOn hneg_J_in_I).neg
    · exact ((hdz_γ_cd 1).comp contDiff_neg.contDiffOn hneg_J_in_I).neg
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.comp_contDiffOn
        hF3_y_cd
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).contDiff.comp_contDiffOn
        hF3_y_cd
  have hdz_r_hd : ∀ τ ∈ J_open, ∀ α : Fin 4,
      HasDerivAt (fun r => dz_r r α) (ddz_r τ α) τ := fun τ hτ α =>
    (((hdz_r_cd α).contDiffAt (hJ_open.mem_nhds hτ)).of_le
      (by simp)).differentiableAt one_ne_zero |>.hasDerivAt
  have hddz_r_horiz : ∀ τ ∈ J_open, ∀ i : Fin 2,
      ddz_r τ (horizIdx4 i) = ddz_γ (-τ) (horizIdx4 i) := by
    intro τ hτ i
    have hd1 := hdz_r_hd τ hτ (horizIdx4 i)
    have hd2 : HasDerivAt (fun r => dz_r r (horizIdx4 i)) (ddz_γ (-τ) (horizIdx4 i)) τ := by
      fin_cases i
      · dsimp [horizIdx4]
        exact (((hdz_γ_hd (-τ) (hneg_J_in_I τ hτ) 0).comp τ (hasDerivAt_neg τ)).neg).congr_deriv
          (by ring)
      · dsimp [horizIdx4]
        exact (((hdz_γ_hd (-τ) (hneg_J_in_I τ hτ) 1).comp τ (hasDerivAt_neg τ)).neg).congr_deriv
          (by ring)
    exact hd1.unique hd2
  have hp3_r_J : ∀ τ ∈ J_open, (∑ β : Fin 4, g_pb (z_r τ) 3 β * dz_r τ β) = ℓ_r τ := by
    intro τ hτ
    obtain ⟨_, _, h32, h33⟩ := hfiber_g (z_r τ) (hz_r_Uz τ hτ)
    have hg_eq := hg_zr_eq τ hτ
    have hy0 := hy_sol_0_eq τ hτ
    have hθ0 : g_pb (z_r τ) 3 0 = flatOmegaTheta4 g_pb (z_ref (y_sol τ)) 0 :=
      congr_fun (congr_fun hg_eq 3) 0
    have hθ1 : g_pb (z_r τ) 3 1 = flatOmegaTheta4 g_pb (z_ref (y_sol τ)) 1 :=
      congr_fun (congr_fun hg_eq 3) 1
    simp only [Fin.sum_univ_four, h32, h33, hθ0, hθ1, one_mul]
    dsimp [dz_r, F3]
    rw [hy0]; ring
  have hp2_r_J : ∀ τ ∈ J_open, (∑ β : Fin 4, g_pb (z_r τ) 2 β * dz_r τ β) = 0 := by
    intro τ hτ
    obtain ⟨h22, h23, h32, h33⟩ := hfiber_g (z_r τ) (hz_r_Uz τ hτ)
    have hg_eq := hg_zr_eq τ hτ
    have hy0 := hy_sol_0_eq τ hτ
    have hp3 := hp3_r_J τ hτ
    have hdecomp : (∑ β : Fin 4, g_pb (z_r τ) 2 β * dz_r τ β) =
        z_r τ 0 * (∑ β : Fin 4, g_pb (z_r τ) 3 β * dz_r τ β) +
        (flatOmegaPhi4 g_pb (z_r τ) 0 * dz_r τ 0 +
         flatOmegaPhi4 g_pb (z_r τ) 1 * dz_r τ 1 + dz_r τ 3) := by
      dsimp [flatOmegaPhi4]
      simp only [Fin.sum_univ_four, h22, h23, h32, h33]
      ring
    rw [hdecomp, hp3]
    have hz0_ref : z_r τ 0 = z_ref (y_sol τ) 0 := by simp [z_r, z_ref, hy0]
    have hϕ0 : flatOmegaPhi4 g_pb (z_r τ) 0 = flatOmegaPhi4 g_pb (z_ref (y_sol τ)) 0 := by
      dsimp [flatOmegaPhi4]
      rw [congr_fun (congr_fun hg_eq 2) 0, congr_fun (congr_fun hg_eq 3) 0, hz0_ref]
    have hϕ1 : flatOmegaPhi4 g_pb (z_r τ) 1 = flatOmegaPhi4 g_pb (z_ref (y_sol τ)) 1 := by
      dsimp [flatOmegaPhi4]
      rw [congr_fun (congr_fun hg_eq 2) 1, congr_fun (congr_fun hg_eq 3) 1, hz0_ref]
    dsimp [dz_r]
    rw [hϕ0, hϕ1]
    dsimp [F3, z_r]
    rw [hy0]; ring
  -- Verify `γ_r := Ψ_chart ∘ z_r` satisfies the affine geodesic ODE on `[0, τ₃]` with `(p₀, v_ext s₀)`
  let γ_r : ℝ → Vec4 := fun τ => Ψ_chart (z_r τ)
  let X_r : ℝ → Vec4 := fun τ => (jacobianMat4 Ψ_chart (z_r τ)).mulVec (dz_r τ)
  have hz_r_0 : z_r 0 = 0 := by
    ext ν; fin_cases ν <;> simp [z_r, x_r, hz_γ_0, θ_r, ϕ_r, hy_sol_0]
  have hdz_r_0 : dz_r 0 = dz_γ 0 := by
    have h0_Uz : (0 : Vec4) ∈ U_z := by simp [U_z, flatChartBox4, hδ_x_pos, hδ_ϕ_pos]
    obtain ⟨_, _, h32, h33⟩ := hfiber_g 0 h0_Uz
    have hℓ0 : ℓ_r 0 = lam₀ := by
      dsimp [ℓ_r, ℓ_γ]
      rw [neg_zero, hz_γ_0, hdz_γ_0]
      simp only [Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, h32, h33]
      ring
    ext ν; fin_cases ν
    · simp [dz_r, v_r, hdz_γ_0, basisVec4_apply]
    · simp [dz_r, v_r, hdz_γ_0, basisVec4_apply]
    · simp [dz_r, F3, hy_sol_0, v_r, hdz_γ_0, hℓ0, basisVec4_apply]
    · simp [dz_r, F3, hy_sol_0, x_r, hz_γ_0, v_r, hdz_γ_0, basisVec4_apply]
  have hγ_r_0 : γ_r 0 = γ_ext s₀ := by dsimp [γ_r]; rw [hz_r_0, hΨ_0]
  have hX_r_0 : X_r 0 = v_ext s₀ := by
    have h0_I : (0 : ℝ) ∈ I_open := ⟨neg_lt_zero.mpr hτ₂'_pos, hτ₂'_pos⟩
    dsimp [X_r]; rw [hz_r_0, hdz_r_0, ← hz_γ_0, hJ_dz_γ 0 h0_I, hX_aff_0]
  have hγ_r_ode : ∀ τ ∈ Set.Icc 0 τ₃,
      γ_r τ ∈ stationaryCylinder4 S.Ω₃ ∧
      (∀ μ : Fin 4, HasDerivAt (fun r => γ_r r μ) (X_r τ μ) τ) ∧
      (∀ σ : Fin 4, HasDerivAt (fun r => X_r r σ)
        (-∑ μ : Fin 4, ∑ ν : Fin 4,
          christoffel4 S.g (γ_r τ) σ μ ν * X_r τ μ * X_r τ ν) τ) := by
    intro τ hτ
    have hτ_J : τ ∈ J_open := ⟨by linarith [hτ.1], lt_of_le_of_lt hτ.2 hτ₃_lt⟩
    have hneg_Icc : -τ ∈ Set.Icc (-τ₂) 0 := by
      have : τ₃' ≤ τ₂ := min_le_left _ _
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hz_ev : ∀ᶠ r in 𝓝 τ, z_r r ∈ U_z := by
      filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hz_r_Uz r hr
    have hp2_ev : (fun r => ∑ β : Fin 4, g_pb (z_r r) 2 β * dz_r r β) =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hp2_r_J r hr
    have hx_cl : (![z_r τ 0, z_r τ 1] : Vec2) ∈ closure O := hneg_clO (-τ) hneg_Icc
    obtain ⟨hσ_c, hpσ_c, hp3_c, hcurv_c⟩ :=
      hclosure_id (z_r τ) (hz_r_Uz τ hτ_J) hx_cl
    obtain ⟨hdp_hd, hel2, hel3, hel_h⟩ :=
      flat_fiber_reduced_el_identities4 hUz_open hπ00_maps hg_pb_cd
        (fun y hy => (hdet_symm_neg y hy).2.1) hfiber_g hp2_g_pb α_fn
        hz_ev (hz_r_hd τ hτ_J) (hdz_r_hd τ hτ_J) hp2_ev hσ_c hpσ_c hp3_c hcurv_c
    dsimp at hdp_hd hel2 hel3 hel_h
    obtain ⟨hd_ℓ_neg, hel3_neg, hel_h_neg⟩ := hγ_red_eq (-τ) hneg_Icc
    -- Coefficient agreement between `z_r τ` and `z_γ (-τ)` (depends only on `(z 0, z 1)`)
    have hα_eq : α_fn (z_r τ) = α_fn (z_γ (-τ)) := rfl
    have hpσ₀_eq : ∀ (k i j : Fin 2),
        pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_r τ) =
        pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ (-τ)) := by
      intro k i j
      have hfn : (fun s : ℝ => σ₀ (z_r τ + s • basisVec4 (horizIdx4 k)) i j) =
          fun s : ℝ => σ₀ (z_γ (-τ) + s • basisVec4 (horizIdx4 k)) i j := by
        ext s; dsimp [σ₀, z_r, x_r]
      have hd_zr : DifferentiableAt ℝ (fun w => σ₀ w i j) (z_r τ) := by
        have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_r τ) := by
          rw [differentiableAt_pi]; intro ν; fin_cases ν
          · exact differentiableAt_coord4 0 _
          · exact differentiableAt_coord4 1 _
          · exact differentiableAt_const 0
          · exact differentiableAt_const 0
        have hz00 : (![z_r τ 0, z_r τ 1, 0, 0] : Vec4) ∈ U_z :=
          ⟨(hz_r_Uz τ hτ_J).1, (hz_r_Uz τ hτ_J).2.1, by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
        have hσ_cd_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatSigmaMat2 g_pb y i j) U_z := by
          show ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
              y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
              flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
              flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) U_z
          have hy0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) U_z := (coordCLM4 0).contDiff.contDiffOn
          have hθ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaTheta4 g_pb y m) U_z :=
            fun m => hg_pb_cd 3 (horizIdx4 m)
          have hϕ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaPhi4 g_pb y m) U_z :=
            fun m => (hg_pb_cd 2 (horizIdx4 m)).sub (hy0.mul (hθ m))
          exact (((hg_pb_cd _ _).sub ((hy0.mul (hθ i)).mul (hθ j))).sub
            ((hθ i).mul (hϕ j))).sub ((hϕ i).mul (hθ j))
        exact (((hσ_cd_ij.contDiffAt (hUz_open.mem_nhds hz00)).of_le (by simp)).differentiableAt
          one_ne_zero).comp (z_r τ) hπ_d
      have hd_zγ : DifferentiableAt ℝ (fun w => σ₀ w i j) (z_γ (-τ)) := by
        have hπ_d : DifferentiableAt ℝ (fun w : Vec4 => (![w 0, w 1, 0, 0] : Vec4)) (z_γ (-τ)) := by
          rw [differentiableAt_pi]; intro ν; fin_cases ν
          · exact differentiableAt_coord4 0 _
          · exact differentiableAt_coord4 1 _
          · exact differentiableAt_const 0
          · exact differentiableAt_const 0
        have hz00 : (![z_γ (-τ) 0, z_γ (-τ) 1, 0, 0] : Vec4) ∈ U_z :=
          ⟨(hz_γ_Uz (-τ) (hneg_J_in_I τ hτ_J)).1, (hz_γ_Uz (-τ) (hneg_J_in_I τ hτ_J)).2.1,
            by show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos⟩
        have hσ_cd_ij : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatSigmaMat2 g_pb y i j) U_z := by
          show ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => g_pb y (horizIdx4 i) (horizIdx4 j) -
              y 0 * flatOmegaTheta4 g_pb y i * flatOmegaTheta4 g_pb y j -
              flatOmegaTheta4 g_pb y i * flatOmegaPhi4 g_pb y j -
              flatOmegaPhi4 g_pb y i * flatOmegaTheta4 g_pb y j) U_z
          have hy0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Vec4 => y 0) U_z := (coordCLM4 0).contDiff.contDiffOn
          have hθ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaTheta4 g_pb y m) U_z :=
            fun m => hg_pb_cd 3 (horizIdx4 m)
          have hϕ : ∀ m : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => flatOmegaPhi4 g_pb y m) U_z :=
            fun m => (hg_pb_cd 2 (horizIdx4 m)).sub (hy0.mul (hθ m))
          exact (((hg_pb_cd _ _).sub ((hy0.mul (hθ i)).mul (hθ j))).sub
            ((hθ i).mul (hϕ j))).sub ((hϕ i).mul (hθ j))
        exact (((hσ_cd_ij.contDiffAt (hUz_open.mem_nhds hz00)).of_le (by simp)).differentiableAt
          one_ne_zero).comp (z_γ (-τ)) hπ_d
      have hsh1 : HasDerivAt (fun s : ℝ => σ₀ (z_γ (-τ) + s • basisVec4 (horizIdx4 k)) i j)
          (pderiv4 (horizIdx4 k) (fun w => σ₀ w i j) (z_γ (-τ))) 0 := by
        have hat : HasFDerivAt (fun w => σ₀ w i j) (fderiv ℝ (fun w => σ₀ w i j) (z_γ (-τ)))
            (z_γ (-τ) + (0 : ℝ) • basisVec4 (horizIdx4 k)) := by
          rw [zero_smul, add_zero]; exact hd_zγ.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (z_γ (-τ)) (horizIdx4 k) 0)
      rw [← hfn] at hsh1
      exact pderiv4_eq_of_hasDerivAt hd_zr hsh1
    -- Parity: `el_3 = 0` and `el_i = 0` for `z_r` at `τ`
    have hdp3_r :
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y 3 β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) 3 β * ddz_r τ β)) = -dp3_γ (-τ) := by
      have hev_p3 : (fun r => ∑ β : Fin 4, g_pb (z_r r) 3 β * dz_r r β) =ᶠ[𝓝 τ] ℓ_r := by
        filter_upwards [hJ_open.mem_nhds hτ_J] with r hr; exact hp3_r_J r hr
      have hd_ℓr : HasDerivAt ℓ_r (-dp3_γ (-τ)) τ :=
        (hd_ℓ_neg.comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
      exact (hdp_hd 3).unique (hd_ℓr.congr_of_eventuallyEq hev_p3)
    have hel3_r :
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y 3 β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) 3 β * ddz_r τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 3 (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
      rw [hel3, hdp3_r, hp3_r_J τ hτ_J, hα_eq]
      dsimp [dz_r, v_r, ℓ_r]
      linear_combination -hel3_neg
    have hel_i_r : ∀ i : Fin 2,
        (∑ β : Fin 4,
          (dirDeriv4 (fun y => g_pb y (horizIdx4 i) β) (z_r τ) (dz_r τ) * dz_r τ β +
           g_pb (z_r τ) (horizIdx4 i) β * ddz_r τ β)) -
        (1 / 2 : ℝ) *
          (∑ α : Fin 4, ∑ β : Fin 4,
            pderiv4 (horizIdx4 i) (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
      intro i
      have hi := hel_h i
      rw [hel3_r, mul_zero, sub_zero] at hi
      rw [hi, hp3_r_J τ hτ_J, hα_eq]
      have hpσ₀_eq' : ∀ (k a b : Fin 2),
          pderiv4 (horizIdx4 k) (fun w => flatSigmaMat2 g_pb ![w 0, w 1, 0, 0] a b) (z_r τ) =
          pderiv4 (horizIdx4 k) (fun w => σ₀ w a b) (z_γ (-τ)) := hpσ₀_eq
      have hσ₀_val : ∀ a b : Fin 2,
          flatSigmaMat2 g_pb ![z_r τ 0, z_r τ 1, 0, 0] a b = σ₀ (z_γ (-τ)) a b :=
        fun _ _ => rfl
      simp only [Fin.sum_univ_two, hddz_r_horiz τ hτ_J, hpσ₀_eq', hσ₀_val]
      have hneg_i := hel_h_neg i
      simp only [Fin.sum_univ_two] at hneg_i
      dsimp [z_r, x_r, dz_r, v_r, ℓ_r, horizIdx4] at hneg_i ⊢
      linear_combination hneg_i
    -- Invert `Jᵀ * g` in `euler_lagrange_pullback_at4`
    obtain ⟨hdγ_r, hddγ_r, hel_pb_r⟩ :=
      euler_lagrange_pullback_at4 S hUz_open hΨ_cd hmaps_Ω
        (hz_r_Uz τ hτ_J) (hz_r_hd τ hτ_J) (hdz_r_hd τ hτ_J)
    have hp_Ω : γ_r τ ∈ stationaryCylinder4 S.Ω₃ := hmaps_Ω (hz_r_Uz τ hτ_J)
    have hacc_zero :
        (fun ρ : Fin 4 =>
          ((∑ α : Fin 4, jacobianMat4 Ψ_chart (z_r τ) ρ α * ddz_r τ α) +
           (∑ α : Fin 4, ∑ β : Fin 4,
             pderiv4 β (pderiv4 α (fun y => Ψ_chart y ρ)) (z_r τ) * dz_r τ α * dz_r τ β)) +
          (∑ σ : Fin 4, ∑ ν : Fin 4,
            christoffel4 S.g (γ_r τ) ρ σ ν * X_r τ σ * X_r τ ν)) = 0 := by
      refine vanishing_acc_of_el_zero4 (hdet_symm_neg (z_r τ) (hz_r_Uz τ hτ_J)).1
        (S.vacuum.lorentzian (γ_r τ) hp_Ω).det_neg fun μ => ?_
      have huniq := (hdp_hd μ).unique (hel_pb_r μ)
      have hel_μ :
          (∑ β : Fin 4,
            (dirDeriv4 (fun y => g_pb y μ β) (z_r τ) (dz_r τ) * dz_r τ β +
             g_pb (z_r τ) μ β * ddz_r τ β)) -
          (1 / 2 : ℝ) *
            (∑ α : Fin 4, ∑ β : Fin 4,
              pderiv4 μ (fun y => g_pb y α β) (z_r τ) * dz_r τ α * dz_r τ β) = 0 := by
        fin_cases μ
        · exact hel_i_r 0
        · exact hel_i_r 1
        · exact hel2
        · exact hel3_r
      linarith only [huniq, hel_μ]
    refine ⟨hp_Ω, hdγ_r, fun σ => ?_⟩
    have hσ0 := congr_fun hacc_zero σ
    dsimp at hσ0
    exact (hddγ_r σ).congr_deriv (by linarith only [hσ0])
  -- 6. ODE uniqueness on `[0, τ₃]` gives `γ_aff τ = γ_r τ`, mapping `(s₀, s₀ + δ_ext)` into `frontier H`
  have hτ₃_le_τ₁ : τ₃ ≤ τ₁ :=
    le_trans (le_of_lt hτ₃_lt)
      (le_trans (min_le_left _ _)
        (le_trans (le_of_lt hτ₂_lt) (le_trans (min_le_left _ _) (min_le_left _ _))))
  have hγ_aff_eq_r : ∀ τ ∈ Set.Icc 0 τ₃, γ_aff τ = γ_r τ :=
    haff_uniq (le_of_lt hτ₃_pos) hτ₃_le_τ₁ γ_r X_r
      (fun τ hτ => (hγ_r_ode τ hτ).1)
      (fun τ hτ => (hγ_r_ode τ hτ).2.1)
      (fun τ hτ => (hγ_r_ode τ hτ).2.2)
      hγ_r_0 hX_r_0
  -- Choose `δ_ext ∈ (0, δ_out)` so `τ_of_s s < τ₃` on `(s₀, s₀ + δ_ext)`
  obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ :=
    Metric.continuousAt_iff.mp (hτ_cd.continuous.continuousAt (x := s₀)) τ₃ hτ₃_pos
  let δ_ext : ℝ := min δ_out (δ_c / 2)
  have hδ_ext_pos : 0 < δ_ext := lt_min hδ_out_Ioo.1 (half_pos hδ_c_pos)
  have hδ_ext_lt_ε : δ_ext < ε :=
    lt_of_le_of_lt (min_le_left _ _) (lt_trans hδ_out_Ioo.2 hδ₁_lt_ε)
  refine ⟨δ_ext, ⟨hδ_ext_pos, hδ_ext_lt_ε⟩, fun s hs => ?_⟩
  rcases lt_trichotomy s s₀ with hlt | rfl | hgt
  · exact h_before s ⟨hs.1, hlt⟩
  · exact hs₀_fr
  · have hs_out : s ∈ Set.Ioo s₀ (s₀ + δ_out) := by
      have : δ_ext ≤ δ_out := min_le_left _ _
      exact ⟨hgt, by linarith [hs.2]⟩
    have hτ_pos : 0 < τ_of_s s := (hτ_out s hs_out).1
    have hs_dist : dist s s₀ < δ_c := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      have : δ_ext ≤ δ_c / 2 := min_le_right _ _
      linarith [hs.2]
    have hτ_lt_τ₃ : τ_of_s s < τ₃ := by
      have hd := hδ_c hs_dist
      rw [hτ_s₀, Real.dist_eq, sub_zero, abs_of_pos hτ_pos] at hd
      exact hd
    let τ : ℝ := τ_of_s s
    have hτ_Icc : τ ∈ Set.Icc 0 τ₃ := ⟨le_of_lt hτ_pos, le_of_lt hτ_lt_τ₃⟩
    have hτ_J : τ ∈ J_open := ⟨by linarith, lt_trans hτ_lt_τ₃ hτ₃_lt⟩
    have hneg_Icc : -τ ∈ Set.Icc (-τ₂) 0 := by
      have : τ₃' ≤ τ₂ := min_le_left _ _
      exact ⟨by linarith [le_of_lt hτ_lt_τ₃, le_of_lt hτ₃_lt], by linarith⟩
    obtain ⟨hz0_pos, hx_fr⟩ := hneg_fr_pos (-τ) hneg_Icc (neg_lt_zero.mpr hτ_pos)
    have hs_δ₁ : s ∈ Set.Icc (s₀ - δ₁) (s₀ + δ₁) :=
      ⟨by linarith [hδ₁_pos], le_of_lt (by linarith [hs_out.2, hδ_out_Ioo.2])⟩
    have hγ_s_eq : γ_ext s = Ψ_chart (z_r τ) :=
      (hreparam s hs_δ₁).1.trans (hγ_aff_eq_r τ hτ_Icc)
    rw [hγ_s_eq]
    exact (hfrontier_iff (z_r τ) (hz_r_Uz τ hτ_J) hz0_pos).mpr hx_fr

/-! ### 2. Global reach across the open ergoregion `H ∩ {g(T, T) > 0} = ∅` (Radu Theorem 1.2) -/

/-- **Radu Theorem 1.2** (`arXiv:2609.23872v3`, Subsection 5.1, eqs. `(5.24)–(5.28)`):
for any Zorn-maximal rotational extension `(H, Z, Φ) ∈ ℱ` (`0 < ε₀`), `H` is disjoint from the
spatial open ergoregion `S.openErgoregion3`, so `extDomain3 S P H = P.C_plus ∪ S.openErgoregion3`. -/
private theorem maximal_ext_disjoint_openErgoregion3
    {S : RotatingDegenerateVacuumExterior4} {P : DegenerateCollarConvexityPackage4 S}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {H : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hfam : IsMaximalFamilyExt4 S P ε₀ H Z Φ)
    (hmax : ∀ {H' : Set Vec3} {Z' : VecField4} {Φ' : ℝ → Vec4 → Vec4},
      IsMaximalFamilyExt4 S P ε₀ H' Z' Φ' →
      H' ⊆ H →
      (∀ x ∈ stationaryCylinder4 (extDomain3 S P H), Z' x = Z x) →
      H' = H) :
    H ∩ S.openErgoregion3 = ∅ ∧
    extDomain3 S P H = P.C_plus ∪ S.openErgoregion3 := by
  have hH_closed : IsClosed H := hfam.H_compact.isClosed
  have hdisj : H ∩ S.openErgoregion3 = ∅ := by
    by_contra hne
    obtain ⟨q_h, hqh_H, hqh_erg⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hqh_H0 : q_h ∈ collarH0 S P := hfam.H_sub_H0 hqh_H
    have hqh_D0 : q_h ∈ collarD0 S P := collarH0_subset_collarD0 S P hqh_H0
    -- 1. First entry `q₀ ∈ frontier H ∩ S.openErgoregion3` along a path from `C_+` to `q_h`
    obtain ⟨hD_pc, q_c, ⟨hqc_D, hqc_erg⟩, hqc_Cp⟩ := P.component_meets_C_plus q_h hqh_D0
    have hqh_in : q_h ∈ connectedComponentIn (collarD0 S P) q_h ∩ S.openErgoregion3 :=
      ⟨mem_connectedComponentIn hqh_D0, hqh_erg⟩
    obtain ⟨γ_p, hγ_p_in⟩ := hD_pc.joinedIn q_c ⟨hqc_D, hqc_erg⟩ q_h hqh_in
    have hqc_not_H : q_c ∉ H := fun hH => (hfam.H_sub_H0 hH).2 hqc_Cp
    let c_fn : ℝ → Vec3 := fun t => γ_p (Set.projIcc (0 : ℝ) 1 zero_le_one t)
    have hc_cont : Continuous c_fn :=
      γ_p.continuous.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))
    have hc_0 : c_fn 0 = q_c := by
      dsimp [c_fn]
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
      rw [this]; exact γ_p.source
    have hc_1 : c_fn 1 = q_h := by
      dsimp [c_fn]
      have : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
      rw [this]; exact γ_p.target
    have hc_erg : ∀ t ∈ Set.Icc (0 : ℝ) 1, c_fn t ∈ S.openErgoregion3 := by
      intro t ht
      exact (hγ_p_in (Set.projIcc (0 : ℝ) 1 zero_le_one t)).2
    let S_hit : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ c_fn ⁻¹' H
    have hS_closed : IsClosed S_hit := isClosed_Icc.inter (hH_closed.preimage hc_cont)
    have hS_ne : S_hit.Nonempty :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by show c_fn 1 ∈ H; rw [hc_1]; exact hqh_H⟩
    have hS_bdd : BddBelow S_hit := ⟨0, fun _ ht => ht.1.1⟩
    let t_star : ℝ := sInf S_hit
    have ht_mem : t_star ∈ S_hit := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_pos : 0 < t_star := by
      refine lt_of_le_of_ne ht_mem.1.1 ?_
      intro h0
      have hmem0 : (0 : ℝ) ∈ S_hit := h0 ▸ ht_mem
      have : q_c ∈ H := hc_0 ▸ hmem0.2
      exact hqc_not_H this
    let q₀ : Vec3 := c_fn t_star
    have hq₀_H : q₀ ∈ H := ht_mem.2
    have hq₀_erg : q₀ ∈ S.openErgoregion3 := hc_erg t_star ht_mem.1
    have hq₀_fr : q₀ ∈ frontier H := by
      refine ⟨subset_closure hq₀_H, fun hint => ?_⟩
      have hpre_open : IsOpen (c_fn ⁻¹' interior H) := isOpen_interior.preimage hc_cont
      obtain ⟨r_t, hr_t_pos, hball_t⟩ := Metric.isOpen_iff.mp hpre_open t_star hint
      let t' : ℝ := t_star - min (t_star / 2) (r_t / 2)
      have ht'_lt : t' < t_star := by
        dsimp [t']; linarith [lt_min (half_pos ht_pos) (half_pos hr_t_pos)]
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨?_, le_trans (le_of_lt ht'_lt) ht_mem.1.2⟩
        have : min (t_star / 2) (r_t / 2) ≤ t_star / 2 := min_le_left _ _
        dsimp [t']; linarith
      have ht'_ball : t' ∈ Metric.ball t_star r_t := by
        rw [Metric.mem_ball, Real.dist_eq]
        have h1 : min (t_star / 2) (r_t / 2) ≤ r_t / 2 := min_le_right _ _
        have h2 : 0 < min (t_star / 2) (r_t / 2) := lt_min (half_pos ht_pos) (half_pos hr_t_pos)
        dsimp [t']
        rw [abs_of_neg (by linarith)]
        linarith
      have ht'_in_H : c_fn t' ∈ H := interior_subset (hball_t ht'_ball)
      have ht'_S : t' ∈ S_hit := ⟨ht'_Icc, ht'_in_H⟩
      exact not_le_of_gt ht'_lt (csInf_le hS_bdd ht'_S)
    -- 2. Initiate a boundary `T`-orthogonal null geodesic at `q₀` and wrap `euclidGeodVec8 S.g`
    --    in a global `C^∞` cutoff flow around a compact phase-space box `K8` over `H_0`
    obtain ⟨h_init, h_cont⟩ :=
      maximal_ext_boundary_null_geodesic_initiation_and_continuation4 hε₀ hfam hmax
    obtain ⟨η₄, γ₀, v₀, hη₄_pos, hgeo₀, hγ₀_0, hγ₀_fr⟩ := h_init q₀ ⟨hq₀_fr, hq₀_erg⟩
    obtain ⟨C_H0, hC_H0_pos, hH0_len_bd⟩ :=
      euclidUnitTOrthNullGeod_length_bound_of_compact S P.H0_compact (fun _ hq => hq.1.1)
    let L_box : ℝ := C_H0 + 2
    let U8 : Set (Fin 8 → ℝ) := {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Q}
    have hU8_open : IsOpen U8 :=
      (isOpen_stationaryCylinder4 S.isOpen_Q).preimage contDiff_unpackX44.continuous
    have hU8_sub_Ω : U8 ⊆ {z : Fin 8 → ℝ | unpackX44 z ∈ stationaryCylinder4 S.Ω₃} :=
      fun _ hz => S.Q_sub_Ω₃ hz
    let BoxParam : Set (ℝ × Vec3 × Vec4) :=
      Set.Icc (-L_box) L_box ×ˢ
      (collarH0 S P ×ˢ Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-2 : ℝ) 2)
    have hBox_cpt : IsCompact BoxParam :=
      isCompact_Icc.prod (P.H0_compact.prod (isCompact_univ_pi fun _ => isCompact_Icc))
    let packMap : ℝ × Vec3 × Vec4 → (Fin 8 → ℝ) :=
      fun p => pack44 (spacetimePoint4 p.1 p.2.1) p.2.2
    have hpackMap_cont : Continuous packMap := by
      refine continuous_pi fun k => ?_
      dsimp [packMap, pack44]
      split_ifs with hk
      · let μ : Fin 4 := ⟨k.1, hk⟩
        have hsp_c : Continuous (fun p : ℝ × Vec3 × Vec4 => spacetimePoint4 p.1 p.2.1) :=
          continuous_spacetimePoint4.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        exact (continuous_apply μ).comp hsp_c
      · let ν : Fin 4 := ⟨k.1 - 4, by omega⟩
        exact (continuous_apply ν).comp (continuous_snd.comp continuous_snd)
    let K8 : Set (Fin 8 → ℝ) := packMap '' BoxParam
    have hK8_cpt : IsCompact K8 := hBox_cpt.image hpackMap_cont
    have hK8_sub_U8 : K8 ⊆ U8 := by
      rintro _ ⟨⟨t, q, v⟩, ⟨_, hq_H0, _⟩, rfl⟩
      show unpackX44 (pack44 (spacetimePoint4 t q) v) ∈ stationaryCylinder4 S.Q
      rw [unpackX44_pack44]
      exact (mem_stationaryCylinder4_spacetimePoint4 S.Q t q).mpr hq_H0.1.1
    obtain ⟨V8, F8_cut, Φ8_cut, hV8_open, hK8_V8, hV8_U8, _, hF8_eq, hΦ8_cd, hΦ8_0, _, hΦ8_ode⟩ :=
      exists_global_cutoff_ode_flow_fin hU8_open hK8_cpt hK8_sub_U8
        ((contDiffOn_euclidGeodVec8 S).mono hU8_sub_Ω)
    let z₀ : Fin 8 → ℝ := pack44 (γ₀ 0) (v₀ 0)
    let z_g : ℝ → (Fin 8 → ℝ) := fun s => Φ8_cut s z₀
    let γ_g : ℝ → Vec4 := fun s => unpackX44 (z_g s)
    let v_g : ℝ → Vec4 := fun s => unpackV44 (z_g s)
    have hz_g_cd : ContDiff ℝ (⊤ : ℕ∞) z_g :=
      hΦ8_cd.comp (contDiff_id.prodMk contDiff_const)
    have hγ_g_cont : Continuous γ_g := contDiff_unpackX44.continuous.comp hz_g_cd.continuous
    have hv_g_cont : Continuous v_g := contDiff_unpackV44.continuous.comp hz_g_cd.continuous
    have h0_Icc4 : (0 : ℝ) ∈ Set.Icc (-η₄) η₄ := ⟨by linarith, by linarith⟩
    have hv_coord_le1 : ∀ {w : Vec4}, euclidSq4 w = 1 → ∀ μ : Fin 4, |w μ| ≤ 1 := by
      intro w hw μ
      have hsq : (w μ) ^ 2 ≤ 1 := by
        rw [← hw]
        exact Finset.single_le_sum (f := fun ν : Fin 4 => (w ν) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
    have hz₀_K8 : z₀ ∈ K8 := by
      refine ⟨(0, q₀, v₀ 0), ⟨⟨by dsimp [L_box]; linarith, by dsimp [L_box]; linarith⟩,
        hfam.H_sub_H0 hq₀_H, fun μ _ => ?_⟩, ?_⟩
      · have h1 := hv_coord_le1 (hgeo₀.unit_speed 0 h0_Icc4) μ
        exact ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩
      · dsimp [packMap, z₀]; rw [hγ₀_0]
    have hz_g_0 : z_g 0 = z₀ := hΦ8_0 z₀
    have hγ_g_0 : γ_g 0 = spacetimePoint4 0 q₀ := by
      dsimp [γ_g]; rw [hz_g_0, unpackX44_pack44, hγ₀_0]
    have hv_g_0 : v_g 0 = v₀ 0 := by
      dsimp [v_g]; rw [hz_g_0, unpackV44_pack44]
    -- Helper: wherever `z_g s ∈ V8`, `(γ_g, v_g)` satisfies the Euclidean geodesic ODE at `s`
    have hode_at_V8 : ∀ {s : ℝ}, z_g s ∈ V8 →
        γ_g s ∈ stationaryCylinder4 S.Q ∧
        (∀ μ : Fin 4, HasDerivAt (fun t => γ_g t μ) (v_g s μ) s) ∧
        (∀ μ : Fin 4,
          HasDerivAt (fun t => v_g t μ) (euclidGeodAccelVec4 S.g (γ_g s) (v_g s) μ) s) := by
      intro s hzs
      have hQ : γ_g s ∈ stationaryCylinder4 S.Q := hV8_U8 hzs
      have hpack_zg : ∀ t : ℝ, pack44 (γ_g t) (v_g t) = z_g t :=
        fun t => pack44_unpack (z_g t)
      have hode8 : ∀ k : Fin 8,
          HasDerivAt (fun t => pack44 (γ_g t) (v_g t) k)
            (pack44 (v_g s) (euclidGeodAccelVec4 S.g (γ_g s) (v_g s)) k) s := by
        intro k
        have hk := hΦ8_ode s z₀ k
        rw [hF8_eq (z_g s) hzs] at hk
        simpa only [hpack_zg, euclidGeodVec8, γ_g, v_g] using hk
      exact ⟨hQ, (hasDerivAt_pack44_iff.mp hode8).1, (hasDerivAt_pack44_iff.mp hode8).2⟩
    -- 3. Local agreement `z_g = pack44 γ₀ v₀` on `[-η₁, η₁]` (`0 < η₁`)
    obtain ⟨r_g, hr_g_pos, hball_zg⟩ :=
      Metric.isOpen_iff.mp (hV8_open.preimage hz_g_cd.continuous) 0
        (by show z_g 0 ∈ V8; rw [hz_g_0]; exact hK8_V8 hz₀_K8)
    have hpack₀_cont : ContinuousOn (fun s => pack44 (γ₀ s) (v₀ s)) (Set.Icc (-η₄) η₄) := by
      refine continuousOn_pi.mpr fun k s hs => ?_
      dsimp [pack44]
      split_ifs with hk
      · exact (hgeo₀.deriv_pos s hs ⟨k.1, hk⟩).continuousAt.continuousWithinAt
      · exact (hgeo₀.deriv_vel s hs ⟨k.1 - 4, by omega⟩).continuousAt.continuousWithinAt
    have hpack₀_ca : ContinuousAt (fun s => pack44 (γ₀ s) (v₀ s)) 0 :=
      hpack₀_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨r_0, hr_0_pos, hball_p0⟩ :=
      Metric.eventually_nhds_iff.mp (hpack₀_ca.preimage_mem_nhds (hV8_open.mem_nhds (hK8_V8 hz₀_K8)))
    let η₁ : ℝ := min (min (η₄ / 2) (1 / 2)) (min (r_g / 2) (r_0 / 2))
    have hη₁_pos : 0 < η₁ :=
      lt_min (lt_min (half_pos hη₄_pos) (by norm_num))
        (lt_min (half_pos hr_g_pos) (half_pos hr_0_pos))
    have hη₁_lt_η₄ : η₁ < η₄ :=
      lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hη₄_pos)
    have hη₁_le_half : η₁ ≤ 1 / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hzg_V8_η₁ : ∀ s ∈ Set.Icc (-η₁) η₁, z_g s ∈ V8 := by
      intro s hs
      apply hball_zg
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have : η₁ ≤ r_g / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hp0_V8_η₁ : ∀ s ∈ Set.Icc (-η₁) η₁, pack44 (γ₀ s) (v₀ s) ∈ V8 := by
      intro s hs
      apply hball_p0
      rw [Real.dist_eq, sub_zero, abs_lt]
      have : η₁ ≤ r_0 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hzg_eq_p0 : ∀ s ∈ Set.Icc (-η₁) η₁, z_g s = pack44 (γ₀ s) (v₀ s) := by
      refine ode_unique_on_Icc (U := V8) (F := euclidGeodVec8 S.g) hV8_open
        (((contDiffOn_euclidGeodVec8 S).mono (hV8_U8.trans hU8_sub_Ω)).of_le (by simp))
        (t₀ := 0) ⟨by linarith, by linarith⟩
        hzg_V8_η₁ hp0_V8_η₁
        (fun s hs k => by
          have hk := hΦ8_ode s z₀ k
          rwa [hF8_eq (z_g s) (hzg_V8_η₁ s hs)] at hk)
        (fun s hs => by
          have hs₄ : s ∈ Set.Icc (-η₄) η₄ :=
            ⟨by linarith [hs.1, hη₁_lt_η₄], by linarith [hs.2, hη₁_lt_η₄]⟩
          have hpair := hasDerivAt_pack44_iff.mpr ⟨hgeo₀.deriv_pos s hs₄, hgeo₀.deriv_vel s hs₄⟩
          intro k
          simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using hpair k)
        hz_g_0
    -- 4. Supremum reach `s_+ = sSup T_reach` inside `[0, C_H0 + 1]`
    let T_reach : Set ℝ :=
      {T : ℝ | 0 ≤ T ∧ T ≤ C_H0 + 1 ∧
        ∀ s ∈ Set.Icc (-η₁) T, z_g s ∈ V8 ∧ spatialProj4 (γ_g s) ∈ frontier H}
    have hη₁_mem : η₁ ∈ T_reach := by
      refine ⟨le_of_lt hη₁_pos, by linarith [hC_H0_pos, hη₁_le_half], fun s hs => ?_⟩
      refine ⟨hzg_V8_η₁ s hs, ?_⟩
      have hs₄ : s ∈ Set.Icc (-η₄) η₄ :=
        ⟨by linarith [hs.1, hη₁_lt_η₄], by linarith [hs.2, hη₁_lt_η₄]⟩
      have hγ_eq : γ_g s = γ₀ s := by
        dsimp [γ_g]; rw [hzg_eq_p0 s hs, unpackX44_pack44]
      rw [hγ_eq]
      exact (hγ₀_fr s hs₄).1
    have hT_ne : T_reach.Nonempty := ⟨η₁, hη₁_mem⟩
    have hT_bdd : BddAbove T_reach := ⟨C_H0 + 1, fun _ hT => hT.2.1⟩
    let s_plus : ℝ := sSup T_reach
    have hη₁_le_sp : η₁ ≤ s_plus := le_csSup hT_bdd hη₁_mem
    have hsp_pos : 0 < s_plus := lt_of_lt_of_le hη₁_pos hη₁_le_sp
    have hsp_le_max : s_plus ≤ C_H0 + 1 := csSup_le hT_ne fun _ hT => hT.2.1
    have hbefore_sp : ∀ s ∈ Set.Ico (-η₁) s_plus,
        z_g s ∈ V8 ∧ spatialProj4 (γ_g s) ∈ frontier H := by
      intro s hs
      obtain ⟨T, hT_mem, hs_lt_T⟩ := (lt_csSup_iff hT_bdd hT_ne).mp hs.2
      exact hT_mem.2.2 s ⟨hs.1, le_of_lt hs_lt_T⟩
    -- Constraints hold on `[-η₁, s_+)` and hence by continuity at `s_+`
    have hconstr_before : ∀ s ∈ Set.Ico (-η₁) s_plus,
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 := by
      intro s hs
      let b : ℝ := max s 0
      have hb_Ico : b ∈ Set.Ico (-η₁) s_plus :=
        ⟨le_trans hs.1 (le_max_left s 0), max_lt hs.2 hsp_pos⟩
      have hsub_b : ∀ u ∈ Set.Icc (-η₁) b, z_g u ∈ V8 := fun u hu =>
        (hbefore_sp u ⟨hu.1, lt_of_le_of_lt hu.2 hb_Ico.2⟩).1
      have hpres := euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := b) (s₀ := 0)
        ⟨by linarith, le_max_right s 0⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hsub_b u hu)).1)
        (fun u hu => (hode_at_V8 (hsub_b u hu)).2.1)
        (fun u hu => (hode_at_V8 (hsub_b u hu)).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
      exact hpres s ⟨hs.1, le_max_left s 0⟩
    have hsp_fr : spatialProj4 (γ_g s_plus) ∈ frontier H := by
      have hcont_sp : Continuous (fun s => spatialProj4 (γ_g s)) :=
        contDiff_spatialProj4.continuous.comp hγ_g_cont
      have hcl_pre : IsClosed ((fun s => spatialProj4 (γ_g s)) ⁻¹' frontier H) :=
        isClosed_frontier.preimage hcont_sp
      have hmem_cl : s_plus ∈ closure (Set.Ioo (-η₁) s_plus) := by
        rw [closure_Ioo (by linarith : -η₁ ≠ s_plus)]
        exact ⟨by linarith, le_rfl⟩
      exact closure_minimal
        (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2) hcl_pre hmem_cl
    have hsp_unit : euclidSq4 (v_g s_plus) = 1 := by
      have hcont_u : Continuous (fun s => euclidSq4 (v_g s)) := by
        unfold euclidSq4 euclidSqFin
        exact continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp hv_g_cont).pow 2
      have hcl_u : IsClosed ((fun s => euclidSq4 (v_g s)) ⁻¹' {(1 : ℝ)}) :=
        isClosed_singleton.preimage hcont_u
      have hmem_cl : s_plus ∈ closure (Set.Ioo (-η₁) s_plus) := by
        rw [closure_Ioo (by linarith : -η₁ ≠ s_plus)]
        exact ⟨by linarith, le_rfl⟩
      exact closure_minimal
        (fun s hs => (hconstr_before s ⟨le_of_lt hs.1, hs.2⟩).1) hcl_u hmem_cl
    have ht_bound_sp : |γ_g s_plus 0| ≤ L_box := by
      have hle_lt : ∀ s ∈ Set.Ioo 0 s_plus, |γ_g s 0| ≤ C_H0 + 1 := by
        intro s hs
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u => γ_g u 0) (f' := fun u => v_g u 0) (C := 1)
          (fun u hu =>
            ((hode_at_V8 (hbefore_sp u ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hs.2⟩).1).2.1
              0).hasDerivWithinAt)
          (fun u hu => by
            have h1 := hv_coord_le1
              (hconstr_before u ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 hs.2⟩).1 0
            simpa [Real.norm_eq_abs] using h1)
          (convex_Icc 0 s) (left_mem_Icc.mpr (le_of_lt hs.1)) (right_mem_Icc.mpr (le_of_lt hs.1))
        have hγ00 : γ_g 0 0 = 0 := by rw [hγ_g_0]; rfl
        rw [hγ00, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
            abs_of_pos hs.1, one_mul] at hm
        linarith [hs.2, hsp_le_max]
      have hcl_t : IsClosed {s : ℝ | |γ_g s 0| ≤ C_H0 + 1} :=
        isClosed_le (continuous_abs.comp ((continuous_apply 0).comp hγ_g_cont)) continuous_const
      have hmem_cl : s_plus ∈ closure (Set.Ioo 0 s_plus) := by
        rw [closure_Ioo (ne_of_lt hsp_pos)]
        exact ⟨le_of_lt hsp_pos, le_rfl⟩
      have hle1 : |γ_g s_plus 0| ≤ C_H0 + 1 := closure_minimal hle_lt hcl_t hmem_cl
      dsimp [L_box]; linarith
    have hz_sp_K8 : z_g s_plus ∈ K8 := by
      have hq_sp_H : spatialProj4 (γ_g s_plus) ∈ H := by
        have hfr := hsp_fr; rw [frontier, hH_closed.closure_eq] at hfr; exact hfr.1
      refine ⟨(γ_g s_plus 0, spatialProj4 (γ_g s_plus), v_g s_plus),
        ⟨⟨(abs_le.mp ht_bound_sp).1, (abs_le.mp ht_bound_sp).2⟩,
         hfam.H_sub_H0 hq_sp_H, fun μ _ => ?_⟩, ?_⟩
      · have h1 := hv_coord_le1 hsp_unit μ
        exact ⟨by linarith [abs_le.mp h1], by linarith [abs_le.mp h1]⟩
      · dsimp [packMap]; rw [spacetimePoint4_eta]; exact pack44_unpack (z_g s_plus)
    have hz_sp_V8 : z_g s_plus ∈ V8 := hK8_V8 hz_sp_K8
    have hsp_in_T : s_plus ∈ T_reach := by
      refine ⟨le_of_lt hsp_pos, hsp_le_max, fun s hs => ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ⟨hz_sp_V8, hsp_fr⟩
      · exact hbefore_sp s ⟨hs.1, hlt⟩
    -- 5. Nontrapping length bound `s_+ ≤ C_H0`, so `s_+ < C_H0 + 1`, and open continuation past `s_+`
    have hconstr_Icc : ∀ s ∈ Set.Icc (-η₁) s_plus,
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 :=
      euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := s_plus) (s₀ := 0)
        ⟨by linarith, le_of_lt hsp_pos⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hsp_in_T.2.2 u hu).1).1)
        (fun u hu => (hode_at_V8 (hsp_in_T.2.2 u hu).1).2.1)
        (fun u hu => (hode_at_V8 (hsp_in_T.2.2 u hu).1).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
    have hsp_le_CH0 : s_plus ≤ C_H0 := by
      have hbd := hH0_len_bd (le_of_lt hsp_pos) γ_g v_g
        (fun s hs => (hode_at_V8 (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).1).2.1)
        (fun s hs => (hode_at_V8 (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).1).2.2)
        (fun s hs => hconstr_Icc s ⟨by linarith [hs.1], hs.2⟩)
        (fun s hs => by
          have hfr := (hsp_in_T.2.2 s ⟨by linarith [hs.1], hs.2⟩).2
          rw [frontier, hH_closed.closure_eq] at hfr
          exact hfam.H_sub_H0 hfr.1)
      linarith
    obtain ⟨r_sp, hr_sp_pos, hball_sp⟩ :=
      Metric.isOpen_iff.mp (hV8_open.preimage hz_g_cd.continuous) s_plus hz_sp_V8
    let ε_sp : ℝ := min (r_sp / 2) (1 / 2)
    have hε_sp_pos : 0 < ε_sp := lt_min (half_pos hr_sp_pos) (by norm_num)
    have hzg_V8_ext : ∀ s ∈ Set.Icc (-η₁) (s_plus + ε_sp), z_g s ∈ V8 := by
      intro s hs
      rcases le_or_gt s s_plus with hle | hgt
      · exact (hsp_in_T.2.2 s ⟨hs.1, hle⟩).1
      · apply hball_sp
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        have : ε_sp ≤ r_sp / 2 := min_le_left _ _
        linarith [hs.2]
    have hconstr_ext : ∀ s ∈ Set.Icc (-η₁) (s_plus + ε_sp),
        euclidSq4 (v_g s) = 1 ∧
        quadForm4 (S.g (γ_g s)) (v_g s) = 0 ∧
        bilinForm4 (S.g (γ_g s)) (stationaryVec4 (γ_g s)) (v_g s) = 0 :=
      euclidGeod_preserves_constraints4 S
        (a := -η₁) (b := s_plus + ε_sp) (s₀ := 0)
        ⟨by linarith, by linarith⟩
        (fun u hu => S.Q_sub_Ω₃ (hode_at_V8 (hzg_V8_ext u hu)).1)
        (fun u hu => (hode_at_V8 (hzg_V8_ext u hu)).2.1)
        (fun u hu => (hode_at_V8 (hzg_V8_ext u hu)).2.2)
        (by rw [hv_g_0]; exact hgeo₀.unit_speed 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.null_vel 0 h0_Icc4)
        (by rw [hγ_g_0, hv_g_0, ← hγ₀_0]; exact hgeo₀.orth_T 0 h0_Icc4)
    have hq_sp_H0 : spatialProj4 (γ_g s_plus) ∈ collarH0 S P := by
      have hfr := hsp_fr; rw [frontier, hH_closed.closure_eq] at hfr
      exact hfam.H_sub_H0 hfr.1
    have hq_sp_Ω : spatialProj4 (γ_g s_plus) ∈ S.Ω₃ := S.Q_sub_Ω₃ hq_sp_H0.1.1
    have hkn_eq : killingNorm4 stationaryVec4 S.g (γ_g s_plus) =
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 (γ_g s_plus))) := by
      conv_lhs => rw [← spacetimePoint4_eta (γ_g s_plus)]
      exact S.killingNorm_stationary_spacetimePoint4_eq hq_sp_Ω (γ_g s_plus 0)
    have hkn_nonneg : 0 ≤ killingNorm4 stationaryVec4 S.g (γ_g s_plus) := by
      rw [hkn_eq]; exact hq_sp_H0.1.2
    rcases eq_or_lt_of_le hkn_nonneg with hkn_zero | hkn_pos
    · -- Case A: `g(T, T)(γ_g s_+) = 0` — continue directly via Lemma 5.1 (`ergosurface_boundary_null_geodesic_reflection4`)
      obtain ⟨δ_ext, hδ_ext_Ioo, hfr_ext⟩ :=
        ergosurface_boundary_null_geodesic_reflection4 hfam
          (a := -η₁) (s₀ := s_plus) (ε := ε_sp)
          (by linarith) hε_sp_pos
          (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2)
          hsp_fr
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).1)
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).2.1)
          (fun s hs => (hode_at_V8 (hzg_V8_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).2.2)
          (fun s hs => hconstr_ext s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
          hkn_zero.symm
      let T_new : ℝ := s_plus + δ_ext / 2
      have hT_new_mem : T_new ∈ T_reach := by
        refine ⟨by dsimp [T_new]; linarith [hδ_ext_Ioo.1], ?_, fun s hs => ?_⟩
        · have : ε_sp ≤ 1 / 2 := min_le_right _ _
          dsimp [T_new]; linarith [hsp_le_CH0, hδ_ext_Ioo.2]
        · refine ⟨hzg_V8_ext s ⟨hs.1, by dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.2]⟩, ?_⟩
          rcases eq_or_lt_of_le hs.1 with rfl | hgt
          · exact (hsp_in_T.2.2 (-η₁) ⟨le_rfl, by linarith⟩).2
          · exact hfr_ext s ⟨hgt, by dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1]⟩
      have hle_sp := le_csSup hT_bdd hT_new_mem
      dsimp [T_new] at hle_sp
      linarith [hδ_ext_Ioo.1]
    · -- Case B: `0 < g(T, T)(γ_g s_+)` — continue via Proposition 4.2 + `ode_unique_on_Icc`
      obtain ⟨ε', γ_ext, v_ext, hε'_pos, hag_lt, _, hγ_tend, _, hext_Q, hext_γ_hd, hext_v_hd,
        _, hcont_erg⟩ :=
        h_cont (show -η₁ < s_plus by linarith) γ_g v_g
          (fun s hs => (hode_at_V8 (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).1).2.1)
          (fun s hs => (hode_at_V8 (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).1).2.2)
          (fun s hs => hconstr_before s ⟨le_of_lt hs.1, hs.2⟩)
          (fun s hs => (hbefore_sp s ⟨le_of_lt hs.1, hs.2⟩).2)
      -- Identify `γ_ext s_plus = γ_g s_plus` by left-limit uniqueness
      have hγ_g_tend : Filter.Tendsto γ_g (𝓝[<] s_plus) (𝓝 (γ_g s_plus)) :=
        hγ_g_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have : (𝓝[<] s_plus).NeBot := nhdsWithin_Iio_neBot le_rfl
      have hγ_sp_eq : γ_ext s_plus = γ_g s_plus :=
        tendsto_nhds_unique hγ_tend hγ_g_tend
      have hsp_erg_ext : spatialProj4 (γ_ext s_plus) ∈ S.openErgoregion3 := by
        rw [hγ_sp_eq]
        exact ⟨hq_sp_H0.1.1, by rwa [← hkn_eq]⟩
      obtain ⟨δ_ext, hδ_ext_Ioo, hfr_ext⟩ := hcont_erg hsp_erg_ext
      let δ_step : ℝ := min (ε_sp / 2) (δ_ext / 2)
      have hδ_step_pos : 0 < δ_step :=
        lt_min (half_pos hε_sp_pos) (half_pos hδ_ext_Ioo.1)
      let T_new : ℝ := s_plus + δ_step
      have huniq_ext : ∀ s ∈ Set.Icc 0 T_new,
          z_g s = pack44 (γ_ext s) (v_ext s) := by
        refine ode_unique_on_Icc (U := U8) (F := euclidGeodVec8 S.g) hU8_open
          (((contDiffOn_euclidGeodVec8 S).mono hU8_sub_Ω).of_le (by simp))
          (t₀ := 0) ⟨le_rfl, by dsimp [T_new]; linarith⟩
          (fun s hs => hV8_U8 (hzg_V8_ext s ⟨by linarith [hs.1], by
            have : δ_step ≤ ε_sp / 2 := min_le_left _ _
            dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩))
          (fun s hs => by
            show unpackX44 (pack44 (γ_ext s) (v_ext s)) ∈ stationaryCylinder4 S.Q
            rw [unpackX44_pack44]
            refine hext_Q s ⟨by linarith [hs.1], ?_⟩
            have : δ_step ≤ δ_ext / 2 := min_le_right _ _
            dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1, hδ_ext_Ioo.2])
          (fun s hs k => by
            have hzs := hzg_V8_ext s ⟨by linarith [hs.1], by
              have : δ_step ≤ ε_sp / 2 := min_le_left _ _
              dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩
            have hk := hΦ8_ode s z₀ k
            rwa [hF8_eq (z_g s) hzs] at hk)
          (fun s hs => by
            have hs_Ioo : s ∈ Set.Ioo (-η₁) (s_plus + ε') := by
              refine ⟨by linarith [hs.1], ?_⟩
              have : δ_step ≤ δ_ext / 2 := min_le_right _ _
              dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1, hδ_ext_Ioo.2]
            have hpair := hasDerivAt_pack44_iff.mpr ⟨hext_γ_hd s hs_Ioo, hext_v_hd s hs_Ioo⟩
            intro k
            simpa only [euclidGeodVec8, unpackX44_pack44, unpackV44_pack44] using hpair k)
          (by
            have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-η₁) s_plus := ⟨by linarith, hsp_pos⟩
            rw [(hag_lt 0 h0_Ioo).1, (hag_lt 0 h0_Ioo).2, hγ_g_0, hv_g_0, ← hγ₀_0]
            exact hz_g_0)
      have hT_new_mem : T_new ∈ T_reach := by
        refine ⟨by dsimp [T_new]; linarith, ?_, fun s hs => ?_⟩
        · have : δ_step ≤ ε_sp / 2 := min_le_left _ _
          have : ε_sp ≤ 1 / 2 := min_le_right _ _
          dsimp [T_new]; linarith [hsp_le_CH0, hε_sp_pos]
        · refine ⟨hzg_V8_ext s ⟨hs.1, by
            have : δ_step ≤ ε_sp / 2 := min_le_left _ _
            dsimp [T_new] at hs; linarith [hs.2, hε_sp_pos]⟩, ?_⟩
          rcases le_or_gt s s_plus with hle | hgt
          · exact (hsp_in_T.2.2 s ⟨hs.1, hle⟩).2
          · have hs_Icc0 : s ∈ Set.Icc 0 T_new := ⟨by linarith, hs.2⟩
            have hγ_eq : γ_g s = γ_ext s := by
              dsimp [γ_g]; rw [huniq_ext s hs_Icc0, unpackX44_pack44]
            rw [hγ_eq]
            refine hfr_ext s ⟨by linarith, ?_⟩
            have : δ_step ≤ δ_ext / 2 := min_le_right _ _
            dsimp [T_new] at hs; linarith [hs.2, hδ_ext_Ioo.1]
      have hle_sp := le_csSup hT_bdd hT_new_mem
      dsimp [T_new] at hle_sp
      linarith [hδ_step_pos]
  refine ⟨hdisj, ?_⟩
  ext q
  simp only [extDomain3, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro (hCp | ⟨_, hq_erg⟩)
    · exact Or.inl hCp
    · exact Or.inr hq_erg
  · rintro (hCp | hq_erg)
    · exact Or.inl hCp
    · by_cases hCm : q ∈ P.C_minus
      · exact Or.inl (P.closure_C_minus_sub ⟨subset_closure hCm, hq_erg.1⟩)
      · refine Or.inr ⟨⟨⟨⟨hq_erg.1, le_of_lt hq_erg.2⟩, hCm⟩, fun hH => ?_⟩, hq_erg⟩
        have hmem : q ∈ H ∩ S.openErgoregion3 := ⟨hH, hq_erg⟩
        rw [hdisj] at hmem
        exact hmem

/-! ### 3. `2π`-periodic gluing across `E₀` and local timelike Killing coverage (Radu §5.2) -/

private lemma isConnected_unitSphere3 : IsConnected unitSphere3 := by
  let e₀ : Vec3 := ![1, 0, 0]
  have he₀ : e₀ ∈ unitSphere3 := by
    show euclidNormSq3 e₀ = 1
    unfold euclidNormSq3
    simp [e₀, Fin.sum_univ_three]
  refine ⟨⟨e₀, he₀⟩, ?_⟩
  suffices hsub : unitSphere3 ⊆ connectedComponentIn unitSphere3 e₀ by
    have heq : connectedComponentIn unitSphere3 e₀ = unitSphere3 :=
      Set.Subset.antisymm (connectedComponentIn_subset unitSphere3 e₀) hsub
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  intro u hu
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have h1 : euclidNormSq3 u = 1 := hu
    unfold euclidNormSq3 at h1
    simpa [Fin.sum_univ_three, add_assoc] using h1
  by_cases hanti : u = ![-1, 0, 0]
  · subst hanti
    let γ : ℝ → Vec3 := fun t => ![Real.cos (Real.pi * t), Real.sin (Real.pi * t), 0]
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
      · exact continuous_const
    have hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSphere3 := by
      intro t _
      show euclidNormSq3 (γ t) = 1
      unfold euclidNormSq3
      have h0 : γ t 0 = Real.cos (Real.pi * t) := rfl
      have h1 : γ t 1 = Real.sin (Real.pi * t) := rfl
      have h2 : γ t 2 = 0 := rfl
      simp only [Fin.sum_univ_three, h0, h1, h2]
      linarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    have himg_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    have h0_mem : e₀ ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; fin_cases i <;> simp [γ, e₀]⟩
    have h1_mem : (![-1, 0, 0] : Vec3) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> simp [γ]⟩
    exact himg_pre.subset_connectedComponentIn h0_mem
      (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in t ht) h1_mem
  · let seg : ℝ → Vec3 := fun t => (1 - t) • e₀ + t • u
    have hseg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < euclidNormSq3 (seg t) := by
      intro t _
      by_contra hle
      push Not at hle
      have h0 : euclidNormSq3 (seg t) = 0 :=
        le_antisymm hle (by unfold euclidNormSq3; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hvec0 : seg t = 0 := by
        refine (euclidNorm3_eq_zero_iff (seg t)).mp ?_
        rw [euclidNorm3_eq_sqrt]
        have h0' : euclidSqFin 3 (seg t) = 0 := by
          unfold euclidSqFin; exact h0
        rw [h0', Real.sqrt_zero]
      have h_c0 : (1 - t) + t * u 0 = 0 := by
        have h := congr_fun hvec0 0
        change (1 - t) * (1 : ℝ) + t * u 0 = 0 at h
        linarith
      have h_c1 : t * u 1 = 0 := by
        have h := congr_fun hvec0 1
        change (1 - t) * (0 : ℝ) + t * u 1 = 0 at h
        linarith
      have h_c2 : t * u 2 = 0 := by
        have h := congr_fun hvec0 2
        change (1 - t) * (0 : ℝ) + t * u 2 = 0 at h
        linarith
      have ht_ne0 : t ≠ 0 := by
        intro ht0; subst ht0; norm_num at h_c0
      have hu1 : u 1 = 0 := (mul_eq_zero.mp h_c1).resolve_left ht_ne0
      have hu2 : u 2 = 0 := (mul_eq_zero.mp h_c2).resolve_left ht_ne0
      have hu0_sq : (u 0) ^ 2 = 1 := by rw [hu1, hu2] at hu_sq; linarith
      have hu0_m1 : u 0 = -1 := by
        rcases sq_eq_one_iff.mp hu0_sq with h1 | hm1
        · rw [h1] at h_c0; linarith
        · exact hm1
      apply hanti; ext i; fin_cases i <;> simp [hu0_m1, hu1, hu2]
    let γ : ℝ → Vec3 := fun t => (1 / Real.sqrt (euclidNormSq3 (seg t))) • seg t
    have hseg_cont : Continuous seg :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      refine continuousOn_pi.mpr fun i => ?_
      dsimp [γ]
      refine ContinuousOn.mul ?_ ((continuous_apply i).comp hseg_cont).continuousOn
      exact continuousOn_const.div
        (Real.continuous_sqrt.comp (continuous_euclidNormSq3.comp hseg_cont)).continuousOn
        fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hseg_pos t ht))
    have hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ unitSphere3 := by
      intro t ht
      show euclidNormSq3 (γ t) = 1
      have hpos := hseg_pos t ht
      unfold euclidNormSq3
      dsimp [γ]
      have hpull : (∑ i : Fin 3, (1 / Real.sqrt (euclidNormSq3 (seg t)) * seg t i) ^ 2) =
          (1 / Real.sqrt (euclidNormSq3 (seg t))) ^ 2 * euclidNormSq3 (seg t) := by
        unfold euclidNormSq3
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hpull, div_pow, one_pow, Real.sq_sqrt (le_of_lt hpos),
          one_div_mul_cancel (ne_of_gt hpos)]
    have himg_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont
    have h0_mem : e₀ ∈ γ '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hs0 : seg 0 = e₀ := by ext i; simp [seg]
      dsimp [γ]; rw [hs0, show euclidNormSq3 e₀ = 1 from he₀, Real.sqrt_one, div_one, one_smul]
    have h1_mem : u ∈ γ '' Set.Icc (0 : ℝ) 1 := by
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      have hs1 : seg 1 = u := by ext i; simp [seg]
      dsimp [γ]; rw [hs1, show euclidNormSq3 u = 1 from hu, Real.sqrt_one, div_one, one_smul]
    exact himg_pre.subset_connectedComponentIn h0_mem
      (by rintro _ ⟨t, ht, rfl⟩; exact hγ_in t ht) h1_mem

private lemma exists_connected_horizon_shell3
    (S : RotatingDegenerateVacuumExterior4)
    {W_amb : Set Vec3} (hW_open : IsOpen W_amb) (hH_sub : S.horizonSection3 ⊆ W_amb) :
    ∃ (W_shell : Set Vec3) (q_sh : Vec3),
      IsOpen W_shell ∧
      S.horizonSection3 ⊆ W_shell ∧
      closure W_shell ⊆ W_amb ∧
      IsCompact (closure W_shell) ∧
      q_sh ∈ W_shell ∩ S.Q ∧
      IsConnected (W_shell ∩ S.Q) := by
  let ε₀ : ℝ := (1 - S.r_in) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith [S.r_in_lt_one]
  have hε₀_lt : ε₀ < 1 / 2 := by dsimp [ε₀]; linarith [S.r_in_pos]
  let Shell0 : Set Vec3 :=
    {u : Vec3 | (1 - ε₀) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + ε₀) ^ 2}
  have hShell0_cpt : IsCompact Shell0 := isCompact_closedShell3 (1 - ε₀) (1 + ε₀)
  have hShell0_sub : Shell0 ⊆ exteriorBall3 S.r_in := by
    intro u hu
    show S.r_in ^ 2 < euclidNormSq3 u
    have hlt : S.r_in < 1 - ε₀ := by dsimp [ε₀]; linarith [S.r_in_lt_one]
    have hrin_pos : 0 < S.r_in := S.r_in_pos
    exact lt_of_lt_of_le (by nlinarith) hu.1
  let K_out : Set Vec3 := Shell0 ∩ (S.Ψ₃ ⁻¹' W_ambᶜ)
  have hK_out_cpt : IsCompact K_out := by
    have hcl : IsClosed (Shell0 ∩ (S.Ψ₃ ⁻¹' W_ambᶜ)) :=
      (S.continuousOn_Ψ₃.mono hShell0_sub).preimage_isClosed_of_isClosed
        hShell0_cpt.isClosed hW_open.isClosed_compl
    exact hShell0_cpt.of_isClosed_subset hcl inter_subset_left
  -- Find `ε₁ ∈ (0, ε₀)` so `S.Ψ₃ '' ShellCl ε₁ ⊆ W_amb`
  have hex_ε₁ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ∀ u : Vec3, (1 - ε₁) ^ 2 ≤ euclidNormSq3 u → euclidNormSq3 u ≤ (1 + ε₁) ^ 2 →
        S.Ψ₃ u ∈ W_amb := by
    by_cases hK_emp : K_out = ∅
    · refine ⟨ε₀ / 2, half_pos hε₀_pos, half_le_self (le_of_lt hε₀_pos), fun u h1 h2 => ?_⟩
      by_contra hnot
      have hu_sh0 : u ∈ Shell0 :=
        ⟨le_trans (by nlinarith) h1, le_trans h2 (by nlinarith)⟩
      have hmem : u ∈ K_out := ⟨hu_sh0, hnot⟩
      rw [hK_emp] at hmem; exact hmem
    · obtain ⟨u_min, hu_min, hmin_on⟩ :=
        hK_out_cpt.exists_isMinOn (Set.nonempty_iff_ne_empty.mpr hK_emp)
          ((continuous_abs.comp (continuous_euclidNormSq3.sub continuous_const)).continuousOn)
      have hm_pos : 0 < |euclidNormSq3 u_min - 1| := by
        refine abs_pos.mpr fun h0 => ?_
        have h1 : euclidNormSq3 u_min = 1 := sub_eq_zero.mp h0
        have hH : S.Ψ₃ u_min ∈ S.horizonSection3 := ⟨u_min, h1, rfl⟩
        exact hu_min.2 (hH_sub hH)
      let ε₁ : ℝ := min (ε₀ / 2) (|euclidNormSq3 u_min - 1| / 4)
      have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε₀_pos) (by linarith)
      have hε₁_le : ε₁ ≤ ε₀ := le_trans (min_le_left _ _) (half_le_self (le_of_lt hε₀_pos))
      refine ⟨ε₁, hε₁_pos, hε₁_le, fun u h1 h2 => ?_⟩
      by_contra hnot
      have hu_sh0 : u ∈ Shell0 :=
        ⟨le_trans (by nlinarith) h1, le_trans h2 (by nlinarith)⟩
      have hle_min : |euclidNormSq3 u_min - 1| ≤ |euclidNormSq3 u - 1| :=
        hmin_on ⟨hu_sh0, hnot⟩
      have hε₁_lt1 : ε₁ < 1 := lt_of_le_of_lt hε₁_le (by linarith)
      have habs_u : |euclidNormSq3 u - 1| ≤ 3 * ε₁ :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have : ε₁ ≤ |euclidNormSq3 u_min - 1| / 4 := min_le_right _ _
      linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hShell1_in_W⟩ := hex_ε₁
  have hε₁_lt_half : ε₁ < 1 / 2 := lt_of_le_of_lt hε₁_le hε₀_lt
  let Shell1 : Set Vec3 :=
    {u : Vec3 | (1 - ε₁) ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 + ε₁) ^ 2}
  have hShell1_sub : Shell1 ⊆ exteriorBall3 S.r_in := fun u hu =>
    hShell0_sub ⟨le_trans (by nlinarith) hu.1, le_trans hu.2 (by nlinarith)⟩
  let K_sh : Set Vec3 := S.Ψ₃ '' Shell1
  have hK_sh_cpt : IsCompact K_sh :=
    (isCompact_closedShell3 (1 - ε₁) (1 + ε₁)).image_of_continuousOn
      (S.continuousOn_Ψ₃.mono hShell1_sub)
  have hK_sh_W : K_sh ⊆ W_amb := by
    rintro _ ⟨u, ⟨h1, h2⟩, rfl⟩
    exact hShell1_in_W u h1 h2
  let W_shell : Set Vec3 :=
    {q ∈ S.Ω₃ |
      (1 - ε₁) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) ∧
      euclidNormSq3 (S.Ψ₃_inv q) < (1 + ε₁) ^ 2}
  have hW_shell_open : IsOpen W_shell :=
    S.continuousOn_Ψ₃_inv.isOpen_inter_preimage S.isOpen_Ω₃
      (isOpen_Ioo.preimage continuous_euclidNormSq3)
  have hH_in_Wsh : S.horizonSection3 ⊆ W_shell := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_rin := S.unitSphere3_sub_exteriorBall3_r_in hw
    have hw1 : euclidNormSq3 w = 1 := hw
    refine ⟨S.Ψ₃_maps_ambient hw_rin, ?_⟩
    rw [S.Ψ₃_left_inv w hw_rin, hw1]
    exact ⟨by nlinarith [hε₁_pos, hε₁_lt_half], by nlinarith [hε₁_pos]⟩
  have hWsh_sub_K : W_shell ⊆ K_sh := by
    intro q ⟨hq_Ω, h1, h2⟩
    exact ⟨S.Ψ₃_inv q, ⟨le_of_lt h1, le_of_lt h2⟩, S.Ψ₃_right_inv q hq_Ω⟩
  have hcl_sub_K : closure W_shell ⊆ K_sh := closure_minimal hWsh_sub_K hK_sh_cpt.isClosed
  -- Express `W_shell ∩ S.Q` as image of connected `unitSphere3 ×ˢ Ioo 1 (1 + ε₁)`
  let paramMap : Vec3 × ℝ → Vec3 := fun p => S.Ψ₃ (p.2 • p.1)
  let ParamDom : Set (Vec3 × ℝ) := unitSphere3 ×ˢ Set.Ioo (1 : ℝ) (1 + ε₁)
  have hsmul_normSq : ∀ (r : ℝ) (w : Vec3), euclidNormSq3 (r • w) = r ^ 2 * euclidNormSq3 w := by
    intro r w
    unfold euclidNormSq3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
  have hWsh_Q_eq : W_shell ∩ S.Q = paramMap '' ParamDom := by
    ext q
    constructor
    · rintro ⟨⟨hq_Ω, _, hlt_up⟩, hq_Q⟩
      have hgt1 : (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv q) := ((S.mem_Q_iff q).mp hq_Q).2
      let u : Vec3 := S.Ψ₃_inv q
      let r : ℝ := Real.sqrt (euclidNormSq3 u)
      have hu_pos : 0 < euclidNormSq3 u := by linarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
      have hr_gt1 : 1 < r := by
        dsimp [r]; rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hr_lt : r < 1 + ε₁ := by
        dsimp [r]
        have hpos_up : 0 ≤ 1 + ε₁ := by linarith
        calc Real.sqrt (euclidNormSq3 u)
            < Real.sqrt ((1 + ε₁) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hu_pos) hlt_up
          _ = 1 + ε₁ := Real.sqrt_sq hpos_up
      let w : Vec3 := r⁻¹ • u
      have hw_sph : w ∈ unitSphere3 := by
        show euclidNormSq3 w = 1
        rw [hsmul_normSq, inv_pow, Real.sq_sqrt (le_of_lt hu_pos),
            inv_mul_cancel₀ (ne_of_gt hu_pos)]
      refine ⟨(w, r), ⟨hw_sph, hr_gt1, hr_lt⟩, ?_⟩
      dsimp [paramMap, w]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
      exact S.Ψ₃_right_inv q hq_Ω
    · rintro ⟨⟨w, r⟩, ⟨hw_sph, hr1, hr2⟩, rfl⟩
      have hw1 : euclidNormSq3 w = 1 := hw_sph
      have hrw_sq : euclidNormSq3 (r • w) = r ^ 2 := by rw [hsmul_normSq, hw1, mul_one]
      have hrw_rin : r • w ∈ exteriorBall3 S.r_in := by
        show S.r_in ^ 2 < euclidNormSq3 (r • w)
        rw [hrw_sq]
        nlinarith [S.r_in_pos, S.r_in_lt_one]
      have hΩ : S.Ψ₃ (r • w) ∈ S.Ω₃ := S.Ψ₃_maps_ambient hrw_rin
      have hleft : S.Ψ₃_inv (S.Ψ₃ (r • w)) = r • w := S.Ψ₃_left_inv (r • w) hrw_rin
      refine ⟨⟨hΩ, ?_, ?_⟩, (S.mem_Q_iff _).mpr ⟨hΩ, ?_⟩⟩
      · rw [hleft, hrw_sq]; nlinarith
      · rw [hleft, hrw_sq]; nlinarith
      · show (1 : ℝ) ^ 2 < euclidNormSq3 (S.Ψ₃_inv (S.Ψ₃ (r • w)))
        rw [hleft, hrw_sq]; nlinarith
  have hparam_cont : ContinuousOn paramMap ParamDom := by
    have hsmul_c : Continuous (fun p : Vec3 × ℝ => p.2 • p.1) :=
      continuous_snd.smul continuous_fst
    refine S.continuousOn_Ψ₃.comp hsmul_c.continuousOn ?_
    rintro ⟨w, r⟩ ⟨hw_sph, hr1, _⟩
    show S.r_in ^ 2 < euclidNormSq3 (r • w)
    have hw1 : euclidNormSq3 w = 1 := hw_sph
    rw [hsmul_normSq, hw1, mul_one]
    nlinarith [S.r_in_pos, S.r_in_lt_one]
  have hDom_conn : IsConnected ParamDom :=
    isConnected_unitSphere3.prod (isConnected_Ioo (by linarith : (1 : ℝ) < 1 + ε₁))
  have hWsh_Q_conn : IsConnected (W_shell ∩ S.Q) := by
    rw [hWsh_Q_eq]
    exact hDom_conn.image paramMap hparam_cont
  obtain ⟨q_sh, hq_sh⟩ := hWsh_Q_conn.nonempty
  exact ⟨W_shell, q_sh, hW_shell_open, hH_in_Wsh, hcl_sub_K.trans hK_sh_W,
    hK_sh_cpt.of_isClosed_subset isClosed_closure hcl_sub_K, hq_sh, hWsh_Q_conn⟩

private lemma mem_closure_openErgoregion3_of_ergosurface3
    (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.ergosurface3) :
    q ∈ closure S.openErgoregion3 := by
  let p : Vec4 := spacetimePoint4 0 q
  have hp_erg : p ∈ S.ergosurface :=
    ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1, hq.2⟩
  let f₀ : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
  obtain ⟨i₀, hi₀⟩ := S.ergosurface_exists_spatial_pderiv_ne_zero hp_erg
  let g_v : Vec3 := fun i => pderiv4 i.succ (killingNorm4 stationaryVec4 S.g) p
  have hgv_sq_pos : 0 < euclidSqFin 3 g_v := by
    refine lt_of_le_of_ne (euclidSqFin_nonneg 3 g_v) (Ne.symm fun h0 => hi₀ ?_)
    have hle : (g_v i₀) ^ 2 ≤ 0 := by
      rw [← h0]
      exact Finset.single_le_sum (f := fun j : Fin 3 => (g_v j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hray_hd : HasDerivAt (fun τ : ℝ => f₀ (q + τ • g_v)) (euclidSqFin 3 g_v) 0 := by
    let γ_ray : ℝ → Vec4 := fun τ => spacetimePoint4 0 (q + τ • g_v)
    have hpt_coord : ∀ μ : Fin 4,
        HasDerivAt (fun τ : ℝ => γ_ray τ μ) (spacetimePoint4 0 g_v μ) 0 := by
      intro μ
      cases μ using Fin.cases with
      | zero => simpa [γ_ray, spacetimePoint4] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      | succ i =>
        simpa [γ_ray, spacetimePoint4, Pi.add_apply, Pi.smul_apply] using
          ((hasDerivAt_id (0 : ℝ)).mul_const (g_v i)).const_add (q i)
    have hkn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (killingNorm4 stationaryVec4 S.g)
        (stationaryCylinder4 S.Ω₃) := by
      have heq : killingNorm4 stationaryVec4 S.g = fun x => S.g x 0 0 := by
        ext x; simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]; exact S.vacuum.smooth 0 0
    have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ :=
      S.Q_sub_Ω₃ ((mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1)
    have hkn_d : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) p :=
      ((hkn_cd.contDiffAt ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hp_Ω)).of_le
        (by simp)).differentiableAt one_ne_zero
    have h0_pt : γ_ray 0 = p := by ext μ; simp [γ_ray, p, spacetimePoint4]
    have hkn_d0 : DifferentiableAt ℝ (killingNorm4 stationaryVec4 S.g) (γ_ray 0) := by
      rwa [h0_pt]
    refine (hasDerivAt_comp_vec4_curve hkn_d0 hpt_coord).congr_deriv ?_
    rw [h0_pt, Fin.sum_univ_succ]
    unfold euclidSqFin
    simp only [spacetimePoint4, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, g_v, sq]
  have hsl := hray_hd.tendsto_slope_zero_right
  have hsl_pos : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      0 < τ⁻¹ • (f₀ (q + (0 + τ) • g_v) - f₀ (q + (0 : ℝ) • g_v)) :=
    hsl.eventually (isOpen_Ioi.mem_nhds hgv_sq_pos)
  have hcont_ray : Continuous (fun τ : ℝ => q + τ • g_v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h_in_Q : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), q + τ • g_v ∈ S.Q :=
    (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds
      (by have : q + (0 : ℝ) • g_v = q := by ext i; simp
          rw [this]; exact S.isOpen_Q.mem_nhds hq.1)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h_in_B : ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), q + τ • g_v ∈ Metric.ball q ε :=
    (hcont_ray.continuousAt (x := 0)).preimage_mem_nhds
      (by have : q + (0 : ℝ) • g_v = q := by ext i; simp
          rw [this]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      q + τ • g_v ∈ S.openErgoregion3 ∧ dist q (q + τ • g_v) < ε := by
    filter_upwards [nhdsWithin_le_nhds h_in_Q, nhdsWithin_le_nhds h_in_B,
      hsl_pos, self_mem_nhdsWithin] with τ hQ hB hsl_τ hτ_pos
    refine ⟨⟨hQ, ?_⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hB⟩
    have h0 : q + (0 : ℝ) • g_v = q := by ext i; simp
    have hf0_q : f₀ q = 0 := hq.2
    rw [zero_add, h0, hf0_q, sub_zero, smul_eq_mul] at hsl_τ
    have hmul := mul_lt_mul_of_pos_left hsl_τ hτ_pos
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hτ_pos), one_mul] at hmul
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨τ, h1, h2⟩ := hev.exists
  exact ⟨q + τ • g_v, h1, h2⟩

private lemma exists_local_openErgoregion_connected_nbhd3
    (S : RotatingDegenerateVacuumExterior4)
    {q : Vec3} (hq : q ∈ S.closedErgoregion3) :
    ∃ (V_q : Set Vec3) (y_q : Vec3),
      IsOpen V_q ∧ q ∈ V_q ∧ V_q ⊆ S.Q ∧
      y_q ∈ V_q ∩ S.openErgoregion3 ∧
      IsPreconnected (V_q ∩ S.openErgoregion3) := by
  rcases eq_or_lt_of_le hq.2 with h0 | hpos
  · have hp_erg : spacetimePoint4 0 q ∈ S.ergosurface :=
      ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1, h0.symm⟩
    obtain ⟨δ_x, δ_ϕ, V_q, Ψ_chart, Ξ_chart, hδ_x_pos, hδ_ϕ_pos, hVq_open, hVq_sub, hq_Vq,
      hΨ_cd, _, hmaps_Ψ, hmaps_Ξ, hleft, hright, _, _, hΞ0_eq, _, _, _, _, _, _⟩ :=
      exists_ergosurface_flat_fiber_chart4 S S.isOpen_Q Subset.rfl hp_erg
        (by simpa [spatialProj4_spacetimePoint4] using hq.1)
    have hq_Vq' : q ∈ V_q := by simpa [spatialProj4_spacetimePoint4] using hq_Vq
    let HalfBox : Set Vec4 := {z ∈ flatChartBox4 δ_x δ_ϕ | 0 < z 0}
    have hHalf_conv : Convex ℝ HalfBox := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      have h_at : ∀ μ : Fin 4, (a • z₁ + b • z₂) μ = a * z₁ μ + b * z₂ μ :=
        fun _ => rfl
      have habs_comb : ∀ {u₁ u₂ R : ℝ}, |u₁| < R → |u₂| < R →
          |a * u₁ + b * u₂| < R := by
        intro u₁ u₂ R h1 h2
        rw [abs_lt] at h1 h2 ⊢
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using h2
        · have hb_le1 : b * (-R) ≤ b * u₂ := mul_le_mul_of_nonneg_left (le_of_lt h2.1) hb
          have hb_le2 : b * u₂ ≤ b * R := mul_le_mul_of_nonneg_left (le_of_lt h2.2) hb
          have ha_lt1 : a * (-R) < a * u₁ := mul_lt_mul_of_pos_left h1.1 ha_pos
          have ha_lt2 : a * u₁ < a * R := mul_lt_mul_of_pos_left h1.2 ha_pos
          have hsum_neg : a * (-R) + b * (-R) = -R := by linear_combination -R * hab
          have hsum_pos : a * R + b * R = R := by linear_combination R * hab
          exact ⟨by linarith, by linarith⟩
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [h_at 0]; exact habs_comb hz₁.1.1 hz₂.1.1
      · rw [h_at 1]; exact habs_comb hz₁.1.2.1 hz₂.1.2.1
      · rw [h_at 3]; exact habs_comb hz₁.1.2.2 hz₂.1.2.2
      · rw [h_at 0]
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_add] at hab; subst hab; simpa using hz₂.2
        · nlinarith [hz₁.2, hz₂.2]
    have hHalf_sub : HalfBox ⊆ flatChartBox4 δ_x δ_ϕ := fun _ hz => hz.1
    have himg_eq : V_q ∩ S.openErgoregion3 =
        (fun z => spatialProj4 (Ψ_chart z)) '' HalfBox := by
      ext y
      constructor
      · rintro ⟨hy_Vq, hy_Q, hy_pos⟩
        let py : Vec4 := spacetimePoint4 0 y
        have hpy_Vq : py ∈ stationaryCylinder4 V_q :=
          (mem_stationaryCylinder4_spacetimePoint4 V_q 0 y).mpr hy_Vq
        let z : Vec4 := Ξ_chart py
        have hz_box : z ∈ flatChartBox4 δ_x δ_ϕ := hmaps_Ξ hpy_Vq
        have hz0 : z 0 = killingNorm4 stationaryVec4 S.g py := hΞ0_eq py hpy_Vq
        refine ⟨z, ⟨hz_box, by rw [hz0]; exact hy_pos⟩, ?_⟩
        dsimp [z]; rw [hright py hpy_Vq, spatialProj4_spacetimePoint4]
      · rintro ⟨z, ⟨hz_box, hz0_pos⟩, rfl⟩
        have hpz_Vq : Ψ_chart z ∈ stationaryCylinder4 V_q := hmaps_Ψ hz_box
        have hy_Vq : spatialProj4 (Ψ_chart z) ∈ V_q := hpz_Vq
        have hy_Q : spatialProj4 (Ψ_chart z) ∈ S.Q := hVq_sub hy_Vq
        have hy_Ω : spatialProj4 (Ψ_chart z) ∈ S.Ω₃ := S.Q_sub_Ω₃ hy_Q
        refine ⟨hy_Vq, hy_Q, ?_⟩
        rw [← S.killingNorm_stationary_spacetimePoint4_eq hy_Ω (Ψ_chart z 0),
            spacetimePoint4_eta, ← hΞ0_eq (Ψ_chart z) hpz_Vq, hleft z hz_box]
        exact hz0_pos
    let z_w : Vec4 := ![δ_x / 2, 0, 0, 0]
    have hzw_mem : z_w ∈ HalfBox := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show |δ_x / 2| < δ_x; rw [abs_of_pos (half_pos hδ_x_pos)]; exact half_lt_self hδ_x_pos
      · show |(0 : ℝ)| < δ_x; simpa using hδ_x_pos
      · show |(0 : ℝ)| < δ_ϕ; simpa using hδ_ϕ_pos
      · show 0 < δ_x / 2; exact half_pos hδ_x_pos
    refine ⟨V_q, spatialProj4 (Ψ_chart z_w), hVq_open, hq_Vq', hVq_sub, ?_, ?_⟩
    · rw [himg_eq]; exact ⟨z_w, hzw_mem, rfl⟩
    · rw [himg_eq]
      exact hHalf_conv.isPreconnected.image _
        (contDiff_spatialProj4.continuous.comp_continuousOn (hΨ_cd.continuousOn.mono hHalf_sub))
  · obtain ⟨r, hr_pos, hball⟩ :=
      Metric.isOpen_iff.mp S.isOpen_openErgoregion3 q ⟨hq.1, hpos⟩
    have heq : Metric.ball q r ∩ S.openErgoregion3 = Metric.ball q r :=
      Set.inter_eq_self_of_subset_left hball
    refine ⟨Metric.ball q r, q, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun y hy => (hball hy).1, ?_, ?_⟩
    · rw [heq]; exact Metric.mem_ball_self hr_pos
    · rw [heq]; exact (convex_ball q r).isPreconnected

private lemma bilinForm4_symm_comm
    {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.IsSymm) (x y : Vec4) :
    bilinForm4 M x y = bilinForm4 M y x := by
  unfold bilinForm4
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by rw [hM.apply b a]; ring

/-- Linear-algebraic rank-0 collapse of a `4 × 4` skew-symmetric matrix `F` (`F a c + F c a = 0`)
vanishing on `T₀ = basisVec4 0` and on two mutually `M`-orthogonal strictly spacelike vectors
`v₁, v₂` both `M`-orthogonal to `T₀` (`Radu` eq. `(5.31)`). -/
private lemma skew4_eq_zero_of_null_and_spacelike_pair_ker
    {M F : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsLorentzianMatrix4 M)
    (hF_skew : ∀ a c : Fin 4, F a c + F c a = 0)
    {v₁ v₂ : Vec4}
    (hT_null : quadForm4 M (basisVec4 0) = 0)
    (hv₁_pos : 0 < quadForm4 M v₁) (hv₂_pos : 0 < quadForm4 M v₂)
    (hv12 : bilinForm4 M v₁ v₂ = 0)
    (hTv₁ : bilinForm4 M (basisVec4 0) v₁ = 0)
    (hTv₂ : bilinForm4 M (basisVec4 0) v₂ = 0)
    (hF_T : ∀ a : Fin 4, (∑ c : Fin 4, F a c * basisVec4 0 c) = 0)
    (hF_v₁ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₁ c) = 0)
    (hF_v₂ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₂ c) = 0) :
    ∀ a c : Fin 4, F a c = 0 := by
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
  let T₀ : Vec4 := basisVec4 0
  let e₄ : Vec4 := M⁻¹.mulVec (basisVec4 0)
  have hTe₄ : bilinForm4 M T₀ e₄ = 1 := by
    unfold bilinForm4
    have hmul : ∀ a : Fin 4, (∑ b : Fin 4, M a b * e₄ b) = basisVec4 0 a := by
      intro a
      have := congr_fun (congr_fun hM_mul_inv a) 0
      simpa [e₄, Matrix.mul_apply, Matrix.mulVec, dotProduct, basisVec4_apply, Matrix.one_apply]
        using this
    have hrw : (∑ a : Fin 4, ∑ b : Fin 4, T₀ a * M a b * e₄ b) =
        ∑ a : Fin 4, T₀ a * (∑ b : Fin 4, M a b * e₄ b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hrw]
    simp [hmul, T₀, basisVec4_apply]
  let colVec : Fin 4 → Vec4 := ![T₀, v₁, v₂, e₄]
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ j => colVec j μ
  have hB_ker : ∀ c : Vec4, B.mulVec c = 0 → c = 0 := by
    intro c hc
    have hsum : c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • e₄ = 0 := by
      ext μ
      have hμ := congr_fun hc μ
      simpa [B, colVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc, mul_comm] using hμ
    have hbilin_zero : ∀ w : Vec4,
        c 0 * bilinForm4 M w T₀ + c 1 * bilinForm4 M w v₁ +
        c 2 * bilinForm4 M w v₂ + c 3 * bilinForm4 M w e₄ = 0 := by
      intro w
      have h0 : bilinForm4 M w (c 0 • T₀ + c 1 • v₁ + c 2 • v₂ + c 3 • e₄) = 0 := by
        rw [hsum]; unfold bilinForm4; simp
      rw [← h0]; unfold bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      symm
      calc (∑ a : Fin 4, ∑ b : Fin 4, w a * M a b *
              (c 0 * T₀ b + c 1 * v₁ b + c 2 * v₂ b + c 3 * e₄ b))
          = ∑ a : Fin 4, (c 0 * (∑ b : Fin 4, w a * M a b * T₀ b) +
              c 1 * (∑ b : Fin 4, w a * M a b * v₁ b) +
              c 2 * (∑ b : Fin 4, w a * M a b * v₂ b) +
              c 3 * (∑ b : Fin 4, w a * M a b * e₄ b)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ => by ring
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsymm : ∀ x y : Vec4, bilinForm4 M x y = bilinForm4 M y x :=
      fun x y => bilinForm4_symm_comm hM.symm x y
    have hc3 : c 3 = 0 := by
      have h0 := hbilin_zero T₀
      have hTT : bilinForm4 M T₀ T₀ = 0 := hT_null
      rw [hTT, hTv₁, hTv₂, hTe₄] at h0
      linarith
    have hc1 : c 1 = 0 := by
      have h0 := hbilin_zero v₁
      have hv11 : bilinForm4 M v₁ v₁ = quadForm4 M v₁ := rfl
      rw [hc3, zero_mul, add_zero, hsymm v₁ T₀, hTv₁, hv11, hv12] at h0
      nlinarith
    have hc2 : c 2 = 0 := by
      have h0 := hbilin_zero v₂
      have hv22 : bilinForm4 M v₂ v₂ = quadForm4 M v₂ := rfl
      rw [hc3, hc1, zero_mul, add_zero, hsymm v₂ T₀, hTv₂, hv22] at h0
      nlinarith
    have hc0 : c 0 = 0 := by
      have h0 := congr_fun hsum 0
      simp only [hc1, hc2, hc3, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, T₀, basisVec4_apply, ↓reduceIte, mul_one] at h0
      exact h0
    ext j; fin_cases j <;> assumption
  have huB : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp
      (Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw => by
        have h0 : B.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
        exact sub_eq_zero.mp (hB_ker (v - w) h0))
  have huBt : IsUnit Bᵀ.det := by rw [Matrix.det_transpose]; exact huB
  have hFB_3 : ∀ i j : Fin 4, (Bᵀ * F * B) i j = 0 := by
    have hFB_col : ∀ a : Fin 4, ∀ j : Fin 4, j ≠ 3 → (F * B) a j = 0 := by
      intro a j hj
      fin_cases j
      · dsimp [Matrix.mul_apply, B, colVec, T₀]; exact hF_T a
      · dsimp [Matrix.mul_apply, B, colVec]; exact hF_v₁ a
      · dsimp [Matrix.mul_apply, B, colVec]; exact hF_v₂ a
      · exact False.elim (hj rfl)
    have hskew_BtFB : ∀ i j : Fin 4, (Bᵀ * F * B) i j + (Bᵀ * F * B) j i = 0 := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      calc (∑ c : Fin 4, (∑ a : Fin 4, B a i * F a c) * B c j) +
            (∑ c : Fin 4, (∑ a : Fin 4, B a j * F a c) * B c i)
          = ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * (F a c + F c a) := by
            have h1 : (∑ c : Fin 4, (∑ a : Fin 4, B a i * F a c) * B c j) =
                ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * F a c := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun c _ => by ring
            have h2 : (∑ c : Fin 4, (∑ a : Fin 4, B a j * F a c) * B c i) =
                ∑ a : Fin 4, ∑ c : Fin 4, B a i * B c j * F c a := by
              simp_rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun c _ => by ring
            rw [h1, h2, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hF_skew]
    intro i j
    by_cases hj : j ≠ 3
    · have hmul : (Bᵀ * F * B) i j = ∑ a : Fin 4, B a i * (F * B) a j := by
        rw [Matrix.mul_assoc]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [hmul]
      exact Finset.sum_eq_zero fun a _ => by rw [hFB_col a j hj, mul_zero]
    · push Not at hj; subst hj
      by_cases hi : i ≠ 3
      · have h0 : (Bᵀ * F * B) 3 i = 0 := by
          have hmul : (Bᵀ * F * B) 3 i = ∑ a : Fin 4, B a 3 * (F * B) a i := by
            rw [Matrix.mul_assoc]
            simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [hmul]
          exact Finset.sum_eq_zero fun a _ => by rw [hFB_col a i hi, mul_zero]
        have hs := hskew_BtFB i 3
        linarith
      · push Not at hi; subst hi
        have hs := hskew_BtFB 3 3
        linarith
  have hBtFB_zero : Bᵀ * F * B = 0 := Matrix.ext hFB_3
  have hF_zero : F = 0 := by
    calc F = (Bᵀ⁻¹ * Bᵀ) * F * (B * B⁻¹) := by
          rw [Matrix.nonsing_inv_mul Bᵀ huBt, Matrix.mul_nonsing_inv B huB,
              Matrix.one_mul, Matrix.mul_one]
      _ = Bᵀ⁻¹ * (Bᵀ * F * B) * B⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hBtFB_zero]; simp
  intro a c
  exact congr_fun (congr_fun hF_zero a) c

/-- **Radu eqs. `(5.30)–(5.32)` (`g_p(T, Z) ≠ 0` on the ergosurface `E₀`)**:
if `Z_ext` is a smooth time-independent Killing vector field on a connected open domain
`U_ext = stationaryCylinder4 W_ext ⊆ stationaryCylinder4 S.Q` with `Z_ext · ω^T = 0` on `U_ext`
and `∃ x_pos ∈ U_ext, 0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos`, then at every
ergosurface point `p ∈ S.ergosurface ∩ U_ext` we have `g_p(T, Z_ext) ≠ 0`. -/
private lemma ergosurface_bilin_T_Z_ne_zero4
    (S : RotatingDegenerateVacuumExterior4)
    {W_ext : Set Vec3} {Z_ext : VecField4}
    (hW_open : IsOpen W_ext) (hW_conn : IsConnected W_ext) (hW_sub_Q : W_ext ⊆ S.Q)
    (hZ_kill : IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext))
    (hZ_time : ∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hZ_ω : ∀ x ∈ stationaryCylinder4 W_ext,
      (∑ u : Fin 4, Z_ext x u * twistOneForm4 S.g stationaryVec4 x u) = 0)
    (hx_pos : ∃ x_pos ∈ stationaryCylinder4 W_ext,
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos)
    {p : Vec4} (hp_erg : p ∈ S.ergosurface) (hp_ext : p ∈ stationaryCylinder4 W_ext) :
    bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) ≠ 0 := by
  intro hTZ_zero
  let U_ext : Set Vec4 := stationaryCylinder4 W_ext
  have hU_open : IsOpen U_ext := isOpen_stationaryCylinder4 hW_open
  have hU_conn : IsConnected U_ext := isConnected_stationaryCylinder4 hW_conn
  have hU_sub_Ω : U_ext ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => S.Q_sub_Ω₃ (hW_sub_Q hx)
  have hgU : IsSmoothLorentzianMetric4 S.g U_ext :=
    ⟨hU_open, fun a c => (S.vacuum.smooth a c).mono hU_sub_Ω,
     fun x hx => S.vacuum.lorentzian x (hU_sub_Ω hx)⟩
  have hp_Ω : p ∈ stationaryCylinder4 S.Ω₃ := hU_sub_Ω hp_ext
  let M : Matrix (Fin 4) (Fin 4) ℝ := S.g p
  have hM : IsLorentzianMatrix4 M := S.vacuum.lorentzian p hp_Ω
  have huM : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_lt hM.det_neg)
  have hM_mul_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M huM
  -- Time derivative `∂_0 Z_ext = 0` on `U_ext`
  have hp0_Z : ∀ x ∈ U_ext, ∀ ν : Fin 4, pderiv4 0 (fun y => Z_ext y ν) x = 0 := by
    intro x hx ν
    have hev : (fun s : ℝ => Z_ext (x + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => Z_ext (spacetimePoint4 0 (spatialProj4 x)) ν := by
      filter_upwards with s
      have hsp : x + s • basisVec4 0 = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
        ext μ; cases μ using Fin.cases with
        | zero => simp [spacetimePoint4, basisVec4_apply]
        | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
      rw [hsp, hZ_time (spatialProj4 x) hx (x 0 + s)]
    exact pderiv4_eq_of_hasDerivAt
      ((((hZ_kill.smooth ν).contDiffAt (hU_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero)
      ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
  -- `Z_ext(g(T, T)) = 0` everywhere on `U_ext`
  let f_TT : Vec4 → ℝ := killingNorm4 stationaryVec4 S.g
  have hf_TT_eq : f_TT = fun y => S.g y 0 0 := by
    ext y; simp [f_TT, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
  have hZ_fTT : ∀ x ∈ U_ext, dirDeriv4 f_TT x (Z_ext x) = 0 := by
    intro x hx
    have hlie := hZ_kill.killing x hx 0 0
    unfold lieDerivMetric4 at hlie
    have h1 : (∑ ρ : Fin 4, S.g x ρ 0 * pderiv4 0 (fun y => Z_ext y ρ) x) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z x hx ρ, mul_zero]
    have h2 : (∑ ρ : Fin 4, S.g x 0 ρ * pderiv4 0 (fun y => Z_ext y ρ) x) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z x hx ρ, mul_zero]
    rw [h1, h2, add_zero, add_zero, ← hf_TT_eq] at hlie
    exact hlie
  -- Construct `v₁ = M⁻¹ df`, `v₂ = M⁻¹ ω^T` and deduce `Z_ext p = b • T p`
  let df : Vec4 := fun μ => pderiv4 μ f_TT p
  let om : Vec4 := twistOneForm4 S.g stationaryVec4 p
  let v₁ : Vec4 := M⁻¹.mulVec df
  let v₂ : Vec4 := M⁻¹.mulVec om
  have hbilin_inv : ∀ (α w : Vec4), bilinForm4 M (M⁻¹.mulVec α) w = ∑ μ : Fin 4, α μ * w μ := by
    intro α w
    unfold bilinForm4
    have hcol : ∀ b : Fin 4, (∑ a : Fin 4, (M⁻¹.mulVec α) a * M a b) = α b := by
      intro b
      calc (∑ a : Fin 4, (∑ c : Fin 4, M⁻¹ a c * α c) * M a b)
          = ∑ c : Fin 4, α c * (∑ a : Fin 4, M b a * M⁻¹ a c) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [hM.symm.apply a b]; ring
        _ = α b := by
            have hentry : ∀ c : Fin 4, (∑ a : Fin 4, M b a * M⁻¹ a c) = if b = c then 1 else 0 :=
              fun c => by
                have := congr_fun (congr_fun hM_mul_inv b) c
                simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp [hentry]
    calc (∑ a : Fin 4, ∑ b : Fin 4, (M⁻¹.mulVec α) a * M a b * w b)
        = ∑ b : Fin 4, (∑ a : Fin 4, (M⁻¹.mulVec α) a * M a b) * w b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
      _ = ∑ b : Fin 4, α b * w b := Finset.sum_congr rfl fun b _ => by rw [hcol b]
  have hquad_inv : ∀ α β : Vec4,
      bilinForm4 M (M⁻¹.mulVec α) (M⁻¹.mulVec β) = invBilinForm4 M α β := by
    intro α β
    rw [hbilin_inv]
    unfold invBilinForm4 bilinForm4
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  obtain ⟨horth_df_om, hnorm_eq_om, hpos_om⟩ := S.ergosurface_twist_orth_and_norm_eq hp_erg
  have hv₁_pos : 0 < quadForm4 M v₁ := by
    show 0 < bilinForm4 M v₁ v₁
    rw [hquad_inv]; change 0 < invQuadForm4 M df; linarith
  have hv₂_pos : 0 < quadForm4 M v₂ := by
    show 0 < bilinForm4 M v₂ v₂
    rw [hquad_inv]; exact hpos_om
  have hv12 : bilinForm4 M v₁ v₂ = 0 := by
    rw [hquad_inv]; exact horth_df_om
  have hTv₁ : bilinForm4 M (stationaryVec4 p) v₁ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [stationaryVec4, basisVec4_apply, df, f_TT] using
      S.pderiv4_zero_killingNorm_stationary hp_Ω
  have hTv₂ : bilinForm4 M (stationaryVec4 p) v₂ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [stationaryVec4, basisVec4_apply, om] using
      twistOneForm4_stationary_zero_comp hM.symm
  have hZv₁ : bilinForm4 M (Z_ext p) v₁ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    have h0 := hZ_fTT p hp_ext
    unfold dirDeriv4 at h0
    simpa [df, mul_comm] using h0
  have hZv₂ : bilinForm4 M (Z_ext p) v₂ = 0 := by
    rw [bilinForm4_symm_comm hM.symm, hbilin_inv]
    simpa [om, mul_comm] using hZ_ω p hp_ext
  have hT_ne : stationaryVec4 p ≠ 0 := by
    intro h0; have := congr_fun h0 0; norm_num [stationaryVec4, basisVec4] at this
  obtain ⟨b, hb_eq⟩ :=
    null_orth_spacelike_pair_orth_collinear4 hM hT_ne hp_erg.2 hv₁_pos hv₂_pos hv12
      hTv₁ hTv₂ hTZ_zero hZv₁ hZv₂
  -- Define `Y = Z_ext - b • T`, so `Y(p) = 0`, `Y` is Killing on `U_ext`, and `D Y♭(p) = 0`
  let Y : VecField4 := fun x => Z_ext x - b • stationaryVec4 x
  have hbT_kill : IsKillingField4 (fun x => b • stationaryVec4 x) S.g U_ext :=
    { smooth := fun μ => by
        show ContDiffOn ℝ (⊤ : ℕ∞) (fun _ => b * basisVec4 0 μ) U_ext
        exact contDiffOn_const
      killing := fun x hx a c => by
        have hT := S.stationary_killing.killing x (hU_sub_Ω hx) a c
        unfold lieDerivMetric4 at hT ⊢
        dsimp only [stationaryVec4, Pi.smul_apply, smul_eq_mul] at hT ⊢
        simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hT ⊢
        calc (∑ μ : Fin 4, b * basisVec4 0 μ * pderiv4 μ (fun y => S.g y a c) x)
            = b * (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun y => S.g y a c) x) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun μ _ => by ring
          _ = 0 := by rw [hT, mul_zero] }
  have hY_kill : IsKillingField4 Y S.g U_ext := isKillingField4_sub hU_open hZ_kill hbT_kill
  have hYp_zero : Y p = 0 := sub_eq_zero.mpr hb_eq
  have hp0_Y : ∀ ν : Fin 4, pderiv4 0 (fun y => Y y ν) p = 0 := by
    intro ν
    have hZ_d : DifferentiableAt ℝ (fun y => Z_ext y ν) p :=
      (((hZ_kill.smooth ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
        one_ne_zero
    change pderiv4 0 (fun y => Z_ext y ν - b * basisVec4 0 ν) p = 0
    rw [pderiv4_sub hZ_d (differentiableAt_const _) 0, hp0_Z p hp_ext ν, pderiv4_const, sub_zero]
  let F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a c => covDerivCovec4 S.g Y p a c
  have hY_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun y => Y y ν) p := fun ν =>
    (((hY_kill.smooth ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hg_d : ∀ c ν : Fin 4, DifferentiableAt ℝ (fun y => S.g y c ν) p := fun c ν =>
    (((hgU.smooth c ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hF_eval : ∀ a c : Fin 4,
      F a c = ∑ ν : Fin 4, M c ν * pderiv4 a (fun y => Y y ν) p := by
    intro a c
    show covDerivCovec4 S.g Y p a c = _
    unfold covDerivCovec4 covectorLower4
    have hchr0 : (∑ σ : Fin 4, christoffel4 S.g p σ a c * (∑ μ : Fin 4, S.g p σ μ * Y p μ)) = 0 := by
      simp [hYp_zero]
    rw [hchr0, sub_zero]
    have hsum_p : pderiv4 a (fun y => ∑ ν : Fin 4, S.g y c ν * Y y ν) p =
        ∑ ν : Fin 4, pderiv4 a (fun y => S.g y c ν * Y y ν) p :=
      pderiv4_sum Finset.univ (fun ν _ => (hg_d c ν).fun_mul (hY_d ν)) a
    rw [hsum_p]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pderiv4_mul (hg_d c ν) (hY_d ν) a, show Y p ν = 0 by rw [hYp_zero]; rfl,
        mul_zero, zero_add]
  have hF_skew : ∀ a c : Fin 4, F a c + F c a = 0 := by
    intro a c
    have hlie := hY_kill.killing p hp_ext a c
    unfold lieDerivMetric4 at hlie
    have hdir0 : (∑ μ : Fin 4, Y p μ * pderiv4 μ (fun y => S.g y a c) p) = 0 := by
      simp [hYp_zero]
    rw [hdir0, zero_add] at hlie
    rw [hF_eval a c, hF_eval c a, ← hlie]
    congr 1
    exact Finset.sum_congr rfl fun ν _ =>
      congrArg (· * pderiv4 a (fun y => Y y ν) p) (hM.symm.apply ν c)
  have hF_T : ∀ a : Fin 4, (∑ c : Fin 4, F a c * basisVec4 0 c) = 0 := by
    intro a
    have h0 : F a 0 = 0 := by
      have hs := hF_skew 0 a
      have h0a : F 0 a = 0 := by
        rw [hF_eval 0 a]
        exact Finset.sum_eq_zero fun ν _ => by rw [hp0_Y ν, mul_zero]
      linarith
    simpa [basisVec4_apply] using h0
  -- Helper: if `α` is smooth on `U_ext` and `∑ ν, α y ν * Y y ν = 0` on `U_ext`, then `F · (M⁻¹ α) = 0`
  have hF_orth_of_vanish : ∀ (α : Vec4 → Vec4),
      (∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => α y ν) U_ext) →
      (∀ y ∈ U_ext, (∑ ν : Fin 4, α y ν * Y y ν) = 0) →
      ∀ a : Fin 4, (∑ c : Fin 4, F a c * (M⁻¹.mulVec (α p)) c) = 0 := by
    intro α hα_cd hα_zero a
    have hα_d : ∀ ν : Fin 4, DifferentiableAt ℝ (fun y => α y ν) p := fun ν =>
      (((hα_cd ν).contDiffAt (hU_open.mem_nhds hp_ext)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hev0 : (fun y => ∑ ν : Fin 4, α y ν * Y y ν) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hp_ext] with y hy
      exact hα_zero y hy
    have hp0 : pderiv4 a (fun y => ∑ ν : Fin 4, α y ν * Y y ν) p = 0 := by
      rw [pderiv4_eq_of_eventuallyEq hev0 a, pderiv4_const]
    rw [pderiv4_sum Finset.univ (fun ν _ => (hα_d ν).fun_mul (hY_d ν)) a] at hp0
    have hsum_α : (∑ ν : Fin 4, α p ν * pderiv4 a (fun y => Y y ν) p) = 0 := by
      rw [← hp0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderiv4_mul (hα_d ν) (hY_d ν) a, show Y p ν = 0 by rw [hYp_zero]; rfl,
          mul_zero, zero_add]
    have hM_mulVec : ∀ ν : Fin 4, (∑ c : Fin 4, M c ν * (M⁻¹.mulVec (α p)) c) = α p ν := by
      intro ν
      have h := hbilin_inv (α p) (basisVec4 ν)
      unfold bilinForm4 at h
      simpa [basisVec4_apply, mul_comm] using h
    calc (∑ c : Fin 4, F a c * (M⁻¹.mulVec (α p)) c)
        = ∑ ν : Fin 4, (∑ c : Fin 4, M c ν * (M⁻¹.mulVec (α p)) c) *
            pderiv4 a (fun y => Y y ν) p := by
          simp_rw [hF_eval a, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ ν : Fin 4, α p ν * pderiv4 a (fun y => Y y ν) p :=
          Finset.sum_congr rfl fun ν _ => by rw [hM_mulVec ν]
      _ = 0 := hsum_α
  have hF_v₁ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₁ c) = 0 := by
    refine hF_orth_of_vanish (fun y ν => pderiv4 ν f_TT y)
      (fun ν => contDiffOn_pderiv4_top ν hU_open (by rw [hf_TT_eq]; exact hgU.smooth 0 0))
      (fun y hy => ?_)
    have h1 := hZ_fTT y hy
    have h2 : pderiv4 0 f_TT y = 0 := S.pderiv4_zero_killingNorm_stationary (hU_sub_Ω hy)
    unfold dirDeriv4 at h1
    dsimp [Y]
    calc (∑ ν : Fin 4, pderiv4 ν f_TT y * (Z_ext y ν - b * stationaryVec4 y ν))
        = (∑ ν : Fin 4, Z_ext y ν * pderiv4 ν f_TT y) -
          b * (∑ ν : Fin 4, stationaryVec4 y ν * pderiv4 ν f_TT y) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by
          rw [h1]; simp [stationaryVec4, basisVec4_apply, h2]
  have hF_v₂ : ∀ a : Fin 4, (∑ c : Fin 4, F a c * v₂ c) = 0 := by
    have hTU : IsKillingField4 stationaryVec4 S.g U_ext :=
      ⟨fun μ => (S.stationary_killing.smooth μ).mono hU_sub_Ω,
       fun x hx => S.stationary_killing.killing x (hU_sub_Ω hx)⟩
    refine hF_orth_of_vanish (fun y ν => twistOneForm4 S.g stationaryVec4 y ν)
      (fun ν => contDiffOn_twistOneForm4 hgU hTU ν)
      (fun y hy => ?_)
    have h1 := hZ_ω y hy
    have h2 : twistOneForm4 S.g stationaryVec4 y 0 = 0 :=
      twistOneForm4_stationary_zero_comp (hgU.lorentzian y hy).symm
    dsimp [Y]
    calc (∑ ν : Fin 4, twistOneForm4 S.g stationaryVec4 y ν * (Z_ext y ν - b * stationaryVec4 y ν))
        = (∑ ν : Fin 4, Z_ext y ν * twistOneForm4 S.g stationaryVec4 y ν) -
          b * (∑ ν : Fin 4, stationaryVec4 y ν * twistOneForm4 S.g stationaryVec4 y ν) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun ν _ => by ring
      _ = 0 := by
          rw [h1]; simp [stationaryVec4, basisVec4_apply, h2]
  have hF_zero : ∀ a c : Fin 4, covDerivCovec4 S.g Y p a c = 0 :=
    skew4_eq_zero_of_null_and_spacelike_pair_ker hM hF_skew hp_erg.2 hv₁_pos hv₂_pos
      hv12 hTv₁ hTv₂ hF_T hF_v₁ hF_v₂
  have hzero_kill : IsKillingField4 (fun _ => 0) S.g U_ext :=
    { smooth := fun _ => contDiffOn_const
      killing := fun x _ a c => by unfold lieDerivMetric4; simp [pderiv4_const] }
  have hY_all_zero : ∀ x ∈ U_ext, Y x = 0 :=
    killing_eq_on_connected_of_jet_eq hgU hU_conn.isPreconnected hY_kill hzero_kill hp_ext hYp_zero
      fun a c => by
        rw [hF_zero a c]
        unfold covDerivCovec4 covectorLower4
        simp [pderiv4_const]
  obtain ⟨x_pos, hx_pos_mem, horb_pos⟩ := hx_pos
  have hZ_xpos : Z_ext x_pos = b • stationaryVec4 x_pos :=
    sub_eq_zero.mp (hY_all_zero x_pos hx_pos_mem)
  have horb_zero : orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos = 0 := by
    unfold orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    rw [hZ_xpos]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        stationaryVec4 x_pos μ * S.g x_pos μ ν * (b * stationaryVec4 x_pos ν)) =
        b * (∑ μ : Fin 4, ∑ ν : Fin 4,
          stationaryVec4 x_pos μ * S.g x_pos μ ν * stationaryVec4 x_pos ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    have hpull2 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        (b * stationaryVec4 x_pos μ) * S.g x_pos μ ν * (b * stationaryVec4 x_pos ν)) =
        b ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4,
          stationaryVec4 x_pos μ * S.g x_pos μ ν * stationaryVec4 x_pos ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hpull1, hpull2]
    ring
  linarith

/-- Smooth linear-combination local timelike Killing construction at every `p ∈ S.exteriorDomain`
(`Radu` eqs. `(5.32)–(5.33)`). -/
private lemma locally_timelike_killing_of_ergoregion_ext4
    (S : RotatingDegenerateVacuumExterior4)
    {W_ext : Set Vec3} {Z_ext : VecField4}
    (hW_open : IsOpen W_ext) (hW_conn : IsConnected W_ext) (hW_sub_Q : W_ext ⊆ S.Q)
    (hcl_sub : S.closedErgoregion ⊆ stationaryCylinder4 W_ext)
    (hZ_kill : IsKillingField4 Z_ext S.g (stationaryCylinder4 W_ext))
    (hZ_time : ∀ q ∈ W_ext, ∀ t : ℝ, Z_ext (spacetimePoint4 t q) = Z_ext (spacetimePoint4 0 q))
    (hZ_ω : ∀ x ∈ stationaryCylinder4 W_ext,
      (∑ u : Fin 4, Z_ext x u * twistOneForm4 S.g stationaryVec4 x u) = 0)
    (hx_pos : ∃ x_pos ∈ stationaryCylinder4 W_ext,
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x_pos)
    (hopen_erg : ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z_ext S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_ext S.g x ∧
      Z_ext x ≠ 0) :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0 := by
  have hlin_kill : ∀ (c : ℝ) {V : Set Vec3}, V ⊆ W_ext →
      IsKillingField4 (fun x => stationaryVec4 x + c • Z_ext x) S.g (stationaryCylinder4 V) := by
    intro c V hVW
    have hVΩ : stationaryCylinder4 V ⊆ stationaryCylinder4 S.Ω₃ :=
      fun _ hx => S.Q_sub_Ω₃ (hW_sub_Q (hVW hx))
    have hVU : stationaryCylinder4 V ⊆ stationaryCylinder4 W_ext := fun _ hx => hVW hx
    refine
      { smooth := fun μ =>
          contDiffOn_const.add (contDiffOn_const.mul ((hZ_kill.smooth μ).mono hVU))
        killing := fun x hx a b => ?_ }
    have hT_lie := S.stationary_killing.killing x (hVΩ hx) a b
    have hZ_lie := hZ_kill.killing x (hVU hx) a b
    have hZ_d : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun y => Z_ext y ρ) x := fun ρ =>
      (((hZ_kill.smooth ρ).contDiffAt
        ((isOpen_stationaryCylinder4 hW_open).mem_nhds (hVU hx))).of_le
        (by simp)).differentiableAt one_ne_zero
    have hp_lin : ∀ μ ρ : Fin 4,
        pderiv4 μ (fun y => basisVec4 0 ρ + c * Z_ext y ρ) x =
          c * pderiv4 μ (fun y => Z_ext y ρ) x := by
      intro μ ρ
      rw [pderiv4_add (differentiableAt_const _) ((differentiableAt_const c).fun_mul (hZ_d ρ)) μ,
          pderiv4_const, zero_add, pderiv4_const_mul (hZ_d ρ) c μ]
    unfold lieDerivMetric4 at hT_lie hZ_lie ⊢
    dsimp only [stationaryVec4, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hT_lie ⊢
    simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hT_lie
    simp only [hp_lin]
    calc (∑ μ : Fin 4, (basisVec4 0 μ + c * Z_ext x μ) * pderiv4 μ (fun y => S.g y a b) x) +
          (∑ ρ : Fin 4, S.g x ρ b * (c * pderiv4 a (fun y => Z_ext y ρ) x)) +
          (∑ ρ : Fin 4, S.g x a ρ * (c * pderiv4 b (fun y => Z_ext y ρ) x))
        = (∑ μ : Fin 4, basisVec4 0 μ * pderiv4 μ (fun y => S.g y a b) x) +
          c * ((∑ μ : Fin 4, Z_ext x μ * pderiv4 μ (fun y => S.g y a b) x) +
            (∑ ρ : Fin 4, S.g x ρ b * pderiv4 a (fun y => Z_ext y ρ) x) +
            (∑ ρ : Fin 4, S.g x a ρ * pderiv4 b (fun y => Z_ext y ρ) x)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by rw [hT_lie, hZ_lie, mul_zero, add_zero]
  -- Given `c : ℝ` with `killingNorm4 (T + c • Z_ext) S.g p < 0` at `p ∈ stationaryCylinder4 W_ext`,
  -- slice at `t = 0` to extract an open spatial neighborhood `V ⊆ W_ext` on which `< 0` persists
  have hex_nbhd_of_neg : ∀ {p : Vec4} (hp_W : p ∈ stationaryCylinder4 W_ext) (c : ℝ),
      killingNorm4 (fun x => stationaryVec4 x + c • Z_ext x) S.g p < 0 →
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0 := by
    intro p hp_W c hneg_p
    let K_p : VecField4 := fun x => stationaryVec4 x + c • Z_ext x
    have hK_time : ∀ x ∈ stationaryCylinder4 W_ext,
        killingNorm4 K_p S.g x = killingNorm4 K_p S.g (spacetimePoint4 0 (spatialProj4 x)) := by
      intro x hx
      have hq_Ω : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ (hW_sub_Q hx)
      have hg_t : S.g x = S.g (spacetimePoint4 0 (spatialProj4 x)) := by
        ext μ ν
        let g_t : ℝ → ℝ := fun t => S.g (spacetimePoint4 t (spatialProj4 x)) μ ν
        have hg_hd : ∀ t : ℝ, HasDerivAt g_t 0 t := by
          intro t
          let y_t := spacetimePoint4 t (spatialProj4 x)
          have hyt_Ω : y_t ∈ stationaryCylinder4 S.Ω₃ :=
            (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ t (spatialProj4 x)).mpr hq_Ω
          have hgd : DifferentiableAt ℝ (fun w => S.g w μ ν) y_t :=
            (((S.vacuum.smooth μ ν).contDiffAt
              ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hyt_Ω)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hpt_d : ∀ ρ : Fin 4,
              HasDerivAt (fun s => spacetimePoint4 s (spatialProj4 x) ρ) (stationaryVec4 y_t ρ) t := by
            intro ρ
            cases ρ using Fin.cases with
            | zero =>
              change HasDerivAt (fun s : ℝ => s) 1 t
              exact hasDerivAt_id' t
            | succ i =>
              change HasDerivAt (fun _ : ℝ => spatialProj4 x i) 0 t
              exact hasDerivAt_const t (spatialProj4 x i)
          refine (hasDerivAt_comp_vec4_curve hgd hpt_d).congr_deriv ?_
          have hlie := S.stationary_killing.killing y_t hyt_Ω μ ν
          unfold lieDerivMetric4 at hlie
          dsimp only [stationaryVec4] at hlie ⊢
          simp only [pderiv4_const, mul_zero, Finset.sum_const_zero, add_zero] at hlie
          exact hlie
        have hconst := is_const_of_deriv_eq_zero
          (fun t => (hg_hd t).differentiableAt) (fun t => (hg_hd t).deriv) (x 0) 0
        dsimp [g_t] at hconst
        rwa [spacetimePoint4_eta] at hconst
      have hK_t : K_p x = K_p (spacetimePoint4 0 (spatialProj4 x)) := by
        dsimp [K_p]
        have hZ_t : Z_ext x = Z_ext (spacetimePoint4 0 (spatialProj4 x)) := by
          conv_lhs => rw [← spacetimePoint4_eta x]
          exact hZ_time (spatialProj4 x) hx (x 0)
        rw [hZ_t]; rfl
      unfold killingNorm4 quadForm4 bilinForm4
      rw [hg_t, hK_t]
    let k3 : Vec3 → ℝ := fun y => killingNorm4 K_p S.g (spacetimePoint4 0 y)
    have hk3_cont : ContinuousOn k3 W_ext := by
      unfold k3 killingNorm4 quadForm4 bilinForm4
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      have hmaps_W : MapsTo (spacetimePoint4 0) W_ext (stationaryCylinder4 W_ext) :=
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 W_ext 0 y).mpr hy
      have hK_c : ∀ μ : Fin 4, ContinuousOn (fun y => K_p (spacetimePoint4 0 y) μ) W_ext :=
        fun μ => continuousOn_const.add
          (continuousOn_const.mul (((hZ_kill.smooth μ).continuousOn).comp hpt0.continuousOn hmaps_W))
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hg_c : ContinuousOn (fun y => S.g (spacetimePoint4 0 y) μ ν) W_ext :=
        ((S.vacuum.smooth μ ν).continuousOn).comp hpt0.continuousOn
          fun y hy => S.Q_sub_Ω₃ (hW_sub_Q ((mem_stationaryCylinder4_spacetimePoint4 W_ext 0 y).mpr hy))
      exact ((hK_c μ).mul hg_c).mul (hK_c ν)
    let V : Set Vec3 := {y ∈ W_ext | k3 y < 0}
    have hV_open : IsOpen V := hk3_cont.isOpen_inter_preimage hW_open isOpen_Iio
    have hq_V : spatialProj4 p ∈ V := ⟨hp_W, by dsimp only [k3]; rw [← hK_time p hp_W]; exact hneg_p⟩
    refine ⟨V, K_p, hV_open, (fun _ hy => hW_sub_Q hy.1), hq_V,
      hlin_kill c (fun _ hy => hy.1), fun x hx => ?_⟩
    rw [hK_time x hx.1]
    exact hx.2
  -- Expand `quadForm4 (S.g p) (T p + c • Z_ext p)` for `S.g p` symmetric
  have hquad_lin : ∀ (p : Vec4), p ∈ stationaryCylinder4 S.Q → ∀ (c : ℝ),
      killingNorm4 (fun x => stationaryVec4 x + c • Z_ext x) S.g p =
        killingNorm4 stationaryVec4 S.g p +
        2 * c * bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) +
        c ^ 2 * killingNorm4 Z_ext S.g p := by
    intro p hpQ c
    have hsymm := (S.vacuum.lorentzian p (S.Q_sub_Ω₃ hpQ)).symm
    unfold killingNorm4 quadForm4 bilinForm4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (∑ a : Fin 4, ∑ b : Fin 4,
        (stationaryVec4 p a + c * Z_ext p a) * S.g p a b *
          (stationaryVec4 p b + c * Z_ext p b)) =
        (∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * stationaryVec4 p b) +
        c * (∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * Z_ext p b) +
        c * (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * stationaryVec4 p b) +
        c ^ 2 * (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * Z_ext p b) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have h2 : (∑ a : Fin 4, ∑ b : Fin 4, Z_ext p a * S.g p a b * stationaryVec4 p b) =
        ∑ a : Fin 4, ∑ b : Fin 4, stationaryVec4 p a * S.g p a b * Z_ext p b :=
      bilinForm4_symm_comm hsymm (Z_ext p) (stationaryVec4 p)
    rw [h1, h2]
    ring
  intro p hp_E
  rcases lt_trichotomy (killingNorm4 stationaryVec4 S.g p) 0 with hneg | hzero | hpos
  · -- Outside the closed ergoregion (`g_p(T, T) < 0`): `K_p = T` is locally timelike
    let f3 : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
    have hf3_cont : ContinuousOn f3 S.Q := by
      have heq : f3 = fun y => S.g (spacetimePoint4 0 y) 0 0 := by
        ext y; simp [f3, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      exact ((S.vacuum.smooth 0 0).continuousOn).comp hpt0.continuousOn
        fun y hy => S.Q_sub_Ω₃ ((mem_stationaryCylinder4_spacetimePoint4 S.Q 0 y).mpr hy)
    let V : Set Vec3 := {y ∈ S.Q | f3 y < 0}
    have hV_open : IsOpen V := hf3_cont.isOpen_inter_preimage S.isOpen_Q isOpen_Iio
    have hp_f3 : killingNorm4 stationaryVec4 S.g p = f3 (spatialProj4 p) := by
      dsimp only [f3]
      conv_lhs => rw [← spacetimePoint4_eta p]
      exact S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hp_E) (p 0)
    refine ⟨V, stationaryVec4, hV_open, Set.inter_subset_left, ⟨hp_E, by rwa [← hp_f3]⟩,
      ⟨fun μ => (S.stationary_killing.smooth μ).mono fun _ hx => S.Q_sub_Ω₃ hx.1,
       fun x hx => S.stationary_killing.killing x (S.Q_sub_Ω₃ hx.1)⟩,
      fun x hx => ?_⟩
    conv_lhs => rw [← spacetimePoint4_eta x]
    rw [S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx.1) (x 0)]
    exact hx.2
  · -- On the ergosurface (`g_p(T, T) = 0`): `g_p(T, Z_ext) ≠ 0`, use `(5.32)`
    have hp_cl : p ∈ S.closedErgoregion := ⟨hp_E, le_of_eq hzero.symm⟩
    have hp_W : p ∈ stationaryCylinder4 W_ext := hcl_sub hp_cl
    have hβ_ne : bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p) ≠ 0 :=
      ergosurface_bilin_T_Z_ne_zero4 S hW_open hW_conn hW_sub_Q hZ_kill hZ_time hZ_ω hx_pos
        ⟨hp_E, hzero⟩ hp_W
    let β : ℝ := bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p)
    let γ_Z : ℝ := killingNorm4 Z_ext S.g p
    let c : ℝ := -β / (|γ_Z| + 1)
    refine hex_nbhd_of_neg hp_W c ?_
    rw [hquad_lin p hp_E c, hzero, zero_add]
    change 2 * c * β + c ^ 2 * γ_Z < 0
    have hden_pos : 0 < |γ_Z| + 1 := by positivity
    have hden_ne : |γ_Z| + 1 ≠ 0 := ne_of_gt hden_pos
    have hcalc : 2 * c * β + c ^ 2 * γ_Z =
        (β / (|γ_Z| + 1)) ^ 2 * (γ_Z - 2 * (|γ_Z| + 1)) := by
      dsimp [c]; field_simp [hden_ne]; ring
    rw [hcalc]
    have hq_pos : 0 < (β / (|γ_Z| + 1)) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hβ_ne hden_ne)
    have hfactor_neg : γ_Z - 2 * (|γ_Z| + 1) < 0 := by
      have : γ_Z ≤ |γ_Z| := le_abs_self γ_Z
      have : 0 ≤ |γ_Z| := abs_nonneg γ_Z
      linarith
    nlinarith
  · -- In the open ergoregion (`0 < g_p(T, T)`): `W[T, Z_ext](p) > 0` and `g_p(Z_ext, Z_ext) > 0`, use `(5.33)`
    have hp_cl : p ∈ S.closedErgoregion := ⟨hp_E, le_of_lt hpos⟩
    have hp_W : p ∈ stationaryCylinder4 W_ext := hcl_sub hp_cl
    obtain ⟨hZ_pos, hW_pos, _⟩ := hopen_erg p ⟨hp_E, hpos⟩
    let β : ℝ := bilinForm4 (S.g p) (stationaryVec4 p) (Z_ext p)
    let γ_Z : ℝ := killingNorm4 Z_ext S.g p
    let c : ℝ := -β / γ_Z
    refine hex_nbhd_of_neg hp_W c ?_
    rw [hquad_lin p hp_E c]
    change killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z < 0
    have hγZ_ne : γ_Z ≠ 0 := ne_of_gt hZ_pos
    have hcalc : killingNorm4 stationaryVec4 S.g p + 2 * c * β + c ^ 2 * γ_Z =
        -orbitAreaInvariant4 stationaryVec4 Z_ext S.g p / γ_Z := by
      dsimp [c, β, γ_Z]
      unfold orbitAreaInvariant4
      field_simp [hγZ_ne]
      ring
    rw [hcalc]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hW_pos) hZ_pos

/-- Any nonempty open spatial subset `V_sub ⊆ W_big` of a connected open domain `W_big ⊆ S.Ω₃`
carrying an effective `2π`-periodic Killing flow `(Z, Φ)` contains a moved point `Φ θ x ≠ x`
for every `θ ∈ (0, 2π)`. -/
private lemma exists_nonfixed_in_open_sub_of_effective_flow4
    (S : RotatingDegenerateVacuumExterior4)
    {W_big V_sub : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4}
    (hW_open : IsOpen W_big) (hW_conn : IsConnected W_big) (hW_sub_Ω : W_big ⊆ S.Ω₃)
    (hV_open : IsOpen V_sub) (hV_ne : V_sub.Nonempty) (hV_sub : V_sub ⊆ W_big)
    (hflow : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_big))
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 2 * Real.pi) :
    ∃ x ∈ stationaryCylinder4 V_sub, Φ θ x ≠ x := by
  by_contra hno
  push Not at hno
  obtain ⟨q₀, hq₀⟩ := hV_ne
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hp₀_V : p₀ ∈ stationaryCylinder4 V_sub :=
    (mem_stationaryCylinder4_spacetimePoint4 V_sub 0 q₀).mpr hq₀
  let U_big : Set Vec4 := stationaryCylinder4 W_big
  have hU_open : IsOpen U_big := isOpen_stationaryCylinder4 hW_open
  have hU_conn : IsConnected U_big := isConnected_stationaryCylinder4 hW_conn
  have hU_sub_Ω : U_big ⊆ stationaryCylinder4 S.Ω₃ := fun _ hx => hW_sub_Ω hx
  have hp₀_U : p₀ ∈ U_big := hV_sub hp₀_V
  have hpflow := hflow.toIsPeriodicKillingFlow4
  have hpb_Φ : ∀ x ∈ U_big, pullbackSym2_4 (Φ θ) S.g x = S.g x :=
    (spatial_flow_pullbackMetric3_and_jac_bound S hW_open hW_sub_Ω hpflow).2.2.2.2.1 θ
  have hΦθ_cd : ∀ m : Fin 4, ContDiffOn ℝ 2 (fun x => Φ θ x m) U_big := by
    intro m
    have hin : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => (θ, x)) U_big :=
      contDiffOn_const.prodMk contDiffOn_id
    exact ((hflow.flow_smooth m).comp hin fun x hx => ⟨trivial, hx⟩).of_le (by simp)
  have hev_id : Φ θ =ᶠ[𝓝 p₀] id := by
    filter_upwards [(isOpen_stationaryCylinder4 hV_open).mem_nhds hp₀_V] with x hx
    exact hno x hx
  have hjac_one : jacobianMat4 (Φ θ) p₀ = 1 := by
    ext m b
    unfold jacobianMat4
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hev_m : (fun x : Vec4 => Φ θ x m) =ᶠ[𝓝 p₀] fun x : Vec4 => x m := by
      filter_upwards [hev_id] with x hx; exact congr_fun hx m
    rw [pderiv4_eq_of_eventuallyEq hev_m b, pderiv4_coord]
  have hid_all :=
    isometry_eq_id_on_connected_of_fix_and_jacobian_one4
      S.vacuum.toIsSmoothLorentzianMetric4 hU_open hU_conn.isPreconnected hU_sub_Ω
      hΦθ_cd (fun x hx => hU_sub_Ω (hflow.flow_maps θ x hx)) hpb_Φ
      hp₀_U (hno p₀ hp₀_V) hjac_one
  obtain ⟨x_eff, hx_eff, hne_eff⟩ := hflow.effective_period θ hθ_pos hθ_lt
  exact hne_eff (hid_all x_eff hx_eff)

/-- Time-independence `Z (t, q) = Z (0, q)` deduced from `flow_stationary` and `flow_generator`. -/
private lemma time_indep_of_periodic_killing_flow4
    {W : Set Vec3} {Z : VecField4} {Φ : ℝ → Vec4 → Vec4} {g : Sym2Field4}
    (hflow : IsPeriodicKillingFlow4 Z Φ g (stationaryCylinder4 W)) :
    ∀ q ∈ W, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) := by
  intro q hq t
  let x₀ : Vec4 := spacetimePoint4 0 q
  have hx₀ : x₀ ∈ stationaryCylinder4 W :=
    (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
  have hxt_eq : spacetimePoint4 t q = stationaryFlow4 t x₀ :=
    spacetimePoint4_eq_stationaryFlow4 t q
  have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
    (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
  ext μ
  rw [← hflow.flow_generator (spacetimePoint4 t q) hxt μ,
      ← hflow.flow_generator x₀ hx₀ μ, hxt_eq]
  cases μ using Fin.cases with
  | zero =>
    have hfn : (fun θ => Φ θ (stationaryFlow4 t x₀) 0) = fun θ => Φ θ x₀ 0 + t := by
      ext θ
      rw [hflow.flow_stationary θ t x₀ hx₀]
      simp [stationaryFlow4, add_comm]
    rw [hfn, deriv_add_const]
  | succ i =>
    have hfn : (fun θ => Φ θ (stationaryFlow4 t x₀) i.succ) = fun θ => Φ θ x₀ i.succ := by
      ext θ
      rw [hflow.flow_stationary θ t x₀ hx₀]
      rfl
    rw [hfn]

/-- **Main Continuation Theorem from a Degenerate Collar Convexity Package**
(adapting Radu `arXiv:2609.23872v3`, Theorem 1.2 on the open ergoregion `{g(T, T) > 0}` and the
ergosurface-crossing first step of the proof of Proposition 5.2 across `{g(T, T) = 0}`, p. 53, to a
rotating degenerate `κ = 0` pure-vacuum Killing horizon collar package
`P : DegenerateCollarConvexityPackage4 S`). -/
theorem ergoregion_killing_extension_of_collar_package
    (S : RotatingDegenerateVacuumExterior4)
    (P : DegenerateCollarConvexityPackage4 S) :
    Nonempty (GlobalErgoregionKillingExtension4 S) := by
  -- 1. Zorn-maximal extension & global reach across `S.openErgoregion3` (`H ∩ {g(T, T) > 0} = ∅`)
  obtain ⟨ε₀, hε₀_pos, hH0_conv⟩ := exists_H0_short_T_null_geod_convex_scale S P
  obtain ⟨H, Z, Φ, hfam, hmax⟩ := exists_maximal_ergoregion_extension4 S P hH0_conv
  obtain ⟨_, hW_H_eq⟩ := maximal_ext_disjoint_openErgoregion3 hε₀_pos hfam hmax
  let W₁ : Set Vec3 := P.C_plus ∪ S.openErgoregion3
  have hadm₁ : IsAdmissibleErgoregionKillingExt4 S P W₁ Z Φ := by
    have hadm := hfam.toAdmissible
    rwa [hW_H_eq] at hadm
  have hW₁_open : IsOpen W₁ := hadm₁.W_open
  have hW₁_sub_Q : W₁ ⊆ S.Q := hadm₁.W_sub_Q
  have hpflow₁ : IsPeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W₁) :=
    hadm₁.periodic_flow.toIsPeriodicKillingFlow4
  have hZ_time₁ : ∀ q ∈ W₁, ∀ t : ℝ, Z (spacetimePoint4 t q) = Z (spacetimePoint4 0 q) :=
    time_indep_of_periodic_killing_flow4 hpflow₁
  obtain ⟨_, _, hZ_space₁⟩ := admissible_ext_circularity_and_spacelike S P hadm₁
  obtain ⟨hZ_orb₁, hZ_nz₁⟩ := admissible_ext_orbitArea_pos_and_axis_exclusion S P hadm₁
  -- Verify `Φ` agrees with `S.Φ_col` on `stationaryCylinder4 P.C_plus` and preserves `S.openErgoregion3`
  have hΦ_eq_col : ∀ x ∈ stationaryCylinder4 P.C_plus, ∀ θ : ℝ, Φ θ x = S.Φ_col θ x := by
    have hag_inter : ∀ x ∈ stationaryCylinder4 W₁ ∩ stationaryCylinder4 P.C_plus,
        Z x = S.Z_col x := fun x hx => hadm₁.agrees_on_C_plus x hx.2
    have heq := periodic_killing_flow_eq_on_inter4
      (isOpen_stationaryCylinder4 hW₁_open)
      (isOpen_stationaryCylinder4 P.C_plus_open)
      hpflow₁ P.periodic_C_plus_flow.toIsPeriodicKillingFlow4 hag_inter
    intro x hx θ
    exact (heq x ⟨Or.inl hx, hx⟩ θ).1
  have hΦ_pres_openErg : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 S.openErgoregion3,
      Φ θ x ∈ stationaryCylinder4 S.openErgoregion3 := by
    intro θ x hx
    have hx_W₁ : x ∈ stationaryCylinder4 W₁ := Or.inr hx
    have hp0_Z : ∀ y ∈ stationaryCylinder4 W₁, ∀ ν : Fin 4,
        pderiv4 0 (fun w => Z w ν) y = 0 := by
      intro y hy ν
      have hev : (fun s : ℝ => Z (y + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => Z (spacetimePoint4 0 (spatialProj4 y)) ν := by
        filter_upwards with s
        have hsp : y + s • basisVec4 0 = spacetimePoint4 (y 0 + s) (spatialProj4 y) := by
          ext μ; cases μ using Fin.cases with
          | zero => simp [spacetimePoint4, basisVec4_apply]
          | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
        rw [hsp, hZ_time₁ (spatialProj4 y) hy (y 0 + s)]
      exact pderiv4_eq_of_hasDerivAt
        ((((hpflow₁.killing.smooth ν).contDiffAt
          ((isOpen_stationaryCylinder4 hW₁_open).mem_nhds hy)).of_le
          (by simp)).differentiableAt one_ne_zero)
        ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
    let f_orb : ℝ → ℝ := fun s => S.g (Φ s x) 0 0
    have hf_orb_d : ∀ s : ℝ, HasDerivAt f_orb 0 s := by
      intro s
      let y := Φ s x
      have hy_W₁ : y ∈ stationaryCylinder4 W₁ := hpflow₁.flow_maps s x hx_W₁
      have hy_Ω : y ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hW₁_sub_Q hy_W₁)
      have hg_d : DifferentiableAt ℝ (fun w => S.g w 0 0) y :=
        (((S.vacuum.smooth 0 0).contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hy_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hhd := hasDerivAt_comp_vec4_curve hg_d
        (fun μ => hpflow₁.hasDerivAt_flow (isOpen_stationaryCylinder4 hW₁_open) hx_W₁ s μ)
      refine hhd.congr_deriv ?_
      have hlie := hpflow₁.killing.killing y hy_W₁ 0 0
      unfold lieDerivMetric4 at hlie
      have h1 : (∑ ρ : Fin 4, S.g y ρ 0 * pderiv4 0 (fun w => Z w ρ) y) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z y hy_W₁ ρ, mul_zero]
      have h2 : (∑ ρ : Fin 4, S.g y 0 ρ * pderiv4 0 (fun w => Z w ρ) y) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Z y hy_W₁ ρ, mul_zero]
      rw [h1, h2, add_zero, add_zero] at hlie
      exact hlie
    have hf_const : f_orb θ = f_orb 0 :=
      is_const_of_deriv_eq_zero (fun s => (hf_orb_d s).differentiableAt)
        (fun s => (hf_orb_d s).deriv) θ 0
    have hy_Q : spatialProj4 (Φ θ x) ∈ S.Q := hW₁_sub_Q (hpflow₁.flow_maps θ x hx_W₁)
    refine ⟨hy_Q, ?_⟩
    have hkn_eq : ∀ w ∈ stationaryCylinder4 S.Q,
        killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 w)) = S.g w 0 0 := by
      intro w hw
      have h1 : killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 (spatialProj4 w)) =
          killingNorm4 stationaryVec4 S.g w := by
        conv_rhs => rw [← spacetimePoint4_eta w]
        exact (S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hw) (w 0)).symm
      rw [h1]
      simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
    rw [hkn_eq (Φ θ x) hy_Q]
    dsimp [f_orb] at hf_const
    rw [hf_const, hpflow₁.flow_zero x hx_W₁, ← hkn_eq x hx.1]
    exact hx.2
  -- 2. Connected horizon shell `W_shell` and finite-cover path-connected bridge `K_paths ⊆ P.C_plus`
  obtain ⟨W_shell, q_sh, hW_sh_open, hH_Wsh, hcl_Wsh_sub, hcl_Wsh_cpt, hq_sh_mem, hWsh_Q_conn⟩ :=
    exists_connected_horizon_shell3 S P.W_col'_open P.horizon_sub_W_col'
  have hWsh_Q_sub_Cp : W_shell ∩ S.Q ⊆ P.C_plus := by
    intro q ⟨hq_sh, hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_Wsh_sub (subset_closure hq_sh), hq_Q⟩
  have hq_sh_Cp : q_sh ∈ P.C_plus := hWsh_Q_sub_Cp hq_sh_mem
  let K_erg : Set Vec3 := S.closedErgoregion3 \ (W_shell ∩ S.Q)
  have hK_erg_cpt : IsCompact K_erg :=
    S.isCompact_closedErgoregion3_diff_open hW_sh_open hH_Wsh
  choose V_cov y_cov hV_cov_open hq_V_cov _ hy_cov_mem hV_cov_pre using
    fun (q : K_erg) => exists_local_openErgoregion_connected_nbhd3 S q.2.1
  obtain ⟨F_cov, hF_cov_sub⟩ :=
    hK_erg_cpt.elim_finite_subcover (fun q : K_erg => V_cov q)
      (fun q => hV_cov_open q)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hq_V_cov ⟨q, hq⟩⟩)
  -- Connect every `y_cov i` to a witness `w_cov i ∈ S.openErgoregion3 ∩ P.C_plus` inside `S.openErgoregion3`
  have hex_w_cov : ∀ i : K_erg,
      ∃ w ∈ S.openErgoregion3 ∩ P.C_plus,
        w ∈ connectedComponentIn S.openErgoregion3 (y_cov i) := by
    intro i
    have hy_erg : y_cov i ∈ S.openErgoregion3 := (hy_cov_mem i).2
    by_cases hy_Cp : y_cov i ∈ P.C_plus
    · exact ⟨y_cov i, ⟨hy_erg, hy_Cp⟩, mem_connectedComponentIn hy_erg⟩
    · have hy_not_Cm : y_cov i ∉ P.C_minus := fun hCm =>
        hy_Cp (P.closure_C_minus_sub ⟨subset_closure hCm, hy_erg.1⟩)
      have hy_D0 : y_cov i ∈ collarD0 S P := ⟨⟨hy_erg.1, le_of_lt hy_erg.2⟩, hy_not_Cm⟩
      obtain ⟨hD_pc, w, ⟨hw_D, hw_erg⟩, hw_Cp⟩ := P.component_meets_C_plus (y_cov i) hy_D0
      refine ⟨w, ⟨hw_erg, hw_Cp⟩, ?_⟩
      exact hD_pc.isConnected.isPreconnected.subset_connectedComponentIn
        ⟨mem_connectedComponentIn hy_D0, hy_erg⟩
        Set.inter_subset_right
        ⟨hw_D, hw_erg⟩
  choose w_cov hw_cov_mem hw_cov_comp using hex_w_cov
  obtain ⟨x_ax, hx_ax_Cp, hZcol_ax⟩ := P.axis_in_C_plus
  obtain ⟨x_pos, hx_pos_Cp, _, horb_pos_col⟩ := P.exists_orbit_area_pos_in_C_plus
  let q_ax : Vec3 := spatialProj4 x_ax
  let q_pos : Vec3 := spatialProj4 x_pos
  have hCp_pc : IsPathConnected P.C_plus :=
    P.C_plus_open.isConnected_iff_isPathConnected.mp P.C_plus_connected
  obtain ⟨γ_ax, hγ_ax_in⟩ := hCp_pc.joinedIn q_sh hq_sh_Cp q_ax hx_ax_Cp
  obtain ⟨γ_pos, hγ_pos_in⟩ := hCp_pc.joinedIn q_sh hq_sh_Cp q_pos hx_pos_Cp
  choose γ_w hγ_w_in using
    fun (i : K_erg) => hCp_pc.joinedIn q_sh hq_sh_Cp (w_cov i) (hw_cov_mem i).2
  let K_paths : Set Vec3 :=
    ({q_sh} : Set Vec3) ∪ Set.range γ_ax ∪ Set.range γ_pos ∪
    (⋃ i ∈ F_cov, Set.range (γ_w i))
  have hK_paths_cpt : IsCompact K_paths :=
    (((isCompact_singleton.union (isCompact_range γ_ax.continuous)).union
      (isCompact_range γ_pos.continuous)).union
      (F_cov.isCompact_biUnion fun i _ => isCompact_range (γ_w i).continuous))
  have hK_paths_Cp : K_paths ⊆ P.C_plus := by
    rintro q (((rfl | ⟨t, rfl⟩) | ⟨t, rfl⟩) | hbi)
    · exact hq_sh_Cp
    · exact hγ_ax_in t
    · exact hγ_pos_in t
    · obtain ⟨i, _, ⟨t, rfl⟩⟩ := Set.mem_iUnion₂.mp hbi
      exact hγ_w_in i t
  have hK_paths_pre : IsPreconnected K_paths := by
    have hsub_cc : K_paths ⊆ connectedComponentIn K_paths q_sh := by
      have hq_sh_Kp : q_sh ∈ K_paths := Or.inl (Or.inl (Or.inl rfl))
      have hrange_sub : ∀ {b : Vec3} (γ : Path q_sh b),
          Set.range γ ⊆ K_paths → Set.range γ ⊆ connectedComponentIn K_paths q_sh := by
        intro b γ hsub
        have hpre : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
        have h0 : q_sh ∈ Set.range γ := ⟨0, γ.source⟩
        exact hpre.subset_connectedComponentIn h0 hsub
      rintro q (((rfl | h1) | h2) | hbi)
      · exact mem_connectedComponentIn hq_sh_Kp
      · exact hrange_sub γ_ax (fun _ hx => Or.inl (Or.inl (Or.inr hx))) h1
      · exact hrange_sub γ_pos (fun _ hx => Or.inl (Or.inr hx)) h2
      · obtain ⟨i, hi_F, h3⟩ := Set.mem_iUnion₂.mp hbi
        exact hrange_sub (γ_w i) (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi_F, hx⟩)) h3
    have heq : connectedComponentIn K_paths q_sh = K_paths :=
      Set.Subset.antisymm (connectedComponentIn_subset K_paths q_sh) hsub_cc
    rw [← heq]
    exact isPreconnected_connectedComponentIn
  -- 3. `S¹`-invariant sub-collar `W_col''` containing `W_shell ∪ K_paths` with `closure W_col'' ⊆ P.W_col'`
  let K_base : Set Vec3 := closure W_shell ∪ K_paths
  have hK_base_cpt : IsCompact K_base := hcl_Wsh_cpt.union hK_paths_cpt
  have hK_base_W' : K_base ⊆ P.W_col' :=
    Set.union_subset hcl_Wsh_sub
      (hK_paths_Cp.trans fun q hq => by rw [← P.collar_ext_eq] at hq; exact hq.1)
  let K_swept : Set Vec3 :=
    (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2) ''
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ K_base)
  have hK_swept_cpt : IsCompact K_swept := by
    refine (isCompact_Icc.prod hK_base_cpt).image_of_continuousOn ?_
    exact S.contDiffOn_spatialFlow3_vec.continuousOn.mono
      fun p hp => ⟨trivial, P.W_col'_sub (hK_base_W' hp.2)⟩
  have hK_swept_W' : K_swept ⊆ P.W_col' := by
    rintro _ ⟨⟨α, q⟩, ⟨_, hq⟩, rfl⟩
    exact P.W_col'_flow_invariant α q (hK_base_W' hq)
  choose r_ball hr_ball_pos hball_W' using
    fun (q : K_swept) => Metric.isOpen_iff.mp P.W_col'_open (q : Vec3) (hK_swept_W' q.2)
  obtain ⟨F_ball, hF_ball_sub⟩ :=
    hK_swept_cpt.elim_finite_subcover
      (fun q : K_swept => Metric.ball (q : Vec3) (r_ball q / 2))
      (fun _ => Metric.isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_ball_pos ⟨q, hq⟩))⟩)
  let W₀ : Set Vec3 := ⋃ q ∈ F_ball, Metric.ball (q : Vec3) (r_ball q / 2)
  have hW₀_open : IsOpen W₀ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let K₀_cl : Set Vec3 := ⋃ q ∈ F_ball, Metric.closedBall (q : Vec3) (r_ball q / 2)
  have hK₀_closed : IsClosed K₀_cl :=
    F_ball.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hW₀_sub_K₀ : W₀ ⊆ K₀_cl :=
    Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  have hK₀_sub_W' : K₀_cl ⊆ P.W_col' := by
    refine Set.iUnion₂_subset fun q _ y hy => hball_W' q ?_
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self (hr_ball_pos q))
  have hcl_W₀_sub : closure W₀ ⊆ P.W_col' :=
    (closure_minimal hW₀_sub_K₀ hK₀_closed).trans hK₀_sub_W'
  let W_col'' : Set Vec3 :=
    {q ∈ S.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S.spatialFlow3 α q ∈ W₀}
  obtain ⟨hW_col''_open, hW_col''_sub_W₀, hW_col''_flow⟩ :=
    S.isOpen_flowCore3 hW₀_open ((hW₀_sub_K₀.trans hK₀_sub_W').trans P.W_col'_sub)
  have hcl_W_col''_sub : closure W_col'' ⊆ P.W_col' :=
    (closure_mono hW_col''_sub_W₀).trans hcl_W₀_sub
  have hK_base_in_W'' : K_base ⊆ W_col'' := by
    intro q hq
    refine ⟨P.W_col'_sub (hK_base_W' hq), fun α hα => ?_⟩
    exact hF_ball_sub ⟨(α, q), ⟨hα, hq⟩, rfl⟩
  have hWsh_sub_W'' : W_shell ⊆ W_col'' :=
    subset_closure.trans (Set.subset_union_left.trans hK_base_in_W'')
  have hKpaths_sub_W'' : K_paths ⊆ W_col'' :=
    Set.subset_union_right.trans hK_base_in_W''
  -- 4. Compact-slice `2π`-periodic gluing across `C_slice := S.ergosurface3 \ C_inner`
  let C_inner : Set Vec3 := W_col'' ∩ S.Q
  have hC_inner_open : IsOpen C_inner := hW_col''_open.inter S.isOpen_Q
  have hC_inner_Cp : C_inner ⊆ P.C_plus := by
    intro q ⟨hq_W'', hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_W_col''_sub (subset_closure hq_W''), hq_Q⟩
  have hcl_C_inner_Cp : closure C_inner ∩ S.Q ⊆ P.C_plus := by
    intro q ⟨hq_cl, hq_Q⟩
    rw [← P.collar_ext_eq]
    exact ⟨hcl_W_col''_sub (closure_mono Set.inter_subset_left hq_cl), hq_Q⟩
  let W_orig : Set Vec3 := C_inner ∪ S.openErgoregion3
  have hW_orig_open : IsOpen W_orig := hC_inner_open.union S.isOpen_openErgoregion3
  have hW_orig_W₁ : W_orig ⊆ W₁ :=
    Set.union_subset (hC_inner_Cp.trans Set.subset_union_left) Set.subset_union_right
  have hW_orig_Q : W_orig ⊆ S.Q := hW_orig_W₁.trans hW₁_sub_Q
  have hcyl_orig_W₁ : stationaryCylinder4 W_orig ⊆ stationaryCylinder4 W₁ :=
    fun _ hx => hW_orig_W₁ hx
  have hΦ_maps_C_inner : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 C_inner,
      Φ θ x ∈ stationaryCylinder4 C_inner := by
    intro θ x hx
    have hx_Cp : x ∈ stationaryCylinder4 P.C_plus := hC_inner_Cp hx
    rw [hΦ_eq_col x hx_Cp θ]
    have hx_col : x ∈ stationaryCylinder4 S.W_col := hx.1.1
    show spatialProj4 (S.Φ_col θ x) ∈ W_col'' ∩ S.Q
    rw [S.spatialProj4_Φ_col θ hx_col]
    exact ⟨hW_col''_flow θ (spatialProj4 x) hx.1,
      S.spatialFlow3_preserves_Q_inter_collar θ hx.1.1 hx.2⟩
  have hflow_orig : IsEffectivePeriodicKillingFlow4 Z Φ S.g (stationaryCylinder4 W_orig) :=
    { killing :=
        { smooth := fun μ => (hpflow₁.killing.smooth μ).mono hcyl_orig_W₁
          killing := fun x hx a b => hpflow₁.killing.killing x (hcyl_orig_W₁ hx) a b }
      commutes_stationary := fun x hx =>
        hadm₁.periodic_flow.commutes_stationary x (hcyl_orig_W₁ hx)
      flow_smooth := fun μ =>
        (hpflow₁.flow_smooth μ).mono fun _ hp => ⟨hp.1, hcyl_orig_W₁ hp.2⟩
      flow_maps := fun θ x hx => by
        rcases hx with hxC | hxE
        · exact Or.inl (hΦ_maps_C_inner θ x hxC)
        · exact Or.inr (hΦ_pres_openErg θ x hxE)
      flow_zero := fun x hx => hpflow₁.flow_zero x (hcyl_orig_W₁ hx)
      flow_add := fun θ₁ θ₂ x hx => hpflow₁.flow_add θ₁ θ₂ x (hcyl_orig_W₁ hx)
      flow_stationary := fun θ s x hx => hpflow₁.flow_stationary θ s x (hcyl_orig_W₁ hx)
      flow_generator := fun x hx μ => hpflow₁.flow_generator x (hcyl_orig_W₁ hx) μ
      flow_period := fun x hx => hpflow₁.flow_period x (hcyl_orig_W₁ hx)
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hx_sh, hne⟩ :=
          exists_nonfixed_in_open_sub_of_effective_flow4 S
            P.C_plus_open P.C_plus_connected (P.C_plus_sub_Q.trans S.Q_sub_Ω₃)
            (hW_sh_open.inter S.isOpen_Q) ⟨q_sh, hq_sh_mem⟩ hWsh_Q_sub_Cp
            P.periodic_C_plus_flow h0 h2pi
        have hx_Ci : x ∈ stationaryCylinder4 C_inner := ⟨hWsh_sub_W'' hx_sh.1, hx_sh.2⟩
        refine ⟨x, Or.inl hx_Ci, ?_⟩
        rw [hΦ_eq_col x (hC_inner_Cp hx_Ci) θ]
        exact hne }
  let C_slice : Set Vec3 := S.ergosurface3 \ C_inner
  have hC_slice_cpt : IsCompact C_slice := by
    let K_diff : Set Vec3 := S.closedErgoregion3 \ C_inner
    have hK_diff_cpt : IsCompact K_diff :=
      S.isCompact_closedErgoregion3_diff_open hW_col''_open (hH_Wsh.trans hWsh_sub_W'')
    let f3 : Vec3 → ℝ := fun y => killingNorm4 stationaryVec4 S.g (spacetimePoint4 0 y)
    have hf3_cont : ContinuousOn f3 S.Ω₃ := by
      have heq : f3 = fun y => S.g (spacetimePoint4 0 y) 0 0 := by
        ext y; simp [f3, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
      rw [heq]
      have hpt0 : Continuous (spacetimePoint4 0) :=
        continuous_spacetimePoint4.comp (continuous_const.prodMk continuous_id)
      exact (S.vacuum.smooth 0 0).continuousOn.comp hpt0.continuousOn
        fun y hy => (mem_stationaryCylinder4_spacetimePoint4 S.Ω₃ 0 y).mpr hy
    have hcl_sub : IsClosed (K_diff ∩ f3 ⁻¹' {(0 : ℝ)}) :=
      (hf3_cont.mono fun _ hq => S.Q_sub_Ω₃ hq.1.1).preimage_isClosed_of_isClosed
        hK_diff_cpt.isClosed isClosed_singleton
    have heq_set : C_slice = K_diff ∩ f3 ⁻¹' {(0 : ℝ)} := by
      ext q
      simp only [C_slice, K_diff, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, RotatingDegenerateVacuumExterior4.ergosurface3,
        RotatingDegenerateVacuumExterior4.closedErgoregion3, Set.mem_ofPred, f3]
      constructor
      · rintro ⟨⟨hqQ, h0⟩, hnotC⟩
        exact ⟨⟨⟨hqQ, le_of_eq h0.symm⟩, hnotC⟩, h0⟩
      · rintro ⟨⟨⟨hqQ, _⟩, hnotC⟩, h0⟩
        exact ⟨⟨hqQ, h0⟩, hnotC⟩
    rw [heq_set]
    exact hK_diff_cpt.of_isClosed_subset hcl_sub Set.inter_subset_left
  have hC_slice_Q : C_slice ⊆ S.Q := fun _ hq => hq.1.1
  have hC_slice_cl : C_slice ⊆ closure W_orig := fun q hq =>
    closure_mono Set.subset_union_right (mem_closure_openErgoregion3_of_ergosurface3 S hq.1)
  have hUQ_sub_Ω : stationaryCylinder4 S.Q ⊆ stationaryCylinder4 S.Ω₃ :=
    fun _ hx => S.Q_sub_Ω₃ hx
  have hgQ : IsSmoothLorentzianMetric4 S.g (stationaryCylinder4 S.Q) :=
    ⟨isOpen_stationaryCylinder4 S.isOpen_Q,
     fun a b => (S.vacuum.smooth a b).mono hUQ_sub_Ω,
     fun x hx => S.vacuum.lorentzian x (hUQ_sub_Ω hx)⟩
  have hvacQ : SatisfiesEinsteinVacuum4 S.g (stationaryCylinder4 S.Q) :=
    { open_domain := isOpen_stationaryCylinder4 S.isOpen_Q
      smooth := fun a b => (S.vacuum.smooth a b).mono hUQ_sub_Ω
      lorentzian := fun x hx => S.vacuum.lorentzian x (hUQ_sub_Ω hx)
      ricci_zero := fun x hx => S.vacuum.ricci_zero x (hUQ_sub_Ω hx) }
  have hTQ : IsKillingField4 stationaryVec4 S.g (stationaryCylinder4 S.Q) :=
    ⟨fun μ => (S.stationary_killing.smooth μ).mono hUQ_sub_Ω,
     fun x hx => S.stationary_killing.killing x (hUQ_sub_Ω hx)⟩
  -- Verify `h_loc` for `compact_slice_periodic_killing_extension`
  have h_loc : ∀ q ∈ C_slice, ∃ (W_q : Set Vec3) (Z_q : VecField4),
      IsOpen W_q ∧ q ∈ W_q ∧ W_q ⊆ S.Q ∧
      IsKillingField4 Z_q S.g (stationaryCylinder4 W_q) ∧
      (∀ y ∈ W_q, ∀ t : ℝ, Z_q (spacetimePoint4 t y) = Z_q (spacetimePoint4 0 y)) ∧
      (∀ x ∈ stationaryCylinder4 (W_q ∩ W_orig), Z_q x = Z x) := by
    intro q hq
    by_cases hq_Cp : q ∈ P.C_plus
    · have hcyl_Cp : stationaryCylinder4 P.C_plus ⊆ stationaryCylinder4 W₁ :=
        fun _ hx => Or.inl hx
      exact ⟨P.C_plus, Z, P.C_plus_open, hq_Cp, P.C_plus_sub_Q,
        ⟨fun μ => (hpflow₁.killing.smooth μ).mono hcyl_Cp,
         fun x hx a b => hpflow₁.killing.killing x (hcyl_Cp hx) a b⟩,
        fun y hy t => hZ_time₁ y (Or.inl hy) t,
        fun _ _ => rfl⟩
    · have hq_not_clC : q ∉ closure C_inner := fun hcl =>
        hq_Cp (hcl_C_inner_Cp ⟨hcl, hq.1.1⟩)
      let f_neg : Vec4 → ℝ := fun y => -killingNorm4 stationaryVec4 S.g y
      have hf_neg_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_neg (stationaryCylinder4 S.Q) := by
        have heq : f_neg = fun y => -S.g y 0 0 := by
          ext y; simp [f_neg, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
        rw [heq]; exact (hgQ.smooth 0 0).neg
      have hf_neg_stat : ∀ x ∈ stationaryCylinder4 S.Q,
          dirDeriv4 f_neg x (stationaryVec4 x) = 0 := by
        intro x hx
        have hdir : dirDeriv4 f_neg x (stationaryVec4 x) = pderiv4 0 f_neg x := by
          unfold dirDeriv4 stationaryVec4
          simp [basisVec4_apply]
        rw [hdir]
        dsimp [f_neg]
        rw [pderiv4_neg 0, S.pderiv4_zero_killingNorm_stationary (hUQ_sub_Ω hx), neg_zero]
      have hp_erg : spacetimePoint4 0 q ∈ S.ergosurface :=
        ⟨(mem_stationaryCylinder4_spacetimePoint4 S.Q 0 q).mpr hq.1.1, hq.1.2⟩
      have hf_neg_conv : IsStrictlyTNullConvexAt4 S.g stationaryVec4 f_neg
          (spacetimePoint4 0 q) :=
        S.neg_killingNorm_strict_T_null_convex_on_ergosurface hp_erg
      have hsub_openErg : ∀ y ∈ S.Q,
          f_neg (spacetimePoint4 0 y) < f_neg (spacetimePoint4 0 q) →
          y ∈ S.openErgoregion3 := by
        intro y hy hlt
        dsimp [f_neg] at hlt
        rw [hq.1.2, neg_zero, neg_lt_zero] at hlt
        exact ⟨hy, hlt⟩
      have hcyl_E : stationaryCylinder4 S.openErgoregion3 ⊆ stationaryCylinder4 W₁ :=
        fun _ hx => Or.inr hx
      have hZ_kill_E : IsKillingField4 Z S.g (stationaryCylinder4 S.openErgoregion3) :=
        ⟨fun μ => (hpflow₁.killing.smooth μ).mono hcyl_E,
         fun x hx a b => hpflow₁.killing.killing x (hcyl_E hx) a b⟩
      obtain ⟨W_q_ext, Z_q, hWq_open, hq_Wq, hWq_Q, hZq_kill, hZq_time, _, hZq_ag⟩ :=
        local_killing_extension_of_strict_T_null_convex
          S.isOpen_Q S.isOpen_Q S.isOpen_openErgoregion3 Subset.rfl (fun _ hy => hy.1)
          hvacQ hTQ hq.1.1 hf_neg_cd hf_neg_stat hf_neg_conv hsub_openErg
          hZ_kill_E (fun x hx => hadm₁.periodic_flow.commutes_stationary x (hcyl_E hx))
      let W_q : Set Vec3 := W_q_ext \ closure C_inner
      have hWq_sub_ext : stationaryCylinder4 W_q ⊆ stationaryCylinder4 W_q_ext :=
        fun _ hx => hx.1
      refine ⟨W_q, Z_q, hWq_open.sdiff isClosed_closure, ⟨hq_Wq, hq_not_clC⟩,
        (fun _ hy => hWq_Q hy.1),
        ⟨fun μ => (hZq_kill.smooth μ).mono hWq_sub_ext,
         fun x hx a b => hZq_kill.killing x (hWq_sub_ext hx) a b⟩,
        (fun y hy t => hZq_time y hy.1 t),
        fun x ⟨hx_Wq, hx_orig⟩ => ?_⟩
      rcases hx_orig with hx_Ci | hx_E
      · exact False.elim (hx_Wq.2 (subset_closure hx_Ci))
      · refine hZq_ag x hx_Wq.1 ?_
        dsimp [f_neg]
        rw [hq.1.2, neg_zero, neg_lt_zero]
        have hx_Ω : spatialProj4 x ∈ S.Ω₃ := S.Q_sub_Ω₃ hx_E.1
        conv_rhs => rw [← spacetimePoint4_eta x]
        rw [S.killingNorm_stationary_spacetimePoint4_eq hx_Ω (x 0)]
        exact hx_E.2
  -- Verify `h_inv` for `compact_slice_periodic_killing_extension`
  have h_inv : ∀ (V : Set Vec3) (Z_loc : VecField4),
      IsOpen V → V ⊆ S.Q → C_slice ⊆ V →
      IsKillingField4 Z_loc S.g (stationaryCylinder4 V) →
      (∀ q ∈ V, ∀ t : ℝ, Z_loc (spacetimePoint4 t q) = Z_loc (spacetimePoint4 0 q)) →
      (∀ x ∈ stationaryCylinder4 (V ∩ W_orig), Z_loc x = Z x) →
      ∀ (η : ℝ → Vec3) (T : ℝ), 0 ≤ T →
        η 0 ∈ C_slice →
        (∀ s ∈ Set.Icc 0 T, η s ∈ V) →
        (∀ s ∈ Set.Icc 0 T, ∀ i : Fin 3,
          HasDerivAt (fun u => η u i) (spatialProj4 (Z_loc (spacetimePoint4 0 (η s))) i) s) →
        ∀ s ∈ Set.Icc 0 T, η s ∈ C_slice := by
    intro V Z_loc hV_open hV_Q _ hZloc_kill hZloc_time hZloc_ag η T hT hη0 hη_V hη_ode
    have hUV_open : IsOpen (stationaryCylinder4 V) := isOpen_stationaryCylinder4 hV_open
    have hp0_Zloc : ∀ x ∈ stationaryCylinder4 V, ∀ ν : Fin 4,
        pderiv4 0 (fun w => Z_loc w ν) x = 0 := by
      intro x hx ν
      have hev : (fun s : ℝ => Z_loc (x + s • basisVec4 0) ν) =ᶠ[𝓝 (0 : ℝ)]
          fun _ => Z_loc (spacetimePoint4 0 (spatialProj4 x)) ν := by
        filter_upwards with s
        have hsp : x + s • basisVec4 0 = spacetimePoint4 (x 0 + s) (spatialProj4 x) := by
          ext μ; cases μ using Fin.cases with
          | zero => simp [spacetimePoint4, basisVec4_apply]
          | succ i => simp [spacetimePoint4, spatialProj4, basisVec4_apply]
        rw [hsp, hZloc_time (spatialProj4 x) hx (x 0 + s)]
      exact pderiv4_eq_of_hasDerivAt
        ((((hZloc_kill.smooth ν).contDiffAt (hUV_open.mem_nhds hx)).of_le
          (by simp)).differentiableAt one_ne_zero)
        ((hasDerivAt_const 0 _).congr_of_eventuallyEq hev)
    -- Step A: `g(T, T)(0, η s) = 0` on `[0, T]`
    let g00_η : ℝ → ℝ := fun s => S.g (spacetimePoint4 0 (η s)) 0 0
    have hg00_hd : ∀ s ∈ Set.Icc 0 T, HasDerivAt g00_η 0 s := by
      intro s hs
      let x_s : Vec4 := spacetimePoint4 0 (η s)
      have hxs_V : x_s ∈ stationaryCylinder4 V :=
        (mem_stationaryCylinder4_spacetimePoint4 V 0 (η s)).mpr (hη_V s hs)
      have hxs_Ω : x_s ∈ stationaryCylinder4 S.Ω₃ := S.Q_sub_Ω₃ (hV_Q hxs_V)
      have hg_d : DifferentiableAt ℝ (fun w => S.g w 0 0) x_s :=
        (((S.vacuum.smooth 0 0).contDiffAt
          ((isOpen_stationaryCylinder4 S.isOpen_Ω₃).mem_nhds hxs_Ω)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hpt_hd : ∀ μ : Fin 4,
          HasDerivAt (fun u => spacetimePoint4 0 (η u) μ)
            (spacetimePoint4 0 (spatialProj4 (Z_loc x_s)) μ) s := by
        intro μ
        cases μ using Fin.cases with
        | zero => simpa [spacetimePoint4] using hasDerivAt_const s (0 : ℝ)
        | succ i => simpa [spacetimePoint4] using hη_ode s hs i
      refine (hasDerivAt_comp_vec4_curve hg_d hpt_hd).congr_deriv ?_
      have hlie := hZloc_kill.killing x_s hxs_V 0 0
      unfold lieDerivMetric4 at hlie
      have h1 : (∑ ρ : Fin 4, S.g x_s ρ 0 * pderiv4 0 (fun w => Z_loc w ρ) x_s) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Zloc x_s hxs_V ρ, mul_zero]
      have h2 : (∑ ρ : Fin 4, S.g x_s 0 ρ * pderiv4 0 (fun w => Z_loc w ρ) x_s) = 0 :=
        Finset.sum_eq_zero fun ρ _ => by rw [hp0_Zloc x_s hxs_V ρ, mul_zero]
      rw [h1, h2, add_zero, add_zero] at hlie
      have hp0_g : pderiv4 0 (fun w => S.g w 0 0) x_s = 0 := by
        have heq : (fun w => S.g w 0 0) = killingNorm4 stationaryVec4 S.g := by
          ext w; simp [killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4]
        rw [heq]; exact S.pderiv4_zero_killingNorm_stationary hxs_Ω
      rw [Fin.sum_univ_succ, hp0_g, mul_zero, zero_add] at hlie
      change (∑ ρ : Fin 4,
        spacetimePoint4 0 (spatialProj4 (Z_loc x_s)) ρ * pderiv4 ρ (fun w => S.g w 0 0) x_s) = 0
      rw [Fin.sum_univ_succ]
      dsimp only [spacetimePoint4, Fin.cases_zero, Fin.cases_succ, spatialProj4]
      rw [zero_mul, zero_add]
      exact hlie
    have hg00_zero : ∀ s ∈ Set.Icc 0 T, g00_η s = 0 := by
      intro s hs
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g00_η) (f' := fun _ => (0 : ℝ)) (C := 0)
        (fun u hu => (hg00_hd u hu).hasDerivWithinAt)
        (fun _ _ => by simp)
        (convex_Icc 0 T) (left_mem_Icc.mpr hT) hs
      have hg0 : g00_η 0 = 0 := by
        have h0 := hη0.1.2
        simpa [g00_η, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4] using h0
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hg0] at hmvt
      exact hmvt
    -- Step B: `η s ∉ C_inner` on `[0, T]` via backward collar orbit + `ode_unique_on_Icc`
    let Z₃_loc : VecField3 := fun q => spatialProj4 (Z_loc (spacetimePoint4 0 q))
    have hZ₃_loc_cd : ContDiffOn ℝ (⊤ : ℕ∞) Z₃_loc V := by
      refine contDiffOn_pi.mpr fun i => ?_
      have hpt0 : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) :=
        contDiff_spacetimePoint4.comp (contDiff_const.prodMk contDiff_id)
      exact (hZloc_kill.smooth i.succ).comp hpt0.contDiffOn
        fun q hq => (mem_stationaryCylinder4_spacetimePoint4 V 0 q).mpr hq
    have hη_cont : ContinuousOn η (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun i s hs => (hη_ode s hs i).continuousAt.continuousWithinAt
    intro s₁ hs₁
    refine ⟨⟨hV_Q (hη_V s₁ hs₁), ?_⟩, ?_⟩
    · have h0 := hg00_zero s₁ hs₁
      simpa [g00_η, killingNorm4, quadForm4, bilinForm4, stationaryVec4, basisVec4] using h0
    · intro hs₁_Ci
      let γ_back : ℝ → Vec3 := fun u => S.spatialFlow3 (u - s₁) (η s₁)
      have hγ_back_Ci : ∀ u : ℝ, γ_back u ∈ C_inner := fun u =>
        ⟨hW_col''_flow (u - s₁) (η s₁) hs₁_Ci.1,
         S.spatialFlow3_preserves_Q_inter_collar (u - s₁) hs₁_Ci.1.1 hs₁_Ci.2⟩
      have hγ_back_cont : Continuous γ_back := by
        have hp : ContinuousOn (fun p : ℝ × Vec3 => S.spatialFlow3 p.1 p.2)
            ((Set.univ : Set ℝ) ×ˢ S.W_col) := S.contDiffOn_spatialFlow3_vec.continuousOn
        exact hp.comp_continuous ((continuous_id.sub continuous_const).prodMk continuous_const)
          fun _ => ⟨trivial, hs₁_Ci.1.1⟩
      have hγ_back_ode : ∀ u : ℝ, γ_back u ∈ V →
          ∀ i : Fin 3, HasDerivAt (fun r => γ_back r i) (Z₃_loc (γ_back u) i) u := by
        intro u hu_V i
        have hx1_col : spacetimePoint4 0 (η s₁) ∈ stationaryCylinder4 S.W_col :=
          (mem_stationaryCylinder4_spacetimePoint4 S.W_col 0 (η s₁)).mpr hs₁_Ci.1.1
        have hhd4 := S.periodic_collar_flow.toIsPeriodicKillingFlow4.hasDerivAt_flow
          (isOpen_stationaryCylinder4 S.W_col_open) hx1_col (u - s₁) i.succ
        have hcomp := hhd4.comp u ((hasDerivAt_id u).sub_const s₁)
        rw [mul_one] at hcomp
        refine hcomp.congr_deriv ?_
        let y_u : Vec4 := S.Φ_col (u - s₁) (spacetimePoint4 0 (η s₁))
        have hsp_yu : spatialProj4 y_u = γ_back u := rfl
        have hZcol_time :=
          time_indep_of_periodic_killing_flow4 S.periodic_collar_flow.toIsPeriodicKillingFlow4
        have hZcol_eq : S.Z_col y_u = S.Z_col (spacetimePoint4 0 (γ_back u)) := by
          conv_lhs => rw [← spacetimePoint4_eta y_u]
          rw [hsp_yu]
          exact hZcol_time (γ_back u) (hγ_back_Ci u).1.1 (y_u 0)
        have hpt_inter : spacetimePoint4 0 (γ_back u) ∈
            stationaryCylinder4 (V ∩ W_orig) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr ⟨hu_V, Or.inl (hγ_back_Ci u)⟩
        have hpt_Cp : spacetimePoint4 0 (γ_back u) ∈ stationaryCylinder4 P.C_plus :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 _).mpr (hC_inner_Cp (hγ_back_Ci u))
        have hZ_eq : S.Z_col (spacetimePoint4 0 (γ_back u)) =
            Z_loc (spacetimePoint4 0 (γ_back u)) := by
          rw [← hadm₁.agrees_on_C_plus _ hpt_Cp, ← hZloc_ag _ hpt_inter]
        show S.Z_col y_u i.succ = Z_loc (spacetimePoint4 0 (γ_back u)) i.succ
        rw [hZcol_eq, hZ_eq]
      let A_eq : Set ℝ := {s ∈ Set.Icc 0 s₁ | ∀ u ∈ Set.Icc s s₁, η u = γ_back u}
      have hs₁_A : s₁ ∈ A_eq := by
        refine ⟨⟨hs₁.1, le_rfl⟩, fun u hu => ?_⟩
        have hus : u = s₁ := le_antisymm hu.2 hu.1
        subst hus
        dsimp [γ_back]
        rw [sub_self, S.spatialFlow3_zero hs₁_Ci.1.1]
      have hA_bdd : BddBelow A_eq := ⟨0, fun _ hs => hs.1.1⟩
      let s_star : ℝ := sInf A_eq
      have hs_star_Icc : s_star ∈ Set.Icc 0 s₁ :=
        ⟨le_csInf ⟨s₁, hs₁_A⟩ fun _ hs => hs.1.1, csInf_le hA_bdd hs₁_A⟩
      have hs_star_A : s_star ∈ A_eq := by
        refine ⟨hs_star_Icc, fun u hu => ?_⟩
        rcases lt_or_eq_of_le hu.1 with hgt | heq_u
        · obtain ⟨s', hs'_A, hs'_lt⟩ := (csInf_lt_iff hA_bdd ⟨s₁, hs₁_A⟩).mp hgt
          exact hs'_A.2 u ⟨le_of_lt hs'_lt, hu.2⟩
        · rw [← heq_u]
          rcases eq_or_lt_of_le hs_star_Icc.2 with heq_s₁ | hlt_s₁
          · rw [heq_s₁]
            exact hs₁_A.2 s₁ ⟨le_rfl, le_rfl⟩
          · have hsub_Ioo : ∀ r ∈ Set.Ioo s_star s₁, η r = γ_back r := by
              intro r hr
              obtain ⟨s', hs'_A, hs'_lt⟩ := (csInf_lt_iff hA_bdd ⟨s₁, hs₁_A⟩).mp hr.1
              exact hs'_A.2 r ⟨le_of_lt hs'_lt, le_of_lt hr.2⟩
            ext i
            have hmem_cl : s_star ∈ closure (Set.Ioo s_star s₁) := by
              rw [closure_Ioo (ne_of_lt hlt_s₁)]
              exact ⟨le_rfl, le_of_lt hlt_s₁⟩
            have hη_ca : ContinuousWithinAt (fun r => η r i) (Set.Icc 0 T) s_star :=
              ((continuous_apply i).comp_continuousOn hη_cont) s_star
                ⟨hs_star_Icc.1, le_trans hs_star_Icc.2 hs₁.2⟩
            have hIoo_sub : Set.Ioo s_star s₁ ⊆ Set.Icc 0 T :=
              fun r hr => ⟨le_trans hs_star_Icc.1 (le_of_lt hr.1),
                le_trans (le_of_lt hr.2) hs₁.2⟩
            have ht1 : Filter.Tendsto (fun r => η r i) (𝓝[Set.Ioo s_star s₁] s_star)
                (𝓝 (η s_star i)) :=
              hη_ca.mono hIoo_sub
            have ht2 : Filter.Tendsto (fun r => η r i) (𝓝[Set.Ioo s_star s₁] s_star)
                (𝓝 (γ_back s_star i)) := by
              refine (((continuous_apply i).comp hγ_back_cont).continuousAt.tendsto.mono_left
                nhdsWithin_le_nhds).congr' ?_
              filter_upwards [self_mem_nhdsWithin] with r hr
              exact (congr_fun (hsub_Ioo r hr) i).symm
            have : (𝓝[Set.Ioo s_star s₁] s_star).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
            exact tendsto_nhds_unique ht1 ht2
      have hs_star_zero : s_star = 0 := by
        by_contra hne0
        have hs_pos : 0 < s_star := lt_of_le_of_ne hs_star_Icc.1 (Ne.symm hne0)
        have hγ_s_V : γ_back s_star ∈ V := by
          rw [← hs_star_A.2 s_star ⟨le_rfl, hs_star_Icc.2⟩]
          exact hη_V s_star ⟨hs_star_Icc.1, le_trans hs_star_Icc.2 hs₁.2⟩
        obtain ⟨r_b, hr_b_pos, hball_γ⟩ :=
          Metric.isOpen_iff.mp (hV_open.preimage hγ_back_cont) s_star hγ_s_V
        let δ : ℝ := min (s_star / 2) (r_b / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hs_pos) (half_pos hr_b_pos)
        have hsub_T : Set.Icc (s_star - δ) s_star ⊆ Set.Icc 0 T := by
          intro u hu
          have : δ ≤ s_star / 2 := min_le_left _ _
          exact ⟨by linarith [hu.1], le_trans hu.2 (le_trans hs_star_Icc.2 hs₁.2)⟩
        have hγ_in_V : ∀ u ∈ Set.Icc (s_star - δ) s_star, γ_back u ∈ V := by
          intro u hu
          apply hball_γ
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hu.2])]
          have : δ ≤ r_b / 2 := min_le_right _ _
          linarith [hu.1]
        have huniq := ode_unique_on_Icc (U := V) (F := Z₃_loc) hV_open
          (hZ₃_loc_cd.of_le (by simp))
          (t₀ := s_star) ⟨by linarith, le_rfl⟩
          (fun u hu => hη_V u (hsub_T hu))
          hγ_in_V
          (fun u hu => hη_ode u (hsub_T hu))
          (fun u hu => hγ_back_ode u (hγ_in_V u hu))
          (hs_star_A.2 s_star ⟨le_rfl, hs_star_Icc.2⟩)
        have hprev_A : s_star - δ ∈ A_eq := by
          have : δ ≤ s_star / 2 := min_le_left _ _
          refine ⟨⟨by linarith, by linarith [hs_star_Icc.2]⟩, fun u hu => ?_⟩
          rcases le_or_gt u s_star with hle | hgt
          · exact huniq u ⟨hu.1, hle⟩
          · exact hs_star_A.2 u ⟨le_of_lt hgt, hu.2⟩
        have hle := csInf_le hA_bdd hprev_A
        linarith
      have hη0_eq : η 0 = γ_back 0 := by
        have hA0 : (0 : ℝ) ∈ A_eq := hs_star_zero ▸ hs_star_A
        exact hA0.2 0 ⟨le_rfl, hs₁.1⟩
      exact hη0.2 (hη0_eq ▸ hγ_back_Ci 0)
  obtain ⟨W_tube, Z_2, Φ_2, hW_tube_open, hC_slice_tube, hW_tube_Q, hflow_2,
    _, hag_orig, _, _⟩ :=
    compact_slice_periodic_killing_extension
      S.isOpen_Q hW_orig_open hW_orig_Q S.isOpen_Q Subset.rfl
      hC_slice_cpt hC_slice_Q hC_slice_cl hgQ hflow_orig h_loc h_inv
  -- 5. Connected component `W_ext := connectedComponentIn (W_orig ∪ W_tube) q_sh` and `W_col' := W_shell`
  let W_2 : Set Vec3 := W_orig ∪ W_tube
  have hW_2_open : IsOpen W_2 := hW_orig_open.union hW_tube_open
  have hW_2_Q : W_2 ⊆ S.Q := Set.union_subset hW_orig_Q hW_tube_Q
  have hq_sh_Ci : q_sh ∈ C_inner := ⟨hWsh_sub_W'' hq_sh_mem.1, hq_sh_mem.2⟩
  have hq_sh_W2 : q_sh ∈ W_2 := Or.inl (Or.inl hq_sh_Ci)
  let W_ext : Set Vec3 := connectedComponentIn W_2 q_sh
  have hW_ext_open : IsOpen W_ext := hW_2_open.connectedComponentIn
  have hW_ext_conn : IsConnected W_ext :=
    ⟨⟨q_sh, mem_connectedComponentIn hq_sh_W2⟩, isPreconnected_connectedComponentIn⟩
  have hW_ext_sub_W2 : W_ext ⊆ W_2 := connectedComponentIn_subset W_2 q_sh
  have hW_ext_sub_Q : W_ext ⊆ S.Q := hW_ext_sub_W2.trans hW_2_Q
  have hWsh_Q_sub_ext : W_shell ∩ S.Q ⊆ W_ext :=
    hWsh_Q_conn.isPreconnected.subset_connectedComponentIn hq_sh_mem
      (fun _ hq => Or.inl (Or.inl ⟨hWsh_sub_W'' hq.1, hq.2⟩))
  have hKpaths_sub_ext : K_paths ⊆ W_ext :=
    hK_paths_pre.subset_connectedComponentIn (Or.inl (Or.inl (Or.inl rfl)))
      (fun q hq => Or.inl (Or.inl ⟨hKpaths_sub_W'' hq, hK_paths_Cp hq |> P.C_plus_sub_Q⟩))
  have hopenErg_sub_ext : S.openErgoregion3 ⊆ W_ext := by
    intro y hy
    by_cases hy_sh : y ∈ W_shell ∩ S.Q
    · exact hWsh_Q_sub_ext hy_sh
    · have hy_K : y ∈ K_erg := ⟨⟨hy.1, le_of_lt hy.2⟩, hy_sh⟩
      obtain ⟨i, hi_F, hy_Vi⟩ := Set.mem_iUnion₂.mp (hF_cov_sub hy_K)
      have hw_ext : w_cov i ∈ connectedComponentIn W_2 q_sh :=
        hKpaths_sub_ext (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi_F, ⟨1, (γ_w i).target⟩⟩))
      have hcc_sub_W2 : connectedComponentIn S.openErgoregion3 (y_cov i) ⊆ W_2 :=
        (connectedComponentIn_subset S.openErgoregion3 (y_cov i)).trans
          (Set.subset_union_right.trans Set.subset_union_left)
      show y ∈ connectedComponentIn W_2 q_sh
      rw [connectedComponentIn_eq hw_ext]
      have hy_cc : y ∈ connectedComponentIn S.openErgoregion3 (y_cov i) :=
        (hV_cov_pre i).subset_connectedComponentIn (hy_cov_mem i) Set.inter_subset_right ⟨hy_Vi, hy⟩
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (hw_cov_comp i) hcc_sub_W2 hy_cc
  have hclErg3_sub_ext : S.closedErgoregion3 ⊆ W_ext := by
    intro q hq
    rcases eq_or_lt_of_le hq.2 with h0 | hpos
    · have hq_W2 : q ∈ W_2 := by
        by_cases hCi : q ∈ C_inner
        · exact Or.inl (Or.inl hCi)
        · exact Or.inr (hC_slice_tube ⟨⟨hq.1, h0.symm⟩, hCi⟩)
      obtain ⟨r_q, hr_q_pos, hball_q⟩ := Metric.isOpen_iff.mp hW_2_open q hq_W2
      have hcl_E : q ∈ closure S.openErgoregion3 :=
        mem_closure_openErgoregion3_of_ergosurface3 S ⟨hq.1, h0.symm⟩
      obtain ⟨y, hy_E, hdist_y⟩ := Metric.mem_closure_iff.mp hcl_E r_q hr_q_pos
      have hy_ball : y ∈ Metric.ball q r_q := by rw [Metric.mem_ball, dist_comm]; exact hdist_y
      have hy_ext : y ∈ connectedComponentIn W_2 q_sh := hopenErg_sub_ext hy_E
      show q ∈ connectedComponentIn W_2 q_sh
      rw [connectedComponentIn_eq hy_ext]
      exact (convex_ball q r_q).isPreconnected.subset_connectedComponentIn
        hy_ball hball_q (Metric.mem_ball_self hr_q_pos)
    · exact hopenErg_sub_ext ⟨hq.1, hpos⟩
  have hclErg4_sub_ext : S.closedErgoregion ⊆ stationaryCylinder4 W_ext := by
    intro x ⟨hx_E, hx_nn⟩
    apply hclErg3_sub_ext
    refine ⟨hx_E, ?_⟩
    rw [← S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx_E) (x 0), spacetimePoint4_eta]
    exact hx_nn
  -- `Φ_2`-invariance of `stationaryCylinder4 W_ext` via connected orbit images in `W_2`
  have hΦ2_maps_ext : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_ext,
      Φ_2 θ x ∈ stationaryCylinder4 W_ext := by
    intro θ x hx
    have hx_W2 : x ∈ stationaryCylinder4 W_2 := hW_ext_sub_W2 hx
    let orb3 : ℝ → Vec3 := fun s => spatialProj4 (Φ_2 s x)
    have horb3_cont : Continuous orb3 := by
      refine continuous_pi fun i => ?_
      have hcd := hflow_2.flow_smooth i.succ
      exact (hcd.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun s => ⟨trivial, hx_W2⟩)
    have horb3_W2 : ∀ s : ℝ, orb3 s ∈ W_2 := fun s => hflow_2.flow_maps s x hx_W2
    have h0_eq : orb3 0 = spatialProj4 x := by
      dsimp [orb3]; rw [hflow_2.flow_zero x hx_W2]
    let I_seg : Set ℝ := Set.uIcc 0 θ
    have hpre_img : IsPreconnected (orb3 '' I_seg) :=
      isPreconnected_uIcc.image orb3 horb3_cont.continuousOn
    have hx_cc : spatialProj4 x ∈ connectedComponentIn W_2 q_sh := hx
    show spatialProj4 (Φ_2 θ x) ∈ connectedComponentIn W_2 q_sh
    rw [connectedComponentIn_eq hx_cc]
    exact hpre_img.subset_connectedComponentIn
      ⟨0, Set.left_mem_uIcc, h0_eq⟩
      (by rintro _ ⟨s, _, rfl⟩; exact horb3_W2 s)
      ⟨θ, Set.right_mem_uIcc, rfl⟩
  have hcyl_ext_W2 : stationaryCylinder4 W_ext ⊆ stationaryCylinder4 W_2 :=
    fun _ hx => hW_ext_sub_W2 hx
  have hflow_ext : IsEffectivePeriodicKillingFlow4 Z_2 Φ_2 S.g (stationaryCylinder4 W_ext) :=
    { killing :=
        { smooth := fun μ => (hflow_2.killing.smooth μ).mono hcyl_ext_W2
          killing := fun x hx a b => hflow_2.killing.killing x (hcyl_ext_W2 hx) a b }
      commutes_stationary := fun x hx => hflow_2.commutes_stationary x (hcyl_ext_W2 hx)
      flow_smooth := fun μ => (hflow_2.flow_smooth μ).mono fun _ hp => ⟨hp.1, hcyl_ext_W2 hp.2⟩
      flow_maps := hΦ2_maps_ext
      flow_zero := fun x hx => hflow_2.flow_zero x (hcyl_ext_W2 hx)
      flow_add := fun θ₁ θ₂ x hx => hflow_2.flow_add θ₁ θ₂ x (hcyl_ext_W2 hx)
      flow_stationary := fun θ s x hx => hflow_2.flow_stationary θ s x (hcyl_ext_W2 hx)
      flow_generator := fun x hx μ => hflow_2.flow_generator x (hcyl_ext_W2 hx) μ
      flow_period := fun x hx => hflow_2.flow_period x (hcyl_ext_W2 hx)
      effective_period := fun θ h0 h2pi => by
        obtain ⟨x, hx_sh, hne⟩ :=
          exists_nonfixed_in_open_sub_of_effective_flow4 S
            P.C_plus_open P.C_plus_connected (P.C_plus_sub_Q.trans S.Q_sub_Ω₃)
            (hW_sh_open.inter S.isOpen_Q) ⟨q_sh, hq_sh_mem⟩ hWsh_Q_sub_Cp
            P.periodic_C_plus_flow h0 h2pi
        have hx_ext : x ∈ stationaryCylinder4 W_ext := hWsh_Q_sub_ext hx_sh
        have hx_orig : x ∈ stationaryCylinder4 W_orig :=
          Or.inl ⟨hWsh_sub_W'' hx_sh.1, hx_sh.2⟩
        refine ⟨x, hx_ext, ?_⟩
        rw [(hag_orig x hx_orig).2 θ, hΦ_eq_col x (hWsh_Q_sub_Cp hx_sh) θ]
        exact hne }
  have hag_Wsh : ∀ x ∈ stationaryCylinder4 (W_shell ∩ S.Q), Z_2 x = S.Z_col x := by
    intro x hx
    have hx_orig : x ∈ stationaryCylinder4 W_orig := Or.inl ⟨hWsh_sub_W'' hx.1, hx.2⟩
    rw [(hag_orig x hx_orig).1]
    exact hadm₁.agrees_on_C_plus x (hWsh_Q_sub_Cp hx)
  -- Circularity, `Z_2 · ω^T = 0`, open-ergoregion positivity, and everywhere locally timelike Killing
  have hx_ax_ext : x_ax ∈ stationaryCylinder4 W_ext :=
    hKpaths_sub_ext (Or.inl (Or.inl (Or.inr ⟨1, γ_ax.target⟩)))
  have hx_ax_orig : x_ax ∈ stationaryCylinder4 W_orig :=
    Or.inl ⟨hKpaths_sub_W'' (Or.inl (Or.inl (Or.inr ⟨1, γ_ax.target⟩))), P.C_plus_sub_Q hx_ax_Cp⟩
  have hZ2_ax : Z_2 x_ax = 0 := by
    rw [(hag_orig x_ax hx_ax_orig).1, hadm₁.agrees_on_C_plus x_ax hx_ax_Cp, hZcol_ax]
  obtain ⟨hcirc_ext, hZ2_ω⟩ :=
    papapetrou_circularity_of_zero_point S
      (isOpen_stationaryCylinder4 hW_ext_open)
      (isConnected_stationaryCylinder4 hW_ext_conn).isPreconnected
      (fun _ hx => S.Q_sub_Ω₃ (hW_ext_sub_Q hx))
      hflow_ext.killing hflow_ext.commutes_stationary hx_ax_ext hZ2_ax
  have hx_pos_ext : x_pos ∈ stationaryCylinder4 W_ext :=
    hKpaths_sub_ext (Or.inl (Or.inr ⟨1, γ_pos.target⟩))
  have hx_pos_orig : x_pos ∈ stationaryCylinder4 W_orig :=
    Or.inl ⟨hKpaths_sub_W'' (Or.inl (Or.inr ⟨1, γ_pos.target⟩)), P.C_plus_sub_Q hx_pos_Cp⟩
  have hZ2_xpos : Z_2 x_pos = S.Z_col x_pos := by
    rw [(hag_orig x_pos hx_pos_orig).1, hadm₁.agrees_on_C_plus x_pos hx_pos_Cp]
  have horb_pos_ext : 0 < orbitAreaInvariant4 stationaryVec4 Z_2 S.g x_pos := by
    unfold orbitAreaInvariant4 killingNorm4 at horb_pos_col ⊢
    rw [hZ2_xpos]
    exact horb_pos_col
  have hopen_erg_props : ∀ x ∈ S.openErgoregion,
      0 < killingNorm4 Z_2 S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z_2 S.g x ∧
      Z_2 x ≠ 0 := by
    intro x ⟨hx_E, hx_pos_kn⟩
    have hx_E3 : x ∈ stationaryCylinder4 S.openErgoregion3 := by
      refine ⟨hx_E, ?_⟩
      rw [← S.killingNorm_stationary_spacetimePoint4_eq (S.Q_sub_Ω₃ hx_E) (x 0),
          spacetimePoint4_eta]
      exact hx_pos_kn
    have hZ2_eq : Z_2 x = Z x := (hag_orig x (Or.inr hx_E3)).1
    have hx_W₁ : x ∈ stationaryCylinder4 W₁ := Or.inr hx_E3
    have hnz : Z x ≠ 0 := hZ_nz₁ x hx_W₁ hx_pos_kn
    have hsp : 0 < killingNorm4 Z S.g x := hZ_space₁ x hx_W₁ hnz
    have horb : 0 < orbitAreaInvariant4 stationaryVec4 Z S.g x := hZ_orb₁ x hx_W₁ hnz
    refine ⟨?_, ?_, by rwa [hZ2_eq]⟩
    · unfold killingNorm4 at hsp ⊢; rwa [hZ2_eq]
    · unfold orbitAreaInvariant4 killingNorm4 at horb ⊢; rwa [hZ2_eq]
  have hZ2_time : ∀ q ∈ W_ext, ∀ t : ℝ,
      Z_2 (spacetimePoint4 t q) = Z_2 (spacetimePoint4 0 q) :=
    time_indep_of_periodic_killing_flow4 hflow_ext.toIsPeriodicKillingFlow4
  have hloc_timelike :=
    locally_timelike_killing_of_ergoregion_ext4 S
      hW_ext_open hW_ext_conn hW_ext_sub_Q hclErg4_sub_ext
      hflow_ext.killing hZ2_time hZ2_ω ⟨x_pos, hx_pos_ext, horb_pos_ext⟩ hopen_erg_props
  exact ⟨{
    W_col' := W_shell
    W_ext := W_ext
    Z := Z_2
    Φ := Φ_2
    W_col'_open := hW_sh_open
    W_col'_sub := fun q hq => P.W_col'_sub (hcl_Wsh_sub (subset_closure hq))
    horizon_sub_W_col' := hH_Wsh
    W_ext_open := hW_ext_open
    W_ext_connected := hW_ext_conn
    W_ext_sub_Q := hW_ext_sub_Q
    collar_sub_ext := hWsh_Q_sub_ext
    closed_ergoregion_sub_ext := hclErg4_sub_ext
    periodic_flow := hflow_ext
    agrees_on_collar := hag_Wsh
    circularity := hcirc_ext
    spacelike_and_orbit_area_pos_on_open_ergoregion := hopen_erg_props
    everywhere_locally_timelike_killing := hloc_timelike
  }⟩

end TruthMines.DegenerateErgoregionKillingExtension
