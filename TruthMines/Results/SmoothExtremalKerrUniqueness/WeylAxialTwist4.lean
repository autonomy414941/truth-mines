module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Basic
public import TruthMines.Results.SmoothExtremalKerrUniqueness.OuterAlignedBochnerPackage4

/-!
# Extended Horizon-Collar Axisymmetry, General Twist/Conjugate Pullbacks, & Global Axial Twist `u₃`

Bridges the global exterior rotational symmetry `A : GlobalSmoothExteriorAxisymmetry4 S` across an
open two-sided horizon-collar neighborhood `W_ball = S₀.Ψ₃ '' exteriorBall3 r_ball`
(`max S₀.r_in (1 / 2) < r_ball < 1`, containing `S₀.Q ∪ S₀.horizonSection3`), establishes the
general `4D` diffeomorphism pullback laws for `twistOneForm4` and `weylConjugateOneForm4`, and
integrates `twistOneForm4 S₀.g Z_ext` via `exists_smooth_potential_on_exteriorBall3` to obtain the
global `C^∞` `S¹`-invariant axial Ernst twist potential `u₃ : W_ball → ℝ` with exact Near-Horizon
Extremal Kerr (`NHEK`) horizon profile
`u₃(S₀.Ψ₃ w) = -8 * M ^ 2 * σ_J * k * y_S w / (1 + (y_S w) ^ 2)` (`U_tot = 4 * M ^ 2`, `M > 0`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

/-! ### 1. General `4D` diffeomorphism pullback laws for `twistOneForm4` & `weylConjugateOneForm4` -/

lemma bilinForm4_pullback_mulVec_eq (Φ : Vec4 → Vec4) (G : Sym2Field4) (z u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ G z) u v =
      bilinForm4 (G (Φ z)) ((jacobianMat4 Φ z).mulVec u) ((jacobianMat4 Φ z).mulVec v) := by
  unfold bilinForm4
  simp_rw [pullbackSym2_4_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma isSmoothLorentzianMetric4_pullback_on
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det) :
    IsSmoothLorentzianMetric4 (pullbackSym2_4 Φ g) U_src := by
  refine
    { open_domain := hU_src
      smooth := fun a b => ?_
      lorentzian := fun z hz => ?_ }
  · have hfn : (fun z => pullbackSym2_4 Φ g z a b) = fun z =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ z m a * g (Φ z) m n * jacobianMat4 Φ z n b := by
      ext z; exact pullbackSym2_4_apply Φ g z a b
    rw [hfn]
    have hJ_cd : ∀ m d : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 Φ z m d) U_src := fun m d =>
      contDiffOn_pderiv4_top d hU_src ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd)
    exact ContDiffOn.sum fun m _ => ContDiffOn.sum fun n _ =>
      ((hJ_cd m a).mul ((hg.smooth m n).comp hΦ_cd hΦ_maps)).mul (hJ_cd n b)
  · have hJz_u := hJ_unit z hz
    have hlor := hg.lorentzian (Φ z) (hΦ_maps hz)
    have hmat : pullbackSym2_4 Φ g z =
        (jacobianMat4 Φ z).transpose * g (Φ z) * jacobianMat4 Φ z := rfl
    refine
      { symm := isSymm_pullbackSym2_4 hlor.symm
        det_neg := by
          rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
          nlinarith [hlor.det_neg, sq_pos_of_ne_zero hJz_u.ne_zero]
        timelike_split := by
          obtain ⟨t, ht_quad, ht_orth⟩ := hlor.timelike_split
          refine ⟨(jacobianMat4 Φ z)⁻¹.mulVec t, ?_, ?_⟩
          · unfold quadForm4 at ht_quad ⊢
            rw [bilinForm4_pullback_mulVec_eq, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ hJz_u, Matrix.one_mulVec]
            exact ht_quad
          · intro u hu_orth hu_ne
            have hJu_orth :
                bilinForm4 (g (Φ z)) t ((jacobianMat4 Φ z).mulVec u) = 0 := by
              rw [← hu_orth, bilinForm4_pullback_mulVec_eq, Matrix.mulVec_mulVec,
                Matrix.mul_nonsing_inv _ hJz_u, Matrix.one_mulVec]
            have hJu_ne : (jacobianMat4 Φ z).mulVec u ≠ 0 := by
              intro h0
              apply hu_ne
              have h1 := congr_arg ((jacobianMat4 Φ z)⁻¹).mulVec h0
              rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJz_u,
                Matrix.one_mulVec, Matrix.mulVec_zero] at h1
            unfold quadForm4
            rw [bilinForm4_pullback_mulVec_eq]
            exact ht_orth _ hJu_orth hJu_ne }

lemma isKillingField4_pullback_on
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {X_src X_dst : VecField4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hX_dst : IsKillingField4 X_dst g U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hX_src_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X_src z μ) U_src)
    (hpush : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (X_src z) = X_dst (Φ z)) :
    IsKillingField4 X_src (pullbackSym2_4 Φ g) U_src := by
  refine
    { smooth := hX_src_cd
      killing := fun z hz a b => ?_ }
  let J := jacobianMat4 Φ z
  have hJu := hJ_unit z hz
  have hΦz : Φ z ∈ U_dst := hΦ_maps hz
  have hΦ_d : DifferentiableAt ℝ Φ z :=
    ((hΦ_cd.contDiffAt (hU_src.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hJ_cd : ∀ m d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => jacobianMat4 Φ w m d) U_src :=
    fun m d => contDiffOn_pderiv4_top d hU_src ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd)
  have hJ_d : ∀ m d : Fin 4, DifferentiableAt ℝ (fun w => jacobianMat4 Φ w m d) z := fun m d =>
    (((hJ_cd m d).contDiffAt (hU_src.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hXs_d : ∀ c : Fin 4, DifferentiableAt ℝ (fun w => X_src w c) z := fun c =>
    (((hX_src_cd c).contDiffAt (hU_src.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  have hg_d : ∀ m n : Fin 4, DifferentiableAt ℝ (fun y => g y m n) (Φ z) := fun m n =>
    (((hg.smooth m n).contDiffAt (hg.open_domain.mem_nhds hΦz)).of_le
      (by simp)).differentiableAt one_ne_zero
  have hXd_d : ∀ m : Fin 4, DifferentiableAt ℝ (fun y => X_dst y m) (Φ z) := fun m =>
    (((hX_dst.smooth m).contDiffAt (hg.open_domain.mem_nhds hΦz)).of_le
      (by simp)).differentiableAt one_ne_zero
  -- Differentiate `∑_c jacobianMat4 Φ w m c * X_src w c = X_dst (Φ w) m` at `z`:
  have hpush_deriv : ∀ (d m : Fin 4),
      (∑ c : Fin 4,
        (pderiv4 d (fun w => jacobianMat4 Φ w m c) z * X_src z c +
         J m c * pderiv4 d (fun w => X_src w c) z)) =
      ∑ r : Fin 4, pderiv4 r (fun y => X_dst y m) (Φ z) * J r d := by
    intro d m
    have hev : (fun w => ∑ c : Fin 4, jacobianMat4 Φ w m c * X_src w c) =ᶠ[nhds z]
        fun w => X_dst (Φ w) m := by
      filter_upwards [hU_src.mem_nhds hz] with w hw
      have := congr_fun (hpush w hw) m
      simpa [Matrix.mulVec, dotProduct] using this
    have hlhs := pderiv4_eq_of_eventuallyEq hev d
    rw [pderiv4_sum Finset.univ (fun c _ => (hJ_d m c).fun_mul (hXs_d c)) d] at hlhs
    have hsum_prod :
        (∑ c : Fin 4, pderiv4 d (fun w => jacobianMat4 Φ w m c * X_src w c) z) =
        ∑ c : Fin 4,
          (pderiv4 d (fun w => jacobianMat4 Φ w m c) z * X_src z c +
           J m c * pderiv4 d (fun w => X_src w c) z) :=
      Finset.sum_congr rfl fun c _ => pderiv4_mul (hJ_d m c) (hXs_d c) d
    rw [hsum_prod, pderiv4_comp_vec4 (hXd_d m) hΦ_d d] at hlhs
    exact hlhs
  have hJ_comm : ∀ (m c d : Fin 4),
      pderiv4 c (fun w => jacobianMat4 Φ w m d) z =
        pderiv4 d (fun w => jacobianMat4 Φ w m c) z := fun m c d =>
    pderiv4_comm c d
      (((((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd).contDiffAt
        (hU_src.mem_nhds hz)).of_le (by simp)))
  -- Compute `pderiv4 c (pullbackSym2_4 Φ g · a b) z`:
  have hpb_deriv : ∀ c : Fin 4,
      pderiv4 c (fun w => pullbackSym2_4 Φ g w a b) z =
        ∑ m : Fin 4, ∑ n : Fin 4,
          (pderiv4 c (fun w => jacobianMat4 Φ w m a) z * g (Φ z) m n * J n b +
           J m a * (∑ r : Fin 4, pderiv4 r (fun y => g y m n) (Φ z) * J r c) * J n b +
           J m a * g (Φ z) m n * pderiv4 c (fun w => jacobianMat4 Φ w n b) z) := by
    intro c
    have hfn : (fun w => pullbackSym2_4 Φ g w a b) = fun w =>
        ∑ m : Fin 4, ∑ n : Fin 4,
          jacobianMat4 Φ w m a * g (Φ w) m n * jacobianMat4 Φ w n b := by
      ext w; exact pullbackSym2_4_apply Φ g w a b
    rw [hfn]
    have hgn : ∀ m n : Fin 4, DifferentiableAt ℝ (fun w => g (Φ w) m n) z :=
      fun m n => (hg_d m n).comp z hΦ_d
    rw [pderiv4_sum Finset.univ
      (fun m _ => DifferentiableAt.fun_sum fun n _ =>
        ((hJ_d m a).fun_mul (hgn m n)).fun_mul (hJ_d n b)) c]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv4_sum Finset.univ
      (fun n _ => ((hJ_d m a).fun_mul (hgn m n)).fun_mul (hJ_d n b)) c]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pderiv4_mul ((hJ_d m a).fun_mul (hgn m n)) (hJ_d n b) c,
        pderiv4_mul (hJ_d m a) (hgn m n) c,
        pderiv4_comp_vec4 (hg_d m n) hΦ_d c]
    dsimp only [J]
    ring
  unfold lieDerivMetric4
  simp_rw [hpb_deriv, pullbackSym2_4_apply]
  -- Match with `∑_{m, n} J m a * J n b * lieDerivMetric4 X_dst g (Φ z) m n = 0`:
  have htarget0 :
      (∑ m : Fin 4, ∑ n : Fin 4,
        J m a * J n b * lieDerivMetric4 X_dst g (Φ z) m n) = 0 := by
    simp_rw [hX_dst.killing (Φ z) hΦz, mul_zero, Finset.sum_const_zero]
  have htarget_rew :
      (∑ m : Fin 4, ∑ n : Fin 4,
        J m a * J n b * lieDerivMetric4 X_dst g (Φ z) m n) =
      (∑ m : Fin 4, ∑ n : Fin 4,
        J m a * J n b * ∑ r : Fin 4, X_dst (Φ z) r * pderiv4 r (fun y => g y m n) (Φ z)) +
      (∑ ρ : Fin 4, (∑ n : Fin 4, g (Φ z) ρ n * J n b) *
        (∑ m : Fin 4, pderiv4 m (fun y => X_dst y ρ) (Φ z) * J m a)) +
      (∑ ρ : Fin 4, (∑ m : Fin 4, J m a * g (Φ z) m ρ) *
        (∑ n : Fin 4, pderiv4 n (fun y => X_dst y ρ) (Φ z) * J n b)) := by
    unfold lieDerivMetric4
    simp only [Fin.sum_univ_four]
    ring
  rw [← htarget0, htarget_rew]
  have hXr_eq : ∀ r : Fin 4, X_dst (Φ z) r = ∑ c : Fin 4, J r c * X_src z c := by
    intro r
    have := congr_fun (hpush z hz) r
    simpa [Matrix.mulVec, dotProduct] using this.symm
  simp_rw [hXr_eq, ← hpush_deriv, hJ_comm]
  simp only [Fin.sum_univ_four]
  ring

/-- General open-set pullback law for `twistOneForm4`: under any `C^∞` local diffeomorphism
`Φ : U_src → U_dst` pushing `X_src` forward to a Killing vector field `X_dst` of `g`,
`(Φ^* ω^{X_dst})_a = (det DΦ / |det DΦ|) * ω^{X_src}_a`. -/
lemma pullback_twistOneForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {X_src X_dst : VecField4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hX_dst : IsKillingField4 X_dst g U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hX_src_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X_src z μ) U_src)
    (hpush : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (X_src z) = X_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (∑ σ : Fin 4, J σ a * twistOneForm4 g X_dst (Φ x) σ) =
      (J.det / |J.det|) * twistOneForm4 (pullbackSym2_4 Φ g) X_src x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  have hh_lor : IsSmoothLorentzianMetric4 h U_src :=
    isSmoothLorentzianMetric4_pullback_on hU_src hg hΦ_cd hΦ_maps hJ_unit
  have hXs_kill : IsKillingField4 X_src h U_src :=
    isKillingField4_pullback_on hU_src hg hX_dst hΦ_cd hΦ_maps hJ_unit hX_src_cd hpush
  have hJu : IsUnit J.det := hJ_unit x hx
  have hJ_ne : J.det ≠ 0 := hJu.ne_zero
  have hJ_abs_ne : |J.det| ≠ 0 := abs_ne_zero.mpr hJ_ne
  have hΦx : Φ x ∈ U_dst := hΦ_maps hx
  have hdet_h : (h x).det = J.det ^ 2 * (g (Φ x)).det := by
    change ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsdet_g_pos : 0 < Real.sqrt (-(g (Φ x)).det) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (hg.lorentzian (Φ x) hΦx).det_neg)
  have hsdet_g_ne : Real.sqrt (-(g (Φ x)).det) ≠ 0 := ne_of_gt hsdet_g_pos
  have hsdet_h :
      Real.sqrt (-(h x).det) = |J.det| * Real.sqrt (-(g (Φ x)).det) := by
    have h1 : -(h x).det = J.det ^ 2 * (-(g (Φ x)).det) := by rw [hdet_h]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
  -- 1. Lowered 1-form pullback:
  have hlow_eq : ∀ z ∈ U_src, ∀ b : Fin 4,
      covectorLower4 h X_src z b =
        ∑ μ : Fin 4, jacobianMat4 Φ z μ b * covectorLower4 g X_dst (Φ z) μ := by
    intro z hz b
    unfold covectorLower4 h
    simp_rw [pullbackSym2_4_apply]
    have hlhs :
        (∑ c : Fin 4,
          (∑ m : Fin 4, ∑ n : Fin 4, jacobianMat4 Φ z m b * g (Φ z) m n *
            jacobianMat4 Φ z n c) * X_src z c) =
        ∑ m : Fin 4, jacobianMat4 Φ z m b *
          ∑ n : Fin 4, g (Φ z) m n * ((jacobianMat4 Φ z).mulVec (X_src z)) n := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hlhs, hpush z hz]
  -- 2. Covariant curl pullback via `covDerivCovec4_killing_eq_half_curl`:
  have hcurl_eq : ∀ c d : Fin 4,
      covDerivCovec4 h X_src x c d =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J γ c * J δ d * covDerivCovec4 g X_dst (Φ x) γ δ := by
    intro c d
    rw [covDerivCovec4_killing_eq_half_curl hh_lor hXs_kill hx c d]
    have hXd_flat_cd : ∀ μ : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun w => covectorLower4 g X_dst w μ) U_dst :=
      fun μ => ContDiffOn.sum fun ρ _ => (hg.smooth μ ρ).mul (hX_dst.smooth ρ)
    have hΦ_d : DifferentiableAt ℝ Φ x :=
      ((hΦ_cd.contDiffAt (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
    have hp_low : ∀ p q : Fin 4,
        pderiv4 p (fun z => covectorLower4 h X_src z q) x =
          ∑ μ : Fin 4,
            (pderiv4 p (pderiv4 q (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
             J μ q * ∑ γ : Fin 4, J γ p *
               pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by
      intro p q
      have hev : (fun z => covectorLower4 h X_src z q) =ᶠ[nhds x]
          fun z => ∑ μ : Fin 4, pderiv4 q (fun u => Φ u μ) z *
            covectorLower4 g X_dst (Φ z) μ := by
        filter_upwards [hU_src.mem_nhds hx] with z hz using hlow_eq z hz q
      rw [pderiv4_eq_of_eventuallyEq hev p]
      have hterm_d : ∀ μ : Fin 4,
          DifferentiableAt ℝ (fun z => pderiv4 q (fun u => Φ u μ) z) x ∧
          DifferentiableAt ℝ (fun z => covectorLower4 g X_dst (Φ z) μ) x := by
        intro μ
        have hΦμ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Φ u μ) U_src :=
          (coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd
        have h1 : DifferentiableAt ℝ (pderiv4 q (fun u => Φ u μ)) x :=
          (((contDiffOn_pderiv4_top q hU_src hΦμ_cd).contDiffAt
            (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
        have h2 : DifferentiableAt ℝ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
          (((hXd_flat_cd μ).contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le
            (by simp)).differentiableAt one_ne_zero
        exact ⟨h1, h2.comp x hΦ_d⟩
      rw [pderiv4_sum Finset.univ (fun μ _ => (hterm_d μ).1.fun_mul (hterm_d μ).2) p]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_mul (hterm_d μ).1 (hterm_d μ).2 p]
      have hXdμ_d : DifferentiableAt ℝ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
        (((hXd_flat_cd μ).contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le
          (by simp)).differentiableAt one_ne_zero
      rw [pderiv4_comp_vec4 hXdμ_d hΦ_d p]
      have hcomm_mul :
          (∑ γ : Fin 4, pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x) *
            jacobianMat4 Φ x γ p) =
          ∑ γ : Fin 4, J γ p *
            pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x) :=
        Finset.sum_congr rfl fun γ _ => mul_comm _ _
      rw [hcomm_mul]; rfl
    rw [hp_low c d, hp_low d c]
    have hcomm_Φ : ∀ μ : Fin 4,
        pderiv4 c (pderiv4 d (fun z => Φ z μ)) x =
          pderiv4 d (pderiv4 c (fun z => Φ z μ)) x := fun μ =>
      pderiv4_comm c d
        ((((coordCLM4 μ).contDiff.comp_contDiffOn hΦ_cd).contDiffAt
          (hU_src.mem_nhds hx)).of_le (by simp))
    simp_rw [hcomm_Φ, ← Finset.sum_sub_distrib]
    have hsimp :
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          ((pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ d * ∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
           (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ c * ∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)))) =
        ∑ γ : Fin 4, ∑ δ : Fin 4,
          J γ c * J δ d *
            ((1 / 2 : ℝ) *
              (pderiv4 γ (fun w => covectorLower4 g X_dst w δ) (Φ x) -
               pderiv4 δ (fun w => covectorLower4 g X_dst w γ) (Φ x))) := by
      have hsub : ∀ μ : Fin 4,
          (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ d * ∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
          (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
            J μ c * ∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) =
          (∑ γ : Fin 4, J γ c * J μ d *
            pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
          (∑ δ : Fin 4, J μ c * J δ d *
            pderiv4 δ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by
        intro μ
        have hcancel :
            (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
              J μ d * ∑ γ : Fin 4, J γ c *
                pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
            (pderiv4 d (pderiv4 c (fun z => Φ z μ)) x * covectorLower4 g X_dst (Φ x) μ +
              J μ c * ∑ γ : Fin 4, J γ d *
                pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) =
            J μ d * (∑ γ : Fin 4, J γ c *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) -
            J μ c * (∑ γ : Fin 4, J γ d *
              pderiv4 γ (fun w => covectorLower4 g X_dst w μ) (Φ x)) := by ring
        rw [hcancel]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsub, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
    rw [hsimp]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [← covDerivCovec4_killing_eq_half_curl hg hX_dst hΦx γ δ]
  -- 3. Contract with `leviCivita4` via `sum_leviCivita4_mul_four_eq_det`:
  have hnum_eq :
      (∑ p : Fin 4, h x a p * twistDualVec4 h X_src x p) =
      J.det * ∑ σ : Fin 4, J σ a *
        (∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α) := by
    unfold twistDualVec4
    simp_rw [hlow_eq x hx, hcurl_eq]
    have hh_entry : ∀ p : Fin 4,
        h x a p = ∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p :=
      fun p => pullbackSym2_4_apply Φ g x a p
    simp_rw [hh_entry]
    let Z_low : Fin 4 → ℝ := covectorLower4 g X_dst (Φ x)
    let C_cov : Fin 4 → Fin 4 → ℝ := covDerivCovec4 g X_dst (Φ x)
    have hstep_cd : ∀ p m : Fin 4,
        (∑ c : Fin 4, ∑ d : Fin 4,
          leviCivita4 p m c d * (∑ μ : Fin 4, J μ m * Z_low μ) *
            (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
        (∑ μ : Fin 4, J μ m * Z_low μ) *
          ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ *
            (∑ c : Fin 4, ∑ d : Fin 4, J γ c * J δ d * leviCivita4 p m c d) := by
      intro p m
      set L_m : ℝ := ∑ μ : Fin 4, J μ m * Z_low μ
      have h1 : ∀ c : Fin 4,
          (∑ d : Fin 4,
            leviCivita4 p m c d * L_m *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
          L_m * ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ *
            (J γ c * ∑ d : Fin 4, J δ d * leviCivita4 p m c d) := by
        intro c
        have h2 : ∀ d : Fin 4,
            leviCivita4 p m c d * L_m *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ) =
            ∑ γ : Fin 4, ∑ δ : Fin 4,
              L_m * (C_cov γ δ * (J γ c * (J δ d * leviCivita4 p m c d))) := by
          intro d; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [h2]; rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun δ _ => ?_
        simp only [Finset.mul_sum]
      simp_rw [h1, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let S_cd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun p m γ δ => ∑ c : Fin 4, ∑ d : Fin 4, J γ c * J δ d * leviCivita4 p m c d
    let T_mcd : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun p μ γ δ => ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        J μ m * J γ c * J δ d * leviCivita4 p m c d
    have hstep_m : ∀ p : Fin 4,
        (∑ m : Fin 4,
          (∑ μ : Fin 4, J μ m * Z_low μ) *
            ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ) =
        ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (Z_low μ * C_cov γ δ) * T_mcd p μ γ δ := by
      intro p
      have h1 : ∀ m : Fin 4,
          (∑ μ : Fin 4, J μ m * Z_low μ) *
            (∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ) =
          ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (Z_low μ * C_cov γ δ) * (J μ m * S_cd p m γ δ) := by
        intro m; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [S_cd]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hexp :
        (∑ p : Fin 4,
          (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
          ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            leviCivita4 p m c d *
              (∑ μ : Fin 4, J μ m * Z_low μ) *
              (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
        ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) *
            (∑ p : Fin 4, J α p * T_mcd p μ γ δ) := by
      have h2 : ∀ p : Fin 4,
          (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (Z_low μ * C_cov γ δ) * T_mcd p μ γ δ) =
          ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) * (J α p * T_mcd p μ γ δ) := by
        intro p; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hp_eq :
          (∑ p : Fin 4,
            (∑ σ : Fin 4, ∑ α : Fin 4, J σ a * g (Φ x) σ α * J α p) *
            ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                (∑ μ : Fin 4, J μ m * Z_low μ) *
                (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
          ∑ p : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (J σ a * g (Φ x) σ α * (Z_low μ * C_cov γ δ)) * (J α p * T_mcd p μ γ δ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hm_eq :
            (∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              leviCivita4 p m c d *
                (∑ μ : Fin 4, J μ m * Z_low μ) *
                (∑ γ : Fin 4, ∑ δ : Fin 4, J γ c * J δ d * C_cov γ δ)) =
            ∑ m : Fin 4,
              (∑ μ : Fin 4, J μ m * Z_low μ) *
                ∑ γ : Fin 4, ∑ δ : Fin 4, C_cov γ δ * S_cd p m γ δ :=
          Finset.sum_congr rfl fun m _ => hstep_cd p m
        rw [hm_eq, hstep_m p, h2 p]
      rw [hp_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_
      rw [← Finset.mul_sum]
    rw [hexp]
    have hfour : ∀ α μ γ δ : Fin 4,
        (∑ p : Fin 4, J α p * T_mcd p μ γ δ) = leviCivita4 α μ γ δ * J.det := by
      intro α μ γ δ
      have hdet_J := sum_leviCivita4_mul_four_eq_det J α μ γ δ
      dsimp only [T_mcd]
      have hrew :
          (∑ p : Fin 4, J α p *
            ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
              J μ m * J γ c * J δ d * leviCivita4 p m c d) =
          ∑ p : Fin 4, ∑ m : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            J α p * J μ m * J γ c * J δ d * leviCivita4 p m c d := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, hdet_J]
    simp_rw [hfour]
    dsimp only [Z_low, C_cov]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
  unfold twistOneForm4
  change (∑ σ : Fin 4, J σ a *
      (-(Real.sqrt (-(g (Φ x)).det))⁻¹ *
        ∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) =
    (J.det / |J.det|) *
      (-(Real.sqrt (-(h x).det))⁻¹ * ∑ p : Fin 4, h x a p * twistDualVec4 h X_src x p)
  rw [hsdet_h, hnum_eq]
  have hpull_lhs :
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det))⁻¹ *
          ∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) =
      -(Real.sqrt (-(g (Φ x)).det))⁻¹ *
        (∑ σ : Fin 4, J σ a * (∑ α : Fin 4, g (Φ x) σ α * twistDualVec4 g X_dst (Φ x) α)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull_lhs]
  have hsq_abs : |J.det| ^ 2 = J.det ^ 2 := sq_abs J.det
  field_simp [hJ_ne, hJ_abs_ne, hsdet_g_ne]
  rw [hsq_abs]

/-- Algebraic invariance of `orbitAreaInvariant4` under `T ↦ ε • K + Ω • Z` (`ε² = 1`). -/
lemma orbitAreaInvariant4_add_smul_left
    {g : Sym2Field4} (K Z : VecField4) {ε : ℝ} (hε : ε ^ 2 = 1) (Ω : ℝ)
    {x : Vec4} (hsym : (g x).IsSymm) :
    orbitAreaInvariant4 (fun y => ε • K y + Ω • Z y) Z g x =
      orbitAreaInvariant4 K Z g x := by
  have hKZ : bilinForm4 (g x) (Z x) (K x) = bilinForm4 (g x) (K x) (Z x) :=
    bilinForm4_symm hsym (Z x) (K x)
  unfold orbitAreaInvariant4 killingNorm4 quadForm4
  have hb1 :
      bilinForm4 (g x) (ε • K x + Ω • Z x) (Z x) =
        ε * bilinForm4 (g x) (K x) (Z x) + Ω * bilinForm4 (g x) (Z x) (Z x) := by
    unfold bilinForm4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hb2 :
      bilinForm4 (g x) (ε • K x + Ω • Z x) (ε • K x + Ω • Z x) =
        ε ^ 2 * bilinForm4 (g x) (K x) (K x) +
        2 * ε * Ω * bilinForm4 (g x) (K x) (Z x) +
        Ω ^ 2 * bilinForm4 (g x) (Z x) (Z x) := by
    have hexp :
        bilinForm4 (g x) (ε • K x + Ω • Z x) (ε • K x + Ω • Z x) =
          ε ^ 2 * bilinForm4 (g x) (K x) (K x) +
          ε * Ω * bilinForm4 (g x) (K x) (Z x) +
          ε * Ω * bilinForm4 (g x) (Z x) (K x) +
          Ω ^ 2 * bilinForm4 (g x) (Z x) (Z x) := by
      unfold bilinForm4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
      ring
    rw [hexp, hKZ]; ring
  rw [hb1, hb2]
  linear_combination
    (bilinForm4 (g x) (K x) (Z x) ^ 2 -
      bilinForm4 (g x) (Z x) (Z x) * bilinForm4 (g x) (K x) (K x)) * hε

/-- Algebraic scaling of `weylConjugateOneForm4` under `T ↦ ε • K + Ω • Z` (`ε² = 1`). -/
lemma weylConjugateOneForm4_add_smul_left
    {g : Sym2Field4} {U : Set Vec4} (hU : IsOpen U)
    (hsym : ∀ z ∈ U, (g z).IsSymm)
    (K Z : VecField4) {ε : ℝ} (hε : ε ^ 2 = 1) (Ω : ℝ)
    {x : Vec4} (hx : x ∈ U) (σ : Fin 4) :
    weylConjugateOneForm4 g (fun y => ε • K y + Ω • Z y) Z x σ =
      ε * weylConjugateOneForm4 g K Z x σ := by
  have hevW :
      orbitAreaInvariant4 (fun y => ε • K y + Ω • Z y) Z g =ᶠ[nhds x]
        orbitAreaInvariant4 K Z g := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact orbitAreaInvariant4_add_smul_left K Z hε Ω (hsym z hz)
  have hpW : ∀ lam : Fin 4,
      pderiv4 lam (orbitAreaInvariant4 (fun y => ε • K y + Ω • Z y) Z g) x =
        pderiv4 lam (orbitAreaInvariant4 K Z g) x :=
    fun lam => pderiv4_eq_of_eventuallyEq hevW lam
  unfold weylConjugateOneForm4
  rw [hevW.self_of_nhds]
  simp_rw [hpW]
  -- Cancel the `Ω * Z μ * Z ν` antisymmetric contribution:
  have hZ_antisym :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * Z x μ * Z x ν * (g x)⁻¹ α lam *
          pderiv4 lam (orbitAreaInvariant4 K Z g) x) = 0 := by
    have hpair : ∀ α lam : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν α σ * Z x μ * Z x ν) = 0 := by
      intro α lam
      have hswap :
          (∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν α σ * Z x μ * Z x ν) =
          -(∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν α σ * Z x μ * Z x ν) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [leviCivita4_swap12 ν μ α σ]
        ring
      linarith
    have hrew :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α σ * Z x μ * Z x ν * (g x)⁻¹ α lam *
            pderiv4 lam (orbitAreaInvariant4 K Z g) x) =
        ∑ α : Fin 4, ∑ lam : Fin 4,
          ((g x)⁻¹ α lam * pderiv4 lam (orbitAreaInvariant4 K Z g) x) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 μ ν α σ * Z x μ * Z x ν) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hrew]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun lam _ => ?_
    rw [hpair α lam, mul_zero]
  have hsplit :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * (ε • K x + Ω • Z x) μ * Z x ν * (g x)⁻¹ α lam *
          pderiv4 lam (orbitAreaInvariant4 K Z g) x) =
      ε * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * K x μ * Z x ν * (g x)⁻¹ α lam *
          pderiv4 lam (orbitAreaInvariant4 K Z g) x) +
      Ω * (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
        leviCivita4 μ ν α σ * Z x μ * Z x ν * (g x)⁻¹ α lam *
          pderiv4 lam (orbitAreaInvariant4 K Z g) x) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  rw [hsplit, hZ_antisym, mul_zero, add_zero]
  ring

/-- General open-set pullback law for `weylConjugateOneForm4`: under any `C^∞` local diffeomorphism
`Φ : U_src → U_dst` pushing `T_src` forward to `T_dst` and `Z_src` forward to `Z_dst`,
`(det DΦ / |det DΦ|) * (Φ^* β_Weyl)_a = β_Weyl(pullbackSym2_4 Φ g, T_src, Z_src)_a`. -/
lemma pullback_weylConjugateOneForm4_on_open
    {g : Sym2Field4} {U_src U_dst : Set Vec4} {Φ : Vec4 → Vec4}
    {T_src Z_src T_dst Z_dst : VecField4}
    (hU_src : IsOpen U_src)
    (hg : IsSmoothLorentzianMetric4 g U_dst)
    (hT_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => T_dst w μ) U_dst)
    (hZ_dst_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun w => Z_dst w μ) U_dst)
    (hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ U_src)
    (hΦ_maps : MapsTo Φ U_src U_dst)
    (hJ_unit : ∀ z ∈ U_src, IsUnit (jacobianMat4 Φ z).det)
    (hpush_T : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (T_src z) = T_dst (Φ z))
    (hpush_Z : ∀ z ∈ U_src, (jacobianMat4 Φ z).mulVec (Z_src z) = Z_dst (Φ z))
    {x : Vec4} (hx : x ∈ U_src) (a : Fin 4) :
    let J := jacobianMat4 Φ x
    (J.det / |J.det|) *
      (∑ σ : Fin 4, J σ a * weylConjugateOneForm4 g T_dst Z_dst (Φ x) σ) =
    weylConjugateOneForm4 (pullbackSym2_4 Φ g) T_src Z_src x a := by
  intro J
  let h := pullbackSym2_4 Φ g
  have hJu : IsUnit J.det := hJ_unit x hx
  have hJ_ne : J.det ≠ 0 := hJu.ne_zero
  have hJ_abs_ne : |J.det| ≠ 0 := abs_ne_zero.mpr hJ_ne
  have hΦx : Φ x ∈ U_dst := hΦ_maps hx
  have hGu : IsUnit (g (Φ x)).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg.lorentzian (Φ x) hΦx).det_neg)
  have hdet_h : (h x).det = J.det ^ 2 * (g (Φ x)).det := by
    change ((jacobianMat4 Φ x).transpose * g (Φ x) * jacobianMat4 Φ x).det = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hsdet_h :
      Real.sqrt (-(h x).det) = |J.det| * Real.sqrt (-(g (Φ x)).det) := by
    have h1 : -(h x).det = J.det ^ 2 * (-(g (Φ x)).det) := by rw [hdet_h]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg J.det), Real.sqrt_sq_eq_abs]
  -- 1. Orbit-area invariant pullback:
  let W2_src := orbitAreaInvariant4 T_src Z_src h
  let W2_dst := orbitAreaInvariant4 T_dst Z_dst g
  have hW2_eq : ∀ z ∈ U_src, W2_src z = W2_dst (Φ z) := by
    intro z hz
    unfold W2_src W2_dst orbitAreaInvariant4 killingNorm4 quadForm4
    rw [bilinForm4_pullback_mulVec_eq, bilinForm4_pullback_mulVec_eq,
      bilinForm4_pullback_mulVec_eq, hpush_T z hz, hpush_Z z hz]
  have hW2_dst_cd : ContDiffOn ℝ (⊤ : ℕ∞) W2_dst U_dst := by
    unfold W2_dst orbitAreaInvariant4 killingNorm4 quadForm4 bilinForm4
    refine ContDiffOn.sub ?_ ?_
    · exact (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
        ((hT_dst_cd μ).mul (hg.smooth μ ν)).mul (hZ_dst_cd ν)).pow 2
    · refine ContDiffOn.mul ?_ ?_
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hT_dst_cd μ).mul (hg.smooth μ ν)).mul (hT_dst_cd ν)
      · exact ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
          ((hZ_dst_cd μ).mul (hg.smooth μ ν)).mul (hZ_dst_cd ν)
  have hW2_d_dst : DifferentiableAt ℝ W2_dst (Φ x) :=
    ((hW2_dst_cd.contDiffAt (hg.open_domain.mem_nhds hΦx)).of_le (by simp)).differentiableAt
      one_ne_zero
  have hΦ_d : DifferentiableAt ℝ Φ x :=
    ((hΦ_cd.contDiffAt (hU_src.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hpW_pb : ∀ b : Fin 4,
      pderiv4 b W2_src x = ∑ lam : Fin 4, pderiv4 lam W2_dst (Φ x) * J lam b := by
    intro b
    have hev : W2_src =ᶠ[nhds x] fun z => W2_dst (Φ z) := by
      filter_upwards [hU_src.mem_nhds hx] with z hz using hW2_eq z hz
    rw [pderiv4_eq_of_eventuallyEq hev b, pderiv4_comp_vec4 hW2_d_dst hΦ_d b]
  -- 2. Pushforward of raised gradient `V_src`:
  let V_src : Vec4 := fun p => ∑ b : Fin 4, (h x)⁻¹ p b * pderiv4 b W2_src x
  let V_dst : Vec4 := fun α => ∑ lam : Fin 4, (g (Φ x))⁻¹ α lam * pderiv4 lam W2_dst (Φ x)
  have hJV : J.mulVec V_src = V_dst := by
    have hinv : (h x)⁻¹ = J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose :=
      inv_pullbackSym2_4 hJu hGu
    have hdW : (fun b => pderiv4 b W2_src x) =
        J.transpose.mulVec (fun lam => pderiv4 lam W2_dst (Φ x)) := by
      ext b; rw [hpW_pb b]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hVs_eq : V_src = (h x)⁻¹.mulVec (fun b => pderiv4 b W2_src x) := by
      ext p; simp [V_src, Matrix.mulVec, dotProduct]
    have hVd_eq : V_dst = (g (Φ x))⁻¹.mulVec (fun lam => pderiv4 lam W2_dst (Φ x)) := by
      ext α; simp [V_dst, Matrix.mulVec, dotProduct]
    rw [hVs_eq, hVd_eq, hinv, hdW, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hJt : J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose = (g (Φ x))⁻¹ := by
      have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJu
      have h2 : (J⁻¹).transpose * J.transpose = 1 := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc J * (J⁻¹ * (g (Φ x))⁻¹ * (J⁻¹).transpose) * J.transpose
          = (J * J⁻¹) * (g (Φ x))⁻¹ * ((J⁻¹).transpose * J.transpose) := by
            simp only [Matrix.mul_assoc]
        _ = (g (Φ x))⁻¹ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [hJt]
  -- 3. Contract `leviCivita4` via `sum_leviCivita4_mul_four_eq_det J.transpose`:
  have hlev_pull :
      (∑ σ : Fin 4, J σ a *
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) =
      J.det *
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    rw [← hpush_T x hx, ← hpush_Z x hx, ← hJV]
    have hdet_t : J.transpose.det = J.det := Matrix.det_transpose J
    have hfour : ∀ p q r : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
          J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) =
        leviCivita4 p q r a * J.det := by
      intro p q r
      have h := sum_leviCivita4_mul_four_eq_det J.transpose p q r a
      rw [hdet_t] at h
      rw [← h]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.transpose_apply]
    have h1 :
        (∑ σ : Fin 4, J σ a *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
              (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
        ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
          (T_src x p * Z_src x q * V_src r) *
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
              J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
      have hexp_mv : ∀ σ μ ν α : Fin 4,
          J σ a * (leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
            (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
          ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
            (T_src x p * Z_src x q * V_src r) *
              (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
        intro σ μ ν α
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      have hpull_σ :
          (∑ σ : Fin 4, J σ a *
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
                (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
              (T_src x p * Z_src x q * V_src r) *
                (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
        have hdist : ∀ σ : Fin 4,
            J σ a *
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
                leviCivita4 μ ν α σ * (J.mulVec (T_src x)) μ *
                  (J.mulVec (Z_src x)) ν * (J.mulVec V_src) α) =
            ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
              ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
                (T_src x p * Z_src x q * V_src r) *
                  (J μ p * J ν q * J α r * J σ a * leviCivita4 μ ν α σ) := by
          intro σ
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun α _ => hexp_mv σ μ ν α
        simp_rw [hdist]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
      rw [hpull_σ]
      have hcomm1 : ∀ (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, ∑ p : Fin 4, F μ ν α σ p) =
          ∑ p : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4, F μ ν α σ p := by
        intro F
        calc (∑ μ, ∑ ν, ∑ α, ∑ σ, ∑ p, F μ ν α σ p)
            = ∑ μ, ∑ ν, ∑ α, ∑ p, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ, ∑ ν, ∑ p, ∑ α, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ μ, ∑ p, ∑ ν, ∑ α, ∑ σ, F μ ν α σ p :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p, ∑ μ, ∑ ν, ∑ α, ∑ σ, F μ ν α σ p := Finset.sum_comm
      rw [hcomm1]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hcomm1]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hcomm1]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Finset.mul_sum]
    rw [h1]
    simp_rw [hfour]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  unfold weylConjugateOneForm4
  change (J.det / |J.det|) *
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det) / (2 * W2_dst (Φ x))) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
              (g (Φ x))⁻¹ α lam * pderiv4 lam W2_dst (Φ x))) =
    -(Real.sqrt (-(h x).det) / (2 * W2_src x)) *
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * (h x)⁻¹ r b * pderiv4 b W2_src x
  have hsum_dst :
      (∑ σ : Fin 4, J σ a *
        (-(Real.sqrt (-(g (Φ x)).det) / (2 * W2_dst (Φ x))) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
              (g (Φ x))⁻¹ α lam * pderiv4 lam W2_dst (Φ x))) =
      -(Real.sqrt (-(g (Φ x)).det) / (2 * W2_dst (Φ x))) *
        (∑ σ : Fin 4, J σ a *
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
            leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hinner :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ lam : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν *
            (g (Φ x))⁻¹ α lam * pderiv4 lam W2_dst (Φ x)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4,
          leviCivita4 μ ν α σ * T_dst (Φ x) μ * Z_dst (Φ x) ν * V_dst α := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => ?_
      dsimp only [V_dst]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hinner]; ring
  have hsum_src :
      (∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ b : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * (h x)⁻¹ r b * pderiv4 b W2_src x) =
      ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4,
        leviCivita4 p q r a * T_src x p * Z_src x q * V_src r := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    dsimp only [V_src]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum_dst, hsum_src, hlev_pull, hsdet_h, hW2_eq x hx]
  by_cases hW0 : W2_dst (Φ x) = 0
  · simp [hW0]
  · have h2W : 2 * W2_dst (Φ x) ≠ 0 := mul_ne_zero two_ne_zero hW0
    have hsq_abs : |J.det| ^ 2 = J.det ^ 2 := sq_abs J.det
    field_simp [hJ_ne, hJ_abs_ne, h2W]
    rw [hsq_abs]

/-! ### 2. Extended two-sided collar-and-exterior axisymmetry `ExtendedCollarAxisymmetryData4` -/

/-- Two-sided collar-and-exterior domain `W_ball = S₀.Ψ₃ '' exteriorBall3 r_ball`
(`max S₀.r_in (1 / 2) < r_ball < 1`) carrying the glued smooth effective `2π`-periodic rotational
Killing flow `(Z_ext, Φ_ext)` across `S₀.Q ∪ S₀.horizonSection3`. -/
structure ExtendedCollarAxisymmetryData4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) where
  r_ball : ℝ
  r_ball_gt_r_in : S.toExterior.r_in < r_ball
  r_ball_gt_half : (1 / 2 : ℝ) < r_ball
  r_ball_lt_one : r_ball < 1
  W_inv : Set Vec3
  W_inv_open : IsOpen W_inv
  W_inv_sub : W_inv ⊆ A.W_col'
  horizon_sub_W_inv : S.toExterior.horizonSection3 ⊆ W_inv
  W_inv_flow_invariant :
    ∀ β : ℝ, ∀ q ∈ W_inv, S.toExterior.spatialFlow3 β q ∈ W_inv
  W_ball : Set Vec3
  W_ball_eq_image : W_ball = S.toExterior.Ψ₃ '' exteriorBall3 r_ball
  W_ball_eq_preimage :
    W_ball = {q ∈ S.toExterior.Ω₃ | r_ball ^ 2 < euclidNormSq3 (S.toExterior.Ψ₃_inv q)}
  W_ball_open : IsOpen W_ball
  W_ball_connected : IsConnected W_ball
  W_ball_sub_Ω₃ : W_ball ⊆ S.toExterior.Ω₃
  Q_sub_W_ball : S.toExterior.Q ⊆ W_ball
  horizon_sub_W_ball : S.toExterior.horizonSection3 ⊆ W_ball
  W_ball_sub_union : W_ball ⊆ W_inv ∪ S.toExterior.Q
  W_ext : Set Vec3
  W_ext_eq : W_ext = W_inv ∪ S.toExterior.Q
  W_ext_open : IsOpen W_ext
  W_ext_connected : IsConnected W_ext
  W_ext_sub_Ω₃ : W_ext ⊆ S.toExterior.Ω₃
  Z_ext : VecField4
  Φ_ext : ℝ → Vec4 → Vec4
  agrees_Z_on_Q : ∀ x ∈ S.toExterior.exteriorDomain, Z_ext x = A.Z x
  agrees_Z_on_W_inv : ∀ x ∈ stationaryCylinder4 W_inv, Z_ext x = S.toExterior.Z_col x
  agrees_Φ_on_Q : ∀ θ : ℝ, ∀ x ∈ S.toExterior.exteriorDomain, Φ_ext θ x = A.Φ θ x
  agrees_Φ_on_W_inv : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_inv, Φ_ext θ x = S.toExterior.Φ_col θ x
  periodic_flow :
    IsEffectivePeriodicKillingFlow4 Z_ext Φ_ext S.toExterior.g (stationaryCylinder4 W_ext)
  circularity :
    SatisfiesPapapetrouCircularity4 stationaryVec4 Z_ext S.toExterior.g
      (stationaryCylinder4 W_ext)
  twist_zero_comp :
    ∀ x ∈ stationaryCylinder4 W_ext, twistOneForm4 S.toExterior.g Z_ext x 0 = 0

/-- Agreement of the exterior rotational flow `A.Φ` and the horizon-collar flow `S₀.Φ_col` on any
`S₀.spatialFlow3`-invariant open sub-collar `W_inv ⊆ A.W_col'` intersected with `S₀.Q`. -/
private lemma exterior_flow_agrees_with_collar_flow_on_inv4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {W_inv : Set Vec3} (hWinv_sub : W_inv ⊆ A.W_col')
    (hWinv_flow : ∀ β : ℝ, ∀ q ∈ W_inv, S.toExterior.spatialFlow3 β q ∈ W_inv) :
    ∀ (θ : ℝ), ∀ x ∈ stationaryCylinder4 (W_inv ∩ S.toExterior.Q),
      A.Φ θ x = S.toExterior.Φ_col θ x := by
  let S₀ := S.toExterior
  have hE_open : IsOpen S₀.exteriorDomain := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have hUcol_open : IsOpen (stationaryCylinder4 S₀.W_col) :=
    isOpen_stationaryCylinder4 S₀.W_col_open
  let G_ext : ℝ × Vec4 → Vec4 := fun p => A.Φ p.1 p.2
  have hG_ext_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_ext ((Set.univ : Set ℝ) ×ˢ S₀.exteriorDomain) :=
    contDiffOn_pi.mpr fun μ => A.periodic_flow.flow_smooth μ
  let G_col : ℝ × Vec4 → Vec4 := fun p => S₀.Φ_col p.1 p.2
  have hG_col_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_col
      ((Set.univ : Set ℝ) ×ˢ stationaryCylinder4 S₀.W_col) :=
    contDiffOn_pi.mpr fun μ => S₀.periodic_collar_flow.flow_smooth μ
  intro θ x hx
  have hq_inv : spatialProj4 x ∈ W_inv := hx.1
  have hq_Q : spatialProj4 x ∈ S₀.Q := hx.2
  have hy_mem : ∀ s : ℝ, S₀.Φ_col s x ∈ stationaryCylinder4 (W_inv ∩ S₀.Q) := by
    intro s
    have hx_col : x ∈ stationaryCylinder4 S₀.W_col := A.W_col'_sub (hWinv_sub hq_inv)
    have hsp_eq : spatialProj4 (S₀.Φ_col s x) = S₀.spatialFlow3 s (spatialProj4 x) :=
      S₀.spatialProj4_Φ_col s hx_col
    have h1 : spatialProj4 (S₀.Φ_col s x) ∈ W_inv := by
      rw [hsp_eq]; exact hWinv_flow s _ hq_inv
    have h2 : spatialProj4 (S₀.Φ_col s x) ∈ S₀.Q := by
      rw [hsp_eq]
      exact S₀.spatialFlow3_preserves_Q_inter_collar s (A.W_col'_sub (hWinv_sub hq_inv)) hq_Q
    exact Set.mem_inter h1 h2
  let γ : ℝ → Vec4 := fun s => A.Φ (-s) (S₀.Φ_col s x)
  have hγ_deriv : ∀ (s₀ : ℝ) (μ : Fin 4), HasDerivAt (fun s => γ s μ) 0 s₀ := by
    intro s₀ μ
    let y₀ : Vec4 := S₀.Φ_col s₀ x
    have hy₀_mem : y₀ ∈ stationaryCylinder4 (W_inv ∩ S₀.Q) := hy_mem s₀
    have hy₀_E : y₀ ∈ S₀.exteriorDomain := hy₀_mem.2
    have hy₀_col : y₀ ∈ stationaryCylinder4 S₀.W_col := A.W_col'_sub (hWinv_sub hy₀_mem.1)
    -- Step 1: `HasDerivAt (fun h => S₀.Φ_col h y₀) (S₀.Z_col y₀) 0`
    have hcol_hd : HasDerivAt (fun h : ℝ => S₀.Φ_col h y₀) (S₀.Z_col y₀) 0 := by
      apply hasDerivAt_vec4_of_coords
      intro ν
      have hGν_d : DifferentiableAt ℝ (fun p : ℝ × Vec4 => S₀.Φ_col p.1 p.2 ν) (0, y₀) :=
        (((S₀.periodic_collar_flow.flow_smooth ν).contDiffAt
          ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hy₀_col⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hin : HasDerivAt (fun h : ℝ => (h, y₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀)
      have hd1 := hGν_d.hasFDerivAt.comp_hasDerivAt 0 hin
      change HasDerivAt (fun h : ℝ => S₀.Φ_col h y₀ ν) _ 0 at hd1
      have hd2 := S₀.periodic_collar_flow.flow_generator y₀ hy₀_col ν
      rwa [← hd1.deriv, hd2] at hd1
    -- Step 2: `HasDerivAt (fun h => A.Φ (-h) (S₀.Φ_col h y₀)) 0 0`
    have hG_d0 : DifferentiableAt ℝ G_ext (0, y₀) :=
      ((hG_ext_cd.contDiffAt ((isOpen_univ.prod hE_open).mem_nhds ⟨trivial, hy₀_E⟩)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hG_fd_fst : fderiv ℝ G_ext (0, y₀) ((1 : ℝ), (0 : Vec4)) = A.Z y₀ := by
      have hin : HasDerivAt (fun h : ℝ => (h, y₀)) ((1 : ℝ), (0 : Vec4)) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y₀)
      have hd1 := hG_d0.hasFDerivAt.comp_hasDerivAt 0 hin
      have hd2 : HasDerivAt (fun h : ℝ => A.Φ h y₀) (A.Z y₀) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro ν
        have hν_d : DifferentiableAt ℝ (fun p : ℝ × Vec4 => A.Φ p.1 p.2 ν) (0, y₀) :=
          (((A.periodic_flow.flow_smooth ν).contDiffAt
            ((isOpen_univ.prod hE_open).mem_nhds ⟨trivial, hy₀_E⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hd1' := hν_d.hasFDerivAt.comp_hasDerivAt 0 hin
        change HasDerivAt (fun h : ℝ => A.Φ h y₀ ν) _ 0 at hd1'
        have hd2' := A.periodic_flow.flow_generator y₀ hy₀_E ν
        rwa [← hd1'.deriv, hd2'] at hd1'
      exact hd1.unique hd2
    have hG_fd_snd : ∀ v : Vec4, fderiv ℝ G_ext (0, y₀) ((0 : ℝ), v) = v := by
      intro v
      have hin : HasFDerivAt (fun z : Vec4 => ((0 : ℝ), z))
          (ContinuousLinearMap.inr ℝ ℝ Vec4) y₀ :=
        (hasFDerivAt_const (0 : ℝ) y₀).prodMk (hasFDerivAt_id y₀)
      have hcomp := hG_d0.hasFDerivAt.comp y₀ hin
      have hev : (G_ext ∘ fun z : Vec4 => ((0 : ℝ), z)) =ᶠ[nhds y₀] id := by
        filter_upwards [hE_open.mem_nhds hy₀_E] with z hz
        exact A.periodic_flow.flow_zero z hz
      have hid := (hasFDerivAt_id (𝕜 := ℝ) y₀).congr_of_eventuallyEq hev
      have heq_clm := hcomp.unique hid
      simpa using DFunLike.congr_fun heq_clm v
    have hpair_hd : HasDerivAt (fun h : ℝ => (-h, S₀.Φ_col h y₀))
        ((-1 : ℝ), S₀.Z_col y₀) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg.prodMk hcol_hd
    have hG_at0 : HasFDerivAt G_ext (fderiv ℝ G_ext (0, y₀)) (-0, S₀.Φ_col 0 y₀) := by
      rw [neg_zero, S₀.periodic_collar_flow.flow_zero y₀ hy₀_col]
      exact hG_d0.hasFDerivAt
    have hmid_hd := hG_at0.comp_hasDerivAt 0 hpair_hd
    have hmid_val : fderiv ℝ G_ext (0, y₀) ((-1 : ℝ), S₀.Z_col y₀) = 0 := by
      have hsplit : ((-1 : ℝ), S₀.Z_col y₀) =
          -((1 : ℝ), (0 : Vec4)) + ((0 : ℝ), S₀.Z_col y₀) := by
        ext <;> simp
      rw [hsplit, map_add, map_neg, hG_fd_fst, hG_fd_snd]
      have hZ_ag : A.Z y₀ = S₀.Z_col y₀ :=
        A.agrees_on_collar y₀ ⟨hWinv_sub hy₀_mem.1, hy₀_mem.2⟩
      rw [hZ_ag, neg_add_cancel]
    rw [hmid_val] at hmid_hd
    -- Step 3: Compose with `A.Φ (-s₀)` and shift `s = s₀ + h`:
    have hΦ_s0_d : DifferentiableAt ℝ (A.Φ (-s₀)) y₀ := by
      have hGs_d : DifferentiableAt ℝ G_ext (-s₀, y₀) :=
        ((hG_ext_cd.contDiffAt ((isOpen_univ.prod hE_open).mem_nhds ⟨trivial, hy₀_E⟩)).of_le
          (by simp)).differentiableAt one_ne_zero
      exact hGs_d.comp y₀ ((differentiableAt_const (-s₀)).prodMk differentiableAt_id)
    have hΦ_s0_at : HasFDerivAt (A.Φ (-s₀)) (fderiv ℝ (A.Φ (-s₀)) y₀)
        (G_ext (-0, S₀.Φ_col 0 y₀)) := by
      change HasFDerivAt (A.Φ (-s₀)) _ (A.Φ (-0) (S₀.Φ_col 0 y₀))
      rw [neg_zero, S₀.periodic_collar_flow.flow_zero y₀ hy₀_col,
          A.periodic_flow.flow_zero y₀ hy₀_E]
      exact hΦ_s0_d.hasFDerivAt
    have hcomp_s0 := hΦ_s0_at.comp_hasDerivAt 0 hmid_hd
    rw [ContinuousLinearMap.map_zero] at hcomp_s0
    change HasDerivAt (fun h : ℝ => A.Φ (-s₀) (G_ext (-h, S₀.Φ_col h y₀))) 0 0 at hcomp_s0
    have hshift_eq : (fun h : ℝ => A.Φ (-s₀) (G_ext (-h, S₀.Φ_col h y₀))) =
        fun h : ℝ => γ (s₀ + h) := by
      ext h
      dsimp only [γ, G_ext, y₀]
      have hcol_add : S₀.Φ_col (s₀ + h) x = S₀.Φ_col h (S₀.Φ_col s₀ x) := by
        rw [add_comm s₀ h]
        exact S₀.periodic_collar_flow.flow_add h s₀ x (A.W_col'_sub (hWinv_sub hq_inv))
      have hyh_E : S₀.Φ_col (s₀ + h) x ∈ S₀.exteriorDomain := (hy_mem (s₀ + h)).2
      rw [← hcol_add, ← A.periodic_flow.flow_add (-s₀) (-h) _ hyh_E]
      ring_nf
    rw [hshift_eq] at hcomp_s0
    have hcoord := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hcomp_s0
    rw [ContinuousLinearMap.map_zero] at hcoord
    rw [hasDerivAt_iff_tendsto_slope_zero] at hcoord ⊢
    dsimp only [Function.comp, coordCLM4_apply] at hcoord
    simpa only [zero_add, add_zero] using hcoord
  have hγ_eq0 : γ θ = γ 0 := by
    ext μ
    exact is_const_of_deriv_eq_zero
      (fun s => (hγ_deriv s μ).differentiableAt)
      (fun s => (hγ_deriv s μ).deriv) θ 0
  have hγ0 : γ 0 = x := by
    dsimp only [γ]
    rw [neg_zero, S₀.periodic_collar_flow.flow_zero x (A.W_col'_sub (hWinv_sub hq_inv)),
        A.periodic_flow.flow_zero x hq_Q]
  rw [hγ0] at hγ_eq0
  have hyθ_E : S₀.Φ_col θ x ∈ S₀.exteriorDomain := (hy_mem θ).2
  have happ := congr_arg (A.Φ θ) hγ_eq0
  dsimp only [γ] at happ
  rw [← A.periodic_flow.flow_add θ (-θ) _ hyθ_E, add_neg_cancel,
      A.periodic_flow.flow_zero _ hyθ_E] at happ
  exact happ.symm

/-- Construction of `ExtendedCollarAxisymmetryData4 S A`. -/
theorem exists_extended_collar_axisymmetry_data4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) :
    Nonempty (ExtendedCollarAxisymmetryData4 S A) := by
  let S₀ := S.toExterior
  -- 1. `S¹`-invariant sub-collar `W_inv ⊆ A.W_col'`:
  let W_inv : Set Vec3 :=
    {q ∈ S₀.W_col | ∀ α ∈ Set.Icc (0 : ℝ) (2 * Real.pi), S₀.spatialFlow3 α q ∈ A.W_col'}
  obtain ⟨hWinv_open, hWinv_sub, hWinv_flow⟩ :=
    S₀.isOpen_flowCore3 A.W_col'_open A.W_col'_sub
  have hH_sub_Winv : S₀.horizonSection3 ⊆ W_inv := by
    intro q hq
    refine ⟨S₀.horizon_sub_collar hq, fun α _ => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hq
    have hp_H : spacetimePoint4 0 (S₀.Ψ₃ w) ∈ stationaryCylinder4 S₀.horizonSection3 :=
      ⟨w, hw, rfl⟩
    have hp_col : spacetimePoint4 0 (S₀.Ψ₃ w) ∈ stationaryCylinder4 S₀.W_col :=
      S₀.horizon_sub_collar hp_H
    have hfl_H : S₀.Φ_col α (spacetimePoint4 0 (S₀.Ψ₃ w)) ∈
        stationaryCylinder4 S₀.horizonSection3 :=
      S₀.flow_preserves_horizon α _ hp_H
    have hsp : spatialProj4 (S₀.Φ_col α (spacetimePoint4 0 (S₀.Ψ₃ w))) =
        S₀.spatialFlow3 α (S₀.Ψ₃ w) := by
      simpa [spatialProj4_spacetimePoint4] using S₀.spatialProj4_Φ_col α hp_col
    change S₀.spatialFlow3 α (S₀.Ψ₃ w) ∈ A.W_col'
    rw [← hsp]
    exact A.horizon_sub_W_col' hfl_H
  -- 2. Extract `r_ball ∈ (max S₀.r_in (1/2), 1)` with `{r_ball² < ‖u‖² ≤ 1} ⊆ Ψ₃⁻¹(W_inv)`:
  let r_low : ℝ := (max S₀.r_in (1 / 2 : ℝ) + 1) / 2
  have hr_low_gt_rin : S₀.r_in < r_low := by
    have : S₀.r_in ≤ max S₀.r_in (1 / 2 : ℝ) := le_max_left _ _
    have : max S₀.r_in (1 / 2 : ℝ) < 1 := max_lt S₀.r_in_lt_one (by norm_num)
    dsimp [r_low]; linarith
  have hr_low_gt_half : (1 / 2 : ℝ) < r_low := by
    have : (1 / 2 : ℝ) ≤ max S₀.r_in (1 / 2 : ℝ) := le_max_right _ _
    have : max S₀.r_in (1 / 2 : ℝ) < 1 := max_lt S₀.r_in_lt_one (by norm_num)
    dsimp [r_low]; linarith
  have hr_low_lt_one : r_low < 1 := by
    have : max S₀.r_in (1 / 2 : ℝ) < 1 := max_lt S₀.r_in_lt_one (by norm_num)
    dsimp [r_low]; linarith
  let U_pre : Set Vec3 := {u ∈ exteriorBall3 S₀.r_in | S₀.Ψ₃ u ∈ W_inv}
  have hU_pre_open : IsOpen U_pre :=
    S₀.continuousOn_Ψ₃.isOpen_inter_preimage (isOpen_exteriorBall3 S₀.r_in) hWinv_open
  have hsph_sub_pre : unitSphere3 ⊆ U_pre := fun w hw =>
    ⟨S₀.unitSphere3_sub_exteriorBall3_r_in hw, hH_sub_Winv ⟨w, hw, rfl⟩⟩
  let K_in : Set Vec3 :=
    {u : Vec3 | r_low ^ 2 ≤ euclidNormSq3 u ∧ euclidNormSq3 u ≤ (1 : ℝ) ^ 2} \ U_pre
  have hK_in_cpt : IsCompact K_in := (isCompact_closedShell3 r_low 1).diff hU_pre_open
  obtain ⟨r_ball, hr_ball_ge_low, hr_ball_lt1, hshell_in_Winv⟩ :
      ∃ r_ball : ℝ, r_low ≤ r_ball ∧ r_ball < 1 ∧
        ∀ u : Vec3, r_ball ^ 2 < euclidNormSq3 u → euclidNormSq3 u ≤ 1 → S₀.Ψ₃ u ∈ W_inv := by
    by_cases hKne : K_in.Nonempty
    · obtain ⟨u_max, hu_max, hmax⟩ :=
        hK_in_cpt.exists_isMaxOn hKne continuous_euclidNormSq3.continuousOn
      have hu_lt1 : euclidNormSq3 u_max < 1 := by
        refine lt_of_le_of_ne (by simpa using hu_max.1.2) fun heq => ?_
        exact hu_max.2 (hsph_sub_pre heq)
      let r_b : ℝ := max r_low (Real.sqrt (euclidNormSq3 u_max))
      have hsqrt_lt1 : Real.sqrt (euclidNormSq3 u_max) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (euclidNormSq3_nonneg _) hu_lt1
      refine ⟨r_b, le_max_left _ _, max_lt hr_low_lt_one hsqrt_lt1, fun u hu_gt hu_le => ?_⟩
      by_contra hnot
      have hr_low_pos : 0 < r_low := lt_trans (by norm_num) hr_low_gt_half
      have hrb_ge : r_low ≤ r_b := le_max_left _ _
      have hu_ge_low : r_low ^ 2 ≤ euclidNormSq3 u := by
        nlinarith [hr_low_pos, hrb_ge, hu_gt]
      have hu_ext_rin : u ∈ exteriorBall3 S₀.r_in := by
        change S₀.r_in ^ 2 < euclidNormSq3 u
        nlinarith [S₀.r_in_pos, hr_low_gt_rin, hu_ge_low]
      have hu_K : u ∈ K_in := ⟨⟨hu_ge_low, by simpa using hu_le⟩, fun h => hnot h.2⟩
      have hle_max : euclidNormSq3 u ≤ euclidNormSq3 u_max := hmax hu_K
      have hrb_ge_sq : Real.sqrt (euclidNormSq3 u_max) ≤ r_b := le_max_right _ _
      have hsq_le : euclidNormSq3 u_max ≤ r_b ^ 2 := by
        have h1 : (Real.sqrt (euclidNormSq3 u_max)) ^ 2 ≤ r_b ^ 2 := by
          nlinarith [Real.sqrt_nonneg (euclidNormSq3 u_max), hrb_ge_sq]
        rwa [Real.sq_sqrt (euclidNormSq3_nonneg _)] at h1
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      refine ⟨r_low, le_rfl, hr_low_lt_one, fun u hu_gt hu_le => ?_⟩
      by_contra hnot
      have hu_K : u ∈ K_in := ⟨⟨le_of_lt hu_gt, by simpa using hu_le⟩, fun h => hnot h.2⟩
      rw [hKne] at hu_K; exact hu_K
  have hr_ball_gt_rin : S₀.r_in < r_ball := lt_of_lt_of_le hr_low_gt_rin hr_ball_ge_low
  have hr_ball_gt_half : (1 / 2 : ℝ) < r_ball := lt_of_lt_of_le hr_low_gt_half hr_ball_ge_low
  have hr_ball_pos : 0 < r_ball := lt_trans (by norm_num) hr_ball_gt_half
  -- 3. Define `W_ball = S₀.Ψ₃ '' exteriorBall3 r_ball` and verify open/connected/subset properties:
  let W_ball : Set Vec3 := S₀.Ψ₃ '' exteriorBall3 r_ball
  have hsub_rin : exteriorBall3 r_ball ⊆ exteriorBall3 S₀.r_in := fun u hu => by
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have hlt : r_ball ^ 2 < euclidNormSq3 u := hu
    nlinarith [S₀.r_in_pos, hr_ball_gt_rin]
  have hW_ball_pre :
      W_ball = {q ∈ S₀.Ω₃ | r_ball ^ 2 < euclidNormSq3 (S₀.Ψ₃_inv q)} := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨S₀.Ψ₃_maps_ambient (hsub_rin hu), ?_⟩
      rw [S₀.Ψ₃_left_inv u (hsub_rin hu)]; exact hu
    · rintro ⟨hq_Ω, hgt⟩
      exact ⟨S₀.Ψ₃_inv q, hgt, S₀.Ψ₃_right_inv q hq_Ω⟩
  have hW_ball_open : IsOpen W_ball := by
    rw [hW_ball_pre]
    exact (continuous_euclidNormSq3.comp_continuousOn S₀.continuousOn_Ψ₃_inv).isOpen_inter_preimage
      S₀.isOpen_Ω₃ (isOpen_Ioi)
  have hW_ball_conn : IsConnected W_ball :=
    (isConnected_exteriorBall3 r_ball (le_of_lt hr_ball_pos)).image S₀.Ψ₃
      (S₀.continuousOn_Ψ₃.mono hsub_rin)
  have hW_ball_sub_Ω : W_ball ⊆ S₀.Ω₃ := by
    rw [hW_ball_pre]; exact fun _ hq => hq.1
  have hQ_sub_W_ball : S₀.Q ⊆ W_ball := by
    rw [S₀.Q_eq_image]
    refine Set.image_mono fun u hu => ?_
    change r_ball ^ 2 < euclidNormSq3 u
    have h1 : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu
    nlinarith [hr_ball_pos, hr_ball_lt1]
  have hH_sub_W_ball : S₀.horizonSection3 ⊆ W_ball := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    change r_ball ^ 2 < euclidNormSq3 w
    have h1 : euclidNormSq3 w = 1 := hw
    rw [h1]; nlinarith [hr_ball_pos, hr_ball_lt1]
  have hW_ball_sub_union : W_ball ⊆ W_inv ∪ S₀.Q := by
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt (euclidNormSq3 u) 1 with hle | hgt
    · exact Or.inl (hshell_in_Winv u hu hle)
    · refine Or.inr ?_
      rw [S₀.Q_eq_image]; exact ⟨u, by change (1 : ℝ) ^ 2 < euclidNormSq3 u; linarith, rfl⟩
  -- 4. Replace `W_inv` by its `W_ball`-anchored `S¹` saturation `W_core` so `W_ext = W_core ∪ S₀.Q`
  --    is open, `S¹`-invariant, and connected (since every orbit in `W_core` meets connected `W_ball`):
  let W_core : Set Vec3 :=
    ⋃ θ : ℝ, S₀.spatialFlow3 θ '' (W_ball ∩ W_inv)
  have hW_core_sub_inv : W_core ⊆ W_inv := by
    rintro _ ⟨_, ⟨θ, rfl⟩, p, hp, rfl⟩
    exact hWinv_flow θ p hp.2
  have hW_core_flow : ∀ β : ℝ, ∀ q ∈ W_core, S₀.spatialFlow3 β q ∈ W_core := by
    rintro β _ ⟨_, ⟨θ, rfl⟩, p, hp, rfl⟩
    have hp_col : p ∈ S₀.W_col := A.W_col'_sub (hWinv_sub hp.2)
    rw [← S₀.spatialFlow3_add β θ hp_col]
    exact Set.mem_iUnion.mpr ⟨β + θ, p, hp, rfl⟩
  have hW_core_open : IsOpen W_core := by
    refine isOpen_iUnion fun θ => ?_
    have heq_pre : S₀.spatialFlow3 θ '' (W_ball ∩ W_inv) =
        {q ∈ S₀.W_col | S₀.spatialFlow3 (-θ) q ∈ W_ball ∩ W_inv} := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp_col : p ∈ S₀.W_col := A.W_col'_sub (hWinv_sub hp.2)
        refine ⟨S₀.spatialFlow3_maps θ hp_col, ?_⟩
        rw [← S₀.spatialFlow3_add (-θ) θ hp_col, neg_add_cancel, S₀.spatialFlow3_zero hp_col]
        exact hp
      · rintro ⟨hq_col, hmem⟩
        refine ⟨S₀.spatialFlow3 (-θ) q, hmem, ?_⟩
        rw [← S₀.spatialFlow3_add θ (-θ) hq_col, add_neg_cancel, S₀.spatialFlow3_zero hq_col]
    rw [heq_pre]
    have hfl_cont : ContinuousOn (S₀.spatialFlow3 (-θ)) S₀.W_col :=
      (S₀.contDiffOn_spatialFlow3_vec.continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hq => ⟨trivial, hq⟩
    exact hfl_cont.isOpen_inter_preimage S₀.W_col_open (hW_ball_open.inter hWinv_open)
  have hball_inter_sub_core : W_ball ∩ W_inv ⊆ W_core := by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨0, p, hp, ?_⟩
    exact S₀.spatialFlow3_zero (A.W_col'_sub (hWinv_sub hp.2))
  have hH_sub_core : S₀.horizonSection3 ⊆ W_core :=
    fun q hq => hball_inter_sub_core ⟨hH_sub_W_ball hq, hH_sub_Winv hq⟩
  have hW_ball_sub_core_union : W_ball ⊆ W_core ∪ S₀.Q := by
    intro q hq
    rcases hW_ball_sub_union hq with hq_inv | hq_Q
    · exact Or.inl (hball_inter_sub_core ⟨hq, hq_inv⟩)
    · exact Or.inr hq_Q
  let W_ext : Set Vec3 := W_core ∪ S₀.Q
  have hW_ext_open : IsOpen W_ext := hW_core_open.union S₀.isOpen_Q
  have hW_ext_sub_Ω : W_ext ⊆ S₀.Ω₃ := by
    rintro q (hq_c | hq_Q)
    · exact S₀.W_col_sub (A.W_col'_sub (hWinv_sub (hW_core_sub_inv hq_c)))
    · exact S₀.Q_sub_Ω₃ hq_Q
  have hW_ext_conn : IsConnected W_ext := by
    obtain ⟨q₀, hq₀_ball⟩ := hW_ball_conn.nonempty
    refine ⟨⟨q₀, hW_ball_sub_core_union hq₀_ball⟩, ?_⟩
    intro U₁ U₂ hU₁ hU₂ hcov ⟨x₁, hx₁_W, hx₁_U₁⟩ ⟨x₂, hx₂_W, hx₂_U₂⟩
    -- Every `x ∈ W_ext` lies in a connected subset of `W_ext` meeting `W_ball`:
    have hex_ball : ∀ x ∈ W_ext, ∀ U : Set Vec3, IsOpen U → x ∈ U →
        (W_ext ⊆ U₁ ∪ U₂) → (U = U₁ ∨ U = U₂) →
        (W_ball ∩ U).Nonempty ∨ (W_ext ∩ (U₁ ∩ U₂)).Nonempty := by
      intro x hx U hU hxU _ hU_cases
      rcases hx with hx_c | hx_Q
      · obtain ⟨_, ⟨θ, rfl⟩, p, hp, rfl⟩ := hx_c
        have hp_col : p ∈ S₀.W_col := A.W_col'_sub (hWinv_sub hp.2)
        let γ_orb : ℝ → Vec3 := fun s => S₀.spatialFlow3 (s * θ) p
        have hγ_cont : Continuous γ_orb :=
          (S₀.contDiffOn_spatialFlow3_vec.continuousOn).comp_continuous
            ((continuous_id.mul continuous_const).prodMk continuous_const)
            fun _ => ⟨trivial, hp_col⟩
        let C_orb : Set Vec3 := γ_orb '' Set.Icc (0 : ℝ) 1
        have hC_conn : IsConnected C_orb :=
          (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).image γ_orb hγ_cont.continuousOn
        have hC_sub : C_orb ⊆ W_ext := by
          rintro _ ⟨s, _, rfl⟩
          exact Or.inl (Set.mem_iUnion.mpr ⟨s * θ, p, hp, rfl⟩)
        have h0_C : p ∈ C_orb := ⟨0, ⟨le_rfl, zero_le_one⟩, by
          dsimp [γ_orb]; rw [ zero_mul, S₀.spatialFlow3_zero hp_col]⟩
        have h1_C : S₀.spatialFlow3 θ p ∈ C_orb :=
          ⟨1, ⟨zero_le_one, le_rfl⟩, by dsimp [γ_orb]; rw [one_mul]⟩
        by_cases hpU : p ∈ U
        · exact Or.inl ⟨p, hp.1, hpU⟩
        · rcases hU_cases with hU_eq | hU_eq
          · rw [hU_eq] at hpU hxU
            have hpU₂ : p ∈ U₂ := (hcov (hC_sub h0_C)).resolve_left hpU
            obtain ⟨z, hzC, hz12⟩ := hC_conn.isPreconnected U₁ U₂ hU₁ hU₂
              (hC_sub.trans hcov) ⟨_, h1_C, hxU⟩ ⟨p, h0_C, hpU₂⟩
            exact Or.inr ⟨z, hC_sub hzC, hz12⟩
          · rw [hU_eq] at hpU hxU
            have hpU₁ : p ∈ U₁ := (hcov (hC_sub h0_C)).resolve_right hpU
            obtain ⟨z, hzC, hz21⟩ := hC_conn.isPreconnected U₂ U₁ hU₂ hU₁
              (hC_sub.trans (by rw [Set.union_comm]; exact hcov))
              ⟨_, h1_C, hxU⟩ ⟨p, h0_C, hpU₁⟩
            exact Or.inr ⟨z, hC_sub hzC, hz21.2, hz21.1⟩
      · exact Or.inl ⟨x, hQ_sub_W_ball hx_Q, hxU⟩
    rcases hex_ball x₁ hx₁_W U₁ hU₁ hx₁_U₁ hcov (Or.inl rfl) with hb1 | hdone1
    · rcases hex_ball x₂ hx₂_W U₂ hU₂ hx₂_U₂ hcov (Or.inr rfl) with hb2 | hdone2
      · obtain ⟨z, hz_b, hz12⟩ := hW_ball_conn.isPreconnected U₁ U₂ hU₁ hU₂
          (hW_ball_sub_core_union.trans hcov) hb1 hb2
        exact ⟨z, hW_ball_sub_core_union hz_b, hz12⟩
      · exact hdone2
    · exact hdone1
  -- 5. Glue `(Z_ext, Φ_ext)` across `W_ext = W_core ∪ S₀.Q`:
  classical
  let Z_ext : VecField4 := fun x =>
    if spatialProj4 x ∈ S₀.Q then A.Z x else S₀.Z_col x
  let Φ_ext : ℝ → Vec4 → Vec4 := fun θ x =>
    if spatialProj4 x ∈ S₀.Q then A.Φ θ x else S₀.Φ_col θ x
  have hZ_on_Q : ∀ x ∈ S₀.exteriorDomain, Z_ext x = A.Z x := by
    intro x hx; simp only [Z_ext, show spatialProj4 x ∈ S₀.Q from hx, ↓reduceIte]
  have hZ_on_Wcore : ∀ x ∈ stationaryCylinder4 W_core, Z_ext x = S₀.Z_col x := by
    intro x hx; dsimp only [Z_ext]
    by_cases hxQ : spatialProj4 x ∈ S₀.Q
    · simp only [hxQ, ↓reduceIte]; exact A.agrees_on_collar x ⟨hWinv_sub (hW_core_sub_inv hx), hxQ⟩
    · simp only [hxQ, ↓reduceIte]
  have hΦ_on_Q : ∀ θ : ℝ, ∀ x ∈ S₀.exteriorDomain, Φ_ext θ x = A.Φ θ x := by
    intro θ x hx; simp only [Φ_ext, show spatialProj4 x ∈ S₀.Q from hx, ↓reduceIte]
  have hΦ_on_Wcore : ∀ θ : ℝ, ∀ x ∈ stationaryCylinder4 W_core, Φ_ext θ x = S₀.Φ_col θ x := by
    intro θ x hx; dsimp only [Φ_ext]
    by_cases hxQ : spatialProj4 x ∈ S₀.Q
    · simp only [hxQ, ↓reduceIte]
      exact exterior_flow_agrees_with_collar_flow_on_inv4 S A
        (hW_core_sub_inv.trans hWinv_sub) hW_core_flow θ x ⟨hx, hxQ⟩
    · simp only [hxQ, ↓reduceIte]
  let U_ext : Set Vec4 := stationaryCylinder4 W_ext
  have hU_ext_open : IsOpen U_ext := isOpen_stationaryCylinder4 hW_ext_open
  have hU_core_open : IsOpen (stationaryCylinder4 W_core) :=
    isOpen_stationaryCylinder4 hW_core_open
  have hE_open : IsOpen S₀.exteriorDomain := isOpen_stationaryCylinder4 S₀.isOpen_Q
  have hWcore_sub_Wcol : stationaryCylinder4 W_core ⊆ stationaryCylinder4 S₀.W_col :=
    stationaryCylinder4_mono ((hW_core_sub_inv.trans hWinv_sub).trans A.W_col'_sub)
  have hZ_kill : IsKillingField4 Z_ext S₀.g U_ext := by
    refine ⟨fun μ x hx => ?_, fun x hx a b => ?_⟩
    · rcases hx with hx_c | hx_Q
      · have hev : (fun y => Z_ext y μ) =ᶠ[nhds x] fun y => S₀.Z_col y μ := by
          filter_upwards [hU_core_open.mem_nhds hx_c] with y hy using congr_fun (hZ_on_Wcore y hy) μ
        exact (((S₀.periodic_collar_flow.killing.smooth μ).contDiffAt
          ((isOpen_stationaryCylinder4 S₀.W_col_open).mem_nhds
            (hWcore_sub_Wcol hx_c))).congr_of_eventuallyEq hev).contDiffWithinAt
      · have hev : (fun y => Z_ext y μ) =ᶠ[nhds x] fun y => A.Z y μ := by
          filter_upwards [hE_open.mem_nhds hx_Q] with y hy using congr_fun (hZ_on_Q y hy) μ
        exact (((A.periodic_flow.killing.smooth μ).contDiffAt
          (hE_open.mem_nhds hx_Q)).congr_of_eventuallyEq hev).contDiffWithinAt
    · rcases hx with hx_c | hx_Q
      · have hev : Z_ext =ᶠ[nhds x] S₀.Z_col := by
          filter_upwards [hU_core_open.mem_nhds hx_c] with y hy using hZ_on_Wcore y hy
        unfold lieDerivMetric4
        have hp : ∀ c d : Fin 4, pderiv4 c (fun z => Z_ext z d) x =
            pderiv4 c (fun z => S₀.Z_col z d) x :=
          fun c d => pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz d) c
        simp_rw [hev.self_of_nhds, hp]
        exact S₀.periodic_collar_flow.killing.killing x (hWcore_sub_Wcol hx_c) a b
      · have hev : Z_ext =ᶠ[nhds x] A.Z := by
          filter_upwards [hE_open.mem_nhds hx_Q] with y hy using hZ_on_Q y hy
        unfold lieDerivMetric4
        have hp : ∀ c d : Fin 4, pderiv4 c (fun z => Z_ext z d) x =
            pderiv4 c (fun z => A.Z z d) x :=
          fun c d => pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz d) c
        simp_rw [hev.self_of_nhds, hp]
        exact A.periodic_flow.killing.killing x hx_Q a b
  have hZ_comm : ∀ x ∈ U_ext, lieBracket4 stationaryVec4 Z_ext x = 0 := by
    intro x hx
    rcases hx with hx_c | hx_Q
    · have hev : Z_ext =ᶠ[nhds x] S₀.Z_col := by
        filter_upwards [hU_core_open.mem_nhds hx_c] with y hy using hZ_on_Wcore y hy
      ext μ; unfold lieBracket4
      have hp : ∀ c : Fin 4, pderiv4 c (fun z => Z_ext z μ) x =
          pderiv4 c (fun z => S₀.Z_col z μ) x :=
        fun c => pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz μ) c
      simp_rw [hev.self_of_nhds, hp]
      exact congr_fun (S₀.periodic_collar_flow.commutes_stationary x (hWcore_sub_Wcol hx_c)) μ
    · have hev : Z_ext =ᶠ[nhds x] A.Z := by
        filter_upwards [hE_open.mem_nhds hx_Q] with y hy using hZ_on_Q y hy
      ext μ; unfold lieBracket4
      have hp : ∀ c : Fin 4, pderiv4 c (fun z => Z_ext z μ) x =
          pderiv4 c (fun z => A.Z z μ) x :=
        fun c => pderiv4_eq_of_eventuallyEq (hev.mono fun z hz => congr_fun hz μ) c
      simp_rw [hev.self_of_nhds, hp]
      exact congr_fun (A.periodic_flow.commutes_stationary x hx_Q) μ
  have hΦ_maps : ∀ θ : ℝ, ∀ x ∈ U_ext, Φ_ext θ x ∈ U_ext := by
    intro θ x hx
    rcases hx with hx_c | hx_Q
    · rw [hΦ_on_Wcore θ x hx_c]
      have hx_col : x ∈ stationaryCylinder4 S₀.W_col := hWcore_sub_Wcol hx_c
      refine Or.inl ?_
      rw [S₀.spatialProj4_Φ_col θ hx_col]
      exact hW_core_flow θ _ hx_c
    · rw [hΦ_on_Q θ x hx_Q]
      exact Or.inr (A.periodic_flow.flow_maps θ x hx_Q)
  have hΦ_smooth : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => Φ_ext p.1 p.2 μ) (Set.univ ×ˢ U_ext) := by
    intro μ p ⟨_, hp⟩
    rcases hp with hp_c | hp_Q
    · have hev : (fun r : ℝ × Vec4 => Φ_ext r.1 r.2 μ) =ᶠ[nhds p]
          fun r : ℝ × Vec4 => S₀.Φ_col r.1 r.2 μ := by
        filter_upwards [(isOpen_univ.prod hU_core_open).mem_nhds ⟨trivial, hp_c⟩] with r hr
        exact congr_fun (hΦ_on_Wcore r.1 r.2 hr.2) μ
      exact (((S₀.periodic_collar_flow.flow_smooth μ).contDiffAt
        ((isOpen_univ.prod (isOpen_stationaryCylinder4 S₀.W_col_open)).mem_nhds
          ⟨trivial, hWcore_sub_Wcol hp_c⟩)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hev : (fun r : ℝ × Vec4 => Φ_ext r.1 r.2 μ) =ᶠ[nhds p]
          fun r : ℝ × Vec4 => A.Φ r.1 r.2 μ := by
        filter_upwards [(isOpen_univ.prod hE_open).mem_nhds ⟨trivial, hp_Q⟩] with r hr
        exact congr_fun (hΦ_on_Q r.1 r.2 hr.2) μ
      exact (((A.periodic_flow.flow_smooth μ).contDiffAt
        ((isOpen_univ.prod hE_open).mem_nhds ⟨trivial, hp_Q⟩)).congr_of_eventuallyEq
          hev).contDiffWithinAt
  have hper_flow : IsEffectivePeriodicKillingFlow4 Z_ext Φ_ext S₀.g U_ext :=
    { killing := hZ_kill
      commutes_stationary := hZ_comm
      flow_smooth := hΦ_smooth
      flow_maps := hΦ_maps
      flow_zero := fun x hx => by
        rcases hx with hx_c | hx_Q
        · rw [hΦ_on_Wcore 0 x hx_c]
          exact S₀.periodic_collar_flow.flow_zero x (hWcore_sub_Wcol hx_c)
        · rw [hΦ_on_Q 0 x hx_Q]; exact A.periodic_flow.flow_zero x hx_Q
      flow_add := fun θ₁ θ₂ x hx => by
        rcases hx with hx_c | hx_Q
        · have hx₂_c : spatialProj4 (S₀.Φ_col θ₂ x) ∈ W_core := by
            rw [S₀.spatialProj4_Φ_col θ₂ (hWcore_sub_Wcol hx_c)]
            exact hW_core_flow θ₂ _ hx_c
          rw [hΦ_on_Wcore (θ₁ + θ₂) x hx_c, hΦ_on_Wcore θ₂ x hx_c,
              hΦ_on_Wcore θ₁ _ hx₂_c]
          exact S₀.periodic_collar_flow.flow_add θ₁ θ₂ x (hWcore_sub_Wcol hx_c)
        · have hx₂_Q : A.Φ θ₂ x ∈ S₀.exteriorDomain := A.periodic_flow.flow_maps θ₂ x hx_Q
          rw [hΦ_on_Q (θ₁ + θ₂) x hx_Q, hΦ_on_Q θ₂ x hx_Q, hΦ_on_Q θ₁ _ hx₂_Q]
          exact A.periodic_flow.flow_add θ₁ θ₂ x hx_Q
      flow_stationary := fun θ s x hx => by
        have hsx_sp : spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
          ext i; simp [stationaryFlow4, spacetimePoint4, spatialProj4]
        rcases hx with hx_c | hx_Q
        · have hsx_c : stationaryFlow4 s x ∈ stationaryCylinder4 W_core := by
            change spatialProj4 (stationaryFlow4 s x) ∈ W_core; rwa [hsx_sp]
          rw [hΦ_on_Wcore θ _ hsx_c, hΦ_on_Wcore θ x hx_c]
          exact S₀.periodic_collar_flow.flow_stationary θ s x (hWcore_sub_Wcol hx_c)
        · have hsx_Q : stationaryFlow4 s x ∈ S₀.exteriorDomain := by
            change spatialProj4 (stationaryFlow4 s x) ∈ S₀.Q; rwa [hsx_sp]
          rw [hΦ_on_Q θ _ hsx_Q, hΦ_on_Q θ x hx_Q]
          exact A.periodic_flow.flow_stationary θ s x hx_Q
      flow_generator := fun x hx μ => by
        rcases hx with hx_c | hx_Q
        · have hfn : (fun θ => Φ_ext θ x μ) = fun θ => S₀.Φ_col θ x μ :=
            funext fun θ => congr_fun (hΦ_on_Wcore θ x hx_c) μ
          rw [hfn, hZ_on_Wcore x hx_c]
          exact S₀.periodic_collar_flow.flow_generator x (hWcore_sub_Wcol hx_c) μ
        · have hfn : (fun θ => Φ_ext θ x μ) = fun θ => A.Φ θ x μ :=
            funext fun θ => congr_fun (hΦ_on_Q θ x hx_Q) μ
          rw [hfn, hZ_on_Q x hx_Q]
          exact A.periodic_flow.flow_generator x hx_Q μ
      flow_period := fun x hx => by
        rcases hx with hx_c | hx_Q
        · rw [hΦ_on_Wcore _ x hx_c]
          exact S₀.periodic_collar_flow.flow_period x (hWcore_sub_Wcol hx_c)
        · rw [hΦ_on_Q _ x hx_Q]; exact A.periodic_flow.flow_period x hx_Q
      effective_period := fun θ h0 hlt => by
        obtain ⟨x, hxQ, hne⟩ := A.periodic_flow.effective_period θ h0 hlt
        exact ⟨x, Or.inr hxQ, by rw [hΦ_on_Q θ x hxQ]; exact hne⟩ }
  -- 6. Connectedness of `U_ext`, axis point `x_ax ∈ U_ext`, Papapetrou circularity, & `ω^Z_0 = 0`:
  have hU_ext_conn : IsPreconnected U_ext := by
    have hmap : U_ext = (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) '' (Set.univ ×ˢ W_ext) := by
      ext x
      constructor
      · intro hx
        refine ⟨(x 0, spatialProj4 x), ⟨trivial, hx⟩, ?_⟩
        exact spacetimePoint4_eta x
      · rintro ⟨⟨t, q⟩, ⟨_, hq⟩, rfl⟩
        change spatialProj4 (spacetimePoint4 t q) ∈ W_ext
        rwa [spatialProj4_spacetimePoint4]
    rw [hmap]
    have hcont : Continuous (fun p : ℝ × Vec3 => spacetimePoint4 p.1 p.2) := by
      apply continuous_pi
      intro μ; refine Fin.cases ?_ ?_ μ
      · exact continuous_fst
      · intro i; exact (continuous_apply i).comp continuous_snd
    exact (isPreconnected_univ.prod hW_ext_conn.isPreconnected).image _ hcont.continuousOn
  have hU_ext_sub_Ω : U_ext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono hW_ext_sub_Ω
  obtain ⟨x_ax, hx_ax_Q, hZ_ax_Q⟩ := A.axis_nonempty
  have hx_ax_U : x_ax ∈ U_ext := Or.inr hx_ax_Q
  have hZ_ax : Z_ext x_ax = 0 := by rw [hZ_on_Q x_ax hx_ax_Q]; exact hZ_ax_Q
  have hcirc : SatisfiesPapapetrouCircularity4 stationaryVec4 Z_ext S₀.g U_ext :=
    (papapetrou_circularity_of_zero_point S₀ hU_ext_open hU_ext_conn hU_ext_sub_Ω
      hZ_kill hZ_comm hx_ax_U hZ_ax).1
  have htw0 : ∀ x ∈ U_ext, twistOneForm4 S₀.g Z_ext x 0 = 0 := by
    intro x hx
    have hvacU : SatisfiesEinsteinVacuum4 S₀.g U_ext :=
      { open_domain := hU_ext_open
        smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hU_ext_sub_Ω
        lorentzian := fun y hy => S₀.vacuum.lorentzian y (hU_ext_sub_Ω hy)
        ricci_zero := fun y hy => S₀.vacuum.ricci_zero y (hU_ext_sub_Ω hy) }
    have hTU : IsKillingField4 stationaryVec4 S₀.g U_ext :=
      { smooth := fun μ => (S₀.stationary_killing.smooth μ).mono hU_ext_sub_Ω
        killing := fun y hy => S₀.stationary_killing.killing y (hU_ext_sub_Ω hy) }
    have hconst := twist_contraction_const_of_commuting_killing_vacuum
      hvacU hU_ext_conn hZ_kill hTU hZ_comm hx_ax_U hx
    have hax0 : ∀ u : Fin 4, twistOneForm4 S₀.g Z_ext x_ax u = 0 := by
      intro u; unfold twistOneForm4 twistDualVec4 covectorLower4; rw [hZ_ax]; simp
    have hsum_x :
        (∑ u : Fin 4, stationaryVec4 x u * twistOneForm4 S₀.g Z_ext x u) =
        twistOneForm4 S₀.g Z_ext x 0 := by
      simp [stationaryVec4, basisVec4_apply]
    rw [← hsum_x, ← hconst.symm]
    simp [hax0]
  exact ⟨
    { r_ball := r_ball
      r_ball_gt_r_in := hr_ball_gt_rin
      r_ball_gt_half := hr_ball_gt_half
      r_ball_lt_one := hr_ball_lt1
      W_inv := W_core
      W_inv_open := hW_core_open
      W_inv_sub := hW_core_sub_inv.trans hWinv_sub
      horizon_sub_W_inv := hH_sub_core
      W_inv_flow_invariant := hW_core_flow
      W_ball := W_ball
      W_ball_eq_image := rfl
      W_ball_eq_preimage := hW_ball_pre
      W_ball_open := hW_ball_open
      W_ball_connected := hW_ball_conn
      W_ball_sub_Ω₃ := hW_ball_sub_Ω
      Q_sub_W_ball := hQ_sub_W_ball
      horizon_sub_W_ball := hH_sub_W_ball
      W_ball_sub_union := hW_ball_sub_core_union
      W_ext := W_ext
      W_ext_eq := rfl
      W_ext_open := hW_ext_open
      W_ext_connected := hW_ext_conn
      W_ext_sub_Ω₃ := hW_ext_sub_Ω
      Z_ext := Z_ext
      Φ_ext := Φ_ext
      agrees_Z_on_Q := hZ_on_Q
      agrees_Z_on_W_inv := hZ_on_Wcore
      agrees_Φ_on_Q := hΦ_on_Q
      agrees_Φ_on_W_inv := hΦ_on_Wcore
      periodic_flow := hper_flow
      circularity := hcirc
      twist_zero_comp := htw0 }⟩

/-! ### 3. Corotating horizon frame sign `σ_J`, global axial twist `u₃`, & NHEK horizon profile -/

/-- Canonical `4 × 4` corotating horizon frame matrix `[K̃(p_w) | L(w) | d(horizonEmbed4)_w(V_u3 w) | Z_col(p_w)]`
at `w ∈ S₀.regSphere3`. -/
def corotHorizonFrameMat4 (S₀ : RotatingDegenerateVacuumExterior4) (w : Vec3) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let p := S₀.horizonEmbed4 w
  Matrix.of fun μ b =>
    match b with
    | 0 => S₀.orientedGen4 p μ
    | 1 => S₀.outwardNull4 w μ
    | 2 => fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w) μ
    | 3 => S₀.Z_col p μ

lemma corotHorizonFrameMat4_gram_eq
    (S₀ : RotatingDegenerateVacuumExterior4) {w : Vec3} (hw : w ∈ S₀.regSphere3) :
    let F := corotHorizonFrameMat4 S₀ w
    F.transpose * S₀.g (S₀.horizonEmbed4 w) * F =
      corotHorizonMat4 (S₀.horizonOrbitNormSq3 w) := by
  intro F
  have hw_sph : w ∈ unitSphere3 := hw.1
  have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw_sph
  let p := S₀.horizonEmbed4 w
  have hp_hor : p ∈ stationaryCylinder4 S₀.horizonSection3 :=
    S₀.horizonEmbed4_maps_horizon hw_sph
  have hgs : (S₀.g p).IsSymm :=
    (S₀.vacuum.lorentzian _ (S₀.W_col_sub (S₀.horizonEmbed4_maps_collar hw_ssh))).symm
  obtain ⟨hV_tang, hV_orth, -, hV_norm⟩ := S₀.horizonMeridionalVec3_props hw
  have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
    S₀.sphereGen3_tangent_unitSphere3 hw_sph
  have hcol : ∀ a b : Fin 4,
      (F.transpose * S₀.g p * F) a b =
        bilinForm4 (S₀.g p) (fun μ => F μ a) (fun μ => F μ b) := by
    intro a b
    unfold bilinForm4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hF2 : (fun μ => F μ 2) = S₀.tangEmbedVec4 w (S₀.horizonMeridionalVec3 w) := by
    dsimp only [F, corotHorizonFrameMat4]
    have h1 : fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w) =
        S₀.tangEmbedVec4 w (S₀.horizonMeridionalVec3 w) := by
      unfold tangEmbedVec4
      rw [tangProj3_eq_self_of_orth hV_tang]
    ext μ; simp [h1]
  have hF3 : (fun μ => F μ 3) = S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
    dsimp only [F, corotHorizonFrameMat4]
    ext μ
    change S₀.Z_col p μ = _
    rw [S₀.Z_col_horizonEmbed4 hw_ssh]
    unfold tangEmbedVec4
    rw [tangProj3_eq_self_of_orth hZ_tang]
  have h22 : bilinForm4 (S₀.g p) (fun μ => F μ 2) (fun μ => F μ 2) =
      (S₀.horizonOrbitNormSq3 w)⁻¹ := by
    rw [hF2]
    have hb := S₀.bilinForm3_sphereMetric3 w
      (S₀.horizonMeridionalVec3 w) (S₀.horizonMeridionalVec3 w)
    rw [hV_tang, zero_mul, zero_add] at hb
    change quadForm3 (S₀.sphereMetric3 w) (S₀.horizonMeridionalVec3 w) = _ at hb
    rw [← hb, hV_norm]
  have h32 : bilinForm4 (S₀.g p) (fun μ => F μ 3) (fun μ => F μ 2) = 0 := by
    rw [hF3, hF2]
    have hb := S₀.bilinForm3_sphereMetric3 w (S₀.sphereGen3 w) (S₀.horizonMeridionalVec3 w)
    rw [hZ_tang, zero_mul, zero_add] at hb
    rw [← hb, hV_orth]
  have h23 : bilinForm4 (S₀.g p) (fun μ => F μ 2) (fun μ => F μ 3) = 0 := by
    rw [bilinForm4_symm hgs, h32]
  have h33 : bilinForm4 (S₀.g p) (fun μ => F μ 3) (fun μ => F μ 3) =
      S₀.horizonOrbitNormSq3 w := by
    rw [hF3]
    have hb := S₀.bilinForm3_sphereMetric3 w (S₀.sphereGen3 w) (S₀.sphereGen3 w)
    rw [hZ_tang, zero_mul, zero_add] at hb
    exact hb.symm
  ext a b
  rw [hcol a b]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotHorizonMat4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · exact S₀.orientedGen4_null_on_horizon hp_hor
  · exact S₀.bilinForm4_orientedGen4_outwardNull4 hw_sph
  · rw [hF2]; exact S₀.orientedGen4_orth_tangEmbedVec4 hw_sph _
  · rw [hF3]; exact S₀.orientedGen4_orth_tangEmbedVec4 hw_sph _
  · rw [bilinForm4_symm hgs]; exact S₀.bilinForm4_orientedGen4_outwardNull4 hw_sph
  · exact S₀.outwardNull4_null hw_sph
  · rw [hF2]; exact S₀.outwardNull4_orth_tangEmbedVec4 hw_sph _
  · rw [hF3]; exact S₀.outwardNull4_orth_tangEmbedVec4 hw_sph _
  · rw [bilinForm4_symm hgs, hF2]; exact S₀.orientedGen4_orth_tangEmbedVec4 hw_sph _
  · rw [bilinForm4_symm hgs, hF2]; exact S₀.outwardNull4_orth_tangEmbedVec4 hw_sph _
  · exact h22
  · exact h23
  · rw [bilinForm4_symm hgs, hF3]; exact S₀.orientedGen4_orth_tangEmbedVec4 hw_sph _
  · rw [bilinForm4_symm hgs, hF3]; exact S₀.outwardNull4_orth_tangEmbedVec4 hw_sph _
  · exact h32
  · exact h33

/-- Constant orientation sign `σ_J ∈ {1, -1}` of `corotHorizonFrameMat4 S₀` across path-connected
`S₀.regSphere3`. -/
lemma exists_corotHorizonFrameMat4_sign
    (S₀ : RotatingDegenerateVacuumExterior4) :
    ∃ σ_J : ℝ, (σ_J = 1 ∨ σ_J = -1) ∧
      ∀ w ∈ S₀.regSphere3,
        (corotHorizonFrameMat4 S₀ w).det ≠ 0 ∧
        (corotHorizonFrameMat4 S₀ w).det / |(corotHorizonFrameMat4 S₀ w).det| = σ_J := by
  have hdet_ne : ∀ w ∈ S₀.regSphere3, (corotHorizonFrameMat4 S₀ w).det ≠ 0 := by
    intro w hw h0
    have hP_pos : 0 < S₀.horizonOrbitNormSq3 w := S₀.horizonOrbitNormSq3_pos_on_regSphere3 hw
    have hu : IsUnit (corotHorizonMat4 (S₀.horizonOrbitNormSq3 w)).det :=
      corotHorizonMat4_isUnit_det (ne_of_gt hP_pos)
    rw [← corotHorizonFrameMat4_gram_eq S₀ hw, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, h0, zero_mul, zero_mul, isUnit_iff_ne_zero] at hu
    exact hu rfl
  -- Continuity of `(corotHorizonFrameMat4 S₀ ·).det` on `S₀.regShell3`:
  have hentry_cd : ∀ μ b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun w => corotHorizonFrameMat4 S₀ w μ b) S₀.regShell3 := by
    intro μ b
    have hrsh_ssh : S₀.regShell3 ⊆ S₀.sphereShell3 :=
      fun _ hw => S₀.outwardShell3_sub_sphereShell3 hw.1
    have hemb_cd : ContDiffOn ℝ (⊤ : ℕ∞) S₀.horizonEmbed4 S₀.regShell3 :=
      S₀.contDiffOn_horizonEmbed4.mono hrsh_ssh
    have hemb_maps : MapsTo S₀.horizonEmbed4 S₀.regShell3 (stationaryCylinder4 S₀.W_col) :=
      fun _ hw => S₀.horizonEmbed4_maps_collar (hrsh_ssh hw)
    fin_cases b <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, corotHorizonFrameMat4, Matrix.of_apply]
    · exact ((S₀.isKillingField_orientedGen4.smooth μ).comp hemb_cd hemb_maps)
    · exact ((coordCLM4 μ).contDiff.comp_contDiffOn
        (S₀.contDiffOn_outwardNull4.mono fun _ hw => hw.1))
    · have hfd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w => fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) S₀.regShell3 :=
        ((S₀.contDiffOn_horizonEmbed4.fderiv_of_isOpen S₀.isOpen_sphereShell3
          (by simp)).mono hrsh_ssh).clm_apply S₀.contDiffOn_horizonMeridionalVec3
      exact (coordCLM4 μ).contDiff.comp_contDiffOn hfd
    · exact ((S₀.periodic_collar_flow.killing.smooth μ).comp hemb_cd hemb_maps)
  have hdet_cont : ContinuousOn (fun w => (corotHorizonFrameMat4 S₀ w).det) S₀.regSphere3 := by
    have hdet_sh : ContDiffOn ℝ (⊤ : ℕ∞) (fun w => (corotHorizonFrameMat4 S₀ w).det)
        S₀.regShell3 := by
      have hfn : (fun w => (corotHorizonFrameMat4 S₀ w).det) = fun w =>
          ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (((corotHorizonFrameMat4 S₀ w (σ 0) 0 * corotHorizonFrameMat4 S₀ w (σ 1) 1) *
                corotHorizonFrameMat4 S₀ w (σ 2) 2) * corotHorizonFrameMat4 S₀ w (σ 3) 3) := by
        ext w; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
          simp [hσ, Fin.prod_univ_four, mul_assoc]
      rw [hfn]
      exact ContDiffOn.sum fun σ _ =>
        contDiffOn_const.mul
          ((((hentry_cd (σ 0) 0).mul (hentry_cd (σ 1) 1)).mul (hentry_cd (σ 2) 2)).mul
            (hentry_cd (σ 3) 3))
    exact hdet_sh.continuousOn.mono S₀.regSphere3_sub_regShell3
  let sgn : Vec3 → ℝ := fun w =>
    (corotHorizonFrameMat4 S₀ w).det / |(corotHorizonFrameMat4 S₀ w).det|
  have hsgn_cont : ContinuousOn sgn S₀.regSphere3 :=
    hdet_cont.div hdet_cont.abs fun w hw => abs_ne_zero.mpr (hdet_ne w hw)
  have hsgn_cases : ∀ w ∈ S₀.regSphere3, sgn w = 1 ∨ sgn w = -1 := by
    intro w hw
    rcases lt_or_gt_of_ne (hdet_ne w hw) with hlt | hgt
    · right; dsimp [sgn]; rw [abs_of_neg hlt]; field_simp [ne_of_lt hlt]
    · left; dsimp [sgn]; rw [abs_of_pos hgt]; exact div_self (ne_of_gt hgt)
  have hpc := S₀.isPathConnected_regSphere3
  obtain ⟨w₀, hw₀⟩ := hpc.nonempty
  refine ⟨sgn w₀, hsgn_cases w₀ hw₀, fun w hw => ⟨hdet_ne w hw, ?_⟩⟩
  obtain ⟨γ, hγ_in⟩ := hpc.joinedIn w₀ hw₀ w hw
  let g_path : unitInterval → ℝ := fun t => sgn (γ t)
  have hg_cont : Continuous g_path :=
    hsgn_cont.comp_continuous γ.continuous fun t => hγ_in t
  have hg_cases : ∀ t : unitInterval, g_path t = 1 ∨ g_path t = -1 :=
    fun t => hsgn_cases (γ t) (hγ_in t)
  have hU_open : IsOpen (g_path ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hg_cont
  have hV_open : IsOpen (g_path ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hg_cont
  have hcov : (Set.univ : Set unitInterval) ⊆
      (g_path ⁻¹' Set.Ioi 0) ∪ (g_path ⁻¹' Set.Iio 0) := by
    intro t _
    rcases hg_cases t with h1 | hm1
    · left; change 0 < g_path t; linarith
    · right; change g_path t < 0; linarith
  have hg0 : g_path 0 = sgn w₀ := by simp [g_path]
  have hg1 : g_path 1 = sgn w := by simp [g_path]
  by_contra hne
  rcases hg_cases 0 with h0_p | h0_n <;> rcases hg_cases 1 with h1_p | h1_n
  · exact hne (hg1.symm.trans (h1_p.trans (h0_p.symm.trans hg0)))
  · obtain ⟨t, _, ht⟩ := isPreconnected_univ _ _ hU_open hV_open hcov
      ⟨0, Set.mem_univ _, by change 0 < g_path 0; linarith⟩
      ⟨1, Set.mem_univ _, by change g_path 1 < 0; linarith⟩
    exact absurd (lt_trans ht.1 ht.2) (lt_irrefl _)
  · obtain ⟨t, _, ht⟩ := isPreconnected_univ _ _ hU_open hV_open hcov
      ⟨1, Set.mem_univ _, by change 0 < g_path 1; linarith⟩
      ⟨0, Set.mem_univ _, by change g_path 0 < 0; linarith⟩
    exact absurd (lt_trans ht.1 ht.2) (lt_irrefl _)
  · exact hne (hg1.symm.trans (h1_n.trans (h0_n.symm.trans hg0)))

/-- Bundled global `C^∞` axial Ernst twist potential `u₃ : E_col.W_ball → ℝ` and NHEK horizon
calibration data `(U_H, y_S, U_tot, M, k, σ_J, u_south, u_north)`. -/
structure GlobalAxialTwistData4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A) where
  U_H : Vec3 → ℝ
  y_S : Vec3 → ℝ
  U_tot : ℝ
  M : ℝ
  k : ℝ
  σ_J : ℝ
  u_south : Vec3
  u_north : Vec3
  U_tot_pos : 0 < U_tot
  M_pos : 0 < M
  U_tot_eq_four_M_sq : U_tot = 4 * M ^ 2
  k_cases : k = 1 ∨ k = -1
  σ_J_cases : σ_J = 1 ∨ σ_J = -1
  corot_frame_sign :
    ∀ w ∈ S.toExterior.regSphere3,
      (corotHorizonFrameMat4 S.toExterior w).det ≠ 0 ∧
      (corotHorizonFrameMat4 S.toExterior w).det /
        |(corotHorizonFrameMat4 S.toExterior w).det| = σ_J
  U_H_smooth : ContDiffOn ℝ (⊤ : ℕ∞) U_H (exteriorBall3 (1 / 2 : ℝ))
  U_H_fderiv : ∀ y ∈ exteriorBall3 (1 / 2 : ℝ), HasFDerivAt U_H (S.toExterior.horizonMomentOneForm3 y) y
  y_S_def : ∀ y : Vec3, y_S y = 1 - 2 * U_H y / U_tot
  y_S_smooth : ContDiffOn ℝ (⊤ : ℕ∞) y_S (exteriorBall3 (1 / 2 : ℝ))
  y_S_invariant : ∀ α : ℝ, ∀ w ∈ unitSphere3, y_S (S.toExterior.sphereFlow3 α w) = y_S w
  y_S_bounds : ∀ w ∈ unitSphere3, -1 ≤ y_S w ∧ y_S w ≤ 1
  u_south_mem : u_south ∈ unitSphere3
  u_south_gen_zero : S.toExterior.sphereGen3 u_south = 0
  y_S_south : y_S u_south = 1
  u_north_mem : u_north ∈ unitSphere3
  u_north_gen_zero : S.toExterior.sphereGen3 u_north = 0
  y_S_north : y_S u_north = -1
  horizon_orbit_norm_eq :
    ∀ w ∈ unitSphere3,
      S.toExterior.horizonOrbitNormSq3 w = U_tot * (1 - y_S w ^ 2) / (1 + y_S w ^ 2)
  sphere_gen_zero_iff :
    ∀ w ∈ unitSphere3, S.toExterior.sphereGen3 w = 0 ↔ (y_S w = 1 ∨ y_S w = -1)
  horizon_twist_meridional_eq :
    ∀ w ∈ S.toExterior.regSphere3,
      S.toExterior.horizonTwistMeridional3 w = 4 * y_S w / (U_tot * (1 + y_S w ^ 2))
  horizon_twist_axial_eq :
    ∀ w ∈ unitSphere3,
      S.toExterior.horizonTwistAxial3 w = 4 * k * (1 - y_S w ^ 2) / (1 + y_S w ^ 2) ^ 2
  horizon_redshift_eq :
    ∀ w ∈ unitSphere3,
      S.toExterior.horizonRedshiftCoeff3 w =
        4 * (y_S w ^ 4 + 6 * y_S w ^ 2 - 3) / (U_tot * (1 + y_S w ^ 2) ^ 3)
  u₃ : Vec3 → ℝ
  u₃_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u₃ E_col.W_ball
  u₃_pderiv3 :
    ∀ q ∈ E_col.W_ball, ∀ i : Fin 3,
      pderiv3 i u₃ q =
        twistOneForm4 S.toExterior.g E_col.Z_ext (spacetimePoint4 0 q) i.succ
  u₃_pderiv4 :
    ∀ x ∈ stationaryCylinder4 E_col.W_ball, ∀ μ : Fin 4,
      pderiv4 μ (fun y => u₃ (spatialProj4 y)) x =
        twistOneForm4 S.toExterior.g E_col.Z_ext x μ
  u₃_invariant_Q :
    ∀ (θ : ℝ), ∀ q ∈ S.toExterior.Q,
      u₃ (exteriorSpatialFlow3 S A θ q) = u₃ q
  u₃_fderiv_zero_of_axis :
    ∀ q ∈ E_col.W_ball, E_col.Z_ext (spacetimePoint4 0 q) = 0 →
      fderiv ℝ u₃ q = 0
  u₃_on_horizon :
    ∀ w ∈ unitSphere3,
      u₃ (S.toExterior.Ψ₃ w) = -8 * M ^ 2 * σ_J * k * y_S w / (1 + (y_S w) ^ 2)


/-- Self-contraction `∑_σ X^σ ω^X_σ = 0` of the Ernst twist 1-form with its own vector field. -/
lemma twistOneForm4_self_contraction_eq_zero
    {g : Sym2Field4} (X : VecField4) {x : Vec4} (hgs : (g x).IsSymm) :
    (∑ σ : Fin 4, X x σ * twistOneForm4 g X x σ) = 0 := by
  have hsym : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    have := congr_fun (congr_fun hgs b) a
    simpa [Matrix.transpose_apply] using this
  unfold twistOneForm4
  have hpull :
      (∑ σ : Fin 4, X x σ *
        (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α)) =
      -(Real.sqrt (-(g x).det))⁻¹ *
        ∑ α : Fin 4, covectorLower4 g X x α * twistDualVec4 g X x α := by
    rw [Finset.mul_sum]
    have h1 : ∀ σ : Fin 4,
        X x σ * (-(Real.sqrt (-(g x).det))⁻¹ * ∑ α : Fin 4, g x σ α * twistDualVec4 g X x α) =
        ∑ α : Fin 4, -(Real.sqrt (-(g x).det))⁻¹ * (g x α σ * X x σ) * twistDualVec4 g X x α := by
      intro σ
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hsym σ α]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    unfold covectorLower4
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull]
  suffices h0 : (∑ α : Fin 4, covectorLower4 g X x α * twistDualVec4 g X x α) = 0 by
    rw [h0, mul_zero]
  unfold twistDualVec4
  let L : Fin 4 → ℝ := covectorLower4 g X x
  let C : Fin 4 → Fin 4 → ℝ := covDerivCovec4 g X x
  have hswap :
      (∑ α : Fin 4, L α * ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        leviCivita4 α μ γ δ * L μ * C γ δ) =
      ∑ γ : Fin 4, ∑ δ : Fin 4, C γ δ *
        (∑ α : Fin 4, ∑ μ : Fin 4, leviCivita4 α μ γ δ * L α * L μ) := by
    have ha : ∀ α : Fin 4,
        L α * (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 α μ γ δ * L μ * C γ δ) =
        ∑ γ : Fin 4, ∑ δ : Fin 4, C γ δ * (∑ μ : Fin 4, leviCivita4 α μ γ δ * L α * L μ) := by
      intro α
      rw [Finset.mul_sum]
      have hm : ∀ μ : Fin 4,
          L α * (∑ γ : Fin 4, ∑ δ : Fin 4, leviCivita4 α μ γ δ * L μ * C γ δ) =
          ∑ γ : Fin 4, ∑ δ : Fin 4, C γ δ * (leviCivita4 α μ γ δ * L α * L μ) := by
        intro μ
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [Finset.mul_sum]
    simp_rw [ha]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => ?_
  have hskew : (∑ α : Fin 4, ∑ μ : Fin 4, leviCivita4 α μ γ δ * L α * L μ) = 0 := by
    fin_cases γ <;> fin_cases δ <;>
      simp only [Fin.sum_univ_four, leviCivita4] <;> norm_num <;> ring
  rw [hskew, mul_zero]

/-- Time-independence of `twistOneForm4 S₀.g E_col.Z_ext` along `stationaryCylinder4 E_col.W_ext`. -/
lemma twistOneForm4_Z_ext_spacetimePoint4_eq
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {q : Vec3} (hq : q ∈ E_col.W_ext) (t : ℝ) (σ : Fin 4) :
    twistOneForm4 S.toExterior.g E_col.Z_ext (spacetimePoint4 t q) σ =
      twistOneForm4 S.toExterior.g E_col.Z_ext (spacetimePoint4 0 q) σ := by
  let S₀ := S.toExterior
  let U_ext := stationaryCylinder4 E_col.W_ext
  have hU_open : IsOpen U_ext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hU_sub : U_ext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hgU : IsSmoothLorentzianMetric4 S₀.g U_ext :=
    { open_domain := hU_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hU_sub
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hU_sub hx) }
  have hTU : IsKillingField4 stationaryVec4 S₀.g U_ext :=
    { smooth := fun μ => (S₀.stationary_killing.smooth μ).mono hU_sub
      killing := fun x hx => S₀.stationary_killing.killing x (hU_sub hx) }
  have hω_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => twistOneForm4 S₀.g E_col.Z_ext x σ) U_ext :=
    contDiffOn_twistOneForm4 hgU E_col.periodic_flow.killing σ
  let φ : ℝ → ℝ := fun s => twistOneForm4 S₀.g E_col.Z_ext (spacetimePoint4 s q) σ
  have hφ_hd : ∀ s : ℝ, HasDerivAt φ 0 s := by
    intro s
    let x_s := spacetimePoint4 s q
    have hxs : x_s ∈ U_ext := by
      change spatialProj4 x_s ∈ E_col.W_ext
      rwa [spatialProj4_spacetimePoint4]
    have hω_d : DifferentiableAt ℝ (fun x => twistOneForm4 S₀.g E_col.Z_ext x σ) x_s :=
      (((hω_cd.contDiffAt (hU_open.mem_nhds hxs)).of_le (by simp)).differentiableAt one_ne_zero)
    have hcurve_eq : (fun r : ℝ => spacetimePoint4 r q) =
        fun r : ℝ => spacetimePoint4 0 q + r • basisVec4 0 := by
      ext r μ; refine Fin.cases ?_ ?_ μ
      · simp [spacetimePoint4, basisVec4]
      · intro i; simp [spacetimePoint4, basisVec4]
    have hin : HasDerivAt (fun r : ℝ => spacetimePoint4 r q) (basisVec4 0) s := by
      rw [hcurve_eq]
      simpa using ((hasDerivAt_id' s).smul_const (basisVec4 0)).const_add (spacetimePoint4 0 q)
    have hd := hω_d.hasFDerivAt.comp_hasDerivAt s hin
    change HasDerivAt φ (pderiv4 0 (fun x => twistOneForm4 S₀.g E_col.Z_ext x σ) x_s) s at hd
    have hlie := lieDeriv_twistOneForm4_eq_zero hgU E_col.periodic_flow.killing hTU
      E_col.periodic_flow.commutes_stationary hxs σ
    have hpT : ∀ u : Fin 4, pderiv4 σ (fun z => stationaryVec4 z u) x_s = 0 :=
      fun _ => pderiv4_const _ _ _
    simp_rw [hpT, mul_zero, add_zero] at hlie
    have hsum0 :
        (∑ u : Fin 4,
          stationaryVec4 x_s u * pderiv4 u (fun z => twistOneForm4 S₀.g E_col.Z_ext z σ) x_s) =
        pderiv4 0 (fun z => twistOneForm4 S₀.g E_col.Z_ext z σ) x_s := by
      simp [stationaryVec4, basisVec4_apply]
    rw [hsum0] at hlie
    rwa [hlie] at hd
  exact is_const_of_deriv_eq_zero (fun s => (hφ_hd s).differentiableAt)
    (fun s => (hφ_hd s).deriv) t 0

private lemma pderiv4_zero_eq_deriv_at_corot {f : Vec4 → ℝ} {u : ℝ}
    (hf : DifferentiableAt ℝ f ![0, 0, u, 0]) :
    pderiv4 0 f ![0, 0, u, 0] = deriv (fun t : ℝ => f ![t, 0, u, 0]) 0 := by
  unfold pderiv4
  have hin : HasDerivAt (fun t : ℝ => (![t, 0, u, 0] : Vec4)) (basisVec4 0) 0 := by
    have heq : (fun t : ℝ => (![t, 0, u, 0] : Vec4)) =
        fun t : ℝ => (![0, 0, u, 0] : Vec4) + t • basisVec4 0 := by
      ext t k; fin_cases k <;> simp [basisVec4]
    rw [heq]
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (basisVec4 0)).const_add (![0, 0, u, 0] : Vec4)
  exact (hf.hasFDerivAt.comp_hasDerivAt 0 hin).deriv.symm

private lemma corotHorizonMat4_det_eq_neg_one {p : ℝ} (hp : p ≠ 0) :
    (corotHorizonMat4 p).det = -1 := by
  have h := sum_leviCivita4_mul_four_eq_det (corotHorizonMat4 p) 0 1 2 3
  have h0123 : leviCivita4 0 1 2 3 = 1 := by unfold leviCivita4; norm_num
  rw [h0123, one_mul] at h
  rw [← h]
  rw [Finset.sum_eq_single 1
    (fun α _ hα => by fin_cases α <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 0
    (fun μ _ hμ => by fin_cases μ <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 2
    (fun c _ hc => by fin_cases c <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  rw [Finset.sum_eq_single 3
    (fun δ _ hδ => by fin_cases δ <;> simp_all [corotHorizonMat4])
    (fun h1 => absurd (Finset.mem_univ _) h1)]
  have h1023 : leviCivita4 1 0 2 3 = -1 := by unfold leviCivita4; norm_num
  rw [h1023]
  simp [corotHorizonMat4, inv_mul_cancel₀ hp]

/-- Meridional derivative of a raw axial twist potential `u₃_raw` along any local meridional curve
`σ_u : I_u → S₀.regSphere3` (`σ_u'(u) = V_u3(σ_u u)`):
`d/du [u₃_raw(Ψ₃(σ_u u))] = σ_J * B_φ(σ_u u)`. -/
private lemma corot_horizon_meridional_twist_deriv
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A)
    {σ_J : ℝ}
    (hσ_J_sign : ∀ w ∈ S.toExterior.regSphere3,
      (corotHorizonFrameMat4 S.toExterior w).det ≠ 0 ∧
      (corotHorizonFrameMat4 S.toExterior w).det /
        |(corotHorizonFrameMat4 S.toExterior w).det| = σ_J)
    {u₃_raw : Vec3 → ℝ}
    (hu₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₃_raw E_col.W_ball)
    (hu₃_p4 : ∀ x ∈ stationaryCylinder4 E_col.W_ball, ∀ μ : Fin 4,
      pderiv4 μ (fun y => u₃_raw (spatialProj4 y)) x =
        twistOneForm4 S.toExterior.g E_col.Z_ext x μ)
    {I_u : Set ℝ} (hI_u : IsOpen I_u)
    {σ_u : ℝ → Vec3}
    (hσ_cd : ContDiffOn ℝ (⊤ : ℕ∞) σ_u I_u)
    (hσ_reg : ∀ u ∈ I_u, σ_u u ∈ S.toExterior.regSphere3)
    (hσ_hd : ∀ u ∈ I_u, HasDerivAt σ_u (S.toExterior.horizonMeridionalVec3 (σ_u u)) u)
    {u : ℝ} (hu : u ∈ I_u) :
    HasDerivAt (fun s : ℝ => u₃_raw (S.toExterior.Ψ₃ (σ_u s)))
      (σ_J * S.toExterior.horizonTwistAxial3 (σ_u u)) u := by
  let S₀ := S.toExterior
  let w := σ_u u
  have hw_reg : w ∈ S₀.regSphere3 := hσ_reg u hu
  have hw_sph : w ∈ unitSphere3 := hw_reg.1
  have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw_sph
  have hw_osh : w ∈ S₀.outwardShell3 := (S₀.regSphere3_sub_regShell3 hw_reg).1
  let p_u : Vec4 := S₀.horizonEmbed4 w
  have hp_H : p_u ∈ stationaryCylinder4 S₀.horizonSection3 := S₀.horizonEmbed4_maps_horizon hw_sph
  let Uinv : Set Vec4 := stationaryCylinder4 E_col.W_inv
  let Ucol : Set Vec4 := stationaryCylinder4 S₀.W_col
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  have hUinv_open : IsOpen Uinv := isOpen_stationaryCylinder4 E_col.W_inv_open
  have hUcol_open : IsOpen Ucol := isOpen_stationaryCylinder4 S₀.W_col_open
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUinv_sub_col : Uinv ⊆ Ucol :=
    stationaryCylinder4_mono (E_col.W_inv_sub.trans A.W_col'_sub)
  have hUinv_sub_ext : Uinv ⊆ Uext := by
    dsimp only [Uinv, Uext]
    rw [E_col.W_ext_eq]
    exact stationaryCylinder4_mono Set.subset_union_left
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hp_inv : p_u ∈ Uinv := E_col.horizon_sub_W_inv hp_H
  have hp_col : p_u ∈ Ucol := hUinv_sub_col hp_inv
  have hp_ball : p_u ∈ stationaryCylinder4 E_col.W_ball := E_col.horizon_sub_W_ball hp_H
  -- 1. Corotating geodesic-jet map `Φ_corot` into `Uinv ⊆ Uext`:
  have hσ_osh : MapsTo σ_u I_u S₀.outwardShell3 :=
    fun s hs => (S₀.regSphere3_sub_regShell3 (hσ_reg s hs)).1
  let z₀ : ℝ → ℝ → Vec4 := fun R s => S₀.transverseJet4 (σ_u s) R
  have hz₀_prod_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => z₀ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ I_u) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun q : Vec3 × ℝ => S₀.transverseJet4 q.1 q.2) ∘
        fun p : ℝ × ℝ => (σ_u p.2, p.1))
      ((Set.univ : Set ℝ) ×ˢ I_u)
    exact S₀.contDiffOn_transverseJet4.comp
      ((hσ_cd.comp contDiff_snd.contDiffOn fun _ hp => hp.2).prodMk contDiff_fst.contDiffOn)
      fun _ hp => ⟨hσ_osh hp.2, trivial⟩
  let W_ru : Set (ℝ × ℝ) :=
    ((Set.univ : Set ℝ) ×ˢ I_u) ∩ (fun p : ℝ × ℝ => z₀ p.1 p.2) ⁻¹' Uinv
  have hW_ru_open : IsOpen W_ru :=
    hz₀_prod_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hI_u) hUinv_open
  let U_corot : Set Vec4 := (fun x : Vec4 => (x 1, x 2)) ⁻¹' W_ru
  have hU_corot_open : IsOpen U_corot :=
    hW_ru_open.preimage ((coordCLM4 1).continuous.prodMk (coordCLM4 2).continuous)
  let q_u : Vec4 := ![0, 0, u, 0]
  have hqu_corot : q_u ∈ U_corot := by
    refine ⟨⟨trivial, hu⟩, ?_⟩
    change z₀ 0 u ∈ Uinv
    dsimp only [z₀]
    rw [S₀.transverseJet4_zero]
    exact hp_inv
  let Φ_corot : Vec4 → Vec4 := fun x =>
    stationaryFlow4 (S₀.ε_K * x 0)
      (S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2)))
  have hΦ_eq_add : ∀ x : Vec4,
      Φ_corot x =
        S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2)) +
          (S₀.ε_K * x 0) • basisVec4 0 :=
    fun x => stationaryFlow4_eq_add_smul _ _
  have hΦ_maps_inv : MapsTo Φ_corot U_corot Uinv := by
    intro x hx
    have hz_inv : z₀ (x 1) (x 2) ∈ Uinv := hx.2
    have hz_col : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hz_inv
    change spatialProj4 (Φ_corot x) ∈ E_col.W_inv
    have hsp : spatialProj4 (Φ_corot x) =
        spatialProj4 (S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2))) := by
      ext i; simp [Φ_corot, stationaryFlow4, spatialProj4]
    rw [hsp, S₀.spatialProj4_Φ_col _ hz_col]
    exact E_col.W_inv_flow_invariant _ _ hz_inv
  have hΦ_col_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) ((Set.univ : Set ℝ) ×ˢ Ucol) :=
    contDiffOn_pi.mpr fun μ => S₀.periodic_collar_flow.flow_smooth μ
  have hz₀_U_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => z₀ (x 1) (x 2)) U_corot := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      ((fun p : ℝ × ℝ => z₀ p.1 p.2) ∘ fun x : Vec4 => (x 1, x 2)) U_corot
    exact hz₀_prod_cd.comp
      ((coordCLM4 1).contDiff.contDiffOn.prodMk (coordCLM4 2).contDiff.contDiffOn)
      fun _ hx => hx.1
  have hΦ_cd_corot : ContDiffOn ℝ (⊤ : ℕ∞) Φ_corot U_corot := by
    have hang_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => x 3 - S₀.ε_K * S₀.Ω_rot * x 0) U_corot :=
      (coordCLM4 3).contDiff.contDiffOn.sub
        (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn)
    have hfl_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2))) U_corot := by
      change ContDiffOn ℝ (⊤ : ℕ∞)
        ((fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) ∘
          fun x : Vec4 => (x 3 - S₀.ε_K * S₀.Ω_rot * x 0, z₀ (x 1) (x 2))) U_corot
      exact hΦ_col_joint_cd.comp (hang_cd.prodMk hz₀_U_cd)
        fun _ hx => ⟨trivial, hUinv_sub_col hx.2⟩
    have hsh_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x : Vec4 => (S₀.ε_K * x 0) • basisVec4 0) U_corot :=
      (contDiffOn_const.mul (coordCLM4 0).contDiff.contDiffOn).smul contDiffOn_const
    exact (hfl_cd.add hsh_cd).congr fun x _ => hΦ_eq_add x
  -- 2. Evaluate `Φ_corot q_u = p_u` and `jacobianMat4 Φ_corot q_u = corotHorizonFrameMat4 S₀ w`:
  have hΦ_qu : Φ_corot q_u = p_u := by
    rw [hΦ_eq_add]
    have hc0 : q_u 0 = 0 := rfl
    have hc1 : q_u 1 = 0 := rfl
    have hc2 : q_u 2 = u := rfl
    have hc3 : q_u 3 = 0 := rfl
    rw [hc0, hc1, hc2, hc3]
    simp only [mul_zero, sub_zero, zero_smul, add_zero]
    dsimp only [z₀]
    rw [S₀.transverseJet4_zero]
    exact S₀.periodic_collar_flow.flow_zero p_u hp_col
  have hJ_qu : jacobianMat4 Φ_corot q_u = corotHorizonFrameMat4 S₀ w := by
    have hΦ_d_qu : DifferentiableAt ℝ Φ_corot q_u :=
      (((hΦ_cd_corot.contDiffAt (hU_corot_open.mem_nhds hqu_corot)).of_le
        (by simp)).differentiableAt one_ne_zero)
    have hcol_eq : ∀ b : Fin 4,
        fderiv ℝ Φ_corot q_u (basisVec4 b) = fun μ => corotHorizonFrameMat4 S₀ w μ b := by
      intro b
      have hlhs : HasDerivAt (fun t : ℝ => Φ_corot (q_u + t • basisVec4 b))
          (fderiv ℝ Φ_corot q_u (basisVec4 b)) 0 := by
        have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot q_u) (q_u + (0 : ℝ) • basisVec4 b) := by
          simp only [zero_smul, add_zero]; exact hΦ_d_qu.hasFDerivAt
        exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 q_u b 0)
      fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlhs ⊢
      · have heq : (fun t : ℝ => Φ_corot (q_u + t • basisVec4 0)) =
            fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) p_u +
              (S₀.ε_K * t) • basisVec4 0 := by
          ext t μ; rw [hΦ_eq_add]
          have hc0 : (q_u + t • basisVec4 0) 0 = t := by simp [q_u, basisVec4]
          have hc1 : (q_u + t • basisVec4 0) 1 = 0 := by simp [q_u, basisVec4]
          have hc2 : (q_u + t • basisVec4 0) 2 = u := by simp [q_u, basisVec4]
          have hc3 : (q_u + t • basisVec4 0) 3 = 0 := by simp [q_u, basisVec4]
          rw [hc0, hc1, hc2, hc3]
          dsimp only [z₀]; rw [S₀.transverseJet4_zero]
          have hang : (0 : ℝ) - S₀.ε_K * S₀.Ω_rot * t = (-S₀.ε_K * S₀.Ω_rot) * t := by ring
          rw [hang]
        have hd_fl : HasDerivAt (fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) p_u)
            ((-S₀.ε_K * S₀.Ω_rot) • S₀.Z_col p_u) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => (-S₀.ε_K * S₀.Ω_rot) * t)
              (-S₀.ε_K * S₀.Ω_rot) 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-S₀.ε_K * S₀.Ω_rot)
          have hat : HasDerivAt (fun s : ℝ => S₀.Φ_col s p_u) (S₀.Z_col p_u)
              ((-S₀.ε_K * S₀.Ω_rot) * 0) := by
            rw [mul_zero]; exact S₀.hasDerivAt_Φ_col_zero hp_col
          have hc := hat.hasFDerivAt.comp_hasDerivAt 0 hlin
          change HasDerivAt (fun t : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * t) p_u) _ 0 at hc
          simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hc
        have hd_sh : HasDerivAt (fun t : ℝ => (S₀.ε_K * t) • basisVec4 0)
            (S₀.ε_K • basisVec4 0) 0 := by
          have hl : HasDerivAt (fun t : ℝ => S₀.ε_K * t) S₀.ε_K 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul S₀.ε_K
          simpa using hl.smul_const (basisVec4 0)
        rw [heq] at hlhs
        rw [hlhs.unique (hd_fl.add hd_sh)]
        ext μ
        unfold corotHorizonFrameMat4 orientedGen4 rawGen4 stationaryVec4
        dsimp only [Matrix.of_apply, p_u, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · have hev : (fun t : ℝ => Φ_corot (q_u + t • basisVec4 1)) =ᶠ[nhds 0]
            fun t : ℝ => S₀.transverseJet4 w t := by
          have hrc : Continuous (fun t : ℝ => q_u + t • basisVec4 1) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hpre : (fun t : ℝ => q_u + t • basisVec4 1) ⁻¹' U_corot ∈ nhds (0 : ℝ) := by
            refine hrc.continuousAt.preimage_mem_nhds (hU_corot_open.mem_nhds ?_)
            simpa using hqu_corot
          filter_upwards [hpre] with t ht
          rw [hΦ_eq_add]
          have hc0 : (q_u + t • basisVec4 1) 0 = 0 := by simp [q_u, basisVec4]
          have hc1 : (q_u + t • basisVec4 1) 1 = t := by simp [q_u, basisVec4]
          have hc2 : (q_u + t • basisVec4 1) 2 = u := by simp [q_u, basisVec4]
          have hc3 : (q_u + t • basisVec4 1) 3 = 0 := by simp [q_u, basisVec4]
          have hz_col : z₀ t u ∈ Ucol := hUinv_sub_col (by simpa [hc1, hc2] using ht.2)
          rw [hc0, hc1, hc2, hc3]
          simp only [mul_zero, sub_zero, zero_smul, add_zero]
          exact S₀.periodic_collar_flow.flow_zero _ hz_col
        have hrhs : HasDerivAt (S₀.transverseJet4 w) (S₀.outwardNull4 w) 0 :=
          hasDerivAt_vec4_of_coords fun μ =>
            by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 μ
        rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs]
        ext μ; rfl
      · have hev : (fun t : ℝ => Φ_corot (q_u + t • basisVec4 2)) =ᶠ[nhds 0]
            fun t : ℝ => S₀.horizonEmbed4 (σ_u (u + t)) := by
          have hrc : Continuous (fun t : ℝ => q_u + t • basisVec4 2) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hpre : (fun t : ℝ => q_u + t • basisVec4 2) ⁻¹' U_corot ∈ nhds (0 : ℝ) := by
            refine hrc.continuousAt.preimage_mem_nhds (hU_corot_open.mem_nhds ?_)
            simpa using hqu_corot
          filter_upwards [hpre] with t ht
          rw [hΦ_eq_add]
          have hc0 : (q_u + t • basisVec4 2) 0 = 0 := by simp [q_u, basisVec4]
          have hc1 : (q_u + t • basisVec4 2) 1 = 0 := by simp [q_u, basisVec4]
          have hc2 : (q_u + t • basisVec4 2) 2 = u + t := by simp [q_u, basisVec4]
          have hc3 : (q_u + t • basisVec4 2) 3 = 0 := by simp [q_u, basisVec4]
          have hz_col : z₀ 0 (u + t) ∈ Ucol := hUinv_sub_col (by simpa [hc1, hc2] using ht.2)
          rw [hc0, hc1, hc2, hc3]
          simp only [mul_zero, sub_zero, zero_smul, add_zero]
          rw [S₀.periodic_collar_flow.flow_zero _ hz_col]
          exact S₀.transverseJet4_zero (σ_u (u + t))
        have hσ_t_hd : HasDerivAt (fun t : ℝ => σ_u (u + t))
            (S₀.horizonMeridionalVec3 w) 0 := by
          have hat : HasFDerivAt σ_u
              (ContinuousLinearMap.toSpanSingleton ℝ (S₀.horizonMeridionalVec3 w)) (u + 0) := by
            rw [add_zero]; exact (hσ_hd u hu).hasFDerivAt
          have hlin : HasDerivAt (fun t : ℝ => u + t) 1 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_add u
          have hc := hat.comp_hasDerivAt 0 hlin
          change HasDerivAt (fun t : ℝ => σ_u (u + t)) _ 0 at hc
          simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hc
        have hemb_d : DifferentiableAt ℝ S₀.horizonEmbed4 w :=
          (((S₀.contDiffOn_horizonEmbed4.contDiffAt
            (S₀.isOpen_sphereShell3.mem_nhds hw_ssh)).of_le (by simp)).differentiableAt one_ne_zero)
        have hat_emb : HasFDerivAt S₀.horizonEmbed4 (fderiv ℝ S₀.horizonEmbed4 w)
            (σ_u (u + 0)) := by rw [add_zero]; exact hemb_d.hasFDerivAt
        have hrhs := HasFDerivAt.comp_hasDerivAt 0 (l := S₀.horizonEmbed4)
          (f := fun t : ℝ => σ_u (u + t)) hat_emb hσ_t_hd
        rw [(hlhs.congr_of_eventuallyEq hev.symm).unique hrhs]
        ext μ; rfl
      · have heq : (fun t : ℝ => Φ_corot (q_u + t • basisVec4 3)) =
            fun t : ℝ => S₀.Φ_col t p_u := by
          ext t μ; rw [hΦ_eq_add]
          have hc0 : (q_u + t • basisVec4 3) 0 = 0 := by simp [q_u, basisVec4]
          have hc1 : (q_u + t • basisVec4 3) 1 = 0 := by simp [q_u, basisVec4]
          have hc2 : (q_u + t • basisVec4 3) 2 = u := by simp [q_u, basisVec4]
          have hc3 : (q_u + t • basisVec4 3) 3 = t := by simp [q_u, basisVec4]
          rw [hc0, hc1, hc2, hc3]
          simp only [mul_zero, sub_zero, zero_smul, add_zero]
          dsimp only [z₀]; rw [S₀.transverseJet4_zero]
        rw [heq] at hlhs
        rw [hlhs.unique (S₀.hasDerivAt_Φ_col_zero hp_col)]
        ext μ; rfl
    ext μ b
    rw [jacobianMat4_eq_fderiv_apply hΦ_d_qu μ b, hcol_eq b]
  -- 3. Restrict to open `U_src = {x ∈ U_corot | det(DΦ_corot(x)) ≠ 0}` around `q_u`:
  have hJ_entry_cd : ∀ m d : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ_corot x m d) U_corot :=
    fun m d => contDiffOn_pderiv4_top d hU_corot_open
      ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_cd_corot)
  have hJ_det_cont : ContinuousOn (fun x => (jacobianMat4 Φ_corot x).det) U_corot := by
    have hfn : (fun x => (jacobianMat4 Φ_corot x).det) = fun x =>
        ∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (((jacobianMat4 Φ_corot x (σ 0) 0 * jacobianMat4 Φ_corot x (σ 1) 1) *
              jacobianMat4 Φ_corot x (σ 2) 2) * jacobianMat4 Φ_corot x (σ 3) 3) := by
      ext x; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
        simp [hσ, Fin.prod_univ_four, mul_assoc]
    rw [hfn]
    exact (ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul
        ((((hJ_entry_cd (σ 0) 0).mul (hJ_entry_cd (σ 1) 1)).mul (hJ_entry_cd (σ 2) 2)).mul
          (hJ_entry_cd (σ 3) 3))).continuousOn
  let U_src : Set Vec4 := U_corot ∩ (fun x => (jacobianMat4 Φ_corot x).det) ⁻¹' {(0 : ℝ)}ᶜ
  have hU_src_open : IsOpen U_src :=
    hJ_det_cont.isOpen_inter_preimage hU_corot_open isOpen_compl_singleton
  obtain ⟨hdet_qu_ne, hdet_qu_sgn⟩ := hσ_J_sign w hw_reg
  have hqu_src : q_u ∈ U_src := ⟨hqu_corot, by change (jacobianMat4 Φ_corot q_u).det ≠ 0; rwa [hJ_qu]⟩
  have hJ_src_unit : ∀ x ∈ U_src, IsUnit (jacobianMat4 Φ_corot x).det :=
    fun _ hx => isUnit_iff_ne_zero.mpr hx.2
  have hΦ_src_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_corot U_src :=
    hΦ_cd_corot.mono Set.inter_subset_left
  have hΦ_src_maps : MapsTo Φ_corot U_src Uext :=
    fun _ hx => hUinv_sub_ext (hΦ_maps_inv hx.1)
  have hgU : IsSmoothLorentzianMetric4 S₀.g Uext :=
    { open_domain := hUext_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hUext_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx) }
  let X_src : VecField4 := fun _ => basisVec4 3
  have hXs_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X_src z μ) U_src :=
    fun _ => contDiffOn_const
  have hpush : ∀ x ∈ U_src,
      (jacobianMat4 Φ_corot x).mulVec (X_src x) = E_col.Z_ext (Φ_corot x) := by
    intro x hx
    have hΦ_d : DifferentiableAt ℝ Φ_corot x :=
      (((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero)
    have hmv : (jacobianMat4 Φ_corot x).mulVec (X_src x) = fderiv ℝ Φ_corot x (basisVec4 3) := by
      ext μ
      rw [← jacobianMat4_eq_fderiv_apply hΦ_d μ 3]
      simp [X_src, Matrix.mulVec, dotProduct]
    rw [hmv]
    have hlhs : HasDerivAt (fun t : ℝ => Φ_corot (x + t • basisVec4 3))
        (fderiv ℝ Φ_corot x (basisVec4 3)) 0 := by
      have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot x) (x + (0 : ℝ) • basisVec4 3) := by
        simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
      exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x 3 0)
    have hz_col : z₀ (x 1) (x 2) ∈ Ucol := hUinv_sub_col hx.1.2
    have hΦx_inv : Φ_corot x ∈ Uinv := hΦ_maps_inv hx.1
    have hΦx_col : Φ_corot x ∈ Ucol := hUinv_sub_col hΦx_inv
    have heq : (fun t : ℝ => Φ_corot (x + t • basisVec4 3)) =
        fun t : ℝ => S₀.Φ_col t (Φ_corot x) := by
      ext t μ
      dsimp only [Φ_corot]
      have hc0 : (x + t • basisVec4 3) 0 = x 0 := by simp [basisVec4]
      have hc1 : (x + t • basisVec4 3) 1 = x 1 := by simp [basisVec4]
      have hc2 : (x + t • basisVec4 3) 2 = x 2 := by simp [basisVec4]
      have hc3 : (x + t • basisVec4 3) 3 = x 3 + t := by simp [basisVec4]
      rw [hc0, hc1, hc2, hc3]
      have hang : x 3 + t - S₀.ε_K * S₀.Ω_rot * x 0 =
          t + (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) := by ring
      rw [hang, S₀.periodic_collar_flow.flow_add t _ _ hz_col]
      have hy_col : S₀.Φ_col (x 3 - S₀.ε_K * S₀.Ω_rot * x 0) (z₀ (x 1) (x 2)) ∈ Ucol :=
        S₀.periodic_collar_flow.flow_maps _ _ hz_col
      rw [S₀.periodic_collar_flow.flow_stationary t (S₀.ε_K * x 0) _ hy_col]
    rw [heq] at hlhs
    rw [hlhs.unique (S₀.hasDerivAt_Φ_col_zero hΦx_col)]
    exact (E_col.agrees_Z_on_W_inv (Φ_corot x) hΦx_inv).symm
  -- 4. Pullback `twistOneForm4` at `q_u` and evaluate `twistOneForm4 h X_src q_u 2 = B_φ(w)`:
  let h : Sym2Field4 := pullbackSym2_4 Φ_corot S₀.g
  have hh_lor : IsSmoothLorentzianMetric4 h U_src :=
    isSmoothLorentzianMetric4_pullback_on hU_src_open hgU hΦ_src_cd hΦ_src_maps hJ_src_unit
  have hXs_kill : IsKillingField4 X_src h U_src :=
    isKillingField4_pullback_on hU_src_open hgU E_col.periodic_flow.killing
      hΦ_src_cd hΦ_src_maps hJ_src_unit hXs_cd hpush
  have hpull2 := pullback_twistOneForm4_on_open hU_src_open hgU E_col.periodic_flow.killing
    hΦ_src_cd hΦ_src_maps hJ_src_unit hXs_cd hpush hqu_src 2
  dsimp only [] at hpull2
  rw [hJ_qu, hΦ_qu, hdet_qu_sgn] at hpull2
  let P_w : ℝ := S₀.horizonOrbitNormSq3 w
  have hPw_pos : 0 < P_w := S₀.horizonOrbitNormSq3_pos_on_regSphere3 hw_reg
  have hPw_ne : P_w ≠ 0 := ne_of_gt hPw_pos
  have hh_qu : h q_u = corotHorizonMat4 P_w := by
    change (jacobianMat4 Φ_corot q_u).transpose * S₀.g (Φ_corot q_u) * jacobianMat4 Φ_corot q_u = _
    rw [hJ_qu, hΦ_qu]
    exact corotHorizonFrameMat4_gram_eq S₀ hw_reg
  have hlow3 : ∀ z : Vec4, ∀ b : Fin 4, covectorLower4 h X_src z b = h z b 3 := by
    intro z b; unfold covectorLower4; simp [X_src]
  have hp0_h13 : pderiv4 0 (fun z => h z 1 3) q_u = 0 := by
    have hd : DifferentiableAt ℝ (fun z => h z 1 3) q_u :=
      (((hh_lor.smooth 1 3).contDiffAt (hU_src_open.mem_nhds hqu_src)).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_zero_eq_deriv_at_corot hd]
    have hrc : Continuous (fun t : ℝ => (![t, 0, u, 0] : Vec4)) := by
      apply continuous_pi; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
    have hpre : (fun t : ℝ => (![t, 0, u, 0] : Vec4)) ⁻¹' U_src ∈ nhds (0 : ℝ) :=
      hrc.continuousAt.preimage_mem_nhds (hU_src_open.mem_nhds hqu_src)
    have hev : (fun t : ℝ => h ![t, 0, u, 0] 1 3) =ᶠ[nhds 0] fun _ => (0 : ℝ) := by
      filter_upwards [hpre] with t ht
      let x_t : Vec4 := ![t, 0, u, 0]
      let α_t : ℝ := -S₀.ε_K * S₀.Ω_rot * t
      have hΦ_d : DifferentiableAt ℝ Φ_corot x_t :=
        (((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds ht)).of_le (by simp)).differentiableAt
          one_ne_zero)
      have hΦ_col_d : DifferentiableAt ℝ (S₀.Φ_col α_t) p_u := by
        have hp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Vec4 => S₀.Φ_col q.1 q.2) (α_t, p_u) :=
          hΦ_col_joint_cd.contDiffAt ((isOpen_univ.prod hUcol_open).mem_nhds ⟨trivial, hp_col⟩)
        exact ((hp_cd.comp p_u (contDiffAt_const.prodMk contDiffAt_id)).of_le
          (by simp)).differentiableAt one_ne_zero
      have hJ1 : (fun m => jacobianMat4 Φ_corot x_t m 1) =
          fderiv ℝ (S₀.Φ_col α_t) p_u (S₀.outwardNull4 w) := by
        have hl : HasDerivAt (fun r : ℝ => Φ_corot (x_t + r • basisVec4 1))
            (fderiv ℝ Φ_corot x_t (basisVec4 1)) 0 := by
          have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot x_t) (x_t + (0 : ℝ) • basisVec4 1) := by
            simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
          exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x_t 1 0)
        have heq : (fun r : ℝ => Φ_corot (x_t + r • basisVec4 1)) =
            fun r : ℝ => S₀.Φ_col α_t (S₀.transverseJet4 w r) + (S₀.ε_K * t) • basisVec4 0 := by
          ext r μ; rw [hΦ_eq_add]
          have hc0 : (x_t + r • basisVec4 1) 0 = t := by simp [x_t, basisVec4]
          have hc1 : (x_t + r • basisVec4 1) 1 = r := by simp [x_t, basisVec4]
          have hc2 : (x_t + r • basisVec4 1) 2 = u := by simp [x_t, basisVec4]
          have hc3 : (x_t + r • basisVec4 1) 3 = 0 := by simp [x_t, basisVec4]
          rw [hc0, hc1, hc2, hc3]
          have hang : (0 : ℝ) - S₀.ε_K * S₀.Ω_rot * t = α_t := by dsimp [α_t]; ring
          rw [hang]
        have hjet_hd : HasDerivAt (S₀.transverseJet4 w) (S₀.outwardNull4 w) 0 :=
          hasDerivAt_vec4_of_coords fun μ =>
            by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 μ
        have hat_Φ : HasFDerivAt (S₀.Φ_col α_t) (fderiv ℝ (S₀.Φ_col α_t) p_u)
            (S₀.transverseJet4 w 0) := by
          rw [S₀.transverseJet4_zero]; exact hΦ_col_d.hasFDerivAt
        have hr := (hat_Φ.comp_hasDerivAt 0 hjet_hd).add_const ((S₀.ε_K * t) • basisVec4 0)
        rw [heq] at hl
        ext m; rw [jacobianMat4_eq_fderiv_apply hΦ_d m 1, hl.unique hr]
      have hJ3 : (fun m => jacobianMat4 Φ_corot x_t m 3) =
          fderiv ℝ (S₀.Φ_col α_t) p_u (S₀.Z_col p_u) := by
        have hmv : (fun m => jacobianMat4 Φ_corot x_t m 3) = E_col.Z_ext (Φ_corot x_t) := by
          rw [← hpush x_t ht]
          ext m; simp [X_src, Matrix.mulVec, dotProduct]
        rw [hmv, E_col.agrees_Z_on_W_inv (Φ_corot x_t) (hΦ_maps_inv ht.1)]
        have hΦxt : Φ_corot x_t = stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u) := by
          dsimp only [Φ_corot, x_t]
          have hc0 : (![t, 0, u, 0] : Vec4) 0 = t := rfl
          have hc1 : (![t, 0, u, 0] : Vec4) 1 = 0 := rfl
          have hc2 : (![t, 0, u, 0] : Vec4) 2 = u := rfl
          have hc3 : (![t, 0, u, 0] : Vec4) 3 = 0 := rfl
          rw [hc0, hc1, hc2, hc3]
          dsimp only [z₀]; rw [S₀.transverseJet4_zero]
          have hang : (0 : ℝ) - S₀.ε_K * S₀.Ω_rot * t = α_t := by dsimp [α_t]; ring
          rw [hang]
        have hy_col : S₀.Φ_col α_t p_u ∈ Ucol := S₀.periodic_collar_flow.flow_maps α_t p_u hp_col
        have hZ_stat : S₀.Z_col (stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u)) =
            S₀.Z_col (S₀.Φ_col α_t p_u) := by
          ext μ
          have hy_s_col : stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u) ∈ Ucol := by
            change spatialProj4 (stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u)) ∈ S₀.W_col
            have hsp : spatialProj4 (stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u)) =
                spatialProj4 (S₀.Φ_col α_t p_u) := by ext i; simp [stationaryFlow4, spatialProj4]
            rw [hsp]; exact hy_col
          rw [← S₀.periodic_collar_flow.flow_generator _ hy_s_col μ,
              ← S₀.periodic_collar_flow.flow_generator _ hy_col μ]
          have hfl_eq : (fun r : ℝ =>
              S₀.Φ_col r (stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u)) μ) =
              fun r : ℝ => S₀.Φ_col r (S₀.Φ_col α_t p_u) μ +
                ((S₀.ε_K * t) • basisVec4 0 : Vec4) μ := by
            ext r
            rw [S₀.periodic_collar_flow.flow_stationary r (S₀.ε_K * t) _ hy_col,
                stationaryFlow4_eq_add_smul]
            rfl
          rw [hfl_eq, deriv_add_const]
        rw [hΦxt, hZ_stat, ← S₀.fderiv_Φ_col_Z_col α_t hp_col]
      have hg_xt : S₀.g (Φ_corot x_t) = S₀.g (S₀.Φ_col α_t p_u) := by
        have hΦxt : Φ_corot x_t = stationaryFlow4 (S₀.ε_K * t) (S₀.Φ_col α_t p_u) := by
          dsimp only [Φ_corot, x_t]
          have hc0 : (![t, 0, u, 0] : Vec4) 0 = t := rfl
          have hc1 : (![t, 0, u, 0] : Vec4) 1 = 0 := rfl
          have hc2 : (![t, 0, u, 0] : Vec4) 2 = u := rfl
          have hc3 : (![t, 0, u, 0] : Vec4) 3 = 0 := rfl
          rw [hc0, hc1, hc2, hc3]
          dsimp only [z₀]; rw [S₀.transverseJet4_zero]
          have hang : (0 : ℝ) - S₀.ε_K * S₀.Ω_rot * t = α_t := by dsimp [α_t]; ring
          rw [hang]
        rw [hΦxt]
        exact S₀.g_stationaryFlow4_eq (S₀.ε_K * t)
          (S₀.W_col_sub (S₀.periodic_collar_flow.flow_maps α_t p_u hp_col))
      dsimp only [h]
      rw [pullbackSym2_4_apply]
      have hbil :
          (∑ m : Fin 4, ∑ n : Fin 4,
            jacobianMat4 Φ_corot x_t m 1 * S₀.g (Φ_corot x_t) m n *
              jacobianMat4 Φ_corot x_t n 3) =
          bilinForm4 (S₀.g (Φ_corot x_t))
            (fun m => jacobianMat4 Φ_corot x_t m 1)
            (fun n => jacobianMat4 Φ_corot x_t n 3) := rfl
      rw [hbil, hg_xt, hJ1, hJ3, S₀.Φ_col_isometry α_t hp_col, S₀.Z_col_horizonEmbed4 hw_ssh]
      have hZ_tang : (∑ i : Fin 3, w i * S₀.sphereGen3 w i) = 0 :=
        S₀.sphereGen3_tangent_unitSphere3 hw_sph
      have hte : fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) =
          S₀.tangEmbedVec4 w (S₀.sphereGen3 w) := by
        unfold tangEmbedVec4
        rw [tangProj3_eq_self_of_orth hZ_tang]
      rw [hte]
      exact S₀.outwardNull4_orth_tangEmbedVec4 hw_sph (S₀.sphereGen3 w)
    rw [hev.deriv_eq, deriv_const]
  have hp1_h03 : pderiv4 1 (fun z => h z 0 3) q_u = S₀.horizonTwistAxial3 w := by
    have hd : DifferentiableAt ℝ (fun z => h z 0 3) q_u :=
      (((hh_lor.smooth 0 3).contDiffAt (hU_src_open.mem_nhds hqu_src)).of_le
        (by simp)).differentiableAt one_ne_zero
    rw [pderiv4_one_eq_deriv hd]
    have hrc : Continuous (fun s : ℝ => (![0, s, u, 0] : Vec4)) := by
      apply continuous_pi; intro k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons]
      · exact continuous_const
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    have hpre : (fun s : ℝ => (![0, s, u, 0] : Vec4)) ⁻¹' U_src ∈ nhds (0 : ℝ) :=
      hrc.continuousAt.preimage_mem_nhds (hU_src_open.mem_nhds hqu_src)
    have hev : (fun s : ℝ => h ![0, s, u, 0] 0 3) =ᶠ[nhds 0]
        fun s : ℝ => ∑ μ : Fin 4,
          covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ := by
      filter_upwards [hpre] with s hs
      let x_s : Vec4 := ![0, s, u, 0]
      have hz_col : S₀.transverseJet4 w s ∈ Ucol := hUinv_sub_col hs.1.2
      have hΦ_xs : Φ_corot x_s = S₀.transverseJet4 w s := by
        rw [hΦ_eq_add]
        have hc0 : x_s 0 = 0 := rfl
        have hc1 : x_s 1 = s := rfl
        have hc2 : x_s 2 = u := rfl
        have hc3 : x_s 3 = 0 := rfl
        rw [hc0, hc1, hc2, hc3]
        simp only [mul_zero, sub_zero, zero_smul, add_zero]
        exact S₀.periodic_collar_flow.flow_zero _ hz_col
      have hΦ_d : DifferentiableAt ℝ Φ_corot x_s :=
        (((hΦ_src_cd.contDiffAt (hU_src_open.mem_nhds hs)).of_le (by simp)).differentiableAt
          one_ne_zero)
      have hJ0 : (fun m => jacobianMat4 Φ_corot x_s m 0) =
          S₀.orientedGen4 (S₀.transverseJet4 w s) := by
        have hl : HasDerivAt (fun r : ℝ => Φ_corot (x_s + r • basisVec4 0))
            (fderiv ℝ Φ_corot x_s (basisVec4 0)) 0 := by
          have hat : HasFDerivAt Φ_corot (fderiv ℝ Φ_corot x_s) (x_s + (0 : ℝ) • basisVec4 0) := by
            simp only [zero_smul, add_zero]; exact hΦ_d.hasFDerivAt
          exact hat.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x_s 0 0)
        have heq : (fun r : ℝ => Φ_corot (x_s + r • basisVec4 0)) =
            fun r : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * r) (S₀.transverseJet4 w s) +
              (S₀.ε_K * r) • basisVec4 0 := by
          ext r μ; rw [hΦ_eq_add]
          have hc0 : (x_s + r • basisVec4 0) 0 = r := by simp [x_s, basisVec4]
          have hc1 : (x_s + r • basisVec4 0) 1 = s := by simp [x_s, basisVec4]
          have hc2 : (x_s + r • basisVec4 0) 2 = u := by simp [x_s, basisVec4]
          have hc3 : (x_s + r • basisVec4 0) 3 = 0 := by simp [x_s, basisVec4]
          rw [hc0, hc1, hc2, hc3]
          have hang : (0 : ℝ) - S₀.ε_K * S₀.Ω_rot * r = (-S₀.ε_K * S₀.Ω_rot) * r := by ring
          rw [hang]
        have hd_fl : HasDerivAt
            (fun r : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * r) (S₀.transverseJet4 w s))
            ((-S₀.ε_K * S₀.Ω_rot) • S₀.Z_col (S₀.transverseJet4 w s)) 0 := by
          have hlin : HasDerivAt (fun r : ℝ => (-S₀.ε_K * S₀.Ω_rot) * r)
              (-S₀.ε_K * S₀.Ω_rot) 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-S₀.ε_K * S₀.Ω_rot)
          have hat : HasDerivAt (fun r : ℝ => S₀.Φ_col r (S₀.transverseJet4 w s))
              (S₀.Z_col (S₀.transverseJet4 w s)) ((-S₀.ε_K * S₀.Ω_rot) * 0) := by
            rw [mul_zero]; exact S₀.hasDerivAt_Φ_col_zero hz_col
          have hc := hat.hasFDerivAt.comp_hasDerivAt 0 hlin
          change HasDerivAt
            (fun r : ℝ => S₀.Φ_col ((-S₀.ε_K * S₀.Ω_rot) * r) (S₀.transverseJet4 w s)) _ 0 at hc
          simpa only [ContinuousLinearMap.toSpanSingleton_apply] using hc
        have hd_sh : HasDerivAt (fun r : ℝ => (S₀.ε_K * r) • basisVec4 0)
            (S₀.ε_K • basisVec4 0) 0 := by
          have hlin : HasDerivAt (fun r : ℝ => S₀.ε_K * r) S₀.ε_K 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).const_mul S₀.ε_K
          simpa using hlin.smul_const (basisVec4 0)
        rw [heq] at hl
        ext m
        rw [jacobianMat4_eq_fderiv_apply hΦ_d m 0, hl.unique (hd_fl.add hd_sh)]
        unfold orientedGen4 rawGen4 stationaryVec4
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hJ3 : (fun n => jacobianMat4 Φ_corot x_s n 3) =
          S₀.Z_col (S₀.transverseJet4 w s) := by
        have hmv : (fun n => jacobianMat4 Φ_corot x_s n 3) = E_col.Z_ext (Φ_corot x_s) := by
          rw [← hpush x_s hs]
          ext n; simp [X_src, Matrix.mulVec, dotProduct]
        rw [hmv, E_col.agrees_Z_on_W_inv (Φ_corot x_s) (hΦ_maps_inv hs.1), hΦ_xs]
      dsimp only [h]
      rw [pullbackSym2_4_apply]
      have hgs := (S₀.vacuum.lorentzian _ (S₀.W_col_sub hz_col)).symm
      have hsym : ∀ a b : Fin 4,
          S₀.g (S₀.transverseJet4 w s) a b = S₀.g (S₀.transverseJet4 w s) b a := fun a b => by
        have := congr_fun (congr_fun hgs b) a
        simpa [Matrix.transpose_apply] using this
      rw [hΦ_xs]
      have h1 : ∀ m n : Fin 4,
          jacobianMat4 Φ_corot x_s m 0 = S₀.orientedGen4 (S₀.transverseJet4 w s) m ∧
          jacobianMat4 Φ_corot x_s n 3 = S₀.Z_col (S₀.transverseJet4 w s) n :=
        fun m n => ⟨congr_fun hJ0 m, congr_fun hJ3 n⟩
      unfold covectorLower4
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [(h1 ν μ).1, (h1 ν μ).2, hsym ν μ]; ring
    rw [hev.deriv_eq]
    have hZ_d : DifferentiableAt ℝ S₀.Z_col p_u :=
      ((((contDiffOn_pi.mpr S₀.periodic_collar_flow.killing.smooth).contDiffAt
        (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero)
    have hjet_hd : HasDerivAt (S₀.transverseJet4 w) (S₀.outwardNull4 w) 0 :=
      hasDerivAt_vec4_of_coords fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν
    have hZ_jet_hd : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s))
        (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w)) 0 := by
      have hat : HasFDerivAt S₀.Z_col (fderiv ℝ S₀.Z_col p_u) (S₀.transverseJet4 w 0) := by
        rw [S₀.transverseJet4_zero]; exact hZ_d.hasFDerivAt
      have hc := hat.comp_hasDerivAt 0 hjet_hd
      rwa [S₀.fderiv_Z_col_outwardNull4 hw_sph] at hc
    have hterm : ∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ => covectorLower4 S₀.g S₀.orientedGen4 (S₀.transverseJet4 w s) μ *
            S₀.Z_col (S₀.transverseJet4 w s) μ)
          ((∑ ν : Fin 4, S₀.outwardNull4 w ν *
              pderiv4 ν (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ) p_u) *
            fderiv ℝ S₀.horizonEmbed4 w (S₀.sphereGen3 w) μ +
           covectorLower4 S₀.g S₀.orientedGen4 p_u μ *
            fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 := by
      intro μ
      have hcov_d : DifferentiableAt ℝ (fun x => covectorLower4 S₀.g S₀.orientedGen4 x μ)
          (S₀.transverseJet4 w 0) := by
        rw [S₀.transverseJet4_zero]
        exact (((S₀.contDiffOn_covectorLower_orientedGen4 μ).contDiffAt
          (hUcol_open.mem_nhds hp_col)).of_le (by simp)).differentiableAt one_ne_zero
      have hc1 := hasDerivAt_comp_vec4_curve hcov_d
        (fun ν => by simpa using S₀.hasDerivAt_transverseJet4_coord w 0 ν)
      rw [S₀.transverseJet4_zero] at hc1
      have hc2 : HasDerivAt (fun s : ℝ => S₀.Z_col (S₀.transverseJet4 w s) μ)
          (fderiv ℝ S₀.outwardNull4 w (S₀.sphereGen3 w) μ) 0 :=
        (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt 0 hZ_jet_hd
      have hm := hc1.fun_mul hc2
      rw [S₀.transverseJet4_zero, S₀.Z_col_horizonEmbed4 hw_ssh] at hm
      exact hm
    have hs := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => hterm μ
    rw [hs.deriv, Finset.sum_add_distrib]
    rfl
  have htw_qu : twistOneForm4 h X_src q_u 2 = S₀.horizonTwistAxial3 w := by
    have hdet1 : Real.sqrt (-(h q_u).det) = 1 := by
      rw [hh_qu, corotHorizonMat4_det_eq_neg_one hPw_ne]; norm_num
    have hcov01 : covDerivCovec4 h X_src q_u 0 1 = -(1 / 2 : ℝ) * S₀.horizonTwistAxial3 w := by
      rw [covDerivCovec4_killing_eq_half_curl hh_lor hXs_kill hqu_src 0 1]
      simp_rw [hlow3]
      rw [hp0_h13, hp1_h03]; ring
    have hcov10 : covDerivCovec4 h X_src q_u 1 0 = (1 / 2 : ℝ) * S₀.horizonTwistAxial3 w := by
      rw [covDerivCovec4_killing_eq_half_curl hh_lor hXs_kill hqu_src 1 0]
      simp_rw [hlow3]
      rw [hp0_h13, hp1_h03]; ring
    unfold twistOneForm4
    rw [hdet1, inv_one]
    have hsum_α :
        (∑ α : Fin 4, h q_u 2 α * twistDualVec4 h X_src q_u α) =
        P_w⁻¹ * twistDualVec4 h X_src q_u 2 := by
      rw [hh_qu]
      simp [Fin.sum_univ_four, corotHorizonMat4]
    rw [hsum_α]
    unfold twistDualVec4
    have hlow_qu : ∀ μ : Fin 4,
        covectorLower4 h X_src q_u μ = if μ = 3 then P_w else 0 := by
      intro μ; rw [hlow3, hh_qu]
      fin_cases μ <;> simp [corotHorizonMat4]
    simp_rw [hlow_qu]
    simp only [Fin.sum_univ_four, leviCivita4]
    norm_num
    rw [hcov01, hcov10]
    field_simp [hPw_ne]
    ring
  rw [htw_qu] at hpull2
  -- 5. Identify the LHS with `d/ds|_{s=u} u₃_raw(Ψ₃(σ_u s))`:
  let u₄ : Vec4 → ℝ := fun y => u₃_raw (spatialProj4 y)
  have hu₄_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₄ (stationaryCylinder4 E_col.W_ball) :=
    hu₃_cd.comp contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hu₄_d : DifferentiableAt ℝ u₄ p_u :=
    (((hu₄_cd.contDiffAt ((isOpen_stationaryCylinder4 E_col.W_ball_open).mem_nhds hp_ball)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hemb_d : DifferentiableAt ℝ S₀.horizonEmbed4 w :=
    (((S₀.contDiffOn_horizonEmbed4.contDiffAt (S₀.isOpen_sphereShell3.mem_nhds hw_ssh)).of_le
      (by simp)).differentiableAt one_ne_zero)
  have hemb_σ_hd : HasDerivAt (fun s : ℝ => S₀.horizonEmbed4 (σ_u s))
      (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) u :=
    HasFDerivAt.comp_hasDerivAt u (l := S₀.horizonEmbed4) (f := σ_u)
      hemb_d.hasFDerivAt (hσ_hd u hu)
  have hu₄_comp_hd : HasDerivAt (fun s : ℝ => u₄ (S₀.horizonEmbed4 (σ_u s)))
      (fderiv ℝ u₄ p_u (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w))) u :=
    HasFDerivAt.comp_hasDerivAt u (l := u₄) (f := fun s : ℝ => S₀.horizonEmbed4 (σ_u s))
      hu₄_d.hasFDerivAt hemb_σ_hd
  have hfn_eq : (fun s : ℝ => u₄ (S₀.horizonEmbed4 (σ_u s))) =
      fun s : ℝ => u₃_raw (S₀.Ψ₃ (σ_u s)) := by
    ext s; dsimp only [u₄]; rw [S₀.spatialProj4_horizonEmbed4]
  rw [hfn_eq] at hu₄_comp_hd
  have hfd_val :
      fderiv ℝ u₄ p_u (fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w)) =
      σ_J * S₀.horizonTwistAxial3 w := by
    rw [fderiv_apply_eq_sum_pderiv4]
    have hsum_eq :
        (∑ σ : Fin 4,
          fderiv ℝ S₀.horizonEmbed4 w (S₀.horizonMeridionalVec3 w) σ * pderiv4 σ u₄ p_u) =
        ∑ σ : Fin 4,
          corotHorizonFrameMat4 S₀ w σ 2 * twistOneForm4 S₀.g E_col.Z_ext p_u σ := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hu₃_p4 p_u hp_ball σ]; rfl
    rw [hsum_eq, hpull2]
  rwa [hfd_val] at hu₄_comp_hd

/-- Existence of the global `C^∞` axial Ernst twist potential `u₃ : E_col.W_ball → ℝ` and
Near-Horizon Extremal Kerr (`NHEK`) horizon calibration data `GlobalAxialTwistData4 S A E_col`. -/
theorem exists_global_axial_twist_data4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (E_col : ExtendedCollarAxisymmetryData4 S A) :
    Nonempty (GlobalAxialTwistData4 S A E_col) := by
  let S₀ := S.toExterior
  obtain ⟨U_H, y_S, U_tot, k, u_south, u_north,
    hU_tot_pos, hk_pm, hU_cd, hU_hd, hy_def, hy_cd, hy_flow, hy_bounds,
    hu_south, hZ_south, hy_south,
    hu_north, hZ_north, hy_north,
    hP_sph, hZ_zero_iff, hBu_reg, hBφ_sph, -, -, hA_sph⟩ :=
    S₀.exists_global_nhek_horizon_profiles
  have hU_tot_ne : U_tot ≠ 0 := ne_of_gt hU_tot_pos
  let M : ℝ := Real.sqrt U_tot / 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hU_tot_M : U_tot = 4 * M ^ 2 := by
    dsimp [M]
    have hsq : Real.sqrt U_tot ^ 2 = U_tot := Real.sq_sqrt (le_of_lt hU_tot_pos)
    linarith [hsq]
  obtain ⟨σ_J, hσ_J_cases, hσ_J_sign⟩ := exists_corotHorizonFrameMat4_sign S₀
  -- 1. Integrate `twistOneForm4 S₀.g E_col.Z_ext` on `E_col.W_ball`:
  have hW_ball_sub_ext : E_col.W_ball ⊆ E_col.W_ext := by
    rw [E_col.W_ext_eq]; exact E_col.W_ball_sub_union
  let Uext : Set Vec4 := stationaryCylinder4 E_col.W_ext
  have hUext_open : IsOpen Uext := isOpen_stationaryCylinder4 E_col.W_ext_open
  have hUext_sub_Ω : Uext ⊆ stationaryCylinder4 S₀.Ω₃ :=
    stationaryCylinder4_mono E_col.W_ext_sub_Ω₃
  have hvacU : SatisfiesEinsteinVacuum4 S₀.g Uext :=
    { open_domain := hUext_open
      smooth := fun μ ν => (S₀.vacuum.smooth μ ν).mono hUext_sub_Ω
      lorentzian := fun x hx => S₀.vacuum.lorentzian x (hUext_sub_Ω hx)
      ricci_zero := fun x hx => S₀.vacuum.ricci_zero x (hUext_sub_Ω hx) }
  let η_Z : Vec3 → Vec3 := fun q i =>
    twistOneForm4 S₀.g E_col.Z_ext (spacetimePoint4 0 q) i.succ
  have hsp0_cd : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 0) := by
    rw [contDiff_pi]; intro μ; refine Fin.cases contDiff_const (fun i => (coordCLM3 i).contDiff) μ
  have hη_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => η_Z q i) E_col.W_ball := by
    intro i
    exact (contDiffOn_twistOneForm4 hvacU.toIsSmoothLorentzianMetric4
      E_col.periodic_flow.killing i.succ).comp hsp0_cd.contDiffOn fun q hq => by
        change spatialProj4 (spacetimePoint4 0 q) ∈ E_col.W_ext
        rw [spatialProj4_spacetimePoint4]; exact hW_ball_sub_ext hq
  have hη_closed : ∀ q ∈ E_col.W_ball, ∀ i j : Fin 3,
      pderiv3 i (fun q' => η_Z q' j) q = pderiv3 j (fun q' => η_Z q' i) q := by
    intro q hq i j
    have hx : spacetimePoint4 0 q ∈ Uext := by
      change spatialProj4 (spacetimePoint4 0 q) ∈ E_col.W_ext
      rw [spatialProj4_spacetimePoint4]; exact hW_ball_sub_ext hq
    have hdiff : ∀ c : Fin 3,
        DifferentiableAt ℝ (fun x => twistOneForm4 S₀.g E_col.Z_ext x c.succ)
          (spacetimePoint4 0 q) := fun c =>
      ((((contDiffOn_twistOneForm4 hvacU.toIsSmoothLorentzianMetric4
        E_col.periodic_flow.killing c.succ).contDiffAt
        (hUext_open.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero)
    dsimp only [η_Z]
    rw [pderiv3_comp_spacetimePoint4_zero (hdiff j) i,
        pderiv3_comp_spacetimePoint4_zero (hdiff i) j]
    exact pderiv4_twistOneForm4_comm_of_vacuum hvacU E_col.periodic_flow.killing hx i.succ j.succ
  let om3 : Vec3 → Vec3 →L[ℝ] ℝ := vecOneFormCLM3 η_Z
  have hω₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) om3 E_col.W_ball := contDiffOn_vecOneFormCLM3 hη_cd
  have hω₃_symm : ∀ q ∈ E_col.W_ball, ∀ u v : Vec3, fderiv ℝ om3 q u v = fderiv ℝ om3 q v u :=
    fun _ hq u v => fderiv_vecOneFormCLM3_symm E_col.W_ball_open hη_cd hη_closed hq u v
  have hr_ball_pos : 0 < E_col.r_ball := lt_trans (by norm_num) E_col.r_ball_gt_half
  have hball_sub_rin : exteriorBall3 E_col.r_ball ⊆ exteriorBall3 S₀.r_in := by
    intro u hu
    change S₀.r_in ^ 2 < euclidNormSq3 u
    have h1 : E_col.r_ball ^ 2 < euclidNormSq3 u := hu
    nlinarith [S₀.r_in_pos, E_col.r_ball_gt_r_in]
  have hΨ_cd_ball : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃ (exteriorBall3 E_col.r_ball) :=
    S₀.contDiffOn_Ψ₃.mono hball_sub_rin
  have hΨ_maps_ball : MapsTo S₀.Ψ₃ (exteriorBall3 E_col.r_ball) E_col.W_ball := by
    rw [E_col.W_ball_eq_image]; exact Set.mapsTo_image _ _
  have hΨ_inv_cd_ball : ContDiffOn ℝ (⊤ : ℕ∞) S₀.Ψ₃_inv E_col.W_ball :=
    S₀.contDiffOn_Ψ₃_inv.mono E_col.W_ball_sub_Ω₃
  have hΨ_inv_maps_ball : MapsTo S₀.Ψ₃_inv E_col.W_ball (exteriorBall3 E_col.r_ball) := by
    intro q hq
    rw [E_col.W_ball_eq_preimage] at hq
    exact hq.2
  have hΨ_right_ball : ∀ q ∈ E_col.W_ball, S₀.Ψ₃ (S₀.Ψ₃_inv q) = q :=
    fun q hq => S₀.Ψ₃_right_inv q (E_col.W_ball_sub_Ω₃ hq)
  let β_ball : Vec3 → Vec3 →L[ℝ] ℝ := pullbackOneForm3 S₀.Ψ₃ om3
  have hβ_cd : ContDiffOn ℝ (⊤ : ℕ∞) β_ball (exteriorBall3 E_col.r_ball) :=
    contDiffOn_pullbackOneForm3 (isOpen_exteriorBall3 E_col.r_ball) E_col.W_ball_open
      hΨ_maps_ball hΨ_cd_ball hω₃_cd
  have hβ_symm : ∀ u ∈ exteriorBall3 E_col.r_ball, ∀ x y : Vec3,
      fderiv ℝ β_ball u x y = fderiv ℝ β_ball u y x :=
    fun _ hu x y =>
      fderiv_pullbackOneForm3_symm (isOpen_exteriorBall3 E_col.r_ball) E_col.W_ball_open
        hΨ_maps_ball hΨ_cd_ball hω₃_cd hω₃_symm hu x y
  obtain ⟨Φ_pot, -, hΦ_pot_hd⟩ :=
    exists_smooth_potential_on_exteriorBall3 hr_ball_pos hβ_cd hβ_symm
  obtain ⟨hu₃_raw_cd, hu₃_raw_hd⟩ :=
    pushforward_primitive_of_pullbackOneForm3 (isOpen_exteriorBall3 E_col.r_ball) E_col.W_ball_open
      hΨ_cd_ball hΨ_inv_cd_ball hΨ_inv_maps_ball hΨ_right_ball hω₃_cd hΦ_pot_hd
  let u₃_raw : Vec3 → ℝ := fun q => Φ_pot (S₀.Ψ₃_inv q)
  have hu₃_raw_p3 : ∀ q ∈ E_col.W_ball, ∀ i : Fin 3,
      pderiv3 i u₃_raw q = η_Z q i := by
    intro q hq i
    unfold pderiv3
    rw [(hu₃_raw_hd q hq).fderiv]
    exact vecOneFormCLM3_basisVec3 η_Z q i
  have hu₃_raw_p4 : ∀ x ∈ stationaryCylinder4 E_col.W_ball, ∀ μ : Fin 4,
      pderiv4 μ (fun y => u₃_raw (spatialProj4 y)) x =
        twistOneForm4 S₀.g E_col.Z_ext x μ := by
    intro x hx μ
    have hq : spatialProj4 x ∈ E_col.W_ball := hx
    have hproj_clm : HasFDerivAt spatialProj4
        (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) x := by
      rw [hasFDerivAt_pi]; intro j; exact (coordCLM4 j.succ).hasFDerivAt
    have hcomp4 : HasFDerivAt (fun y => u₃_raw (spatialProj4 y))
        ((om3 (spatialProj4 x)).comp
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)) x :=
      (hu₃_raw_hd (spatialProj4 x) hq).comp x hproj_clm
    unfold pderiv4
    rw [hcomp4.fderiv, ContinuousLinearMap.comp_apply]
    refine Fin.cases ?_ ?_ μ
    · have h0 :
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 0) = 0 := by
        ext j; simp [basisVec4_apply]
      rw [h0, map_zero, E_col.twist_zero_comp x (hW_ball_sub_ext hq)]
    · intro i
      have hi :
          (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ) (basisVec4 i.succ) =
            basisVec3 i := by
        ext j; simp [basisVec4_apply, basisVec3_apply]
      rw [hi, vecOneFormCLM3_basisVec3]
      dsimp only [η_Z]
      rw [← twistOneForm4_Z_ext_spacetimePoint4_eq S A E_col (hW_ball_sub_ext hq) (x 0) i.succ,
          spacetimePoint4_eta]
  -- 2. Invariance of `u₃_raw ∘ spatialProj4` along complete `E_col.Φ_ext`-orbits in `W_ball`:
  let u₄_raw : Vec4 → ℝ := fun y => u₃_raw (spatialProj4 y)
  have hu₄_raw_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₄_raw (stationaryCylinder4 E_col.W_ball) :=
    hu₃_raw_cd.comp contDiff_spatialProj4.contDiffOn fun _ hy => hy
  have hΦ_ext_joint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec4 => E_col.Φ_ext p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Uext) :=
    contDiffOn_pi.mpr fun μ => E_col.periodic_flow.flow_smooth μ
  have hu₄_orbit_const : ∀ x ∈ Uext,
      (∀ β : ℝ, E_col.Φ_ext β x ∈ stationaryCylinder4 E_col.W_ball) →
      ∀ θ : ℝ, u₄_raw (E_col.Φ_ext θ x) = u₄_raw x := by
    intro x hx horb θ
    let φ_orb : ℝ → ℝ := fun β => u₄_raw (E_col.Φ_ext β x)
    have hφ_hd : ∀ β : ℝ, HasDerivAt φ_orb 0 β := by
      intro β
      let y_β : Vec4 := E_col.Φ_ext β x
      have hy_ball : y_β ∈ stationaryCylinder4 E_col.W_ball := horb β
      have hy_ext : y_β ∈ Uext := hW_ball_sub_ext hy_ball
      have hfl_hd0 : HasDerivAt (fun s : ℝ => E_col.Φ_ext s y_β) (E_col.Z_ext y_β) 0 := by
        apply hasDerivAt_vec4_of_coords
        intro μ
        have hd_μ : DifferentiableAt ℝ (fun p : ℝ × Vec4 => E_col.Φ_ext p.1 p.2 μ) (0, y_β) :=
          (((E_col.periodic_flow.flow_smooth μ).contDiffAt
            ((isOpen_univ.prod hUext_open).mem_nhds ⟨trivial, hy_ext⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hin : HasDerivAt (fun s : ℝ => (s, y_β)) ((1 : ℝ), (0 : Vec4)) 0 :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y_β)
        have hd1 := hd_μ.hasFDerivAt.comp_hasDerivAt 0 hin
        change HasDerivAt (fun s : ℝ => E_col.Φ_ext s y_β μ) _ 0 at hd1
        have hd2 := E_col.periodic_flow.flow_generator y_β hy_ext μ
        rwa [← hd1.deriv, hd2] at hd1
      have hfl_hdβ : HasDerivAt (fun s : ℝ => E_col.Φ_ext s x) (E_col.Z_ext y_β) β := by
        have hlin : HasDerivAt (fun s : ℝ => s - β) 1 β := by
          simpa using (hasDerivAt_id' β).sub_const β
        have hat : HasFDerivAt (fun r : ℝ => E_col.Φ_ext r y_β)
            (ContinuousLinearMap.toSpanSingleton ℝ (E_col.Z_ext y_β)) (β - β) := by
          rw [sub_self]; exact hfl_hd0.hasFDerivAt
        have hc := HasFDerivAt.comp_hasDerivAt β
          (l := fun r : ℝ => E_col.Φ_ext r y_β) (f := fun s : ℝ => s - β) hat hlin
        change HasDerivAt (fun s : ℝ => E_col.Φ_ext (s - β) y_β) _ β at hc
        simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hc
        have hfn : (fun s : ℝ => E_col.Φ_ext (s - β) y_β) = fun s : ℝ => E_col.Φ_ext s x := by
          ext s μ
          dsimp only [y_β]
          rw [← E_col.periodic_flow.flow_add (s - β) β x hx, sub_add_cancel]
        rwa [hfn] at hc
      have hu₄_d : DifferentiableAt ℝ u₄_raw y_β :=
        (((hu₄_raw_cd.contDiffAt
          ((isOpen_stationaryCylinder4 E_col.W_ball_open).mem_nhds hy_ball)).of_le
          (by simp)).differentiableAt one_ne_zero)
      have hc := HasFDerivAt.comp_hasDerivAt β (l := u₄_raw)
        (f := fun s : ℝ => E_col.Φ_ext s x) hu₄_d.hasFDerivAt hfl_hdβ
      change HasDerivAt φ_orb (fderiv ℝ u₄_raw y_β (E_col.Z_ext y_β)) β at hc
      have hval0 : fderiv ℝ u₄_raw y_β (E_col.Z_ext y_β) = 0 := by
        rw [fderiv_apply_eq_sum_pderiv4]
        dsimp only [u₄_raw]
        simp_rw [hu₃_raw_p4 y_β hy_ball]
        exact twistOneForm4_self_contraction_eq_zero E_col.Z_ext
          (hvacU.lorentzian y_β hy_ext).symm
      rwa [hval0] at hc
    have h0 := is_const_of_deriv_eq_zero (fun s => (hφ_hd s).differentiableAt)
      (fun s => (hφ_hd s).deriv) θ 0
    dsimp only [φ_orb] at h0
    rwa [E_col.periodic_flow.flow_zero x hx] at h0
  have hu₃_raw_inv_Q : ∀ (θ : ℝ), ∀ q ∈ S₀.Q,
      u₃_raw (exteriorSpatialFlow3 S A θ q) = u₃_raw q := by
    intro θ q hq
    let x := spacetimePoint4 0 q
    have hx_E : x ∈ S₀.exteriorDomain := by
      change spatialProj4 x ∈ S₀.Q; rwa [spatialProj4_spacetimePoint4]
    have hx_ext : x ∈ Uext := by
      dsimp only [Uext]; rw [E_col.W_ext_eq]; exact Or.inr hx_E
    have horb : ∀ β : ℝ, E_col.Φ_ext β x ∈ stationaryCylinder4 E_col.W_ball := by
      intro β
      rw [E_col.agrees_Φ_on_Q β x hx_E]
      exact E_col.Q_sub_W_ball (A.periodic_flow.flow_maps β x hx_E)
    have hconst := hu₄_orbit_const x hx_ext horb θ
    dsimp only [u₄_raw, x] at hconst
    rw [E_col.agrees_Φ_on_Q θ (spacetimePoint4 0 q) hx_E, spatialProj4_spacetimePoint4] at hconst
    exact hconst
  have hu₃_raw_inv_hor : ∀ (β : ℝ), ∀ w ∈ unitSphere3,
      u₃_raw (S₀.Ψ₃ (S₀.sphereFlow3 β w)) = u₃_raw (S₀.Ψ₃ w) := by
    intro β w hw
    let x := S₀.horizonEmbed4 w
    have hw_ssh : w ∈ S₀.sphereShell3 := S₀.unitSphere3_sub_sphereShell3 hw
    have hx_H : x ∈ stationaryCylinder4 S₀.horizonSection3 := S₀.horizonEmbed4_maps_horizon hw
    have hx_inv : x ∈ stationaryCylinder4 E_col.W_inv := E_col.horizon_sub_W_inv hx_H
    have hx_ext : x ∈ Uext := by
      dsimp only [Uext]; rw [E_col.W_ext_eq]; exact Or.inl hx_inv
    have horb : ∀ s : ℝ, E_col.Φ_ext s x ∈ stationaryCylinder4 E_col.W_ball := by
      intro s
      rw [E_col.agrees_Φ_on_W_inv s x hx_inv, S₀.Φ_col_horizonEmbed4 s hw_ssh]
      exact E_col.horizon_sub_W_ball
        (S₀.horizonEmbed4_maps_horizon (S₀.sphereFlow3_preserves_unitSphere3 s hw))
    have hconst := hu₄_orbit_const x hx_ext horb β
    dsimp only [u₄_raw, x] at hconst
    rw [E_col.agrees_Φ_on_W_inv β (S₀.horizonEmbed4 w) hx_inv,
        S₀.Φ_col_horizonEmbed4 β hw_ssh,
        S₀.spatialProj4_horizonEmbed4, S₀.spatialProj4_horizonEmbed4] at hconst
    exact hconst
  -- 3. Constant difference `u₃_raw ∘ S₀.Ψ₃ - u_H_mod` across `unitSphere3`:
  have hU_flow : ∀ α : ℝ, ∀ w ∈ unitSphere3, U_H (S₀.sphereFlow3 α w) = U_H w := by
    intro α w hw
    have h1 := hy_flow α w hw
    rw [hy_def, hy_def] at h1
    have h2 : 2 * U_H (S₀.sphereFlow3 α w) / U_tot = 2 * U_H w / U_tot := by linarith
    have h3 : 2 * U_H (S₀.sphereFlow3 α w) = 2 * U_H w := by
      have := congr_arg (· * U_tot) h2
      simpa [div_mul_cancel₀ _ hU_tot_ne] using this
    linarith
  let u_H_mod : Vec3 → ℝ := fun w => -8 * M ^ 2 * σ_J * k * y_S w / (1 + (y_S w) ^ 2)
  let F_diff : Vec3 → ℝ := fun w => u₃_raw (S₀.Ψ₃ w) - u_H_mod w
  have hF_loc_const : ∀ w₀ ∈ S₀.regSphere3,
      ∃ V_open : Set Vec3, IsOpen V_open ∧ w₀ ∈ V_open ∧
        ∀ w ∈ V_open ∩ unitSphere3, F_diff w = F_diff w₀ := by
    intro w₀ hw₀
    obtain ⟨δ, σ_u, V_open, hδ_pos, hV_open, hw₀_V, hσ_cd, hσ_u₀, hσ_props, hV_props⟩ :=
      S₀.exists_local_meridional_flowbox hU_cd hU_hd hU_flow hw₀
    let I_δ : Set ℝ := Set.Ioo (U_H w₀ - δ) (U_H w₀ + δ)
    have hI_open : IsOpen I_δ := isOpen_Ioo
    have hu₀_I : U_H w₀ ∈ I_δ := ⟨by linarith, by linarith⟩
    have hF_σ_hd : ∀ u ∈ I_δ, HasDerivAt (fun s : ℝ => F_diff (σ_u s)) 0 u := by
      intro u hu
      obtain ⟨hσ_reg_u, hσ_U_u, -⟩ := hσ_props u hu
      have hd_u3 := corot_horizon_meridional_twist_deriv S A E_col hσ_J_sign
        hu₃_raw_cd hu₃_raw_p4 hI_open hσ_cd
        (fun s hs => (hσ_props s hs).1) (fun s hs => (hσ_props s hs).2.2) hu
      let η : ℝ → ℝ := fun s => 1 - 2 * s / U_tot
      let g_mod : ℝ → ℝ := fun s => -8 * M ^ 2 * σ_J * k * η s / (1 + η s ^ 2)
      have hη_hd : HasDerivAt η (-2 / U_tot) u := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * s / U_tot) (2 / U_tot) u := by
          have heq : (fun s : ℝ => 2 * s / U_tot) = fun s : ℝ => (2 / U_tot) * s := by
            ext s; ring
          rw [heq]; simpa using (hasDerivAt_id' u).const_mul (2 / U_tot)
        have h2 := (hasDerivAt_const u (1 : ℝ)).fun_sub h1
        convert h2 using 1; ring
      have hden_ne : 1 + η u ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg (η u)])
      have hg_mod_hd : HasDerivAt g_mod (σ_J * S₀.horizonTwistAxial3 (σ_u u)) u := by
        have hnum_hd : HasDerivAt (fun s : ℝ => -8 * M ^ 2 * σ_J * k * η s)
            (-8 * M ^ 2 * σ_J * k * (-2 / U_tot)) u :=
          hη_hd.const_mul (-8 * M ^ 2 * σ_J * k)
        have hden_hd : HasDerivAt (fun s : ℝ => 1 + η s ^ 2) (2 * η u * (-2 / U_tot)) u := by
          have hsq : HasDerivAt (fun s : ℝ => η s ^ 2) (2 * η u * (-2 / U_tot)) u := by
            have heq : (fun s : ℝ => η s ^ 2) = fun s : ℝ => η s * η s := by ext s; ring
            rw [heq]
            have hm := hη_hd.fun_mul hη_hd
            convert hm using 1; ring
          have h2 := (hasDerivAt_const u (1 : ℝ)).fun_add hsq
          convert h2 using 1; ring
        have hq_hd := hnum_hd.div hden_hd hden_ne
        have hval_eq :
            ((-8 * M ^ 2 * σ_J * k * (-2 / U_tot)) * (1 + η u ^ 2) -
              (-8 * M ^ 2 * σ_J * k * η u) * (2 * η u * (-2 / U_tot))) /
              (1 + η u ^ 2) ^ 2 =
            σ_J * S₀.horizonTwistAxial3 (σ_u u) := by
          rw [hBφ_sph (σ_u u) hσ_reg_u.1]
          have hy_eq : y_S (σ_u u) = η u := by
            rw [hy_def (σ_u u), hσ_U_u]
          rw [hy_eq, hU_tot_M]
          have h4M : 4 * M ^ 2 ≠ 0 := by positivity
          field_simp [hden_ne, h4M]
          ring
        rwa [hval_eq] at hq_hd
      have hmod_ev : (fun s : ℝ => u_H_mod (σ_u s)) =ᶠ[nhds u] g_mod := by
        filter_upwards [hI_open.mem_nhds hu] with s hs
        dsimp only [u_H_mod, g_mod, η]
        rw [hy_def (σ_u s), (hσ_props s hs).2.1]
      have hd_mod : HasDerivAt (fun s : ℝ => u_H_mod (σ_u s))
          (σ_J * S₀.horizonTwistAxial3 (σ_u u)) u :=
        hg_mod_hd.congr_of_eventuallyEq hmod_ev
      have hd_sub := hd_u3.fun_sub hd_mod
      change HasDerivAt (fun s : ℝ => F_diff (σ_u s))
        (σ_J * S₀.horizonTwistAxial3 (σ_u u) - σ_J * S₀.horizonTwistAxial3 (σ_u u)) u at hd_sub
      rwa [sub_self] at hd_sub
    have hF_σ_const : ∀ u ∈ I_δ, F_diff (σ_u u) = F_diff w₀ := by
      intro u hu
      have hmvt : ∀ a b : ℝ, a ∈ I_δ → b ∈ I_δ → a < b → F_diff (σ_u b) = F_diff (σ_u a) := by
        intro a b ha hb hab
        have hsub : Set.Icc a b ⊆ I_δ := fun s hs =>
          ⟨lt_of_lt_of_le ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
        have hcont_ab : ContinuousOn (fun s => F_diff (σ_u s)) (Set.Icc a b) :=
          fun s hs => (hF_σ_hd s (hsub hs)).continuousAt.continuousWithinAt
        obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s => F_diff (σ_u s))
          (fun _ => (0 : ℝ)) hab hcont_ab
          (fun s hs => hF_σ_hd s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
        have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
        have hnum0 : F_diff (σ_u b) - F_diff (σ_u a) = 0 :=
          (div_eq_zero_iff.mp hc_eq.symm).resolve_right hba_ne
        linarith
      have heq_u0 : F_diff (σ_u u) = F_diff (σ_u (U_H w₀)) := by
        rcases lt_trichotomy u (U_H w₀) with hlt | rfl | hgt
        · exact (hmvt u (U_H w₀) hu hu₀_I hlt).symm
        · rfl
        · exact hmvt (U_H w₀) u hu₀_I hu hgt
      rwa [hσ_u₀] at heq_u0
    refine ⟨V_open, hV_open, hw₀_V, fun w hw => ?_⟩
    obtain ⟨_, hw_U_half, β, hw_eq⟩ := hV_props w hw
    have hw_U_I : U_H w ∈ I_δ :=
      ⟨by linarith [hw_U_half.1], by linarith [hw_U_half.2]⟩
    have hσw_sph : σ_u (U_H w) ∈ unitSphere3 := (hσ_props (U_H w) hw_U_I).1.1
    have hF_inv : F_diff (S₀.sphereFlow3 β (σ_u (U_H w))) = F_diff (σ_u (U_H w)) := by
      dsimp only [F_diff, u_H_mod]
      rw [hu₃_raw_inv_hor β _ hσw_sph, hy_flow β _ hσw_sph]
    rw [hw_eq, hF_inv, hF_σ_const (U_H w) hw_U_I]
  have hpc := S₀.isPathConnected_regSphere3
  obtain ⟨w_base, hw_base⟩ := hpc.nonempty
  let c₀ : ℝ := F_diff w_base
  have hF_reg : ∀ w ∈ S₀.regSphere3, F_diff w = c₀ := by
    intro w hw
    obtain ⟨γ, hγ_in⟩ := hpc.joinedIn w_base hw_base w hw
    let A_eq : Set unitInterval := {t | F_diff (γ t) = c₀}
    let B_ne : Set unitInterval := {t | F_diff (γ t) ≠ c₀}
    have hA_open : IsOpen A_eq := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨V_t, hVt_open, hγt_V, hVt_const⟩ := hF_loc_const (γ t) (hγ_in t)
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (hVt_open.mem_nhds hγt_V)]
        with s hs
      have h1 := hVt_const (γ s) ⟨hs, (hγ_in s).1⟩
      change F_diff (γ s) = c₀
      exact h1.trans ht
    have hB_open : IsOpen B_ne := by
      rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨V_t, hVt_open, hγt_V, hVt_const⟩ := hF_loc_const (γ t) (hγ_in t)
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (hVt_open.mem_nhds hγt_V)]
        with s hs
      have h1 := hVt_const (γ s) ⟨hs, (hγ_in s).1⟩
      change F_diff (γ s) ≠ c₀
      rwa [h1]
    have hcov : (Set.univ : Set unitInterval) ⊆ A_eq ∪ B_ne := fun t _ => em (F_diff (γ t) = c₀)
    have h0_A : (0 : unitInterval) ∈ A_eq := by
      change F_diff (γ 0) = F_diff w_base
      rw [γ.source]
    by_contra hne
    have h1_B : (1 : unitInterval) ∈ B_ne := by
      change F_diff (γ 1) ≠ c₀
      rwa [γ.target]
    obtain ⟨t, _, htA, htB⟩ := isPreconnected_univ A_eq B_ne hA_open hB_open hcov
      ⟨0, Set.mem_univ _, h0_A⟩ ⟨1, Set.mem_univ _, h1_B⟩
    exact htB htA
  have hF_sph : ∀ w ∈ unitSphere3, F_diff w = c₀ := by
    have hsph_ball : unitSphere3 ⊆ exteriorBall3 E_col.r_ball := by
      intro w hw
      change E_col.r_ball ^ 2 < euclidNormSq3 w
      have h1 : euclidNormSq3 w = 1 := hw
      rw [h1]; nlinarith [hr_ball_pos, E_col.r_ball_lt_one]
    have hsph_half : unitSphere3 ⊆ exteriorBall3 (1 / 2 : ℝ) := by
      intro w hw
      change (1 / 2 : ℝ) ^ 2 < euclidNormSq3 w
      have h1 : euclidNormSq3 w = 1 := hw
      rw [h1]; norm_num
    have hy_cont_sph : ContinuousOn y_S unitSphere3 := hy_cd.continuousOn.mono hsph_half
    have hu3_cont_sph : ContinuousOn (fun w => u₃_raw (S₀.Ψ₃ w)) unitSphere3 :=
      hu₃_raw_cd.continuousOn.comp (hΨ_cd_ball.continuousOn.mono hsph_ball)
        fun w hw => hΨ_maps_ball (hsph_ball hw)
    have hmod_cont_sph : ContinuousOn u_H_mod unitSphere3 :=
      (continuousOn_const.mul hy_cont_sph).div
        (continuousOn_const.add (hy_cont_sph.pow 2))
        fun w _ => ne_of_gt (by nlinarith [sq_nonneg (y_S w)])
    exact S₀.eq_on_unitSphere3_of_eq_on_regSphere3
      (hu3_cont_sph.sub hmod_cont_sph) continuousOn_const hF_reg
  -- 4. Shift `u₃ := u₃_raw - c₀` and assemble `GlobalAxialTwistData4`:
  let u₃ : Vec3 → ℝ := fun q => u₃_raw q - c₀
  have hu₃_cd : ContDiffOn ℝ (⊤ : ℕ∞) u₃ E_col.W_ball := hu₃_raw_cd.sub contDiffOn_const
  have hu₃_hd : ∀ q ∈ E_col.W_ball, HasFDerivAt u₃ (om3 q) q :=
    fun q hq => (hu₃_raw_hd q hq).sub_const c₀
  have hu₃_p3 : ∀ q ∈ E_col.W_ball, ∀ i : Fin 3,
      pderiv3 i u₃ q = twistOneForm4 S₀.g E_col.Z_ext (spacetimePoint4 0 q) i.succ := by
    intro q hq i
    unfold pderiv3
    rw [(hu₃_hd q hq).fderiv]
    exact vecOneFormCLM3_basisVec3 η_Z q i
  have hu₃_p4 : ∀ x ∈ stationaryCylinder4 E_col.W_ball, ∀ μ : Fin 4,
      pderiv4 μ (fun y => u₃ (spatialProj4 y)) x =
        twistOneForm4 S₀.g E_col.Z_ext x μ := by
    intro x hx μ
    have hd_raw : DifferentiableAt ℝ u₄_raw x :=
      (((hu₄_raw_cd.contDiffAt ((isOpen_stationaryCylinder4 E_col.W_ball_open).mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero)
    change pderiv4 μ (fun y => u₄_raw y - c₀) x = _
    rw [pderiv4_sub hd_raw (differentiableAt_const c₀) μ, pderiv4_const, sub_zero]
    exact hu₃_raw_p4 x hx μ
  have hu₃_axis0 : ∀ q ∈ E_col.W_ball, E_col.Z_ext (spacetimePoint4 0 q) = 0 →
      fderiv ℝ u₃ q = 0 := by
    intro q hq hZ0
    rw [(hu₃_hd q hq).fderiv]
    ext v
    rw [vecOneFormCLM3_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hη0 : η_Z q i = 0 := by
      dsimp only [η_Z]
      unfold twistOneForm4 twistDualVec4 covectorLower4
      rw [hZ0]; simp
    rw [hη0, mul_zero]
  have hu₃_hor : ∀ w ∈ unitSphere3,
      u₃ (S₀.Ψ₃ w) = -8 * M ^ 2 * σ_J * k * y_S w / (1 + (y_S w) ^ 2) := by
    intro w hw
    have h1 := hF_sph w hw
    dsimp only [F_diff, u_H_mod, u₃] at h1 ⊢
    linarith
  exact ⟨
    { U_H := U_H
      y_S := y_S
      U_tot := U_tot
      M := M
      k := k
      σ_J := σ_J
      u_south := u_south
      u_north := u_north
      U_tot_pos := hU_tot_pos
      M_pos := hM_pos
      U_tot_eq_four_M_sq := hU_tot_M
      k_cases := hk_pm
      σ_J_cases := hσ_J_cases
      corot_frame_sign := hσ_J_sign
      U_H_smooth := hU_cd
      U_H_fderiv := hU_hd
      y_S_def := hy_def
      y_S_smooth := hy_cd
      y_S_invariant := hy_flow
      y_S_bounds := hy_bounds
      u_south_mem := hu_south
      u_south_gen_zero := hZ_south
      y_S_south := hy_south
      u_north_mem := hu_north
      u_north_gen_zero := hZ_north
      y_S_north := hy_north
      horizon_orbit_norm_eq := hP_sph
      sphere_gen_zero_iff := hZ_zero_iff
      horizon_twist_meridional_eq := hBu_reg
      horizon_twist_axial_eq := hBφ_sph
      horizon_redshift_eq := hA_sph
      u₃ := u₃
      u₃_smooth := hu₃_cd
      u₃_pderiv3 := hu₃_p3
      u₃_pderiv4 := hu₃_p4
      u₃_invariant_Q := fun θ q hq => by
        dsimp only [u₃]; rw [hu₃_raw_inv_Q θ q hq]
      u₃_fderiv_zero_of_axis := hu₃_axis0
      u₃_on_horizon := hu₃_hor }⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
