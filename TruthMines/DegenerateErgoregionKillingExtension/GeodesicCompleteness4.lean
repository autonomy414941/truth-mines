module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import TruthMines.DegenerateErgoregionKillingExtension.Calculus4

/-!
# Global Affine Parameterization of Maximal Geodesics with Compact Spatial Projection and Bounded Velocity

Using Picard–Lindelöf local existence, uniqueness, and smooth regularity
(`Mathlib.Analysis.ODE.ExistUnique`, `Mathlib.Analysis.ODE.PicardLindelof`), any maximally extended
affinely parametrized geodesic `γ : I → ℝ × Q` of a smooth Lorentzian metric `g` on `ℝ × Q` whose
stationary spatial projection `π(γ(I))` lies in a compact subset `K ⊆ Q` and whose coordinate
velocity components `|γ̇^μ(s)|` are uniformly bounded on `I` is defined on the entire real line
`I = ℝ` (`maximal_geodesic_eq_univ_of_compact_spatial_and_vel_bound`).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff NNReal

namespace TruthMines.DegenerateErgoregionKillingExtension

/-- First-order autonomous geodesic vector field on phase space `ℝ⁴ × ℝ⁴`:
`(x, v) ↦ (v, -Γ^σ_{μν}(x) v^μ v^ν)`. -/
def geodesicPhaseVec4 (g : Sym2Field4) (z : Vec4 × Vec4) : Vec4 × Vec4 :=
  (z.2, fun σ => - ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν)

private lemma hasDerivAt_vec4 {f : ℝ → Vec4} {d : Vec4} {s : ℝ}
    (h : ∀ μ : Fin 4, HasDerivAt (fun t => f t μ) (d μ) s) :
    HasDerivAt f d s := by
  have heq : f = fun t => ∑ μ : Fin 4, (f t μ) • basisVec4 μ := by
    ext t ν; exact congr_fun (vec4_eq_sum_basisVec4 (f t)) ν
  have hd_eq : d = ∑ μ : Fin 4, (d μ) • basisVec4 μ := vec4_eq_sum_basisVec4 d
  rw [heq, hd_eq]
  exact HasDerivAt.fun_sum fun μ _ => (h μ).smul_const (basisVec4 μ)

private lemma hasDerivAt_vec4_coord {f : ℝ → Vec4} {d : Vec4} {s : ℝ}
    (hf : HasDerivAt f d s) (μ : Fin 4) :
    HasDerivAt (fun t => f t μ) (d μ) s :=
  (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s hf

private lemma contDiffOn_geodesicPhaseVec4 {g : Sym2Field4} {Ω : Set Vec4}
    (hg : IsSmoothLorentzianMetric4 g Ω) :
    ContDiffOn ℝ (⊤ : ℕ∞) (geodesicPhaseVec4 g) (Ω ×ˢ (Set.univ : Set Vec4)) := by
  have hdet : ∀ x ∈ Ω, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.fst : Vec4 × Vec4 → Vec4) (Ω ×ˢ Set.univ) :=
    (ContinuousLinearMap.fst ℝ Vec4 Vec4).contDiff.contDiffOn
  have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) (Prod.snd : Vec4 × Vec4 → Vec4) (Ω ×ˢ Set.univ) :=
    (ContinuousLinearMap.snd ℝ Vec4 Vec4).contDiff.contDiffOn
  have hmaps_fst : MapsTo (Prod.fst : Vec4 × Vec4 → Vec4) (Ω ×ˢ (Set.univ : Set Vec4)) Ω :=
    fun _ hz => hz.1
  have hchris : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 × Vec4 => christoffel4 g z.1 σ μ ν)
        (Ω ×ˢ Set.univ) :=
    fun σ μ ν => (contDiffOn_christoffel4 hg.open_domain hg.smooth hdet σ μ ν).comp hfst hmaps_fst
  have hv_coord : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 × Vec4 => z.2 μ) (Ω ×ˢ Set.univ) :=
    fun μ => (contDiff_coord4 μ).contDiffOn.comp hsnd (mapsTo_univ _ _)
  have hacc_coord : ∀ σ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 × Vec4 =>
          - ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν)
        (Ω ×ˢ Set.univ) := by
    intro σ
    refine (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_).neg
    exact ((hchris σ μ ν).mul (hv_coord μ)).mul (hv_coord ν)
  have hacc :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : Vec4 × Vec4 => fun σ : Fin 4 =>
          - ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν)
        (Ω ×ˢ Set.univ) := by
    have heq :
        (fun z : Vec4 × Vec4 => fun σ : Fin 4 =>
          - ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν) =
        fun z : Vec4 × Vec4 =>
          ∑ σ : Fin 4,
            (- ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν) •
              basisVec4 σ := by
      ext z τ
      exact congr_fun
        (vec4_eq_sum_basisVec4 fun σ =>
          - ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g z.1 σ μ ν * z.2 μ * z.2 ν) τ
    rw [heq]
    exact ContDiffOn.sum fun σ _ => (hacc_coord σ).smul contDiffOn_const
  exact hsnd.prodMk hacc

private lemma hasDerivAt_geodesicPhaseCurve4 {g : Sym2Field4} {Ω : Set Vec4}
    {I : Set ℝ} {γ : ℝ → Vec4}
    (hγ : IsAffineGeodesicOn4 g Ω I γ) {s : ℝ} (hs : s ∈ I) :
    let zγ : ℝ → Vec4 × Vec4 := fun t => (γ t, fun μ => deriv (fun u => γ u μ) t)
    HasDerivAt zγ (geodesicPhaseVec4 g (zγ s)) s := by
  intro zγ
  have hγ_cd2 : ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun u => γ u μ) s :=
    fun μ => (hγ.smooth_curve μ).contDiffAt (hγ.open_interval.mem_nhds hs)
  have h1 : HasDerivAt γ (fun μ => deriv (fun u => γ u μ) s) s :=
    hasDerivAt_vec4 fun μ =>
      (((hγ_cd2 μ).of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have h2 : HasDerivAt (fun t => fun μ : Fin 4 => deriv (fun u => γ u μ) t)
      (fun σ => - ∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ s) σ μ ν *
          deriv (fun u => γ u μ) s * deriv (fun u => γ u ν) s) s := by
    refine hasDerivAt_vec4 fun σ => ?_
    let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hcd1 : ContDiffAt ℝ 1 (ev1 ∘ fderiv ℝ (fun u => γ u σ)) s :=
      ev1.contDiff.contDiffAt.comp s ((hγ_cd2 σ).fderiv_right (m := 1) (by norm_num))
    have heq_d : (ev1 ∘ fderiv ℝ (fun u => γ u σ)) = deriv (fun u => γ u σ) := by
      ext t; rfl
    rw [heq_d] at hcd1
    have hd := (hcd1.differentiableAt one_ne_zero).hasDerivAt
    have hacc0 := congr_fun (hγ.accel_zero s hs) σ
    unfold geodesicAccel4 at hacc0
    dsimp only [Pi.zero_apply] at hacc0
    have hacc_eq :
        deriv (fun t => deriv (fun u => γ u σ) t) s =
          - ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (γ s) σ μ ν *
              deriv (fun u => γ u μ) s * deriv (fun u => γ u ν) s := by
      linarith
    rwa [hacc_eq] at hd
  exact h1.prodMk h2

/-- Forward trapped-ball lemma on `[t₀, t_end]`: if `α(t₀) ∈ closedBall z₀ (R / 3)`,
`t_end - t₀ ≤ R / (4 * M_F)`, and `HasDerivAt α (G (α t)) t` on `[t₀, t_end]` with
`‖G z‖ ≤ M_F` on `closedBall z₀ R`, then `α(t) ∈ closedBall z₀ R` for all `t ∈ [t₀, t_end]`. -/
private lemma ode_stays_in_closedBall_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {α : ℝ → E} {z₀ : E} {t₀ t_end R M_F : ℝ}
    (_hle : t₀ ≤ t_end) (hR : 0 < R) (hM : 0 < M_F)
    (hlen : t_end - t₀ ≤ R / (4 * M_F))
    (hG_bound : ∀ z ∈ closedBall z₀ R, ‖G z‖ ≤ M_F)
    (hα0 : α t₀ ∈ closedBall z₀ (R / 3))
    (hα_ode : ∀ t ∈ Set.Icc t₀ t_end, HasDerivAt α (G (α t)) t) :
    MapsTo α (Set.Icc t₀ t_end) (closedBall z₀ R) := by
  intro t_q ht_q
  by_contra hnot
  have hα0_norm : ‖α t₀ - z₀‖ ≤ R / 3 := mem_closedBall_iff_norm.mp hα0
  have hcont : ContinuousOn α (Set.Icc t₀ t_end) :=
    fun t ht => (hα_ode t ht).continuousAt.continuousWithinAt
  let S : Set ℝ := {t ∈ Set.Icc t₀ t_end | 2 * R / 3 ≤ ‖α t - z₀‖}
  have hS_ne : S.Nonempty := by
    refine ⟨t_q, ht_q, ?_⟩
    rw [mem_closedBall_iff_norm, not_le] at hnot
    linarith
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S :=
    (hcont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let th := sInf S
  have hth_mem : th ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hth_gt : t₀ < th := by
    rcases lt_or_eq_of_le hth_mem.1.1 with hlt | heq
    · exact hlt
    · exfalso
      have h1 : 2 * R / 3 ≤ ‖α th - z₀‖ := hth_mem.2
      rw [← heq] at h1
      linarith
  have h_in_Ico : ∀ t ∈ Set.Ico t₀ th, ‖α t - z₀‖ ≤ 2 * R / 3 := by
    intro t ht
    have hnotS : t ∉ S := notMem_of_lt_csInf ht.2 hS_bdd
    have ht_Icc : t ∈ Set.Icc t₀ t_end := ⟨ht.1, le_trans (le_of_lt ht.2) hth_mem.1.2⟩
    by_contra hgt
    exact hnotS ⟨ht_Icc, le_of_lt (not_le.mp hgt)⟩
  have hth_eq : ‖α th - z₀‖ ≤ 2 * R / 3 := by
    have hcl : th ∈ closure (Set.Ico t₀ th) := by
      rw [closure_Ico (ne_of_lt hth_gt)]
      exact Set.right_mem_Icc.mpr (le_of_lt hth_gt)
    have hc_th : ContinuousWithinAt (fun t => ‖α t - z₀‖) (Set.Ico t₀ th) th :=
      ((hα_ode th hth_mem.1).continuousAt.sub continuousAt_const).norm.continuousWithinAt
    have : (𝓝[Set.Ico t₀ th] th).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact le_of_tendsto hc_th (eventually_nhdsWithin_of_forall h_in_Ico)
  have h_in_ball : ∀ t ∈ Set.Icc t₀ th, α t ∈ closedBall z₀ R := by
    intro t ht
    rw [mem_closedBall_iff_norm]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact le_trans (h_in_Ico t ⟨ht.1, hlt⟩) (by linarith)
    · linarith
  have hmvt : ‖α th - α t₀‖ ≤ M_F * ‖th - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun t => G (α t))
      (fun t ht => (hα_ode t ⟨ht.1, le_trans ht.2 hth_mem.1.2⟩).hasDerivWithinAt)
      (fun t ht => hG_bound (α t) (h_in_ball t ht))
      (convex_Icc t₀ th)
      (Set.left_mem_Icc.mpr (le_of_lt hth_gt))
      (Set.right_mem_Icc.mpr (le_of_lt hth_gt))
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hth_gt)] at hmvt
  have hth_diff : th - t₀ ≤ t_end - t₀ := by linarith [hth_mem.1.2]
  have hMε : M_F * (th - t₀) ≤ R / 4 := by
    calc
      M_F * (th - t₀) ≤ M_F * (t_end - t₀) := mul_le_mul_of_nonneg_left hth_diff (le_of_lt hM)
      _ ≤ M_F * (R / (4 * M_F)) := mul_le_mul_of_nonneg_left hlen (le_of_lt hM)
      _ = R / 4 := by field_simp [ne_of_gt hM]
  have htri : ‖α th - z₀‖ ≤ ‖α th - α t₀‖ + ‖α t₀ - z₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub (α th) (α t₀) z₀
  -- Wait: `hth_eq` already contradicted `hth_mem.2`? No! `hth_mem.2` is `2 R / 3 ≤ ‖α th - z₀‖`!
  -- Together with `htri`, `hmvt`, `hMε`, `hα0_norm`: `2 R / 3 ≤ R / 4 + R / 3 = 7 R / 12`, contradiction!
  linarith [hth_mem.2]

/-- Two-sided trapped-ball lemma around `t₀`: if `α(t₀) ∈ closedBall z₀ (R / 3)` and
`max (t₀ - a) (b - t₀) ≤ R / (4 * M_F)` with `t₀ ∈ [a, b]`, then `α([a, b]) ⊆ closedBall z₀ R`. -/
private lemma ode_stays_in_closedBall_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {α : ℝ → E} {z₀ : E} {a b t₀ R M_F : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hR : 0 < R) (hM : 0 < M_F)
    (hlen_left : t₀ - a ≤ R / (4 * M_F))
    (hlen_right : b - t₀ ≤ R / (4 * M_F))
    (hF_bound : ∀ z ∈ closedBall z₀ R, ‖F z‖ ≤ M_F)
    (hα0 : α t₀ ∈ closedBall z₀ (R / 3))
    (hα_ode : ∀ t ∈ Set.Icc a b, HasDerivAt α (F (α t)) t) :
    MapsTo α (Set.Icc a b) (closedBall z₀ R) := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · exact ode_stays_in_closedBall_right ht₀.2 hR hM hlen_right hF_bound hα0
      (fun u hu => hα_ode u ⟨le_trans ht₀.1 hu.1, hu.2⟩) ⟨hle, ht.2⟩
  · let β : ℝ → E := fun s => α (2 * t₀ - s)
    have hβ0 : β t₀ ∈ closedBall z₀ (R / 3) := by
      have : 2 * t₀ - t₀ = t₀ := by ring
      simpa [β, this] using hα0
    have hβ_ode : ∀ s ∈ Set.Icc t₀ (2 * t₀ - a), HasDerivAt β (-F (β s)) s := by
      intro s hs
      have hs' : 2 * t₀ - s ∈ Set.Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩
      have hlin : HasDerivAt (fun u : ℝ => 2 * t₀ - u) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id s).const_sub (2 * t₀)
      have hc : HasDerivAt β ((-1 : ℝ) • F (β s)) s :=
        (hα_ode (2 * t₀ - s) hs').scomp s hlin
      simpa using hc
    have hmaps_β := ode_stays_in_closedBall_right (t_end := 2 * t₀ - a)
      (by linarith [ht₀.1]) hR hM (by linarith)
      (fun z hz => by rw [norm_neg]; exact hF_bound z hz) hβ0 hβ_ode
    have hs_mem : 2 * t₀ - t ∈ Set.Icc t₀ (2 * t₀ - a) :=
      ⟨by linarith [hle], by linarith [ht.1]⟩
    have hres := hmaps_β hs_mem
    have hbt : β (2 * t₀ - t) = α t := by
      dsimp [β]; congr 1; ring
    rwa [hbt] at hres

private lemma not_bddAbove_of_maximal_geodesic
    {g : Sym2Field4} {Q : Set Vec3} {I : Set ℝ} {γ : ℝ → Vec4} {K : Set Vec3} {C_v : ℝ}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 Q))
    (hγ : IsMaximalAffineGeodesicOn4 g (stationaryCylinder4 Q) I γ)
    (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hγK : ∀ s ∈ I, spatialProj4 (γ s) ∈ K)
    (hCv_nonneg : 0 ≤ C_v)
    (hvb : ∀ s ∈ I, ∀ μ : Fin 4, |deriv (fun u => γ u μ) s| ≤ C_v) :
    ¬ BddAbove I := by
  classical
  intro hbdd
  let Ω := stationaryCylinder4 Q
  rcases hγ.1.nonempty_interval with ⟨s₀, hs₀⟩
  let b := sSup I
  have hb_not_mem : b ∉ I := by
    intro hbI
    rcases Metric.isOpen_iff.mp hγ.1.open_interval b hbI with ⟨δ, hδ, hball⟩
    have hmem : b + δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |(b + δ / 2) - b| = δ / 2 := by
        rw [show (b + δ / 2) - b = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      linarith)
    have hle : b + δ / 2 ≤ b := le_csSup hbdd hmem
    linarith
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne (le_csSup hbdd hs₀) fun h => hb_not_mem (h ▸ hs₀)
  have hIoo_sub : Set.Ioo s₀ b ⊆ I := by
    intro s hs
    rcases exists_lt_of_lt_csSup hγ.1.nonempty_interval hs.2 with ⟨s₁, hs₁I, hss₁⟩
    exact hγ.1.connected_interval.out hs₀ hs₁I ⟨le_of_lt hs.1, le_of_lt hss₁⟩
  -- Bound `γ s 0` on `[s₀, b)`
  have hx0_bound : ∀ s ∈ Set.Ico s₀ b,
      γ s 0 ∈ Set.Icc (γ s₀ 0 - C_v * (b - s₀)) (γ s₀ 0 + C_v * (b - s₀)) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · constructor <;> nlinarith [hs.2]
    · have hsub_s : Set.Icc s₀ s ⊆ I := fun u hu => by
        rcases eq_or_lt_of_le hu.1 with rfl | hlt'
        · exact hs₀
        · exact hIoo_sub ⟨hlt', lt_of_le_of_lt hu.2 hs.2⟩
      have hdiff0 : ∀ u ∈ Set.Icc s₀ s,
          HasDerivAt (fun t => γ t 0) (deriv (fun t => γ t 0) u) u := fun u hu => by
        have hcd2 : ContDiffAt ℝ 2 (fun t => γ t 0) u :=
          (hγ.1.smooth_curve 0).contDiffAt (hγ.1.open_interval.mem_nhds (hsub_s hu))
        exact ((hcd2.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
      have hmvt : ‖γ s 0 - γ s₀ 0‖ ≤ C_v * ‖s - s₀‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f' := fun t => deriv (fun u => γ u 0) t)
          (fun u hu => (hdiff0 u hu).hasDerivWithinAt)
          (fun u hu => by rw [Real.norm_eq_abs]; exact hvb u (hsub_s hu) 0)
          (convex_Icc s₀ s)
          (Set.left_mem_Icc.mpr (le_of_lt hlt))
          (Set.right_mem_Icc.mpr (le_of_lt hlt))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), abs_le] at hmvt
      have hsb : C_v * (s - s₀) ≤ C_v * (b - s₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) hCv_nonneg
      constructor <;> linarith
  -- Compact phase-space container for sequence `s_n → b⁻`
  let I_x0 := Set.Icc (γ s₀ 0 - C_v * (b - s₀)) (γ s₀ 0 + C_v * (b - s₀))
  let toVec4 : ℝ × Vec3 → Vec4 := fun p => spacetimePoint4 p.1 p.2
  have htoVec4_cont : Continuous toVec4 := by
    refine continuous_pi fun μ => ?_
    cases μ using Fin.cases
    · exact continuous_fst
    · rename_i j; exact (continuous_apply j).comp continuous_snd
  have hK_x : IsCompact (toVec4 '' (I_x0 ×ˢ K)) :=
    (isCompact_Icc.prod hK).image htoVec4_cont
  let K_phase : Set (Vec4 × Vec4) := (toVec4 '' (I_x0 ×ˢ K)) ×ˢ closedBall (0 : Vec4) C_v
  have hK_phase : IsCompact K_phase := hK_x.prod (isCompact_closedBall (0 : Vec4) C_v)
  let seq_s : ℕ → ℝ := fun n => b - (b - s₀) / ((n : ℝ) + 2)
  have hseq_I : ∀ n : ℕ, seq_s n ∈ Set.Ioo s₀ b := by
    intro n
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < (b - s₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hdiv_lt : (b - s₀) / ((n : ℝ) + 2) < b - s₀ := div_lt_self (by linarith) hn
    dsimp [seq_s]; constructor <;> linarith
  have hseq_tend : Tendsto seq_s atTop (𝓝 b) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      dsimp; push_cast; ring
    have h1 : Tendsto (fun n : ℕ => b - (b - s₀) * ((1 : ℝ) / ((n : ℝ) + 2))) atTop
        (𝓝 (b - (b - s₀) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
    simpa [seq_s, div_eq_mul_inv] using h1
  let zγ : ℝ → Vec4 × Vec4 := fun t => (γ t, fun μ => deriv (fun u => γ u μ) t)
  have hseq_mem : ∀ n : ℕ, zγ (seq_s n) ∈ K_phase := by
    intro n
    have hs_in : seq_s n ∈ Set.Ioo s₀ b := hseq_I n
    have hsI : seq_s n ∈ I := hIoo_sub hs_in
    refine ⟨?_, ?_⟩
    · refine ⟨(γ (seq_s n) 0, spatialProj4 (γ (seq_s n))),
        ⟨hx0_bound (seq_s n) ⟨le_of_lt hs_in.1, hs_in.2⟩, hγK (seq_s n) hsI⟩, ?_⟩
      ext μ; cases μ using Fin.cases <;> rfl
    · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hCv_nonneg]
      intro μ; rw [Real.norm_eq_abs]; exact hvb (seq_s n) hsI μ
  rcases hK_phase.tendsto_subseq hseq_mem with ⟨z_star, hz_star_mem, φ, hφ_mono, hφ_tend⟩
  have hz_star_Ω : z_star ∈ Ω ×ˢ (Set.univ : Set Vec4) := by
    refine ⟨?_, Set.mem_univ _⟩
    rcases hz_star_mem.1 with ⟨⟨t_st, q_st⟩, ⟨_, hqK⟩, heq⟩
    change spatialProj4 z_star.1 ∈ Q
    rw [← heq]
    have hsp : spatialProj4 (toVec4 (t_st, q_st)) = q_st := by ext i; rfl
    rw [hsp]; exact hKQ hqK
  -- Local Picard–Lindelöf around `z_star`
  let F := geodesicPhaseVec4 g
  have hF_cd : ContDiffAt ℝ (⊤ : ℕ∞) F z_star :=
    (contDiffOn_geodesicPhaseVec4 hg).contDiffAt
      ((hg.open_domain.prod isOpen_univ).mem_nhds hz_star_Ω)
  have hF_cd1 : ContDiffAt ℝ 1 F z_star := hF_cd.of_le (by simp)
  rcases hF_cd1.exists_lipschitzOnWith with ⟨K_lip, U_lip, hU_lip_nhds, hLip_U⟩
  rcases Metric.mem_nhds_iff.mp
      (Filter.inter_mem ((hg.open_domain.prod isOpen_univ).mem_nhds hz_star_Ω) hU_lip_nhds)
    with ⟨R₀, hR₀_pos, hball_R₀⟩
  let R := R₀ / 2
  have hR_pos : 0 < R := half_pos hR₀_pos
  have hcb_sub : closedBall z_star R ⊆ Ω ×ˢ Set.univ ∧ closedBall z_star R ⊆ U_lip := by
    have hsub : closedBall z_star R ⊆ ball z_star R₀ :=
      closedBall_subset_ball (half_lt_self hR₀_pos)
    exact ⟨fun z hz => (hball_R₀ (hsub hz)).1, fun z hz => (hball_R₀ (hsub hz)).2⟩
  have hLip_R : LipschitzOnWith K_lip F (closedBall z_star R) := hLip_U.mono hcb_sub.2
  let M_F : ℝ := (K_lip : ℝ) * R + ‖F z_star‖ + 1
  have hM_pos : 0 < M_F := by
    have : 0 ≤ (K_lip : ℝ) * R := mul_nonneg K_lip.coe_nonneg (le_of_lt hR_pos)
    have : 0 ≤ ‖F z_star‖ := norm_nonneg _
    dsimp [M_F]; linarith
  have hF_bound : ∀ z ∈ closedBall z_star R, ‖F z‖ ≤ M_F := by
    intro z hz
    have hsub_norm : ‖F z - F z_star‖ ≤ (K_lip : ℝ) * ‖z - z_star‖ :=
      hLip_R.norm_sub_le hz (mem_closedBall_self (le_of_lt hR_pos))
    have hdist : ‖z - z_star‖ ≤ R := mem_closedBall_iff_norm.mp hz
    have htri : ‖F z‖ ≤ ‖F z - F z_star‖ + ‖F z_star‖ := norm_le_norm_sub_add _ _
    have hmul : (K_lip : ℝ) * ‖z - z_star‖ ≤ (K_lip : ℝ) * R :=
      mul_le_mul_of_nonneg_left hdist K_lip.coe_nonneg
    dsimp [M_F]; linarith
  rcases hF_cd1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    with ⟨r₁, hr₁_pos, ε₁, hε₁_pos, hflow0⟩
  let r := min r₁ (R / 3)
  have hr_pos : 0 < r := lt_min hr₁_pos (by positivity)
  let ε := min (ε₁ / 2) (R / (4 * M_F))
  have hε_pos : 0 < ε := lt_min (half_pos hε₁_pos) (div_pos hR_pos (by positivity))
  have hε_lt₁ : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
  have hε_le₂ : ε ≤ R / (4 * M_F) := min_le_right _ _
  have hev1 : ∀ᶠ n in atTop, b - ε / 2 < seq_s (φ n) :=
    (hseq_tend.comp hφ_mono.tendsto_atTop).eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ n in atTop, zγ (seq_s (φ n)) ∈ closedBall z_star r :=
    hφ_tend.eventually (closedBall_mem_nhds z_star hr_pos)
  rcases (hev1.and hev2).exists with ⟨n₀, hn₀_t, hn₀_z⟩
  let t₁ := seq_s (φ n₀)
  have ht₁_Ioo : t₁ ∈ Set.Ioo s₀ b := hseq_I (φ n₀)
  have ht₁_I : t₁ ∈ I := hIoo_sub ht₁_Ioo
  have hz_r₁ : zγ t₁ ∈ closedBall z_star r₁ :=
    closedBall_subset_closedBall (min_le_left _ _) hn₀_z
  have hz_R3 : zγ t₁ ∈ closedBall z_star (R / 3) :=
    closedBall_subset_closedBall (min_le_right _ _) hn₀_z
  rcases hflow0 (zγ t₁) hz_r₁ with ⟨α₀, hα₀_init, hα₀_ode⟩
  let α : ℝ → Vec4 × Vec4 := fun t => α₀ (t - t₁)
  have hα_init : α t₁ = zγ t₁ := by simp [α, hα₀_init]
  have hα_ode₁ : ∀ t ∈ Set.Ioo (t₁ - ε₁) (t₁ + ε₁), HasDerivAt α (F (α t)) t := by
    intro t ht
    have hsh : t - t₁ ∈ Set.Ioo (0 - ε₁) (0 + ε₁) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlin : HasDerivAt (fun u : ℝ => u - t₁) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₁
    have hc : HasDerivAt α ((1 : ℝ) • F (α t)) t :=
      (hα₀_ode (t - t₁) hsh).scomp t hlin
    simpa using hc
  have hα_maps_R : MapsTo α (Set.Icc (t₁ - ε) (t₁ + ε)) (closedBall z_star R) :=
    ode_stays_in_closedBall_Icc (t₀ := t₁) ⟨by linarith [hε_pos], by linarith [hε_pos]⟩ hR_pos hM_pos
      (by linarith [hε_le₂]) (by linarith [hε_le₂]) hF_bound (by rwa [hα_init])
      (fun t ht => hα_ode₁ t ⟨by linarith [ht.1, hε_lt₁], by linarith [ht.2, hε_lt₁]⟩)
  let δ := min (ε / 2) ((t₁ - s₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by linarith [ht₁_Ioo.1])
  have hδ_le_ε2 : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_t₁ : δ ≤ (t₁ - s₀) / 2 := min_le_right _ _
  have hb_lt_t₁_ε : b < t₁ + ε := by linarith [hn₀_t, hε_pos]
  let J := Set.Ioo (t₁ - δ) (t₁ + ε)
  have hIJ_eq : I ∩ J = Set.Ioo (t₁ - δ) b := by
    ext t
    constructor
    · rintro ⟨htI, htJ⟩
      refine ⟨htJ.1, lt_of_le_of_ne (le_csSup hbdd htI) fun h => hb_not_mem (h ▸ htI)⟩
    · intro ht
      refine ⟨hIoo_sub ⟨by linarith [ht.1, hδ_le_t₁, ht₁_Ioo.1], ht.2⟩,
        ⟨ht.1, lt_trans ht.2 hb_lt_t₁_ε⟩⟩
  have hzγ_in_R : ∀ t ∈ Set.Ioo (t₁ - δ) b, zγ t ∈ closedBall z_star R := by
    intro t ht
    have hsub_t : Set.Icc (min t t₁) (max t t₁) ⊆ I := fun u hu =>
      hIoo_sub ⟨lt_of_lt_of_le (lt_min (by linarith [ht.1, hδ_le_t₁, ht₁_Ioo.1]) ht₁_Ioo.1) hu.1,
        lt_of_le_of_lt hu.2 (max_lt ht.2 ht₁_Ioo.2)⟩
    have hmaps_t := ode_stays_in_closedBall_Icc
      (a := min t t₁) (b := max t t₁) (t₀ := t₁)
      ⟨min_le_right t t₁, le_max_right t t₁⟩ hR_pos hM_pos
      (by
        have : t₁ - min t t₁ ≤ δ := by
          rcases le_total t t₁ with h | h
          · rw [min_eq_left h]; linarith [ht.1]
          · rw [min_eq_right h]; linarith [hδ_pos]
        linarith [hδ_le_ε2, hε_pos, hε_le₂])
      (by
        have : max t t₁ - t₁ ≤ ε := by
          rcases le_total t t₁ with h | h
          · rw [max_eq_right h]; linarith [hε_pos]
          · rw [max_eq_left h]; linarith [ht.2, hn₀_t, hε_pos]
        linarith [hε_le₂])
      hF_bound hz_R3
      (fun u hu => hasDerivAt_geodesicPhaseCurve4 hγ.1 (hsub_t hu))
    exact hmaps_t ⟨min_le_left t t₁, le_max_left t t₁⟩
  have hJ_sub_Icc : J ⊆ Set.Icc (t₁ - ε) (t₁ + ε) :=
    fun t ht => ⟨by linarith [ht.1, hδ_le_ε2, hε_pos], le_of_lt ht.2⟩
  have hJ_sub_Ioo₁ : J ⊆ Set.Ioo (t₁ - ε₁) (t₁ + ε₁) :=
    fun t ht => ⟨by linarith [ht.1, hδ_le_ε2, hε_pos, hε_lt₁], by linarith [ht.2, hε_lt₁]⟩
  have hagree : EqOn α zγ (Set.Ioo (t₁ - δ) b) :=
    ODE_solution_unique_of_mem_Ioo
      (v := fun _ => F) (s := fun _ => closedBall z_star R)
      (fun _ _ => hLip_R)
      ⟨by linarith [hδ_pos], ht₁_Ioo.2⟩
      (fun t ht => ⟨hα_ode₁ t (hJ_sub_Ioo₁ ⟨ht.1, lt_trans ht.2 hb_lt_t₁_ε⟩),
        hα_maps_R (hJ_sub_Icc ⟨ht.1, lt_trans ht.2 hb_lt_t₁_ε⟩)⟩)
      (fun t ht => ⟨hasDerivAt_geodesicPhaseCurve4 hγ.1
        (hIoo_sub ⟨by linarith [ht.1, hδ_le_t₁, ht₁_Ioo.1], ht.2⟩), hzγ_in_R t ht⟩)
      hα_init
  let I' := I ∪ J
  let γ' : ℝ → Vec4 := fun t => if t ∈ I then γ t else (α t).1
  have hγ'_eq_on_I : ∀ t ∈ I, γ' t = γ t := fun t ht => by
    dsimp only [γ']; split_ifs; rfl
  have hγ'_eq_on_J : ∀ t ∈ J, γ' t = (α t).1 := by
    intro t htJ
    dsimp only [γ']
    split_ifs with htI
    · have htIJ : t ∈ Set.Ioo (t₁ - δ) b := by rw [← hIJ_eq]; exact ⟨htI, htJ⟩
      exact (congr_arg Prod.fst (hagree htIJ)).symm
    · rfl
  have hα_smooth_accel :
      (∀ μ : Fin 4, ContDiffOn ℝ 2 (fun t => (α t).1 μ) J) ∧
      (∀ t ∈ J, (α t).1 ∈ Ω) ∧
      (∀ t ∈ J, geodesicAccel4 g (fun u => (α u).1) t = 0) := by
    have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F (Ω ×ˢ Set.univ) := contDiffOn_geodesicPhaseVec4 hg
    have hα_cd_Icc : ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Icc (t₁ - ε) (t₁ + ε)) := by
      let f_ode : ℝ → Vec4 × Vec4 → Vec4 × Vec4 := fun _ z => F z
      have hf_unc : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f_ode)
          (Set.Icc (t₁ - ε) (t₁ + ε) ×ˢ (Ω ×ˢ (Set.univ : Set Vec4))) := by
        have hsnd_p :
            ContDiffOn ℝ (⊤ : ℕ∞)
              (Prod.snd : ℝ × (Vec4 × Vec4) → Vec4 × Vec4)
              (Set.Icc (t₁ - ε) (t₁ + ε) ×ˢ (Ω ×ˢ Set.univ)) :=
          (ContinuousLinearMap.snd ℝ ℝ (Vec4 × Vec4)).contDiff.contDiffOn
        exact hF_smooth.comp hsnd_p fun p hp => hp.2
      exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf_unc
        (fun u hu => (hα_ode₁ u ⟨by linarith [hu.1, hε_lt₁],
          by linarith [hu.2, hε_lt₁]⟩).hasDerivWithinAt)
        (fun u hu => hcb_sub.1 (hα_maps_R hu))
    have hderiv1 : ∀ t ∈ J, ∀ μ : Fin 4, deriv (fun u => (α u).1 μ) t = (α t).2 μ := by
      intro t ht μ
      have hfst : HasDerivAt (fun u => (α u).1) ((α t).2) t :=
        (ContinuousLinearMap.fst ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt t
          (hα_ode₁ t (hJ_sub_Ioo₁ ht))
      exact (hasDerivAt_vec4_coord hfst μ).deriv
    refine ⟨?_, fun t ht => (hcb_sub.1 (hα_maps_R (hJ_sub_Icc ht))).1, ?_⟩
    · intro μ
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (α t).1 μ) (Set.Icc (t₁ - ε) (t₁ + ε)) :=
        ((coordCLM4 μ).comp (ContinuousLinearMap.fst ℝ Vec4 Vec4)).contDiff.comp_contDiffOn
          hα_cd_Icc
      exact (h1.mono hJ_sub_Icc).of_le (by simp)
    · intro t ht
      ext σ
      dsimp only [geodesicAccel4, Pi.zero_apply]
      have hev : (fun t' => deriv (fun u => (α u).1 σ) t') =ᶠ[nhds t]
          (fun t' => (α t').2 σ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with t' ht'
        exact hderiv1 t' ht' σ
      rw [hev.deriv_eq]
      have hsnd : HasDerivAt (fun u => (α u).2) ((F (α t)).2) t :=
        (ContinuousLinearMap.snd ℝ Vec4 Vec4).hasFDerivAt.comp_hasDerivAt t
          (hα_ode₁ t (hJ_sub_Ioo₁ ht))
      rw [(hasDerivAt_vec4_coord hsnd σ).deriv]
      dsimp only [F, geodesicPhaseVec4]
      simp_rw [hderiv1 t ht]
      ring
  have hI'_open : IsOpen I' := hγ.1.open_interval.union isOpen_Ioo
  have hI'_conn : OrdConnected I' := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rcases hx with hxI | hxJ <;> rcases hy with hyI | hyJ
    · exact Or.inl (hγ.1.connected_interval.out hxI hyI hz)
    · by_cases hzb : z < b
      · rcases le_or_gt z t₁ with hzt₁ | hzt₁
        · exact Or.inl (hγ.1.connected_interval.out hxI ht₁_I ⟨hz.1, hzt₁⟩)
        · exact Or.inl (hIoo_sub ⟨lt_trans ht₁_Ioo.1 hzt₁, hzb⟩)
      · exact Or.inr ⟨by linarith [ht₁_Ioo.2, hδ_pos, not_lt.mp hzb], lt_of_le_of_lt hz.2 hyJ.2⟩
    · by_cases hzb : z < b
      · exact Or.inl (hIoo_sub ⟨by linarith [hxJ.1, hz.1, hδ_le_t₁, ht₁_Ioo.1], hzb⟩)
      · have hy_lt_b : y < b :=
          lt_of_le_of_ne (le_csSup hbdd hyI) fun h => hb_not_mem (h ▸ hyI)
        linarith [hz.2, not_lt.mp hzb]
    · exact Or.inr (ordConnected_Ioo.out hxJ hyJ hz)
  have hγ'_geod : IsAffineGeodesicOn4 g Ω I' γ' :=
    { open_interval := hI'_open
      connected_interval := hI'_conn
      nonempty_interval := hγ.1.nonempty_interval.mono subset_union_left
      smooth_curve := fun μ t ht => by
        rcases ht with htI | htJ
        · have hev : (fun u => γ' u μ) =ᶠ[nhds t] (fun u => γ u μ) := by
            filter_upwards [hγ.1.open_interval.mem_nhds htI] with u hu
            rw [hγ'_eq_on_I u hu]
          exact (((hγ.1.smooth_curve μ).contDiffAt
            (hγ.1.open_interval.mem_nhds htI)).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hev : (fun u => γ' u μ) =ᶠ[nhds t] (fun u => (α u).1 μ) := by
            filter_upwards [isOpen_Ioo.mem_nhds htJ] with u hu
            rw [hγ'_eq_on_J u hu]
          exact (((hα_smooth_accel.1 μ).contDiffAt
            (isOpen_Ioo.mem_nhds htJ)).congr_of_eventuallyEq hev).contDiffWithinAt
      in_domain := fun t ht => by
        rcases ht with htI | htJ
        · rw [hγ'_eq_on_I t htI]; exact hγ.1.in_domain t htI
        · rw [hγ'_eq_on_J t htJ]; exact hα_smooth_accel.2.1 t htJ
      nonconstant := by
        rcases hγ.1.nonconstant with ⟨s_nc, hs_nc, hne⟩
        refine ⟨s_nc, Or.inl hs_nc, ?_⟩
        have hev : ∀ μ : Fin 4, (fun u => γ' u μ) =ᶠ[nhds s_nc] (fun u => γ u μ) := by
          intro μ
          filter_upwards [hγ.1.open_interval.mem_nhds hs_nc] with u hu
          rw [hγ'_eq_on_I u hu]
        have hdeq : (fun μ : Fin 4 => deriv (fun u => γ' u μ) s_nc) =
            (fun μ : Fin 4 => deriv (fun u => γ u μ) s_nc) := by
          ext μ; exact (hev μ).deriv_eq
        rw [hdeq]; exact hne
      accel_zero := fun t ht => by
        rcases ht with htI | htJ
        · have hev : γ' =ᶠ[nhds t] γ := by
            filter_upwards [hγ.1.open_interval.mem_nhds htI] with u hu
            exact hγ'_eq_on_I u hu
          have hev_c : ∀ μ : Fin 4, (fun u => γ' u μ) =ᶠ[nhds t] (fun u => γ u μ) :=
            fun μ => hev.fun_comp (fun x : Vec4 => x μ)
          have hd1 : ∀ μ : Fin 4,
              (fun s' => deriv (fun u => γ' u μ) s') =ᶠ[nhds t]
              (fun s' => deriv (fun u => γ u μ) s') := by
            intro μ
            filter_upwards [hγ.1.open_interval.mem_nhds htI] with s' hs'
            have hev_s' : (fun u => γ' u μ) =ᶠ[nhds s'] (fun u => γ u μ) := by
              filter_upwards [hγ.1.open_interval.mem_nhds hs'] with u hu
              exact congr_fun (hγ'_eq_on_I u hu) μ
            exact hev_s'.deriv_eq
          ext σ
          unfold geodesicAccel4
          rw [(hd1 σ).deriv_eq, hev.self_of_nhds]
          simp_rw [fun μ => (hev_c μ).deriv_eq]
          exact congr_fun (hγ.1.accel_zero t htI) σ
        · have hev : γ' =ᶠ[nhds t] (fun u => (α u).1) := by
            filter_upwards [isOpen_Ioo.mem_nhds htJ] with u hu
            exact hγ'_eq_on_J u hu
          have hev_c : ∀ μ : Fin 4, (fun u => γ' u μ) =ᶠ[nhds t] (fun u => (α u).1 μ) :=
            fun μ => hev.fun_comp (fun x : Vec4 => x μ)
          have hd1 : ∀ μ : Fin 4,
              (fun s' => deriv (fun u => γ' u μ) s') =ᶠ[nhds t]
              (fun s' => deriv (fun u => (α u).1 μ) s') := by
            intro μ
            filter_upwards [isOpen_Ioo.mem_nhds htJ] with s' hs'
            have hev_s' : (fun u => γ' u μ) =ᶠ[nhds s'] (fun u => (α u).1 μ) := by
              filter_upwards [isOpen_Ioo.mem_nhds hs'] with u hu
              exact congr_fun (hγ'_eq_on_J u hu) μ
            exact hev_s'.deriv_eq
          ext σ
          unfold geodesicAccel4
          rw [(hd1 σ).deriv_eq, hev.self_of_nhds]
          simp_rw [fun μ => (hev_c μ).deriv_eq]
          exact congr_fun (hα_smooth_accel.2.2 t htJ) σ }
  have hI'_eq_I : I' = I := hγ.2 I' γ' hγ'_geod subset_union_left hγ'_eq_on_I
  have hb_in_J : b ∈ J := ⟨by linarith [ht₁_Ioo.2, hδ_pos], hb_lt_t₁_ε⟩
  have hb_in_I : b ∈ I := by
    rw [← hI'_eq_I]; exact Or.inr hb_in_J
  exact hb_not_mem hb_in_I

private lemma isAffineGeodesicOn4_neg {g : Sym2Field4} {Ω : Set Vec4}
    {I : Set ℝ} {γ : ℝ → Vec4} (hγ : IsAffineGeodesicOn4 g Ω I γ) :
    IsAffineGeodesicOn4 g Ω (Neg.neg ⁻¹' I) (fun s => γ (-s)) :=
  { open_interval := hγ.open_interval.preimage continuous_neg
    connected_interval :=
      ⟨fun _ hx _ hy _ hz => hγ.connected_interval.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
    nonempty_interval := by
      rcases hγ.nonempty_interval with ⟨s₀, hs₀⟩
      exact ⟨-s₀, by simpa using hs₀⟩
    smooth_curve := fun μ =>
      (hγ.smooth_curve μ).comp contDiff_neg.contDiffOn (fun _ hs => hs)
    in_domain := fun s hs => hγ.in_domain (-s) hs
    nonconstant := by
      rcases hγ.nonconstant with ⟨s₀, hs₀, hne⟩
      refine ⟨-s₀, by simpa using hs₀, ?_⟩
      intro h0
      apply hne
      ext μ
      have hval : deriv (fun u => γ (-u) μ) (-s₀) = 0 := congr_fun h0 μ
      rw [deriv_comp_neg (f := fun v => γ v μ), neg_neg, neg_eq_zero] at hval
      exact hval
    accel_zero := fun s hs => by
      ext σ
      unfold geodesicAccel4
      dsimp only [Pi.zero_apply]
      have hd1_eq : (fun t => deriv (fun u => γ (-u) σ) t) =
          -(fun t => deriv (fun v => γ v σ) (-t)) := by
        ext t; exact deriv_comp_neg (f := fun v => γ v σ) (x := t)
      rw [hd1_eq, deriv.neg, deriv_comp_neg (f := fun v => deriv (fun w => γ w σ) v) (x := s),
        neg_neg]
      simp_rw [fun μ : Fin 4 => deriv_comp_neg (f := fun v => γ v μ)]
      have h0 := congr_fun (hγ.accel_zero (-s) hs) σ
      unfold geodesicAccel4 at h0
      dsimp only [Pi.zero_apply] at h0
      have hsum_eq :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (γ (-s)) σ μ ν * (-deriv (fun v => γ v μ) (-s)) *
              (-deriv (fun v => γ v ν) (-s))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (γ (-s)) σ μ ν * deriv (fun v => γ v μ) (-s) *
              deriv (fun v => γ v ν) (-s)) :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
      linarith }

/-- Any maximally extended affine geodesic `γ : I → ℝ × Q` of a smooth Lorentzian metric `g` whose
stationary quotient projection `π(γ(I))` stays in a compact set `K ⊆ Q` and whose coordinate
velocity components are uniformly bounded on `I` has domain `I = ℝ`. -/
theorem maximal_geodesic_eq_univ_of_compact_spatial_and_vel_bound
    {g : Sym2Field4} {Q : Set Vec3} {I : Set ℝ} {γ : ℝ → Vec4} {K : Set Vec3} {C_v : ℝ}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 Q))
    (hγ : IsMaximalAffineGeodesicOn4 g (stationaryCylinder4 Q) I γ)
    (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hγK : ∀ s ∈ I, spatialProj4 (γ s) ∈ K)
    (hCv_nonneg : 0 ≤ C_v)
    (hvb : ∀ s ∈ I, ∀ μ : Fin 4, |deriv (fun u => γ u μ) s| ≤ C_v) :
    I = Set.univ := by
  have hnot_above : ¬ BddAbove I :=
    not_bddAbove_of_maximal_geodesic hg hγ hK hKQ hγK hCv_nonneg hvb
  have hγ_rev_max :
      IsMaximalAffineGeodesicOn4 g (stationaryCylinder4 Q) (Neg.neg ⁻¹' I) (fun s => γ (-s)) := by
    refine ⟨isAffineGeodesicOn4_neg hγ.1, fun I' γ' hγ' hsub hagree => ?_⟩
    have hsub' : I ⊆ Neg.neg ⁻¹' I' := fun s hs => by
      have : -(-s) ∈ I := by simpa using hs
      exact hsub this
    have hagree' : ∀ s ∈ I, (fun u => γ' (-u)) s = γ s := fun s hs => by
      have : -s ∈ Neg.neg ⁻¹' I := by simpa using hs
      simpa using hagree (-s) this
    have heq := hγ.2 (Neg.neg ⁻¹' I') (fun u => γ' (-u)) (isAffineGeodesicOn4_neg hγ') hsub' hagree'
    ext s
    have := Set.ext_iff.mp heq (-s)
    simpa using this
  have hvb_rev : ∀ s ∈ Neg.neg ⁻¹' I, ∀ μ : Fin 4, |deriv (fun u => γ (-u) μ) s| ≤ C_v := by
    intro s hs μ
    rw [deriv_comp_neg (f := fun v => γ v μ), abs_neg]
    exact hvb (-s) hs μ
  have hnot_above_rev : ¬ BddAbove (Neg.neg ⁻¹' I) :=
    not_bddAbove_of_maximal_geodesic hg hγ_rev_max hK hKQ (fun s hs => hγK (-s) hs)
      hCv_nonneg hvb_rev
  have hnot_below : ¬ BddBelow I := by
    intro hbelow
    rcases hbelow with ⟨m, hm⟩
    apply hnot_above_rev
    refine ⟨-m, fun s hs => ?_⟩
    have : m ≤ -s := hm hs
    linarith
  ext t
  simp only [Set.mem_univ, iff_true]
  have h1 : ∃ s₁ ∈ I, s₁ ≤ t := by
    by_contra h
    exact hnot_below ⟨t, fun s hs => le_of_not_gt fun hgt => h ⟨s, hs, le_of_lt hgt⟩⟩
  have h2 : ∃ s₂ ∈ I, t ≤ s₂ := by
    by_contra h
    exact hnot_above ⟨t, fun s hs => le_of_not_gt fun hgt => h ⟨s, hs, le_of_lt hgt⟩⟩
  rcases h1 with ⟨s₁, hs₁, hs₁t⟩
  rcases h2 with ⟨s₂, hs₂, hts₂⟩
  exact hγ.1.connected_interval.out hs₁ hs₂ ⟨hs₁t, hts₂⟩

end TruthMines.DegenerateErgoregionKillingExtension
