module

public import TruthMines.Results.LuQiKengBergmanZeros.BergmanProps

/-!
# Ramadanov's Theorem for Increasing Exhaustions of Open Sets in `ℂ²`

This module proves the pointwise form of Ramadanov's theorem (Ramadanov 1967; cf. Chen 2026,
Theorem 1.4.1) for the Bergman kernel `bergmanKernel` on arbitrary open sets in `ℂ × ℂ`:

* `bergmanKernel_diag_re_antitone`: domain monotonicity `K_V(η, η).re ≤ K_U(η, η).re` for
  open sets `U ⊆ V ⊆ ℂ²` and `η ∈ U`.
* `norm_bergmanKernelFun_sub_restrict_sq_le`: the key Hilbert-space identity
  `‖K_U(·, η) - K_V(·, η)|_U‖²_{L²(U)} ≤ K_U(η, η).re - K_V(η, η).re`.
* `ramadanov_tendsto`: if `Ω_n ⊆ Ω_{n+1}` is an increasing sequence of open sets in `ℂ²` with
  `⋃ n, Ω_n = Ω`, then `K_{Ω_n}(ζ, η) → K_Ω(ζ, η)` for every `ζ, η ∈ Ω`.
* `ramadanov_tendsto_nhdsWithin_zero`: continuous-parameter version for any antitone open family
  `t ↦ Ω_t` exhausting `Ω` as `t → 0⁺`.

The proof is completely elementary and self-contained (requiring neither Montel's theorem nor
weak compactness): monotonicity of `a_n = K_{Ω_n}(η, η).re` makes `(K_{Ω_n}(·, η)|_{Ω_N})`
norm-Cauchy in each complete Hilbert space `A²(Ω_N)`, gluing gives a holomorphic function
`g ∈ A²(Ω)` by monotone convergence (`lintegral_iSup`), and the reproducing identity forces
`‖g - K_Ω(·, η)‖²_{L²(Ω)} ≤ K_Ω(η, η).re - lim a_n ≤ 0`.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real ENNReal

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Restriction of Bergman spaces and Hilbert-space norm identity -/

/-- Restriction map `A²(V) → A²(U)` for `U ⊆ V`. -/
noncomputable def restrictBergman {U V : Set (ℂ × ℂ)} (hsub : U ⊆ V)
    (f : bergmanSubspace V) : bergmanSubspace U :=
  toBergmanSubspace (bergmanRepFun f)
    ((bergmanRepFun_differentiableOn f).mono hsub)
    (((Lp.memLp f.1).ae_eq (bergmanRepFun_ae_eq f)).mono_measure (Measure.restrict_mono hsub le_rfl))

lemma bergmanRepFun_restrictBergman {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hsub : U ⊆ V)
    (f : bergmanSubspace V) {p : ℂ × ℂ} (hp : p ∈ U) :
    bergmanRepFun (restrictBergman hsub f) p = bergmanRepFun f p :=
  bergmanRepFun_toBergmanSubspace hU _ _ hp

lemma norm_restrictBergman_le {U V : Set (ℂ × ℂ)} (hsub : U ⊆ V) (f : bergmanSubspace V) :
    ‖restrictBergman hsub f‖ ≤ ‖f‖ := by
  change ‖(restrictBergman hsub f).1‖ ≤ ‖f.1‖
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f.1) ?_
  have h1 : eLpNorm ((restrictBergman hsub f).1 : ℂ × ℂ → ℂ) 2 (volume.restrict U) =
      eLpNorm (bergmanRepFun f) 2 (volume.restrict U) :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (((Lp.memLp f.1).ae_eq (bergmanRepFun_ae_eq f)).mono_measure
      (Measure.restrict_mono hsub le_rfl)))
  have h2 : eLpNorm (bergmanRepFun f) 2 (volume.restrict V) =
      eLpNorm (f.1 : ℂ × ℂ → ℂ) 2 (volume.restrict V) :=
    eLpNorm_congr_ae (bergmanRepFun_ae_eq f).symm
  rw [h1, ← h2]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)

lemma norm_restrictBergman_sub_le {U V W : Set (ℂ × ℂ)} (hUV : U ⊆ V) (hVW : V ⊆ W)
    (f : bergmanSubspace V) (g : bergmanSubspace W) :
    ‖restrictBergman hUV f - restrictBergman (hUV.trans hVW) g‖ ≤
      ‖f - restrictBergman hVW g‖ := by
  change ‖(restrictBergman hUV f).1 - (restrictBergman (hUV.trans hVW) g).1‖ ≤
    ‖f.1 - (restrictBergman hVW g).1‖
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  have hU_ae : (((restrictBergman hUV f).1 - (restrictBergman (hUV.trans hVW) g).1 :
      Lp ℂ 2 (volume.restrict U)) : ℂ × ℂ → ℂ) =ᵐ[volume.restrict U]
      fun p ↦ bergmanRepFun f p - bergmanRepFun g p := by
    filter_upwards [Lp.coeFn_sub (restrictBergman hUV f).1 (restrictBergman (hUV.trans hVW) g).1,
      MemLp.coeFn_toLp (((Lp.memLp f.1).ae_eq (bergmanRepFun_ae_eq f)).mono_measure
        (Measure.restrict_mono hUV le_rfl)),
      MemLp.coeFn_toLp (((Lp.memLp g.1).ae_eq (bergmanRepFun_ae_eq g)).mono_measure
        (Measure.restrict_mono (hUV.trans hVW) le_rfl))] with p hp hf hg
    rw [hp, Pi.sub_apply]
    exact congr_arg₂ (· - ·) hf hg
  have hV_ae : ((f.1 - (restrictBergman hVW g).1 :
      Lp ℂ 2 (volume.restrict V)) : ℂ × ℂ → ℂ) =ᵐ[volume.restrict V]
      fun p ↦ bergmanRepFun f p - bergmanRepFun g p := by
    filter_upwards [Lp.coeFn_sub f.1 (restrictBergman hVW g).1, bergmanRepFun_ae_eq f,
      MemLp.coeFn_toLp (((Lp.memLp g.1).ae_eq (bergmanRepFun_ae_eq g)).mono_measure
        (Measure.restrict_mono hVW le_rfl))] with p hp hf hg
    rw [hp, Pi.sub_apply]
    exact congr_arg₂ (· - ·) hf hg
  rw [eLpNorm_congr_ae hU_ae, eLpNorm_congr_ae hV_ae]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono hUV le_rfl)

private lemma restrictBergman_bergmanKernelFun_congr {U V₁ V₂ : Set (ℂ × ℂ)}
    (hEq : V₁ = V₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hsub₁ : U ⊆ V₁) (hsub₂ : U ⊆ V₂)
    {η : ℂ × ℂ} (hη₁ : η ∈ V₁) (hη₂ : η ∈ V₂) :
    restrictBergman hsub₁ (bergmanKernelFun V₁ hV₁ η hη₁) =
      restrictBergman hsub₂ (bergmanKernelFun V₂ hV₂ η hη₂) := by
  subst hEq; rfl

lemma bergmanKernel_diag_re_eq_norm_sq {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {η : ℂ × ℂ} (hη : η ∈ Ω) :
    (bergmanKernel Ω η η).re = ‖bergmanKernelFun Ω hΩ η hη‖ ^ 2 := by
  rw [bergmanKernel_eq_inner hΩ hη hη]
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (bergmanKernelFun Ω hΩ η hη)

lemma norm_sub_sq_inner_re {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have h1 : (inner ℂ (x - y) (x - y)).re = ‖x - y‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (x - y)
  have h2 : (inner ℂ x x).re = ‖x‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h3 : (inner ℂ y y).re = ‖y‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) y
  have hsymm : (inner ℂ y x).re = (inner ℂ x y).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [← h1, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.sub_re, h2, h3, hsymm]
  ring

/-- Domain monotonicity of the diagonal Bergman kernel: `U ⊆ V → K_V(η, η).re ≤ K_U(η, η).re`. -/
theorem bergmanKernel_diag_re_antitone {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hsub : U ⊆ V) {η : ℂ × ℂ} (hηU : η ∈ U) :
    (bergmanKernel V η η).re ≤ (bergmanKernel U η η).re := by
  let kU := bergmanKernelFun U hU η hηU
  let kV := bergmanKernelFun V hV η (hsub hηU)
  have hinner : inner ℂ kU (restrictBergman hsub kV) = bergmanKernel V η η := by
    rw [inner_bergmanKernelFun hU hηU, bergmanRepFun_restrictBergman hU hsub kV hηU,
      bergmanKernel_eq hV (hsub hηU) (hsub hηU)]
  have hdiagU : (bergmanKernel U η η).re = ‖kU‖ ^ 2 := bergmanKernel_diag_re_eq_norm_sq hU hηU
  have hdiagV : (bergmanKernel V η η).re = ‖kV‖ ^ 2 :=
    bergmanKernel_diag_re_eq_norm_sq hV (hsub hηU)
  have hcs : ‖kV‖ ^ 2 ≤ ‖kU‖ * ‖kV‖ := by
    calc ‖kV‖ ^ 2 = (bergmanKernel V η η).re := hdiagV.symm
      _ ≤ ‖bergmanKernel V η η‖ := Complex.re_le_norm _
      _ = ‖inner ℂ kU (restrictBergman hsub kV)‖ := by rw [hinner]
      _ ≤ ‖kU‖ * ‖restrictBergman hsub kV‖ := norm_inner_le_norm _ _
      _ ≤ ‖kU‖ * ‖kV‖ := mul_le_mul_of_nonneg_left (norm_restrictBergman_le hsub kV) (norm_nonneg _)
  have hle : ‖kV‖ ≤ ‖kU‖ := by
    rcases eq_or_lt_of_le (norm_nonneg kV) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  rw [hdiagU, hdiagV]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Key Hilbert-space difference identity for nested domains `U ⊆ V`:
`‖K_U(·, η) - K_V(·, η)|_U‖²_{L²(U)} ≤ K_U(η, η).re - K_V(η, η).re`. -/
theorem norm_bergmanKernelFun_sub_restrict_sq_le {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hsub : U ⊆ V) {η : ℂ × ℂ} (hηU : η ∈ U) :
    ‖bergmanKernelFun U hU η hηU -
      restrictBergman hsub (bergmanKernelFun V hV η (hsub hηU))‖ ^ 2 ≤
      (bergmanKernel U η η).re - (bergmanKernel V η η).re := by
  let kU := bergmanKernelFun U hU η hηU
  let kV := bergmanKernelFun V hV η (hsub hηU)
  have hinner : inner ℂ kU (restrictBergman hsub kV) = bergmanKernel V η η := by
    rw [inner_bergmanKernelFun hU hηU, bergmanRepFun_restrictBergman hU hsub kV hηU,
      bergmanKernel_eq hV (hsub hηU) (hsub hηU)]
  have hdiagU : (bergmanKernel U η η).re = ‖kU‖ ^ 2 := bergmanKernel_diag_re_eq_norm_sq hU hηU
  have hdiagV : (bergmanKernel V η η).re = ‖kV‖ ^ 2 :=
    bergmanKernel_diag_re_eq_norm_sq hV (hsub hηU)
  have hr_le : ‖restrictBergman hsub kV‖ ^ 2 ≤ ‖kV‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_restrictBergman_le hsub kV) 2
  rw [norm_sub_sq_inner_re, hinner, hdiagU, hdiagV]
  linarith

/-! ### Helper linking `Lp` norm squared and `lintegral` of `‖·‖ₑ ^ 2` -/

lemma lintegral_enorm_sq_eq_ofReal_norm_sq {Ω : Set (ℂ × ℂ)} {f : bergmanSubspace Ω}
    {g : ℂ × ℂ → ℂ} (hg : (f.1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] g) :
    ∫⁻ p in Ω, ‖g p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict Ω) :=
    (Lp.aestronglyMeasurable f.1).congr hg
  have heq : eLpNorm g 2 (volume.restrict Ω) = eLpNorm (f.1 : ℂ × ℂ → ℂ) 2 (volume.restrict Ω) :=
    eLpNorm_congr_ae hg.symm
  have hnorm : eLpNorm (f.1 : ℂ × ℂ → ℂ) 2 (volume.restrict Ω) = ENNReal.ofReal ‖f‖ := by
    change eLpNorm (f.1 : ℂ × ℂ → ℂ) 2 (volume.restrict Ω) = ENNReal.ofReal ‖f.1‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f.1)]
  have hel : eLpNorm g 2 (volume.restrict Ω) =
      (∫⁻ p in Ω, ‖g p‖ₑ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas, eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.toReal_ofNat, one_div]
  have hpow : (eLpNorm g 2 (volume.restrict Ω)) ^ (2 : ℝ) = ∫⁻ p in Ω, ‖g p‖ₑ ^ (2 : ℝ) := by
    rw [hel, ← ENNReal.rpow_mul]
    norm_num
  rw [← hpow, heq, hnorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg f) (by norm_num)]
  norm_cast

/-! ### Ramadanov's Theorem (sequential and continuous-parameter forms) -/

/-- **Ramadanov's theorem (sequential form)**: if `Ω_n` is a monotone increasing sequence of open
sets in `ℂ²` exhausting `Ω = ⋃ n, Ω_n`, then `K_{Ω_n}(ζ, η) → K_Ω(ζ, η)` for all `ζ, η ∈ Ω`. -/
theorem ramadanov_tendsto {Ωs : ℕ → Set (ℂ × ℂ)} {Ω : Set (ℂ × ℂ)}
    (hopen : ∀ n, IsOpen (Ωs n)) (hmono : Monotone Ωs) (hunion : (⋃ n, Ωs n) = Ω)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    Tendsto (fun n : ℕ ↦ bergmanKernel (Ωs n) ζ η) atTop (𝓝 (bergmanKernel Ω ζ η)) := by
  have hΩ : IsOpen Ω := by
    rw [← hunion]; exact isOpen_iUnion hopen
  have hsubΩ : ∀ n, Ωs n ⊆ Ω := fun n ↦ by
    rw [← hunion]; exact Set.subset_iUnion Ωs n
  obtain ⟨N₀, hηN₀⟩ : ∃ N₀ : ℕ, η ∈ Ωs N₀ := by
    rw [← hunion, Set.mem_iUnion] at hη; exact hη
  -- Shift indices by N₀ so η ∈ Ωs (N₀ + n) for every n
  let U : ℕ → Set (ℂ × ℂ) := fun n ↦ Ωs (N₀ + n)
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ hopen (N₀ + n)
  have hU_mono : Monotone U := fun m n hmn ↦ hmono (Nat.add_le_add_left hmn N₀)
  have hU_sub : ∀ n, U n ⊆ Ω := fun n ↦ hsubΩ (N₀ + n)
  have hU_union : (⋃ n, U n) = Ω := by
    ext p
    rw [← hunion, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩; exact ⟨N₀ + n, hp⟩
    · rintro ⟨n, hp⟩; exact ⟨n, hmono (Nat.le_add_left n N₀) hp⟩
  have hηU : ∀ n, η ∈ U n := fun n ↦ hmono (Nat.le_add_right N₀ n) hηN₀
  -- Diagonal values a n = (K_{U n}(η, η)).re are antitone and bounded below by K_Ω(η, η).re
  let a : ℕ → ℝ := fun n ↦ (bergmanKernel (U n) η η).re
  have ha_anti : Antitone a := fun m n hmn ↦
    bergmanKernel_diag_re_antitone (hU_open m) (hU_open n) (hU_mono hmn) (hηU m)
  have ha_ge : ∀ n, (bergmanKernel Ω η η).re ≤ a n := fun n ↦
    bergmanKernel_diag_re_antitone (hU_open n) hΩ (hU_sub n) (hηU n)
  have ha_bdd : BddBelow (Set.range a) := ⟨(bergmanKernel Ω η η).re, by rintro _ ⟨n, rfl⟩; exact ha_ge n⟩
  let L : ℝ := ⨅ n, a n
  have ha_tendsto : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciInf ha_anti ha_bdd
  have hKΩ_le_L : (bergmanKernel Ω η η).re ≤ L := le_ciInf ha_ge
  -- For each N, restricted kernels k_n|_{U N} form a Cauchy sequence in the complete space A²(U N)
  have hex_lim : ∀ N : ℕ, ∃ gN : bergmanSubspace (U N),
      Tendsto (fun n : ℕ ↦ restrictBergman (hU_mono (Nat.le_max_left N n))
        (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _))) atTop (𝓝 gN) := by
    intro N
    let u : ℕ → bergmanSubspace (U N) := fun n ↦
      restrictBergman (hU_mono (Nat.le_max_left N n))
        (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _))
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have ha_cauchy := ha_tendsto.cauchySeq
      rw [Metric.cauchySeq_iff] at ha_cauchy
      obtain ⟨M, hM⟩ := ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨max N M, fun m hm n hn ↦ ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      have hNm : N ≤ m := (le_max_left N M).trans hm
      have hNn : N ≤ n := (le_max_left N M).trans hn
      have hMm : M ≤ m := (le_max_right N M).trans hm
      have hMn : M ≤ n := (le_max_right N M).trans hn
      have hmax_m : max N m = m := max_eq_right hNm
      have hmax_n : max N n = n := max_eq_right hNn
      have hdist_sq : dist (u m) (u n) ^ 2 ≤ a m - a n := by
        rw [dist_eq_norm]
        have hstep1 : ‖u m - u n‖ ≤
            ‖bergmanKernelFun (U m) (hU_open m) η (hηU m) -
              restrictBergman (hU_mono hmn) (bergmanKernelFun (U n) (hU_open n) η (hηU n))‖ := by
          dsimp only [u]
          have h1 : restrictBergman (hU_mono (Nat.le_max_left N m))
              (bergmanKernelFun (U (max N m)) (hU_open _) η (hηU _)) =
              restrictBergman (hU_mono hNm) (bergmanKernelFun (U m) (hU_open m) η (hηU m)) :=
            restrictBergman_bergmanKernelFun_congr (congrArg U hmax_m) _ _ _ _ _ _
          have h2 : restrictBergman (hU_mono (Nat.le_max_left N n))
              (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _)) =
              restrictBergman ((hU_mono hNm).trans (hU_mono hmn))
                (bergmanKernelFun (U n) (hU_open n) η (hηU n)) :=
            restrictBergman_bergmanKernelFun_congr (congrArg U hmax_n) _ _ _ _ _ _
          rw [h1, h2]
          exact norm_restrictBergman_sub_le (hU_mono hNm) (hU_mono hmn) _ _
        calc ‖u m - u n‖ ^ 2
            ≤ ‖bergmanKernelFun (U m) (hU_open m) η (hηU m) -
                restrictBergman (hU_mono hmn) (bergmanKernelFun (U n) (hU_open n) η (hηU n))‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hstep1 2
          _ ≤ a m - a n := norm_bergmanKernelFun_sub_restrict_sq_le (hU_open m) (hU_open n) (hU_mono hmn) (hηU m)
      have ha_diff : a m - a n < ε ^ 2 := by
        have h1 := hM m hMm n hMn
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha_anti hmn))] at h1
        exact h1
      have hsq_lt : dist (u m) (u n) ^ 2 < ε ^ 2 := hdist_sq.trans_lt ha_diff
      nlinarith [dist_nonneg (x := u m) (y := u n)]
    let _ : CompleteSpace (bergmanSubspace (U N)) :=
      (bergmanSubspace_isClosed (hU_open N)).completeSpace_coe
    exact cauchySeq_tendsto_of_complete hcauchy
  choose gFam hgFam_tendsto using hex_lim
  -- Pointwise convergence on U N
  have hgFam_pt : ∀ (N : ℕ) {p : ℂ × ℂ} (hp : p ∈ U N),
      Tendsto (fun n : ℕ ↦ bergmanKernel (U n) p η) atTop (𝓝 (bergmanRepFun (gFam N) p)) := by
    intro N p hp
    have heval := ((bergmanEvalCLM (U N) (hU_open N) p hp).continuous.tendsto (gFam N)).comp
      (hgFam_tendsto N)
    refine heval.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hmax : max N n = n := max_eq_right hn
    simp only [Function.comp_apply, bergmanEvalCLM_apply]
    rw [bergmanRepFun_restrictBergman (hU_open N) _ _ hp]
    have hp_n : p ∈ U (max N n) := hU_mono (Nat.le_max_left N n) hp
    rw [← bergmanKernel_eq (hU_open (max N n)) hp_n (hηU (max N n))]
    simp [hmax]
  -- Glue gFam into a single function g : ℂ × ℂ → ℂ (0 outside Ω)
  let g : ℂ × ℂ → ℂ := fun p ↦
    open Classical in
    if hp : p ∈ Ω then
      bergmanRepFun (gFam (Classical.choose (Set.mem_iUnion.mp (hU_union.symm ▸ hp)))) p
    else 0
  have hg_eq_gFam : ∀ (N : ℕ) {p : ℂ × ℂ}, p ∈ U N → g p = bergmanRepFun (gFam N) p := by
    intro N p hp
    have hpΩ : p ∈ Ω := hU_sub N hp
    have h1 := hgFam_pt N hp
    let N' := Classical.choose (Set.mem_iUnion.mp (hU_union.symm ▸ hpΩ))
    have hpN' : p ∈ U N' := Classical.choose_spec (Set.mem_iUnion.mp (hU_union.symm ▸ hpΩ))
    have h2 := hgFam_pt N' hpN'
    have huniq : bergmanRepFun (gFam N') p = bergmanRepFun (gFam N) p := tendsto_nhds_unique h2 h1
    simpa [g, hpΩ] using huniq
  have hg_zero : ∀ {p : ℂ × ℂ}, p ∉ Ω → g p = 0 := by
    intro p hp; simp [g, hp]
  -- g is holomorphic on Ω
  have hg_diff : DifferentiableOn ℂ g Ω := by
    intro p hp
    obtain ⟨N, hpN⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hp)
    have hdN : DifferentiableAt ℂ (bergmanRepFun (gFam N)) p :=
      (bergmanRepFun_differentiableOn (gFam N)).differentiableAt ((hU_open N).mem_nhds hpN)
    have hEq : g =ᶠ[𝓝 p] bergmanRepFun (gFam N) := by
      filter_upwards [(hU_open N).mem_nhds hpN] with q hq
      exact hg_eq_gFam N hq
    exact (hdN.congr_of_eventuallyEq hEq).differentiableWithinAt
  -- g is globally measurable
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun W hW ↦ ?_
    have hsplit : g ⁻¹' W = (Ω ∩ g ⁻¹' W) ∪ (Ωᶜ ∩ g ⁻¹' W) := by
      ext p; by_cases hp : p ∈ Ω <;> simp [hp]
    rw [hsplit]
    refine MeasurableSet.union ?_ ?_
    · exact (hg_diff.continuousOn.isOpen_inter_preimage hΩ hW).measurableSet
    · by_cases h0 : (0 : ℂ) ∈ W
      · have hEqW : Ωᶜ ∩ g ⁻¹' W = Ωᶜ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
            and_iff_left_iff_imp]
          intro hp; rwa [hg_zero hp]
        rw [hEqW]; exact hΩ.measurableSet.compl
      · have hEqW : Ωᶜ ∩ g ⁻¹' W = ∅ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hp hmem; rw [hg_zero hp] at hmem; exact h0 hmem
        rw [hEqW]; exact MeasurableSet.empty
  -- Bound ‖gFam N‖² ≤ L for every N
  have hgFam_norm_sq : ∀ N : ℕ, ‖gFam N‖ ^ 2 ≤ L := by
    intro N
    have hnorm_tend : Tendsto (fun n : ℕ ↦
        ‖restrictBergman (hU_mono (Nat.le_max_left N n))
          (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _))‖ ^ 2)
        atTop (𝓝 (‖gFam N‖ ^ 2)) :=
      ((hgFam_tendsto N).norm).pow 2
    refine le_of_tendsto_of_tendsto hnorm_tend ha_tendsto ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hmax : max N n = n := max_eq_right hn
    have hle1 : ‖restrictBergman (hU_mono (Nat.le_max_left N n))
        (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _))‖ ≤
        ‖bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _)‖ :=
      norm_restrictBergman_le _ _
    have hle2 : ‖restrictBergman (hU_mono (Nat.le_max_left N n))
        (bergmanKernelFun (U (max N n)) (hU_open _) η (hηU _))‖ ^ 2 ≤
        a (max N n) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      rwa [← bergmanKernel_diag_re_eq_norm_sq (hU_open _) (hηU _)] at hsq
    simpa [hmax] using hle2
  -- Monotone convergence gives ∫⁻_Ω ‖g‖ₑ² ≤ ofReal L, hence g ∈ A²(Ω) with ‖g‖² ≤ L
  have hlint_le : ∫⁻ p in Ω, ‖g p‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal L := by
    have hUN_lint : ∀ N : ℕ, ∫⁻ p in U N, ‖g p‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal L := by
      intro N
      have hae : ((gFam N).1 : ℂ × ℂ → ℂ) =ᵐ[volume.restrict (U N)] g := by
        filter_upwards [bergmanRepFun_ae_eq (gFam N),
          ae_restrict_mem (hU_open N).measurableSet] with p hp hpU
        rw [hp, hg_eq_gFam N hpU]
      rw [lintegral_enorm_sq_eq_ofReal_norm_sq hae]
      exact ENNReal.ofReal_le_ofReal (hgFam_norm_sq N)
    rw [← MeasureTheory.lintegral_indicator hΩ.measurableSet]
    have hiSup_eq : (fun p : ℂ × ℂ ↦ Ω.indicator (fun q ↦ ‖g q‖ₑ ^ (2 : ℝ)) p) =
        fun p ↦ ⨆ N : ℕ, (U N).indicator (fun q ↦ ‖g q‖ₑ ^ (2 : ℝ)) p := by
      ext p
      by_cases hp : p ∈ Ω
      · rw [Set.indicator_of_mem hp]
        obtain ⟨N, hpN⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hp)
        apply le_antisymm
        · exact le_iSup_of_le N (by rw [Set.indicator_of_mem hpN])
        · refine iSup_le fun M ↦ ?_
          by_cases hpM : p ∈ U M
          · rw [Set.indicator_of_mem hpM]
          · rw [Set.indicator_of_notMem hpM]; exact bot_le
      · rw [Set.indicator_of_notMem hp]
        symm
        refine le_antisymm (iSup_le fun N ↦ ?_) bot_le
        have hpN : p ∉ U N := fun h ↦ hp (hU_sub N h)
        rw [Set.indicator_of_notMem hpN]
    rw [hiSup_eq, MeasureTheory.lintegral_iSup]
    · refine iSup_le fun N ↦ ?_
      rw [MeasureTheory.lintegral_indicator (hU_open N).measurableSet]
      exact hUN_lint N
    · intro N
      exact ((hg_meas.enorm).pow_const (2 : ℝ)).indicator (hU_open N).measurableSet
    · intro m n hmn p
      dsimp only
      by_cases hp : p ∈ U m
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hU_mono hmn hp)]
      · rw [Set.indicator_of_notMem hp]; exact bot_le
  have hL_nn : 0 ≤ L := by
    have h0 : 0 ≤ (bergmanKernel Ω η η).re := by
      rw [bergmanKernel_diag_re_eq_norm_sq hΩ hη]; positivity
    linarith
  have hMem_g : MemLp g 2 (volume.restrict Ω) := by
    rw [MemLp, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_enorm]
    simp only [ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ne_of_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top))
  let g_sub : bergmanSubspace Ω := toBergmanSubspace g hg_diff hMem_g
  have hg_sub_norm_sq : ‖g_sub‖ ^ 2 ≤ L := by
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq (f := g_sub) (g := g) hMem_g.coeFn_toLp
    rw [h1] at hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hL_nn).mp hlint_le
  -- Identify g_sub = bergmanKernelFun Ω hΩ η hη via the reproducing property
  have hg_eta : g η = (L : ℂ) := by
    have h1 : Tendsto (fun n : ℕ ↦ bergmanKernel (U n) η η) atTop (𝓝 (g η)) := by
      rw [hg_eq_gFam 0 (hηU 0)]
      exact hgFam_pt 0 (hηU 0)
    have h2 : Tendsto (fun n : ℕ ↦ bergmanKernel (U n) η η) atTop (𝓝 (L : ℂ)) := by
      have hEq : (fun n : ℕ ↦ bergmanKernel (U n) η η) = fun n : ℕ ↦ ((a n : ℝ) : ℂ) := by
        ext n
        apply Complex.ext
        · simp [a]
        · simp [bergmanKernel_diag_im]
      rw [hEq]
      exact (Complex.continuous_ofReal.tendsto L).comp ha_tendsto
    exact tendsto_nhds_unique h1 h2
  let kΩ := bergmanKernelFun Ω hΩ η hη
  have hinner_kΩ_g : inner ℂ kΩ g_sub = (L : ℂ) := by
    rw [inner_bergmanKernelFun hΩ hη g_sub, bergmanRepFun_toBergmanSubspace hΩ hg_diff hMem_g hη,
      hg_eta]
  have hdiff_zero : ‖g_sub - kΩ‖ = 0 := by
    have hsq : ‖g_sub - kΩ‖ ^ 2 ≤ 0 := by
      have hsymm : (inner ℂ g_sub kΩ).re = L := by
        rw [← inner_conj_symm, Complex.conj_re, hinner_kΩ_g, Complex.ofReal_re]
      rw [norm_sub_sq_inner_re, hsymm, ← bergmanKernel_diag_re_eq_norm_sq hΩ hη]
      linarith
    have hsq0 : ‖g_sub - kΩ‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hg_sub_eq : g_sub = kΩ := sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)
  have hg_zeta : g ζ = bergmanKernel Ω ζ η := by
    rw [← bergmanRepFun_toBergmanSubspace hΩ hg_diff hMem_g hζ]
    change bergmanRepFun g_sub ζ = bergmanKernel Ω ζ η
    rw [hg_sub_eq, bergmanKernel_eq hΩ hζ hη]
  -- Conclude K_{U n}(ζ, η) → K_Ω(ζ, η) and undo the N₀ index shift
  obtain ⟨Nζ, hζN⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hζ)
  have htend_U : Tendsto (fun n : ℕ ↦ bergmanKernel (U n) ζ η) atTop (𝓝 (bergmanKernel Ω ζ η)) := by
    rw [← hg_zeta, hg_eq_gFam Nζ hζN]
    exact hgFam_pt Nζ hζN
  rw [Metric.tendsto_atTop] at htend_U ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := htend_U ε hε
  refine ⟨N₀ + M, fun n hn ↦ ?_⟩
  have h1 := hM (n - N₀) (by omega)
  have hadd : N₀ + (n - N₀) = n := by omega
  simpa [U, hadd] using h1

/-- **Ramadanov's theorem (continuous antitone parameter `t → 0⁺`)**: if `t ↦ Ω_fam t` is an
antitone family of open subsets of `Ω` exhausting `Ω` as `t → 0⁺`, then
`K_{Ω_fam t}(ζ, η) → K_Ω(ζ, η)` along `𝓝[>] 0` for all `ζ, η ∈ Ω`. -/
theorem ramadanov_tendsto_nhdsWithin_zero {Ω_fam : ℝ → Set (ℂ × ℂ)} {Ω : Set (ℂ × ℂ)}
    (hopen : ∀ t > 0, IsOpen (Ω_fam t))
    (hanti : ∀ ⦃t' t : ℝ⦄, 0 < t' → t' ≤ t → Ω_fam t ⊆ Ω_fam t')
    (hsub : ∀ t > 0, Ω_fam t ⊆ Ω)
    (hevent : ∀ p ∈ Ω, ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t < t₀ → p ∈ Ω_fam t)
    {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    Tendsto (fun t : ℝ ↦ bergmanKernel (Ω_fam t) ζ η) (𝓝[>] 0) (𝓝 (bergmanKernel Ω ζ η)) := by
  by_contra hnot
  rw [Metric.tendsto_nhdsWithin_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hpick : ∀ δ : ℝ, 0 < δ →
      ∃ t : ℝ, 0 < t ∧ t < δ ∧ ε ≤ dist (bergmanKernel (Ω_fam t) ζ η) (bergmanKernel Ω ζ η) := by
    intro δ hδ
    obtain ⟨t, ht_pos, ht_dist, ht_bad⟩ := hbad δ hδ
    have ht_gt : 0 < t := ht_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_gt] at ht_dist
    exact ⟨t, ht_gt, ht_dist, ht_bad⟩
  -- Inductively extract a strictly decreasing sequence t_n → 0⁺ violating ε-closeness
  let step : {t : ℝ // 0 < t} → ℕ → {t : ℝ // 0 < t} := fun cur n ↦
    let δ := min cur.1 (1 / ((n : ℝ) + 2))
    have hδ : 0 < δ := lt_min cur.2 (by positivity)
    ⟨Classical.choose (hpick δ hδ), (Classical.choose_spec (hpick δ hδ)).1⟩
  let t0 : {t : ℝ // 0 < t} :=
    ⟨Classical.choose (hpick 1 zero_lt_one), (Classical.choose_spec (hpick 1 zero_lt_one)).1⟩
  let seq : ℕ → {t : ℝ // 0 < t} := fun n ↦ Nat.rec t0 (fun k cur ↦ step cur k) n
  have hseq_pos : ∀ n, 0 < (seq n).1 := fun n ↦ (seq n).2
  have hseq_bad : ∀ n, ε ≤ dist (bergmanKernel (Ω_fam (seq n).1) ζ η) (bergmanKernel Ω ζ η) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (hpick 1 zero_lt_one)).2.2
    | succ k =>
      let δ := min (seq k).1 (1 / ((k : ℝ) + 2))
      have hδ : 0 < δ := lt_min (seq k).2 (by positivity)
      exact (Classical.choose_spec (hpick δ hδ)).2.2
  have hseq_succ_lt : ∀ n, (seq (n + 1)).1 < min (seq n).1 (1 / ((n : ℝ) + 2)) := by
    intro n
    let δ := min (seq n).1 (1 / ((n : ℝ) + 2))
    have hδ : 0 < δ := lt_min (seq n).2 (by positivity)
    exact (Classical.choose_spec (hpick δ hδ)).2.1
  have hseq_anti : Antitone (fun n ↦ (seq n).1) :=
    antitone_nat_of_succ_le fun n ↦ (hseq_succ_lt n).le.trans (min_le_left _ _)
  have hseq_zero : Tendsto (fun n : ℕ ↦ (seq n).1) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (hseq_pos n).le) (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ?_ ?_
    · intro n
      cases n with
      | zero =>
        have h0 := (Classical.choose_spec (hpick 1 zero_lt_one)).2.1
        simpa [seq, t0] using h0.le
      | succ k =>
        have hk := (hseq_succ_lt k).le.trans (min_le_right _ _)
        convert hk using 1
        push_cast; ring
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hΩ_mono : Monotone (fun n ↦ Ω_fam (seq n).1) := fun m n hmn ↦
    hanti (hseq_pos n) (hseq_anti hmn)
  have hΩ_union : (⋃ n, Ω_fam (seq n).1) = Ω := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hp⟩; exact hsub (seq n).1 (hseq_pos n) hp
    · intro hp
      obtain ⟨t₀, ht₀, hmem⟩ := hevent p hp
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hseq_zero) t₀ ht₀
      have hlt : (seq N).1 < t₀ := by
        have hd := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos N)] at hd
        exact hd
      exact ⟨N, hmem (seq N).1 (hseq_pos N) hlt⟩
  have htend := ramadanov_tendsto (fun n ↦ hopen (seq n).1 (hseq_pos n)) hΩ_mono hΩ_union hζ hη
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  linarith [hN N le_rfl, hseq_bad N]

end TruthMines.LuQiKengBergmanZeros
