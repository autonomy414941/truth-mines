import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TruthMines.QuquartPPTSchmidtNumber.ExtremalBirankCanonicalForm

/-!
# Rank-Preserving Minimum-Trace Descent, Top-Eigenspace KCKL Witness Negativity, and Horner–Hankel Cholesky Canonical Form for Yang–Leung–Tang Question 3.9

Advances the `2 ⊗ 4` extremal-birank KCKL reduction of Yang–Leung–Tang Question 3.9
(`ExtremalBirankCanonicalForm.lean`) via three load-bearing structural theorems:

1. **Rank-Bounded Minimum-Trace PPT Descent (`inSchmidtCone_two_schurGraphDilate_of_rank_bounded_ppt_descent`)**:
   Because every `τ ∈ Kflat` in the minimum-trace descent set satisfies `(τ₀ - τ).PosSemidef` and
   `τ.PosSemidef`, kernel monotonicity `ker(τ₀) ⊆ ker(τ)` preserves `HasOperatorRankAtMost r τ`
   across the entire compact descent set. Combining this with the `64`-D extremal-birank segment
   splitting (`inSchmidtCone_two_schurGraphDilate_of_extremal_biranks`) unifies both master
   reductions without increasing operator rank above `5` (on biranks `(5, 5)`, `(5, 6)`) or `6`
   (on birank `(6, 5)`).

2. **Exact `4 × 4` KCKL Witness Block Matrix & Universal Top-Eigenspace Strict Negativity
   (`exists_kckl_witness_block_and_graph_neg`)**:
   For every KCKL canonical entangled `τ ∈ PPT(2, 4)` and every nonzero `Q₀ ≥ 0` with
   `Q₀ * partialTransposeB τ = 0`, the witness `partialTransposeB Q₀ = partialTransposeA (Q₀ᵀ)` has
   exact `2 × 2` Bob block decomposition `[[S, -B S], [-S Bᴴ, B S Bᴴ]]` where
   `S := bobBlock24 (Q₀ᵀ) 0 0` satisfies `S ≥ 0`, `S ≠ 0`, and `kcklDelta τ * S = 0`, and its
   restriction to the `4`-D canonical graph subspace `{(B x, x) | x ∈ ℂ⁴} ⊆ range(τ)` is strictly
   negative on at least one top eigenvector `u ∈ E_{μ_max}(S) ⊆ ker(kcklDelta τ)` for *arbitrary*
   rank `m ∈ {1, 2, 3}` of `S`.

3. **Universal KCKL Krylov Cyclicity & Horner–Hankel Cholesky Canonical Form
   (`kckl_krylov_cyclic_of_not_isSeparable`, `exists_hankel_cholesky_of_isPPT_rank_five`)**:
   For every entangled KCKL canonical `τ ∈ PPT(2, 4)`, `range(kcklLambda τ)` is cyclic under `B`.
   Consequently, every rank-`5` entangled `τ ∈ PPT(2, 4)` (covering `100%` of biranks `(5, 5)` and
   `(5, 6)`) is locally congruent under `GL_2(ℂ) × GL_4(ℂ)` to `hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ`
   with `K₅ ∈ GL_5(ℂ)`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Operator-rank monotonicity & rank-bounded minimum-trace PPT descent -/

/-- Reverse converse to `hasOperatorRankAtMost_of_posEigCount_le`: any PSD matrix `A` with
`HasOperatorRankAtMost r A` satisfies `posEigCount hA.isHermitian ≤ r`. -/
theorem posEigCount_le_of_hasOperatorRankAtMost {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {r : ℕ} (hr : HasOperatorRankAtMost r A) :
    posEigCount hA.isHermitian ≤ r := by
  classical
  rcases hr with ⟨u, v, huv⟩
  let φ : (Fin r → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun c => ∑ a : Fin r, c a • u a
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun z c => by simp [Finset.smul_sum, smul_smul] }
  have hrange_le : LinearMap.range A.mulVecLin ≤ LinearMap.range φ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun a => star (v a) ⬝ᵥ x, ?_⟩
    ext p
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, huv, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring
  have hfr_range : Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ r := by
    calc Module.finrank ℂ (LinearMap.range A.mulVecLin)
        ≤ Module.finrank ℂ (LinearMap.range φ) := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank ℂ (Fin r → ℂ) := LinearMap.finrank_range_le φ
      _ = r := by rw [Module.finrank_pi, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hfn : Module.finrank ℂ (α → ℂ) = Fintype.card α := Module.finrank_pi ℂ
  have hpe := finrank_ker_add_posEigCount hA
  omega

/-- PSD dominance `0 ≤ B ≤ A` preserves `HasOperatorRankAtMost r`. -/
theorem hasOperatorRankAtMost_of_posSemidef_sub {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsub : (A - B).PosSemidef) {r : ℕ} (hr : HasOperatorRankAtMost r A) :
    HasOperatorRankAtMost r B := by
  have hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have hAx : (star x ⬝ᵥ A.mulVec x).re = 0 := by simp [hx]
    have hsplit : (star x ⬝ᵥ A.mulVec x).re =
        (star x ⬝ᵥ (A - B).mulVec x).re + (star x ⬝ᵥ B.mulVec x).re := by
      have : A.mulVec x = (A - B).mulVec x + B.mulVec x := by
        rw [← Matrix.add_mulVec, sub_add_cancel]
      rw [this, dotProduct_add, Complex.add_re]
    have h1 : 0 ≤ (star x ⬝ᵥ (A - B).mulVec x).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 x)).1
    have h2 : 0 ≤ (star x ⬝ᵥ B.mulVec x).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 x)).1
    have hBx0 : (star x ⬝ᵥ B.mulVec x).re = 0 := by linarith
    exact posSemidef_mulVec_eq_zero_of_quad_zero hB hBx0
  have hfr := Submodule.finrank_mono hker
  have hpeA := finrank_ker_add_posEigCount hA
  have hpeB := finrank_ker_add_posEigCount hB
  have hleA := posEigCount_le_of_hasOperatorRankAtMost hA hr
  exact hasOperatorRankAtMost_of_posEigCount_le hB (by omega)

/-- Every `Q₀ ∈ PSD` with `ker(partialTransposeB τ) ≠ 0` forces `HasOperatorRankAtMost 7 (partialTransposeB τ)`. -/
theorem hasOperatorRankAtMost_seven_of_exists_ker_ne_zero
    {M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hM : M.PosSemidef)
    {v : Fin 2 × Fin 4 → ℂ} (hv_ne : v ≠ 0) (hv_ker : M.mulVec v = 0) :
    HasOperatorRankAtMost 7 M := by
  have hv_mem : v ∈ LinearMap.ker M.mulVecLin := hv_ker
  have hnt : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  have hfr_pos : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) := Module.finrank_pos
  have hpe := finrank_ker_add_posEigCount hM
  have hcard : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
  exact hasOperatorRankAtMost_of_posEigCount_le hM (by omega)

/-- **Rank-Bounded Minimum-Trace PPT Compactness Descent (`2 ⊗ 4`)**:
sharpens `inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent` by keeping
`HasOperatorRankAtMost r τ` invariant across the compact minimum-trace descent set `Kflat`
(via `0 ≤ τ ≤ τ₀`). -/
theorem inSchmidtCone_two_schurGraphDilate_of_rank_bounded_ppt_descent
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (r : ℕ)
    (hdesc : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → ¬ IsSeparable τ → HasOperatorRankAtMost r τ →
      ¬ HasOperatorRankAtMost 4 τ →
      ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ))
    {τ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT₀ : IsPPT τ₀)
    (hr₀ : HasOperatorRankAtMost r τ₀) :
    InSchmidtCone 2 (schurGraphDilate D τ₀) := by
  let Flat24 := (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℂ
  let Flat34 := (Fin 3 × Fin 4) × (Fin 3 × Fin 4) → ℂ
  let PSD24 : Set Flat24 := toFlat '' {P : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ | P.PosSemidef}
  let Cone34 : Set Flat34 := toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ}
  let ptMap : Flat24 → Flat24 := fun f => toFlat (partialTransposeB (ofFlat f))
  let dilMap : Flat24 → Flat34 := fun f => toFlat (schurGraphDilate D (τ₀ - ofFlat f))
  have hcont_pt : Continuous ptMap := by
    refine continuous_pi fun ⟨⟨i₁, b₁⟩, ⟨i₂, b₂⟩⟩ => ?_
    change Continuous (fun f : Flat24 => f ((i₁, b₂), (i₂, b₁)))
    exact continuous_apply _
  have hcont_dil : Continuous dilMap := by
    refine continuous_pi fun ⟨p₁, p₂⟩ => ?_
    let G := schurGraphMatrix D
    have hval : (fun f : Flat24 => dilMap f (p₁, p₂)) =
        fun f => ∑ q₂ : Fin 2 × Fin 4, ∑ q₁ : Fin 2 × Fin 4,
          G p₁ q₁ * (τ₀ q₁ q₂ - f (q₁, q₂)) * star (G p₂ q₂) := by
      ext f
      simp only [dilMap, toFlat, ofFlat, schurGraphDilate, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, Finset.sum_mul, G]
    rw [hval]
    refine continuous_finsetSum _ fun q₂ _ => continuous_finsetSum _ fun q₁ _ => ?_
    exact (continuous_const.mul (continuous_const.sub (continuous_apply (q₁, q₂)))).mul
      continuous_const
  let Kflat : Set Flat24 := PSD24 ∩ (ptMap ⁻¹' PSD24) ∩ (dilMap ⁻¹' Cone34)
  have hK_closed : IsClosed Kflat :=
    ((isClosed_posSemidefFlat.inter (isClosed_posSemidefFlat.preimage hcont_pt)).inter
      ((isClosed_inSchmidtConeFlat 2).preimage hcont_dil))
  have hmem_iff : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      toFlat τ ∈ Kflat ↔ IsPPT τ ∧ InSchmidtCone 2 (schurGraphDilate D (τ₀ - τ)) := by
    intro τ
    constructor
    · rintro ⟨⟨⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩, ⟨R, hR, h3⟩⟩
      have hτ1 : τ = P₁ := toFlat_injective h1.symm
      have hτ2 : partialTransposeB τ = P₂ := by
        have : toFlat (partialTransposeB τ) = toFlat P₂ := by simpa [ptMap] using h2.symm
        exact toFlat_injective this
      have hτ3 : schurGraphDilate D (τ₀ - τ) = R := by
        have : toFlat (schurGraphDilate D (τ₀ - τ)) = toFlat R := by simpa [dilMap] using h3.symm
        exact toFlat_injective this
      exact ⟨⟨hτ1 ▸ hP₁, hτ2 ▸ hP₂⟩, hτ3 ▸ hR⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨⟨τ, h1, rfl⟩, ⟨partialTransposeB τ, h2, ?_⟩⟩, ⟨_, h3, ?_⟩⟩
      · simp [ptMap]
      · simp [dilMap]
  let R₀ : ℝ := max 0 τ₀.trace.re
  have hK_sub_ball : Kflat ⊆ Metric.closedBall 0 R₀ := by
    intro f hf
    rw [← toFlat_ofFlat f] at hf ⊢
    obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff (ofFlat f)).mp hf
    have hdiff_psd : (τ₀ - ofFlat f).PosSemidef :=
      posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hτ_dil)
    have hdiff_tr : 0 ≤ (τ₀ - ofFlat f).trace.re := (Complex.nonneg_iff.mp hdiff_psd.trace_nonneg).1
    have htr_le : (ofFlat f).trace.re ≤ R₀ := by
      have hsub : (τ₀ - ofFlat f).trace.re = τ₀.trace.re - (ofFlat f).trace.re := by
        rw [Matrix.trace_sub, Complex.sub_re]
      have h1 : (ofFlat f).trace.re ≤ τ₀.trace.re := by linarith
      exact h1.trans (le_max_right 0 τ₀.trace.re)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_toFlat_le_trace_re_of_posSemidef hτ_ppt.1).trans htr_le
  have hK_comp : IsCompact Kflat := by
    rw [(Set.inter_eq_self_of_subset_left hK_sub_ball).symm]
    exact (isCompact_closedBall (0 : Flat24) R₀).inter_left hK_closed
  have hτ₀_mem : toFlat τ₀ ∈ Kflat := by
    rw [hmem_iff]
    refine ⟨hPPT₀, ?_⟩
    have h0 : schurGraphDilate D (τ₀ - τ₀) = 0 := by
      rw [sub_self]; unfold schurGraphDilate; simp
    rw [h0]; exact inSchmidtCone_zero 2
  let trFun : Flat24 → ℝ := fun f => (ofFlat f).trace.re
  have hcont_tr : Continuous trFun := by
    have hval : trFun = fun f : Flat24 => ∑ p : Fin 2 × Fin 4, (f (p, p)).re := by
      ext f; simp [trFun, ofFlat, Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hval]
    exact continuous_finsetSum _ fun p _ => Complex.continuous_re.comp (continuous_apply (p, p))
  obtain ⟨f_min, hf_min_mem, hf_min_le⟩ :=
    hK_comp.exists_isMinOn ⟨toFlat τ₀, hτ₀_mem⟩ hcont_tr.continuousOn
  let τ := ofFlat f_min
  have hτ_mem : toFlat τ ∈ Kflat := by simpa [τ] using hf_min_mem
  obtain ⟨hτ_ppt, hτ_dil⟩ := (hmem_iff τ).mp hτ_mem
  have hdiff_psd : (τ₀ - τ).PosSemidef :=
    posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hτ_dil)
  have hr_τ : HasOperatorRankAtMost r τ :=
    hasOperatorRankAtMost_of_posSemidef_sub hPPT₀.1 hτ_ppt.1 hdiff_psd hr₀
  by_cases hτ0 : τ = 0
  · rw [hτ0, sub_zero] at hτ_dil
    exact hτ_dil
  · exfalso
    have hpos_tr : ∀ {M : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
        M.PosSemidef → M ≠ 0 → 0 < M.trace.re := by
      intro M hM hne
      have hnn := Complex.nonneg_iff.mp hM.trace_nonneg
      refine lt_of_le_of_ne hnn.1 fun h0 => hne ?_
      have htr0 : M.trace = 0 := Complex.ext h0.symm hnn.2.symm
      obtain ⟨t, ψ, rfl⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
      have hsum0 : (∑ i : Fin t, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p)) = 0 := by
        have h1 : (∑ i : Fin t, pureProj (ψ i)).trace.re =
            ∑ i : Fin t, ∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p) := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pureProj_trace]; unfold dotProduct; rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => by
            rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have : (∑ i : Fin t, pureProj (ψ i)).trace.re = 0 := by rw [htr0, Complex.zero_re]
        linarith
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (∑ p : Fin 2 × Fin 4, Complex.normSq (ψ i p)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hψ0 : ψ i = 0 := funext fun p =>
        Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
          Complex.normSq_nonneg _).mp hi p (Finset.mem_univ p))
      rw [hψ0, pureProj_zero]
    have hkill_self : InSchmidtCone 2 (schurGraphDilate D τ) → False := by
      intro hτ_cone
      have h0_mem : toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) ∈ Kflat := by
        rw [hmem_iff]
        refine ⟨⟨Matrix.PosSemidef.zero, by rw [partialTransposeB_zero]; exact Matrix.PosSemidef.zero⟩, ?_⟩
        have hsplit : τ₀ - 0 = (τ₀ - τ) + τ := by simp
        rw [hsplit, schurGraphDilate_add]
        exact inSchmidtCone_add hτ_dil hτ_cone
      have hle : trFun (toFlat 0) ≥ trFun f_min := hf_min_le h0_mem
      have h0_tr : trFun (toFlat 0) = 0 := by
        change (ofFlat (toFlat (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ))).trace.re = 0
        rw [ofFlat_toFlat, Matrix.trace_zero, Complex.zero_re]
      have hτ_tr : 0 < trFun f_min := hpos_tr hτ_ppt.1 hτ0
      linarith
    by_cases hsep : IsSeparable τ
    · exact hkill_self (inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep)
    · by_cases hr4 : HasOperatorRankAtMost 4 τ
      · exact hkill_self (inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D
          hτ_ppt (Or.inl hr4))
      · by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
        · exact hkill_self (inSchmidtCone_two_schurGraphDilate_twoByFour_of_rank_or_ptRank_le_four D
            hτ_ppt (Or.inr hpt4))
        · obtain ⟨σ, hσ_ne, hσ_cone, hτσ_ppt⟩ := hdesc τ hτ_ppt hsep hr_τ hr4 hpt4
          have hσ_psd : σ.PosSemidef :=
            posSemidef_of_schurGraphDilate_posSemidef D (inSchmidtCone_posSemidef hσ_cone)
          have hσ_tr : 0 < σ.trace.re := hpos_tr hσ_psd hσ_ne
          have hτσ_mem : toFlat (τ - σ) ∈ Kflat := by
            rw [hmem_iff]
            refine ⟨hτσ_ppt, ?_⟩
            have hsplit : τ₀ - (τ - σ) = (τ₀ - τ) + σ := by abel
            rw [hsplit, schurGraphDilate_add]
            exact inSchmidtCone_add hτ_dil hσ_cone
          have hle : trFun (toFlat (τ - σ)) ≥ trFun f_min := hf_min_le hτσ_mem
          have hsub_tr : trFun (toFlat (τ - σ)) = trFun f_min - σ.trace.re := by
            change (τ - σ).trace.re = τ.trace.re - σ.trace.re
            rw [Matrix.trace_sub, Complex.sub_re]
          linarith

/-- **Unified Rank-`≤ 6` KCKL Kernel-PT Witness Reduction of Yang–Leung–Tang Question 3.9**:
combines `inSchmidtCone_two_schurGraphDilate_of_extremal_biranks`,
`inSchmidtCone_two_schurGraphDilate_of_rank_bounded_ppt_descent`, and
`exists_kckl_canonical_congruence`: every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is
decomposable and every `3 ⊗ 4` `IsPPT` operator lies in `InSchmidtCone 2` if `hkckl_wit` holds
exclusively on KCKL canonical entangled `2 ⊗ 4` `IsPPT` states of operator rank `5` or `6`
(`HasOperatorRankAtMost 6 τ`, `¬ HasOperatorRankAtMost 4 τ`) and PT-rank `5`, `6`, or `7`
(`HasOperatorRankAtMost 7 (partialTransposeB τ)`, `¬ HasOperatorRankAtMost 4 (partialTransposeB τ)`). -/
theorem qutritQuquartQuestion39_of_rank_five_or_six_kckl_ker_pt_witness_neg
    (hkckl_r5 : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      HasOperatorRankAtMost 5 τ → ¬ HasOperatorRankAtMost 4 τ →
      HasOperatorRankAtMost 7 (partialTransposeB τ) → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0)
    (hkckl_r6 : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      HasOperatorRankAtMost 6 τ → ¬ HasOperatorRankAtMost 5 τ →
      HasOperatorRankAtMost 7 (partialTransposeB τ) → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hdesc_r6 : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → HasOperatorRankAtMost 6 τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
    intro D τ hPPT hnot_sep hr6 hr4 hpt4
    obtain ⟨R, S, _, _, hRS, hSR, hP_c, hnot_sep_c, hcan_c, hrank_iff, hptrank_iff⟩ :=
      exists_kckl_canonical_congruence hPPT hnot_sep
    let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R τ
    let D_c : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun i => Sᴴ * D i * Rᴴ
    have hwit_c : ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ_c = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D_c).mulVec (τ_c.mulVec v)) ∧
          (star (τ_c.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ_c.mulVec v)).re < 0 := by
      intro Q₀ hQ_psd hQ_ne hQ_ker
      -- Extract a nonzero column `w_ker` of `Q₀` in `ker(partialTransposeB τ_c)` to establish `ptRank ≤ 7`.
      have hex_col : ∃ q : Fin 2 × Fin 4, Q₀.mulVec (Pi.single q 1) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hQ_ne; ext p q
        have h := congr_fun (hall q) p
        simpa [Matrix.mulVec_single] using h
      obtain ⟨q₀, hq₀_ne⟩ := hex_col
      have hq₀_ker : (partialTransposeB τ_c).mulVec (Q₀.mulVec (Pi.single q₀ 1)) = 0 := by
        rw [Matrix.mulVec_mulVec]
        have hcomm : partialTransposeB τ_c * Q₀ = 0 := by
          have h1 := congrArg Matrix.conjTranspose hQ_ker
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
            hP_c.2.isHermitian.eq, hQ_psd.isHermitian.eq] at h1
          exact h1
        rw [hcomm, Matrix.zero_mulVec]
      have hpt7_c : HasOperatorRankAtMost 7 (partialTransposeB τ_c) :=
        hasOperatorRankAtMost_seven_of_exists_ker_ne_zero hP_c.2 hq₀_ne hq₀_ker
      by_cases hr5_c : HasOperatorRankAtMost 5 τ_c
      · exact hkckl_r5 D_c τ_c hP_c hnot_sep_c hcan_c hr5_c
          (fun h => hr4 ((hrank_iff 4).mp h)) hpt7_c
          (fun h => hpt4 ((hptrank_iff 4).mp h)) Q₀ hQ_psd hQ_ne hQ_ker
      · exact hkckl_r6 D_c τ_c hP_c hnot_sep_c hcan_c ((hrank_iff 6).mpr hr6) hr5_c hpt7_c
          (fun h => hpt4 ((hptrank_iff 4).mp h)) Q₀ hQ_psd hQ_ne hQ_ker
    obtain ⟨σ_c, hσ_c_ne, hσ_c_cone, hsub_c_ppt⟩ :=
      exists_ppt_descent_of_forall_ker_pt_witness_neg D_c hP_c
        (fun h => hr4 ((hrank_iff 4).mp h)) hwit_c
    let σ := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S σ_c
    have hinv_σ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R σ = σ_c := by
      dsimp [σ, localCongruence]
      have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R *
          kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hRS, kroneckerMap_one]
      calc kroneckerMap 1 R * (kroneckerMap 1 S * σ_c * (kroneckerMap 1 S)ᴴ) * (kroneckerMap 1 R)ᴴ
          = (kroneckerMap 1 R * kroneckerMap 1 S) * σ_c * (kroneckerMap 1 R * kroneckerMap 1 S)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = σ_c := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hinv_τ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S τ_c = τ := by
      dsimp [τ_c, localCongruence]
      have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S *
          kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hSR, kroneckerMap_one]
      calc kroneckerMap 1 S * (kroneckerMap 1 R * τ * (kroneckerMap 1 R)ᴴ) * (kroneckerMap 1 S)ᴴ
          = (kroneckerMap 1 S * kroneckerMap 1 R) * τ * (kroneckerMap 1 S * kroneckerMap 1 R)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = τ := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    refine ⟨σ, fun h0 => hσ_c_ne (by rw [← hinv_σ, h0]; unfold localCongruence; simp),
      (inSchmidtCone_schurGraphDilate_localCongruence_right_iff D hSR hRS σ_c).mpr hσ_c_cone, ?_⟩
    have hsub_eq : τ - σ = localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S (τ_c - σ_c) := by
      rw [← hinv_τ]; dsimp [σ, localCongruence]; rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub_eq]
    exact isPPT_localCongruence 1 S hsub_c_ppt
  have hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D
    refine inSchmidtCone_two_schurGraphDilate_of_extremal_biranks D ?_
    intro τ₀ hPPT₀ _ _ _ hr6 _ _
    exact inSchmidtCone_two_schurGraphDilate_of_rank_bounded_ppt_descent D 6 (hdesc_r6 D) hPPT₀ hr6
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) ρ hP⟩

/-! ### Section 2: Invariant-subspace eigenvectors & exact `4 × 4` KCKL witness block negativity -/

/-- Every nontrivial finite-dimensional complex subspace `E ≤ (Fin n → ℂ)` invariant under
`B : Matrix (Fin n) (Fin n) ℂ` contains a nonzero eigenvector of `B`. -/
theorem exists_eigenvector_in_invariant_submodule {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (E : Submodule ℂ (Fin n → ℂ))
    (hne : ∃ v ∈ E, v ≠ 0) (hinv : ∀ x ∈ E, B.mulVec x ∈ E) :
    ∃ b₀ ∈ E, b₀ ≠ 0 ∧ ∃ μ : ℂ, B.mulVec b₀ = μ • b₀ := by
  classical
  obtain ⟨v₀, hv₀E, hv₀_ne⟩ := hne
  have : Nontrivial E := ⟨⟨⟨v₀, hv₀E⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank ℂ E := Module.finrank_pos
  let f : E →ₗ[ℂ] E :=
    { toFun := fun x => ⟨B.mulVec x.1, hinv x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul B c x.1) }
  let bE := Module.finBasis ℂ E
  let M : Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
    LinearMap.toMatrix bE bE f
  have hdeg : 0 < M.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hpos
  obtain ⟨μ, hroot⟩ :=
    IsAlgClosed.exists_root M.charpoly (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg))
  have hdet : (Matrix.scalar (Fin (Module.finrank ℂ E)) μ - M).det = 0 := by
    rw [← Matrix.eval_charpoly M μ]
    exact hroot
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMc : M.mulVec c = μ • c := by
    have h1 : (Matrix.scalar _ μ).mulVec c - M.mulVec c = 0 := by rwa [Matrix.sub_mulVec] at hc0
    have hsc : (Matrix.scalar _ μ).mulVec c = μ • c := by
      ext i; simp [Matrix.scalar, Matrix.mulVec_diagonal]
    rw [hsc] at h1
    exact (sub_eq_zero.mp h1).symm
  let xE : E := bE.repr.symm (Finsupp.equivFunOnFinite.symm c)
  have hxE_ne : (xE : Fin n → ℂ) ≠ 0 := by
    intro h0
    have hx0 : xE = 0 := Subtype.ext h0
    apply hc_ne
    have hrepr : bE.repr xE = 0 := by rw [hx0, map_zero]
    dsimp [xE] at hrepr
    rw [LinearEquiv.apply_symm_apply] at hrepr
    exact congrArg Finsupp.equivFunOnFinite hrepr
  have hfxE : f xE = μ • xE := by
    apply bE.repr.injective
    apply Finsupp.equivFunOnFinite.injective
    have hmul := LinearMap.toMatrix_mulVec_repr bE bE f xE
    have hrc : (fun i => bE.repr xE i) = c := by
      dsimp [xE]; rw [LinearEquiv.apply_symm_apply]; rfl
    change (fun i => bE.repr (f xE) i) = fun i => bE.repr (μ • xE) i
    have h1 : (fun i => bE.repr (f xE) i) = M.mulVec (fun i => bE.repr xE i) := by
      ext i; exact (congrFun hmul i).symm
    rw [h1, hrc, hMc]
    ext i
    simp [map_smul, hrc]
  exact ⟨xE.1, xE.2, hxE_ne, μ, congrArg Subtype.val hfxE⟩

/-- For any entangled KCKL canonical `τ ∈ PPT(2, 4)`, `ker(kcklDelta τ)` contains no nonzero
eigenvector of `B := bobBlock24 τ 0 1` (since any such eigenvector `b₀` produces the nonzero
product vector `star ![1, -μ] ⊗ star b₀ ∈ ker(partialTransposeB τ)`). -/
theorem not_exists_eigenvector_in_ker_kcklDelta
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) (h11 : bobBlock24 τ 1 1 = 1)
    {b₀ : Fin 4 → ℂ} (hb₀_ne : b₀ ≠ 0) (hΔ : (kcklDelta τ).mulVec b₀ = 0)
    (μ : ℂ) (hB : (bobBlock24 τ 0 1).mulVec b₀ = μ • b₀) : False := by
  let Φ : Fin 2 × Fin 4 → ℂ := fun p => if p.1 = 0 then b₀ p.2 else -((bobBlock24 τ 0 1).mulVec b₀) p.2
  have hΦ_ker : (partialTransposeA τ).mulVec Φ = 0 :=
    (kckl_ker_partialTransposeA_iff hPPT.1.isHermitian h11 Φ).mpr ⟨hΔ, rfl⟩
  have hΦ_prod : Φ = vecTensor (![1, -μ] : Fin 2 → ℂ) b₀ := by
    ext ⟨i, b⟩
    fin_cases i
    · simp [Φ, vecTensor_apply]
    · change -((bobBlock24 τ 0 1).mulVec b₀) b = (-μ) * b₀ b
      rw [hB]; simp
  have hptA_herm : (partialTransposeA τ).IsHermitian := by
    ext p q
    have h := congr_fun (congr_fun hPPT.1.isHermitian.eq (q.1, p.2)) (p.1, q.2)
    simpa [partialTransposeA, Matrix.conjTranspose_apply] using h
  have hptB_ker : (partialTransposeB τ).mulVec
      (vecTensor (star (![1, -μ] : Fin 2 → ℂ)) (star b₀)) = 0 := by
    have hconj : ∀ p, ((partialTransposeB τ).mulVec (star Φ)) p =
        star (((partialTransposeA τ).mulVec Φ) p) := by
      intro p
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have h := congr_fun (congr_fun hptA_herm.eq q) p
      simpa [partialTransposeA, partialTransposeB, Matrix.conjTranspose_apply] using h.symm
    have hstarΦ : star Φ = vecTensor (star (![1, -μ] : Fin 2 → ℂ)) (star b₀) := by
      rw [hΦ_prod]; ext p; simp [vecTensor_apply]
    rw [← hstarΦ]
    ext p
    rw [hconj p, hΦ_ker, Pi.zero_apply, star_zero]
  have hu_ne : star (![1, -μ] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h0 : (1 : ℂ) = 0 := by simpa using congr_fun h 0
    exact one_ne_zero h0
  exact hnot_sep (isSeparable_twoByFour_of_product_kernel hPPT hu_ne (star_ne_zero.mpr hb₀_ne)
    (Or.inr hptB_ker))

theorem partialTransposeB_eq_partialTransposeA_transpose {m n : Type*}
    (Q : Matrix (m × n) (m × n) ℂ) :
    partialTransposeB Q = partialTransposeA (Qᵀ) := by
  ext ⟨i, b⟩ ⟨j, c⟩; rfl

/-- **Exact `4 × 4` KCKL Witness Block Matrix & Universal Top-Eigenspace Strict Negativity**:
for any KCKL canonical entangled `τ ∈ PPT(2, 4)` (`IsPPT τ`, `¬ IsSeparable τ`,
`bobBlock24 τ 1 1 = 1`) and any nonzero `Q₀ ≥ 0` with `Q₀ * partialTransposeB τ = 0`,
`S := bobBlock24 (Q₀ᵀ) 0 0 ∈ M_4(ℂ)` satisfies:
1. `S.PosSemidef`, `S ≠ 0`, and `kcklDelta τ * S = 0`,
2. `partialTransposeB Q₀` has exact `2 × 2` Bob blocks `[[S, -B S], [-S Bᴴ, B S Bᴴ]]`, and
3. there exists a nonzero top eigenvector `u` of `S` (`u ∈ ker(kcklDelta τ)`) such that
   `(star (y u) ⬝ᵥ (partialTransposeB Q₀).mulVec (y u)).re < 0` on the `4`-D canonical graph vector
   `y u = τ.mulVec (vecTensor ![0, 1] u) ∈ range(τ)` — unconditionally for *arbitrary* rank
   `m ∈ {1, 2, 3}` of `S`. -/
theorem exists_kckl_witness_block_and_graph_neg
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) (h11 : bobBlock24 τ 1 1 = 1)
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hQ_psd : Q₀.PosSemidef) (hQ_ne : Q₀ ≠ 0) (hQ_ker : Q₀ * partialTransposeB τ = 0) :
    let B := bobBlock24 τ 0 1
    let S := bobBlock24 (Q₀ᵀ) 0 0
    let y : (Fin 4 → ℂ) → (Fin 2 × Fin 4 → ℂ) :=
      fun x => τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) x)
    S.PosSemidef ∧ S ≠ 0 ∧ kcklDelta τ * S = 0 ∧
    bobBlock24 (partialTransposeB Q₀) 0 0 = S ∧
    bobBlock24 (partialTransposeB Q₀) 0 1 = -(B * S) ∧
    bobBlock24 (partialTransposeB Q₀) 1 0 = -(S * Bᴴ) ∧
    bobBlock24 (partialTransposeB Q₀) 1 1 = B * S * Bᴴ ∧
    ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ (kcklDelta τ).mulVec u = 0 ∧
      (star (y u) ⬝ᵥ (partialTransposeB Q₀).mulVec (y u)).re < 0 := by
  classical
  intro B S y
  have hcan : IsKCKLCanonical τ := isKCKLCanonical_of_isPPT_bobBlock_one hPPT h11
  obtain ⟨t, ψ, hQ_sum⟩ := (posSemidef_iff_exists_sum_pureProj Q₀).mp hQ_psd
  -- Each `ψ i` lies in `ker(partialTransposeB τ)`, so `Φ i := star (ψ i)` lies in `ker(partialTransposeA τ)`.
  have hψ_ker : ∀ i : Fin t, (partialTransposeB τ).mulVec (ψ i) = 0 := by
    intro i
    have hpt_Q : partialTransposeB τ * Q₀ = 0 := by
      have h1 := congrArg Matrix.conjTranspose hQ_ker
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
        hPPT.2.isHermitian.eq, hQ_psd.isHermitian.eq] at h1
      exact h1
    let w := (partialTransposeB τ).mulVec (ψ i)
    have hQw0 : Q₀.mulVec w = 0 := by
      have : Q₀ * partialTransposeB τ = 0 := hQ_ker
      dsimp [w]
      rw [Matrix.mulVec_mulVec, this, Matrix.zero_mulVec]
    have hdot0 : (star w ⬝ᵥ Q₀.mulVec w).re = 0 := by simp [hQw0]
    have hsum_re : (star w ⬝ᵥ Q₀.mulVec w).re =
        ∑ j : Fin t, Complex.normSq (star (ψ j) ⬝ᵥ w) := by
      rw [hQ_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : star w ⬝ᵥ (pureProj (ψ j)).mulVec w =
          (star w ⬝ᵥ ψ j) * (star (ψ j) ⬝ᵥ w) := by
        simp only [pureProj, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have h2 : star w ⬝ᵥ ψ j = star (star (ψ j) ⬝ᵥ w) := by
        simp [dotProduct, mul_comm]
      rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum_re] at hdot0
    have hi0 : Complex.normSq (star (ψ i) ⬝ᵥ w) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp hdot0 i
        (Finset.mem_univ i)
    have hzw : star (ψ i) ⬝ᵥ w = 0 := Complex.normSq_eq_zero.mp hi0
    exact posSemidef_mulVec_eq_zero_of_quad_zero hPPT.2 (by rw [hzw]; rfl)
  let Φ : Fin t → Fin 2 × Fin 4 → ℂ := fun i => star (ψ i)
  let b : Fin t → Fin 4 → ℂ := fun i c => Φ i (0, c)
  have hptA_herm : (partialTransposeA τ).IsHermitian := by
    ext p q
    have h := congr_fun (congr_fun hPPT.1.isHermitian.eq (q.1, p.2)) (p.1, q.2)
    simpa [partialTransposeA, Matrix.conjTranspose_apply] using h
  have hΦ_ker : ∀ i : Fin t, (partialTransposeA τ).mulVec (Φ i) = 0 := by
    intro i
    ext p
    have hconj : ((partialTransposeA τ).mulVec (Φ i)) p =
        star (((partialTransposeB τ).mulVec (ψ i)) p) := by
      simp only [Φ, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have h := congr_fun (congr_fun hptA_herm.eq p) q
      simpa [partialTransposeA, partialTransposeB, Matrix.conjTranspose_apply] using h.symm
    rw [hconj, hψ_ker i, Pi.zero_apply, star_zero]
  have hb_ker : ∀ i : Fin t, (kcklDelta τ).mulVec (b i) = 0 :=
    fun i => ((kckl_ker_partialTransposeA_iff hPPT.1.isHermitian h11 (Φ i)).mp (hΦ_ker i)).1
  have hΦ_ten : ∀ i : Fin t, (fun c => Φ i (1, c)) = -(B.mulVec (b i)) :=
    fun i => ((kckl_ker_partialTransposeA_iff hPPT.1.isHermitian h11 (Φ i)).mp (hΦ_ker i)).2
  have hQT_sum : Q₀ᵀ = ∑ i : Fin t, pureProj (Φ i) := by
    ext p q
    rw [Matrix.transpose_apply, hQ_sum, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pureProj, Φ, mul_comm]
  have hS_sum : S = ∑ i : Fin t, pureProj (b i) := by
    ext c d
    change (Q₀ᵀ) (0, c) (0, d) = (∑ i : Fin t, pureProj (b i)) c d
    rw [hQT_sum, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => rfl
  have hS_psd : S.PosSemidef := by
    rw [hS_sum]; exact posSemidef_sum_pureProj Finset.univ b
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hQ_ne
    have htr0 : S.trace.re = 0 := by rw [hS0, Matrix.trace_zero, Complex.zero_re]
    have hsum0 : (∑ i : Fin t, ∑ c : Fin 4, Complex.normSq (b i c)) = 0 := by
      have h1 : S.trace.re = ∑ i : Fin t, ∑ c : Fin 4, Complex.normSq (b i c) := by
        rw [hS_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pureProj_trace]; unfold dotProduct; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => by
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      linarith
    have hb0 : ∀ i : Fin t, b i = 0 := fun i => funext fun c =>
      Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
        Complex.normSq_nonneg _).mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          Finset.sum_nonneg fun d _ => Complex.normSq_nonneg _).mp hsum0 i (Finset.mem_univ i))
        c (Finset.mem_univ c))
    have hΦ0 : ∀ i : Fin t, Φ i = 0 := fun i => by
      ext ⟨a, c⟩
      fin_cases a
      · exact congr_fun (hb0 i) c
      · have h1 := congr_fun (hΦ_ten i) c
        change Φ i (1, c) = 0
        rw [h1, hb0 i, Matrix.mulVec_zero, Pi.neg_apply, Pi.zero_apply, neg_zero]
    have hQT0 : Q₀ᵀ = 0 := by
      rw [hQT_sum]; refine Finset.sum_eq_zero fun i _ => by rw [hΦ0 i, pureProj_zero]
    rw [← Matrix.transpose_transpose Q₀, hQT0, Matrix.transpose_zero]
  have hΔS : kcklDelta τ * S = 0 := by
    ext c d
    rw [hS_sum, Matrix.mul_sum, Matrix.sum_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (kcklDelta τ * pureProj (b i)) c d = ((kcklDelta τ).mulVec (b i)) c * star (b i d) := by
      simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hb_ker i, Pi.zero_apply, zero_mul]
  -- Exact `2 × 2` Bob block identities for `partialTransposeB Q₀ = partialTransposeA (Q₀ᵀ)`:
  have hblk00 : bobBlock24 (partialTransposeB Q₀) 0 0 = S := by
    rw [partialTransposeB_eq_partialTransposeA_transpose]; rfl
  have hblk01 : bobBlock24 (partialTransposeB Q₀) 0 1 = -(B * S) := by
    rw [partialTransposeB_eq_partialTransposeA_transpose]
    ext c d
    change (Q₀ᵀ) (1, c) (0, d) = (-(B * S)) c d
    rw [hQT_sum, hS_sum, Matrix.mul_sum, Matrix.neg_apply, Matrix.sum_apply, Matrix.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congr_fun (hΦ_ten i) c
    change Φ i (1, c) * star (b i d) = -((B * pureProj (b i)) c d)
    rw [h1]
    simp only [Pi.neg_apply, neg_mul, Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hblk10 : bobBlock24 (partialTransposeB Q₀) 1 0 = -(S * Bᴴ) := by
    rw [partialTransposeB_eq_partialTransposeA_transpose]
    ext c d
    change (Q₀ᵀ) (0, c) (1, d) = (-(S * Bᴴ)) c d
    rw [hQT_sum, hS_sum, Matrix.sum_mul, Matrix.neg_apply, Matrix.sum_apply, Matrix.sum_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congr_fun (hΦ_ten i) d
    change b i c * star (Φ i (1, d)) = -((pureProj (b i) * Bᴴ) c d)
    rw [h1]
    simp only [Pi.neg_apply, star_neg, mul_neg, Matrix.mul_apply, pureProj, Matrix.mulVec,
      dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum, star_mul']
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hblk11 : bobBlock24 (partialTransposeB Q₀) 1 1 = B * S * Bᴴ := by
    rw [partialTransposeB_eq_partialTransposeA_transpose]
    ext c d
    change (Q₀ᵀ) (1, c) (1, d) = (B * S * Bᴴ) c d
    rw [hQT_sum, hS_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := congr_fun (hΦ_ten i) c
    have h2 := congr_fun (hΦ_ten i) d
    change Φ i (1, c) * star (Φ i (1, d)) = (B * pureProj (b i) * Bᴴ) c d
    rw [h1, h2]
    simp only [Pi.neg_apply, star_neg, neg_mul, mul_neg, Matrix.mul_apply, pureProj,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  refine ⟨hS_psd, hS_ne, hΔS, hblk00, hblk01, hblk10, hblk11, ?_⟩
  -- Top-eigenspace analysis on `E_max := ker (S - μ_max • 1)`:
  let U_S : Matrix (Fin 4) (Fin 4) ℂ := (hS_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e : Fin 4 → ℝ := hS_psd.isHermitian.eigenvalues
  have he_nn : ∀ i, 0 ≤ e i := hS_psd.eigenvalues_nonneg
  have hUUh : U_S * U_Sᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_psd.isHermitian.eigenvectorUnitary.2
  have hUhU : U_Sᴴ * U_S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_psd.isHermitian.eigenvectorUnitary.2
  have hspec_S : S = U_S * Matrix.diagonal (RCLike.ofReal ∘ e) * U_Sᴴ := by
    have h := hS_psd.isHermitian.spectral_theorem
    simpa [U_S, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ e Finset.univ_nonempty
  let μ_max : ℝ := e i_max
  have hμ_le : ∀ i : Fin 4, e i ≤ μ_max := fun i => hi_max i (Finset.mem_univ i)
  have hμ_pos : 0 < μ_max := by
    refine lt_of_le_of_ne (he_nn i_max) fun h0 => hS_ne ?_
    have hall0 : ∀ i : Fin 4, e i = 0 := fun i =>
      le_antisymm ((hμ_le i).trans h0.symm.le) (he_nn i)
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ e) = (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j; simp [Matrix.diagonal, hall0]
    rw [hspec_S, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  let M_diff : Matrix (Fin 4) (Fin 4) ℂ := (μ_max : ℂ) • 1 - S
  have hM_diff_psd : M_diff.PosSemidef := by
    have h1 : M_diff = U_S * Matrix.diagonal (fun i => ((μ_max - e i : ℝ) : ℂ)) * U_Sᴴ := by
      dsimp [M_diff]
      calc (μ_max : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - S
          = (μ_max : ℂ) • (U_S * U_Sᴴ) - U_S * Matrix.diagonal (RCLike.ofReal ∘ e) * U_Sᴴ := by
              rw [hUUh, ← hspec_S]
        _ = U_S * ((μ_max : ℂ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ e)) * U_Sᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = U_S * Matrix.diagonal (fun i => ((μ_max - e i : ℝ) : ℂ)) * U_Sᴴ := by
              congr 2; ext i j
              by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    rw [h1]
    have hdiag_psd : (Matrix.diagonal (fun i : Fin 4 => ((μ_max - e i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hμ_le i), by simp⟩
    exact hdiag_psd.mul_mul_conjTranspose_same U_S
  let E_max : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker M_diff.mulVecLin
  have hE_iff : ∀ u : Fin 4 → ℂ, u ∈ E_max ↔ S.mulVec u = (μ_max : ℂ) • u := by
    intro u
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    dsimp [M_diff]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact eq_comm
  have hE_ne : ∃ v ∈ E_max, v ≠ 0 := by
    let v := U_S.mulVec (Pi.single i_max 1)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 : (U_Sᴴ * U_S).mulVec (Pi.single i_max (1 : ℂ)) = 0 := by
        rw [← Matrix.mulVec_mulVec]; dsimp [v] at h0; rw [h0, Matrix.mulVec_zero]
      rw [hUhU, Matrix.one_mulVec] at h1
      have h10 : (1 : ℂ) = 0 := by simpa using congr_fun h1 i_max
      exact one_ne_zero h10
    have hv_S : S.mulVec v = (μ_max : ℂ) • v := by
      have hSU : S * U_S = U_S * Matrix.diagonal (RCLike.ofReal ∘ e) := by
        rw [hspec_S, Matrix.mul_assoc, hUhU, Matrix.mul_one]
      dsimp [v]
      rw [Matrix.mulVec_mulVec, hSU, ← Matrix.mulVec_mulVec]
      have hds : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec (Pi.single i_max (1 : ℂ)) =
          (μ_max : ℂ) • Pi.single i_max (1 : ℂ) := by
        ext j; rw [Matrix.mulVec_diagonal]
        by_cases hj : j = i_max <;> simp [hj, μ_max]
      rw [hds, Matrix.mulVec_smul]
      rfl
    exact ⟨v, (hE_iff v).mpr hv_S, hv_ne⟩
  have hE_kerΔ : ∀ u ∈ E_max, (kcklDelta τ).mulVec u = 0 := by
    intro u hu
    have hSu := (hE_iff u).mp hu
    have h1 : (kcklDelta τ).mulVec (S.mulVec u) = 0 := by
      rw [Matrix.mulVec_mulVec, hΔS, Matrix.zero_mulVec]
    rw [hSu, Matrix.mulVec_smul] at h1
    have hμ_ne : (μ_max : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hμ_pos)
    exact (smul_eq_zero.mp h1).resolve_left hμ_ne
  -- Quadratic identity on `y u = (B u, u)` for `u ∈ E_max`:
  have hadj_dot : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ),
      star u ⬝ᵥ (Mᴴ.mulVec v) = star (M.mulVec u) ⬝ᵥ v := by
    intro M u v
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hquad_E : ∀ u ∈ E_max,
      (star (y u) ⬝ᵥ (partialTransposeB Q₀).mulVec (y u)).re =
        -(star (B.mulVec u) ⬝ᵥ M_diff.mulVec (B.mulVec u)).re -
          (star (Bᴴ.mulVec u) ⬝ᵥ M_diff.mulVec (Bᴴ.mulVec u)).re -
          μ_max * (star u ⬝ᵥ (kcklLambda τ).mulVec u).re := by
    intro u hu
    have hSu : S.mulVec u = (μ_max : ℂ) • u := (hE_iff u).mp hu
    have hΔu : (kcklDelta τ).mulVec u = 0 := hE_kerΔ u hu
    have hyu : y u = fun p => if p.1 = 0 then (B.mulVec u) p.2 else u p.2 :=
      kckl_mulVec_ketOne h11 u
    let W := partialTransposeB Q₀
    have hW_split : star (y u) ⬝ᵥ W.mulVec (y u) =
        star (B.mulVec u) ⬝ᵥ (bobBlock24 W 0 0).mulVec (B.mulVec u) +
          star (B.mulVec u) ⬝ᵥ (bobBlock24 W 0 1).mulVec u +
          (star u ⬝ᵥ (bobBlock24 W 1 0).mulVec (B.mulVec u) +
            star u ⬝ᵥ (bobBlock24 W 1 1).mulVec u) := by
      rw [hyu]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), Pi.star_apply, bobBlock24,
        mul_add, Finset.sum_add_distrib]
      ring
    dsimp only [W] at hW_split
    rw [hblk00, hblk01, hblk10, hblk11] at hW_split
    have ht01 : star (B.mulVec u) ⬝ᵥ (-(B * S)).mulVec u =
        -((μ_max : ℂ) * (star (B.mulVec u) ⬝ᵥ B.mulVec u)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, hSu, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul]
    have ht10 : star u ⬝ᵥ (-(S * Bᴴ)).mulVec (B.mulVec u) =
        -((μ_max : ℂ) * (star (B.mulVec u) ⬝ᵥ B.mulVec u)) := by
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]
      have hS_herm : Sᴴ = S := hS_psd.isHermitian.eq
      rw [← hS_herm, hadj_dot S u, hSu, star_smul, smul_dotProduct, hadj_dot B u,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    have ht11 : star u ⬝ᵥ (B * S * Bᴴ).mulVec u =
        star (Bᴴ.mulVec u) ⬝ᵥ S.mulVec (Bᴴ.mulVec u) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      have h1 := hadj_dot Bᴴ u ((S * Bᴴ).mulVec u)
      rw [Matrix.conjTranspose_conjTranspose] at h1
      rw [h1, ← Matrix.mulVec_mulVec]
    have hre_split := congrArg Complex.re hW_split
    rw [ht01, ht10, ht11] at hre_split
    -- Express `S` via `(μ_max : ℂ) • 1 - M_diff` and use `⟨u, Δ u⟩ = 0`:
    have hS_sub : ∀ z : Fin 4 → ℂ,
        (star z ⬝ᵥ S.mulVec z).re =
          μ_max * (star z ⬝ᵥ z).re - (star z ⬝ᵥ M_diff.mulVec z).re := by
      intro z
      have h1 : S.mulVec z = (μ_max : ℂ) • z - M_diff.mulVec z := by
        dsimp [M_diff]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_sub_cancel]
      rw [h1, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hΔ_dot : (star (Bᴴ.mulVec u) ⬝ᵥ Bᴴ.mulVec u).re -
        (star (B.mulVec u) ⬝ᵥ B.mulVec u).re + (star u ⬝ᵥ (kcklLambda τ).mulVec u).re = 0 := by
      have h0 : (star u ⬝ᵥ (kcklDelta τ).mulVec u).re = 0 := by rw [hΔu, dotProduct_zero, Complex.zero_re]
      rw [kcklDelta_eq_commutator_add_lambda, Matrix.add_mulVec, Matrix.sub_mulVec,
        dotProduct_add, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h0
      have hBBh : star u ⬝ᵥ B.mulVec (Bᴴ.mulVec u) = star (Bᴴ.mulVec u) ⬝ᵥ Bᴴ.mulVec u := by
        simpa using hadj_dot Bᴴ u (Bᴴ.mulVec u)
      have hBhB : star u ⬝ᵥ Bᴴ.mulVec (B.mulVec u) = star (B.mulVec u) ⬝ᵥ B.mulVec u :=
        hadj_dot B u (B.mulVec u)
      rw [hBBh, hBhB, Complex.add_re, Complex.sub_re] at h0
      exact h0
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre_split
    rw [hre_split, hS_sub (B.mulVec u), hS_sub (Bᴴ.mulVec u)]
    nlinarith
  -- If no `u ∈ E_max` gives strict negativity, then `B` leaves `E_max` invariant, yielding an
  -- eigenvector in `E_max ⊆ ker(kcklDelta τ)` and contradicting `not_exists_eigenvector_in_ker_kcklDelta`!
  by_contra hnone
  push Not at hnone
  have hinv_B : ∀ u ∈ E_max, B.mulVec u ∈ E_max := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; rw [Matrix.mulVec_zero]; exact E_max.zero_mem
    · have hge0 : 0 ≤ (star (y u) ⬝ᵥ (partialTransposeB Q₀).mulVec (y u)).re :=
        hnone u hu0 (hE_kerΔ u hu)
      rw [hquad_E u hu] at hge0
      have hm1 : 0 ≤ (star (B.mulVec u) ⬝ᵥ M_diff.mulVec (B.mulVec u)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_diff_psd).2 (B.mulVec u))).1
      have hm2 : 0 ≤ (star (Bᴴ.mulVec u) ⬝ᵥ M_diff.mulVec (Bᴴ.mulVec u)).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_diff_psd).2 (Bᴴ.mulVec u))).1
      have hm3 : 0 ≤ (star u ⬝ᵥ (kcklLambda τ).mulVec u).re :=
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hcan.2.1).2 u)).1
      have hm1_zero : (star (B.mulVec u) ⬝ᵥ M_diff.mulVec (B.mulVec u)).re = 0 := by nlinarith
      exact posSemidef_mulVec_eq_zero_of_quad_zero hM_diff_psd hm1_zero
  obtain ⟨b₀, hb₀E, hb₀_ne, μ, hBb₀⟩ := exists_eigenvector_in_invariant_submodule B E_max hE_ne hinv_B
  exact not_exists_eigenvector_in_ker_kcklDelta hPPT hnot_sep h11 hb₀_ne (hE_kerΔ b₀ hb₀E) μ hBb₀

/-! ### Section 3: Universal KCKL Krylov cyclicity & Horner–Hankel Cholesky canonical form -/

private theorem matrix_pow_dim_eq_neg_sum_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M ^ n = -∑ i ∈ Finset.range n, M.charpoly.coeff i • M ^ i := by
  let pM : Polynomial ℂ := M.charpoly
  have hdeg : pM.natDegree = n := by
    dsimp [pM]; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have htop : pM.coeff n = 1 := by
    rw [← hdeg]; exact (Matrix.charpoly_monic M).leadingCoeff
  have hCH : Polynomial.aeval M pM = 0 := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, htop, one_smul] at hCH
  exact eq_neg_of_add_eq_zero_right hCH

/-- Fast `whnf`-free Cayley–Hamilton identity for `4 × 4` complex matrices. -/
theorem matrix_pow_four_eq_neg_charpoly (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M ^ 4 = -(M.charpoly.coeff 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      M.charpoly.coeff 1 • M + M.charpoly.coeff 2 • M ^ 2 + M.charpoly.coeff 3 • M ^ 3) := by
  have h := matrix_pow_dim_eq_neg_sum_charpoly M
  generalize M.charpoly.coeff = c at h ⊢
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp only [Matrix.neg_apply, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, pow_one, Matrix.add_apply] at hij ⊢
  exact hij

theorem charpoly_coeff_zero_eq_zero_of_det_eq_zero
    {M : Matrix (Fin 4) (Fin 4) ℂ} (hdet : M.det = 0) :
    M.charpoly.coeff 0 = 0 := by
  have h1 : M.charpoly.eval 0 = (Matrix.scalar (Fin 4) (0 : ℂ) - M).det :=
    Matrix.eval_charpoly M 0
  rw [← Polynomial.coeff_zero_eq_eval_zero] at h1
  have hsc : Matrix.scalar (Fin 4) (0 : ℂ) - M = (-1 : ℂ) • M := by
    ext i j; by_cases h : i = j <;> simp [h, Matrix.scalar]
  rw [h1, hsc, Matrix.det_smul, Fintype.card_fin, hdet, mul_zero]

private theorem exists_orthog_proj_onto_ker
    (G_K : Matrix (Fin 4) (Fin 4) ℂ) (hG_psd : G_K.PosSemidef) :
    ∃ PE : Matrix (Fin 4) (Fin 4) ℂ,
      PE.IsHermitian ∧ PE * PE = PE ∧
      (∀ x : Fin 4 → ℂ, G_K.mulVec x = 0 → PE.mulVec x = x) ∧
      (∀ x : Fin 4 → ℂ, G_K.mulVec (PE.mulVec x) = 0) := by
  let U_G : Matrix (Fin 4) (Fin 4) ℂ := (hG_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_G : Fin 4 → ℝ := hG_psd.isHermitian.eigenvalues
  have hUUh : U_G * U_Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG_psd.isHermitian.eigenvectorUnitary.2
  have hUhU : U_Gᴴ * U_G = 1 := Matrix.mem_unitaryGroup_iff'.mp hG_psd.isHermitian.eigenvectorUnitary.2
  have hspec_G : G_K = U_G * Matrix.diagonal (RCLike.ofReal ∘ e_G) * U_Gᴴ := by
    have h := hG_psd.isHermitian.spectral_theorem
    simpa [U_G, e_G, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let dE : Fin 4 → ℂ := fun i => if e_G i = 0 then 1 else 0
  let P_E : Matrix (Fin 4) (Fin 4) ℂ := U_G * Matrix.diagonal dE * U_Gᴴ
  have hPE_h : P_E.IsHermitian := by
    change (U_G * Matrix.diagonal dE * U_Gᴴ)ᴴ = U_G * Matrix.diagonal dE * U_Gᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, Pi.star_apply, dE]
    split_ifs <;> simp
  have hPE_id : P_E * P_E = P_E := by
    dsimp [P_E]
    calc U_G * Matrix.diagonal dE * U_Gᴴ * (U_G * Matrix.diagonal dE * U_Gᴴ)
        = U_G * Matrix.diagonal dE * (U_Gᴴ * U_G) * Matrix.diagonal dE * U_Gᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U_G * (Matrix.diagonal dE * Matrix.diagonal dE) * U_Gᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U_G * Matrix.diagonal dE * U_Gᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; dsimp [dE]; split_ifs <;> ring
  have hG_PE : G_K * P_E = 0 := by
    dsimp [P_E]
    calc G_K * (U_G * Matrix.diagonal dE * U_Gᴴ)
        = (U_G * Matrix.diagonal (RCLike.ofReal ∘ e_G) * U_Gᴴ) *
            (U_G * Matrix.diagonal dE * U_Gᴴ) := by rw [← hspec_G]
      _ = U_G * Matrix.diagonal (RCLike.ofReal ∘ e_G) * (U_Gᴴ * U_G) *
            Matrix.diagonal dE * U_Gᴴ := by simp only [Matrix.mul_assoc]
      _ = U_G * (Matrix.diagonal (RCLike.ofReal ∘ e_G) * Matrix.diagonal dE) * U_Gᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            have h0 : Matrix.diagonal (RCLike.ofReal ∘ e_G) * Matrix.diagonal dE = 0 := by
              rw [Matrix.diagonal_mul_diagonal]
              ext i j; simp only [Matrix.diagonal_apply, Function.comp_apply,
                RCLike.ofReal_eq_complex_ofReal, dE, Matrix.zero_apply]
              split_ifs with h1 h2 <;> simp_all
            rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hPE_fx : ∀ x : Fin 4 → ℂ, G_K.mulVec x = 0 → P_E.mulVec x = x := by
    intro x hx
    have hUGx : Matrix.diagonal (RCLike.ofReal ∘ e_G) *ᵥ (U_Gᴴ *ᵥ x) = 0 := by
      have h1 : (U_Gᴴ * G_K).mulVec x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have h2 : U_Gᴴ * G_K = Matrix.diagonal (RCLike.ofReal ∘ e_G) * U_Gᴴ := by
        rw [hspec_G, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1; exact h1
    have hd_fix : Matrix.diagonal dE *ᵥ (U_Gᴴ *ᵥ x) = U_Gᴴ *ᵥ x := by
      ext i
      rw [Matrix.mulVec_diagonal]
      dsimp [dE]
      split_ifs with he0
      · ring
      · have hi := congr_fun hUGx i
        rw [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hi
        have hne_c : (e_G i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he0
        have h0 : (U_Gᴴ *ᵥ x) i = 0 := (mul_eq_zero.mp hi).resolve_left hne_c
        rw [h0, zero_mul]
    dsimp [P_E]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd_fix,
      Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
  exact ⟨P_E, hPE_h, hPE_id, hPE_fx,
    fun x => by rw [Matrix.mulVec_mulVec, hG_PE, Matrix.zero_mulVec]⟩

private theorem matrix_eq_of_forall_mulVec
    {X Y : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ v : Fin 4 → ℂ, X *ᵥ v = Y *ᵥ v) :
    X = Y := by
  ext i j
  have hij := congr_fun (h (Pi.single j (1 : ℂ))) i
  have hm : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ), (M *ᵥ Pi.single j (1 : ℂ)) i = M i j := fun M => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  rwa [hm X, hm Y] at hij

private theorem proj_commutator_identity
    (PE B Λ Δ : Matrix (Fin 4) (Fin 4) ℂ)
    (hPE_h : PE.IsHermitian) (hPE_id : PE * PE = PE)
    (hΔ : Δ = B * Bᴴ - Bᴴ * B + Λ)
    (hΛ_PE : Λ * PE = 0)
    (hBh_PE : PE * Bᴴ * PE = Bᴴ * PE)
    (hPE_B : PE * B * PE = PE * B) :
    PE * Δ * PE + ((1 - PE) * B * PE)ᴴ * ((1 - PE) * B * PE) =
      (PE * B * PE) * (PE * Bᴴ * PE) - (PE * Bᴴ * PE) * (PE * B * PE) := by
  have h1mPE_h : (1 - PE)ᴴ = 1 - PE := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPE_h.eq]
  have h1mPE_id : (1 - PE) * (1 - PE) = 1 - PE := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPE_id]
    abel
  have hQh : ((1 - PE) * B * PE)ᴴ = PE * Bᴴ * (1 - PE) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPE_h.eq, h1mPE_h, Matrix.mul_assoc]
  have hQp : ((1 - PE) * B * PE)ᴴ * ((1 - PE) * B * PE) =
      PE * (Bᴴ * B) * PE - (PE * Bᴴ * PE) * (PE * B * PE) := by
    rw [hQh]
    calc PE * Bᴴ * (1 - PE) * ((1 - PE) * B * PE)
        = PE * Bᴴ * ((1 - PE) * (1 - PE)) * B * PE := by simp only [Matrix.mul_assoc]
      _ = PE * Bᴴ * (1 - PE) * B * PE := by rw [h1mPE_id]
      _ = PE * (Bᴴ * B) * PE - (PE * Bᴴ) * (PE * B) * PE := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = PE * (Bᴴ * B) * PE - (PE * Bᴴ * PE) * (PE * B * PE) := by
            have hmid : (PE * Bᴴ) * (PE * B) * PE = (PE * Bᴴ * PE) * (PE * B * PE) := by
              calc (PE * Bᴴ) * (PE * B) * PE
                  = (PE * Bᴴ) * ((PE * PE) * B) * PE := by rw [hPE_id]
                _ = (PE * Bᴴ * PE) * (PE * B * PE) := by simp only [Matrix.mul_assoc]
            rw [hmid]
  have hPE_Λ_PE : PE * Λ * PE = 0 := by rw [Matrix.mul_assoc, hΛ_PE, Matrix.mul_zero]
  have hBBh : PE * (B * Bᴴ) * PE = (PE * B * PE) * (PE * Bᴴ * PE) := by
    calc PE * (B * Bᴴ) * PE = (PE * B) * (Bᴴ * PE) := by simp only [Matrix.mul_assoc]
      _ = (PE * B * PE) * (PE * Bᴴ * PE) := by rw [hPE_B, hBh_PE]
  rw [hΔ, Matrix.mul_add, Matrix.add_mul, hPE_Λ_PE, add_zero,
    Matrix.mul_sub, Matrix.sub_mul, hBBh, hQp]
  abel

set_option maxHeartbeats 600000 in
/-- **Universal KCKL Krylov Cyclicity Theorem (`2 ⊗ 4`)**:
for every entangled KCKL canonical `τ ∈ PPT(2, 4)` (`IsPPT τ`, `¬ IsSeparable τ`,
`bobBlock24 τ 1 1 = 1`), the `16` Krylov vectors `B^k (Λ e_c)` (`k, c : Fin 4`) span `ℂ⁴`. -/
theorem kckl_krylov_cyclic_of_not_isSeparable
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) (h11 : bobBlock24 τ 1 1 = 1) :
    let B := bobBlock24 τ 0 1
    let Λ := kcklLambda τ
    ∀ y : Fin 4 → ℂ,
      y ∈ Submodule.span ℂ
        (Set.range fun p : Fin 4 × Fin 4 =>
          (B ^ (p.1 : ℕ)).mulVec (Λ.mulVec (Pi.single p.2 1))) := by
  classical
  intro B Λ
  have hcan : IsKCKLCanonical τ := isKCKLCanonical_of_isPPT_bobBlock_one hPPT h11
  let g : Fin 4 × Fin 4 → Fin 4 → ℂ :=
    fun p => (B ^ (p.1 : ℕ)).mulVec (Λ.mulVec (Pi.single p.2 1))
  let G_K : Matrix (Fin 4) (Fin 4) ℂ := ∑ p : Fin 4 × Fin 4, pureProj (g p)
  have hG_psd : G_K.PosSemidef := posSemidef_sum_pureProj Finset.univ g
  have hadj_dot : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ),
      star u ⬝ᵥ (Mᴴ.mulVec v) = star (M.mulVec u) ⬝ᵥ v := by
    intro M u v
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hG_ker_iff : ∀ u : Fin 4 → ℂ, G_K.mulVec u = 0 ↔ ∀ p, star (g p) ⬝ᵥ u = 0 := by
    intro u
    constructor
    · intro hu p
      have hdot0 : (star u ⬝ᵥ G_K.mulVec u).re = 0 := by simp [hu]
      have hsum : (star u ⬝ᵥ G_K.mulVec u).re =
          ∑ q : Fin 4 × Fin 4, Complex.normSq (star (g q) ⬝ᵥ u) := by
        dsimp [G_K]
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h1 : star u ⬝ᵥ (pureProj (g q)).mulVec u =
            (star u ⬝ᵥ g q) * (star (g q) ⬝ᵥ u) := by
          simp only [pureProj, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : star u ⬝ᵥ g q = star (star (g q) ⬝ᵥ u) := by simp [dotProduct, mul_comm]
        rw [h1, h2, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [hsum] at hdot0
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg _).mp hdot0 p
          (Finset.mem_univ p))
    · intro hall
      ext i
      change (G_K.mulVec u) i = 0
      dsimp [G_K]
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      have : ((pureProj (g p)).mulVec u) i = (star (g p) ⬝ᵥ u) * g p i := by
        simp only [pureProj, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hall p, zero_mul]
  -- Cayley–Hamilton for `B ^ 4`:
  have hB4 : B ^ 4 = -(B.charpoly.coeff 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
      B.charpoly.coeff 1 • B + B.charpoly.coeff 2 • B ^ 2 + B.charpoly.coeff 3 • B ^ 3) :=
    matrix_pow_four_eq_neg_charpoly B
  -- Any `u ∈ ker(G_K)` satisfies `Λ u = 0` and `Bᴴ u ∈ ker(G_K)`:
  have hΛ_zero_of_ker : ∀ u : Fin 4 → ℂ, G_K.mulVec u = 0 → Λ.mulVec u = 0 := by
    intro u hu
    have hall := (hG_ker_iff u).mp hu
    ext c
    have h0 := hall (0, c)
    dsimp [g] at h0
    rw [pow_zero, Matrix.one_mulVec] at h0
    have hΛ_herm : Λᴴ = Λ := hcan.2.1.isHermitian.eq
    have h1 : (Λ.mulVec u) c = star (Λ.mulVec (Pi.single c (1 : ℂ))) ⬝ᵥ u := by
      have hd := (hadj_dot Λ (Pi.single c (1 : ℂ)) u).symm
      rw [hΛ_herm] at hd
      rw [hd, dotProduct, Finset.sum_eq_single c]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ c) h
    rw [h1, h0]; rfl
  have hBh_inv_ker : ∀ u : Fin 4 → ℂ, G_K.mulVec u = 0 → G_K.mulVec (Bᴴ.mulVec u) = 0 := by
    intro u hu
    have hall := (hG_ker_iff u).mp hu
    rw [hG_ker_iff]
    rintro ⟨k, c⟩
    rw [hadj_dot B (g (k, c)) u]
    have hpow : B.mulVec (g (k, c)) = (B ^ ((k : ℕ) + 1)).mulVec (Λ.mulVec (Pi.single c 1)) := by
      dsimp [g]
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hpow]
    by_cases hk3 : (k : ℕ) < 3
    · exact hall (⟨(k : ℕ) + 1, by omega⟩, c)
    · have hk_eq : (k : ℕ) = 3 := by have := k.isLt; omega
      have h0c := hall (0, c)
      have h1c := hall (1, c)
      have h2c := hall (2, c)
      have h3c := hall (3, c)
      dsimp [g] at h0c h1c h2c h3c
      rw [pow_zero] at h0c
      rw [pow_one] at h1c
      rw [hk_eq, show 3 + 1 = 4 from rfl, hB4]
      simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, star_neg, star_add,
        star_smul, neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        h0c, h1c, h2c, h3c, mul_zero, add_zero, neg_zero]
  -- Prove `ker(G_K) = {0}` via the orthogonal projection `P_E` onto `ker(G_K)`:
  have hker_triv : ∀ u : Fin 4 → ℂ, G_K.mulVec u = 0 → u = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := hnot
    obtain ⟨PE, hPE_herm, hPE_idem, hPE_fix, hPE_in_ker⟩ :=
      exists_orthog_proj_onto_ker G_K hG_psd
    have hΛ_PE : Λ * PE = 0 := matrix_eq_of_forall_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact hΛ_zero_of_ker (PE *ᵥ v) (hPE_in_ker v)
    have hBh_PE : PE * Bᴴ * PE = Bᴴ * PE := matrix_eq_of_forall_mulVec fun v => by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hPE_fix ((Bᴴ * PE) *ᵥ v) (by
        rw [← Matrix.mulVec_mulVec]
        exact hBh_inv_ker (PE *ᵥ v) (hPE_in_ker v))
    have hPE_B : PE * B * PE = PE * B := by
      have h1 := congrArg Matrix.conjTranspose hBh_PE
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hPE_herm.eq] at h1
      rwa [← Matrix.mul_assoc] at h1
    let Q_perp : Matrix (Fin 4) (Fin 4) ℂ := (1 - PE) * B * PE
    have hΔ_comp : PE * kcklDelta τ * PE + Q_perpᴴ * Q_perp =
        (PE * B * PE) * (PE * Bᴴ * PE) - (PE * Bᴴ * PE) * (PE * B * PE) :=
      proj_commutator_identity PE B Λ (kcklDelta τ) hPE_herm hPE_idem
        (kcklDelta_eq_commutator_add_lambda τ) hΛ_PE hBh_PE hPE_B
    have htr_sum0 : (PE * kcklDelta τ * PE).trace.re + (Q_perpᴴ * Q_perp).trace.re = 0 := by
      have htr_c : (PE * kcklDelta τ * PE + Q_perpᴴ * Q_perp).trace = 0 := by
        rw [hΔ_comp, Matrix.trace_sub,
          Matrix.trace_mul_comm (PE * B * PE) (PE * Bᴴ * PE), sub_self]
      have hre := congrArg Complex.re htr_c
      simpa [Matrix.trace_add] using hre
    have hΔ_PE_psd : (PE * kcklDelta τ * PE).PosSemidef := by
      have : PE * kcklDelta τ * PE = PE * kcklDelta τ * PEᴴ := by rw [hPE_herm.eq]
      rw [this]; exact hcan.2.2.mul_mul_conjTranspose_same PE
    have hQp_psd : (Q_perpᴴ * Q_perp).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Q_perp
    have htr1_nn : 0 ≤ (PE * kcklDelta τ * PE).trace.re :=
      (Complex.nonneg_iff.mp hΔ_PE_psd.trace_nonneg).1
    have htr2_nn : 0 ≤ (Q_perpᴴ * Q_perp).trace.re :=
      (Complex.nonneg_iff.mp hQp_psd.trace_nonneg).1
    have htr1_0 : (PE * kcklDelta τ * PE).trace.re = 0 := by linarith
    have htr2_0 : (Q_perpᴴ * Q_perp).trace.re = 0 := by linarith
    have hzero_of_psd_tr0 : ∀ {M : Matrix (Fin 4) (Fin 4) ℂ},
        M.PosSemidef → M.trace.re = 0 → ∀ v : Fin 4 → ℂ, M.mulVec v = 0 := by
      intro M hM htr v
      obtain ⟨r, φ, hM_eq⟩ := (posSemidef_iff_exists_sum_pureProj M).mp hM
      have hsum0 : (∑ a : Fin r, ∑ c : Fin 4, Complex.normSq (φ a c)) = 0 := by
        have h1 : M.trace.re = ∑ a : Fin r, ∑ c : Fin 4, Complex.normSq (φ a c) := by
          rw [hM_eq, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [pureProj_trace]; unfold dotProduct; rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun c _ => by
            rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        linarith
      have hφ0 : ∀ a : Fin r, φ a = 0 := fun a => funext fun c =>
        Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
          Complex.normSq_nonneg _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            Finset.sum_nonneg fun d _ => Complex.normSq_nonneg _).mp hsum0 a (Finset.mem_univ a))
          c (Finset.mem_univ c))
      have hM0 : M = 0 := by
        rw [hM_eq]; refine Finset.sum_eq_zero fun a _ => by rw [hφ0 a, pureProj_zero]
      rw [hM0, Matrix.zero_mulVec]
    let E_ker : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker G_K.mulVecLin
    have hB_inv_E : ∀ u ∈ E_ker, B.mulVec u ∈ E_ker := by
      intro u hu
      have hPEu : PE.mulVec u = u := hPE_fix u hu
      have hQ0 : (Q_perpᴴ * Q_perp).mulVec u = 0 := hzero_of_psd_tr0 hQp_psd htr2_0 u
      have hdot0 : star (Q_perp.mulVec u) ⬝ᵥ Q_perp.mulVec u = 0 := by
        rw [← hadj_dot Q_perp u (Q_perp.mulVec u), Matrix.mulVec_mulVec, hQ0, dotProduct_zero]
      have hQpu0 : Q_perp.mulVec u = 0 :=
        (vecNormSq_eq_zero_iff _).mp (by
          rw [← star_dotProduct_self_re, hdot0, Complex.zero_re])
      have h1 : ((1 - PE) * B).mulVec u = 0 := by
        have : Q_perp.mulVec u = ((1 - PE) * B).mulVec (PE.mulVec u) := by
          dsimp [Q_perp]; rw [Matrix.mulVec_mulVec]
        rw [hPEu] at this; rw [← this, hQpu0]
      rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      change G_K.mulVec (B.mulVec u) = 0
      rw [h1]
      exact hPE_in_ker _
    have hΔ_on_E : ∀ u ∈ E_ker, (kcklDelta τ).mulVec u = 0 := by
      intro u hu
      have hPEu : PE.mulVec u = u := hPE_fix u hu
      have h0 : (PE * kcklDelta τ * PE).mulVec u = 0 := hzero_of_psd_tr0 hΔ_PE_psd htr1_0 u
      have hdot0 : (star u ⬝ᵥ (kcklDelta τ).mulVec u).re = 0 := by
        have h1 : star u ⬝ᵥ (PE * kcklDelta τ * PE).mulVec u =
            star (PE.mulVec u) ⬝ᵥ (kcklDelta τ).mulVec (PE.mulVec u) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          have := hadj_dot PE u ((kcklDelta τ * PE).mulVec u)
          rw [hPE_herm.eq] at this
          rw [this, ← Matrix.mulVec_mulVec]
        rw [h0, dotProduct_zero] at h1
        rw [hPEu] at h1
        rw [← h1, Complex.zero_re]
      exact posSemidef_mulVec_eq_zero_of_quad_zero hcan.2.2 hdot0
    obtain ⟨b₀, hb₀E, hb₀_ne, μ, hBb₀⟩ :=
      exists_eigenvector_in_invariant_submodule B E_ker ⟨u₀, hu₀_ker, hu₀_ne⟩ hB_inv_E
    exact not_exists_eigenvector_in_ker_kcklDelta hPPT hnot_sep h11 hb₀_ne (hΔ_on_E b₀ hb₀E) μ hBb₀
  -- Deduce `LinearMap.range G_K.mulVecLin = ⊤`, hence `Submodule.span ℂ (Set.range g) = ⊤`!
  have hker_bot : LinearMap.ker G_K.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun u hu => hker_triv u hu
  have hrn := LinearMap.finrank_range_add_finrank_ker G_K.mulVecLin
  rw [hker_bot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
  have hrange_top : LinearMap.range G_K.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrn, Module.finrank_pi, Fintype.card_fin])
  intro y
  have hy_mem : y ∈ LinearMap.range G_K.mulVecLin := by rw [hrange_top]; trivial
  obtain ⟨x, rfl⟩ := hy_mem
  have hsum_gx : G_K.mulVec x = ∑ p : Fin 4 × Fin 4, (star (g p) ⬝ᵥ x) • g p := by
    ext i
    dsimp [G_K]
    rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pureProj, Matrix.mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.mulVecLin_apply, hsum_gx]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Canonical `8 × 5` Hankel shift embedding `ℂ⁵ → ℂ² ⊗ ℂ⁴`:
maps `z = (z₀, z₁, z₂, z₃, z₄) ∈ ℂ⁵` to `|0⟩ ⊗ (z₀, z₁, z₂, z₃) + |1⟩ ⊗ (z₁, z₂, z₃, z₄)`. -/
def hankelEmbed24 : Matrix (Fin 2 × Fin 4) (Fin 5) ℂ :=
  fun p k =>
    if p.1 = 0 then
      if k = p.2.castSucc then 1 else 0
    else
      if k = p.2.succ then 1 else 0

private theorem bobBlock24_localCongruence_one
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (i j : Fin 2) :
    bobBlock24 (localCongruence A (1 : Matrix (Fin 4) (Fin 4) ℂ) σ) i j =
      ∑ r : Fin 2, ∑ s : Fin 2, (A i r * star (A j s)) • bobBlock24 σ r s := by
  ext b c
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  unfold localCongruence bobBlock24
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    apply_ite star, star_zero]
  ring

set_option maxHeartbeats 1600000 in
/-- **Universal Horner–Hankel Cholesky Canonical Form for Rank-`5` Entangled `2 ⊗ 4` PPT States**:
every entangled `τ ∈ PPT(2, 4)` (`IsPPT τ`, `¬ IsSeparable τ`) of operator rank `≤ 5`
(`HasOperatorRankAtMost 5 τ`, covering `100%` of biranks `(5, 5)` and `(5, 6)`) admits invertible
local matrices `A_loc, A_inv ∈ M_2(ℂ)` (`A_loc * A_inv = 1`, `A_inv * A_loc = 1`),
`B_loc, B_inv ∈ M_4(ℂ)` (`B_loc * B_inv = 1`, `B_inv * B_loc = 1`), and an invertible Cholesky
factor `K₅, K₅_inv ∈ M_5(ℂ)` (`K₅ * K₅_inv = 1`, `K₅_inv * K₅ = 1`) such that
`localCongruence A_loc B_loc τ = hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ`. -/
theorem exists_hankel_cholesky_of_isPPT_rank_five
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) (hr5 : HasOperatorRankAtMost 5 τ) :
    ∃ (A_loc A_inv : Matrix (Fin 2) (Fin 2) ℂ)
      (B_loc B_inv : Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      A_loc * A_inv = 1 ∧ A_inv * A_loc = 1 ∧
      B_loc * B_inv = 1 ∧ B_inv * B_loc = 1 ∧
      K₅ * K₅_inv = 1 ∧ K₅_inv * K₅ = 1 ∧
      localCongruence A_loc B_loc τ =
        hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ := by
  classical
  have hr4 : ¬ HasOperatorRankAtMost 4 τ := fun h =>
    hnot_sep (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT (Or.inl h))
  obtain ⟨R₀, S₀, _, _, hR₀S₀, hS₀R₀, hP_c, hnot_sep_c, hcan_c, hrank_iff, _⟩ :=
    exists_kckl_canonical_congruence hPPT hnot_sep
  let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R₀ τ
  have hr5_c : HasOperatorRankAtMost 5 τ_c := (hrank_iff 5).mpr hr5
  have hr4_c : ¬ HasOperatorRankAtMost 4 τ_c := fun h => hr4 ((hrank_iff 4).mp h)
  let B₀ := bobBlock24 τ_c 0 1
  let Λ₀ := kcklLambda τ_c
  have h11_c : bobBlock24 τ_c 1 1 = 1 := hcan_c.1
  have h10_c : bobBlock24 τ_c 1 0 = B₀ᴴ := by
    ext b c
    have h := congr_fun (congr_fun hP_c.1.isHermitian.eq (1, b)) (0, c)
    simpa [bobBlock24, B₀, Matrix.conjTranspose_apply] using h.symm
  have h00_c : bobBlock24 τ_c 0 0 = B₀ * B₀ᴴ + Λ₀ := by
    dsimp [Λ₀, kcklLambda, B₀]; abel
  -- Step 1: Block Schur elimination `E_schur * τ_c * E_schurᴴ = diag(Λ₀, I_4)` forces `rank(Λ₀) = 1`.
  let E_schur : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun p q =>
      if p.1 = 0 then
        if q.1 = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2 else -B₀ p.2 q.2
      else
        if q.1 = 0 then 0 else (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2
  let E_inv : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun p q =>
      if p.1 = 0 then
        if q.1 = 0 then (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2 else B₀ p.2 q.2
      else
        if q.1 = 0 then 0 else (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2
  have hE_inv_mul : E_inv * E_schur = 1 := by
    ext ⟨i, b⟩ ⟨j, c⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [E_inv, E_schur, Matrix.one_apply, Prod.mk.injEq]
  let D_blk : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun p q =>
      if p.1 = 0 then
        if q.1 = 0 then Λ₀ p.2 q.2 else 0
      else
        if q.1 = 0 then 0 else (1 : Matrix (Fin 4) (Fin 4) ℂ) p.2 q.2
  have hE_elim : E_schur * τ_c * E_schurᴴ = D_blk := by
    ext ⟨i, b⟩ ⟨j, c⟩
    have hτ00 : ∀ x y, τ_c (0, x) (0, y) = (B₀ * B₀ᴴ + Λ₀) x y :=
      fun x y => congr_fun (congr_fun h00_c x) y
    have hτ01 : ∀ x y, τ_c (0, x) (1, y) = B₀ x y := fun _ _ => rfl
    have hτ10 : ∀ x y, τ_c (1, x) (0, y) = B₀ᴴ x y :=
      fun x y => congr_fun (congr_fun h10_c x) y
    have hτ11 : ∀ x y, τ_c (1, x) (1, y) = (1 : Matrix (Fin 4) (Fin 4) ℂ) x y :=
      fun x y => congr_fun (congr_fun h11_c x) y
    have hst_ite : ∀ (x y : Fin 4),
        star (if x = y then (1 : ℂ) else 0) = if x = y then 1 else 0 :=
      fun x y => by split_ifs <;> simp
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, E_schur, D_blk, ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ),
        hτ00, hτ01, hτ10, hτ11, Matrix.one_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_neg, hst_ite, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ]
      simp only [neg_mul, add_neg_cancel, zero_mul, Finset.sum_neg_distrib, Finset.sum_const_zero]
      abel
    · simp only [Fin.zero_eta, Fin.mk_one, E_schur, D_blk, ↓reduceIte,
        ( by decide : ¬ (1 : Fin 2) = 0 ), hτ01, hτ11, Matrix.one_apply, star_zero, mul_zero,
        zero_add, ite_mul, one_mul, zero_mul, mul_ite, mul_one, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, add_neg_cancel, Finset.sum_const_zero]
    · simp only [Fin.zero_eta, Fin.mk_one, E_schur, D_blk, ↓reduceIte,
        ( by decide : ¬ (1 : Fin 2) = 0 ), hτ10, hτ11, Matrix.one_apply,
        Matrix.conjTranspose_apply, star_neg, hst_ite, zero_mul, ite_mul, one_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    · dsimp only [E_schur, D_blk]
      simp [hτ11, Matrix.one_apply]
  have hD_psd : D_blk.PosSemidef := by
    rw [← hE_elim]; exact hP_c.1.mul_mul_conjTranspose_same E_schur
  have hD_r5 : HasOperatorRankAtMost 5 D_blk := by
    rw [← hE_elim]; exact hasOperatorRankAtMost_mul_mul_conjTranspose E_schur hr5_c
  have hD_not_r4 : ¬ HasOperatorRankAtMost 4 D_blk := by
    intro h4
    have hτ_recover : E_inv * D_blk * E_invᴴ = τ_c := by
      rw [← hE_elim]
      calc E_inv * (E_schur * τ_c * E_schurᴴ) * E_invᴴ
          = (E_inv * E_schur) * τ_c * (E_inv * E_schur)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = τ_c := by rw [hE_inv_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [← hτ_recover] at hr4_c
    exact hr4_c (hasOperatorRankAtMost_mul_mul_conjTranspose E_inv h4)
  -- Kernel equivalence `ker(Λ₀) ≃ₗ[ℂ] ker(D_blk)` gives `posEigCount Λ₀ = 1`!
  let kerEquiv : LinearMap.ker Λ₀.mulVecLin ≃ₗ[ℂ] LinearMap.ker D_blk.mulVecLin :=
    { toFun := fun x => ⟨fun p => if p.1 = 0 then x.1 p.2 else 0, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext ⟨i, b⟩
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        fin_cases i
        · have hx : (Λ₀.mulVec x.1) b = 0 := congr_fun (show Λ₀.mulVec x.1 = 0 from x.2) b
          simpa [D_blk, Matrix.mulVec, dotProduct] using hx
        · simp [D_blk]⟩
      map_add' := fun x y => by ext ⟨i, b⟩; fin_cases i <;> simp
      map_smul' := fun c x => by ext ⟨i, b⟩; fin_cases i <;> simp
      invFun := fun ψ => ⟨fun b => ψ.1 (0, b), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext b
        have h0 := congr_fun (show D_blk.mulVec ψ.1 = 0 from ψ.2) (0, b)
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h0
        simpa [D_blk, Matrix.mulVec, dotProduct] using h0⟩
      left_inv := fun x => by ext b; simp
      right_inv := fun ψ => by
        ext ⟨i, b⟩
        fin_cases i
        · simp
        · have h1 := congr_fun (show D_blk.mulVec ψ.1 = 0 from ψ.2) (1, b)
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] at h1
          have h1' : ψ.1 (1, b) = 0 := by simpa [D_blk, Matrix.one_apply] using h1
          simp [h1'] }
  have hfr_ker_eq : Module.finrank ℂ (LinearMap.ker Λ₀.mulVecLin) =
      Module.finrank ℂ (LinearMap.ker D_blk.mulVecLin) := LinearEquiv.finrank_eq kerEquiv
  have hpe_D_le5 : posEigCount hD_psd.isHermitian ≤ 5 :=
    posEigCount_le_of_hasOperatorRankAtMost hD_psd hD_r5
  have hpe_D_gt4 : 4 < posEigCount hD_psd.isHermitian := by
    by_contra hle
    exact hD_not_r4 (hasOperatorRankAtMost_of_posEigCount_le hD_psd (by omega))
  have hsum_D := finrank_ker_add_posEigCount hD_psd
  have hsum_Λ := finrank_ker_add_posEigCount hcan_c.2.1
  have hcard24 : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
  have hcard4 : Fintype.card (Fin 4) = 4 := by decide
  rw [hcard24] at hsum_D
  rw [hcard4] at hsum_Λ
  change Module.finrank ℂ (LinearMap.ker Λ₀.mulVecLin) +
      posEigCount hcan_c.2.1.isHermitian = 4 at hsum_Λ
  rw [hfr_ker_eq] at hsum_Λ
  have hpe_Λ_eq1 : posEigCount hcan_c.2.1.isHermitian = 1 := by omega
  -- Extract `ξ ≠ 0` with `Λ₀ = pureProj ξ`:
  let U_Λ : Matrix (Fin 4) (Fin 4) ℂ := (hcan_c.2.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_Λ : Fin 4 → ℝ := hcan_c.2.1.isHermitian.eigenvalues
  have he_Λ_nn : ∀ i, 0 ≤ e_Λ i := hcan_c.2.1.eigenvalues_nonneg
  have hUhU_Λ : U_Λᴴ * U_Λ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hcan_c.2.1.isHermitian.eigenvectorUnitary.2
  have hspec_Λ : Λ₀ = U_Λ * Matrix.diagonal (RCLike.ofReal ∘ e_Λ) * U_Λᴴ := by
    have h := hcan_c.2.1.isHermitian.spectral_theorem
    simpa [Λ₀, U_Λ, e_Λ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  obtain ⟨i₀, hi₀_set⟩ := Finset.card_eq_one.mp hpe_Λ_eq1
  have hi₀_pos : 0 < e_Λ i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin 4 => 0 < e_Λ i) := by rw [hi₀_set]; simp
    exact (Finset.mem_filter.mp hmem).2
  let ξ : Fin 4 → ℂ := (Real.sqrt (e_Λ i₀) : ℂ) • fun b => U_Λ b i₀
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have hcol0 : U_Λ.mulVec (Pi.single i₀ (1 : ℂ)) = 0 := by
      have hc_ne : (Real.sqrt (e_Λ i₀) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hi₀_pos))
      have hfun0 : (fun b => U_Λ b i₀) = 0 := (smul_eq_zero.mp h0).resolve_left hc_ne
      ext b; simpa [Matrix.mulVec_single] using congr_fun hfun0 b
    have h1 : (U_Λᴴ * U_Λ).mulVec (Pi.single i₀ (1 : ℂ)) = 0 := by
      rw [← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_zero]
    rw [hUhU_Λ, Matrix.one_mulVec] at h1
    have h10 : (1 : ℂ) = 0 := by simpa using congr_fun h1 i₀
    exact one_ne_zero h10
  have hΛ_eq_pure : Λ₀ = pureProj ξ := by
    ext b c
    rw [hspec_Λ]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hsq : (Real.sqrt (e_Λ i₀) : ℂ) * (Real.sqrt (e_Λ i₀) : ℂ) = (e_Λ i₀ : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hi₀_pos)]
      simp only [pureProj, ξ, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      rw [← hsq]; ring
    · intro k _ hk_ne
      have hk_not : k ∉ Finset.univ.filter (fun i : Fin 4 => 0 < e_Λ i) := by
        rw [hi₀_set]; simp [hk_ne]
      have hek0 : e_Λ k = 0 :=
        le_antisymm (not_lt.mp fun h => hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
          (he_Λ_nn k)
      simp [hek0]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  -- Step 2: Shift `B₀` by an eigenvalue `lam0` via Alice congruence `A₁ = !![1, -lam0; 0, 1]`.
  have hdeg_B₀ : 0 < B₀.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; decide
  obtain ⟨lam0, hlam0_root⟩ :=
    IsAlgClosed.exists_root B₀.charpoly (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_B₀))
  let B_t : Matrix (Fin 4) (Fin 4) ℂ := B₀ - lam0 • 1
  have hBt_det : B_t.det = 0 := by
    have hdet0 : (Matrix.scalar (Fin 4) lam0 - B₀).det = 0 := by
      rw [← Matrix.eval_charpoly B₀ lam0]; exact hlam0_root
    have hneg : B_t = (-1 : ℂ) • (Matrix.scalar (Fin 4) lam0 - B₀) := by
      ext i j; dsimp [B_t]; by_cases h : i = j <;> simp [h, Matrix.one_apply]
    rw [hneg, Matrix.det_smul, Fintype.card_fin, hdet0, mul_zero]
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, -lam0; 0, 1]
  let A₁_inv : Matrix (Fin 2) (Fin 2) ℂ := !![1, lam0; 0, 1]
  have hA₁_mul : A₁ * A₁_inv = 1 := by
    ext i j; dsimp [A₁, A₁_inv]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA₁_inv_mul : A₁_inv * A₁ = 1 := by
    ext i j; dsimp [A₁, A₁_inv]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let τ₁ := localCongruence A₁ (1 : Matrix (Fin 4) (Fin 4) ℂ) τ_c
  have hP₁ : IsPPT τ₁ := isPPT_localCongruence A₁ 1 hP_c
  have hnot_sep₁ : ¬ IsSeparable τ₁ := by
    intro hsep₁
    have hrec : localCongruence A₁_inv (1 : Matrix (Fin 4) (Fin 4) ℂ) τ₁ = τ_c := by
      dsimp [τ₁, localCongruence]
      have hK : kroneckerMap A₁_inv (1 : Matrix (Fin 4) (Fin 4) ℂ) * kroneckerMap A₁ 1 = 1 := by
        rw [kroneckerMap_mul, hA₁_inv_mul, Matrix.mul_one, kroneckerMap_one]
      calc kroneckerMap A₁_inv 1 * (kroneckerMap A₁ 1 * τ_c * (kroneckerMap A₁ 1)ᴴ) *
              (kroneckerMap A₁_inv 1)ᴴ
          = (kroneckerMap A₁_inv 1 * kroneckerMap A₁ 1) * τ_c *
              (kroneckerMap A₁_inv 1 * kroneckerMap A₁ 1)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = τ_c := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hnot_c : ¬ IsSeparable τ_c := hnot_sep_c
    rw [← hrec] at hnot_c
    exact hnot_c (inSchmidtCone_localCongruence A₁_inv 1 hsep₁)
  -- Block expansion of `bobBlock24 (localCongruence A₁ 1 τ_c)`:
  have hblk_A₁ : ∀ i j : Fin 2,
      bobBlock24 τ₁ i j =
        ∑ r : Fin 2, ∑ s : Fin 2, (A₁ i r * star (A₁ j s)) • bobBlock24 τ_c r s :=
    bobBlock24_localCongruence_one A₁ τ_c
  have hτ₁_11 : bobBlock24 τ₁ 1 1 = 1 := by
    rw [hblk_A₁ 1 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hA10 : A₁ 1 0 = 0 := rfl
    have hA11 : A₁ 1 1 = 1 := rfl
    rw [hA10, hA11, h11_c]
    simp only [star_zero, mul_zero, zero_smul, zero_add, add_zero,
      star_one, mul_one, one_smul]
  have hτ₁_01 : bobBlock24 τ₁ 0 1 = B_t := by
    rw [hblk_A₁ 0 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01_c : bobBlock24 τ_c 0 1 = B₀ := rfl
    dsimp only [A₁]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01_c, h11_c,
      star_zero, mul_zero, zero_smul, zero_add, star_one, mul_one, one_smul]
    dsimp [B_t]; rw [neg_smul]; rfl
  have hτ₁_10 : bobBlock24 τ₁ 1 0 = B_tᴴ := by
    ext b c
    have h := congr_fun (congr_fun hP₁.1.isHermitian.eq (1, b)) (0, c)
    rw [← hτ₁_01]
    simpa [bobBlock24, Matrix.conjTranspose_apply] using h.symm
  have hτ₁_00 : bobBlock24 τ₁ 0 0 = B_t * B_tᴴ + pureProj ξ := by
    rw [hblk_A₁ 0 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01_c : bobBlock24 τ_c 0 1 = B₀ := rfl
    dsimp only [A₁]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h00_c, hΛ_eq_pure, h01_c, h10_c, h11_c, star_one, mul_one, one_mul, one_smul, star_neg]
    dsimp [B_t]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    ext b c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      ← Complex.star_def]
    ring
  have hτ₁_Λ : kcklLambda τ₁ = pureProj ξ := by
    unfold kcklLambda; rw [hτ₁_00, hτ₁_01]; abel
  -- Step 3: Krylov cyclicity on `τ₁` + Horner basis `W_B ∈ GL_4(ℂ)`!
  have hcyc₁ := kckl_krylov_cyclic_of_not_isSeparable hP₁ hnot_sep₁ hτ₁_11
  dsimp only at hcyc₁
  rw [hτ₁_01, hτ₁_Λ] at hcyc₁
  have hBt4_raw := matrix_pow_four_eq_neg_charpoly B_t
  have hc0_Bt : B_t.charpoly.coeff 0 = 0 := charpoly_coeff_zero_eq_zero_of_det_eq_zero hBt_det
  let d₁ : ℂ := -B_t.charpoly.coeff 1
  let d₂ : ℂ := -B_t.charpoly.coeff 2
  let d₃ : ℂ := -B_t.charpoly.coeff 3
  have hBt4 : B_t ^ 4 = d₁ • B_t + d₂ • B_t ^ 2 + d₃ • B_t ^ 3 := by
    rw [hBt4_raw, hc0_Bt, zero_smul, zero_add]
    dsimp [d₁, d₂, d₃]
    ext i j; simp; ring
  let w₃ : Fin 4 → ℂ := ξ
  let w₂ : Fin 4 → ℂ := B_t.mulVec w₃ - d₃ • ξ
  let w₁ : Fin 4 → ℂ := B_t.mulVec w₂ - d₂ • ξ
  let w₀ : Fin 4 → ℂ := B_t.mulVec w₁ - d₁ • ξ
  have hBw₃ : B_t.mulVec w₃ = w₂ + d₃ • w₃ := by dsimp [w₂, w₃]; abel
  have hBw₂ : B_t.mulVec w₂ = w₁ + d₂ • w₃ := by dsimp [w₁, w₃]; abel
  have hBw₁ : B_t.mulVec w₁ = w₀ + d₁ • w₃ := by dsimp [w₀, w₃]; abel
  have hBw₀ : B_t.mulVec w₀ = 0 := by
    dsimp [w₀, w₁, w₂, w₃]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have h4 : (B_t * (B_t * (B_t * B_t))) = B_t ^ 4 := by
      simp [pow_succ, Matrix.mul_assoc]
    have h3 : (B_t * (B_t * B_t)) = B_t ^ 3 := by
      simp [pow_succ, Matrix.mul_assoc]
    have h2 : (B_t * B_t) = B_t ^ 2 := by rw [sq]
    rw [h4, h3, h2, hBt4, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    abel
  let wCol : Fin 4 → Fin 4 → ℂ := ![w₀, w₁, w₂, w₃]
  let W_B : Matrix (Fin 4) (Fin 4) ℂ := fun i j => wCol j i
  have hwCol_mem : ∀ j : Fin 4, wCol j ∈ LinearMap.range W_B.mulVecLin := by
    intro j
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    rw [Matrix.mulVecLin_apply]
    dsimp only [W_B, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  have hB1 : B_t.mulVec ξ = wCol 2 + d₃ • wCol 3 := hBw₃
  have hB2 : (B_t ^ 2).mulVec ξ = (wCol 1 + d₂ • wCol 3) + d₃ • (wCol 2 + d₃ • wCol 3) := by
    rw [sq, ← Matrix.mulVec_mulVec, hB1, Matrix.mulVec_add, Matrix.mulVec_smul]
    exact congrArg₂ (· + ·) hBw₂ (congrArg (d₃ • ·) hBw₃)
  have hB3 : (B_t ^ 3).mulVec ξ =
      ((wCol 0 + d₁ • wCol 3) + d₂ • (wCol 2 + d₃ • wCol 3)) +
        d₃ • ((wCol 1 + d₂ • wCol 3) + d₃ • (wCol 2 + d₃ • wCol 3)) := by
    have h3 : B_t ^ 3 = B_t * B_t ^ 2 := pow_succ' B_t 2
    rw [h3, ← Matrix.mulVec_mulVec, hB2, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) hBw₁ (congrArg (d₂ • ·) hBw₃))
      (congrArg (d₃ • ·) (congrArg₂ (· + ·) hBw₂ (congrArg (d₃ • ·) hBw₃)))
  have hpow_in_range : ∀ k : Fin 4, (B_t ^ (k : ℕ)).mulVec ξ ∈ LinearMap.range W_B.mulVecLin := by
    intro k
    fin_cases k
    · change (B_t ^ 0).mulVec ξ ∈ LinearMap.range W_B.mulVecLin
      rw [pow_zero, Matrix.one_mulVec]
      exact hwCol_mem 3
    · change (B_t ^ 1).mulVec ξ ∈ LinearMap.range W_B.mulVecLin
      rw [pow_one, hB1]
      exact Submodule.add_mem _ (hwCol_mem 2) (Submodule.smul_mem _ _ (hwCol_mem 3))
    · change (B_t ^ 2).mulVec ξ ∈ LinearMap.range W_B.mulVecLin
      rw [hB2]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (hwCol_mem 1) (Submodule.smul_mem _ _ (hwCol_mem 3)))
        (Submodule.smul_mem _ _ (Submodule.add_mem _ (hwCol_mem 2)
          (Submodule.smul_mem _ _ (hwCol_mem 3))))
    · change (B_t ^ 3).mulVec ξ ∈ LinearMap.range W_B.mulVecLin
      rw [hB3]
      refine Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.add_mem _ (hwCol_mem 0) (Submodule.smul_mem _ _ (hwCol_mem 3)))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hwCol_mem 2)
            (Submodule.smul_mem _ _ (hwCol_mem 3)))))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.add_mem _ (hwCol_mem 1) (Submodule.smul_mem _ _ (hwCol_mem 3)))
          (Submodule.smul_mem _ _ (Submodule.add_mem _ (hwCol_mem 2)
            (Submodule.smul_mem _ _ (hwCol_mem 3))))))
  have hWB_range_top : LinearMap.range W_B.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine Submodule.span_le.mpr ?_ (hcyc₁ y)
    rintro _ ⟨⟨k, c⟩, rfl⟩
    dsimp only
    have hpure_e : (pureProj ξ).mulVec (Pi.single c (1 : ℂ)) = star (ξ c) • ξ := by
      ext b
      dsimp only [pureProj, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single c]
      · simp [mul_comm]
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
    rw [hpure_e, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (hpow_in_range k)
  have hWB_det_ne : W_B.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hrn := LinearMap.finrank_range_add_finrank_ker W_B.mulVecLin
    rw [hWB_range_top, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrn
    have hk0 : Module.finrank ℂ (LinearMap.ker W_B.mulVecLin) = 0 := by omega
    have hker_bot : LinearMap.ker W_B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk0
    have hc_mem : c ∈ LinearMap.ker W_B.mulVecLin := hc0
    rw [hker_bot, Submodule.mem_bot] at hc_mem
    exact hc_ne hc_mem
  have hU_WB : IsUnit W_B.det := isUnit_iff_ne_zero.mpr hWB_det_ne
  let W_inv : Matrix (Fin 4) (Fin 4) ℂ := W_B⁻¹
  have hWB_mul_inv : W_B * W_inv = 1 := Matrix.mul_nonsing_inv W_B hU_WB
  have hWinv_mul : W_inv * W_B = 1 := Matrix.nonsing_inv_mul W_B hU_WB
  have hWinv_ξ : W_inv.mulVec ξ = Pi.single (3 : Fin 4) 1 := by
    have h1 : W_B.mulVec (Pi.single (3 : Fin 4) (1 : ℂ)) = ξ := by
      ext i
      dsimp only [W_B, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (3 : Fin 4)]
      · dsimp only [wCol, w₃]; simp
      · intro x _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 3))
    calc W_inv.mulVec ξ
        = (W_inv * W_B).mulVec (Pi.single 3 1) := by rw [← h1, Matrix.mulVec_mulVec]
      _ = Pi.single 3 1 := by rw [hWinv_mul, Matrix.one_mulVec]
  -- Step 4: Construct `K₅, K₅_inv ∈ GL_5(ℂ)` and verify `τ_H = hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ`!
  let dVec : Fin 4 → ℂ := ![0, d₁, d₂, d₃]
  let dRowWinv : Fin 4 → ℂ := fun j => ∑ m : Fin 4, dVec m * W_inv m j
  let K₅ : Matrix (Fin 5) (Fin 5) ℂ :=
    Fin.lastCases
      (Fin.lastCases 1 dRowWinv)
      (fun i => Fin.lastCases 0 (fun j => W_inv i j))
  let K₅_inv : Matrix (Fin 5) (Fin 5) ℂ :=
    Fin.lastCases
      (Fin.lastCases 1 (fun j => -dVec j))
      (fun i => Fin.lastCases 0 (fun j => W_B i j))
  have hK₅_mul : K₅ * K₅_inv = 1 := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) k <;> refine Fin.lastCases ?_ (fun j => ?_) l
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
        Finset.sum_const_zero, mul_one, zero_add, Matrix.one_apply, ↓reduceIte]
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul,
        Matrix.one_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
      have h1 : (∑ x : Fin 4, dRowWinv x * W_B x j) = dVec j := by
        dsimp [dRowWinv]
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ∑ m : Fin 4, ∑ x : Fin 4, dVec m * W_inv m x * W_B x j
            = ∑ m : Fin 4, dVec m * (W_inv * W_B) m j := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ = dVec j := by
                rw [hWinv_mul]
                simp [Matrix.one_apply]
      rw [h1]; ring
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, Fin.castSucc_ne_last i, ↓reduceIte]
    · have hij := congr_fun (congr_fun hWinv_mul i) j
      simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero,
        Matrix.one_apply, Fin.castSucc_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  have hK₅_inv_mul : K₅_inv * K₅ = 1 := by
    ext k l
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) k <;> refine Fin.lastCases ?_ (fun j => ?_) l
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero,
        Finset.sum_const_zero, mul_one, zero_add, Matrix.one_apply, ↓reduceIte]
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, neg_mul,
        Finset.sum_neg_distrib, Matrix.one_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
      dsimp [dRowWinv]; ring
    · simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, Fin.castSucc_ne_last i, ↓reduceIte]
    · have hij := congr_fun (congr_fun hWB_mul_inv i) j
      simp only [K₅, K₅_inv, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero,
        Matrix.one_apply, Fin.castSucc_inj]
      simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  -- Key shift relation: for `b, j : Fin 4`, `K₅ b.succ j.castSucc = (W_inv * B_t) b j`
  -- and `K₅ b.succ (Fin.last 4) = Pi.single 3 1 b`!
  have hK₅_succ_last : ∀ b : Fin 4,
      K₅ b.succ (Fin.last 4) = (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) b := by
    intro b; fin_cases b <;> rfl
  have hK₅_succ_cast : ∀ b j : Fin 4, K₅ b.succ j.castSucc = (W_inv * B_t) b j := by
    let M₁ : Matrix (Fin 4) (Fin 4) ℂ := fun b j => K₅ b.succ j.castSucc
    suffices hM : M₁ = W_inv * B_t from fun b j => congr_fun (congr_fun hM b) j
    have hMW : M₁ * W_B = W_inv * B_t * W_B := by
      ext b c
      have hRHS : (W_inv * B_t * W_B) b c = (W_inv.mulVec (B_t.mulVec (wCol c))) b := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        dsimp only [W_B]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hRHS]
      have he_col : ∀ m : Fin 4, W_inv.mulVec (wCol m) = Pi.single m 1 := by
        intro m
        have hm : W_B.mulVec (Pi.single m (1 : ℂ)) = wCol m := by
          ext x
          dsimp only [W_B, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single m]
          · simp
          · intro y _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ m))
        calc W_inv.mulVec (wCol m)
            = (W_inv * W_B).mulVec (Pi.single m 1) := by rw [← hm, Matrix.mulVec_mulVec]
          _ = Pi.single m 1 := by rw [hWinv_mul, Matrix.one_mulVec]
      have hw₀_eq : w₀ = wCol 0 := rfl
      have hw₁_eq : w₁ = wCol 1 := rfl
      have hw₂_eq : w₂ = wCol 2 := rfl
      have hw₃_eq : w₃ = wCol 3 := rfl
      have hM₁_0 : ∀ y : Fin 4, (M₁ * W_B) ⟨0, by decide⟩ y = (W_inv * W_B) 1 y := fun y => by
        rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
      have hM₁_1 : ∀ y : Fin 4, (M₁ * W_B) ⟨1, by decide⟩ y = (W_inv * W_B) 2 y := fun y => by
        rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
      have hM₁_2 : ∀ y : Fin 4, (M₁ * W_B) ⟨2, by decide⟩ y = (W_inv * W_B) 3 y := fun y => by
        rw [Matrix.mul_apply, Matrix.mul_apply]; rfl
      fin_cases c
      · -- `c = 0`: `B_t w₀ = 0`, while `(M₁ * W_B) b 0 = 0`!
        dsimp only
        change (M₁ * W_B) b 0 = (W_inv.mulVec (B_t.mulVec w₀)) b
        rw [hBw₀, Matrix.mulVec_zero, Pi.zero_apply]
        fin_cases b <;> dsimp only
        · rw [hM₁_0 0, hWinv_mul]; rfl
        · rw [hM₁_1 0, hWinv_mul]; rfl
        · rw [hM₁_2 0, hWinv_mul]; rfl
        · change ∑ x : Fin 4, dRowWinv x * W_B x 0 = 0
          dsimp [dRowWinv]
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          calc ∑ m : Fin 4, ∑ x : Fin 4, dVec m * W_inv m x * W_B x 0
              = ∑ m : Fin 4, dVec m * (W_inv * W_B) m 0 := by
                  refine Finset.sum_congr rfl fun m _ => by
                    rw [Matrix.mul_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => by ring
            _ = 0 := by rw [hWinv_mul]; dsimp only [dVec]; simp [Matrix.one_apply]
      · -- `c = 1`: `B_t w₁ = w₀ + d₁ w₃`
        dsimp only
        change (M₁ * W_B) b 1 = (W_inv.mulVec (B_t.mulVec w₁)) b
        rw [hBw₁, Matrix.mulVec_add, Matrix.mulVec_smul, hw₀_eq, hw₃_eq, he_col 0, he_col 3]
        fin_cases b <;> dsimp only
        · rw [hM₁_0 1, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_1 1, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_2 1, hWinv_mul]; simp [Matrix.one_apply]
        · change ∑ x : Fin 4, dRowWinv x * W_B x 1 =
            ((Pi.single (0 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) +
              d₁ • (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ)) 3
          dsimp [dRowWinv]
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          calc ∑ m : Fin 4, ∑ x : Fin 4, dVec m * W_inv m x * W_B x 1
              = ∑ m : Fin 4, dVec m * (W_inv * W_B) m 1 := by
                  refine Finset.sum_congr rfl fun m _ => by
                    rw [Matrix.mul_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => by ring
            _ = d₁ := by rw [hWinv_mul]; dsimp only [dVec]; simp [Matrix.one_apply]
            _ = _ := by simp
      · -- `c = 2`: `B_t w₂ = w₁ + d₂ w₃`
        dsimp only
        change (M₁ * W_B) b 2 = (W_inv.mulVec (B_t.mulVec w₂)) b
        rw [hBw₂, Matrix.mulVec_add, Matrix.mulVec_smul, hw₁_eq, hw₃_eq, he_col 1, he_col 3]
        fin_cases b <;> dsimp only
        · rw [hM₁_0 2, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_1 2, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_2 2, hWinv_mul]; simp [Matrix.one_apply]
        · change ∑ x : Fin 4, dRowWinv x * W_B x 2 =
            ((Pi.single (1 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) +
              d₂ • (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ)) 3
          dsimp [dRowWinv]
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          calc ∑ m : Fin 4, ∑ x : Fin 4, dVec m * W_inv m x * W_B x 2
              = ∑ m : Fin 4, dVec m * (W_inv * W_B) m 2 := by
                  refine Finset.sum_congr rfl fun m _ => by
                    rw [Matrix.mul_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => by ring
            _ = d₂ := by rw [hWinv_mul]; dsimp only [dVec]; simp [Matrix.one_apply]
            _ = _ := by simp
      · -- `c = 3`: `B_t w₃ = w₂ + d₃ w₃`
        dsimp only
        change (M₁ * W_B) b 3 = (W_inv.mulVec (B_t.mulVec w₃)) b
        rw [hBw₃, Matrix.mulVec_add, Matrix.mulVec_smul, hw₂_eq, hw₃_eq, he_col 2, he_col 3]
        fin_cases b <;> dsimp only
        · rw [hM₁_0 3, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_1 3, hWinv_mul]; simp [Matrix.one_apply]
        · rw [hM₁_2 3, hWinv_mul]; simp [Matrix.one_apply]
        · change ∑ x : Fin 4, dRowWinv x * W_B x 3 =
            ((Pi.single (2 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) +
              d₃ • (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ)) 3
          dsimp [dRowWinv]
          simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          calc ∑ m : Fin 4, ∑ x : Fin 4, dVec m * W_inv m x * W_B x 3
              = ∑ m : Fin 4, dVec m * (W_inv * W_B) m 3 := by
                  refine Finset.sum_congr rfl fun m _ => by
                    rw [Matrix.mul_apply, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ => by ring
            _ = d₃ := by rw [hWinv_mul]; dsimp only [dVec]; simp [Matrix.one_apply]
            _ = _ := by simp
    calc M₁ = (M₁ * W_B) * W_inv := by rw [Matrix.mul_assoc, hWB_mul_inv, Matrix.mul_one]
      _ = W_inv * B_t := by rw [hMW, Matrix.mul_assoc, hWB_mul_inv, Matrix.mul_one]
  let P_swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hPswap_mul : P_swap * P_swap = 1 := by
    ext i j; dsimp only [P_swap]; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  let A_loc : Matrix (Fin 2) (Fin 2) ℂ := P_swap * A₁
  let A_inv : Matrix (Fin 2) (Fin 2) ℂ := A₁_inv * P_swap
  let B_loc : Matrix (Fin 4) (Fin 4) ℂ := W_inv * R₀
  let B_inv : Matrix (Fin 4) (Fin 4) ℂ := S₀ * W_B
  have hA_mul : A_loc * A_inv = 1 := by
    dsimp [A_loc, A_inv]
    calc P_swap * A₁ * (A₁_inv * P_swap)
        = P_swap * (A₁ * A₁_inv) * P_swap := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA₁_mul, Matrix.mul_one, hPswap_mul]
  have hA_inv_mul : A_inv * A_loc = 1 := by
    dsimp [A_inv, A_loc]
    calc A₁_inv * P_swap * (P_swap * A₁)
        = A₁_inv * (P_swap * P_swap) * A₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPswap_mul, Matrix.mul_one, hA₁_inv_mul]
  have hB_mul : B_loc * B_inv = 1 := by
    dsimp [B_loc, B_inv]
    calc W_inv * R₀ * (S₀ * W_B)
        = W_inv * (R₀ * S₀) * W_B := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR₀S₀, Matrix.mul_one, hWinv_mul]
  have hB_inv_mul : B_inv * B_loc = 1 := by
    dsimp [B_inv, B_loc]
    calc S₀ * W_B * (W_inv * R₀)
        = S₀ * (W_B * W_inv) * R₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hWB_mul_inv, Matrix.mul_one, hS₀R₀]
  refine ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv,
    hA_mul, hA_inv_mul, hB_mul, hB_inv_mul, hK₅_mul, hK₅_inv_mul, ?_⟩
  -- Factor `localCongruence A_loc B_loc τ = localCongruence P_swap W_inv τ₁` and check all 4 blocks!
  have hcong_eq : localCongruence A_loc B_loc τ = localCongruence P_swap W_inv τ₁ := by
    dsimp [τ₁, τ_c, A_loc, B_loc, localCongruence]
    have hK1 : kroneckerMap A₁ (1 : Matrix (Fin 4) (Fin 4) ℂ) * kroneckerMap 1 R₀ =
        kroneckerMap A₁ R₀ := by rw [kroneckerMap_mul, Matrix.mul_one, Matrix.one_mul]
    have hK2 : kroneckerMap P_swap W_inv * kroneckerMap A₁ R₀ =
        kroneckerMap (P_swap * A₁) (W_inv * R₀) := by rw [kroneckerMap_mul]
    calc kroneckerMap (P_swap * A₁) (W_inv * R₀) * τ * (kroneckerMap (P_swap * A₁) (W_inv * R₀))ᴴ
        = (kroneckerMap P_swap W_inv * (kroneckerMap A₁ 1 * kroneckerMap 1 R₀)) * τ *
            (kroneckerMap P_swap W_inv * (kroneckerMap A₁ 1 * kroneckerMap 1 R₀))ᴴ := by
            rw [hK1, hK2]
      _ = kroneckerMap P_swap W_inv *
            (kroneckerMap A₁ 1 * (kroneckerMap 1 R₀ * τ * (kroneckerMap 1 R₀)ᴴ) *
              (kroneckerMap A₁ 1)ᴴ) *
            (kroneckerMap P_swap W_inv)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hcong_eq]
  have hRHS_entry : ∀ (i j : Fin 2) (b c : Fin 4),
      (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ) (i, b) (j, c) =
        (K₅ * K₅ᴴ) (if i = 0 then b.castSucc else b.succ)
          (if j = 0 then c.castSucc else c.succ) := by
    intro i j b c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hankelEmbed24]
    fin_cases i <;> fin_cases j <;> simp
  have hLHS_swap : ∀ (i j : Fin 2) (b c : Fin 4),
      (localCongruence P_swap W_inv τ₁) (i, b) (j, c) =
        (W_inv * bobBlock24 τ₁ (1 - i) (1 - j) * W_invᴴ) b c := by
    intro i j b c
    dsimp only [localCongruence, P_swap]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      kroneckerMap_apply, Matrix.conjTranspose_apply]
    unfold bobBlock24
    fin_cases i <;> fin_cases j <;>
      simp [Finset.sum_mul, mul_assoc]
  ext ⟨i, b⟩ ⟨j, c⟩
  rw [hLHS_swap i j b c, hRHS_entry i j b c]
  fin_cases i <;> fin_cases j
  · -- `(0, 0)` block: `W_inv * 1 * W_invᴴ = (K₅ * K₅ᴴ) b.castSucc c.castSucc`
    change (W_inv * bobBlock24 τ₁ 1 1 * W_invᴴ) b c = (K₅ * K₅ᴴ) b.castSucc c.castSucc
    rw [hτ₁_11, Matrix.mul_one, Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast0 : K₅ b.castSucc (Fin.last 4) = 0 := by
      dsimp only [K₅]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hlast0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    dsimp only [K₅]
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  · -- `(0, 1)` block: `W_inv * B_tᴴ * W_invᴴ = (K₅ * K₅ᴴ) b.castSucc c.succ`
    change (W_inv * bobBlock24 τ₁ 1 0 * W_invᴴ) b c = (K₅ * K₅ᴴ) b.castSucc c.succ
    rw [hτ₁_10]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast0 : K₅ b.castSucc (Fin.last 4) = 0 := by
      dsimp only [K₅]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hlast0, zero_mul, add_zero]
    have h1 : W_inv * B_tᴴ * W_invᴴ = W_inv * (W_inv * B_t)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hK₅_succ_cast c m]
    dsimp only [K₅]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  · -- `(1, 0)` block: `W_inv * B_t * W_invᴴ = (K₅ * K₅ᴴ) b.succ c.castSucc`
    change (W_inv * bobBlock24 τ₁ 0 1 * W_invᴴ) b c = (K₅ * K₅ᴴ) b.succ c.castSucc
    rw [hτ₁_01, Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have hlast0 : (K₅ᴴ) (Fin.last 4) c.castSucc = 0 := by
      rw [Matrix.conjTranspose_apply]; dsimp only [K₅]
      rw [Fin.lastCases_castSucc, Fin.lastCases_last, star_zero]
    rw [hlast0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hK₅_succ_cast b m, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    dsimp only [K₅]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  · -- `(1, 1)` block: `W_inv * (B_t * B_tᴴ + pureProj ξ) * W_invᴴ = (K₅ * K₅ᴴ) b.succ c.succ`
    change (W_inv * bobBlock24 τ₁ 0 0 * W_invᴴ) b c = (K₅ * K₅ᴴ) b.succ c.succ
    rw [hτ₁_00, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    have h1 : W_inv * (B_t * B_tᴴ) * W_invᴴ = (W_inv * B_t) * (W_inv * B_t)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have h2 : (W_inv * pureProj ξ * W_invᴴ) b c =
        (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) b *
          star ((Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) c) := by
      rw [← hWinv_ξ]
      simp only [Matrix.mul_apply, pureProj, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [h1, h2]
    conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    congr 1
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
        hK₅_succ_cast b m, hK₅_succ_cast c m]
    · rw [Matrix.conjTranspose_apply, hK₅_succ_last b, hK₅_succ_last c]

/-! ### Section 4: Universal `r² > 16(8 - s)` birank convex splitting & Hankel / Co-Hankel master reduction -/

/-- Explicit left inverse of `hankelEmbed24` (`hankelLeftInv24 * hankelEmbed24 = 1`). -/
def hankelLeftInv24 : Matrix (Fin 5) (Fin 2 × Fin 4) ℂ :=
  fun k q =>
    if k = 4 then (if q = ((1 : Fin 2), (3 : Fin 4)) then 1 else 0)
    else (if q.1 = 0 ∧ q.2.val = k.val then 1 else 0)

theorem hankelLeftInv24_mul_hankelEmbed24 :
    hankelLeftInv24 * hankelEmbed24 = (1 : Matrix (Fin 5) (Fin 5) ℂ) := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [hankelLeftInv24, hankelEmbed24, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_four]

private def realParamToHermFun (r : ℕ) (X : Fin r × Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j =>
    if i = j then (X (i, i) : ℂ)
    else if i < j then (X (i, j) : ℂ) + (X (j, i) : ℂ) * Complex.I
    else (X (j, i) : ℂ) - (X (i, j) : ℂ) * Complex.I

/-- `ℝ`-linear bijection from `Fin r × Fin r → ℝ` (`finrank = r²`) onto `r × r` complex Hermitian matrices. -/
private def realParamToHerm (r : ℕ) :
    (Fin r × Fin r → ℝ) →ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun := realParamToHermFun r
  map_add' X Y := by
    ext i j
    by_cases h1 : i = j
    · simp [realParamToHermFun, h1, Matrix.add_apply]
    · by_cases h2 : i < j <;> simp [realParamToHermFun, h1, h2, Matrix.add_apply] <;> ring
  map_smul' c X := by
    ext i j
    by_cases h1 : i = j
    · simp [realParamToHermFun, h1, Matrix.smul_apply, Complex.real_smul]
    · by_cases h2 : i < j <;>
        simp [realParamToHermFun, h1, h2, Matrix.smul_apply, Complex.real_smul] <;> ring

private theorem isHermitian_realParamToHerm {r : ℕ} (X : Fin r × Fin r → ℝ) :
    (realParamToHerm r X).IsHermitian := by
  ext i j
  change star (realParamToHermFun r X j i) = realParamToHermFun r X i j
  dsimp [realParamToHermFun]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne_ji : ¬ j = i := ne_of_gt hij
    have hnot_ji : ¬ j < i := not_lt.mpr (le_of_lt hij)
    have hne_ij : ¬ i = j := ne_of_lt hij
    simp only [hne_ji, hnot_ji, hne_ij, hij, ↓reduceIte,
      map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · simp
  · have hne_ji : ¬ j = i := ne_of_lt hji
    have hne_ij : ¬ i = j := ne_of_gt hji
    have hnot_ij : ¬ i < j := not_lt.mpr (le_of_lt hji)
    simp only [hne_ji, hji, hne_ij, hnot_ij, ↓reduceIte,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

private theorem realParamToHerm_eq_zero_iff {r : ℕ} (X : Fin r × Fin r → ℝ) :
    realParamToHerm r X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    ext ⟨i, j⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h : realParamToHermFun r X i j = 0 := congr_fun (congr_fun h0 i) j
      have hne : ¬ i = j := ne_of_lt hij
      simp only [realParamToHermFun, hne, hij, ↓reduceIte] at h
      have hre := congrArg Complex.re h
      simpa using hre
    · have h : realParamToHermFun r X i i = 0 := congr_fun (congr_fun h0 i) i
      simp only [realParamToHermFun, ↓reduceIte] at h
      exact Complex.ofReal_eq_zero.mp h
    · have h : realParamToHermFun r X j i = 0 := congr_fun (congr_fun h0 j) i
      have hne : ¬ j = i := ne_of_lt hji
      simp only [realParamToHermFun, hne, hji, ↓reduceIte] at h
      have him := congrArg Complex.im h
      simpa using him
  · rintro rfl; exact map_zero _

/-- Hermitian perturbation lemma: if `A` is PSD, `B` is Hermitian (possibly indefinite), and
`ker(A) ⊆ ker(B)`, then `A - ε • B` is PSD for some `ε > 0`. -/
theorem exists_pos_smul_sub_posSemidef_of_isHermitian_ker_subset
    {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hker : ∀ x : α → ℂ, A.mulVec x = 0 → B.mulVec x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A - (ε : ℂ) • B).PosSemidef := by
  classical
  let U_B : Matrix α α ℂ := (hB.eigenvectorUnitary : Matrix α α ℂ)
  let e_B : α → ℝ := hB.eigenvalues
  have hspec_B : B = U_B * Matrix.diagonal (RCLike.ofReal ∘ e_B) * U_Bᴴ := by
    have h := hB.spectral_theorem
    simpa [U_B, e_B, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let d_pos : α → ℂ := fun i => ((max (e_B i) 0 : ℝ) : ℂ)
  let B_pos : Matrix α α ℂ := U_B * Matrix.diagonal d_pos * U_Bᴴ
  have hBpos_psd : B_pos.PosSemidef := by
    have hdiag : (Matrix.diagonal d_pos).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact Complex.nonneg_iff.mpr ⟨le_max_right _ _, by simp [d_pos]⟩
    exact hdiag.mul_mul_conjTranspose_same U_B
  have hBpos_sub : (B_pos - B).PosSemidef := by
    have hdiff : B_pos - B =
        U_B * Matrix.diagonal (fun i => ((max (e_B i) 0 - e_B i : ℝ) : ℂ)) * U_Bᴴ := by
      dsimp [B_pos]; rw [hspec_B, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij, d_pos, Matrix.diagonal]
    rw [hdiff]
    have hdiag : (Matrix.diagonal (fun i : α => ((max (e_B i) 0 - e_B i : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (le_max_left _ _), by simp⟩
    exact hdiag.mul_mul_conjTranspose_same U_B
  have hUhU_B : U_Bᴴ * U_B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB.eigenvectorUnitary.2
  have hker_pos : ∀ x : α → ℂ, A.mulVec x = 0 → B_pos.mulVec x = 0 := by
    intro x hx
    have hBx : B.mulVec x = 0 := hker x hx
    have h1 : (U_Bᴴ * B).mulVec x = 0 := by rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
    have hUB : U_Bᴴ * B = Matrix.diagonal (RCLike.ofReal ∘ e_B) * U_Bᴴ := by
      rw [hspec_B, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU_B, Matrix.one_mul]
    rw [hUB, ← Matrix.mulVec_mulVec] at h1
    have hd0 : (Matrix.diagonal d_pos).mulVec (U_Bᴴ.mulVec x) = 0 := by
      ext i
      rw [Matrix.mulVec_diagonal]
      dsimp [d_pos]
      by_cases hi : e_B i ≤ 0
      · rw [max_eq_right hi]; simp
      · push Not at hi
        have h2 := congr_fun h1 i
        rw [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at h2
        have hne : (e_B i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hi)
        have h0 : (U_Bᴴ.mulVec x) i = 0 := (mul_eq_zero.mp h2).resolve_left hne
        rw [h0, mul_zero]
    dsimp [B_pos]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd0, Matrix.mulVec_zero]
  obtain ⟨ε, hε_pos, hsub_pos⟩ :=
    exists_pos_smul_sub_posSemidef_of_ker_subset hA hBpos_psd hker_pos
  refine ⟨ε, hε_pos, ?_⟩
  have heq : A - (ε : ℂ) • B = (A - (ε : ℂ) • B_pos) + (ε : ℂ) • (B_pos - B) := by
    rw [smul_sub]; abel
  rw [heq]
  exact hsub_pos.add (hBpos_sub.smul (Complex.nonneg_iff.mpr ⟨by simp [le_of_lt hε_pos], by simp⟩))

private theorem partialTransposeB_sub_smul
    (A B : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (c : ℂ) :
    partialTransposeB (A - c • B) = partialTransposeB A - c • partialTransposeB B := by
  ext ⟨i, b⟩ ⟨j, d⟩
  simp [partialTransposeB]

private theorem posSemidef_iff_dotProduct_re_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ x : α → ℂ, 0 ≤ (star x ⬝ᵥ H.mulVec x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h x => (Complex.nonneg_iff.mp (h.2 x)).1, fun h => ⟨hH, fun x => ?_⟩⟩
  exact Complex.nonneg_iff.mpr ⟨h x, (star_dotProduct_mulVec_im_eq_zero_of_isHermitian hH x).symm⟩

private theorem posSemidef_sub_of_le_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} {a b : ℝ}
    (hA : A.PosSemidef) (hAb : (A - (b : ℂ) • B).PosSemidef)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (A - (a : ℂ) • B).PosSemidef := by
  have hEq : A - (a : ℂ) • B =
      ((1 - a / b : ℝ) : ℂ) • A + ((a / b : ℝ) : ℂ) • (A - (b : ℂ) • B) := by
    have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
    push_cast; rw [smul_sub, smul_smul]
    have hmul : (a : ℂ) / (b : ℂ) * (b : ℂ) = (a : ℂ) := div_mul_cancel₀ _ hb_c
    rw [hmul, sub_smul, one_smul]; abel
  rw [hEq]
  have h1_nn : 0 ≤ 1 - a / b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
  have h2_nn : 0 ≤ a / b := div_nonneg ha (le_of_lt hb)
  exact (hA.smul (Complex.nonneg_iff.mpr ⟨by simp [h1_nn], by simp⟩)).add
    (hAb.smul (Complex.nonneg_iff.mpr ⟨by simp [h2_nn], by simp⟩))

/-- Maximum admissible PPT boundary step along a nonzero traceless Hermitian perturbation `Δ`
annihilating `ker(partialTransposeB τ)`: strictly drops either `rank` below `r` or `ptRank` below `s`
while keeping `(rank, ptRank) ≤ (r, s)`. -/
private theorem exists_max_ppt_ray_perturbation {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (hs_eq : posEigCount hPPT.2.isHermitian = s)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ) (hFF : F * Fᴴ = τ)
    {Δ : Matrix (Fin r) (Fin r) ℂ} (hΔ_herm : Δ.IsHermitian)
    (hΔ_tr : Δ.trace.re = 0) (hΔ_ne : Δ ≠ 0)
    (hΔ_ker : ∀ x : Fin 2 × Fin 4 → ℂ,
      (partialTransposeB τ).mulVec x = 0 → (partialTransposeB (F * Δ * Fᴴ)).mulVec x = 0) :
    ∃ t_star : ℝ, 0 < t_star ∧
      let τ' := F * (1 - (t_star : ℂ) • Δ) * Fᴴ
      IsPPT τ' ∧
      HasOperatorRankAtMost r τ' ∧
      HasOperatorRankAtMost s (partialTransposeB τ') ∧
      (HasOperatorRankAtMost (r - 1) τ' ∨ HasOperatorRankAtMost (s - 1) (partialTransposeB τ')) := by
  classical
  let _ := hr
  let _ := hs
  let M_pt : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := partialTransposeB (F * Δ * Fᴴ)
  have hFΔ_herm : (F * Δ * Fᴴ).IsHermitian := by
    change (F * Δ * Fᴴ)ᴴ = F * Δ * Fᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hΔ_herm.eq, Matrix.mul_assoc]
  have hMpt_herm : M_pt.IsHermitian := partialTransposeB_isHermitian hFΔ_herm
  have hpt_lin : ∀ t : ℝ,
      partialTransposeB (F * (1 - (t : ℂ) • Δ) * Fᴴ) = partialTransposeB τ - (t : ℂ) • M_pt := by
    intro t
    have h1 : F * (1 - (t : ℂ) • Δ) * Fᴴ = τ - (t : ℂ) • (F * Δ * Fᴴ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hFF, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, partialTransposeB_sub_smul]
  -- Step 1: Extract a strictly positive eigenvalue `e_Δ i_pos > 0` of traceless nonzero `Δ`:
  let U_Δ : Matrix (Fin r) (Fin r) ℂ := (hΔ_herm.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_Δ : Fin r → ℝ := hΔ_herm.eigenvalues
  have hUhU_Δ : U_Δᴴ * U_Δ = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔ_herm.eigenvectorUnitary.2
  have hspec_Δ : Δ = U_Δ * Matrix.diagonal (RCLike.ofReal ∘ e_Δ) * U_Δᴴ := by
    have h := hΔ_herm.spectral_theorem
    simpa [U_Δ, e_Δ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have htr_e : ∑ i : Fin r, e_Δ i = 0 := by
    have h1 : Δ.trace = (Matrix.diagonal (RCLike.ofReal ∘ e_Δ)).trace := by
      calc Δ.trace = ((U_Δ * Matrix.diagonal (RCLike.ofReal ∘ e_Δ)) * U_Δᴴ).trace := by
            rw [← hspec_Δ]
        _ = (U_Δᴴ * (U_Δ * Matrix.diagonal (RCLike.ofReal ∘ e_Δ))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (RCLike.ofReal ∘ e_Δ)).trace := by
            rw [← Matrix.mul_assoc, hUhU_Δ, Matrix.one_mul]
    have hre := congrArg Complex.re h1
    rw [hΔ_tr] at hre
    simpa [Matrix.trace, Matrix.diag] using hre.symm
  have hex_pos : ∃ i : Fin r, 0 < e_Δ i := by
    by_contra hno; push Not at hno
    apply hΔ_ne
    have hsum_neg : ∑ i : Fin r, (-e_Δ i) = 0 := by
      rw [Finset.sum_neg_distrib, htr_e, neg_zero]
    have hall0 : ∀ i : Fin r, e_Δ i = 0 := by
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.mpr (hno j)).mp
        hsum_neg i (Finset.mem_univ i)
      linarith
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ e_Δ) = (0 : Matrix (Fin r) (Fin r) ℂ) := by
      ext i j; simp [Matrix.diagonal, hall0]
    rw [hspec_Δ, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i_pos, hi_pos⟩ := hex_pos
  let v_pos : Fin r → ℂ := U_Δ.mulVec (Pi.single i_pos 1)
  have hadj_dot_r : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r → ℂ),
      star u ⬝ᵥ (Mᴴ.mulVec v) = star (M.mulVec u) ⬝ᵥ v := by
    intro M u v
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hv_norm1 : (star v_pos ⬝ᵥ v_pos).re = 1 := by
    have h1 : star v_pos ⬝ᵥ v_pos =
        star (Pi.single i_pos (1 : ℂ)) ⬝ᵥ (U_Δᴴ * U_Δ).mulVec (Pi.single i_pos 1) := by
      dsimp [v_pos]
      rw [← hadj_dot_r U_Δ (Pi.single i_pos 1) (U_Δ.mulVec (Pi.single i_pos 1)),
        Matrix.mulVec_mulVec]
    rw [hUhU_Δ, Matrix.one_mulVec] at h1
    rw [h1]
    have h2 : star (Pi.single i_pos (1 : ℂ)) ⬝ᵥ (Pi.single i_pos (1 : ℂ) : Fin r → ℂ) = 1 := by
      rw [dotProduct, Finset.sum_eq_single i_pos]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i_pos))
    rw [h2]; simp
  have hv_eig : Δ.mulVec v_pos = (e_Δ i_pos : ℂ) • v_pos := by
    have hΔU : Δ * U_Δ = U_Δ * Matrix.diagonal (RCLike.ofReal ∘ e_Δ) := by
      rw [hspec_Δ, Matrix.mul_assoc, hUhU_Δ, Matrix.mul_one]
    dsimp only [v_pos]
    rw [Matrix.mulVec_mulVec, hΔU, ← Matrix.mulVec_mulVec]
    have hds : (Matrix.diagonal (RCLike.ofReal ∘ e_Δ)).mulVec (Pi.single i_pos (1 : ℂ)) =
        (e_Δ i_pos : ℂ) • Pi.single i_pos 1 := by
      ext j; rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i_pos <;> simp [hj]
    rw [hds, Matrix.mulVec_smul]
  -- Step 2: Compact closed admissible interval `S_adm`:
  let S_adm : Set ℝ :=
    {t : ℝ | 0 ≤ t ∧ (1 - (t : ℂ) • Δ).PosSemidef ∧ (partialTransposeB τ - (t : ℂ) • M_pt).PosSemidef}
  have h1_herm : ∀ t : ℝ, (1 - (t : ℂ) • Δ).IsHermitian := fun t =>
    Matrix.isHermitian_one.sub (isHermitian_real_smul hΔ_herm t)
  have h2_herm : ∀ t : ℝ, (partialTransposeB τ - (t : ℂ) • M_pt).IsHermitian := fun t =>
    hPPT.2.isHermitian.sub (isHermitian_real_smul hMpt_herm t)
  have hS_closed : IsClosed S_adm := by
    have hEq : S_adm =
        {t : ℝ | 0 ≤ t} ∩
        (⋂ z : Fin r → ℂ, {t : ℝ | 0 ≤ (star z ⬝ᵥ z).re - t * (star z ⬝ᵥ Δ.mulVec z).re}) ∩
        (⋂ x : Fin 2 × Fin 4 → ℂ,
          {t : ℝ | 0 ≤ (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re - t * (star x ⬝ᵥ M_pt.mulVec x).re}) := by
      ext t
      simp only [S_adm, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter,
        posSemidef_iff_dotProduct_re_nonneg (h1_herm t),
        posSemidef_iff_dotProduct_re_nonneg (h2_herm t)]
      have hlin1 : ∀ z : Fin r → ℂ,
          (star z ⬝ᵥ (1 - (t : ℂ) • Δ).mulVec z).re = (star z ⬝ᵥ z).re - t * (star z ⬝ᵥ Δ.mulVec z).re := by
        intro z
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have hlin2 : ∀ x : Fin 2 × Fin 4 → ℂ,
          (star x ⬝ᵥ (partialTransposeB τ - (t : ℂ) • M_pt).mulVec x).re =
            (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re - t * (star x ⬝ᵥ M_pt.mulVec x).re := by
        intro x
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp only [hlin1, hlin2, and_assoc]
    rw [hEq]
    refine (isClosed_Ici.inter (isClosed_iInter fun z => ?_)).inter (isClosed_iInter fun x => ?_)
    · exact isClosed_Ici.preimage (continuous_const.sub (continuous_id.mul continuous_const))
    · exact isClosed_Ici.preimage (continuous_const.sub (continuous_id.mul continuous_const))
  have h0_mem : (0 : ℝ) ∈ S_adm := by
    refine ⟨le_rfl, ?_, ?_⟩
    · simp [Matrix.PosSemidef.one]
    · simpa using hPPT.2
  have hS_bdd : BddAbove S_adm := by
    refine ⟨1 / e_Δ i_pos, fun t ht => ?_⟩
    have hq := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ht.2.1).2 v_pos)).1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv_eig, smul_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, hv_norm1, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv_norm1, mul_one] at hq
    exact (le_div_iff₀ hi_pos).mpr (by linarith)
  -- Strict positivity `0 < sSup S_adm`:
  obtain ⟨ε₁, hε₁_pos, hε₁_psd⟩ :=
    exists_pos_smul_sub_posSemidef_of_isHermitian_ker_subset Matrix.PosSemidef.one hΔ_herm
      (fun z hz => by rw [Matrix.one_mulVec] at hz; rw [hz, Matrix.mulVec_zero])
  obtain ⟨ε₂, hε₂_pos, hε₂_psd⟩ :=
    exists_pos_smul_sub_posSemidef_of_isHermitian_ker_subset hPPT.2 hMpt_herm hΔ_ker
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
  have hε₀_mem : ε₀ ∈ S_adm :=
    ⟨le_of_lt hε₀_pos,
     posSemidef_sub_of_le_posSemidef Matrix.PosSemidef.one hε₁_psd (le_of_lt hε₀_pos) (min_le_left _ _) hε₁_pos,
     posSemidef_sub_of_le_posSemidef hPPT.2 hε₂_psd (le_of_lt hε₀_pos) (min_le_right _ _) hε₂_pos⟩
  let t_star : ℝ := sSup S_adm
  have ht_pos : 0 < t_star := lt_of_lt_of_le hε₀_pos (le_csSup hS_bdd hε₀_mem)
  have ht_mem : t_star ∈ S_adm := hS_closed.csSup_mem ⟨0, h0_mem⟩ hS_bdd
  let A_star : Matrix (Fin r) (Fin r) ℂ := 1 - (t_star : ℂ) • Δ
  let τ' : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := F * A_star * Fᴴ
  have hA_psd : A_star.PosSemidef := ht_mem.2.1
  have hB_psd : (partialTransposeB τ').PosSemidef := by
    dsimp only [τ', A_star]; rw [hpt_lin t_star]; exact ht_mem.2.2
  have hP' : IsPPT τ' := ⟨hA_psd.mul_mul_conjTranspose_same F, hB_psd⟩
  have hr_τ' : HasOperatorRankAtMost r τ' := by
    have hpe : posEigCount hA_psd.isHermitian ≤ r := by
      simpa [posEigCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin r => 0 < _)
    exact hasOperatorRankAtMost_mul_mul_conjTranspose F
      (hasOperatorRankAtMost_of_posEigCount_le hA_psd hpe)
  have hker_le : LinearMap.ker (partialTransposeB τ).mulVecLin ≤
      LinearMap.ker (partialTransposeB τ').mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    dsimp only [τ', A_star]; rw [hpt_lin t_star, Matrix.sub_mulVec, Matrix.smul_mulVec,
      hx, hΔ_ker x hx, smul_zero, sub_zero]
  have hcard24 : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
  have hsum_τpt := finrank_ker_add_posEigCount hPPT.2
  have hsum_τ'pt := finrank_ker_add_posEigCount hB_psd
  rw [hcard24, hs_eq] at hsum_τpt
  rw [hcard24] at hsum_τ'pt
  have hfr_le : Module.finrank ℂ (LinearMap.ker (partialTransposeB τ).mulVecLin) ≤
      Module.finrank ℂ (LinearMap.ker (partialTransposeB τ').mulVecLin) :=
    Submodule.finrank_mono hker_le
  have hpe_B_le : posEigCount hB_psd.isHermitian ≤ s := by omega
  have hs_τ' : HasOperatorRankAtMost s (partialTransposeB τ') :=
    hasOperatorRankAtMost_of_posEigCount_le hB_psd hpe_B_le
  refine ⟨t_star, ht_pos, hP', hr_τ', hs_τ', ?_⟩
  by_contra hno_drop
  push Not at hno_drop
  obtain ⟨hnot_r1, hnot_s1⟩ := hno_drop
  -- Neither rank nor PT-rank dropped: extend `t_star` by `δ > 0` for contradiction!
  have hpe_A_eq : posEigCount hA_psd.isHermitian = r := by
    have hle : posEigCount hA_psd.isHermitian ≤ r := by
      simpa [posEigCount] using Finset.card_le_univ (Finset.univ.filter fun i : Fin r => 0 < _)
    by_contra hne
    have hle1 : posEigCount hA_psd.isHermitian ≤ r - 1 := by omega
    exact hnot_r1 (hasOperatorRankAtMost_mul_mul_conjTranspose F
      (hasOperatorRankAtMost_of_posEigCount_le hA_psd hle1))
  have hsum_A := finrank_ker_add_posEigCount hA_psd
  rw [Fintype.card_fin, hpe_A_eq] at hsum_A
  have hfr_A0 : Module.finrank ℂ (LinearMap.ker A_star.mulVecLin) = 0 := by omega
  have hker_A_bot : LinearMap.ker A_star.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hfr_A0
  have hker_A_Δ : ∀ z : Fin r → ℂ, A_star.mulVec z = 0 → Δ.mulVec z = 0 := by
    intro z hz
    have hzm : z ∈ LinearMap.ker A_star.mulVecLin := hz
    rw [hker_A_bot, Submodule.mem_bot] at hzm
    rw [hzm, Matrix.mulVec_zero]
  have hpe_B_eq : posEigCount hB_psd.isHermitian = s := by
    by_contra hne
    have hle1 : posEigCount hB_psd.isHermitian ≤ s - 1 := by omega
    exact hnot_s1 (hasOperatorRankAtMost_of_posEigCount_le hB_psd hle1)
  have hfr_eq : Module.finrank ℂ (LinearMap.ker (partialTransposeB τ).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (partialTransposeB τ').mulVecLin) := by omega
  have hker_B_eq : LinearMap.ker (partialTransposeB τ).mulVecLin =
      LinearMap.ker (partialTransposeB τ').mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hker_le hfr_eq
  have hker_B_M : ∀ x : Fin 2 × Fin 4 → ℂ, (partialTransposeB τ').mulVec x = 0 → M_pt.mulVec x = 0 := by
    intro x hx
    have hxm : x ∈ LinearMap.ker (partialTransposeB τ').mulVecLin := hx
    rw [← hker_B_eq] at hxm
    exact hΔ_ker x hxm
  obtain ⟨δ₁, hδ₁_pos, hδ₁_psd⟩ :=
    exists_pos_smul_sub_posSemidef_of_isHermitian_ker_subset hA_psd hΔ_herm hker_A_Δ
  obtain ⟨δ₂, hδ₂_pos, hδ₂_psd⟩ :=
    exists_pos_smul_sub_posSemidef_of_isHermitian_ker_subset hB_psd hMpt_herm hker_B_M
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have htd_mem : t_star + δ ∈ S_adm := by
    refine ⟨by linarith [ht_mem.1], ?_, ?_⟩
    · have hEq1 : (1 : Matrix (Fin r) (Fin r) ℂ) - ((t_star + δ : ℝ) : ℂ) • Δ = A_star - (δ : ℂ) • Δ := by
        dsimp only [A_star]; push_cast; rw [add_smul]; abel
      rw [hEq1]
      exact posSemidef_sub_of_le_posSemidef hA_psd hδ₁_psd (le_of_lt hδ_pos) (min_le_left _ _) hδ₁_pos
    · have hEq2 : partialTransposeB τ - ((t_star + δ : ℝ) : ℂ) • M_pt =
          partialTransposeB τ' - (δ : ℂ) • M_pt := by
        dsimp only [τ', A_star]; rw [hpt_lin t_star]; push_cast; rw [add_smul]; abel
      rw [hEq2]
      exact posSemidef_sub_of_le_posSemidef hB_psd hδ₂_psd (le_of_lt hδ_pos) (min_le_right _ _) hδ₂_pos
  have hle_sup : t_star + δ ≤ t_star := le_csSup hS_bdd htd_mem
  linarith

set_option maxHeartbeats 600000 in
/-- **Universal `r² > 16(8 - s) + 1` Convex Birank-Splitting Theorem for `2 ⊗ 4` PPT States**:
whenever `16 * (8 - s) + 1 < r * r` (covering biranks `(5, 7)`, `(6, 6)`, and `(6, 7)`!), every
`τ ∈ PPT(2, 4)` of birank `≤ (r, s)` splits as an exact convex combination
`τ = (p₁ : ℂ) • τ₁ + (p₂ : ℂ) • τ₂` (`0 ≤ p₁`, `0 ≤ p₂`) of two `2 ⊗ 4` PPT operators `τ₁, τ₂`
each of birank `≤ (r, s)` with strictly smaller `rank` (`≤ r - 1`) or `ptRank` (`≤ s - 1`). -/
theorem exists_ppt_convex_split_of_sq_gt_sixteen_ker_pt {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) (hdim : 16 * (8 - s) + 1 < r * r)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (hr_le : HasOperatorRankAtMost r τ)
    (hs_le : HasOperatorRankAtMost s (partialTransposeB τ)) :
    ∃ (p₁ p₂ : ℝ) (τ₁ τ₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      0 ≤ p₁ ∧ 0 ≤ p₂ ∧
      τ = (p₁ : ℂ) • τ₁ + (p₂ : ℂ) • τ₂ ∧
      IsPPT τ₁ ∧ HasOperatorRankAtMost r τ₁ ∧ HasOperatorRankAtMost s (partialTransposeB τ₁) ∧
      (HasOperatorRankAtMost (r - 1) τ₁ ∨ HasOperatorRankAtMost (s - 1) (partialTransposeB τ₁)) ∧
      IsPPT τ₂ ∧ HasOperatorRankAtMost r τ₂ ∧ HasOperatorRankAtMost s (partialTransposeB τ₂) ∧
      (HasOperatorRankAtMost (r - 1) τ₂ ∨ HasOperatorRankAtMost (s - 1) (partialTransposeB τ₂)) := by
  classical
  have hpe_r : posEigCount hPPT.1.isHermitian ≤ r :=
    posEigCount_le_of_hasOperatorRankAtMost hPPT.1 hr_le
  have hpe_s : posEigCount hPPT.2.isHermitian ≤ s :=
    posEigCount_le_of_hasOperatorRankAtMost hPPT.2 hs_le
  by_cases hlt_r : posEigCount hPPT.1.isHermitian < r
  · have hr1 : HasOperatorRankAtMost (r - 1) τ :=
      hasOperatorRankAtMost_of_posEigCount_le hPPT.1 (by omega)
    refine ⟨1 / 2, 1 / 2, τ, τ, by norm_num, by norm_num, ?_,
      hPPT, hr_le, hs_le, Or.inl hr1, hPPT, hr_le, hs_le, Or.inl hr1⟩
    rw [← add_smul]; norm_num
  by_cases hlt_s : posEigCount hPPT.2.isHermitian < s
  · have hs1 : HasOperatorRankAtMost (s - 1) (partialTransposeB τ) :=
      hasOperatorRankAtMost_of_posEigCount_le hPPT.2 (by omega)
    refine ⟨1 / 2, 1 / 2, τ, τ, by norm_num, by norm_num, ?_,
      hPPT, hr_le, hs_le, Or.inr hs1, hPPT, hr_le, hs_le, Or.inr hs1⟩
    rw [← add_smul]; norm_num
  have hr_eq : posEigCount hPPT.1.isHermitian = r := by omega
  have hs_eq : posEigCount hPPT.2.isHermitian = s := by omega
  have hs_le8 : s ≤ 8 := by
    rw [← hs_eq]
    have h8 : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
    simpa [posEigCount, h8] using
      Finset.card_le_univ (Finset.univ.filter fun p : Fin 2 × Fin 4 => 0 < _)
  -- Step 1: Cholesky factor `F : 8 × r` with `F * Fᴴ = τ`:
  let U_τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ := (hPPT.1.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_τ : Fin 2 × Fin 4 → ℝ := hPPT.1.isHermitian.eigenvalues
  have he_τ_nn : ∀ p, 0 ≤ e_τ p := hPPT.1.eigenvalues_nonneg
  have hspec_τ : τ = U_τ * Matrix.diagonal (RCLike.ofReal ∘ e_τ) * U_τᴴ := by
    have h := hPPT.1.isHermitian.spectral_theorem
    simpa [U_τ, e_τ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S_τ : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun p => 0 < e_τ p
  have hcard_Sτ : Fintype.card S_τ = r := by rw [Fintype.card_coe]; exact hr_eq
  let eS : Fin r ≃ S_τ := (Fintype.equivFinOfCardEq hcard_Sτ).symm
  let F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ :=
    fun p a => ((Real.sqrt (e_τ (eS a).1) : ℝ) : ℂ) * U_τ p (eS a).1
  have hFF : F * Fᴴ = τ := by
    ext p q
    rw [Matrix.mul_apply]
    have hsum1 : (∑ a : Fin r, F p a * (Fᴴ) a q) =
        ∑ x : S_τ, ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1) := by
      rw [← Equiv.sum_comp eS (fun x : S_τ => ((e_τ x.1 : ℝ) : ℂ) * U_τ p x.1 * star (U_τ q x.1))]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ (r : ℝ) (u v : ℂ), 0 ≤ r →
          ((Real.sqrt r : ℝ) : ℂ) * u * star (((Real.sqrt r : ℝ) : ℂ) * v) =
            ((r : ℝ) : ℂ) * u * star v := by
        intro r u v hr
        have hst : star ((Real.sqrt r : ℝ) : ℂ) = ((Real.sqrt r : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [star_mul', hst]
        calc ((Real.sqrt r : ℝ) : ℂ) * u * (((Real.sqrt r : ℝ) : ℂ) * star v)
            = (((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ)) * u * star v := by ring
          _ = ((r : ℝ) : ℂ) * u * star v := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
      rw [Matrix.conjTranspose_apply]
      exact hterm (e_τ (eS a).1) (U_τ p (eS a).1) (U_τ q (eS a).1) (he_τ_nn _)
    rw [hsum1, Finset.sum_coe_sort S_τ (fun y => ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y))]
    have hsum_all : (∑ y ∈ S_τ, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y)) =
        ∑ y : Fin 2 × Fin 4, ((e_τ y : ℝ) : ℂ) * U_τ p y * star (U_τ q y) := by
      refine Finset.sum_subset (Finset.subset_univ S_τ) fun y _ hy_not => ?_
      have hey0 : e_τ y = 0 :=
        le_antisymm (not_lt.mp fun h => hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩))
          (he_τ_nn y)
      simp [hey0]
    rw [hsum_all]
    conv_rhs => rw [hspec_τ]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun y _ => congr_arg (· * star (U_τ q y)) (mul_comm _ _)
  -- Step 2: `8 - s` spanning vectors of `ker(partialTransposeB τ)` & real dimension count:
  let U_pt : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hPPT.2.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)
  let e_pt : Fin 2 × Fin 4 → ℝ := hPPT.2.isHermitian.eigenvalues
  have hUUh_pt : U_pt * U_ptᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hPPT.2.isHermitian.eigenvectorUnitary.2
  have hUhU_pt : U_ptᴴ * U_pt = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hPPT.2.isHermitian.eigenvectorUnitary.2
  have hspec_pt : partialTransposeB τ = U_pt * Matrix.diagonal (RCLike.ofReal ∘ e_pt) * U_ptᴴ := by
    have h := hPPT.2.isHermitian.spectral_theorem
    simpa [U_pt, e_pt, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S_pt : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun p => 0 < e_pt p
  let K_set : Finset (Fin 2 × Fin 4) := Finset.univ \ S_pt
  have hcard_K : Fintype.card K_set = 8 - s := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      show Fintype.card (Fin 2 × Fin 4) = 8 from by decide]
    exact congrArg (8 - ·) hs_eq
  let ψ : K_set → Fin 2 × Fin 4 → ℂ := fun q => U_pt.mulVec (Pi.single q.1 1)
  let L_map : (Fin r × Fin r → ℝ) →ₗ[ℝ] (ℝ × (K_set → (Fin 2 × Fin 4) → (ℝ × ℝ))) :=
    { toFun := fun X =>
        ((realParamToHerm r X).trace.re,
         fun q p =>
           ((((partialTransposeB (F * realParamToHerm r X * Fᴴ)).mulVec (ψ q)) p).re,
            (((partialTransposeB (F * realParamToHerm r X * Fᴴ)).mulVec (ψ q)) p).im))
      map_add' := fun X Y => by
        refine Prod.ext ?_ (funext fun q => funext fun p => Prod.ext ?_ ?_)
        · simp [map_add, Matrix.trace_add]
        · dsimp only
          have h1 : partialTransposeB (F * realParamToHerm r (X + Y) * Fᴴ) =
              partialTransposeB (F * realParamToHerm r X * Fᴴ) +
                partialTransposeB (F * realParamToHerm r Y * Fᴴ) := by
            rw [map_add, Matrix.mul_add, Matrix.add_mul]
            ext ⟨a, b⟩ ⟨c, d⟩; simp [partialTransposeB]
          rw [h1, Matrix.add_mulVec, Pi.add_apply, Complex.add_re]
          simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add]
        · dsimp only
          have h1 : partialTransposeB (F * realParamToHerm r (X + Y) * Fᴴ) =
              partialTransposeB (F * realParamToHerm r X * Fᴴ) +
                partialTransposeB (F * realParamToHerm r Y * Fᴴ) := by
            rw [map_add, Matrix.mul_add, Matrix.add_mul]
            ext ⟨a, b⟩ ⟨c, d⟩; simp [partialTransposeB]
          rw [h1, Matrix.add_mulVec, Pi.add_apply, Complex.add_im]
          simp only [Prod.snd_add, Pi.add_apply]
      map_smul' := fun c X => by
        refine Prod.ext ?_ (funext fun q => funext fun p => Prod.ext ?_ ?_)
        · simp [map_smul, Matrix.trace_smul]
        · dsimp only
          have h1 : partialTransposeB (F * realParamToHerm r (c • X) * Fᴴ) =
              (c : ℂ) • partialTransposeB (F * realParamToHerm r X * Fᴴ) := by
            have hsm : realParamToHerm r (c • X) = (c : ℂ) • realParamToHerm r X := by
              rw [map_smul]; ext u v; simp [Complex.real_smul]
            rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
            ext ⟨a, b⟩ ⟨i, d⟩; simp [partialTransposeB]
          rw [h1, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rfl
        · dsimp only
          have h1 : partialTransposeB (F * realParamToHerm r (c • X) * Fᴴ) =
              (c : ℂ) • partialTransposeB (F * realParamToHerm r X * Fᴴ) := by
            have hsm : realParamToHerm r (c • X) = (c : ℂ) • realParamToHerm r X := by
              rw [map_smul]; ext u v; simp [Complex.real_smul]
            rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
            ext ⟨a, b⟩ ⟨i, d⟩; simp [partialTransposeB]
          rw [h1, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          rfl }
  have hfr_dom : Module.finrank ℝ (Fin r × Fin r → ℝ) = r * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hfr_cod : Module.finrank ℝ (ℝ × (K_set → (Fin 2 × Fin 4) → (ℝ × ℝ))) =
      16 * (8 - s) + 1 := by
    have h8 : Fintype.card (Fin 2 × Fin 4) = 8 := by decide
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, hcard_K, smul_eq_mul,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, h8, smul_eq_mul,
      Module.finrank_prod, Module.finrank_self]
    omega
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L_map
  have hrange_le : Module.finrank ℝ (LinearMap.range L_map) ≤ 16 * (8 - s) + 1 := by
    rw [← hfr_cod]; exact Submodule.finrank_le _
  rw [hfr_dom] at hrn_L
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L_map) := by omega
  have hex_X₀ : ∃ X₀ ∈ LinearMap.ker L_map, X₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    have hbot : LinearMap.ker L_map = ⊥ := (Submodule.eq_bot_iff _).mpr hno
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨X₀, hX₀_mem, hX₀_ne⟩ := hex_X₀
  let Δ : Matrix (Fin r) (Fin r) ℂ := realParamToHerm r X₀
  have hΔ_herm : Δ.IsHermitian := isHermitian_realParamToHerm X₀
  have hΔ_ne : Δ ≠ 0 := fun h => hX₀_ne ((realParamToHerm_eq_zero_iff X₀).mp h)
  have hL0 : L_map X₀ = 0 := hX₀_mem
  have hΔ_tr : Δ.trace.re = 0 := (Prod.ext_iff.mp hL0).1
  have hΔ_ψ : ∀ q : K_set, (partialTransposeB (F * Δ * Fᴴ)).mulVec (ψ q) = 0 := by
    intro q
    ext p
    have hqp := congr_fun (congr_fun (Prod.ext_iff.mp hL0).2 q) p
    exact Complex.ext (Prod.ext_iff.mp hqp).1 (Prod.ext_iff.mp hqp).2
  have hΔ_ker : ∀ x : Fin 2 × Fin 4 → ℂ,
      (partialTransposeB τ).mulVec x = 0 → (partialTransposeB (F * Δ * Fᴴ)).mulVec x = 0 := by
    intro x hx
    have hUx : Matrix.diagonal (RCLike.ofReal ∘ e_pt) *ᵥ (U_ptᴴ *ᵥ x) = 0 := by
      have h1 : (U_ptᴴ * partialTransposeB τ).mulVec x = 0 := by
        rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have h2 : U_ptᴴ * partialTransposeB τ = Matrix.diagonal (RCLike.ofReal ∘ e_pt) * U_ptᴴ := by
        rw [hspec_pt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU_pt, Matrix.one_mul]
      rw [h2, ← Matrix.mulVec_mulVec] at h1; exact h1
    have hx_decomp : x = ∑ p : Fin 2 × Fin 4, ((U_ptᴴ *ᵥ x) p) • (U_pt.mulVec (Pi.single p 1)) := by
      conv_lhs => rw [← Matrix.one_mulVec x, ← hUUh_pt, ← Matrix.mulVec_mulVec]
      ext a
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [hx_decomp, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Matrix.mulVec_smul]
    by_cases hp : p ∈ S_pt
    · have hp_pos : 0 < e_pt p := (Finset.mem_filter.mp hp).2
      have h1 := congr_fun hUx p
      rw [Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at h1
      have hne : (e_pt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp_pos)
      have h0 : (U_ptᴴ *ᵥ x) p = 0 := (mul_eq_zero.mp h1).resolve_left hne
      rw [h0, zero_smul]
    · have hp_K : p ∈ K_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
      have h0 := hΔ_ψ ⟨p, hp_K⟩
      dsimp [ψ] at h0
      rw [h0, smul_zero]
  -- Step 3: Ray perturbations in both directions `+Δ` and `-Δ`:
  obtain ⟨t₁, ht₁_pos, hP₁, hr₁, hs₁, hdrop₁⟩ :=
    exists_max_ppt_ray_perturbation hr hs hPPT hs_eq F hFF hΔ_herm hΔ_tr hΔ_ne hΔ_ker
  have hneg_herm : (-Δ).IsHermitian := hΔ_herm.neg
  have hneg_tr : (-Δ).trace.re = 0 := by simp [Matrix.trace_neg, hΔ_tr]
  have hneg_ne : -Δ ≠ 0 := neg_ne_zero.mpr hΔ_ne
  have hneg_ker : ∀ x : Fin 2 × Fin 4 → ℂ,
      (partialTransposeB τ).mulVec x = 0 → (partialTransposeB (F * (-Δ) * Fᴴ)).mulVec x = 0 := by
    intro x hx
    have h1 : partialTransposeB (F * (-Δ) * Fᴴ) = -partialTransposeB (F * Δ * Fᴴ) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]
      ext ⟨a, b⟩ ⟨c, d⟩; simp [partialTransposeB]
    rw [h1, Matrix.neg_mulVec, hΔ_ker x hx, neg_zero]
  obtain ⟨t₂, ht₂_pos, hP₂, hr₂, hs₂, hdrop₂⟩ :=
    exists_max_ppt_ray_perturbation hr hs hPPT hs_eq F hFF hneg_herm hneg_tr hneg_ne hneg_ker
  let p₁ : ℝ := t₂ / (t₁ + t₂)
  let p₂ : ℝ := t₁ / (t₁ + t₂)
  have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
  refine ⟨p₁, p₂, F * (1 - (t₁ : ℂ) • Δ) * Fᴴ, F * (1 - (t₂ : ℂ) • (-Δ)) * Fᴴ,
    le_of_lt (div_pos ht₂_pos hsum_pos), le_of_lt (div_pos ht₁_pos hsum_pos), ?_,
    hP₁, hr₁, hs₁, hdrop₁, hP₂, hr₂, hs₂, hdrop₂⟩
  have hcomb : (p₁ : ℂ) • ((1 : Matrix (Fin r) (Fin r) ℂ) - (t₁ : ℂ) • Δ) +
      (p₂ : ℂ) • ((1 : Matrix (Fin r) (Fin r) ℂ) - (t₂ : ℂ) • (-Δ)) = 1 := by
    have hne : (t₁ : ℂ) + (t₂ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hsum_pos
    dsimp only [p₁, p₂]
    push_cast
    rw [smul_sub, smul_sub, smul_neg, smul_neg, sub_neg_eq_add, smul_smul, smul_smul]
    have h1 : (t₂ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) * (t₁ : ℂ) =
        (t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) * (t₂ : ℂ) := by ring
    have h2 : (t₂ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) + (t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) = 1 := by
      rw [← add_div, add_comm]; exact div_self hne
    rw [h1]
    calc ((t₂ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ))) • (1 : Matrix (Fin r) (Fin r) ℂ) -
            ((t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) * (t₂ : ℂ)) • Δ +
            (((t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ))) • (1 : Matrix (Fin r) (Fin r) ℂ) +
              ((t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) * (t₂ : ℂ)) • Δ)
        = ((t₂ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ)) + (t₁ : ℂ) / ((t₁ : ℂ) + (t₂ : ℂ))) •
            (1 : Matrix (Fin r) (Fin r) ℂ) := by rw [add_smul]; abel
      _ = 1 := by rw [h2, one_smul]
  calc τ = F * (1 : Matrix (Fin r) (Fin r) ℂ) * Fᴴ := by rw [Matrix.mul_one, hFF]
    _ = F * ((p₁ : ℂ) • ((1 : Matrix (Fin r) (Fin r) ℂ) - (t₁ : ℂ) • Δ) +
          (p₂ : ℂ) • ((1 : Matrix (Fin r) (Fin r) ℂ) - (t₂ : ℂ) • (-Δ))) * Fᴴ :=
          congrArg (fun M => F * M * Fᴴ) hcomb.symm
    _ = (p₁ : ℂ) • (F * (1 - (t₁ : ℂ) • Δ) * Fᴴ) +
          (p₂ : ℂ) • (F * (1 - (t₂ : ℂ) • (-Δ)) * Fᴴ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul]

/-- **Universal Co-Hankel Cholesky Canonical Form for PT-Rank-`5` Entangled `2 ⊗ 4` PPT States**
(covering `100%` of birank `(6, 5)`): every entangled `τ ∈ PPT(2, 4)` with
`HasOperatorRankAtMost 5 (partialTransposeB τ)` admits invertible local matrices
`A_loc, A_inv ∈ M_2(ℂ)`, `B_loc, B_inv ∈ M_4(ℂ)`, and `K₅, K₅_inv ∈ M_5(ℂ)` such that
`localCongruence A_loc B_loc τ = partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)`. -/
theorem exists_co_hankel_cholesky_of_isPPT_ptRank_five
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ)
    (hpt5 : HasOperatorRankAtMost 5 (partialTransposeB τ)) :
    ∃ (A_loc A_inv : Matrix (Fin 2) (Fin 2) ℂ)
      (B_loc B_inv : Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      A_loc * A_inv = 1 ∧ A_inv * A_loc = 1 ∧
      B_loc * B_inv = 1 ∧ B_inv * B_loc = 1 ∧
      K₅ * K₅_inv = 1 ∧ K₅_inv * K₅ = 1 ∧
      localCongruence A_loc B_loc τ =
        partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ) := by
  have hPPT_pt : IsPPT (partialTransposeB τ) :=
    ⟨hPPT.2, by rw [partialTransposeB_partialTransposeB]; exact hPPT.1⟩
  have hnot_sep_pt : ¬ IsSeparable (partialTransposeB τ) := fun h =>
    hnot_sep ((isSeparable_partialTransposeB_iff τ).mp h)
  obtain ⟨A_loc, A_inv, B₀, B₀_inv, K₅, K₅_inv,
    hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
    exists_hankel_cholesky_of_isPPT_rank_five hPPT_pt hnot_sep_pt hpt5
  refine ⟨A_loc, A_inv, (B₀ᴴ)ᵀ, (B₀_invᴴ)ᵀ, K₅, K₅_inv,
    hA1, hA2, ?_, ?_, hK1, hK2, ?_⟩
  · calc (B₀ᴴ)ᵀ * (B₀_invᴴ)ᵀ = (B₀_invᴴ * B₀ᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = ((B₀ * B₀_inv)ᴴ)ᵀ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [hB1, Matrix.conjTranspose_one, Matrix.transpose_one]
  · calc (B₀_invᴴ)ᵀ * (B₀ᴴ)ᵀ = (B₀ᴴ * B₀_invᴴ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = ((B₀_inv * B₀)ᴴ)ᵀ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [hB2, Matrix.conjTranspose_one, Matrix.transpose_one]
  · have hpt := congrArg partialTransposeB hEq
    rw [partialTransposeB_localCongruence, partialTransposeB_partialTransposeB] at hpt
    exact hpt

private theorem localCongruence_decompose_twoByFour
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 4) (Fin 4) ℂ)
    (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    localCongruence A B τ =
      localCongruence A (1 : Matrix (Fin 4) (Fin 4) ℂ)
        (localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) B τ) := by
  unfold localCongruence
  have hK : kroneckerMap A (1 : Matrix (Fin 4) (Fin 4) ℂ) *
      kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) B = kroneckerMap A B := by
    rw [kroneckerMap_mul, Matrix.mul_one, Matrix.one_mul]
  calc kroneckerMap A B * τ * (kroneckerMap A B)ᴴ
      = (kroneckerMap A 1 * kroneckerMap 1 B) * τ * (kroneckerMap A 1 * kroneckerMap 1 B)ᴴ := by
          rw [hK]
    _ = kroneckerMap A 1 * (kroneckerMap 1 B * τ * (kroneckerMap 1 B)ᴴ) * (kroneckerMap A 1)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Complete Extremal Hankel & Co-Hankel Master Reduction of Yang–Leung–Tang Question 3.9 (`3 ⊗ 4`)**:
eliminating all reducible biranks `(r, s)` and putting all extremal entangled biranks `(5, 5)`,
`(5, 6)`, and `(6, 5)` into invertible Horner–Hankel / Co-Hankel Cholesky form, Question 3.9
reduces equivalently (with zero strictness loss) to showing `InSchmidtCone 2 (schurGraphDilate D τ)` on:
1. **Hankel PPT states** `τ = hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ` (`IsPPT τ`,
   `HasOperatorRankAtMost 6 (partialTransposeB τ)`), and
2. **Co-Hankel PPT states** `τ = partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)`
   (`IsPPT τ`, `HasOperatorRankAtMost 6 τ`). -/
theorem qutritQuquartQuestion39_of_hankel_and_coHankel
    (hhankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
      let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
      IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      InSchmidtCone 2 (schurGraphDilate D τ))
    (hcoHankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
      K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
      let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
      IsPPT τ → HasOperatorRankAtMost 6 τ →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have htransfer : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      {A_loc A_inv : Matrix (Fin 2) (Fin 2) ℂ}
      {B_loc B_inv : Matrix (Fin 4) (Fin 4) ℂ}
      {τ τ₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
      A_loc * A_inv = 1 → A_inv * A_loc = 1 →
      B_loc * B_inv = 1 → B_inv * B_loc = 1 →
      localCongruence A_loc B_loc τ = τ₀ →
      (∀ D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ, InSchmidtCone 2 (schurGraphDilate D' τ₀)) →
      InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D A_loc A_inv B_loc B_inv τ τ₀ hA1 hA2 hB1 hB2 hEq hall₀
    have hrec : τ = localCongruence A_inv B_inv τ₀ := by
      rw [← hEq]
      unfold localCongruence
      have hK : kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc = 1 := by
        rw [kroneckerMap_mul, hA2, hB2, kroneckerMap_one]
      calc τ = (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc) * τ *
              (kroneckerMap A_inv B_inv * kroneckerMap A_loc B_loc)ᴴ := by
              rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        _ = kroneckerMap A_inv B_inv * (kroneckerMap A_loc B_loc * τ *
              (kroneckerMap A_loc B_loc)ᴴ) * (kroneckerMap A_inv B_inv)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hrec, localCongruence_decompose_twoByFour]
    refine (inSchmidtCone_schurGraphDilate_localCongruence_left_iff D hA1 _).mpr ?_
    refine (inSchmidtCone_schurGraphDilate_localCongruence_right_iff _ hB2 hB1 τ₀).mpr ?_
    exact hall₀ _
  have hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D
    refine inSchmidtCone_two_schurGraphDilate_of_extremal_biranks D ?_
    intro τ hPPT hnot_sep _ _ hr6 hpt6 hr5_or_pt5
    rcases hr5_or_pt5 with hr5 | hpt5
    · obtain ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv,
        hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
        exists_hankel_cholesky_of_isPPT_rank_five hPPT hnot_sep hr5
      let τ₀ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
      have hP₀ : IsPPT τ₀ := by dsimp only [τ₀]; rw [← hEq]; exact isPPT_localCongruence A_loc B_loc hPPT
      have hpt6₀ : HasOperatorRankAtMost 6 (partialTransposeB τ₀) := by
        dsimp only [τ₀]
        rw [← hEq, partialTransposeB_localCongruence]
        exact hasOperatorRankAtMost_localCongruence A_loc (B_locᴴ)ᵀ hpt6
      exact htransfer D hA1 hA2 hB1 hB2 hEq
        (fun D' => hhankel D' K₅ K₅_inv hK1 hK2 hP₀ hpt6₀)
    · obtain ⟨A_loc, A_inv, B_loc, B_inv, K₅, K₅_inv,
        hA1, hA2, hB1, hB2, hK1, hK2, hEq⟩ :=
        exists_co_hankel_cholesky_of_isPPT_ptRank_five hPPT hnot_sep hpt5
      let τ₀ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
      have hP₀ : IsPPT τ₀ := by dsimp only [τ₀]; rw [← hEq]; exact isPPT_localCongruence A_loc B_loc hPPT
      have hr6₀ : HasOperatorRankAtMost 6 τ₀ := by
        dsimp only [τ₀]
        rw [← hEq]
        exact hasOperatorRankAtMost_localCongruence A_loc B_loc hr6
      exact htransfer D hA1 hA2 hB1 hB2 hEq
        (fun D' => hcoHankel D' K₅ K₅_inv hK1 hK2 hP₀ hr6₀)
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) ρ hP⟩

end TruthMines.QuquartPPTSchmidtNumber
