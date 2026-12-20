module

public import TruthMines.YangMills4DMassGap.OpenBoxSmoothedFlowAndRankWitnessContinuumBridge
public import TruthMines.YangMills4DMassGap.OverlappingBlockJointPatchShellAndContinuumBridge

/-!
# Volume-Uniform Two-Coupling Holley–Stroock Perturbation of Joint Patch-Shell Coercivity (`(J)`), Unconditional Interacting Positive-Coupling All-Torus Contraction, and Unified Concrete `(J) + (U)` Continuum Bridge

Establishes quantitative two-coupling perturbation transfer for the overlapping-block Joint
Patch-Shell coercivity predicate `HasJointPatchShellCoercivity` (`(J)`), proves unconditional
all-torus satisfaction of `HasJointPatchShellCoercivity` and 4D bulk slab exponential decay across
an explicit volume-independent interacting coupling neighborhood `|β| ≤ β_J(b)` (`β_J(b) > 0`), and
unites the concrete overlapping-block Gibbs infrastructure `(J)` with the multi-step open-box
`SU(N)` Lie-exponential Wilson-flow smoothed marginal-rank witness `(U)` (`Var_β ≤ 1`, `Z ≡ 1`):

1. **4D-Volume-Independent Incident-Plaquette & Patch-Shell Link Cardinality Bounds**
   (`regionIncidentPlaquettes`, `card_regionIncidentPlaquettes_le_six_mul_card`,
   `card_overlapBlockLinks_le`, `card_patchShellLinks_le`,
   `card_regionIncidentPlaquettes_patchShellLinks_le`):
   - Every finite link set `S ⊆ Link4D L` touches at most `6 * S.card` elementary 4D plaquettes;
   - Whenever `∀ ν : Fin 4, L ν ≤ b * k ν` (guaranteed automatically by `canonicalBlockGridCount b L`
     on every torus `L ν ≥ 40 * b`), each overlapping range-metric block `overlapBlockLinks L k i`
     has cardinality `≤ 5184 * b ^ 4`, and when `∀ μ, 12 < k μ` each `9,031`-block enlarged
     patch+shell `patchShellLinks L k z` touches at most `280900224 * b ^ 4` plaquettes, strictly
     independent of the 4D torus dimensions `L 0, L 1, L 2, L 3 → ∞`.

2. **Exact Relative Block-Factorization & Two-Coupling Holley–Stroock Conditional Gibbs Calculus**
   (`regionGibbsProject_twoCoupling_le_of_nonneg`,
   `exp_neg_mul_regionGibbsProject_le_of_nonneg`,
   `regionGibbsProject_sub_eq_project_residual`,
   `regionGibbsResidual_sub_eq_neg_project_residual`,
   `sq_regionGibbsResidual_sub_le`,
   `regionGibbsProject_superset_sq_residual_sub_le`):
   - Splits `wilsonAction β (spliceRegionCfg S U v)` into an exterior term independent of `v` plus
     an `S`-incident plaquette defect sum bounded in `[0, 2 * (regionIncidentPlaquettes S).card]`,
     establishing sharp pointwise Radon–Nikodym conditional-expectation comparison between arbitrary
     couplings `β₁, β₂ ∈ ℝ`;
   - Proves the exact relative factorization identity
     `(P_{S, β₂} - P_{S, β₁}) f = P_{S, β₂}(Q_{S, β₁} f)` (`Q_{S, β₂} f - Q_{S, β₁} f = -P_{S, β₂}(Q_{S, β₁} f)`),
     so the perturbation error between `Q_{S, β₂}` and `Q_{S, β₁}` factors through `Q_{S, β₁}`
     rather than `‖f‖` and satisfies
     `P_{R, β₁}((Q_{S, β₂} f - Q_{S, β₁} f)²) ≤ (exp(4 |β₂ - β₁| M) - 1)² P_{R, β₁}((Q_{S, β₁} f)²)`
     for every `S ⊆ R` (critical for handling non-zero `ker(Y_z)` and outer-buffer modes).

3. **Volume-Uniform Two-Coupling Transfer of `(J)` (`β₁ → β₂`) & Unconditional Positive-Coupling
   All-Torus Contraction (`0 < β_J(b)`)**
   (`hasJointPatchShellCoercivity_of_near_coupling`,
   `jointPatchShellPositiveCouplingRadius`,
   `jointPatchShellPositiveCouplingRadius_pos`,
   `hasJointPatchShellCoercivity_target_of_abs_beta_le`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_abs_beta_le_jointPatchShell`):
   - Transfers `HasJointPatchShellCoercivity N L k β₁ θ₁` at **any** reference coupling `β₁ ∈ ℝ`
     (strong, intermediate, or weak) to `HasJointPatchShellCoercivity N L k β₂ θ₂` across an
     explicit volume-independent neighborhood `|β₂ - β₁| ≤ δ_J`, absorbing active-buffer cross-errors
     into `+(1 / 1000) ⟨f, X_z f⟩` and shell perturbations into `⟨f, Y_z f⟩`;
   - Combines `β₁ = 0, θ₁ = 1 / 4` (`hasJointPatchShellCoercivity_zero_coupling`) with the
     volume-independent patch plaquette ceiling to prove **unconditionally** (`0` unproved
     hypotheses) that for every `b ≥ 24`, `N ≥ 1`, `|β| ≤ β_J(b)` (`β_J(b) > 0` independent of `L`),
     and every 4D torus `L` (`L 0 = 2 * M`, `∀ ν, 40 * b ≤ L ν`), both
     `HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β (57 / 1000)` and
     `HasCenteredGaugeInvariantSlabCovarianceDecay N L M (2 * b) β jointPatchShellTargetContraction`
     hold.

4. **Unified Concrete `(J) + (U)` Continuum Master Bridge**
   (`exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank`):
   - Unites `HasJointPatchShellCoercivity` on `canonicalBlockGridCount` with the concrete `S_k`-step
     open-box `SU(N)` Lie-exponential Wilson-flow observable `openBoxFlowPlaquetteDefect` and
     continuous smoothed marginal-rank witness `smoothedMarginalRankWitness` (`Var_β ≤ 1` and
     `IsMultiTimePosWindowObservable (2 * mseq k)` discharged unconditionally at `Z ≡ 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology

/-! ## Section 1: 4D-Volume-Independent Incident-Plaquette & Patch-Shell Cardinality Bounds -/

/-- Set of 4D plaquettes whose 4-link boundary meets `S`. -/
noncomputable def regionIncidentPlaquettes {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (S : Finset (Link4D L)) :
    Finset (Plaquette4D L) := by
  classical
  exact Finset.univ.filter (fun p : Plaquette4D L => ∃ e ∈ plaquetteLinks p, e ∈ S)

theorem mem_regionIncidentPlaquettes_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {S : Finset (Link4D L)} {p : Plaquette4D L} :
    p ∈ regionIncidentPlaquettes S ↔ ∃ e ∈ plaquetteLinks p, e ∈ S := by
  classical
  simp [regionIncidentPlaquettes]

theorem regionIncidentPlaquettes_mono {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {S₁ S₂ : Finset (Link4D L)} (h : S₁ ⊆ S₂) :
    regionIncidentPlaquettes S₁ ⊆ regionIncidentPlaquettes S₂ := by
  intro p hp
  rw [mem_regionIncidentPlaquettes_iff] at hp ⊢
  rcases hp with ⟨e, hep, he₁⟩
  exact ⟨e, hep, h he₁⟩

/-- Backward unit shift on `Site4D L` along axis `ν`, inverse to `shiftSite · ν`. -/
private def unshiftSiteM57 {L : Fin 4 → ℕ} (x : Site4D L) (ν : Fin 4) : Site4D L :=
  fun τ => if τ = ν then x τ - 1 else x τ

private theorem unshiftSiteM57_shiftSite {L : Fin 4 → ℕ} (y : Site4D L) (ν : Fin 4) :
    unshiftSiteM57 (shiftSite y ν) ν = y := by
  ext τ
  unfold unshiftSiteM57 shiftSite
  by_cases h : τ = ν
  · subst h; simp
  · simp [h]

/-- At most 6 candidate incident plaquettes for a single 4D link `e = (x, α)`, parameterized by
`(γ, b) ∈ (Finset.univ.erase α) ×ˢ {false, true}` (`3 × 2 = 6`). -/
private noncomputable def linkIncidentPlaqImage {L : Fin 4 → ℕ} (e : Link4D L) :
    Finset (Plaquette4D L) := by
  classical
  exact ((Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)).biUnion fun gb =>
    if hne : gb.1 ≠ e.2 then
      let μ : Fin 4 := min e.2 gb.1
      let ν : Fin 4 := max e.2 gb.1
      have hlt : μ < ν := lt_of_le_of_ne min_le_max (by
        intro heq
        dsimp only [μ, ν] at heq
        rcases min_cases e.2 gb.1 with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
        · rw [hmin, max_eq_right hle] at heq; exact hne heq.symm
        · rw [hmin, max_eq_left (le_of_lt hle)] at heq; exact hne heq)
      let y : Site4D L := if gb.2 then e.1 else unshiftSiteM57 e.1 gb.1
      {⟨(y, μ, ν), hlt⟩}
    else ∅

private theorem card_linkIncidentPlaqImage_le_six {L : Fin 4 → ℕ} (e : Link4D L) :
    (linkIncidentPlaqImage e).card ≤ 6 := by
  classical
  unfold linkIncidentPlaqImage
  refine le_trans Finset.card_biUnion_le ?_
  have hsum_card :
      (∑ _gb ∈ (Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool), 1) = 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product,
      Finset.card_erase_of_mem (Finset.mem_univ e.2)]
    decide
  rw [← hsum_card]
  refine Finset.sum_le_sum fun gb _ => ?_
  split_ifs <;> simp

private theorem mem_linkIncidentPlaqImage_of_mem_plaquetteLinks {L : Fin 4 → ℕ}
    {p : Plaquette4D L} {e : Link4D L} (hep : e ∈ plaquetteLinks p) :
    p ∈ linkIncidentPlaqImage e := by
  classical
  rcases p with ⟨⟨y, μ, ν⟩, hlt⟩
  have hne_μν : μ ≠ ν := ne_of_lt hlt
  simp only [plaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hep
  unfold linkIncidentPlaqImage
  rw [Finset.mem_biUnion]
  rcases hep with rfl | rfl | rfl | rfl
  · refine ⟨(ν, true), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hne_μν.symm, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    simp [hne_μν.symm, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
  · refine ⟨(μ, false), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hne_μν, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    simp [hne_μν, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt),
      unshiftSiteM57_shiftSite]
  · refine ⟨(ν, false), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hne_μν.symm, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    simp [hne_μν.symm, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
      unshiftSiteM57_shiftSite]
  · refine ⟨(μ, true), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨hne_μν, Finset.mem_univ _⟩, Finset.mem_univ _⟩, ?_⟩
    simp [hne_μν, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]

/-- **Sharp 4D Incident-Plaquette Bound**:
Every finite link set `S ⊆ Link4D L` meets at most `6 * S.card` 4D plaquettes. -/
theorem card_regionIncidentPlaquettes_le_six_mul_card {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (S : Finset (Link4D L)) :
    (regionIncidentPlaquettes S).card ≤ 6 * S.card := by
  classical
  have hsub : regionIncidentPlaquettes S ⊆ S.biUnion linkIncidentPlaqImage := by
    intro p hp
    rw [mem_regionIncidentPlaquettes_iff] at hp
    rcases hp with ⟨e, hep, heS⟩
    exact Finset.mem_biUnion.mpr ⟨e, heS, mem_linkIncidentPlaqImage_of_mem_plaquetteLinks hep⟩
  calc
    (regionIncidentPlaquettes S).card
        ≤ (S.biUnion linkIncidentPlaqImage).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ S, (linkIncidentPlaqImage e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ S, 6 := Finset.sum_le_sum fun e _ => card_linkIncidentPlaqImage_le_six e
    _ = 6 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Candidate `1`-axis site coordinates in `ZMod Lν` covering all `x` within cyclic relative
distance `< 1` of block center `iν` when `Lν ≤ b * kν` (`3 × 2b = 6b` values across `m ∈ {-1, 0, 1}`). -/
private def axisBlockCoordCover (Lν kν b : ℕ) [NeZero Lν] (iν : ZMod kν) : Finset (ZMod Lν) :=
  (({-1, 0, 1} : Finset ℤ)).biUnion fun m =>
    let q : ℤ := (((iν.val : ℤ) + m * (kν : ℤ)) * (Lν : ℤ)) / (kν : ℤ)
    (Finset.Icc (q - (b : ℤ) + 1) (q + (b : ℤ))).image (fun z : ℤ => (z : ZMod Lν))

private theorem card_axisBlockCoordCover_le (Lν kν b : ℕ) [NeZero Lν] (iν : ZMod kν) :
    (axisBlockCoordCover Lν kν b iν).card ≤ 6 * b := by
  unfold axisBlockCoordCover
  refine le_trans Finset.card_biUnion_le ?_
  calc
    (∑ m ∈ ({-1, 0, 1} : Finset ℤ),
      ((Finset.Icc
        ((((iν.val : ℤ) + m * (kν : ℤ)) * (Lν : ℤ)) / (kν : ℤ) - (b : ℤ) + 1)
        ((((iν.val : ℤ) + m * (kν : ℤ)) * (Lν : ℤ)) / (kν : ℤ) + (b : ℤ))).image
          (fun z : ℤ => (z : ZMod Lν))).card)
        ≤ ∑ _m ∈ ({-1, 0, 1} : Finset ℤ), (2 * b) := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine le_trans Finset.card_image_le ?_
          rw [Int.card_Icc]
          omega
    _ ≤ 6 * b := by
      rw [Finset.sum_const, smul_eq_mul]
      have hc : ({-1, 0, 1} : Finset ℤ).card ≤ 3 := by decide
      nlinarith

private theorem mem_axisBlockCoordCover_of_abs_blockRelCoord_lt_one
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (_hb : 1 ≤ b) (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν)
    (x : Site4D L) (i : BlockGrid4D k) (m : Fin 4 → ℤ) (ν : Fin 4)
    (habs : |blockRelCoord L k x i m ν| < 1) :
    x ν ∈ axisBlockCoordCover (L ν) (k ν) b (i ν) := by
  have hL_pos : 0 < L ν := NeZero.pos (L ν)
  have hk_pos : 0 < k ν := NeZero.pos (k ν)
  have hLq_pos : (0 : ℚ) < (L ν : ℚ) := Nat.cast_pos.mpr hL_pos
  have hkq_pos : (0 : ℚ) < (k ν : ℚ) := Nat.cast_pos.mpr hk_pos
  have hx_lt : (x ν).val < L ν := ZMod.val_lt (x ν)
  have hi_lt : (i ν).val < k ν := ZMod.val_lt (i ν)
  unfold blockRelCoord at habs
  rcases abs_lt.mp habs with ⟨hlo_q, hhi_q⟩
  -- First show `m ν ∈ {-1, 0, 1}`
  have hfrac_nn : (0 : ℚ) ≤ ((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) := by positivity
  have hfrac_lt : ((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) < (k ν : ℚ) := by
    rw [div_lt_iff₀ hLq_pos]
    have hx_q : ((x ν).val : ℚ) < (L ν : ℚ) := Nat.cast_lt.mpr hx_lt
    nlinarith
  have hm_lo_q : (-1 : ℚ) < ((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ) := by linarith
  have hm_hi_q : ((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ) < (k ν : ℚ) + 1 := by linarith
  have hm_lo_z : (-1 : ℤ) < ((i ν).val : ℤ) + m ν * (k ν : ℤ) := by exact_mod_cast hm_lo_q
  have hm_hi_z : ((i ν).val : ℤ) + m ν * (k ν : ℤ) < (k ν : ℤ) + 1 := by exact_mod_cast hm_hi_q
  have hk_z_pos : (0 : ℤ) < (k ν : ℤ) := Nat.cast_pos.mpr hk_pos
  have hi_z_nn : (0 : ℤ) ≤ ((i ν).val : ℤ) := Nat.cast_nonneg _
  have hi_z_lt : ((i ν).val : ℤ) < (k ν : ℤ) := Nat.cast_lt.mpr hi_lt
  have hm_ge : -1 ≤ m ν := by nlinarith
  have hm_le : m ν ≤ 1 := by nlinarith
  have hm_mem : m ν ∈ ({-1, 0, 1} : Finset ℤ) := by
    have hcases : m ν = -1 ∨ m ν = 0 ∨ m ν = 1 := by omega
    rcases hcases with h | h | h <;> simp [h]
  -- Next clear `(L ν : ℚ)` and divide by `(k ν : ℤ)` to place `(x ν).val` in `[q - b + 1, q + b]`
  have hmul_lo_q : -(L ν : ℚ) <
      (k ν : ℚ) * ((x ν).val : ℚ) - (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)) * (L ν : ℚ) := by
    have h1 : -1 * (L ν : ℚ) <
        ((((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)))) * (L ν : ℚ) :=
      mul_lt_mul_of_pos_right hlo_q hLq_pos
    have h2 : ((((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)))) * (L ν : ℚ) =
        (k ν : ℚ) * ((x ν).val : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)) * (L ν : ℚ) := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hLq_pos)]
    linarith
  have hmul_hi_q :
      (k ν : ℚ) * ((x ν).val : ℚ) - (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)) * (L ν : ℚ) <
        (L ν : ℚ) := by
    have h1 :
        ((((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)))) * (L ν : ℚ) < 1 * (L ν : ℚ) :=
      mul_lt_mul_of_pos_right hhi_q hLq_pos
    have h2 : ((((k ν : ℚ) * ((x ν).val : ℚ)) / (L ν : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)))) * (L ν : ℚ) =
        (k ν : ℚ) * ((x ν).val : ℚ) -
          (((i ν).val : ℚ) + (m ν : ℚ) * (k ν : ℚ)) * (L ν : ℚ) := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hLq_pos)]
    linarith
  have hmul_lo_z : -(L ν : ℤ) <
      (k ν : ℤ) * ((x ν).val : ℤ) - (((i ν).val : ℤ) + m ν * (k ν : ℤ)) * (L ν : ℤ) := by
    exact_mod_cast hmul_lo_q
  have hmul_hi_z :
      (k ν : ℤ) * ((x ν).val : ℤ) - (((i ν).val : ℤ) + m ν * (k ν : ℤ)) * (L ν : ℤ) <
        (L ν : ℤ) := by
    exact_mod_cast hmul_hi_q
  have hL_le_bk : (L ν : ℤ) ≤ (b : ℤ) * (k ν : ℤ) := by exact_mod_cast hscale_up ν
  set A : ℤ := (((i ν).val : ℤ) + m ν * (k ν : ℤ)) * (L ν : ℤ)
  set q : ℤ := A / (k ν : ℤ)
  have hdiv_eq : (k ν : ℤ) * q + A % (k ν : ℤ) = A := Int.mul_ediv_add_emod A (k ν : ℤ)
  have hmod_nn : 0 ≤ A % (k ν : ℤ) := Int.emod_nonneg A (ne_of_gt hk_z_pos)
  have hmod_lt : A % (k ν : ℤ) < (k ν : ℤ) := Int.emod_lt_of_pos A hk_z_pos
  have hxz_lo : q - (b : ℤ) + 1 ≤ ((x ν).val : ℤ) := by
    have h1 : -((b : ℤ) * (k ν : ℤ)) < (k ν : ℤ) * (((x ν).val : ℤ) - q) := by nlinarith
    have h2 : -(b : ℤ) < ((x ν).val : ℤ) - q := by nlinarith
    omega
  have hxz_hi : ((x ν).val : ℤ) ≤ q + (b : ℤ) := by
    have h1 : (k ν : ℤ) * (((x ν).val : ℤ) - q) < ((b : ℤ) + 1) * (k ν : ℤ) := by nlinarith
    have h2 : ((x ν).val : ℤ) - q < (b : ℤ) + 1 := by nlinarith
    omega
  unfold axisBlockCoordCover
  rw [Finset.mem_biUnion]
  refine ⟨m ν, hm_mem, Finset.mem_image.mpr ⟨((x ν).val : ℤ), ?_, ?_⟩⟩
  · exact Finset.mem_Icc.mpr ⟨hxz_lo, hxz_hi⟩
  · simp

/-- **4D-Volume-Independent Single-Block Link Ceiling**:
Whenever `1 ≤ b` and `∀ ν, L ν ≤ b * k ν`, every overlapping block `overlapBlockLinks L k i`
contains at most `5184 * b ^ 4` (`= 4 * (6 * b) ^ 4`) links, strictly independent of `L`. -/
theorem card_overlapBlockLinks_le {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb : 1 ≤ b) (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν) (i : BlockGrid4D k) :
    (overlapBlockLinks L k i).card ≤ 5184 * b ^ 4 := by
  classical
  let C (ν : Fin 4) : Finset (ZMod (L ν)) := axisBlockCoordCover (L ν) (k ν) b (i ν)
  let boxSites : Finset (Site4D L) := Fintype.piFinset C
  let boxLinks : Finset (Link4D L) := boxSites ×ˢ (Finset.univ : Finset (Fin 4))
  have hsub : overlapBlockLinks L k i ⊆ boxLinks := by
    intro e he
    rw [mem_overlapBlockLinks_iff] at he
    rcases he with ⟨m, hm⟩
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun ν => ?_, Finset.mem_univ _⟩
    have habs_le : |blockRelCoord L k e.1 i m ν| ≤ (9 : ℚ) / 10 :=
      le_trans (abs_le_ratRange4 (blockRelCoord L k e.1 i m) ν) hm
    have habs_lt : |blockRelCoord L k e.1 i m ν| < 1 :=
      lt_of_le_of_lt habs_le (by norm_num)
    exact mem_axisBlockCoordCover_of_abs_blockRelCoord_lt_one hb hscale_up e.1 i m ν habs_lt
  calc
    (overlapBlockLinks L k i).card
        ≤ boxLinks.card := Finset.card_le_card hsub
    _ = boxSites.card * 4 := by rw [Finset.card_product]; simp
    _ = (∏ ν : Fin 4, (C ν).card) * 4 := by rw [Fintype.card_piFinset]
    _ ≤ (∏ _ν : Fin 4, (6 * b)) * 4 := by
          refine Nat.mul_le_mul_right 4 (Finset.prod_le_prod fun ν _ => ?_)
          exact card_axisBlockCoordCover_le (L ν) (k ν) b (i ν)
    _ = 5184 * b ^ 4 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring

/-- **4D-Volume-Independent Enlarged Radius-6 Patch+Shell Link & Plaquette Ceilings**:
When `1 ≤ b`, `∀ μ, 12 < k μ`, and `∀ ν, L ν ≤ b * k ν`, the `9,031`-block enlarged patch+shell
`patchShellLinks L k z` contains at most `46816704 * b ^ 4` links and touches at most
`280900224 * b ^ 4` 4D plaquettes, independent of the total 4D torus dimensions `L`. -/
theorem card_patchShellLinks_le {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb : 1 ≤ b) (hk : ∀ μ : Fin 4, 12 < k μ)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν) (z : BlockGrid4D k) :
    (patchShellLinks L k z).card ≤ 46816704 * b ^ 4 := by
  classical
  unfold patchShellLinks
  have hball_card :
      (Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6)).card = 9031 := by
    have hbij :
        (Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6)).card =
          (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 6)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 6 hk]
    decide
  calc
    ((Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6)).biUnion
        (overlapBlockLinks L k)).card
        ≤ ∑ u ∈ Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6),
            (overlapBlockLinks L k u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 6),
          (5184 * b ^ 4) :=
        Finset.sum_le_sum fun u _ => card_overlapBlockLinks_le hb hscale_up u
    _ = 9031 * (5184 * b ^ 4) := by
        rw [Finset.sum_const, smul_eq_mul, hball_card]
    _ = 46816704 * b ^ 4 := by ring

theorem card_regionIncidentPlaquettes_patchShellLinks_le
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {b : ℕ} (hb : 1 ≤ b) (hk : ∀ μ : Fin 4, 12 < k μ)
    (hscale_up : ∀ ν : Fin 4, L ν ≤ b * k ν) (z : BlockGrid4D k) :
    (regionIncidentPlaquettes (patchShellLinks L k z)).card ≤ 280900224 * b ^ 4 := by
  calc
    (regionIncidentPlaquettes (patchShellLinks L k z)).card
        ≤ 6 * (patchShellLinks L k z).card := card_regionIncidentPlaquettes_le_six_mul_card _
    _ ≤ 6 * (46816704 * b ^ 4) := Nat.mul_le_mul_left 6 (card_patchShellLinks_le hb hk hscale_up z)
    _ = 280900224 * b ^ 4 := by ring

/-! ## Section 2: Exact Relative Block-Factorization & Two-Coupling Holley–Stroock Conditional
Gibbs Perturbation Calculus -/

/-- Incident-plaquette defect sum `∑_{p ∈ regionIncidentPlaquettes S} (1 - Re Tr(U_p) / N)`. -/
private noncomputable def regionIncidentDefectSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (U : GaugeConfig N L) : ℝ :=
  ∑ p ∈ regionIncidentPlaquettes S, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

private theorem regionIncidentDefectSum_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (U : GaugeConfig N L) :
    0 ≤ regionIncidentDefectSum S U ∧
      regionIncidentDefectSum S U ≤ 2 * ((regionIncidentPlaquettes S).card : ℝ) := by
  unfold regionIncidentDefectSum
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN U p, ?_⟩
  calc
    (∑ p ∈ regionIncidentPlaquettes S, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))
        ≤ ∑ _p ∈ regionIncidentPlaquettes S, (2 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => ?_
          have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hNr, div_le_one hNr]
            exact abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
          have hge : -1 ≤ ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := (abs_le.mp habs).1
          linarith
    _ = 2 * ((regionIncidentPlaquettes S).card : ℝ) := by
          simp [mul_comm]

private theorem boltzmannWeight_twoCoupling_splice_factor {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) (U : GaugeConfig N L) :
    ∃ C_ext : ℝ, 0 < C_ext ∧
      ∀ v : RegionSub S → SUN N,
        boltzmannWeight β₂ (spliceRegionCfg S U v) =
          C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) *
            boltzmannWeight β₁ (spliceRegionCfg S U v) := by
  classical
  let extSum : ℝ :=
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ regionIncidentPlaquettes S),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))
  refine ⟨Real.exp (-(β₂ - β₁) * extSum), Real.exp_pos _, fun v => ?_⟩
  have hsum_eq :
      (∑ p : Plaquette4D L,
        (1 - ((plaquetteHolonomy (spliceRegionCfg S U v) p).1.trace.re) / (N : ℝ))) =
      regionIncidentDefectSum S (spliceRegionCfg S U v) + extSum := by
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Plaquette4D L))
        (fun p => p ∈ regionIncidentPlaquettes S)
        (fun p => (1 - ((plaquetteHolonomy (spliceRegionCfg S U v) p).1.trace.re) / (N : ℝ)))).symm
    have hin : Finset.univ.filter (fun p : Plaquette4D L => p ∈ regionIncidentPlaquettes S) =
        regionIncidentPlaquettes S := by
      ext p; simp
    have hout :
        (∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => ¬p ∈ regionIncidentPlaquettes S),
          (1 - ((plaquetteHolonomy (spliceRegionCfg S U v) p).1.trace.re) / (N : ℝ))) = extSum := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_not : p ∉ regionIncidentPlaquettes S := (Finset.mem_filter.mp hp).2
      have hhol : plaquetteHolonomy (spliceRegionCfg S U v) p = plaquetteHolonomy U p := by
        refine plaquetteHolonomy_congr_plaquetteLinks p fun e hep => ?_
        have he_not : e ∉ S := fun heS => hp_not (mem_regionIncidentPlaquettes_iff.mpr ⟨e, hep, heS⟩)
        exact spliceRegionCfg_apply_not_mem S U v he_not
      rw [hhol]
    rw [hsplit, hin, hout]; rfl
  unfold boltzmannWeight wilsonAction
  rw [hsum_eq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem exp_incidentDefect_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) (U : GaugeConfig N L)
    (v : RegionSub S → SUN N) :
    let M : ℝ := ((regionIncidentPlaquettes S).card : ℝ)
    (if β₁ ≤ β₂ then
      Real.exp (-2 * |β₂ - β₁| * M) ≤
          Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ∧
        Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ≤ 1
    else
      1 ≤ Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ∧
        Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ≤
          Real.exp (2 * |β₂ - β₁| * M)) := by
  intro M
  rcases regionIncidentDefectSum_bounds hN S (spliceRegionCfg S U v) with ⟨h0, h2M⟩
  split_ifs with hle
  · have hdiff : 0 ≤ β₂ - β₁ := sub_nonneg.mpr hle
    have habs : |β₂ - β₁| = β₂ - β₁ := abs_of_nonneg hdiff
    refine ⟨Real.exp_le_exp.mpr ?_, ?_⟩
    · rw [habs]; nlinarith
    · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
  · have hdiff : β₂ - β₁ < 0 := sub_neg.mpr (lt_of_not_ge hle)
    have habs : |β₂ - β₁| = -(β₂ - β₁) := abs_of_neg hdiff
    refine ⟨?_, Real.exp_le_exp.mpr ?_⟩
    · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [habs]; nlinarith

/-- **Sharp Two-Coupling Upper Radon–Nikodym Bound on `regionGibbsProject`**:
For any non-negative continuous `g ≥ 0` and any couplings `β₁, β₂ ∈ ℝ`,
`P_{S, β₂} g(U) ≤ exp(2 |β₂ - β₁| · |regionIncidentPlaquettes S|) · P_{S, β₁} g(U)`. -/
theorem regionGibbsProject_twoCoupling_le_of_nonneg
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) {g : GaugeConfig N L → ℝ}
    (hg : Continuous g) (hnn : ∀ U', 0 ≤ g U') (U : GaugeConfig N L) :
    regionGibbsProject S β₂ g U ≤
      Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) *
        regionGibbsProject S β₁ g U := by
  set M : ℝ := ((regionIncidentPlaquettes S).card : ℝ)
  rcases boltzmannWeight_twoCoupling_splice_factor S β₁ β₂ U with ⟨C_ext, hC_pos, hfac⟩
  have hbw₁_cont : Continuous (fun v : RegionSub S → SUN N =>
      boltzmannWeight β₁ (spliceRegionCfg S U v)) :=
    (continuous_boltzmannWeight β₁).comp (continuous_spliceRegionCfg_right S U)
  have hbw₂_cont : Continuous (fun v : RegionSub S → SUN N =>
      boltzmannWeight β₂ (spliceRegionCfg S U v)) :=
    (continuous_boltzmannWeight β₂).comp (continuous_spliceRegionCfg_right S U)
  have hg_sp : Continuous (fun v : RegionSub S → SUN N => g (spliceRegionCfg S U v)) :=
    hg.comp (continuous_spliceRegionCfg_right S U)
  have hint_g1 : Integrable (fun v => g (spliceRegionCfg S U v) *
      boltzmannWeight β₁ (spliceRegionCfg S U v)) (regionHaar N S) :=
    (hg_sp.mul hbw₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g2 : Integrable (fun v => g (spliceRegionCfg S U v) *
      boltzmannWeight β₂ (spliceRegionCfg S U v)) (regionHaar N S) :=
    (hg_sp.mul hbw₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_d1 : Integrable (fun v => boltzmannWeight β₁ (spliceRegionCfg S U v))
      (regionHaar N S) :=
    hbw₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_d2 : Integrable (fun v => boltzmannWeight β₂ (spliceRegionCfg S U v))
      (regionHaar N S) :=
    hbw₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ₁_pos : 0 < regionGibbsDenom S β₁ U := regionGibbsDenom_pos S β₁ U
  have hZ₂_pos : 0 < regionGibbsDenom S β₂ U := regionGibbsDenom_pos S β₂ U
  unfold regionGibbsProject
  by_cases hle : β₁ ≤ β₂
  · have hnum_le :
        (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₂ (spliceRegionCfg S U v)
          ∂(regionHaar N S)) ≤
        C_ext * (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
          ∂(regionHaar N S)) := by
      rw [← integral_const_mul]
      refine integral_mono hint_g2 (hint_g1.const_mul C_ext) fun v => ?_
      dsimp only
      have hb := exp_incidentDefect_bounds hN S β₁ β₂ U v
      simp only [hle, ↓reduceIte] at hb
      rw [hfac v]
      have hce : C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ≤
          C_ext := by nlinarith [hb.2]
      have hgw_nn : 0 ≤ g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v) :=
        mul_nonneg (hnn _) (le_of_lt (boltzmannWeight_pos β₁ _))
      calc
        g (spliceRegionCfg S U v) *
            (C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) *
              boltzmannWeight β₁ (spliceRegionCfg S U v))
            = (C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v))) *
                (g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)) := by ring
        _ ≤ C_ext * (g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)) :=
              mul_le_mul_of_nonneg_right hce hgw_nn
    have hden_ge :
        (C_ext * Real.exp (-2 * |β₂ - β₁| * M)) * regionGibbsDenom S β₁ U ≤
          regionGibbsDenom S β₂ U := by
      unfold regionGibbsDenom
      rw [← integral_const_mul]
      refine integral_mono (hint_d1.const_mul _) hint_d2 fun v => ?_
      dsimp only [M]
      have hb := exp_incidentDefect_bounds hN S β₁ β₂ U v
      simp only [hle, ↓reduceIte] at hb
      rw [hfac v]
      have hw1 : 0 ≤ boltzmannWeight β₁ (spliceRegionCfg S U v) :=
        le_of_lt (boltzmannWeight_pos β₁ _)
      have hce : C_ext * Real.exp (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) ≤
          C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) :=
        mul_le_mul_of_nonneg_left hb.1 (le_of_lt hC_pos)
      exact mul_le_mul_of_nonneg_right hce hw1
    have hnum_nn : 0 ≤ ∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
        ∂(regionHaar N S) :=
      integral_nonneg fun v => mul_nonneg (hnn _) (le_of_lt (boltzmannWeight_pos β₁ _))
    calc
      (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₂ (spliceRegionCfg S U v)
          ∂(regionHaar N S)) / regionGibbsDenom S β₂ U
          ≤ (C_ext * ∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
              ∂(regionHaar N S)) /
            ((C_ext * Real.exp (-2 * |β₂ - β₁| * M)) * regionGibbsDenom S β₁ U) := by
            have hden_lo_pos : 0 < (C_ext * Real.exp (-2 * |β₂ - β₁| * M)) *
                regionGibbsDenom S β₁ U :=
              mul_pos (mul_pos hC_pos (Real.exp_pos _)) hZ₁_pos
            exact div_le_div₀ (mul_nonneg (le_of_lt hC_pos) hnum_nn) hnum_le hden_lo_pos hden_ge
      _ = Real.exp (2 * |β₂ - β₁| * M) *
            ((∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
              ∂(regionHaar N S)) / regionGibbsDenom S β₁ U) := by
            have hneg_exp : (Real.exp (-2 * |β₂ - β₁| * M))⁻¹ = Real.exp (2 * |β₂ - β₁| * M) := by
              rw [← Real.exp_neg]; congr 1; ring
            have hC_ne : C_ext ≠ 0 := ne_of_gt hC_pos
            have hE_ne : Real.exp (-2 * |β₂ - β₁| * M) ≠ 0 := ne_of_gt (Real.exp_pos _)
            have hZ_ne : regionGibbsDenom S β₁ U ≠ 0 := ne_of_gt hZ₁_pos
            rw [← hneg_exp]
            field_simp [hC_ne, hE_ne, hZ_ne]
  · have hnum_le :
        (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₂ (spliceRegionCfg S U v)
          ∂(regionHaar N S)) ≤
        (C_ext * Real.exp (2 * |β₂ - β₁| * M)) *
          (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
            ∂(regionHaar N S)) := by
      rw [← integral_const_mul]
      refine integral_mono hint_g2 (hint_g1.const_mul _) fun v => ?_
      dsimp only [M]
      have hb := exp_incidentDefect_bounds hN S β₁ β₂ U v
      simp only [hle, ↓reduceIte] at hb
      rw [hfac v]
      have hce : C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) ≤
          C_ext * Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hb.2 (le_of_lt hC_pos)
      have hgw_nn : 0 ≤ g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v) :=
        mul_nonneg (hnn _) (le_of_lt (boltzmannWeight_pos β₁ _))
      calc
        g (spliceRegionCfg S U v) *
            (C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) *
              boltzmannWeight β₁ (spliceRegionCfg S U v))
            = (C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v))) *
                (g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)) := by ring
        _ ≤ (C_ext * Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ))) *
              (g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)) :=
              mul_le_mul_of_nonneg_right hce hgw_nn
    have hden_ge : C_ext * regionGibbsDenom S β₁ U ≤ regionGibbsDenom S β₂ U := by
      unfold regionGibbsDenom
      rw [← integral_const_mul]
      refine integral_mono (hint_d1.const_mul C_ext) hint_d2 fun v => ?_
      dsimp only
      have hb := exp_incidentDefect_bounds hN S β₁ β₂ U v
      simp only [hle, ↓reduceIte] at hb
      rw [hfac v]
      have hw1 : 0 ≤ boltzmannWeight β₁ (spliceRegionCfg S U v) :=
        le_of_lt (boltzmannWeight_pos β₁ _)
      have hce : C_ext ≤
          C_ext * Real.exp (-(β₂ - β₁) * regionIncidentDefectSum S (spliceRegionCfg S U v)) := by
        nlinarith [hb.1]
      exact mul_le_mul_of_nonneg_right hce hw1
    have hnum_nn : 0 ≤ ∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
        ∂(regionHaar N S) :=
      integral_nonneg fun v => mul_nonneg (hnn _) (le_of_lt (boltzmannWeight_pos β₁ _))
    calc
      (∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₂ (spliceRegionCfg S U v)
          ∂(regionHaar N S)) / regionGibbsDenom S β₂ U
          ≤ ((C_ext * Real.exp (2 * |β₂ - β₁| * M)) *
              ∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
                ∂(regionHaar N S)) / (C_ext * regionGibbsDenom S β₁ U) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg (le_of_lt hC_pos) (le_of_lt (Real.exp_pos _))) hnum_nn)
              hnum_le (mul_pos hC_pos hZ₁_pos) hden_ge
      _ = Real.exp (2 * |β₂ - β₁| * M) *
            ((∫ v, g (spliceRegionCfg S U v) * boltzmannWeight β₁ (spliceRegionCfg S U v)
              ∂(regionHaar N S)) / regionGibbsDenom S β₁ U) := by
            have hC_ne : C_ext ≠ 0 := ne_of_gt hC_pos
            have hZ_ne : regionGibbsDenom S β₁ U ≠ 0 := ne_of_gt hZ₁_pos
            field_simp [hC_ne, hZ_ne]

/-- **Sharp Two-Coupling Lower Radon–Nikodym Bound on `regionGibbsProject`**:
Symmetrically, `exp(-2 |β₂ - β₁| · |regionIncidentPlaquettes S|) · P_{S, β₁} g(U) ≤ P_{S, β₂} g(U)`. -/
theorem exp_neg_mul_regionGibbsProject_le_of_nonneg
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) {g : GaugeConfig N L → ℝ}
    (hg : Continuous g) (hnn : ∀ U', 0 ≤ g U') (U : GaugeConfig N L) :
    Real.exp (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) *
      regionGibbsProject S β₁ g U ≤ regionGibbsProject S β₂ g U := by
  have hswap := regionGibbsProject_twoCoupling_le_of_nonneg hN S β₂ β₁ hg hnn U
  rw [abs_sub_comm] at hswap
  have hexp_pos : 0 < Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) :=
    Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hswap
    (le_of_lt (Real.exp_pos (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ))))
  have hcancel :
      Real.exp (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) *
        (Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) *
          regionGibbsProject S β₂ g U) =
      regionGibbsProject S β₂ g U := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ) +
        2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ) = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-- **Exact Two-Coupling Relative Block-Factorization Identity**:
`(P_{S, β₂} - P_{S, β₁}) f = P_{S, β₂} (Q_{S, β₁} f)` for all `β₁, β₂ ∈ ℝ` and continuous `f`. -/
theorem regionGibbsProject_sub_eq_project_residual
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) {f : GaugeConfig N L → ℝ}
    (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject S β₂ f U - regionGibbsProject S β₁ f U =
      regionGibbsProject S β₂ (regionGibbsResidual S β₁ f) U := by
  have hdecomp : f = fun U' => regionGibbsResidual S β₁ f U' + regionGibbsProject S β₁ f U' := by
    funext U'; unfold regionGibbsResidual; ring
  have hfix : regionGibbsProject S β₂ (regionGibbsProject S β₁ f) U =
      regionGibbsProject S β₁ f U :=
    regionGibbsProject_of_compl S β₂ (fun _ _ heq => regionGibbsProject_congr_compl S β₁ f heq) U
  have hadd := regionGibbsProject_add S β₂
    (f := regionGibbsResidual S β₁ f) (g := regionGibbsProject S β₁ f)
    (continuous_regionGibbsResidual S β₁ hf) (continuous_regionGibbsProject S β₁ hf) U
  have hf_eq : regionGibbsProject S β₂ f U =
      regionGibbsProject S β₂
        (fun U' => regionGibbsResidual S β₁ f U' + regionGibbsProject S β₁ f U') U := by
    congr 1
  rw [hf_eq, hadd, hfix]
  ring

theorem regionGibbsResidual_sub_eq_neg_project_residual
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) {f : GaugeConfig N L → ℝ}
    (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsResidual S β₂ f U - regionGibbsResidual S β₁ f U =
      -regionGibbsProject S β₂ (regionGibbsResidual S β₁ f) U := by
  have hid := regionGibbsProject_sub_eq_project_residual S β₁ β₂ hf U
  unfold regionGibbsResidual at hid ⊢
  linarith

/-- Conditional Jensen / Cauchy–Schwarz inequality `(P_{S, β} h(U))² ≤ P_{S, β} (h²)(U)`. -/
theorem sq_regionGibbsProject_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) {h : GaugeConfig N L → ℝ} (hh : Continuous h)
    (U : GaugeConfig N L) :
    (regionGibbsProject S β h U) ^ 2 ≤ regionGibbsProject S β (fun U' => (h U') ^ 2) U := by
  let c : ℝ := regionGibbsProject S β h U
  have hnn : 0 ≤ regionGibbsProject S β (fun U' => (h U' - c) ^ 2) U :=
    regionGibbsProject_nonneg S β U fun _ => sq_nonneg _
  have hexp : (fun U' : GaugeConfig N L => (h U' - c) ^ 2) =
      fun U' => ((h U') ^ 2 + ((-2 * c) * h U')) + c ^ 2 := by
    funext U'; ring
  rw [hexp,
    regionGibbsProject_add S β
      (f := fun U' => (h U') ^ 2 + (-2 * c) * h U') (g := fun _ => c ^ 2)
      ((hh.pow 2).add (continuous_const.mul hh)) continuous_const U,
    regionGibbsProject_add S β
      (f := fun U' => (h U') ^ 2) (g := fun U' => (-2 * c) * h U')
      (hh.pow 2) (continuous_const.mul hh) U,
    regionGibbsProject_const_mul, regionGibbsProject_const] at hnn
  dsimp only [c] at hnn
  nlinarith

/-- Conditional variance contraction `P_{R, β}((Q_{S, β} h)²) ≤ P_{R, β}(h²)` whenever `S ⊆ R`. -/
theorem regionGibbsProject_superset_sq_residual_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) (U : GaugeConfig N L) :
    regionGibbsProject R β (fun U' => (regionGibbsResidual S β h U') ^ 2) U ≤
      regionGibbsProject R β (fun U' => (h U') ^ 2) U := by
  have hinner_le : ∀ U₀ : GaugeConfig N L,
      regionGibbsProject S β (fun U' => (regionGibbsResidual S β h U') ^ 2) U₀ ≤
        regionGibbsProject S β (fun U' => (h U') ^ 2) U₀ := by
    intro U₀
    have hexp : (fun U' : GaugeConfig N L => (regionGibbsResidual S β h U') ^ 2) =
        fun U' =>
          ((h U') ^ 2 + ((-2 : ℝ) * (regionGibbsProject S β h U' * h U'))) +
            (regionGibbsProject S β h U') ^ 2 := by
      funext U'; unfold regionGibbsResidual; ring
    have hph : Continuous (regionGibbsProject S β h) := continuous_regionGibbsProject S β hh
    rw [hexp,
      regionGibbsProject_add S β
        (f := fun U' => (h U') ^ 2 + (-2 : ℝ) * (regionGibbsProject S β h U' * h U'))
        (g := fun U' => (regionGibbsProject S β h U') ^ 2)
        ((hh.pow 2).add (continuous_const.mul (hph.mul hh))) (hph.pow 2) U₀,
      regionGibbsProject_add S β
        (f := fun U' => (h U') ^ 2)
        (g := fun U' => (-2 : ℝ) * (regionGibbsProject S β h U' * h U'))
        (hh.pow 2) (continuous_const.mul (hph.mul hh)) U₀,
      regionGibbsProject_const_mul,
      regionGibbsProject_mul_left_of_compl S β h (fun _ _ heq =>
        regionGibbsProject_congr_compl S β h heq) U₀,
      regionGibbsProject_of_compl S β
        (g := fun U' => (regionGibbsProject S β h U') ^ 2)
        (fun _ _ heq => by rw [regionGibbsProject_congr_compl S β h heq]) U₀]
    nlinarith [sq_nonneg (regionGibbsProject S β h U₀)]
  have hcont_q : Continuous (fun U' => (regionGibbsResidual S β h U') ^ 2) :=
    (continuous_regionGibbsResidual S β hh).pow 2
  calc
    regionGibbsProject R β (fun U' => (regionGibbsResidual S β h U') ^ 2) U
        = regionGibbsProject R β
            (regionGibbsProject S β (fun U' => (regionGibbsResidual S β h U') ^ 2)) U :=
          (regionGibbsProject_subset_right hsub β hcont_q U).symm
    _ ≤ regionGibbsProject R β (regionGibbsProject S β (fun U' => (h U') ^ 2)) U :=
          regionGibbsProject_mono R β
            (continuous_regionGibbsProject S β hcont_q)
            (continuous_regionGibbsProject S β (hh.pow 2)) U fun v => hinner_le _
    _ = regionGibbsProject R β (fun U' => (h U') ^ 2) U :=
          regionGibbsProject_subset_right hsub β (hh.pow 2) U

/-- **Sharp Relative Residual Perturbation Bound (`(exp(2 |β₂ - β₁| M) - 1)²`)**:
For any `S`, `β₁, β₂ ∈ ℝ`, continuous `f`, and `M ≥ (regionIncidentPlaquettes S).card`,
`(Q_{S, β₂} f(U) - Q_{S, β₁} f(U))² ≤ (exp(2 |β₂ - β₁| M) - 1)² · P_{S, β₁}((Q_{S, β₁} f)²)(U)`. -/
theorem sq_regionGibbsResidual_sub_le
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β₁ β₂ : ℝ) {M : ℝ}
    (hM : ((regionIncidentPlaquettes S).card : ℝ) ≤ M)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    (regionGibbsResidual S β₂ f U - regionGibbsResidual S β₁ f U) ^ 2 ≤
      (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
        regionGibbsProject S β₁ (fun U' => (regionGibbsResidual S β₁ f U') ^ 2) U := by
  let g : GaugeConfig N L → ℝ := regionGibbsResidual S β₁ f
  have hg : Continuous g := continuous_regionGibbsResidual S β₁ hf
  let gPos : GaugeConfig N L → ℝ := fun U' => max (g U') 0
  let gNeg : GaugeConfig N L → ℝ := fun U' => max (-g U') 0
  have hgPos : Continuous gPos := hg.max continuous_const
  have hgNeg : Continuous gNeg := hg.neg.max continuous_const
  have hg_sub : g = fun U' => gPos U' - gNeg U' := by
    funext U'; dsimp only [gPos, gNeg]
    rcases le_total 0 (g U') with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hg_abs : (fun U' => |g U'|) = fun U' => gPos U' + gNeg U' := by
    funext U'; dsimp only [gPos, gNeg]
    rcases le_total 0 (g U') with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hmean0 : regionGibbsProject S β₁ g U = 0 :=
    regionGibbsProject_residual_eq_zero S β₁ hf U
  have hpn_eq : regionGibbsProject S β₁ gPos U = regionGibbsProject S β₁ gNeg U := by
    have hsub := regionGibbsProject_sub S β₁ hgPos hgNeg U
    rw [← hg_sub] at hsub
    linarith [hmean0, hsub]
  have habs_eq : regionGibbsProject S β₁ (fun U' => |g U'|) U =
      2 * regionGibbsProject S β₁ gPos U := by
    have hadd_abs := regionGibbsProject_add S β₁ (f := gPos) (g := gNeg) hgPos hgNeg U
    have heq_p : regionGibbsProject S β₁ (fun U' => |g U'|) U =
        regionGibbsProject S β₁ (fun U' => gPos U' + gNeg U') U := by congr 1
    rw [heq_p, hadd_abs, hpn_eq]; ring
  set E₀ : ℝ := Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ))
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hE₀_ge1 : 1 ≤ E₀ := by
    dsimp only [E₀]; rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (Nat.cast_nonneg _))
  have hE₀_inv : Real.exp (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes S).card : ℝ)) = E₀⁻¹ := by
    dsimp only [E₀]; rw [← Real.exp_neg]; congr 1; ring
  have hpos_ub : regionGibbsProject S β₂ gPos U ≤ E₀ * regionGibbsProject S β₁ gPos U :=
    regionGibbsProject_twoCoupling_le_of_nonneg hN S β₁ β₂ hgPos (fun _ => le_max_right _ _) U
  have hpos_lb : E₀⁻¹ * regionGibbsProject S β₁ gPos U ≤ regionGibbsProject S β₂ gPos U := by
    rw [← hE₀_inv]
    exact exp_neg_mul_regionGibbsProject_le_of_nonneg hN S β₁ β₂ hgPos
      (fun _ => le_max_right _ _) U
  have hneg_ub : regionGibbsProject S β₂ gNeg U ≤ E₀ * regionGibbsProject S β₁ gNeg U :=
    regionGibbsProject_twoCoupling_le_of_nonneg hN S β₁ β₂ hgNeg (fun _ => le_max_right _ _) U
  have hneg_lb : E₀⁻¹ * regionGibbsProject S β₁ gNeg U ≤ regionGibbsProject S β₂ gNeg U := by
    rw [← hE₀_inv]
    exact exp_neg_mul_regionGibbsProject_le_of_nonneg hN S β₁ β₂ hgNeg
      (fun _ => le_max_right _ _) U
  have hP2_sub : regionGibbsProject S β₂ g U =
      regionGibbsProject S β₂ gPos U - regionGibbsProject S β₂ gNeg U := by
    conv_lhs => rw [hg_sub]
    exact regionGibbsProject_sub S β₂ hgPos hgNeg U
  have hp_nn : 0 ≤ regionGibbsProject S β₁ gPos U :=
    regionGibbsProject_nonneg S β₁ U fun _ => le_max_right _ _
  have hhalf_le : (E₀ - E₀⁻¹) / 2 ≤ E₀ - 1 := by
    have hsq : 0 ≤ (E₀ - 1) ^ 2 / (2 * E₀) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (E₀ - 1) - (E₀ - E₀⁻¹) / 2 = (E₀ - 1) ^ 2 / (2 * E₀) := by
      field_simp [ne_of_gt hE₀_pos]; ring
    linarith
  have habs_P2 : |regionGibbsProject S β₂ g U| ≤
      (E₀ - 1) * regionGibbsProject S β₁ (fun U' => |g U'|) U := by
    have hub : regionGibbsProject S β₂ g U ≤ (E₀ - E₀⁻¹) * regionGibbsProject S β₁ gPos U := by
      rw [hP2_sub]; rw [← hpn_eq] at hneg_lb; linarith
    have hlb : -(E₀ - E₀⁻¹) * regionGibbsProject S β₁ gPos U ≤ regionGibbsProject S β₂ g U := by
      rw [hP2_sub]; rw [← hpn_eq] at hneg_ub; linarith
    have habs1 : |regionGibbsProject S β₂ g U| ≤
        ((E₀ - E₀⁻¹) / 2) * regionGibbsProject S β₁ (fun U' => |g U'|) U := by
      rw [habs_eq]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine le_trans habs1 (mul_le_mul_of_nonneg_right hhalf_le (by linarith))
  have hEM_le : E₀ - 1 ≤ Real.exp (2 * |β₂ - β₁| * M) - 1 := by
    have hexp_le : E₀ ≤ Real.exp (2 * |β₂ - β₁| * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM (by positivity))
    linarith
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  have hEM_nn : 0 ≤ Real.exp (2 * |β₂ - β₁| * M) - 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * |β₂ - β₁| * M) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg (by positivity) hM_nn)
    linarith
  have habs_P2_M : |regionGibbsProject S β₂ g U| ≤
      (Real.exp (2 * |β₂ - β₁| * M) - 1) * regionGibbsProject S β₁ (fun U' => |g U'|) U :=
    le_trans habs_P2 (mul_le_mul_of_nonneg_right hEM_le (by linarith))
  rw [regionGibbsResidual_sub_eq_neg_project_residual S β₁ β₂ hf U, neg_sq, ← sq_abs]
  calc
    |regionGibbsProject S β₂ g U| ^ 2
        ≤ ((Real.exp (2 * |β₂ - β₁| * M) - 1) *
            regionGibbsProject S β₁ (fun U' => |g U'|) U) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_P2_M 2
    _ = (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
          (regionGibbsProject S β₁ (fun U' => |g U'|) U) ^ 2 := by ring
    _ ≤ (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
          regionGibbsProject S β₁ (fun U' => (g U') ^ 2) U := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hj := sq_regionGibbsProject_le S β₁ (h := fun U' => |g U'|) hg.abs U
          simpa only [sq_abs] using hj

/-- Superset tower form of `sq_regionGibbsResidual_sub_le` for `S ⊆ R`. -/
theorem regionGibbsProject_superset_sq_residual_sub_le
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β₁ β₂ : ℝ) {M : ℝ}
    (hM : ((regionIncidentPlaquettes R).card : ℝ) ≤ M)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    regionGibbsProject R β₁
        (fun U' => (regionGibbsResidual S β₂ f U' - regionGibbsResidual S β₁ f U') ^ 2) U ≤
      (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
        regionGibbsProject R β₁ (fun U' => (regionGibbsResidual S β₁ f U') ^ 2) U := by
  have hMS : ((regionIncidentPlaquettes S).card : ℝ) ≤ M :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (regionIncidentPlaquettes_mono hsub))) hM
  have hcont_diff : Continuous (fun U' =>
      (regionGibbsResidual S β₂ f U' - regionGibbsResidual S β₁ f U') ^ 2) :=
    ((continuous_regionGibbsResidual S β₂ hf).sub (continuous_regionGibbsResidual S β₁ hf)).pow 2
  have hcont_q1 : Continuous (fun U' => (regionGibbsResidual S β₁ f U') ^ 2) :=
    (continuous_regionGibbsResidual S β₁ hf).pow 2
  calc
    regionGibbsProject R β₁
        (fun U' => (regionGibbsResidual S β₂ f U' - regionGibbsResidual S β₁ f U') ^ 2) U
        ≤ regionGibbsProject R β₁
            (fun U' =>
              (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
                regionGibbsProject S β₁ (fun U'' => (regionGibbsResidual S β₁ f U'') ^ 2) U') U :=
          regionGibbsProject_mono R β₁ hcont_diff
            (continuous_const.mul (continuous_regionGibbsProject S β₁ hcont_q1)) U
            fun v => sq_regionGibbsResidual_sub_le hN S β₁ β₂ hMS hf _
    _ = (Real.exp (2 * |β₂ - β₁| * M) - 1) ^ 2 *
          regionGibbsProject R β₁ (fun U' => (regionGibbsResidual S β₁ f U') ^ 2) U := by
          rw [regionGibbsProject_const_mul,
            regionGibbsProject_subset_right hsub β₁ hcont_q1 U]

/-! ## Section 3: Volume-Uniform Two-Coupling Transfer of `HasJointPatchShellCoercivity` (`β₁ → β₂`)
and Unconditional Interacting Positive-Coupling All-Torus Contraction (`0 < β_J(b)`) -/

private theorem rad6WeightW_le_one (r : ℕ) : rad6WeightW r ≤ 1 := by
  unfold rad6WeightW
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 => norm_num [rad6WeightWInt]
  | n + 6 => norm_num [rad6WeightWInt]

private theorem sq_add_upper_alpha {α : ℝ} (hα : 0 < α) (u d : ℝ) :
    (u + d) ^ 2 ≤ (1 + α) * u ^ 2 + ((1 + α) / α) * d ^ 2 := by
  have hdiff :
      ((1 + α) * u ^ 2 + ((1 + α) / α) * d ^ 2) - (u + d) ^ 2 =
        (α * u - d) ^ 2 / α := by
    field_simp [ne_of_gt hα]; ring
  have hnn : 0 ≤ (α * u - d) ^ 2 / α := div_nonneg (sq_nonneg _) (le_of_lt hα)
  linarith

private theorem sq_add_lower_alpha {α : ℝ} (hα : 0 < α) (u d : ℝ) :
    (1 - α) * u ^ 2 - ((1 - α) / α) * d ^ 2 ≤ (u + d) ^ 2 := by
  have hdiff :
      (u + d) ^ 2 - ((1 - α) * u ^ 2 - ((1 - α) / α) * d ^ 2) =
        (α * u + d) ^ 2 / α := by
    field_simp [ne_of_gt hα]; ring
  have hnn : 0 ≤ (α * u + d) ^ 2 / α := div_nonneg (sq_nonneg _) (le_of_lt hα)
  linarith

private theorem weighted_finset_sq_sum_le {ι : Type*} (s : Finset ι)
    (w d : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * d i) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * (d i) ^ 2) := by
  have hlagrange :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * (d i - d j) ^ 2) =
        2 * ((∑ i ∈ s, w i) * (∑ j ∈ s, w j * (d j) ^ 2) - (∑ i ∈ s, w i * d i) ^ 2) := by
    have h1 : ∀ i ∈ s,
        (∑ j ∈ s, w i * w j * (d i - d j) ^ 2) =
          (w i * (d i) ^ 2) * (∑ j ∈ s, w j) +
            w i * (∑ j ∈ s, w j * (d j) ^ 2) -
            2 * (w i * d i) * (∑ j ∈ s, w j * d j) := by
      intro i _
      have hterm : ∀ j : ι,
          w i * w j * (d i - d j) ^ 2 =
            (w i * (d i) ^ 2) * w j + w i * (w j * (d j) ^ 2) -
              2 * (w i * d i) * (w j * d j) := fun _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 : (∑ x ∈ s, 2 * (w x * d x)) = 2 * ∑ x ∈ s, w x * d x := by
      rw [Finset.mul_sum]
    rw [h2]
    ring
  linarith

private theorem sum_rad6WeightW_le_4651 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ) (z : BlockGrid4D k) :
    (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) ≤ 4651 := by
  classical
  let A_z : Finset (BlockGrid4D k) :=
    Finset.univ.filter (fun i : BlockGrid4D k => gridRangeDist (i - z) ≤ 5)
  have hsum_eq :
      (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) =
        ∑ i ∈ A_z, rad6WeightW (gridRangeDist (i - z)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
    have hge6 : 6 ≤ gridRangeDist (i - z) := by
      have : ¬gridRangeDist (i - z) ≤ 5 := fun h => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    exact rad6WeightW_eq_zero_of_ge_six hge6
  have hcard : A_z.card = 4651 := by
    have hbij : A_z.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 5)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 5 (fun μ => by have := hk μ; omega)]
    decide
  rw [hsum_eq]
  calc
    (∑ i ∈ A_z, rad6WeightW (gridRangeDist (i - z)))
        ≤ ∑ _i ∈ A_z, (1 : ℝ) := Finset.sum_le_sum fun i _ => rad6WeightW_le_one _
    _ = (A_z.card : ℝ) := by simp
    _ = 4651 := by rw [hcard]; norm_num

private theorem card_shellSix_eq_4380 {k : Fin 4 → ℕ} [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ) (z : BlockGrid4D k) :
    (Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)).card = 4380 := by
  classical
  let B6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) ≤ 6)
  let B5 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) ≤ 5)
  let S6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)
  have hdisj : Disjoint B5 S6 := by
    rw [Finset.disjoint_left]
    intro j hj5 hj6
    have h5 := (Finset.mem_filter.mp hj5).2
    have h6 := (Finset.mem_filter.mp hj6).2
    omega
  have hunion : B5 ∪ S6 = B6 := by
    ext j
    simp only [B5, S6, B6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hc6 : B6.card = 9031 := by
    have hbij : B6.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 6)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 6 hk]
    decide
  have hc5 : B5.card = 4651 := by
    have hbij : B5.card =
        (Finset.univ.filter (fun d : BlockGrid4D k => gridRangeDist d ≤ 5)).card := by
      refine Finset.card_bij (fun u _ => u - z)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun u₁ _ u₂ _ h => sub_left_injective h)
        (fun d hd => ⟨d + z,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hd).2⟩,
          add_sub_cancel_right d z⟩)
    rw [hbij, card_gridRangeDist_le 5 (fun μ => by have := hk μ; omega)]
    decide
  have hcu : (B5 ∪ S6).card = B5.card + S6.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, hc6, hc5] at hcu
  dsimp only [S6] at hcu
  omega

set_option maxHeartbeats 600000 in
/-- **Quantitative Two-Coupling Perturbation Transfer Theorem for `HasJointPatchShellCoercivity`**:
If `HasJointPatchShellCoercivity N L k β₁ θ₁` holds at reference coupling `β₁ ∈ ℝ` (`0 ≤ θ₁`) on a
grid with `∀ μ, 12 < k μ` and patch-plaquette bound `∀ z, (regionIncidentPlaquettes (patchShellLinks L k z)).card ≤ M`,
then for any `α ∈ (0, 1 / 3]` and any coupling `β₂ ∈ ℝ` satisfying
`2160 * (exp(2 |β₂ - β₁| M) - 1) ≤ α`,
`HasJointPatchShellCoercivity N L k β₂ (((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α))` holds
uniformly across all exterior configurations `U` and all torus dimensions `L`. -/
theorem hasJointPatchShellCoercivity_of_near_coupling
    {N : ℕ} (hN : 1 ≤ N) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 12 < k μ)
    {M : ℝ} (hM : ∀ z : BlockGrid4D k,
      ((regionIncidentPlaquettes (patchShellLinks L k z)).card : ℝ) ≤ M)
    {β₁ β₂ θ₁ α : ℝ} (_hθ₁ : 0 ≤ θ₁) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 3)
    (hε_small : 2160 * (Real.exp (2 * |β₂ - β₁| * M) - 1) ≤ α)
    (hJ₁ : HasJointPatchShellCoercivity N L k β₁ θ₁) :
    HasJointPatchShellCoercivity N L k β₂
      (((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α)) := by
  classical
  intro f hf hfg z U
  set Rz := patchShellLinks L k z
  have hMz : ((regionIncidentPlaquettes Rz).card : ℝ) ≤ M := hM z
  have hM_nn : 0 ≤ M := le_trans (Nat.cast_nonneg _) hMz
  set ε : ℝ := Real.exp (2 * |β₂ - β₁| * M) - 1
  have hε_nn : 0 ≤ ε := by
    dsimp only [ε]
    have : (1 : ℝ) ≤ Real.exp (2 * |β₂ - β₁| * M) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    linarith
  have hε_sq_le : ε ^ 2 ≤ α ^ 2 / 4665600 := by
    have h1 : (2160 * ε) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by positivity) hε_small 2
    linarith
  -- Per-block residual comparison inside `Rz` (`r(u - z) ≤ 6`)
  let u (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    regionGibbsResidual (overlapBlockLinks L k i) β₁ f
  let v (i : BlockGrid4D k) : GaugeConfig N L → ℝ :=
    regionGibbsResidual (overlapBlockLinks L k i) β₂ f
  let d (i : BlockGrid4D k) : GaugeConfig N L → ℝ := fun U' => v i U' - u i U'
  have hu_cont : ∀ i, Continuous (u i) := fun i => continuous_regionGibbsResidual _ β₁ hf
  have hv_cont : ∀ i, Continuous (v i) := fun i => continuous_regionGibbsResidual _ β₂ hf
  have hd_cont : ∀ i, Continuous (d i) := fun i => (hv_cont i).sub (hu_cont i)
  have hd_le : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      regionGibbsProject Rz β₁ (fun U' => (d i U') ^ 2) U ≤
        ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by
    intro i hi
    exact regionGibbsProject_superset_sq_residual_sub_le hN
      (subset_patchShellLinks hi) β₁ β₂ hMz hf U
  have hv_upper : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      regionGibbsProject Rz β₁ (fun U' => (v i U') ^ 2) U ≤
        (1 + 2 * α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by
    intro i hi
    have hpt : ∀ U' : GaugeConfig N L,
        (v i U') ^ 2 ≤ (1 + α) * (u i U') ^ 2 + ((1 + α) / α) * (d i U') ^ 2 := by
      intro U'
      have heq : v i U' = u i U' + d i U' := by dsimp [d]; ring
      rw [heq]; exact sq_add_upper_alpha hα_pos (u i U') (d i U')
    have hmono := regionGibbsProject_mono Rz β₁
      (f := fun U' => (v i U') ^ 2)
      (g := fun U' => (1 + α) * (u i U') ^ 2 + ((1 + α) / α) * (d i U') ^ 2)
      ((hv_cont i).pow 2)
      ((continuous_const.mul ((hu_cont i).pow 2)).add (continuous_const.mul ((hd_cont i).pow 2)))
      U fun w => hpt _
    rw [regionGibbsProject_add Rz β₁
          (f := fun U' => (1 + α) * (u i U') ^ 2)
          (g := fun U' => ((1 + α) / α) * (d i U') ^ 2)
          (continuous_const.mul ((hu_cont i).pow 2))
          (continuous_const.mul ((hd_cont i).pow 2)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
    have hd_i := hd_le i hi
    have hu_nn : 0 ≤ regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ => sq_nonneg _
    have hcoef : (1 + α) + ((1 + α) / α) * ε ^ 2 ≤ 1 + 2 * α := by
      have hdiv_le : ((1 + α) / α) * ε ^ 2 ≤ ((1 + α) / α) * (α ^ 2 / 4665600) :=
        mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
      have hsimp : ((1 + α) / α) * (α ^ 2 / 4665600) = (1 + α) * α / 4665600 := by
        have hne : α ≠ 0 := ne_of_gt hα_pos
        calc ((1 + α) / α) * (α ^ 2 / 4665600)
            = ((1 + α) * α) * (α / α) / 4665600 := by ring
          _ = (1 + α) * α / 4665600 := by rw [div_self hne, mul_one]
      rw [hsimp] at hdiv_le
      have ha_sq : α * α ≤ (1 / 3) * α := mul_le_mul_of_nonneg_right hα_le (le_of_lt hα_pos)
      linarith
    have hmul_d : ((1 + α) / α) * regionGibbsProject Rz β₁ (fun U' => (d i U') ^ 2) U ≤
        ((1 + α) / α) * (ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) :=
      mul_le_mul_of_nonneg_left hd_i (by positivity)
    have hmul_c : ((1 + α) + ((1 + α) / α) * ε ^ 2) *
          regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U ≤
        (1 + 2 * α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U :=
      mul_le_mul_of_nonneg_right hcoef hu_nn
    linarith
  have hv_lower : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 6 →
      (1 - α - ((1 - α) / α) * ε ^ 2) *
        regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U ≤
      regionGibbsProject Rz β₁ (fun U' => (v i U') ^ 2) U := by
    intro i hi
    have hpt : ∀ U' : GaugeConfig N L,
        (1 - α) * (u i U') ^ 2 - ((1 - α) / α) * (d i U') ^ 2 ≤ (v i U') ^ 2 := by
      intro U'
      have heq : v i U' = u i U' + d i U' := by dsimp [d]; ring
      rw [heq]; exact sq_add_lower_alpha hα_pos (u i U') (d i U')
    have hmono := regionGibbsProject_mono Rz β₁
      (f := fun U' => (1 - α) * (u i U') ^ 2 - ((1 - α) / α) * (d i U') ^ 2)
      (g := fun U' => (v i U') ^ 2)
      ((continuous_const.mul ((hu_cont i).pow 2)).sub (continuous_const.mul ((hd_cont i).pow 2)))
      ((hv_cont i).pow 2) U fun w => hpt _
    rw [regionGibbsProject_sub Rz β₁
          (f := fun U' => (1 - α) * (u i U') ^ 2)
          (g := fun U' => ((1 - α) / α) * (d i U') ^ 2)
          (continuous_const.mul ((hu_cont i).pow 2))
          (continuous_const.mul ((hd_cont i).pow 2)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
    have hd_i := hd_le i hi
    have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
    have hmul := mul_le_mul_of_nonneg_left hd_i hca_nn
    linarith
  -- 1) Upper bound on `P_{Rz, β₂}(patchQuadY β₂)` in terms of `P_{Rz, β₁}(patchQuadY β₁)`
  have hY2_le_Y1 :
      regionGibbsProject Rz β₂ (patchQuadY L k β₂ z f) U ≤
        (1 + 6 * α) * (1 + ε)⁻¹ * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U := by
    have hrad := regionGibbsProject_twoCoupling_le_of_nonneg hN Rz β₁ β₂
      (continuous_patchQuadY L k β₂ z hf)
      (fun U' => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)) U
    have hexp_le : Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes Rz).card : ℝ)) ≤ 1 + ε := by
      have h1 : Real.exp (2 * |β₂ - β₁| * ((regionIncidentPlaquettes Rz).card : ℝ)) ≤
          Real.exp (2 * |β₂ - β₁| * M) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hMz (by positivity))
      dsimp only [ε]; linarith
    have hP1Y2_nn : 0 ≤ regionGibbsProject Rz β₁ (patchQuadY L k β₂ z f) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have hP1Y2_le :
        regionGibbsProject Rz β₁ (patchQuadY L k β₂ z f) U ≤
          (1 + 2 * α) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U := by
      unfold patchQuadY
      rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
            (fun i U' => rad6WeightY (gridRangeDist (i - z)) * (v i U') ^ 2)
            (fun i _ => continuous_const.mul ((hv_cont i).pow 2)) U,
        regionGibbsProject_finsetSum Rz β₁ Finset.univ
          (fun i U' => rad6WeightY (gridRangeDist (i - z)) * (u i U') ^ 2)
          (fun i _ => continuous_const.mul ((hu_cont i).pow 2)) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · have hv_i := mul_le_mul_of_nonneg_left (hv_upper i (by omega)) (rad6WeightY_nonneg (gridRangeDist (i - z)))
        linarith
      · rw [rad6WeightY_eq_zero_of_ge_five (by omega)]; simp
    have hP1Y1_nn : 0 ≤ regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have hprod_le : (1 + ε) * (1 + 2 * α) ≤ (1 + 6 * α) * (1 + ε)⁻¹ := by
      have h1e_pos : 0 < 1 + ε := by linarith
      rw [le_mul_inv_iff₀ h1e_pos]
      have hε_a : ε ≤ α / 2160 := by linarith
      nlinarith
    calc
      regionGibbsProject Rz β₂ (patchQuadY L k β₂ z f) U
          ≤ (1 + ε) * regionGibbsProject Rz β₁ (patchQuadY L k β₂ z f) U :=
            le_trans hrad (mul_le_mul_of_nonneg_right hexp_le hP1Y2_nn)
      _ ≤ (1 + ε) * ((1 + 2 * α) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U) :=
            mul_le_mul_of_nonneg_left hP1Y2_le (by linarith)
      _ = ((1 + ε) * (1 + 2 * α)) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U := by ring
      _ ≤ ((1 + 6 * α) * (1 + ε)⁻¹) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U :=
            mul_le_mul_of_nonneg_right hprod_le hP1Y1_nn
      _ = (1 + 6 * α) * (1 + ε)⁻¹ * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U := by ring
  -- 2) Combined lower bound on `P_{Rz, β₁}((patchOpX β₂)² + (1/1000) patchQuadX β₂)`
  have hX_comb :
      (1 - 2 * α) *
        (regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U +
          ((1 : ℝ) / 1000) * regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U) ≤
      regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₂ z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β₁ (patchQuadX L k β₂ z f) U := by
    have hXdiff_le :
        regionGibbsProject Rz β₁
          (fun U' => (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2) U ≤
        4651 * ε ^ 2 * regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U := by
      have hpt : ∀ U' : GaugeConfig N L,
          (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2 ≤
            4651 * ∑ i : BlockGrid4D k,
              rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 := by
        intro U'
        have hsub_sum : patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U' =
            ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U' := by
          unfold patchOpX
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by dsimp [u, v, d]; ring
        rw [hsub_sum]
        have hcs := weighted_finset_sq_sum_le Finset.univ
          (fun i : BlockGrid4D k => rad6WeightW (gridRangeDist (i - z)))
          (fun i => d i U') (fun i _ => rad6WeightW_nonneg _)
        have hsum_nn : 0 ≤ ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
        exact le_trans hcs (mul_le_mul_of_nonneg_right (sum_rad6WeightW_le_4651 hk z) hsum_nn)
      have hsum_cont : Continuous (fun U' => ∑ i : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul ((hd_cont i).pow 2)
      have hmono := regionGibbsProject_mono Rz β₁
        (f := fun U' => (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2)
        (g := fun U' => 4651 * ∑ i : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
        (((continuous_patchOpX L k β₂ z hf).sub (continuous_patchOpX L k β₁ z hf)).pow 2)
        (continuous_const.mul hsum_cont) U fun w => hpt _
      rw [regionGibbsProject_const_mul,
        regionGibbsProject_finsetSum Rz β₁ Finset.univ
          (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
          (fun i _ => continuous_const.mul ((hd_cont i).pow 2)) U] at hmono
      have hterm_le :
          (∑ i : BlockGrid4D k,
            regionGibbsProject Rz β₁
              (fun U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) U) ≤
          ε ^ 2 * regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U := by
        unfold patchQuadX
        rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
              (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (u i U') ^ 2)
              (fun i _ => continuous_const.mul ((hu_cont i).pow 2)) U,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
        by_cases hi5 : gridRangeDist (i - z) ≤ 5
        · have hdi := mul_le_mul_of_nonneg_left (hd_le i (by omega)) (rad6WeightW_nonneg (gridRangeDist (i - z)))
          linarith
        · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
      nlinarith
    have hX2_sq_lb :
        (1 - α) * regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U -
          ((1 - α) / α) * (4651 * ε ^ 2) *
            regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U ≤
        regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₂ z f U') ^ 2) U := by
      have hpt : ∀ U' : GaugeConfig N L,
          (1 - α) * (patchOpX L k β₁ z f U') ^ 2 -
            ((1 - α) / α) * (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2 ≤
          (patchOpX L k β₂ z f U') ^ 2 := by
        intro U'
        have heq : patchOpX L k β₂ z f U' =
            patchOpX L k β₁ z f U' + (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') := by ring
        conv_rhs => rw [heq]
        exact sq_add_lower_alpha hα_pos _ _
      have hc1 := (continuous_patchOpX L k β₁ z hf).pow 2
      have hcd := ((continuous_patchOpX L k β₂ z hf).sub (continuous_patchOpX L k β₁ z hf)).pow 2
      have hmono := regionGibbsProject_mono Rz β₁
        (f := fun U' => (1 - α) * (patchOpX L k β₁ z f U') ^ 2 -
          ((1 - α) / α) * (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2)
        (g := fun U' => (patchOpX L k β₂ z f U') ^ 2)
        ((continuous_const.mul hc1).sub (continuous_const.mul hcd))
        ((continuous_patchOpX L k β₂ z hf).pow 2) U fun w => hpt _
      rw [regionGibbsProject_sub Rz β₁
            (f := fun U' => (1 - α) * (patchOpX L k β₁ z f U') ^ 2)
            (g := fun U' => ((1 - α) / α) * (patchOpX L k β₂ z f U' - patchOpX L k β₁ z f U') ^ 2)
            (continuous_const.mul hc1) (continuous_const.mul hcd) U,
        regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
      have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
      have hmul := mul_le_mul_of_nonneg_left hXdiff_le hca_nn
      nlinarith
    have hQX2_lb :
        (1 - α - ((1 - α) / α) * ε ^ 2) *
          regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U ≤
        regionGibbsProject Rz β₁ (patchQuadX L k β₂ z f) U := by
      unfold patchQuadX
      rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (u i U') ^ 2)
            (fun i _ => continuous_const.mul ((hu_cont i).pow 2)) U,
        regionGibbsProject_finsetSum Rz β₁ Finset.univ
          (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (v i U') ^ 2)
          (fun i _ => continuous_const.mul ((hv_cont i).pow 2)) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · have hvi := mul_le_mul_of_nonneg_left (hv_lower i (by omega)) (rad6WeightW_nonneg (gridRangeDist (i - z)))
        linarith
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
    have hX1_nn : 0 ≤ regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ => sq_nonneg _
    have hQX1_nn : 0 ≤ regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
    have hcoef_qx :
        ((1 - 2 * α) : ℝ) / 1000 ≤
          ((1 : ℝ) / 1000) * (1 - α - ((1 - α) / α) * ε ^ 2) -
            ((1 - α) / α) * (4651 * ε ^ 2) := by
      have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
      have hmul_e : ((1 - α) / α) * ε ^ 2 ≤ ((1 - α) / α) * (α ^ 2 / 4665600) :=
        mul_le_mul_of_nonneg_left hε_sq_le hca_nn
      have hsimp : ((1 - α) / α) * (α ^ 2 / 4665600) = (1 - α) * α / 4665600 := by
        have hne : α ≠ 0 := ne_of_gt hα_pos
        calc ((1 - α) / α) * (α ^ 2 / 4665600)
            = ((1 - α) * α) * (α / α) / 4665600 := by ring
          _ = (1 - α) * α / 4665600 := by rw [div_self hne, mul_one]
      rw [hsimp] at hmul_e
      have ha_nn : 0 ≤ α * α := mul_self_nonneg α
      linarith
    have h1m2_le : 1 - 2 * α ≤ 1 - α := by linarith
    have hx1_mul : (1 - 2 * α) * regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U ≤
        (1 - α) * regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U :=
      mul_le_mul_of_nonneg_right h1m2_le hX1_nn
    have hqx1_mul : (((1 - 2 * α) : ℝ) / 1000) * regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U ≤
        (((1 : ℝ) / 1000) * (1 - α - ((1 - α) / α) * ε ^ 2) - ((1 - α) / α) * (4651 * ε ^ 2)) *
          regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U :=
      mul_le_mul_of_nonneg_right hcoef_qx hQX1_nn
    linarith [hX2_sq_lb, hQX2_lb, hx1_mul, hqx1_mul]
  -- 3) Lower bound on `P_{Rz, β₁}(patchShellMixedQuad β₂)`
  have hMix_lb :
      (1 - 2 * α) * ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β₁ (patchShellMixedQuad L k β₁ z f) U -
        (α / 100) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U ≤
      ((5922871 : ℝ) / 8682000) *
        regionGibbsProject Rz β₁ (patchShellMixedQuad L k β₂ z f) U := by
    have hpair_lb : ∀ (i j : BlockGrid4D k),
        gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
        (1 - 2 * α) *
          regionGibbsProject Rz β₁
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β₁ (u i) U') ^ 2) U -
          (6 * ε ^ 2 / α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U ≤
        regionGibbsProject Rz β₁
          (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U') ^ 2) U := by
      intro i j hi4 hj6
      let a : GaugeConfig N L → ℝ := regionGibbsResidual (overlapBlockLinks L k j) β₁ (u i)
      let b : GaugeConfig N L → ℝ := regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i)
      have ha_cont : Continuous a := continuous_regionGibbsResidual _ β₁ (hu_cont i)
      have hb_cont : Continuous b := continuous_regionGibbsResidual _ β₂ (hv_cont i)
      have hdiff_pt : ∀ U' : GaugeConfig N L,
          (b U' - a U') ^ 2 ≤
            2 * (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
                  regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2 +
              2 * (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2 := by
        intro U'
        have hlin : regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U' - a U' =
            regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U' := by
          dsimp only [a, d]
          unfold regionGibbsResidual
          rw [regionGibbsProject_sub _ β₁ (hv_cont i) (hu_cont i) U']
          ring
        have hsplit : b U' - a U' =
            (b U' - regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') +
              (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') := by
          linarith
        rw [hsplit]
        nlinarith [sq_nonneg ((b U' - regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') -
          regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U')]
      have hc_t1 : Continuous (fun U' =>
          (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
            regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2) :=
        ((continuous_regionGibbsResidual _ β₂ (hv_cont i)).sub
          (continuous_regionGibbsResidual _ β₁ (hv_cont i))).pow 2
      have hc_t2 : Continuous (fun U' =>
          (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2) :=
        (continuous_regionGibbsResidual _ β₁ (hd_cont i)).pow 2
      have hc_2t1 : Continuous (fun U' =>
          (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
            regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2) :=
        continuous_const.mul hc_t1
      have hc_2t2 : Continuous (fun U' =>
          (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2) :=
        continuous_const.mul hc_t2
      have hdiff_int := regionGibbsProject_mono Rz β₁
        (f := fun U' => (b U' - a U') ^ 2)
        (g := fun U' =>
          (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
                regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2 +
            (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2)
        ((hb_cont.sub ha_cont).pow 2)
        (hc_2t1.add hc_2t2) U fun w => hdiff_pt _
      rw [regionGibbsProject_add Rz β₁
            (f := fun U' => (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
              regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2)
            (g := fun U' => (2 : ℝ) * (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2)
            hc_2t1 hc_2t2 U,
        regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hdiff_int
      have hsub_j : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
      have ht1_le :
          regionGibbsProject Rz β₁ (fun U' =>
            (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
              regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2) U ≤
          2 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by
        have h1 := regionGibbsProject_superset_sq_residual_sub_le hN hsub_j β₁ β₂ hMz (hv_cont i) U
        have h2 := regionGibbsProject_superset_sq_residual_le hsub_j β₁ (hv_cont i) U
        have h3 := hv_upper i (by omega)
        have h2a_le : 1 + 2 * α ≤ 2 := by linarith
        have hu_nn : 0 ≤ regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U :=
          regionGibbsProject_nonneg Rz β₁ U fun _ => sq_nonneg _
        calc
          regionGibbsProject Rz β₁ (fun U' =>
              (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U' -
                regionGibbsResidual (overlapBlockLinks L k j) β₁ (v i) U') ^ 2) U
              ≤ ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (v i U') ^ 2) U :=
                le_trans h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
          _ ≤ ε ^ 2 * ((1 + 2 * α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) :=
                mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ ≤ ε ^ 2 * (2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2a_le hu_nn) (sq_nonneg _)
          _ = 2 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by ring
      have ht2_le :
          regionGibbsProject Rz β₁
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β₁ (d i) U') ^ 2) U ≤
          ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U :=
        le_trans (regionGibbsProject_superset_sq_residual_le hsub_j β₁ (hd_cont i) U)
          (hd_le i (by omega))
      have hba_le : regionGibbsProject Rz β₁ (fun U' => (b U' - a U') ^ 2) U ≤
          6 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by linarith
      have hb_pt : ∀ U' : GaugeConfig N L,
          (1 - α) * (a U') ^ 2 - ((1 - α) / α) * (b U' - a U') ^ 2 ≤ (b U') ^ 2 := by
        intro U'
        have heq : b U' = a U' + (b U' - a U') := by ring
        conv_rhs => rw [heq]
        exact sq_add_lower_alpha hα_pos _ _
      have hb_int := regionGibbsProject_mono Rz β₁
        (f := fun U' => (1 - α) * (a U') ^ 2 - ((1 - α) / α) * (b U' - a U') ^ 2)
        (g := fun U' => (b U') ^ 2)
        ((continuous_const.mul (ha_cont.pow 2)).sub
          (continuous_const.mul ((hb_cont.sub ha_cont).pow 2)))
        (hb_cont.pow 2) U fun w => hb_pt _
      rw [regionGibbsProject_sub Rz β₁
            (f := fun U' => (1 - α) * (a U') ^ 2)
            (g := fun U' => ((1 - α) / α) * (b U' - a U') ^ 2)
            (continuous_const.mul (ha_cont.pow 2))
            (continuous_const.mul ((hb_cont.sub ha_cont).pow 2)) U,
        regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hb_int
      have ha_nn : 0 ≤ regionGibbsProject Rz β₁ (fun U' => (a U') ^ 2) U :=
        regionGibbsProject_nonneg Rz β₁ U fun _ => sq_nonneg _
      have hu_nn : 0 ≤ regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U :=
        regionGibbsProject_nonneg Rz β₁ U fun _ => sq_nonneg _
      have hca_nn : 0 ≤ (1 - α) / α := div_nonneg (by linarith) (le_of_lt hα_pos)
      have hca_le : (1 - α) / α ≤ 1 / α := div_le_div_of_nonneg_right (by linarith) (le_of_lt hα_pos)
      have hmul1 := mul_le_mul_of_nonneg_left hba_le hca_nn
      have hmul2 : ((1 - α) / α) * (6 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) ≤
          (1 / α) * (6 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) :=
        mul_le_mul_of_nonneg_right hca_le (by positivity)
      have hrew_div : (1 / α) * (6 * ε ^ 2 * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) =
          (6 * ε ^ 2 / α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U := by ring
      have ha_sub : (1 - 2 * α) * regionGibbsProject Rz β₁ (fun U' => (a U') ^ 2) U ≤
          (1 - α) * regionGibbsProject Rz β₁ (fun U' => (a U') ^ 2) U :=
        mul_le_mul_of_nonneg_right (by linarith) ha_nn
      dsimp only [a, b] at hb_int ha_sub
      linarith
    -- Sum `hpair_lb` over `i` and `j`
    unfold patchShellMixedQuad
    rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
          (fun i U' => ∑ j : BlockGrid4D k,
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β₁ (u i) U') ^ 2)
          (fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_regionGibbsResidual _ β₁ (hu_cont i)).pow 2)) U,
      regionGibbsProject_finsetSum Rz β₁ Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β₂ (hv_cont i)).pow 2)) U]
    have hsum_i :
        (1 - 2 * α) *
          (∑ i : BlockGrid4D k,
            regionGibbsProject Rz β₁
              (fun U' => ∑ j : BlockGrid4D k,
                (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                  (regionGibbsResidual (overlapBlockLinks L k j) β₁ (u i) U') ^ 2) U) -
          (4380 * (6 * ε ^ 2 / α)) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U ≤
        ∑ i : BlockGrid4D k,
          regionGibbsProject Rz β₁
            (fun U' => ∑ j : BlockGrid4D k,
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U') ^ 2) U := by
      unfold patchQuadY
      rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
            (fun i U' => rad6WeightY (gridRangeDist (i - z)) * (u i U') ^ 2)
            (fun i _ => continuous_const.mul ((hu_cont i).pow 2)) U,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_finsetSum Rz β₁ Finset.univ
            (fun j U' =>
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (regionGibbsResidual (overlapBlockLinks L k j) β₁ (u i) U') ^ 2)
            (fun j _ => continuous_const.mul
              ((continuous_regionGibbsResidual _ β₁ (hu_cont i)).pow 2)) U,
        regionGibbsProject_finsetSum Rz β₁ Finset.univ
          (fun j U' =>
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β₂ (v i) U') ^ 2)
          (fun j _ => continuous_const.mul
            ((continuous_regionGibbsResidual _ β₂ (hv_cont i)).pow 2)) U,
        regionGibbsProject_const_mul]
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · let S6 := Finset.univ.filter (fun j : BlockGrid4D k => gridRangeDist (j - z) = 6)
        have hS6_eq : ∀ (β' : ℝ) (g : GaugeConfig N L → ℝ),
            (∑ j : BlockGrid4D k,
              regionGibbsProject Rz β₁
                (fun U' =>
                  (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                    (regionGibbsResidual (overlapBlockLinks L k j) β' g U') ^ 2) U) =
            ∑ j ∈ S6, rad6WeightY (gridRangeDist (i - z)) *
              regionGibbsProject Rz β₁
                (fun U' => (regionGibbsResidual (overlapBlockLinks L k j) β' g U') ^ 2) U := by
          intro β' g
          rw [← Finset.sum_subset (Finset.subset_univ S6)]
          · refine Finset.sum_congr rfl fun j hj => ?_
            have hj6 : gridRangeDist (j - z) = 6 := (Finset.mem_filter.mp hj).2
            simp only [hj6, ↓reduceIte]
            exact regionGibbsProject_const_mul Rz β₁ _ _ U
          · intro j _ hj_not
            have hj_ne : gridRangeDist (j - z) ≠ 6 := fun h =>
              hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp only [hj_ne, ↓reduceIte, zero_mul]
            exact regionGibbsProject_const Rz β₁ 0 U
        rw [hS6_eq β₁ (u i), hS6_eq β₂ (v i)]
        have hcS6 : (S6.card : ℝ) = 4380 := by
          exact_mod_cast card_shellSix_eq_4380 hk z
        have h4380 :
            (4380 * (6 * ε ^ 2 / α)) *
              (rad6WeightY (gridRangeDist (i - z)) *
                regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) =
            ∑ _j ∈ S6,
              rad6WeightY (gridRangeDist (i - z)) *
                ((6 * ε ^ 2 / α) * regionGibbsProject Rz β₁ (fun U' => (u i U') ^ 2) U) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcS6]; ring
        rw [h4380, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj6 : gridRangeDist (j - z) = 6 := (Finset.mem_filter.mp hj).2
        have hp := mul_le_mul_of_nonneg_left (hpair_lb i j hi4 hj6) (rad6WeightY_nonneg (gridRangeDist (i - z)))
        linarith
      · have hy0 : rad6WeightY (gridRangeDist (i - z)) = 0 :=
          rad6WeightY_eq_zero_of_ge_five (by omega)
        simp [hy0, regionGibbsProject_const]
    have hY1_nn : 0 ≤ regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have herr_le :
        ((5922871 : ℝ) / 8682000) * (4380 * (6 * ε ^ 2 / α)) ≤ α / 100 := by
      have hdiv : 6 * ε ^ 2 / α ≤ 6 * (α ^ 2 / 4665600) / α := by
        have h1 : 6 * ε ^ 2 ≤ 6 * (α ^ 2 / 4665600) := by linarith
        exact div_le_div_of_nonneg_right h1 (le_of_lt hα_pos)
      have hsimp : 6 * (α ^ 2 / 4665600) / α = α / 777600 := by
        have hne : α ≠ 0 := ne_of_gt hα_pos
        calc 6 * (α ^ 2 / 4665600) / α
            = (α / 777600) * (α / α) := by ring
          _ = α / 777600 := by rw [div_self hne, mul_one]
      rw [hsimp] at hdiv
      linarith
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_i (by norm_num : (0 : ℝ) ≤ 5922871 / 8682000)
    have hmul_err := mul_le_mul_of_nonneg_right herr_le hY1_nn
    linarith
  -- 4) Combine all 3 pieces under `P_{Rz, β₁}` and transfer to `P_{Rz, β₂}`!
  have hRHS1 := hJ₁ f hf hfg z U
  have hRHS1_split :
      regionGibbsProject Rz β₁
        (fun U' =>
          (patchOpX L k β₁ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₁ z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₁ z f U') U =
      regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₁ z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β₁ (patchQuadX L k β₁ z f) U +
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β₁ (patchShellMixedQuad L k β₁ z f) U := by
    rw [regionGibbsProject_add Rz β₁
          (f := fun U' => (patchOpX L k β₁ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₁ z f U')
          (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₁ z f U')
          (((continuous_patchOpX L k β₁ z hf).pow 2).add
            (continuous_const.mul (continuous_patchQuadX L k β₁ z hf)))
          (continuous_const.mul (continuous_patchShellMixedQuad L k β₁ z hf)) U,
      regionGibbsProject_add Rz β₁
        (f := fun U' => (patchOpX L k β₁ z f U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β₁ z f U')
        ((continuous_patchOpX L k β₁ z hf).pow 2)
        (continuous_const.mul (continuous_patchQuadX L k β₁ z hf)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  have hRHS2_split_P1 :
      regionGibbsProject Rz β₁
        (fun U' =>
          (patchOpX L k β₂ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U =
      regionGibbsProject Rz β₁ (fun U' => (patchOpX L k β₂ z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β₁ (patchQuadX L k β₂ z f) U +
        ((5922871 : ℝ) / 8682000) * regionGibbsProject Rz β₁ (patchShellMixedQuad L k β₂ z f) U := by
    rw [regionGibbsProject_add Rz β₁
          (f := fun U' => (patchOpX L k β₂ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U')
          (g := fun U' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U')
          (((continuous_patchOpX L k β₂ z hf).pow 2).add
            (continuous_const.mul (continuous_patchQuadX L k β₂ z hf)))
          (continuous_const.mul (continuous_patchShellMixedQuad L k β₂ z hf)) U,
      regionGibbsProject_add Rz β₁
        (f := fun U' => (patchOpX L k β₂ z f U') ^ 2)
        (g := fun U' => ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U')
        ((continuous_patchOpX L k β₂ z hf).pow 2)
        (continuous_const.mul (continuous_patchQuadX L k β₂ z hf)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  have hP1_RHS2_ge :
      ((1 - 2 * α) * θ₁ - α / 100) * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U ≤
        regionGibbsProject Rz β₁
          (fun U' =>
            (patchOpX L k β₂ z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U := by
    rw [hRHS1_split] at hRHS1
    rw [hRHS2_split_P1]
    have h1m2a_nn : 0 ≤ 1 - 2 * α := by linarith
    have hmul_rhs1 := mul_le_mul_of_nonneg_left hRHS1 h1m2a_nn
    linarith [hX_comb, hMix_lb, hmul_rhs1]
  have hRHS2_cont : Continuous (fun U' =>
      (patchOpX L k β₂ z f U') ^ 2 +
        ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
        ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') :=
    (((continuous_patchOpX L k β₂ z hf).pow 2).add
      (continuous_const.mul (continuous_patchQuadX L k β₂ z hf))).add
      (continuous_const.mul (continuous_patchShellMixedQuad L k β₂ z hf))
  have hRHS2_nn : ∀ U', 0 ≤
      (patchOpX L k β₂ z f U') ^ 2 +
        ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
        ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U' := by
    intro U'
    have hqx : 0 ≤ patchQuadX L k β₂ z f U' :=
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
    have hqm : 0 ≤ patchShellMixedQuad L k β₂ z f U' :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by split_ifs; exact rad6WeightY_nonneg _; exact le_refl 0) (sq_nonneg _)
    nlinarith [sq_nonneg (patchOpX L k β₂ z f U')]
  have hP2_RHS2_ge :
      (1 + ε)⁻¹ *
        regionGibbsProject Rz β₁
          (fun U' =>
            (patchOpX L k β₂ z f U') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U ≤
      regionGibbsProject Rz β₂
        (fun U' =>
          (patchOpX L k β₂ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U := by
    have hlb := exp_neg_mul_regionGibbsProject_le_of_nonneg hN Rz β₁ β₂ hRHS2_cont hRHS2_nn U
    have hexp_ge : (1 + ε)⁻¹ ≤
        Real.exp (-2 * |β₂ - β₁| * ((regionIncidentPlaquettes Rz).card : ℝ)) := by
      have h1 : (1 + ε)⁻¹ = Real.exp (-2 * |β₂ - β₁| * M) := by
        dsimp only [ε]; ring_nf
        rw [Real.exp_neg]
      rw [h1]
      exact Real.exp_le_exp.mpr (by
        have hmul := mul_le_mul_of_nonneg_left hMz (show (0 : ℝ) ≤ 2 * |β₂ - β₁| by positivity)
        linarith)
    have hP1_nn : 0 ≤ regionGibbsProject Rz β₁
        (fun U' =>
          (patchOpX L k β₂ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U :=
      regionGibbsProject_nonneg Rz β₁ U fun _ => hRHS2_nn _
    exact le_trans (mul_le_mul_of_nonneg_right hexp_ge hP1_nn) hlb
  -- Put `hY2_le_Y1`, `hP1_RHS2_ge`, and `hP2_RHS2_ge` together!
  by_cases hnum_pos : 0 ≤ (1 - 2 * α) * θ₁ - α / 100
  · have h6a_pos : 0 < 1 + 6 * α := by linarith
    have hdiv_nn : 0 ≤ ((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α) :=
      div_nonneg hnum_pos (le_of_lt h6a_pos)
    calc
      (((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α)) *
          regionGibbsProject Rz β₂ (patchQuadY L k β₂ z f) U
          ≤ (((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α)) *
              ((1 + 6 * α) * (1 + ε)⁻¹ * regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U) :=
            mul_le_mul_of_nonneg_left hY2_le_Y1 hdiv_nn
      _ = (1 + ε)⁻¹ *
            (((1 - 2 * α) * θ₁ - α / 100) *
              regionGibbsProject Rz β₁ (patchQuadY L k β₁ z f) U) := by
            field_simp [ne_of_gt h6a_pos]
      _ ≤ (1 + ε)⁻¹ *
            regionGibbsProject Rz β₁
              (fun U' =>
                (patchOpX L k β₂ z f U') ^ 2 +
                  ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
                  ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U :=
            mul_le_mul_of_nonneg_left hP1_RHS2_ge (by positivity)
      _ ≤ regionGibbsProject Rz β₂
            (fun U' =>
              (patchOpX L k β₂ z f U') ^ 2 +
                ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
                ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U :=
            hP2_RHS2_ge
  · -- Negative target `θ₂ < 0` is trivial since `LHS ≤ 0 ≤ RHS`!
    have hneg : ((1 - 2 * α) * θ₁ - α / 100) / (1 + 6 * α) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hnum_pos)) (by linarith)
    have hY2_nn : 0 ≤ regionGibbsProject Rz β₂ (patchQuadY L k β₂ z f) U :=
      regionGibbsProject_nonneg Rz β₂ U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have hRHS2_P2_nn : 0 ≤ regionGibbsProject Rz β₂
        (fun U' =>
          (patchOpX L k β₂ z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β₂ z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β₂ z f U') U :=
      regionGibbsProject_nonneg Rz β₂ U fun _ => hRHS2_nn _
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hY2_nn) hRHS2_P2_nn


/-- Monotonicity of `HasJointPatchShellCoercivity` with respect to the shell threshold `θ`. -/
theorem hasJointPatchShellCoercivity_of_le
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ₁ θ₂ : ℝ} (hle : θ₂ ≤ θ₁)
    (hJ : HasJointPatchShellCoercivity N L k β θ₁) :
    HasJointPatchShellCoercivity N L k β θ₂ := by
  intro f hf hfg z U
  have hY_nn : 0 ≤ regionGibbsProject (patchShellLinks L k z) β (patchQuadY L k β z f) U :=
    regionGibbsProject_nonneg (patchShellLinks L k z) β U fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right hle hY_nn) (hJ f hf hfg z U)

/-- **Explicit 4D-Volume-Independent Interacting Positive-Coupling Radius `β_J(b) > 0` for `(J)`**:
`β_J(b) := ln(1 + 1 / 21600) / (2 · 280900224 · b⁴) > 0`, depending ONLY on the coarse block
scale `b : ℕ` and strictly independent of the 4D torus dimensions `L 0, L 1, L 2, L 3` and the
rank `N` of `SU(N)`. -/
noncomputable def jointPatchShellPositiveCouplingRadius (b : ℕ) : ℝ :=
  Real.log (1 + (1 : ℝ) / 21600) / (2 * (280900224 * (b : ℝ) ^ 4))

/-- `jointPatchShellPositiveCouplingRadius b > 0` for every `b ≥ 1`. -/
theorem jointPatchShellPositiveCouplingRadius_pos {b : ℕ} (hb : 1 ≤ b) :
    0 < jointPatchShellPositiveCouplingRadius b := by
  unfold jointPatchShellPositiveCouplingRadius
  have hlog_pos : 0 < Real.log (1 + (1 : ℝ) / 21600) :=
    Real.log_pos (by norm_num)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  exact div_pos hlog_pos (by positivity)

/-- **Unconditional Interacting Positive-Coupling All-Torus Satisfaction of `(J)` (`θ = 57 / 1000`)**:
For **every** `N ≥ 1`, **every** coarse block scale `b ≥ 24`, **every** 4D torus `L` satisfying
`∀ ν : Fin 4, 40 * b ≤ L ν` (arbitrarily large `L → ∞`), and **every** interacting coupling `β ∈ ℝ`
with `|β| ≤ jointPatchShellPositiveCouplingRadius b` (in particular strictly positive interacting
`4D SU(N)` Yang–Mills couplings `0 < β ≤ β_J(b)`),
`HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β (57 / 1000)` holds
**unconditionally** (`0` unproved hypotheses). -/
theorem hasJointPatchShellCoercivity_target_of_abs_beta_le
    {N b : ℕ} (hN : 1 ≤ N) (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    {β : ℝ} (hβ : |β| ≤ jointPatchShellPositiveCouplingRadius b) :
    HasJointPatchShellCoercivity N L (canonicalBlockGridCount b L) β ((57 : ℝ) / 1000) := by
  set k : Fin 4 → ℕ := canonicalBlockGridCount b L
  rcases canonicalBlockGridCount_properties hb hL with ⟨hk40, _, _, hscale_up⟩
  have hk12 : ∀ μ : Fin 4, 12 < k μ := fun μ => by
    dsimp only [k]; have := hk40 μ; omega
  set M : ℝ := 280900224 * (b : ℝ) ^ 4
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hM_bound : ∀ z : BlockGrid4D k,
      ((regionIncidentPlaquettes (patchShellLinks L k z)).card : ℝ) ≤ M := fun z => by
    dsimp only [M]
    exact_mod_cast card_regionIncidentPlaquettes_patchShellLinks_le (by omega) hk12 hscale_up z
  have hexp_le :
      2160 * (Real.exp (2 * |β - 0| * M) - 1) ≤ (1 : ℝ) / 10 := by
    have habs_le : 2 * |β - 0| * M ≤ Real.log (1 + (1 : ℝ) / 21600) := by
      rw [sub_zero]
      have hmul : 2 * |β| * M ≤ 2 * jointPatchShellPositiveCouplingRadius b * M := by
        nlinarith [abs_nonneg β]
      have hrad_eq : 2 * jointPatchShellPositiveCouplingRadius b * M =
          Real.log (1 + (1 : ℝ) / 21600) := by
        unfold jointPatchShellPositiveCouplingRadius
        dsimp only [M]
        have h2M_ne : (2 : ℝ) * (280900224 * (b : ℝ) ^ 4) ≠ 0 := ne_of_gt (by positivity)
        field_simp [h2M_ne]
      linarith
    have hexp1 : Real.exp (2 * |β - 0| * M) ≤ 1 + (1 : ℝ) / 21600 := by
      calc
        Real.exp (2 * |β - 0| * M)
            ≤ Real.exp (Real.log (1 + (1 : ℝ) / 21600)) := Real.exp_le_exp.mpr habs_le
        _ = 1 + (1 : ℝ) / 21600 := Real.exp_log (by norm_num)
    linarith
  have hJ_near :=
    hasJointPatchShellCoercivity_of_near_coupling hN hk12 hM_bound
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)
      (by norm_num : (1 : ℝ) / 10 ≤ 1 / 3)
      hexp_le
      (hasJointPatchShellCoercivity_zero_coupling N L k)
  exact hasJointPatchShellCoercivity_of_le (by norm_num) hJ_near

/-- **Unconditional Interacting Positive-Coupling All-Torus 4D Bulk Slab Covariance Contraction**:
For **every** `N ≥ 1`, **every** `b ≥ 24`, **every** 4D torus `L` with `L 0 = 2 * M` and
`∀ ν : Fin 4, 40 * b ≤ L ν`, **every** centered slab separation `ℓ ≥ 2 * b`, and **every**
interacting coupling `β ∈ ℝ` satisfying `|β| ≤ jointPatchShellPositiveCouplingRadius b`
(`β_J(b) > 0` strictly independent of `L` and `N`),
`HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β jointPatchShellTargetContraction` holds
unconditionally with `jointPatchShellTargetContraction = √(480713295600 / 480714242939) < 1`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_abs_beta_le_jointPatchShell
    {N b M ℓ : ℕ} (hN : 1 ≤ N) (hb : 24 ≤ b)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (heven : L 0 = 2 * M) (hL : ∀ ν : Fin 4, 40 * b ≤ L ν)
    (hℓ : 2 * b ≤ ℓ)
    {β : ℝ} (hβ : |β| ≤ jointPatchShellPositiveCouplingRadius b) :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      jointPatchShellTargetContraction := by
  set k : Fin 4 → ℕ := canonicalBlockGridCount b L
  rcases canonicalBlockGridCount_properties hb hL with ⟨hk40, hdvd, hscale, hscale_up⟩
  have hsep : 9 * L 0 < 5 * k 0 * ℓ := by
    have hk0_pos : 0 < k 0 := by dsimp only [k]; have := hk40 0; omega
    calc
      9 * L 0 ≤ 9 * (b * k 0) := Nat.mul_le_mul_left 9 (hscale_up 0)
      _ = (9 * b) * k 0 := by ring
      _ < (10 * b) * k 0 := Nat.mul_lt_mul_of_pos_right (by omega) hk0_pos
      _ = 5 * k 0 * (2 * b) := by ring
      _ ≤ 5 * k 0 * ℓ := Nat.mul_le_mul_left (5 * k 0) hℓ
  simpa only [jointPatchShellCollarContraction_target_eq] using
    hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
      heven (by omega : 2 ≤ ℓ) hsep hk40 hdvd hscale
      (hasJointPatchShellCoercivity_target_of_abs_beta_le hN hb hL hβ)
      jointPatchShellGap_target_pos

/-! ## Section 4: Unified Concrete `(J) + (U)` Continuum OS Mass-Gap Master Bridge -/

/-- **Unified Concrete `(J) + (U)` Continuum OS Hilbert-Space Mass-Gap Master Bridge**:
Combines the concrete 4D range-metric overlapping-block Gibbs Joint Patch-Shell predicate
`HasJointPatchShellCoercivity` (`θ = 57 / 1000`, `γ_6 = 947339 / 534125884 > 0`,
`q_J = √(480713295600 / 480714242939) < 1`) on `canonicalBlockGridCount` with the concrete
multi-step open-box `SU(N)` Lie-exponential Wilson-flow observable `openBoxFlowPlaquetteDefect`
and continuous smoothed marginal-rank witness `smoothedMarginalRankWitness` (`Z ≡ 1`).

All auxiliary positive-window support (`IsMultiTimePosWindowObservable (2 * mseq k)`), exact
centering (`𝔼_β[F_ε] = 0`), distribution-free unit variance (`Var_β(F_ε) ≤ 1`), uniform OS norm
boundedness (`C_β(0) ≤ 1`), and vanishing UV growth hypotheses are discharged **unconditionally**
inside the proof, leaving **only** the two sharp physical Wilson inputs `(J)` (`hmacro_J`) and
`(U)` (`hU_witness`) to construct a non-trivial continuum OS Hilbert space with strictly positive
two-sided physical mass gap
`0 < (-ln q_J) / d_blk ≤ m_gap ≤ (-ln c_uv) / δ`. -/
theorem exists_continuum_osQuotient_massGap_of_jointPatchShell_and_openBoxSmoothedRank
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk c_uv : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk) (hc_pos : 0 < c_uv)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasJointPatchShellCoercivity N L'
          (canonicalBlockGridCount
            (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2) L')
          (βseq k) ((57 : ℝ) / 1000))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ)
    (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α),
      IsClosedPosHalfLink (2 * mseq k) e)
    (εseq : ℕ → ι → ℝ) (hε_pos : ∀ k α, 0 < εseq k α)
    (hU_witness : ∀ᶠ k in atTop,
      c_uv ≤ osCorrelator N (Lseq k) (βseq k)
        (smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α₀)
          (openBoxFlowPlaquetteDefect hN (B_int_seq k α₀) (B_plaq_seq k α₀)
            (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)))
        (mseq k)) :
    let q_J : ℝ := jointPatchShellTargetContraction
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
        (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
          (dtseq k α) (Sseq k α) (p₀_seq k α))
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Fseq k α₀
      | some α => Fseq k α
    c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        c_uv ^ 2 ≤ Γ none none 0 ∧
        Γ none none 0 ≤ 1 ∧
        c_uv ≤ Γ none none 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        (∀ n : ℕ,
          osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
            c_uv ^ (2 * n + 2) ≤
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
            c_uv ^ (n + 2) ≤ Γ none none n ∧
            Γ none none n ≤ Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q_J) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) := by
  let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
    smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
      (openBoxFlowPlaquetteDefect hN (B_int_seq k α) (B_plaq_seq k α)
        (dtseq k α) (Sseq k α) (p₀_seq k α))
  have hY_pos : ∀ k α, IsMultiTimePosWindowObservable (2 * mseq k)
      (openBoxFlowPlaquetteDefect (N := N) hN (B_int_seq k α) (B_plaq_seq k α)
        (dtseq k α) (Sseq k α) (p₀_seq k α)) :=
    fun k α => isMultiTimePosWindowObservable_openBoxFlowPlaquetteDefect hN
      (B_int_seq k α) (B_plaq_seq k α) (hB_plaq k α) (dtseq k α) (Sseq k α) (p₀_seq k α)
      (hp₀ k α)
  have hF_pos : ∀ k α, IsMultiTimePosWindowObservable (2 * mseq k) (Fseq k α) :=
    fun k α => isMultiTimePosWindowObservable_smoothedMarginalRankWitness
      (βseq k) (hε_pos k α) (hY_pos k α)
  have hvar_all : ∀ k α, wilsonVariance N (Lseq k) (βseq k) (Fseq k α) ≤ 1 :=
    fun k α => wilsonVariance_smoothedMarginalRankWitness_le_one (βseq k) (hε_pos k α)
      (hY_pos k α).continuous
  have hW_phys : ∃ R_win : ℝ, 0 ≤ R_win ∧ ∀ᶠ k in atTop,
      ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_win := by
    refine ⟨2 * δ + 1, by positivity, ?_⟩
    have hev : ∀ᶠ k in atTop,
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) < δ + 1 / 2 :=
      hmesh.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hev] with k hk
    push_cast; linarith
  have hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ _ : ι, ((2 * mseq k : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys := by
    rcases hW_phys with ⟨R_win, hR_nn, hev⟩
    exact ⟨R_win, hR_nn, hev.mono fun _ hk _ => hk⟩
  have hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (1 : ℝ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os := by
    refine ⟨1, zero_le_one, Filter.Eventually.of_forall fun k α => ?_⟩
    rw [one_pow, one_mul]
    exact le_trans (osCorrelator_le_wilsonVariance (βseq k) (hF_pos k α).continuous 0)
      (hvar_all k α)
  have huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((1 : ℝ) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0) := by
    intro α
    refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.of_forall fun k => ?_
    dsimp only
    have hmax : max 1 ((1 : ℝ) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)) = 1 := by
      rw [one_pow, one_mul]
      exact max_eq_left (hvar_all k α)
    rw [hmax, Real.log_one, mul_zero, zero_div]
  rcases exists_subseq_continuum_osQuotient_massGap_of_targetJointPatchShell_and_boundedWindow
      hN hΛ hδ hd hc_pos Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh hmacro_J
      (fun k => 2 * mseq k) hW_phys (fun k => Fseq k α₀) (fun k => hF_pos k α₀)
      (Filter.Eventually.of_forall fun k => hvar_all k α₀) hU_witness
      (fun k _ => 2 * mseq k) hR_phys Fseq hF_pos (fun _ _ => (1 : ℝ)) hos_bd huv_os with
    ⟨hc_le1, φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hrest⟩
  have hlim_clean : ∀ (o₁ o₂ : Option ι) (n : ℕ),
      Tendsto
        (fun j =>
          osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
            (match o₁ with | none => Fseq (φ j) α₀ | some α => Fseq (φ j) α)
            (match o₂ with | none => Fseq (φ j) α₀ | some α => Fseq (φ j) α)
            (n * mseq (φ j)))
        atTop (nhds (Γ o₁ o₂ n)) := by
    intro o₁ o₂ n
    have htr := hlim o₁ o₂ n
    cases o₁ <;> cases o₂ <;> simpa only [mul_one, one_mul] using htr
  exact ⟨hc_le1, φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim_clean, hrest⟩

end TruthMines.YangMills4DMassGap
