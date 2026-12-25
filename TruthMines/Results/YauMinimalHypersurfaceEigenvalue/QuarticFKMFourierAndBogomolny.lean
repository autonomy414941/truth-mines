module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.InductiveSphericalPoincare
public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.StiefelHaarAndQuarticFKMGeometry

/-!
# Fourier Mode Reduction, Stiefel Commutator IBP, Bogomolny SOS, and Fiber-Mean Calculus

For the infinite quartic `(1, k)` Ferus–Karcher–Münzner minimal hypersurface family
`M_{1,k}^{2k+2} ⊂ S^{2k+3}` (`k ≥ 1`), this file establishes:

1. **Section 1**: The open Stiefel neighborhood `fkmParamOpenSet k ⊆ ℝ^{2k+4}` containing
   `fkmStiefelEmbed k p = fkmJoin k p.1.1 p.1.2` for all `p : StiefelV2 k`, the ambient `C¹`
   Fourier mode functions `fkmMeanModeAmb`, `fkmCosModeAmb`, `fkmSinModeAmb` constructed via
   `SurfaceIntegralFunctional.hasContPartialsOn_param`, their exact Stiefel partial-derivative
   identities (`stiefelRotGrad`, `stiefelD1`, `stiefelD2`), the `φ`-derivative integration-by-parts
   identities, and `stiefelRot π` mode parity.
2. **Section 2**: Pointwise 1D Fourier-Bessel summation across all `2k + 6` squared components of
   `quarticFKM1k_tangentialGradNormSq_param`, integrated Stiefel mode energies `fkmModeZeroEnergy`
   and `fkmModePosEnergy`, and the parametric Fejér reduction `quarticFKM1k_rayleigh_lower_of_modes`
   reducing Rayleigh-quotient lower bounds on `M_{1,k}^{2k+2}` to mode-by-mode inequalities on
   `StiefelV2 k`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

/-! ## Section 1: Ambient Open Neighborhood `fkmParamOpenSet k` and `C¹` Fourier Mode Calculus -/

/-- Canonical embedding `(e_1, e_2) ↦ fkmJoin k e_1 e_2` of `StiefelV2 k` into `ℝ^{2k+4}`. -/
def fkmStiefelEmbed (k : ℕ) (p : StiefelV2 k) : Fin (2 * k + 4) → ℝ :=
  fkmJoin k p.1.1 p.1.2

lemma continuous_fkmStiefelEmbed (k : ℕ) : Continuous (fkmStiefelEmbed k) := by
  refine continuous_pi (fun a => ?_)
  unfold fkmStiefelEmbed fkmJoin
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1, ha⟩
    exact (continuous_apply ia).comp (continuous_fst.comp continuous_subtype_val)
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    exact (continuous_apply ia).comp (continuous_snd.comp continuous_subtype_val)

lemma fkmLeft_fkmJoin_eq (k : ℕ) (z w : Fin (k + 2) → ℝ) :
    fkmLeft k (fkmJoin k z w) = z := by
  funext i; unfold fkmLeft; exact fkmJoin_leftIdx k z w i

lemma fkmRight_fkmJoin_eq (k : ℕ) (z w : Fin (k + 2) → ℝ) :
    fkmRight k (fkmJoin k z w) = w := by
  funext i; unfold fkmRight; exact fkmJoin_rightIdx k z w i

lemma fkmLeft_fkmStiefelEmbed (k : ℕ) (p : StiefelV2 k) :
    fkmLeft k (fkmStiefelEmbed k p) = p.1.1 :=
  fkmLeft_fkmJoin_eq k p.1.1 p.1.2

lemma fkmRight_fkmStiefelEmbed (k : ℕ) (p : StiefelV2 k) :
    fkmRight k (fkmStiefelEmbed k p) = p.1.2 :=
  fkmRight_fkmJoin_eq k p.1.1 p.1.2

lemma abs_fkmStiefelEmbed_le_one (k : ℕ) (p : StiefelV2 k) (a : Fin (2 * k + 4)) :
    |fkmStiefelEmbed k p a| ≤ 1 := by
  have hsq : (fkmStiefelEmbed k p a) ^ 2 ≤ 1 := by
    unfold fkmStiefelEmbed fkmJoin
    by_cases ha : a.1 < k + 2
    · simp only [ha, ↓reduceDIte]
      have hle : (p.1.1 ⟨a.1, ha⟩) ^ 2 ≤ vecNormSq p.1.1 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (p.1.1 j)) (Finset.mem_univ _)
      linarith [p.2.1]
    · simp only [ha, ↓reduceDIte]
      have hle : (p.1.2 ⟨a.1 - (k + 2), by omega⟩) ^ 2 ≤ vecNormSq p.1.2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (p.1.2 j)) (Finset.mem_univ _)
      linarith [p.2.2.1]
  have h1 : |fkmStiefelEmbed k p a| ^ 2 ≤ (1 : ℝ) ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (fkmStiefelEmbed k p a)]

/-- Ambient linear extension of `quarticFKMParam k (φ, ·)` to all `y ∈ ℝ^{2k+4}`. -/
noncomputable def fkmParamAmbient (k : ℕ) (φ : ℝ) (y : Fin (2 * k + 4) → ℝ) :
    Fin (2 * k + 4) → ℝ :=
  fkmJoin k
    (fun i => Real.cos φ * fkmR1 k * fkmLeft k y i - Real.sin φ * fkmR2 k * fkmRight k y i)
    (fun i => Real.sin φ * fkmR1 k * fkmLeft k y i + Real.cos φ * fkmR2 k * fkmRight k y i)

/-- Explicit matrix representation `fkmParamMat k φ` of `y ↦ fkmParamAmbient k φ y`. -/
noncomputable def fkmParamMat (k : ℕ) (φ : ℝ) (a b : Fin (2 * k + 4)) : ℝ :=
  if _ha : a.1 < k + 2 then
    if _hb : b.1 < k + 2 then
      if a.1 = b.1 then Real.cos φ * fkmR1 k else 0
    else
      if a.1 = b.1 - (k + 2) then -Real.sin φ * fkmR2 k else 0
  else
    if _hb : b.1 < k + 2 then
      if a.1 - (k + 2) = b.1 then Real.sin φ * fkmR1 k else 0
    else
      if a.1 - (k + 2) = b.1 - (k + 2) then Real.cos φ * fkmR2 k else 0

lemma fkmParamAmbient_eq_mat (k : ℕ) (φ : ℝ) (y : Fin (2 * k + 4) → ℝ) :
    fkmParamAmbient k φ y = fun a => (0 : ℝ) + ∑ b : Fin (2 * k + 4), fkmParamMat k φ a b * y b := by
  funext a
  rw [zero_add, fkm_sum_split k]
  unfold fkmParamAmbient fkmJoin fkmParamMat
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1, ha⟩
    have hl : (∑ j : Fin (k + 2),
        (if hb : (fkmLeftIdx k j).1 < k + 2 then
          if a.1 = (fkmLeftIdx k j).1 then Real.cos φ * fkmR1 k else 0
         else if a.1 = (fkmLeftIdx k j).1 - (k + 2) then -Real.sin φ * fkmR2 k else 0) *
        y (fkmLeftIdx k j)) = Real.cos φ * fkmR1 k * fkmLeft k y ia := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ia)]
      have h0 : ∑ j ∈ Finset.univ.erase ia,
          (if hb : (fkmLeftIdx k j).1 < k + 2 then
            if a.1 = (fkmLeftIdx k j).1 then Real.cos φ * fkmR1 k else 0
           else if a.1 = (fkmLeftIdx k j).1 - (k + 2) then -Real.sin φ * fkmR2 k else 0) *
          y (fkmLeftIdx k j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hne : a.1 ≠ j.1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h.symm)
        unfold fkmLeftIdx; simp [j.2, hne]
      rw [h0, add_zero]; unfold fkmLeft fkmLeftIdx; dsimp [ia]; simp [ha]
    have hr : (∑ j : Fin (k + 2),
        (if hb : (fkmRightIdx k j).1 < k + 2 then
          if a.1 = (fkmRightIdx k j).1 then Real.cos φ * fkmR1 k else 0
         else if a.1 = (fkmRightIdx k j).1 - (k + 2) then -Real.sin φ * fkmR2 k else 0) *
        y (fkmRightIdx k j)) = -Real.sin φ * fkmR2 k * fkmRight k y ia := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ia)]
      have h0 : ∑ j ∈ Finset.univ.erase ia,
          (if hb : (fkmRightIdx k j).1 < k + 2 then
            if a.1 = (fkmRightIdx k j).1 then Real.cos φ * fkmR1 k else 0
           else if a.1 = (fkmRightIdx k j).1 - (k + 2) then -Real.sin φ * fkmR2 k else 0) *
          y (fkmRightIdx k j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnb : ¬ (fkmRightIdx k j).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
        have hne : a.1 ≠ (fkmRightIdx k j).1 - (k + 2) := by
          intro h; apply Finset.ne_of_mem_erase hj; apply Fin.ext
          unfold fkmRightIdx at h; dsimp [ia] at h ⊢; omega
        simp [hnb, hne]
      rw [h0, add_zero]
      have hnb : ¬ (fkmRightIdx k ia).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
      have heq : a.1 = (fkmRightIdx k ia).1 - (k + 2) := by unfold fkmRightIdx; dsimp [ia]; omega
      simp only [hnb, ↓reduceDIte, heq, ↓reduceIte]; rfl
    rw [hl, hr]; dsimp [ia]; ring
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    have hl : (∑ j : Fin (k + 2),
        (if hb : (fkmLeftIdx k j).1 < k + 2 then
          if a.1 - (k + 2) = (fkmLeftIdx k j).1 then Real.sin φ * fkmR1 k else 0
         else if a.1 - (k + 2) = (fkmLeftIdx k j).1 - (k + 2) then Real.cos φ * fkmR2 k else 0) *
        y (fkmLeftIdx k j)) = Real.sin φ * fkmR1 k * fkmLeft k y ia := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ia)]
      have h0 : ∑ j ∈ Finset.univ.erase ia,
          (if hb : (fkmLeftIdx k j).1 < k + 2 then
            if a.1 - (k + 2) = (fkmLeftIdx k j).1 then Real.sin φ * fkmR1 k else 0
           else if a.1 - (k + 2) = (fkmLeftIdx k j).1 - (k + 2) then Real.cos φ * fkmR2 k else 0) *
          y (fkmLeftIdx k j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hne : a.1 - (k + 2) ≠ j.1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h.symm)
        unfold fkmLeftIdx; simp [j.2, hne]
      rw [h0, add_zero]
      have hia : (fkmLeftIdx k ia).1 < k + 2 := ia.2
      have heq : a.1 - (k + 2) = (fkmLeftIdx k ia).1 := rfl
      simp only [hia, ↓reduceDIte, heq, ↓reduceIte]; rfl
    have hr : (∑ j : Fin (k + 2),
        (if hb : (fkmRightIdx k j).1 < k + 2 then
          if a.1 - (k + 2) = (fkmRightIdx k j).1 then Real.sin φ * fkmR1 k else 0
         else if a.1 - (k + 2) = (fkmRightIdx k j).1 - (k + 2) then Real.cos φ * fkmR2 k else 0) *
        y (fkmRightIdx k j)) = Real.cos φ * fkmR2 k * fkmRight k y ia := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ia)]
      have h0 : ∑ j ∈ Finset.univ.erase ia,
          (if hb : (fkmRightIdx k j).1 < k + 2 then
            if a.1 - (k + 2) = (fkmRightIdx k j).1 then Real.sin φ * fkmR1 k else 0
           else if a.1 - (k + 2) = (fkmRightIdx k j).1 - (k + 2) then Real.cos φ * fkmR2 k else 0) *
          y (fkmRightIdx k j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnb : ¬ (fkmRightIdx k j).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
        have hne : a.1 - (k + 2) ≠ (fkmRightIdx k j).1 - (k + 2) := by
          intro h; apply Finset.ne_of_mem_erase hj; apply Fin.ext
          unfold fkmRightIdx at h; dsimp [ia] at h ⊢; omega
        simp [hnb, hne]
      rw [h0, add_zero]
      have hnb : ¬ (fkmRightIdx k ia).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
      have heq : a.1 - (k + 2) = (fkmRightIdx k ia).1 - (k + 2) := by
        unfold fkmRightIdx; dsimp [ia]; omega
      simp only [hnb, ↓reduceDIte, heq, ↓reduceIte]; rfl
    rw [hl, hr]

lemma fkmParamAmbient_embed (k : ℕ) (φ : ℝ) (p : StiefelV2 k) :
    fkmParamAmbient k φ (fkmStiefelEmbed k p) = quarticFKMParam k (φ, p) := by
  unfold fkmParamAmbient quarticFKMParam
  rw [fkmLeft_fkmStiefelEmbed, fkmRight_fkmStiefelEmbed]

lemma fkmParamAmbient_periodic (k : ℕ) (φ : ℝ) (y : Fin (2 * k + 4) → ℝ) :
    fkmParamAmbient k (φ + 2 * Real.pi) y = fkmParamAmbient k φ y := by
  funext a; unfold fkmParamAmbient fkmJoin
  by_cases ha : a.1 < k + 2 <;> simp [ha, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma continuous_fkmParamAmbient_pair (k : ℕ) :
    Continuous (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => fkmParamAmbient k q.2 q.1) := by
  refine continuous_pi (fun a => ?_)
  unfold fkmParamAmbient fkmJoin
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1, ha⟩
    exact pcont_sub
      (pcont_mul (pcont_mul (Real.continuous_cos.comp continuous_snd) (pcont_const (fkmR1 k)))
        ((continuous_apply (fkmLeftIdx k ia)).comp continuous_fst))
      (pcont_mul (pcont_mul (Real.continuous_sin.comp continuous_snd) (pcont_const (fkmR2 k)))
        ((continuous_apply (fkmRightIdx k ia)).comp continuous_fst))
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    exact pcont_add
      (pcont_mul (pcont_mul (Real.continuous_sin.comp continuous_snd) (pcont_const (fkmR1 k)))
        ((continuous_apply (fkmLeftIdx k ia)).comp continuous_fst))
      (pcont_mul (pcont_mul (Real.continuous_cos.comp continuous_snd) (pcont_const (fkmR2 k)))
        ((continuous_apply (fkmRightIdx k ia)).comp continuous_fst))

lemma continuous_fkmParamAmbient_right (k : ℕ) (y : Fin (2 * k + 4) → ℝ) :
    Continuous (fun φ : ℝ => fkmParamAmbient k φ y) := by
  refine continuous_pi (fun a => ?_)
  unfold fkmParamAmbient fkmJoin
  by_cases ha : a.1 < k + 2
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1, ha⟩
    exact pcont_sub
      (pcont_mul (pcont_mul Real.continuous_cos (pcont_const (fkmR1 k))) (pcont_const (fkmLeft k y ia)))
      (pcont_mul (pcont_mul Real.continuous_sin (pcont_const (fkmR2 k))) (pcont_const (fkmRight k y ia)))
  · simp only [ha, ↓reduceDIte]
    let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
    exact pcont_add
      (pcont_mul (pcont_mul Real.continuous_sin (pcont_const (fkmR1 k))) (pcont_const (fkmLeft k y ia)))
      (pcont_mul (pcont_mul Real.continuous_cos (pcont_const (fkmR2 k))) (pcont_const (fkmRight k y ia)))

/-- General open neighborhood `{y | ∀ φ ∈ [0, 2π], fkmParamAmbient k φ y ∈ Ω}` for any open `Ω`. -/
def fkmParamOpenSetFor (k : ℕ) (Ω : Set (Fin (2 * k + 4) → ℝ)) : Set (Fin (2 * k + 4) → ℝ) :=
  {y : Fin (2 * k + 4) → ℝ |
    ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), fkmParamAmbient k φ y ∈ Ω}

lemma isOpen_forall_Icc_preimage {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]
    {Ω : Set Y} (hΩ : IsOpen Ω) {Φ : X × ℝ → Y} (hΦ : Continuous Φ) :
    IsOpen {x : X | ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Φ (x, φ) ∈ Ω} := by
  rw [Metric.isOpen_iff]
  intro y₀ hy₀
  have hΦ_open : IsOpen (Φ ⁻¹' Ω) := hΩ.preimage hΦ
  have hpt : ∀ φ : ℝ,
      ∃ r : ℝ, 0 < r ∧
        (φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
          Metric.ball y₀ r ×ˢ Metric.ball φ r ⊆ Φ ⁻¹' Ω) := by
    intro φ
    by_cases hφ : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΦ_open (y₀, φ) (hy₀ φ hφ)
      refine ⟨r, hr, fun _ q hq => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hq.1 hq.2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hφ h)⟩
  choose r hr_pos hr_sub using hpt
  obtain ⟨t, ht_sub, ht_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun φ => Metric.ball φ (r φ))
    (fun φ _ => Metric.ball_mem_nhds φ (hr_pos φ))
  have hpos_fin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ t, ρ ≤ r x := by
    by_cases hne : t.Nonempty
    · refine ⟨t.inf' hne r,
        (Finset.lt_inf'_iff hne).mpr (fun x _ => hr_pos x),
        fun x hx => Finset.inf'_le r hx⟩
    · refine ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ_le⟩ := hpos_fin
  refine ⟨ρ, hρ_pos, fun y hy φ hφ => ?_⟩
  obtain ⟨x, hx_mem, hφ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hφ)
  have hy_ball : y ∈ Metric.ball y₀ (r x) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (hρ_le x hx_mem))
  exact hr_sub x (ht_sub x hx_mem) ⟨hy_ball, hφ_ball⟩

lemma isOpen_fkmParamOpenSetFor (k : ℕ) {Ω : Set (Fin (2 * k + 4) → ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (fkmParamOpenSetFor k Ω) :=
  isOpen_forall_Icc_preimage hΩ (continuous_fkmParamAmbient_pair k)

/-- Open neighborhood of `fkmStiefelEmbed '' univ` in `ℝ^{2k+4}` mapped into
`regularOpenSet (quarticFKMPhi k)` for every angle `φ ∈ [0, 2π]` (and hence every `φ : ℝ`). -/
def fkmParamOpenSet (k : ℕ) : Set (Fin (2 * k + 4) → ℝ) :=
  fkmParamOpenSetFor k (regularOpenSet (quarticFKMPhi k))

theorem isOpen_fkmParamOpenSet (k : ℕ) : IsOpen (fkmParamOpenSet k) :=
  isOpen_fkmParamOpenSetFor k (isOpen_regularOpenSet (quarticFKMPhi k))

lemma fkmStiefelEmbed_mem_fkmParamOpenSet {k : ℕ} (hk : 1 ≤ k) (p : StiefelV2 k) :
    fkmStiefelEmbed k p ∈ fkmParamOpenSet k := by
  intro φ _
  rw [fkmParamAmbient_embed]
  obtain ⟨hx1, hx0⟩ := quarticFKMParam_mem hk (φ, p)
  exact (quarticFKMPhi_regular_and_minimal hk _ hx1 hx0).2.2.1

lemma fkmParamAmbient_mem_all_phi_for {k : ℕ} {Ω : Set (Fin (2 * k + 4) → ℝ)}
    {y : Fin (2 * k + 4) → ℝ} (hy : y ∈ fkmParamOpenSetFor k Ω) (φ : ℝ) :
    fkmParamAmbient k φ y ∈ Ω := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let m : ℤ := Int.floor (φ / (2 * Real.pi))
  let φ₀ : ℝ := φ - (m : ℝ) * (2 * Real.pi)
  have hφ₀_ge : 0 ≤ φ₀ := by
    dsimp [φ₀, m]
    have h1 : (Int.floor (φ / (2 * Real.pi)) : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
    have h2 := (le_div_iff₀ h2pi_pos).mp h1
    linarith
  have hφ₀_le : φ₀ ≤ 2 * Real.pi := by
    dsimp [φ₀, m]
    have h1 : φ / (2 * Real.pi) < (Int.floor (φ / (2 * Real.pi)) : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 := (div_lt_iff₀ h2pi_pos).mp h1
    linarith
  have hper_int : ∀ n : ℤ, ∀ θ : ℝ,
      fkmParamAmbient k (θ + (n : ℝ) * (2 * Real.pi)) y = fkmParamAmbient k θ y := by
    intro n
    induction n using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
        intro θ
        have : θ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
            (θ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [this, fkmParamAmbient_periodic, ih θ]
    | pred n ih =>
        intro θ
        rw [← fkmParamAmbient_periodic k (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) y]
        convert ih θ using 2
        push_cast; ring
  have hrel : φ = φ₀ + (m : ℝ) * (2 * Real.pi) := by dsimp [φ₀]; ring
  rw [hrel, hper_int m φ₀]
  exact hy φ₀ ⟨hφ₀_ge, hφ₀_le⟩

lemma fkmParamAmbient_mem_all_phi {k : ℕ} {y : Fin (2 * k + 4) → ℝ}
    (hy : y ∈ fkmParamOpenSet k) (φ : ℝ) :
    fkmParamAmbient k φ y ∈ regularOpenSet (quarticFKMPhi k) :=
  fkmParamAmbient_mem_all_phi_for hy φ

/-- Explicit ambient gradient of `y ↦ u (fkmParamAmbient k φ y)`. -/
noncomputable def fkmPullbackAmbientGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (φ : ℝ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  let g := du (fkmParamAmbient k φ y)
  fkmJoin k
    (fun i => fkmR1 k * (Real.cos φ * fkmLeft k g i + Real.sin φ * fkmRight k g i))
    (fun i => fkmR2 k * (-Real.sin φ * fkmLeft k g i + Real.cos φ * fkmRight k g i))
    a

lemma fkmPullbackAmbient_hasContPartialsOn_for (k : ℕ)
    {Ω : Set (Fin (2 * k + 4) → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hdu : HasContPartialsOn Ω u du) (φ : ℝ) :
    HasContPartialsOn (fkmParamOpenSetFor k Ω)
      (fun y => u (fkmParamAmbient k φ y))
      (fkmPullbackAmbientGrad k du φ) := by
  have haff := hdu.comp_affine (V := fkmParamOpenSetFor k Ω) (fun _ => (0 : ℝ)) (fkmParamMat k φ)
    (fun y hy => by rw [← fkmParamAmbient_eq_mat]; exact fkmParamAmbient_mem_all_phi_for hy φ)
  refine haff.congr_open (isOpen_fkmParamOpenSetFor k hΩ)
    (fun y _ => by rw [← fkmParamAmbient_eq_mat])
    (fun y _ b => ?_)
  rw [← fkmParamAmbient_eq_mat, fkm_sum_split k]
  unfold fkmPullbackAmbientGrad fkmJoin fkmParamMat
  by_cases hb : b.1 < k + 2
  · simp only [hb, ↓reduceDIte]
    let ib : Fin (k + 2) := ⟨b.1, hb⟩
    have hl : (∑ i : Fin (k + 2),
        du (fkmParamAmbient k φ y) (fkmLeftIdx k i) *
        (if ha : (fkmLeftIdx k i).1 < k + 2 then
          if (fkmLeftIdx k i).1 = b.1 then Real.cos φ * fkmR1 k else 0
         else if (fkmLeftIdx k i).1 - (k + 2) = b.1 then Real.sin φ * fkmR1 k else 0)) =
        du (fkmParamAmbient k φ y) (fkmLeftIdx k ib) * (Real.cos φ * fkmR1 k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ib)]
      have h0 : ∑ i ∈ Finset.univ.erase ib,
          du (fkmParamAmbient k φ y) (fkmLeftIdx k i) *
          (if ha : (fkmLeftIdx k i).1 < k + 2 then
            if (fkmLeftIdx k i).1 = b.1 then Real.cos φ * fkmR1 k else 0
           else if (fkmLeftIdx k i).1 - (k + 2) = b.1 then Real.sin φ * fkmR1 k else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hne : i.1 ≠ b.1 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        unfold fkmLeftIdx; simp [i.2, hne]
      rw [h0, add_zero]; unfold fkmLeftIdx; dsimp [ib]; simp [hb]
    have hr : (∑ i : Fin (k + 2),
        du (fkmParamAmbient k φ y) (fkmRightIdx k i) *
        (if ha : (fkmRightIdx k i).1 < k + 2 then
          if (fkmRightIdx k i).1 = b.1 then Real.cos φ * fkmR1 k else 0
         else if (fkmRightIdx k i).1 - (k + 2) = b.1 then Real.sin φ * fkmR1 k else 0)) =
        du (fkmParamAmbient k φ y) (fkmRightIdx k ib) * (Real.sin φ * fkmR1 k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ib)]
      have h0 : ∑ i ∈ Finset.univ.erase ib,
          du (fkmParamAmbient k φ y) (fkmRightIdx k i) *
          (if ha : (fkmRightIdx k i).1 < k + 2 then
            if (fkmRightIdx k i).1 = b.1 then Real.cos φ * fkmR1 k else 0
           else if (fkmRightIdx k i).1 - (k + 2) = b.1 then Real.sin φ * fkmR1 k else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hna : ¬ (fkmRightIdx k i).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
        have hne : (fkmRightIdx k i).1 - (k + 2) ≠ b.1 := by
          intro h; apply Finset.ne_of_mem_erase hi; apply Fin.ext
          unfold fkmRightIdx at h; dsimp [ib] at h ⊢; omega
        simp [hna, hne]
      rw [h0, add_zero]
      have hna : ¬ (fkmRightIdx k ib).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
      have heq : (fkmRightIdx k ib).1 - (k + 2) = b.1 := by unfold fkmRightIdx; dsimp [ib]; omega
      simp only [hna, ↓reduceDIte, heq, ↓reduceIte]
    rw [hl, hr]; unfold fkmLeft fkmRight; ring
  · simp only [hb, ↓reduceDIte]
    let ib : Fin (k + 2) := ⟨b.1 - (k + 2), by omega⟩
    have hl : (∑ i : Fin (k + 2),
        du (fkmParamAmbient k φ y) (fkmLeftIdx k i) *
        (if ha : (fkmLeftIdx k i).1 < k + 2 then
          if (fkmLeftIdx k i).1 = b.1 - (k + 2) then -Real.sin φ * fkmR2 k else 0
         else if (fkmLeftIdx k i).1 - (k + 2) = b.1 - (k + 2) then Real.cos φ * fkmR2 k else 0)) =
        du (fkmParamAmbient k φ y) (fkmLeftIdx k ib) * (-Real.sin φ * fkmR2 k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ib)]
      have h0 : ∑ i ∈ Finset.univ.erase ib,
          du (fkmParamAmbient k φ y) (fkmLeftIdx k i) *
          (if ha : (fkmLeftIdx k i).1 < k + 2 then
            if (fkmLeftIdx k i).1 = b.1 - (k + 2) then -Real.sin φ * fkmR2 k else 0
           else if (fkmLeftIdx k i).1 - (k + 2) = b.1 - (k + 2) then Real.cos φ * fkmR2 k else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hne : i.1 ≠ b.1 - (k + 2) := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
        unfold fkmLeftIdx; simp [i.2, hne]
      rw [h0, add_zero]
      have hib : (fkmLeftIdx k ib).1 < k + 2 := ib.2
      have heq : (fkmLeftIdx k ib).1 = b.1 - (k + 2) := rfl
      split_ifs; rfl
    have hr : (∑ i : Fin (k + 2),
        du (fkmParamAmbient k φ y) (fkmRightIdx k i) *
        (if ha : (fkmRightIdx k i).1 < k + 2 then
          if (fkmRightIdx k i).1 = b.1 - (k + 2) then -Real.sin φ * fkmR2 k else 0
         else if (fkmRightIdx k i).1 - (k + 2) = b.1 - (k + 2) then Real.cos φ * fkmR2 k else 0)) =
        du (fkmParamAmbient k φ y) (fkmRightIdx k ib) * (Real.cos φ * fkmR2 k) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ib)]
      have h0 : ∑ i ∈ Finset.univ.erase ib,
          du (fkmParamAmbient k φ y) (fkmRightIdx k i) *
          (if ha : (fkmRightIdx k i).1 < k + 2 then
            if (fkmRightIdx k i).1 = b.1 - (k + 2) then -Real.sin φ * fkmR2 k else 0
           else if (fkmRightIdx k i).1 - (k + 2) = b.1 - (k + 2) then Real.cos φ * fkmR2 k else 0) = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hna : ¬ (fkmRightIdx k i).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
        have hne : (fkmRightIdx k i).1 - (k + 2) ≠ b.1 - (k + 2) := by
          intro h; apply Finset.ne_of_mem_erase hi; apply Fin.ext
          unfold fkmRightIdx at h; dsimp [ib] at h ⊢; omega
        simp [hna, hne]
      rw [h0, add_zero]
      have hna : ¬ (fkmRightIdx k ib).1 < k + 2 := by unfold fkmRightIdx; dsimp; omega
      have heq : (fkmRightIdx k ib).1 - (k + 2) = b.1 - (k + 2) := by
        unfold fkmRightIdx; dsimp [ib]; omega
      simp only [hna, ↓reduceDIte, heq, ↓reduceIte]
    rw [hl, hr]; unfold fkmLeft fkmRight; ring

/-- Stiefel differential operators `∂_s`, `D₁`, `D₂` acting on ambient gradients `dF : ℝ^{2k+4} → ℝ^{2k+4}`. -/
def stiefelRotGrad {k : ℕ} (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (p : StiefelV2 k) : ℝ :=
  vecDot (fkmLeft k (dF (fkmStiefelEmbed k p))) p.1.2 -
    vecDot (fkmRight k (dF (fkmStiefelEmbed k p))) p.1.1

def stiefelD1 {k : ℕ} (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (p : StiefelV2 k) : Fin (k + 2) → ℝ :=
  stiefelHorizProj p (fkmLeft k (dF (fkmStiefelEmbed k p)))

def stiefelD2 {k : ℕ} (dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (p : StiefelV2 k) : Fin (k + 2) → ℝ :=
  stiefelHorizProj p (fkmRight k (dF (fkmStiefelEmbed k p)))

lemma continuous_stiefelRotGrad {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    Continuous (stiefelRotGrad dF) := by
  unfold stiefelRotGrad fkmLeft fkmRight vecDot
  refine pcont_sub
    (continuous_finsetSum Finset.univ (fun i _ =>
      pcont_mul ((hF.grad_contOn (fkmLeftIdx k i)).comp_continuous
          (continuous_fkmStiefelEmbed k) hsub)
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))))
    (continuous_finsetSum Finset.univ (fun i _ =>
      pcont_mul ((hF.grad_contOn (fkmRightIdx k i)).comp_continuous
          (continuous_fkmStiefelEmbed k) hsub)
        ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))))

lemma continuous_stiefelD1_coord {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (i : Fin (k + 2)) :
    Continuous (fun p : StiefelV2 k => stiefelD1 dF p i) := by
  have hg : ∀ j : Fin (k + 2),
      Continuous (fun p : StiefelV2 k => fkmLeft k (dF (fkmStiefelEmbed k p)) j) :=
    fun j => (hF.grad_contOn (fkmLeftIdx k j)).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have he1 : ∀ j : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.1 j) :=
    fun j => (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
  have he2 : ∀ j : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.2 j) :=
    fun j => (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  unfold stiefelD1 stiefelHorizProj vecDot
  exact pcont_sub
    (pcont_sub (hg i)
      (pcont_mul (continuous_finsetSum Finset.univ (fun j _ => pcont_mul (hg j) (he1 j))) (he1 i)))
    (pcont_mul (continuous_finsetSum Finset.univ (fun j _ => pcont_mul (hg j) (he2 j))) (he2 i))

lemma continuous_stiefelD2_coord {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (i : Fin (k + 2)) :
    Continuous (fun p : StiefelV2 k => stiefelD2 dF p i) := by
  have hg : ∀ j : Fin (k + 2),
      Continuous (fun p : StiefelV2 k => fkmRight k (dF (fkmStiefelEmbed k p)) j) :=
    fun j => (hF.grad_contOn (fkmRightIdx k j)).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have he1 : ∀ j : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.1 j) :=
    fun j => (continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)
  have he2 : ∀ j : Fin (k + 2), Continuous (fun p : StiefelV2 k => p.1.2 j) :=
    fun j => (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  unfold stiefelD2 stiefelHorizProj vecDot
  exact pcont_sub
    (pcont_sub (hg i)
      (pcont_mul (continuous_finsetSum Finset.univ (fun j _ => pcont_mul (hg j) (he1 j))) (he1 i)))
    (pcont_mul (continuous_finsetSum Finset.univ (fun j _ => pcont_mul (hg j) (he2 j))) (he2 i))

/-- Exact pointwise match between `fkmPullbackAmbientGrad` and `(fkmRotDeriv, fkmHorizontalD1, fkmHorizontalD2)`. -/
lemma stiefelOps_fkmPullbackAmbientGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (φ : ℝ) (p : StiefelV2 k) :
    stiefelRotGrad (fkmPullbackAmbientGrad k du φ) p = fkmRotDeriv k du φ p ∧
    stiefelD1 (fkmPullbackAmbientGrad k du φ) p = fkmHorizontalD1 k du φ p ∧
    stiefelD2 (fkmPullbackAmbientGrad k du φ) p = fkmHorizontalD2 k du φ p := by
  have hL : fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p)) =
      fun i => fkmR1 k * (Real.cos φ * fkmLeft k (du (quarticFKMParam k (φ, p))) i +
        Real.sin φ * fkmRight k (du (quarticFKMParam k (φ, p))) i) := by
    unfold fkmPullbackAmbientGrad; rw [fkmParamAmbient_embed, fkmLeft_fkmJoin_eq]
  have hR : fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p)) =
      fun i => fkmR2 k * (-Real.sin φ * fkmLeft k (du (quarticFKMParam k (φ, p))) i +
        Real.cos φ * fkmRight k (du (quarticFKMParam k (φ, p))) i) := by
    unfold fkmPullbackAmbientGrad; rw [fkmParamAmbient_embed, fkmRight_fkmJoin_eq]
  refine ⟨?_, ?_, ?_⟩
  · unfold stiefelRotGrad fkmRotDeriv fkmRotTangent
    rw [hL, hR]
    unfold vecDot
    rw [fkm_sum_split k (fun a => du (quarticFKMParam k (φ, p)) a * _)]
    simp_rw [fkmJoin_leftIdx, fkmJoin_rightIdx]
    unfold fkmLeft fkmRight
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · unfold stiefelD1 fkmHorizontalD1; rw [hL]
  · unfold stiefelD2 fkmHorizontalD2; rw [hR]

/-- Chain rule along the right geodesic rotation `s ↦ stiefelRot s p`. -/
lemma hasDerivAt_stiefelRot_embed {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {F : (Fin (2 * k + 4) → ℝ) → ℝ} {dF : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hF : HasContPartialsOn U F dF) (p : StiefelV2 k) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (fkmStiefelEmbed k (stiefelRot t p)))
      (stiefelRotGrad dF (stiefelRot s p)) s := by
  let q := stiefelRot s p
  let γ' : Fin (2 * k + 4) → ℝ := fkmJoin k q.1.2 (fun i => -q.1.1 i)
  have hcoord : ∀ a : Fin (2 * k + 4),
      HasDerivAt (fun t : ℝ => fkmStiefelEmbed k (stiefelRot t p) a) (γ' a) s := by
    intro a
    unfold fkmStiefelEmbed stiefelRot stiefelRightAct o2RotMat fkmJoin
    by_cases ha : a.1 < k + 2
    · simp only [ha, ↓reduceDIte]
      let ia : Fin (k + 2) := ⟨a.1, ha⟩
      change HasDerivAt (fun t : ℝ => Real.cos t * p.1.1 ia + Real.sin t * p.1.2 ia) (γ' a) s
      have hd1 := ((Real.hasDerivAt_cos s).mul_const (p.1.1 ia)).add
        ((Real.hasDerivAt_sin s).mul_const (p.1.2 ia))
      refine hd1.congr_deriv ?_
      dsimp [γ', q, ia]; unfold fkmJoin stiefelRot stiefelRightAct o2RotMat
      simp only [ha, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp only [ha, ↓reduceDIte]
      let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
      change HasDerivAt (fun t : ℝ => -Real.sin t * p.1.1 ia + Real.cos t * p.1.2 ia) (γ' a) s
      have hd1 := ((Real.hasDerivAt_sin s).neg.mul_const (p.1.1 ia)).add
        ((Real.hasDerivAt_cos s).mul_const (p.1.2 ia))
      refine hd1.congr_deriv ?_
      dsimp [γ', q, ia]; unfold fkmJoin stiefelRot stiefelRightAct o2RotMat
      simp only [ha, ↓reduceDIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      try ring
  have hcurve := hF.hasDerivAt_curve hU (hsub q) hcoord
  refine hcurve.congr_deriv ?_
  rw [fkm_sum_split k]
  unfold stiefelRotGrad vecDot
  dsimp [γ', q]
  simp_rw [fkmJoin_leftIdx, fkmJoin_rightIdx, mul_neg, Finset.sum_neg_distrib]
  unfold fkmLeft fkmRight
  ring

/-- Chain rule in `φ` along `φ ↦ u (quarticFKMParam k (φ, p))`. -/
lemma hasDerivAt_quarticFKMParam_phi {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (p : StiefelV2 k) (φ : ℝ) :
    HasDerivAt (fun θ : ℝ => u (quarticFKMParam k (θ, p))) (fkmPhiDeriv k du φ p) φ := by
  have hmem : quarticFKMParam k (φ, p) ∈ regularOpenSet (quarticFKMPhi k) := by
    rw [← fkmParamAmbient_embed]
    exact fkmParamAmbient_mem_all_phi (fkmStiefelEmbed_mem_fkmParamOpenSet hk p) φ
  have hcoord : ∀ a : Fin (2 * k + 4),
      HasDerivAt (fun θ : ℝ => quarticFKMParam k (θ, p) a) (fkmPhiTangent k φ p a) φ := by
    intro a
    unfold quarticFKMParam fkmPhiTangent fkmJoin
    by_cases ha : a.1 < k + 2
    · simp only [ha, ↓reduceDIte]
      let ia : Fin (k + 2) := ⟨a.1, ha⟩
      exact (((Real.hasDerivAt_cos φ).mul_const (fkmR1 k)).mul_const (p.1.1 ia)).sub
        (((Real.hasDerivAt_sin φ).mul_const (fkmR2 k)).mul_const (p.1.2 ia))
    · simp only [ha, ↓reduceDIte]
      let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
      exact ((((Real.hasDerivAt_sin φ).mul_const (fkmR1 k)).mul_const (p.1.1 ia)).add
        (((Real.hasDerivAt_cos φ).mul_const (fkmR2 k)).mul_const (p.1.2 ia))).congr_deriv (by ring)
  exact hdu.hasDerivAt_curve (isOpen_regularOpenSet (quarticFKMPhi k)) hmem hcoord

/-- Ambient Fourier mode functions and their ambient gradients on `fkmParamOpenSet k`. -/
noncomputable def fkmMeanModeAmb (k : ℕ) (u : (Fin (2 * k + 4) → ℝ) → ℝ)
    (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun φ => u (fkmParamAmbient k φ y))

noncomputable def fkmMeanModeAmbGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ y a)

noncomputable def fkmCosModeAmb (k : ℕ) (u : (Fin (2 * k + 4) → ℝ) → ℝ) (l : ℕ)
    (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi)
    (fun φ => u (fkmParamAmbient k φ y) * Real.cos (((l + 1 : ℕ) : ℝ) * φ))

noncomputable def fkmCosModeAmbGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (l : ℕ)
    (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi)
    (fun φ => fkmPullbackAmbientGrad k du φ y a * Real.cos (((l + 1 : ℕ) : ℝ) * φ))

noncomputable def fkmSinModeAmb (k : ℕ) (u : (Fin (2 * k + 4) → ℝ) → ℝ) (l : ℕ)
    (y : Fin (2 * k + 4) → ℝ) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi)
    (fun φ => u (fkmParamAmbient k φ y) * Real.sin (((l + 1 : ℕ) : ℝ) * φ))

noncomputable def fkmSinModeAmbGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (l : ℕ)
    (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  (1 / Real.pi) * cInt 0 (2 * Real.pi)
    (fun φ => fkmPullbackAmbientGrad k du φ y a * Real.sin (((l + 1 : ℕ) : ℝ) * φ))

/-- General weighted `φ`-mode `C¹` differentiation under the integral on `fkmParamOpenSet k`. -/
lemma pcontOn_const {X : Type*} [TopologicalSpace X] {s : Set X} (c : ℝ) :
    ContinuousOn (fun _ : X => c) s := continuousOn_const

lemma pcontOn_add {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x + g x) s := ContinuousOn.add hf hg

lemma pcontOn_mul {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x * g x) s := ContinuousOn.mul hf hg

/-- Parametric `C¹` Leibniz differentiation under `cInt a b` on any open set `U ⊆ ℝ^d`. -/
lemma cInt_hasContPartialsOn_param {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {G : (Fin d → ℝ) × ℝ → ℝ} {dG : (Fin d → ℝ) × ℝ → Fin d → ℝ}
    (hG_cont : ContinuousOn G (U ×ˢ Set.Icc a b))
    (hdG_cont : ∀ i : Fin d, ContinuousOn (fun p => dG p i) (U ×ˢ Set.Icc a b))
    (hG_part : ∀ φ ∈ Set.Icc a b, HasContPartialsOn U (fun y => G (y, φ)) (fun y => dG (y, φ))) :
    HasContPartialsOn U
      (fun y => cInt a b (fun φ => G (y, φ)))
      (fun y i => cInt a b (fun φ => dG (y, φ) i)) := by
  have hcomp : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let GI : (Fin d → ℝ) × Set.Icc a b → ℝ := fun q => G (q.1, q.2.1)
  let dGI : (Fin d → ℝ) × Set.Icc a b → Fin d → ℝ := fun q i => dG (q.1, q.2.1) i
  have hmap_c : Continuous (fun q : (Fin d → ℝ) × Set.Icc a b => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmap_in : Set.MapsTo (fun q : (Fin d → ℝ) × Set.Icc a b => (q.1, q.2.1))
      (U ×ˢ Set.univ) (U ×ˢ Set.Icc a b) := fun q hq => ⟨hq.1, q.2.2⟩
  have hGI_c : ContinuousOn GI (U ×ˢ Set.univ) := hG_cont.comp hmap_c.continuousOn hmap_in
  have hdGI_c : ∀ i : Fin d, ContinuousOn (fun q => dGI q i) (U ×ˢ Set.univ) :=
    fun i => (hdG_cont i).comp hmap_c.continuousOn hmap_in
  have hGI_p : ∀ q : Set.Icc a b, HasContPartialsOn U (fun y => GI (y, q)) (fun y => dGI (y, q)) :=
    fun q => hG_part q.1 q.2
  exact @SurfaceIntegralFunctional.hasContPartialsOn_param d (Set.Icc a b) _ hcomp
    (cIntFunctional hab) U hU GI dGI hGI_c hdGI_c hGI_p
    (fun y => cInt a b (fun φ => G (y, φ)))
    (fun y i => cInt a b (fun φ => dG (y, φ) i))
    (fun y hy => by
      have hfy : ContinuousOn (fun φ => G (y, φ)) (Set.Icc a b) :=
        hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hy, hφ⟩)
      exact (cIntFunctional_eval_eq hab _ hfy).symm.trans
        (@SurfaceIntegralFunctional.eval_congr (Set.Icc a b) _ hcomp (cIntFunctional hab)
          (fun q : Set.Icc a b => G (y, q.1)) (fun q : Set.Icc a b => GI (y, q))
          (hfy.comp_continuous continuous_subtype_val (fun q => q.2))
          (hGI_c.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩))
          (fun _ => rfl)))
    (fun y hy i => by
      have hdfy : ContinuousOn (fun φ => dG (y, φ) i) (Set.Icc a b) :=
        (hdG_cont i).comp (continuous_const.prodMk continuous_id).continuousOn (fun φ hφ => ⟨hy, hφ⟩)
      exact (cIntFunctional_eval_eq hab _ hdfy).symm.trans
        (@SurfaceIntegralFunctional.eval_congr (Set.Icc a b) _ hcomp (cIntFunctional hab)
          (fun q : Set.Icc a b => dG (y, q.1) i) (fun q : Set.Icc a b => dGI (y, q) i)
          (hdfy.comp_continuous continuous_subtype_val (fun q => q.2))
          ((hdGI_c i).comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hy, trivial⟩))
          (fun _ => rfl)))

lemma fkmWeightedMode_hasContPartialsOn_for (k : ℕ)
    {Ω : Set (Fin (2 * k + 4) → ℝ)} (hΩ : IsOpen Ω)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u Ω)
    (hdu : HasContPartialsOn Ω u du)
    (w : ℝ → ℝ) (hw : Continuous w) :
    HasContPartialsOn (fkmParamOpenSetFor k Ω)
      (fun y => cInt 0 (2 * Real.pi) (fun φ => u (fkmParamAmbient k φ y) * w φ))
      (fun y a => cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ y a * w φ)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  let S_prod := fkmParamOpenSetFor k Ω ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hmap_in : Set.MapsTo (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => fkmParamAmbient k q.2 q.1)
      S_prod Ω := fun q hq => hq.1 q.2 hq.2
  have hmap_c : Continuous (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => fkmParamAmbient k q.2 q.1) :=
    continuous_fkmParamAmbient_pair k
  have hw_snd : ContinuousOn (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => w q.2) S_prod :=
    (hw.comp continuous_snd).continuousOn
  have hcos_snd : ContinuousOn (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => Real.cos q.2) S_prod :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin_snd : ContinuousOn (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => Real.sin q.2) S_prod :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hnsin_snd : ContinuousOn (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => -Real.sin q.2) S_prod :=
    (Real.continuous_sin.neg.comp continuous_snd).continuousOn
  refine cInt_hasContPartialsOn_param
    (G := fun q : (Fin (2 * k + 4) → ℝ) × ℝ => u (fkmParamAmbient k q.2 q.1) * w q.2)
    (dG := fun q : (Fin (2 * k + 4) → ℝ) × ℝ => fun a => fkmPullbackAmbientGrad k du q.2 q.1 a * w q.2)
    h2pi (isOpen_fkmParamOpenSetFor k hΩ)
    (pcontOn_mul (ContinuousOn.comp (g := u) (f := fun q : (Fin (2 * k + 4) → ℝ) × ℝ => fkmParamAmbient k q.2 q.1) huCont hmap_c.continuousOn hmap_in) hw_snd)
    (fun a => ?_) (fun φ _ => ?_)
  · have hdu_b : ∀ b : Fin (2 * k + 4),
        ContinuousOn (fun q : (Fin (2 * k + 4) → ℝ) × ℝ => du (fkmParamAmbient k q.2 q.1) b) S_prod :=
      fun b => (hdu.grad_contOn b).comp hmap_c.continuousOn hmap_in
    refine pcontOn_mul ?_ hw_snd
    by_cases ha : a.1 < k + 2
    · let ia : Fin (k + 2) := ⟨a.1, ha⟩
      refine (pcontOn_mul (pcontOn_const (fkmR1 k))
        (pcontOn_add (pcontOn_mul hcos_snd (hdu_b (fkmLeftIdx k ia)))
          (pcontOn_mul hsin_snd (hdu_b (fkmRightIdx k ia))))).congr (fun q _ => ?_)
      unfold fkmPullbackAmbientGrad fkmJoin; rw [dite_eq_left ha]; rfl
    · let ia : Fin (k + 2) := ⟨a.1 - (k + 2), by omega⟩
      refine (pcontOn_mul (pcontOn_const (fkmR2 k))
        (pcontOn_add (pcontOn_mul hnsin_snd (hdu_b (fkmLeftIdx k ia)))
          (pcontOn_mul hcos_snd (hdu_b (fkmRightIdx k ia))))).congr (fun q _ => ?_)
      unfold fkmPullbackAmbientGrad fkmJoin; rw [dite_eq_right ha]; rfl
  · have h0 := fkmPullbackAmbient_hasContPartialsOn_for k hΩ hdu φ
    refine ⟨fun a => pcontOn_mul (h0.grad_contOn a) (pcontOn_const (w φ)), fun y hy v => ?_⟩
    refine ((h0.hasDerivAt_line y hy v).mul_const (w φ)).congr_deriv ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma fkmWeightedMode_hasContPartialsOn (k : ℕ)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (w : ℝ → ℝ) (hw : Continuous w) :
    HasContPartialsOn (fkmParamOpenSet k)
      (fun y => cInt 0 (2 * Real.pi) (fun φ => u (fkmParamAmbient k φ y) * w φ))
      (fun y a => cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ y a * w φ)) :=
  fkmWeightedMode_hasContPartialsOn_for k (isOpen_regularOpenSet (quarticFKMPhi k)) huCont hdu w hw

lemma fkmMeanModeAmb_hasContPartialsOn (k : ℕ)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du) :
    HasContPartialsOn (fkmParamOpenSet k) (fkmMeanModeAmb k u) (fkmMeanModeAmbGrad k du) := by
  have hbase := fkmWeightedMode_hasContPartialsOn k huCont hdu (fun _ => (1 : ℝ)) (pcont_const 1)
  refine ⟨fun a => continuousOn_const.mul ((hbase.grad_contOn a).congr (fun y _ => by simp)),
    fun y hy v => ?_⟩
  have h1 : (fun t : ℝ => fkmMeanModeAmb k u (fun b => y b + t * v b)) =
      (fun t : ℝ => (1 / (2 * Real.pi)) *
        cInt 0 (2 * Real.pi) (fun φ => u (fkmParamAmbient k φ (fun b => y b + t * v b)) * 1)) := by
    funext t; unfold fkmMeanModeAmb; simp
  rw [h1]
  refine (phd_const_mul (1 / (2 * Real.pi)) (hbase.hasDerivAt_line y hy v)).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold fkmMeanModeAmbGrad; simp [mul_assoc]

lemma fkmCosModeAmb_hasContPartialsOn (k : ℕ)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du) (l : ℕ) :
    HasContPartialsOn (fkmParamOpenSet k) (fkmCosModeAmb k u l) (fkmCosModeAmbGrad k du l) := by
  have hw : Continuous (fun φ : ℝ => Real.cos (((l + 1 : ℕ) : ℝ) * φ)) :=
    Real.continuous_cos.comp (pcont_const_mul _ continuous_id)
  have hbase := fkmWeightedMode_hasContPartialsOn k huCont hdu _ hw
  refine ⟨fun a => continuousOn_const.mul (hbase.grad_contOn a), fun y hy v => ?_⟩
  refine (phd_const_mul (1 / Real.pi) (hbase.hasDerivAt_line y hy v)).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold fkmCosModeAmbGrad; ring

lemma fkmSinModeAmb_hasContPartialsOn (k : ℕ)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du) (l : ℕ) :
    HasContPartialsOn (fkmParamOpenSet k) (fkmSinModeAmb k u l) (fkmSinModeAmbGrad k du l) := by
  have hw : Continuous (fun φ : ℝ => Real.sin (((l + 1 : ℕ) : ℝ) * φ)) :=
    Real.continuous_sin.comp (pcont_const_mul _ continuous_id)
  have hbase := fkmWeightedMode_hasContPartialsOn k huCont hdu _ hw
  refine ⟨fun a => continuousOn_const.mul (hbase.grad_contOn a), fun y hy v => ?_⟩
  refine (phd_const_mul (1 / Real.pi) (hbase.hasDerivAt_line y hy v)).congr_deriv ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
  unfold fkmSinModeAmbGrad; ring

/-- Linear commutation of finite sums with `cInt 0 (2π)`. -/
lemma cInt_finset_sum_two_pi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc (0 : ℝ) (2 * Real.pi))) :
    cInt 0 (2 * Real.pi) (fun φ => ∑ i ∈ s, f i φ) =
      ∑ i ∈ s, cInt 0 (2 * Real.pi) (f i) := by
  classical
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  induction s using Finset.induction_on with
  | empty => simp [cInt_const]
  | @insert a s ha ih =>
      have hca := hf a (Finset.mem_insert_self a s)
      have hcs : ContinuousOn (fun φ => ∑ i ∈ s, f i φ) (Set.Icc 0 (2 * Real.pi)) :=
        continuousOn_finsetSum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      rw [cInt_congr h2pi (fun φ _ => Finset.sum_insert ha),
        cInt_add h2pi hca hcs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha]

/-- Exact Stiefel derivatives (`stiefelRotGrad`, `stiefelD1`, `stiefelD2`) of the Fourier modes
`fkmMeanModeAmb`, `fkmCosModeAmb`, `fkmSinModeAmb` at `fkmStiefelEmbed k p`. -/
noncomputable def fkmWeightedModeGrad (k : ℕ)
    (du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ)
    (c : ℝ) (w : ℝ → ℝ) (y : Fin (2 * k + 4) → ℝ) (a : Fin (2 * k + 4)) : ℝ :=
  c * cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ y a * w φ)

lemma fkmWeightedMode_stiefelOps_for {k : ℕ}
    {Ω : Set (Fin (2 * k + 4) → ℝ)}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    (hdu : HasContPartialsOn Ω u du)
    (c : ℝ) (w : ℝ → ℝ) (hw : Continuous w) (p : StiefelV2 k)
    (hy : fkmStiefelEmbed k p ∈ fkmParamOpenSetFor k Ω) :
    stiefelRotGrad (fkmWeightedModeGrad k du c w) p =
      c * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * w φ) ∧
    (∀ i : Fin (k + 2),
      stiefelD1 (fkmWeightedModeGrad k du c w) p i =
        c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD1 k du φ p i * w φ)) ∧
    (∀ i : Fin (k + 2),
      stiefelD2 (fkmWeightedModeGrad k du c w) p i =
        c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD2 k du φ p i * w φ)) := by
  let dW := fkmWeightedModeGrad k du c w
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hg_cont : ∀ a : Fin (2 * k + 4),
      Continuous (fun φ : ℝ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) a * w φ) := by
    intro a
    refine pcont_mul (?_ : Continuous (fun φ : ℝ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) a)) hw
    unfold fkmPullbackAmbientGrad fkmJoin fkmLeft fkmRight
    have hdu_c : ∀ b : Fin (2 * k + 4),
        Continuous (fun φ : ℝ => du (fkmParamAmbient k φ (fkmStiefelEmbed k p)) b) :=
      fun b => (hdu.grad_contOn b).comp_continuous
        (continuous_fkmParamAmbient_right k (fkmStiefelEmbed k p))
        (fun φ => fkmParamAmbient_mem_all_phi_for hy φ)
    by_cases ha : a.1 < k + 2
    · simp only [ha, ↓reduceDIte]
      exact pcont_const_mul _ (pcont_add (pcont_mul Real.continuous_cos (hdu_c _))
        (pcont_mul Real.continuous_sin (hdu_c _)))
    · simp only [ha, ↓reduceDIte]
      exact pcont_const_mul _ (pcont_add (pcont_mul Real.continuous_sin.neg (hdu_c _))
        (pcont_mul Real.continuous_cos (hdu_c _)))
  have hdotL : ∀ v : Fin (k + 2) → ℝ,
      vecDot (fkmLeft k (dW (fkmStiefelEmbed k p))) v =
        c * cInt 0 (2 * Real.pi)
          (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) := by
    intro v; unfold vecDot fkmLeft; dsimp [dW]; unfold fkmWeightedModeGrad
    have h1 : ∀ j : Fin (k + 2),
        (c * cInt 0 (2 * Real.pi)
          (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k j) * w φ)) * v j =
        c * cInt 0 (2 * Real.pi)
          (fun φ => (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k j) * v j) * w φ) := by
      intro j
      rw [mul_assoc, mul_comm (cInt _ _ _) (v j), ← cInt_const_mul h2pi (v j) (hg_cont _).continuousOn]
      congr 1; exact cInt_congr h2pi (fun _ _ => by ring)
    simp_rw [h1, ← Finset.mul_sum]
    have hsum_L := cInt_finset_sum_two_pi (Finset.univ : Finset (Fin (k + 2)))
      (f := fun j φ => (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k j) * v j) * w φ)
      (fun j _ => (pcont_mul (hg_cont (fkmLeftIdx k j)) (pcont_const (v j))).continuousOn.congr (fun _ _ => by ring))
    rw [← hsum_L]
    congr 1; exact cInt_congr h2pi (fun _ _ => by rw [Finset.sum_mul])
  have hdotR : ∀ v : Fin (k + 2) → ℝ,
      vecDot (fkmRight k (dW (fkmStiefelEmbed k p))) v =
        c * cInt 0 (2 * Real.pi)
          (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) := by
    intro v; unfold vecDot fkmRight; dsimp [dW]; unfold fkmWeightedModeGrad
    have h1 : ∀ j : Fin (k + 2),
        (c * cInt 0 (2 * Real.pi)
          (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k j) * w φ)) * v j =
        c * cInt 0 (2 * Real.pi)
          (fun φ => (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k j) * v j) * w φ) := by
      intro j
      rw [mul_assoc, mul_comm (cInt _ _ _) (v j), ← cInt_const_mul h2pi (v j) (hg_cont _).continuousOn]
      congr 1; exact cInt_congr h2pi (fun _ _ => by ring)
    simp_rw [h1, ← Finset.mul_sum]
    have hsum_R := cInt_finset_sum_two_pi (Finset.univ : Finset (Fin (k + 2)))
      (f := fun j φ => (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k j) * v j) * w φ)
      (fun j _ => (pcont_mul (hg_cont (fkmRightIdx k j)) (pcont_const (v j))).continuousOn.congr (fun _ _ => by ring))
    rw [← hsum_R]
    congr 1; exact cInt_congr h2pi (fun _ _ => by rw [Finset.sum_mul])
  have hcL : ∀ v : Fin (k + 2) → ℝ,
      Continuous (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) := by
    intro v
    have h1 : Continuous (fun φ => ∑ j : Fin (k + 2),
        (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k j) * w φ) * v j) :=
      continuous_finsetSum Finset.univ (fun j _ =>
        pcont_mul (hg_cont (fkmLeftIdx k j)) (pcont_const (v j)))
    have heq : (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) =
        (fun φ => ∑ j : Fin (k + 2),
          (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k j) * w φ) * v j) := by
      funext φ; unfold vecDot fkmLeft; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq]; exact h1
  have hcR : ∀ v : Fin (k + 2) → ℝ,
      Continuous (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) := by
    intro v
    have h1 : Continuous (fun φ => ∑ j : Fin (k + 2),
        (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k j) * w φ) * v j) :=
      continuous_finsetSum Finset.univ (fun j _ =>
        pcont_mul (hg_cont (fkmRightIdx k j)) (pcont_const (v j)))
    have heq : (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) v * w φ) =
        (fun φ => ∑ j : Fin (k + 2),
          (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k j) * w φ) * v j) := by
      funext φ; unfold vecDot fkmRight; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq]; exact h1
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · unfold stiefelRotGrad
    rw [hdotL p.1.2, hdotR p.1.1, ← mul_sub,
      ← cInt_sub h2pi (hcL p.1.2).continuousOn (hcR p.1.1).continuousOn]
    congr 1; refine cInt_congr h2pi (fun φ _ => ?_)
    rw [← sub_mul, ← (stiefelOps_fkmPullbackAmbientGrad k du φ p).1]; rfl
  · unfold stiefelD1 stiefelHorizProj
    rw [hdotL p.1.1, hdotL p.1.2]
    change c * cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k i) * w φ) - _ - _ = _
    have hmul1 := cInt_const_mul h2pi (p.1.1 i) (hcL p.1.1).continuousOn
    have hmul2 := cInt_const_mul h2pi (p.1.2 i) (hcL p.1.2).continuousOn
    calc c * cInt 0 (2 * Real.pi)
            (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k i) * w φ) -
          c * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.1 * w φ) * p.1.1 i -
          c * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.2 * w φ) * p.1.2 i
        = c * (cInt 0 (2 * Real.pi)
            (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmLeftIdx k i) * w φ) -
          p.1.1 i * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.1 * w φ) -
          p.1.2 i * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmLeft k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.2 * w φ)) := by ring
      _ = c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD1 k du φ p i * w φ) := by
          congr 1
          rw [← hmul1, ← hmul2,
            ← cInt_sub h2pi (hg_cont (fkmLeftIdx k i)).continuousOn
              (pcont_const_mul (p.1.1 i) (hcL p.1.1)).continuousOn,
            ← cInt_sub h2pi
              (pcont_sub (hg_cont (fkmLeftIdx k i)) (pcont_const_mul (p.1.1 i) (hcL p.1.1))).continuousOn
              (pcont_const_mul (p.1.2 i) (hcL p.1.2)).continuousOn]
          refine cInt_congr h2pi (fun φ _ => ?_)
          rw [← (stiefelOps_fkmPullbackAmbientGrad k du φ p).2.1]
          unfold stiefelD1 stiefelHorizProj fkmLeft; ring
  · unfold stiefelD2 stiefelHorizProj
    rw [hdotR p.1.1, hdotR p.1.2]
    change c * cInt 0 (2 * Real.pi) (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k i) * w φ) - _ - _ = _
    have hmul1 := cInt_const_mul h2pi (p.1.1 i) (hcR p.1.1).continuousOn
    have hmul2 := cInt_const_mul h2pi (p.1.2 i) (hcR p.1.2).continuousOn
    calc c * cInt 0 (2 * Real.pi)
            (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k i) * w φ) -
          c * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.1 * w φ) * p.1.1 i -
          c * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.2 * w φ) * p.1.2 i
        = c * (cInt 0 (2 * Real.pi)
            (fun φ => fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p) (fkmRightIdx k i) * w φ) -
          p.1.1 i * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.1 * w φ) -
          p.1.2 i * cInt 0 (2 * Real.pi)
            (fun φ => vecDot (fkmRight k (fkmPullbackAmbientGrad k du φ (fkmStiefelEmbed k p))) p.1.2 * w φ)) := by ring
      _ = c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD2 k du φ p i * w φ) := by
          congr 1
          rw [← hmul1, ← hmul2,
            ← cInt_sub h2pi (hg_cont (fkmRightIdx k i)).continuousOn
              (pcont_const_mul (p.1.1 i) (hcR p.1.1)).continuousOn,
            ← cInt_sub h2pi
              (pcont_sub (hg_cont (fkmRightIdx k i)) (pcont_const_mul (p.1.1 i) (hcR p.1.1))).continuousOn
              (pcont_const_mul (p.1.2 i) (hcR p.1.2)).continuousOn]
          refine cInt_congr h2pi (fun φ _ => ?_)
          rw [← (stiefelOps_fkmPullbackAmbientGrad k du φ p).2.2]
          unfold stiefelD2 stiefelHorizProj fkmRight; ring

lemma fkmWeightedMode_stiefelOps {k : ℕ} (hk : 1 ≤ k)
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (c : ℝ) (w : ℝ → ℝ) (hw : Continuous w) (p : StiefelV2 k) :
    stiefelRotGrad (fkmWeightedModeGrad k du c w) p =
      c * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * w φ) ∧
    (∀ i : Fin (k + 2),
      stiefelD1 (fkmWeightedModeGrad k du c w) p i =
        c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD1 k du φ p i * w φ)) ∧
    (∀ i : Fin (k + 2),
      stiefelD2 (fkmWeightedModeGrad k du c w) p i =
        c * cInt 0 (2 * Real.pi) (fun φ => fkmHorizontalD2 k du φ p i * w φ)) :=
  fkmWeightedMode_stiefelOps_for hdu c w hw p (fkmStiefelEmbed_mem_fkmParamOpenSet hk p)

/-- Integration-by-parts identities for the Fourier modes of `fkmPhiDeriv k du`. -/
lemma fkmPhiDeriv_fourier_modes {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (p : StiefelV2 k) :
    phiMeanMode (fun q : ℝ × StiefelV2 k => fkmPhiDeriv k du q.1 q.2) p = 0 ∧
    (∀ l : ℕ,
      phiCosMode (fun q : ℝ × StiefelV2 k => fkmPhiDeriv k du q.1 q.2) l p =
        ((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ∧
    (∀ l : ℕ,
      phiSinMode (fun q : ℝ × StiefelV2 k => fkmPhiDeriv k du q.1 q.2) l p =
        -((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hmem_φ : ∀ φ : ℝ, quarticFKMParam k (φ, p) ∈ regularOpenSet (quarticFKMPhi k) := fun φ => by
    rw [← fkmParamAmbient_embed]
    exact fkmParamAmbient_mem_all_phi (fkmStiefelEmbed_mem_fkmParamOpenSet hk p) φ
  let h : ℝ → ℝ := fun φ => u (quarticFKMParam k (φ, p))
  let h' : ℝ → ℝ := fun φ => fkmPhiDeriv k du φ p
  have hh_c : Continuous h :=
    huCont.comp_continuous ((continuous_quarticFKMParam k).comp (continuous_id.prodMk continuous_const)) hmem_φ
  have hh'_c : Continuous h' := by
    unfold h' fkmPhiDeriv vecDot
    refine continuous_finsetSum Finset.univ (fun a _ => pcont_mul ?_ ?_)
    · exact (hdu.grad_contOn a).comp_continuous
        ((continuous_quarticFKMParam k).comp (continuous_id.prodMk continuous_const)) hmem_φ
    · unfold fkmPhiTangent fkmJoin
      by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceDIte]
      · exact ((Real.continuous_sin.neg.mul continuous_const).mul continuous_const).sub
          ((Real.continuous_cos.mul continuous_const).mul continuous_const)
      · exact ((Real.continuous_cos.mul continuous_const).mul continuous_const).sub
          ((Real.continuous_sin.mul continuous_const).mul continuous_const)
  have hhd : ∀ φ : ℝ, HasDerivAt h (h' φ) φ := hasDerivAt_quarticFKMParam_phi hk hdu p
  have hh_per : h (2 * Real.pi) = h 0 := by
    dsimp [h]; rw [← zero_add (2 * Real.pi), quarticFKMParam_periodic]
  refine ⟨?_, fun l => ?_, fun l => ?_⟩
  · unfold phiMeanMode
    have hftc := cInt_deriv_eq_sub h2pi hh'_c.continuousOn (fun φ _ => hhd φ)
    dsimp [h, h'] at hftc hh_per
    rw [hftc, hh_per, sub_self, mul_zero]
  · set m : ℝ := ((l + 1 : ℕ) : ℝ)
    have hcos_m : Real.cos (m * (2 * Real.pi)) = Real.cos (m * 0) := by
      have : m * (2 * Real.pi) = 0 + ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi, mul_zero]
    let F : ℝ → ℝ := fun φ => h φ * Real.cos (m * φ)
    let f : ℝ → ℝ := fun φ => h' φ * Real.cos (m * φ) - m * (h φ * Real.sin (m * φ))
    have hcm : Continuous (fun φ : ℝ => Real.cos (m * φ)) :=
      Real.continuous_cos.comp (pcont_const_mul m continuous_id)
    have hsm : Continuous (fun φ : ℝ => Real.sin (m * φ)) :=
      Real.continuous_sin.comp (pcont_const_mul m continuous_id)
    have hf_d : ∀ φ : ℝ, HasDerivAt F (f φ) φ := fun φ => by
      have hdc : HasDerivAt (fun θ => Real.cos (m * θ)) (-Real.sin (m * φ) * m) φ :=
        HasDerivAt.comp φ (Real.hasDerivAt_cos (m * φ))
          (((hasDerivAt_id' φ).const_mul m).congr_deriv (mul_one m))
      exact ((hhd φ).mul hdc).congr_deriv (by dsimp [f]; ring)
    have hftc := cInt_deriv_eq_sub h2pi
      (pcont_sub (pcont_mul hh'_c hcm) (pcont_const_mul m (pcont_mul hh_c hsm))).continuousOn
      (fun φ _ => hf_d φ)
    have hbd : F (2 * Real.pi) - F 0 = 0 := by
      dsimp [F]; rw [hh_per, hcos_m, sub_self]
    rw [hbd, cInt_sub h2pi (pcont_mul hh'_c hcm).continuousOn
      (pcont_const_mul m (pcont_mul hh_c hsm)).continuousOn,
      cInt_const_mul h2pi m (pcont_mul hh_c hsm).continuousOn] at hftc
    unfold phiCosMode fkmSinModeAmb
    have hemb : ∀ φ : ℝ, u (fkmParamAmbient k φ (fkmStiefelEmbed k p)) = h φ :=
      fun φ => by rw [fkmParamAmbient_embed]
    simp_rw [hemb]
    dsimp [h', m] at hftc ⊢
    first | linear_combination -(1 / Real.pi) * hftc | linear_combination (1 / Real.pi) * hftc
  · set m : ℝ := ((l + 1 : ℕ) : ℝ)
    have hsin_m : Real.sin (m * (2 * Real.pi)) = Real.sin (m * 0) := by
      have : m * (2 * Real.pi) = 0 + ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi, mul_zero]
    let F : ℝ → ℝ := fun φ => h φ * Real.sin (m * φ)
    let f : ℝ → ℝ := fun φ => h' φ * Real.sin (m * φ) + m * (h φ * Real.cos (m * φ))
    have hcm : Continuous (fun φ : ℝ => Real.cos (m * φ)) :=
      Real.continuous_cos.comp (pcont_const_mul m continuous_id)
    have hsm : Continuous (fun φ : ℝ => Real.sin (m * φ)) :=
      Real.continuous_sin.comp (pcont_const_mul m continuous_id)
    have hf_d : ∀ φ : ℝ, HasDerivAt F (f φ) φ := fun φ => by
      have hds : HasDerivAt (fun θ => Real.sin (m * θ)) (Real.cos (m * φ) * m) φ :=
        HasDerivAt.comp φ (Real.hasDerivAt_sin (m * φ))
          (((hasDerivAt_id' φ).const_mul m).congr_deriv (mul_one m))
      exact ((hhd φ).mul hds).congr_deriv (by dsimp [f]; ring)
    have hftc := cInt_deriv_eq_sub h2pi
      (pcont_add (pcont_mul hh'_c hsm) (pcont_const_mul m (pcont_mul hh_c hcm))).continuousOn
      (fun φ _ => hf_d φ)
    have hbd : F (2 * Real.pi) - F 0 = 0 := by
      dsimp [F]; rw [hh_per, hsin_m, sub_self]
    rw [hbd, cInt_add h2pi (pcont_mul hh'_c hsm).continuousOn
      (pcont_const_mul m (pcont_mul hh_c hcm)).continuousOn,
      cInt_const_mul h2pi m (pcont_mul hh_c hcm).continuousOn] at hftc
    unfold phiSinMode fkmCosModeAmb
    have hemb : ∀ φ : ℝ, u (fkmParamAmbient k φ (fkmStiefelEmbed k p)) = h φ :=
      fun φ => by rw [fkmParamAmbient_embed]
    simp_rw [hemb]
    dsimp [h', m] at hftc ⊢
    first | linear_combination -(1 / Real.pi) * hftc | linear_combination (1 / Real.pi) * hftc

/-- Parity of `quarticFKMParam` and the Fourier modes under `stiefelRot π` (`(e_1, e_2) ↦ (-e_1, -e_2)`). -/
lemma quarticFKMParam_rot_pi (k : ℕ) (φ : ℝ) (p : StiefelV2 k) :
    quarticFKMParam k (φ, stiefelRot Real.pi p) = quarticFKMParam k (φ + Real.pi, p) := by
  have hrot_pi : stiefelRot Real.pi p = stiefelFlip1 (stiefelFlip2 p) := by
    apply Subtype.ext; ext i <;>
      simp [stiefelRot, stiefelRightAct, o2RotMat, stiefelFlip1, stiefelFlip2,
        Real.cos_pi, Real.sin_pi]
  rw [hrot_pi]
  funext a; unfold quarticFKMParam fkmJoin stiefelFlip1 stiefelFlip2
  by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceDIte, Real.cos_add_pi, Real.sin_add_pi] <;> ring

lemma cos_and_sin_nat_mul_sub_pi (m : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * (θ - Real.pi)) = (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * θ) ∧
    Real.sin ((m : ℝ) * (θ - Real.pi)) = (-1 : ℝ) ^ m * Real.sin ((m : ℝ) * θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : ((m + 1 : ℕ) : ℝ) * (θ - Real.pi) =
          ((m : ℝ) * (θ - Real.pi) + θ) - Real.pi := by push_cast; ring
      have h2 : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
      constructor
      · rw [h1, Real.cos_sub_pi, Real.cos_add, ih.1, ih.2, h2, Real.cos_add, pow_succ]; ring
      · rw [h1, Real.sin_sub_pi, Real.sin_add, ih.1, ih.2, h2, Real.sin_add, pow_succ]; ring

lemma cos_nat_mul_sub_pi (m : ℕ) (θ : ℝ) :
    Real.cos ((m : ℝ) * (θ - Real.pi)) = (-1 : ℝ) ^ m * Real.cos ((m : ℝ) * θ) :=
  (cos_and_sin_nat_mul_sub_pi m θ).1

lemma sin_nat_mul_sub_pi (m : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * (θ - Real.pi)) = (-1 : ℝ) ^ m * Real.sin ((m : ℝ) * θ) :=
  (cos_and_sin_nat_mul_sub_pi m θ).2

lemma fkmModes_rot_pi_parity {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (p : StiefelV2 k) :
    fkmMeanModeAmb k u (fkmStiefelEmbed k (stiefelRot Real.pi p)) =
      fkmMeanModeAmb k u (fkmStiefelEmbed k p) ∧
    (∀ l : ℕ,
      fkmCosModeAmb k u l (fkmStiefelEmbed k (stiefelRot Real.pi p)) =
        (-1 : ℝ) ^ (l + 1) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ∧
    (∀ l : ℕ,
      fkmSinModeAmb k u l (fkmStiefelEmbed k (stiefelRot Real.pi p)) =
        (-1 : ℝ) ^ (l + 1) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hmem_φ : ∀ φ : ℝ, quarticFKMParam k (φ, p) ∈ regularOpenSet (quarticFKMPhi k) := fun φ => by
    rw [← fkmParamAmbient_embed]
    exact fkmParamAmbient_mem_all_phi (fkmStiefelEmbed_mem_fkmParamOpenSet hk p) φ
  have hu_c : Continuous (fun φ : ℝ => u (quarticFKMParam k (φ, p))) :=
    huCont.comp_continuous
      ((continuous_quarticFKMParam k).comp (continuous_id.prodMk continuous_const)) hmem_φ
  refine ⟨?_, fun l => ?_, fun l => ?_⟩
  · unfold fkmMeanModeAmb
    simp_rw [fkmParamAmbient_embed, quarticFKMParam_rot_pi]
    rw [cInt_periodic_shift h2pi hu_c (fun φ => by rw [quarticFKMParam_periodic]) Real.pi]
  · unfold fkmCosModeAmb
    simp_rw [fkmParamAmbient_embed, quarticFKMParam_rot_pi]
    let g : ℝ → ℝ := fun θ =>
      u (quarticFKMParam k (θ, p)) * Real.cos (((l + 1 : ℕ) : ℝ) * (θ - Real.pi))
    have hg_c : Continuous g :=
      hu_c.mul (Real.continuous_cos.comp (pcont_const_mul _ (continuous_id.sub continuous_const)))
    have hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := fun θ => by
      dsimp [g]; rw [quarticFKMParam_periodic]
      have : ((l + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi - Real.pi) =
          ((l + 1 : ℕ) : ℝ) * (θ - Real.pi) + ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    have h1 : cInt 0 (2 * Real.pi) (fun φ =>
        u (quarticFKMParam k (φ + Real.pi, p)) * Real.cos (((l + 1 : ℕ) : ℝ) * φ)) =
        cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) :=
      cInt_congr h2pi (fun φ _ => by dsimp [g]; ring_nf)
    rw [h1, cInt_periodic_shift h2pi hg_c hg_per Real.pi]
    have hcm : Continuous (fun θ : ℝ => Real.cos (((l + 1 : ℕ) : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have h2 : cInt 0 (2 * Real.pi) g = (-1 : ℝ) ^ (l + 1) *
        cInt 0 (2 * Real.pi) (fun θ => u (quarticFKMParam k (θ, p)) *
          Real.cos (((l + 1 : ℕ) : ℝ) * θ)) := by
      rw [← cInt_const_mul h2pi ((-1 : ℝ) ^ (l + 1)) (pcont_mul hu_c hcm).continuousOn]
      exact cInt_congr h2pi (fun θ _ => by
        dsimp [g]; rw [cos_nat_mul_sub_pi (l + 1) θ]; ring)
    rw [h2]; ring
  · unfold fkmSinModeAmb
    simp_rw [fkmParamAmbient_embed, quarticFKMParam_rot_pi]
    let g : ℝ → ℝ := fun θ =>
      u (quarticFKMParam k (θ, p)) * Real.sin (((l + 1 : ℕ) : ℝ) * (θ - Real.pi))
    have hg_c : Continuous g :=
      hu_c.mul (Real.continuous_sin.comp (pcont_const_mul _ (continuous_id.sub continuous_const)))
    have hg_per : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ := fun θ => by
      dsimp [g]; rw [quarticFKMParam_periodic]
      have : ((l + 1 : ℕ) : ℝ) * (θ + 2 * Real.pi - Real.pi) =
          ((l + 1 : ℕ) : ℝ) * (θ - Real.pi) + ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    have h1 : cInt 0 (2 * Real.pi) (fun φ =>
        u (quarticFKMParam k (φ + Real.pi, p)) * Real.sin (((l + 1 : ℕ) : ℝ) * φ)) =
        cInt 0 (2 * Real.pi) (fun φ => g (φ + Real.pi)) :=
      cInt_congr h2pi (fun φ _ => by dsimp [g]; ring_nf)
    rw [h1, cInt_periodic_shift h2pi hg_c hg_per Real.pi]
    have hsm : Continuous (fun θ : ℝ => Real.sin (((l + 1 : ℕ) : ℝ) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    have h2 : cInt 0 (2 * Real.pi) g = (-1 : ℝ) ^ (l + 1) *
        cInt 0 (2 * Real.pi) (fun θ => u (quarticFKMParam k (θ, p)) *
          Real.sin (((l + 1 : ℕ) : ℝ) * θ)) := by
      rw [← cInt_const_mul h2pi ((-1 : ℝ) ^ (l + 1)) (pcont_mul hu_c hsm).continuousOn]
      exact cInt_congr h2pi (fun θ _ => by
        dsimp [g]; rw [sin_nat_mul_sub_pi (l + 1) θ]; ring)
    rw [h2]; ring

/-! ## Section 2: Pointwise 1D Fourier-Bessel Summation and Fejér Mode Reduction on `M_{1,k}^{2k+2}` -/

/-- Stiefel energy density of the `m = 0` mode `A_0`. -/
noncomputable def fkmModeZeroDensity (k : ℕ)
    (dA₀ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) : ℝ :=
  ((k : ℝ) + 1) * (stiefelRotGrad dA₀ p) ^ 2 +
    fkmC1 k * vecNormSq (stiefelD1 dA₀ p) +
    fkmC2 k * vecNormSq (stiefelD2 dA₀ p)

/-- Stiefel energy density of a positive Fourier mode `(A_l, B_l)` (`m = l + 1`). -/
noncomputable def fkmModePosDensity (k : ℕ) (m : ℝ)
    (A B : (Fin (2 * k + 4) → ℝ) → ℝ)
    (dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ) (p : StiefelV2 k) : ℝ :=
  let a := A (fkmStiefelEmbed k p)
  let b := B (fkmStiefelEmbed k p)
  let sa := stiefelRotGrad dA p
  let sb := stiefelRotGrad dB p
  m ^ 2 * ((k : ℝ) + 1) * (a ^ 2 + b ^ 2) +
    ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) +
    2 * m * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) * (b * sa - a * sb) +
    fkmC1 k * (vecNormSq (stiefelD1 dA p) + vecNormSq (stiefelD1 dB p)) +
    fkmC2 k * (vecNormSq (stiefelD2 dA p) + vecNormSq (stiefelD2 dB p))

lemma continuous_fkmModeZeroDensity {k : ℕ}
    {U : Set (Fin (2 * k + 4) → ℝ)} (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A₀ : (Fin (2 * k + 4) → ℝ) → ℝ} {dA₀ : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA₀ : HasContPartialsOn U A₀ dA₀) :
    Continuous (fkmModeZeroDensity k dA₀) := by
  unfold fkmModeZeroDensity vecNormSq
  exact pcont_add
    (pcont_add
      (pcont_const_mul _ (pcont_sq (continuous_stiefelRotGrad hsub hA₀)))
      (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun i _ =>
        pcont_sq (continuous_stiefelD1_coord hsub hA₀ i)))))
    (pcont_const_mul _ (continuous_finsetSum Finset.univ (fun i _ =>
      pcont_sq (continuous_stiefelD2_coord hsub hA₀ i))))

lemma continuous_fkmModePosDensity {k : ℕ} (m : ℝ)
    {U : Set (Fin (2 * k + 4) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : StiefelV2 k, fkmStiefelEmbed k p ∈ U)
    {A B : (Fin (2 * k + 4) → ℝ) → ℝ}
    {dA dB : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (hA : HasContPartialsOn U A dA) (hB : HasContPartialsOn U B dB) :
    Continuous (fkmModePosDensity k m A B dA dB) := by
  have hAc : Continuous (fun p : StiefelV2 k => A (fkmStiefelEmbed k p)) :=
    (hA.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hBc : Continuous (fun p : StiefelV2 k => B (fkmStiefelEmbed k p)) :=
    (hB.continuousOn_of_isOpen hU).comp_continuous (continuous_fkmStiefelEmbed k) hsub
  have hsA := continuous_stiefelRotGrad hsub hA
  have hsB := continuous_stiefelRotGrad hsub hB
  unfold fkmModePosDensity vecNormSq
  exact pcont_add
    (pcont_add
      (pcont_add
        (pcont_add
          (pcont_const_mul _ (pcont_add (pcont_sq hAc) (pcont_sq hBc)))
          (pcont_const_mul _ (pcont_add (pcont_sq hsA) (pcont_sq hsB))))
        (pcont_const_mul _ (pcont_sub (pcont_mul hBc hsA) (pcont_mul hAc hsB))))
      (pcont_const_mul _ (pcont_add
        (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hA i)))
        (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD1_coord hsub hB i))))))
    (pcont_const_mul _ (pcont_add
      (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hA i)))
      (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (continuous_stiefelD2_coord hsub hB i)))))

/-- **Pointwise 1D Fourier-Bessel Lower Bound Across All `2k + 6` Tangential Gradient Components**:
For every fixed frame `p : StiefelV2 k` and cutoff `N : ℕ`,
`2π E_0(A_0)(p) + π ∑_{l < N} E_{l+1}(A_l, B_l)(p) ≤ ∫_0^{2π} |∇^M u(Ψ_k(φ, p))|² dφ`. -/
theorem fkm_pointwise_fourier_bessel_grad {k : ℕ} (hk : 1 ≤ k)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (p : StiefelV2 k) (N : ℕ) :
    2 * Real.pi * fkmModeZeroDensity k (fkmMeanModeAmbGrad k du) p +
      Real.pi * ∑ l ∈ Finset.range N,
        fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
          (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
          (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l) p ≤
    cInt 0 (2 * Real.pi) (fun φ =>
      vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
        tangentialProjectorEntry (quarticFKMPhi k) (quarticFKMParam k (φ, p)) a b *
          du (quarticFKMParam k (φ, p)) b)) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by linarith
  have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hc1_nn : 0 ≤ fkmC1 k := by unfold fkmC1; positivity
  have hc2_nn : 0 ≤ fkmC2 k := by unfold fkmC2; positivity
  have hmem_φ : ∀ φ : ℝ, quarticFKMParam k (φ, p) ∈ regularOpenSet (quarticFKMPhi k) := fun φ => by
    rw [← fkmParamAmbient_embed]
    exact fkmParamAmbient_mem_all_phi (fkmStiefelEmbed_mem_fkmParamOpenSet hk p) φ
  have hdu_c : ∀ a : Fin (2 * k + 4), Continuous (fun φ : ℝ => du (quarticFKMParam k (φ, p)) a) :=
    fun a => (hdu.grad_contOn a).comp_continuous
      ((continuous_quarticFKMParam k).comp (continuous_id.prodMk continuous_const)) hmem_φ
  let w₁ : ℝ → ℝ := fun φ => fkmPhiDeriv k du φ p
  let w₂ : ℝ → ℝ := fun φ =>
    Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p + Real.sqrt (k : ℝ) * fkmPhiDeriv k du φ p
  let d₁ : Fin (k + 2) → ℝ → ℝ := fun i φ => fkmHorizontalD1 k du φ p i
  let d₂ : Fin (k + 2) → ℝ → ℝ := fun i φ => fkmHorizontalD2 k du φ p i
  have hw₁_c : Continuous w₁ := by
    unfold w₁ fkmPhiDeriv vecDot fkmPhiTangent fkmJoin
    refine continuous_finsetSum Finset.univ (fun a _ => (hdu_c a).mul ?_)
    by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceDIte]
    · exact ((Real.continuous_sin.neg.mul continuous_const).mul continuous_const).sub
        ((Real.continuous_cos.mul continuous_const).mul continuous_const)
    · exact ((Real.continuous_cos.mul continuous_const).mul continuous_const).sub
        ((Real.continuous_sin.mul continuous_const).mul continuous_const)
  have hrot_c : Continuous (fun φ : ℝ => fkmRotDeriv k du φ p) := by
    unfold fkmRotDeriv vecDot fkmRotTangent fkmJoin
    refine continuous_finsetSum Finset.univ (fun a _ => (hdu_c a).mul ?_)
    by_cases ha : a.1 < k + 2 <;> simp only [ha, ↓reduceDIte]
    · exact ((Real.continuous_cos.mul continuous_const).mul continuous_const).add
        ((Real.continuous_sin.mul continuous_const).mul continuous_const)
    · exact ((Real.continuous_sin.mul continuous_const).mul continuous_const).sub
        ((Real.continuous_cos.mul continuous_const).mul continuous_const)
  have hw₂_c : Continuous w₂ :=
    (pcont_const_mul _ hrot_c).add (pcont_const_mul _ hw₁_c)
  have hd₁_c : ∀ i : Fin (k + 2), Continuous (d₁ i) := by
    intro i; unfold d₁ fkmHorizontalD1 stiefelHorizProj vecDot fkmLeft fkmRight
    have hg : ∀ j : Fin (k + 2), Continuous (fun φ : ℝ =>
        fkmR1 k * (Real.cos φ * du (quarticFKMParam k (φ, p)) (fkmLeftIdx k j) +
          Real.sin φ * du (quarticFKMParam k (φ, p)) (fkmRightIdx k j))) :=
      fun j => pcont_const_mul _ ((Real.continuous_cos.mul (hdu_c _)).add
        (Real.continuous_sin.mul (hdu_c _)))
    exact ((hg i).sub ((continuous_finsetSum Finset.univ (fun j _ => (hg j).mul continuous_const)).mul
      continuous_const)).sub
      ((continuous_finsetSum Finset.univ (fun j _ => (hg j).mul continuous_const)).mul continuous_const)
  have hd₂_c : ∀ i : Fin (k + 2), Continuous (d₂ i) := by
    intro i; unfold d₂ fkmHorizontalD2 stiefelHorizProj vecDot fkmLeft fkmRight
    have hg : ∀ j : Fin (k + 2), Continuous (fun φ : ℝ =>
        fkmR2 k * (-Real.sin φ * du (quarticFKMParam k (φ, p)) (fkmLeftIdx k j) +
          Real.cos φ * du (quarticFKMParam k (φ, p)) (fkmRightIdx k j))) :=
      fun j => pcont_const_mul _ ((Real.continuous_sin.neg.mul (hdu_c _)).add
        (Real.continuous_cos.mul (hdu_c _)))
    exact ((hg i).sub ((continuous_finsetSum Finset.univ (fun j _ => (hg j).mul continuous_const)).mul
      continuous_const)).sub
      ((continuous_finsetSum Finset.univ (fun j _ => (hg j).mul continuous_const)).mul continuous_const)
  -- Apply `fourier_bessel_1d` to `w₁`, `w₂`, `d₁ i`, and `d₂ i`:
  have hb₁ := fourier_bessel_1d hw₁_c N
  have hb₂ := fourier_bessel_1d hw₂_c N
  have hbd₁ : ∀ i : Fin (k + 2),
      2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => d₁ i q.1) ()) ^ 2 +
        Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode (fun q : ℝ × Unit => d₁ i q.1) l ()) ^ 2 +
           (phiSinMode (fun q : ℝ × Unit => d₁ i q.1) l ()) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (d₁ i φ) ^ 2) :=
    fun i => fourier_bessel_1d (hd₁_c i) N
  have hbd₂ : ∀ i : Fin (k + 2),
      2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => d₂ i q.1) ()) ^ 2 +
        Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode (fun q : ℝ × Unit => d₂ i q.1) l ()) ^ 2 +
           (phiSinMode (fun q : ℝ × Unit => d₂ i q.1) l ()) ^ 2) ≤
      cInt 0 (2 * Real.pi) (fun φ => (d₂ i φ) ^ 2) :=
    fun i => fourier_bessel_1d (hd₂_c i) N
  -- Identify the Fourier coefficients of `w₁, w₂, d₁ i, d₂ i` with Stiefel mode derivatives:
  obtain ⟨hφ0, hφc, hφs⟩ := fkmPhiDeriv_fourier_modes hk huCont hdu p
  have hm0 := fkmWeightedMode_stiefelOps hk hdu (1 / (2 * Real.pi)) (fun _ => (1 : ℝ)) (pcont_const 1) p
  have hmc : ∀ l : ℕ, _ := fun l => fkmWeightedMode_stiefelOps hk hdu (1 / Real.pi)
    (fun φ => Real.cos (((l + 1 : ℕ) : ℝ) * φ))
    (Real.continuous_cos.comp (pcont_const_mul _ continuous_id)) p
  have hms : ∀ l : ℕ, _ := fun l => fkmWeightedMode_stiefelOps hk hdu (1 / Real.pi)
    (fun φ => Real.sin (((l + 1 : ℕ) : ℝ) * φ))
    (Real.continuous_sin.comp (pcont_const_mul _ continuous_id)) p
  have hw1_0 : phiMeanMode (fun q : ℝ × Unit => w₁ q.1) () = 0 := hφ0
  have hw1_c : ∀ l : ℕ, phiCosMode (fun q : ℝ × Unit => w₁ q.1) l () =
      ((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p) := hφc
  have hw1_s : ∀ l : ℕ, phiSinMode (fun q : ℝ × Unit => w₁ q.1) l () =
      -((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p) := hφs
  have hw2_0 : phiMeanMode (fun q : ℝ × Unit => w₂ q.1) () =
      Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmMeanModeAmbGrad k du) p := by
    have hr0 : (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p) =
        stiefelRotGrad (fkmMeanModeAmbGrad k du) p := by
      have h := hm0.1
      have heq : fkmMeanModeAmbGrad k du =
          fkmWeightedModeGrad k du (1 / (2 * Real.pi)) (fun _ => (1 : ℝ)) := by
        funext y a; unfold fkmMeanModeAmbGrad fkmWeightedModeGrad; simp
      rw [heq, h]; simp
    unfold phiMeanMode; dsimp [w₂]
    rw [cInt_add h2pi (pcont_const_mul _ hrot_c).continuousOn (pcont_const_mul _ hw₁_c).continuousOn,
      cInt_const_mul h2pi _ hrot_c.continuousOn, cInt_const_mul h2pi _ hw₁_c.continuousOn]
    have h0' : (1 / (2 * Real.pi)) * cInt 0 (2 * Real.pi) w₁ = 0 := hφ0
    linear_combination Real.sqrt ((k : ℝ) + 1) * hr0 + Real.sqrt (k : ℝ) * h0'
  have hw2_c : ∀ l : ℕ, phiCosMode (fun q : ℝ × Unit => w₂ q.1) l () =
      Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmCosModeAmbGrad k du l) p +
        Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) := by
    intro l
    let wc : ℝ → ℝ := fun φ => Real.cos (((l + 1 : ℕ) : ℝ) * φ)
    have hwc : Continuous wc := Real.continuous_cos.comp (pcont_const_mul _ continuous_id)
    have hrc : (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * wc φ) =
        stiefelRotGrad (fkmCosModeAmbGrad k du l) p := (hmc l).1.symm
    have hpc : (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => w₁ φ * wc φ) =
        ((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p) := hφc l
    unfold phiCosMode; dsimp [w₂]
    have hsplit : cInt 0 (2 * Real.pi) (fun φ =>
        (Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p + Real.sqrt (k : ℝ) * w₁ φ) * wc φ) =
        Real.sqrt ((k : ℝ) + 1) * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * wc φ) +
        Real.sqrt (k : ℝ) * cInt 0 (2 * Real.pi) (fun φ => w₁ φ * wc φ) := by
      rw [cInt_congr h2pi (fun φ _ => by
            show _ = Real.sqrt ((k : ℝ) + 1) * (fkmRotDeriv k du φ p * wc φ) +
              Real.sqrt (k : ℝ) * (w₁ φ * wc φ)
            ring),
        cInt_add h2pi (pcont_const_mul _ (pcont_mul hrot_c hwc)).continuousOn
          (pcont_const_mul _ (pcont_mul hw₁_c hwc)).continuousOn,
        cInt_const_mul h2pi _ (pcont_mul hrot_c hwc).continuousOn,
        cInt_const_mul h2pi _ (pcont_mul hw₁_c hwc).continuousOn]
    change (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ =>
      (Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p + Real.sqrt (k : ℝ) * w₁ φ) * wc φ) = _
    rw [hsplit]
    linear_combination Real.sqrt ((k : ℝ) + 1) * hrc + Real.sqrt (k : ℝ) * hpc
  have hw2_s : ∀ l : ℕ, phiSinMode (fun q : ℝ × Unit => w₂ q.1) l () =
      Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmSinModeAmbGrad k du l) p -
        Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) := by
    intro l
    let ws : ℝ → ℝ := fun φ => Real.sin (((l + 1 : ℕ) : ℝ) * φ)
    have hws : Continuous ws := Real.continuous_sin.comp (pcont_const_mul _ continuous_id)
    have hrs : (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * ws φ) =
        stiefelRotGrad (fkmSinModeAmbGrad k du l) p := (hms l).1.symm
    have hps : (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ => w₁ φ * ws φ) =
        -((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p) := hφs l
    unfold phiSinMode; dsimp [w₂]
    have hsplit : cInt 0 (2 * Real.pi) (fun φ =>
        (Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p + Real.sqrt (k : ℝ) * w₁ φ) * ws φ) =
        Real.sqrt ((k : ℝ) + 1) * cInt 0 (2 * Real.pi) (fun φ => fkmRotDeriv k du φ p * ws φ) +
        Real.sqrt (k : ℝ) * cInt 0 (2 * Real.pi) (fun φ => w₁ φ * ws φ) := by
      rw [cInt_congr h2pi (fun φ _ => by
            show _ = Real.sqrt ((k : ℝ) + 1) * (fkmRotDeriv k du φ p * ws φ) +
              Real.sqrt (k : ℝ) * (w₁ φ * ws φ)
            ring),
        cInt_add h2pi (pcont_const_mul _ (pcont_mul hrot_c hws)).continuousOn
          (pcont_const_mul _ (pcont_mul hw₁_c hws)).continuousOn,
        cInt_const_mul h2pi _ (pcont_mul hrot_c hws).continuousOn,
        cInt_const_mul h2pi _ (pcont_mul hw₁_c hws).continuousOn]
    change (1 / Real.pi) * cInt 0 (2 * Real.pi) (fun φ =>
      (Real.sqrt ((k : ℝ) + 1) * fkmRotDeriv k du φ p + Real.sqrt (k : ℝ) * w₁ φ) * ws φ) = _
    rw [hsplit]
    linear_combination Real.sqrt ((k : ℝ) + 1) * hrs + Real.sqrt (k : ℝ) * hps
  have hd1_0 : ∀ i : Fin (k + 2), phiMeanMode (fun q : ℝ × Unit => d₁ i q.1) () =
      stiefelD1 (fkmMeanModeAmbGrad k du) p i := by
    intro i; have h := hm0.2.1 i
    have heq : fkmMeanModeAmbGrad k du =
        fkmWeightedModeGrad k du (1 / (2 * Real.pi)) (fun _ => (1 : ℝ)) := by
      funext y a; unfold fkmMeanModeAmbGrad fkmWeightedModeGrad; simp
    rw [heq, h]; unfold phiMeanMode; dsimp [d₁]; simp
  have hd1_c : ∀ l i, phiCosMode (fun q : ℝ × Unit => d₁ i q.1) l () =
      stiefelD1 (fkmCosModeAmbGrad k du l) p i := fun l i => (hmc l).2.1 i |>.symm
  have hd1_s : ∀ l i, phiSinMode (fun q : ℝ × Unit => d₁ i q.1) l () =
      stiefelD1 (fkmSinModeAmbGrad k du l) p i := fun l i => (hms l).2.1 i |>.symm
  have hd2_0 : ∀ i : Fin (k + 2), phiMeanMode (fun q : ℝ × Unit => d₂ i q.1) () =
      stiefelD2 (fkmMeanModeAmbGrad k du) p i := by
    intro i; have h := hm0.2.2 i
    have heq : fkmMeanModeAmbGrad k du =
        fkmWeightedModeGrad k du (1 / (2 * Real.pi)) (fun _ => (1 : ℝ)) := by
      funext y a; unfold fkmMeanModeAmbGrad fkmWeightedModeGrad; simp
    rw [heq, h]; unfold phiMeanMode; dsimp [d₂]; simp
  have hd2_c : ∀ l i, phiCosMode (fun q : ℝ × Unit => d₂ i q.1) l () =
      stiefelD2 (fkmCosModeAmbGrad k du l) p i := fun l i => (hmc l).2.2 i |>.symm
  have hd2_s : ∀ l i, phiSinMode (fun q : ℝ × Unit => d₂ i q.1) l () =
      stiefelD2 (fkmSinModeAmbGrad k du l) p i := fun l i => (hms l).2.2 i |>.symm
  -- Sum the Bessel bounds across `w₁`, `w₂`, `fkmC1 * ∑_i d₁ i`, and `fkmC2 * ∑_i d₂ i`:
  have hsum_d1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 2))))
    (fun i _ => hbd₁ i)
  have hsum_d2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 2))))
    (fun i _ => hbd₂ i)
  have htotal_bessel :
      (2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => w₁ q.1) ()) ^ 2 +
        Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode (fun q : ℝ × Unit => w₁ q.1) l ()) ^ 2 +
           (phiSinMode (fun q : ℝ × Unit => w₁ q.1) l ()) ^ 2)) +
      (2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => w₂ q.1) ()) ^ 2 +
        Real.pi * ∑ l ∈ Finset.range N,
          ((phiCosMode (fun q : ℝ × Unit => w₂ q.1) l ()) ^ 2 +
           (phiSinMode (fun q : ℝ × Unit => w₂ q.1) l ()) ^ 2)) +
      fkmC1 k * (∑ i : Fin (k + 2),
        (2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => d₁ i q.1) ()) ^ 2 +
          Real.pi * ∑ l ∈ Finset.range N,
            ((phiCosMode (fun q : ℝ × Unit => d₁ i q.1) l ()) ^ 2 +
             (phiSinMode (fun q : ℝ × Unit => d₁ i q.1) l ()) ^ 2))) +
      fkmC2 k * (∑ i : Fin (k + 2),
        (2 * Real.pi * (phiMeanMode (fun q : ℝ × Unit => d₂ i q.1) ()) ^ 2 +
          Real.pi * ∑ l ∈ Finset.range N,
            ((phiCosMode (fun q : ℝ × Unit => d₂ i q.1) l ()) ^ 2 +
             (phiSinMode (fun q : ℝ × Unit => d₂ i q.1) l ()) ^ 2))) ≤
      cInt 0 (2 * Real.pi) (fun φ =>
        vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
          tangentialProjectorEntry (quarticFKMPhi k) (quarticFKMParam k (φ, p)) a b *
            du (quarticFKMParam k (φ, p)) b)) := by
    have hrhs_eq :
        cInt 0 (2 * Real.pi) (fun φ => (w₁ φ) ^ 2) +
          cInt 0 (2 * Real.pi) (fun φ => (w₂ φ) ^ 2) +
          fkmC1 k * (∑ i : Fin (k + 2), cInt 0 (2 * Real.pi) (fun φ => (d₁ i φ) ^ 2)) +
          fkmC2 k * (∑ i : Fin (k + 2), cInt 0 (2 * Real.pi) (fun φ => (d₂ i φ) ^ 2)) =
        cInt 0 (2 * Real.pi) (fun φ =>
          vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
            tangentialProjectorEntry (quarticFKMPhi k) (quarticFKMParam k (φ, p)) a b *
              du (quarticFKMParam k (φ, p)) b)) := by
      rw [← cInt_finset_sum_two_pi Finset.univ (fun i _ => (pcont_sq (hd₁_c i)).continuousOn),
        ← cInt_finset_sum_two_pi Finset.univ (fun i _ => (pcont_sq (hd₂_c i)).continuousOn),
        ← cInt_const_mul h2pi (fkmC1 k)
          (continuousOn_finsetSum Finset.univ (fun i _ => (pcont_sq (hd₁_c i)).continuousOn)),
        ← cInt_const_mul h2pi (fkmC2 k)
          (continuousOn_finsetSum Finset.univ (fun i _ => (pcont_sq (hd₂_c i)).continuousOn)),
        ← cInt_add h2pi (pcont_sq hw₁_c).continuousOn (pcont_sq hw₂_c).continuousOn,
        ← cInt_add h2pi (pcont_add (pcont_sq hw₁_c) (pcont_sq hw₂_c)).continuousOn
          (pcont_const_mul (fkmC1 k) (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (hd₁_c i)))).continuousOn,
        ← cInt_add h2pi
          (pcont_add (pcont_add (pcont_sq hw₁_c) (pcont_sq hw₂_c))
            (pcont_const_mul (fkmC1 k) (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (hd₁_c i))))).continuousOn
          (pcont_const_mul (fkmC2 k) (continuous_finsetSum Finset.univ (fun i _ => pcont_sq (hd₂_c i)))).continuousOn]
      exact cInt_congr h2pi (fun φ _ => (quarticFKM1k_tangentialGradNormSq_param hk du φ p).symm)
    rw [← hrhs_eq]
    have hm1 := mul_le_mul_of_nonneg_left hsum_d1 hc1_nn
    have hm2 := mul_le_mul_of_nonneg_left hsum_d2 hc2_nn
    linarith [hb₁, hb₂, hm1, hm2]
  -- Algebraic match of the LHS with `2π E_0 + π ∑_{l < N} E_{l+1}`:
  refine le_trans (le_of_eq ?_) htotal_bessel
  simp_rw [hw1_0, hw1_c, hw1_s, hw2_0, hw2_c, hw2_s, hd1_0, hd1_c, hd1_s, hd2_0, hd2_c, hd2_s]
  have hsq_k : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_nn
  have hsq_k1 : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt hk1_nn
  have hsqrt_mul : Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) =
      Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := Real.sqrt_mul hk_nn _
  have hd1_swap :
      (∑ i : Fin (k + 2),
        (2 * Real.pi * (stiefelD1 (fkmMeanModeAmbGrad k du) p i) ^ 2 +
          Real.pi * ∑ l ∈ Finset.range N,
            ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2))) =
      2 * Real.pi * (∑ i : Fin (k + 2), (stiefelD1 (fkmMeanModeAmbGrad k du) p i) ^ 2) +
        Real.pi * ∑ l ∈ Finset.range N,
          ∑ i : Fin (k + 2),
            ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hd2_swap :
      (∑ i : Fin (k + 2),
        (2 * Real.pi * (stiefelD2 (fkmMeanModeAmbGrad k du) p i) ^ 2 +
          Real.pi * ∑ l ∈ Finset.range N,
            ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2))) =
      2 * Real.pi * (∑ i : Fin (k + 2), (stiefelD2 (fkmMeanModeAmbGrad k du) p i) ^ 2) +
        Real.pi * ∑ l ∈ Finset.range N,
          ∑ i : Fin (k + 2),
            ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hd1_swap, hd2_swap]
  have hzero_eq :
      2 * Real.pi * fkmModeZeroDensity k (fkmMeanModeAmbGrad k du) p =
        2 * Real.pi * 0 ^ 2 +
        2 * Real.pi * (Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmMeanModeAmbGrad k du) p) ^ 2 +
        fkmC1 k * (2 * Real.pi * ∑ i : Fin (k + 2), (stiefelD1 (fkmMeanModeAmbGrad k du) p i) ^ 2) +
        fkmC2 k * (2 * Real.pi * ∑ i : Fin (k + 2), (stiefelD2 (fkmMeanModeAmbGrad k du) p i) ^ 2) := by
    unfold fkmModeZeroDensity vecNormSq
    calc 2 * Real.pi * (((k : ℝ) + 1) * (stiefelRotGrad (fkmMeanModeAmbGrad k du) p) ^ 2 +
            fkmC1 k * ∑ i, (stiefelD1 (fkmMeanModeAmbGrad k du) p i) ^ 2 +
            fkmC2 k * ∑ i, (stiefelD2 (fkmMeanModeAmbGrad k du) p i) ^ 2)
        = 2 * Real.pi * 0 ^ 2 +
          2 * Real.pi * ((Real.sqrt ((k : ℝ) + 1)) ^ 2 * (stiefelRotGrad (fkmMeanModeAmbGrad k du) p) ^ 2) +
          fkmC1 k * (2 * Real.pi * ∑ i, (stiefelD1 (fkmMeanModeAmbGrad k du) p i) ^ 2) +
          fkmC2 k * (2 * Real.pi * ∑ i, (stiefelD2 (fkmMeanModeAmbGrad k du) p i) ^ 2) := by
            rw [hsq_k1]; ring
      _ = _ := by ring
  have hmode_eq : ∀ l : ℕ,
      fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
        (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
        (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l) p =
      ((((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
       (-((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2) +
      ((Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmCosModeAmbGrad k du l) p +
          Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p))) ^ 2 +
       (Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmSinModeAmbGrad k du l) p -
          Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p))) ^ 2) +
      fkmC1 k * (∑ i : Fin (k + 2),
        ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
         (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2)) +
      fkmC2 k * (∑ i : Fin (k + 2),
        ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
         (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2)) := by
    intro l
    unfold fkmModePosDensity vecNormSq
    simp_rw [Finset.sum_add_distrib, hsqrt_mul]
    set m : ℝ := ((l + 1 : ℕ) : ℝ)
    set a : ℝ := fkmCosModeAmb k u l (fkmStiefelEmbed k p)
    set b : ℝ := fkmSinModeAmb k u l (fkmStiefelEmbed k p)
    set sa : ℝ := stiefelRotGrad (fkmCosModeAmbGrad k du l) p
    set sb : ℝ := stiefelRotGrad (fkmSinModeAmbGrad k du l) p
    have htrig_alg :
        m ^ 2 * ((k : ℝ) + 1) * (a ^ 2 + b ^ 2) +
          ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) +
          2 * m * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb) =
        ((m * b) ^ 2 + (-m * a) ^ 2) +
        ((Real.sqrt ((k : ℝ) + 1) * sa + Real.sqrt (k : ℝ) * (m * b)) ^ 2 +
         (Real.sqrt ((k : ℝ) + 1) * sb - Real.sqrt (k : ℝ) * (m * a)) ^ 2) := by
      calc m ^ 2 * ((k : ℝ) + 1) * (a ^ 2 + b ^ 2) +
            ((k : ℝ) + 1) * (sa ^ 2 + sb ^ 2) +
            2 * m * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb)
          = m ^ 2 * (1 + (Real.sqrt (k : ℝ)) ^ 2) * (a ^ 2 + b ^ 2) +
            (Real.sqrt ((k : ℝ) + 1)) ^ 2 * (sa ^ 2 + sb ^ 2) +
            2 * m * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1)) * (b * sa - a * sb) := by
              rw [hsq_k, hsq_k1]; ring
        _ = ((m * b) ^ 2 + (-m * a) ^ 2) +
            ((Real.sqrt ((k : ℝ) + 1) * sa + Real.sqrt (k : ℝ) * (m * b)) ^ 2 +
             (Real.sqrt ((k : ℝ) + 1) * sb - Real.sqrt (k : ℝ) * (m * a)) ^ 2) := by ring
    rw [htrig_alg]
  rw [hzero_eq]
  simp_rw [hmode_eq]
  have hcomb_sum :
      Real.pi * (∑ l ∈ Finset.range N,
        ((((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
         (-((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2)) +
      Real.pi * (∑ l ∈ Finset.range N,
        ((Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmCosModeAmbGrad k du l) p +
            Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p))) ^ 2 +
         (Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmSinModeAmbGrad k du l) p -
            Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p))) ^ 2)) +
      fkmC1 k * (Real.pi * ∑ l ∈ Finset.range N,
        ∑ i : Fin (k + 2),
          ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
           (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2)) +
      fkmC2 k * (Real.pi * ∑ l ∈ Finset.range N,
        ∑ i : Fin (k + 2),
          ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
           (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2)) =
      Real.pi * ∑ l ∈ Finset.range N,
        (((((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
          (-((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2) +
         ((Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmCosModeAmbGrad k du l) p +
             Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmSinModeAmb k u l (fkmStiefelEmbed k p))) ^ 2 +
          (Real.sqrt ((k : ℝ) + 1) * stiefelRotGrad (fkmSinModeAmbGrad k du l) p -
             Real.sqrt (k : ℝ) * (((l + 1 : ℕ) : ℝ) * fkmCosModeAmb k u l (fkmStiefelEmbed k p))) ^ 2) +
         fkmC1 k * (∑ i : Fin (k + 2),
           ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
            (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2)) +
         fkmC2 k * (∑ i : Fin (k + 2),
           ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
            (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2))) := by
    have hmul_c1 : fkmC1 k * (Real.pi * ∑ l ∈ Finset.range N,
        ∑ i : Fin (k + 2),
          ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
           (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2)) =
        Real.pi * ∑ l ∈ Finset.range N,
          fkmC1 k * (∑ i : Fin (k + 2),
            ((stiefelD1 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD1 (fkmSinModeAmbGrad k du l) p i) ^ 2)) := by
      rw [← mul_assoc, mul_comm (fkmC1 k) Real.pi, mul_assoc, Finset.mul_sum]
    have hmul_c2 : fkmC2 k * (Real.pi * ∑ l ∈ Finset.range N,
        ∑ i : Fin (k + 2),
          ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
           (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2)) =
        Real.pi * ∑ l ∈ Finset.range N,
          fkmC2 k * (∑ i : Fin (k + 2),
            ((stiefelD2 (fkmCosModeAmbGrad k du l) p i) ^ 2 +
             (stiefelD2 (fkmSinModeAmbGrad k du l) p i) ^ 2)) := by
      rw [← mul_assoc, mul_comm (fkmC2 k) Real.pi, mul_assoc, Finset.mul_sum]
    rw [hmul_c1, hmul_c2, ← mul_add, ← mul_add, ← mul_add,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  linarith [hcomb_sum]

/-- Helper: `SurfaceIntegralFunctional.eval` distributes over any `Finset.sum`. -/
lemma SurfaceIntegralFunctional.eval_finset_sum {Sigma ι : Type*} [TopologicalSpace Sigma]
    [CompactSpace Sigma]
    (I : SurfaceIntegralFunctional Sigma) (s : Finset ι)
    (g : ι → Sigma → ℝ) (hg : ∀ i : ι, Continuous (g i)) :
    I.eval (fun p => ∑ i ∈ s, g i p) (continuous_finsetSum s (fun i _ => hg i)) =
      ∑ i ∈ s, I.eval (g i) (hg i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [I.eval_congr _ (pcont_const 0) (fun _ => Finset.sum_empty), I.map_zero, Finset.sum_empty]
  | @insert a s ha ih =>
      have hca := hg a
      have hcs := continuous_finsetSum s (fun i _ => hg i)
      rw [I.eval_congr _ (pcont_add hca hcs) (fun _ => Finset.sum_insert ha),
        I.map_add _ _ hca hcs, ih, Finset.sum_insert ha]

/-- **Master Mode-by-Mode Reduction Theorem on `M_{1,k}^{2k+2}` (`∀ k ≥ 1`)**:
To prove `Λ * ∫_{M_{1,k}} u² dσ ≤ ∫_{M_{1,k}} |∇^{M_{1,k}} u|² dσ` for a `C¹` trial function `u`
on `regularOpenSet (quarticFKMPhi k)`, it suffices to prove:
- `Λ * ∫_{V_2} A_0² ≤ ∫_{V_2} E_0(A_0)` on the `m = 0` mode `A_0 = fkmMeanModeAmb k u`, and
- `Λ * ∫_{V_2} (A_l² + B_l²) ≤ ∫_{V_2} E_{l+1}(A_l, B_l)` for every `l : ℕ` (`m = l + 1`). -/
theorem quarticFKM1k_rayleigh_lower_of_modes {k : ℕ} (hk : 1 ≤ k) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {u : (Fin (2 * k + 4) → ℝ) → ℝ}
    {du : (Fin (2 * k + 4) → ℝ) → Fin (2 * k + 4) → ℝ}
    (huCont : ContinuousOn u (regularOpenSet (quarticFKMPhi k)))
    (hdu : HasContPartialsOn (regularOpenSet (quarticFKMPhi k)) u du)
    (hMode0 :
      Λ * (stiefelV2Integral k).eval
        (fun p => (fkmMeanModeAmb k u (fkmStiefelEmbed k p)) ^ 2)
        (pcont_sq (((fkmMeanModeAmb_hasContPartialsOn k huCont hdu).continuousOn_of_isOpen
          (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
          (fkmStiefelEmbed_mem_fkmParamOpenSet hk))) ≤
      (stiefelV2Integral k).eval (fkmModeZeroDensity k (fkmMeanModeAmbGrad k du))
        (continuous_fkmModeZeroDensity (fkmStiefelEmbed_mem_fkmParamOpenSet hk)
          (fkmMeanModeAmb_hasContPartialsOn k huCont hdu)))
    (hModePos : ∀ l : ℕ,
      Λ * (stiefelV2Integral k).eval
        (fun p => (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
          (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2)
        (pcont_add
          (pcont_sq (((fkmCosModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
            (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
            (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))
          (pcont_sq (((fkmSinModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
            (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
            (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))) ≤
      (stiefelV2Integral k).eval
        (fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
          (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
          (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l))
        (continuous_fkmModePosDensity _ (isOpen_fkmParamOpenSet k)
          (fkmStiefelEmbed_mem_fkmParamOpenSet hk)
          (fkmCosModeAmb_hasContPartialsOn k huCont hdu l)
          (fkmSinModeAmb_hasContPartialsOn k huCont hdu l))) :
    let S := quarticFKM1k k hk
    Λ * (minimalSurfaceRiemannianIntegral S).eval (fun x : S.carrier => (u x.1) ^ 2)
        (pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)) ≤
    (minimalSurfaceRiemannianIntegral S).eval
      (fun x : S.carrier =>
        vecNormSq (fun a => ∑ b : Fin (2 * k + 4),
          tangentialProjectorEntry S.Phi x.1 a b * du x.1 b))
      (continuous_tangentialGradNormSq_on_carrier S hdu) := by
  intro S
  let IM := minimalSurfaceRiemannianIntegral S
  let IV := stiefelV2Integral k
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := le_of_lt Real.two_pi_pos
  have hVM_pos : 0 < IM.eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
    minimalSurfaceRiemannianIntegral_vol_pos S
  have hVV_pos : 0 < IV.eval (fun _ => (1 : ℝ)) (pcont_const 1) :=
    stiefelV2Integral_vol_pos k
  let fSq : S.carrier → ℝ := fun x => (u x.1) ^ 2
  have hfSq_c : Continuous fSq := pcont_sq (continuous_on_carrier_of_regularOpenSet S huCont)
  let fGrad : S.carrier → ℝ := fun x =>
    vecNormSq (fun a => ∑ b : Fin (2 * k + 4), tangentialProjectorEntry S.Phi x.1 a b * du x.1 b)
  have hfGrad_c : Continuous fGrad := continuous_tangentialGradNormSq_on_carrier S hdu
  -- Convert both `IM.eval` integrals to `IV.eval (cInt 0 (2π) ...)` via `quarticFKM1k_integral_eq_stiefel`:
  have hprop_sq := quarticFKM1k_integral_eq_stiefel hk fSq hfSq_c
  have hprop_grad := quarticFKM1k_integral_eq_stiefel hk fGrad hfGrad_c
  let U : ℝ × StiefelV2 k → ℝ := fun q => u (quarticFKMParam k q)
  have hU_c : Continuous U :=
    (continuous_on_carrier_of_regularOpenSet S huCont).comp (continuous_quarticFKMCarrierParam k hk)
  have hU_per : ∀ (φ : ℝ) (p : StiefelV2 k), U (φ + 2 * Real.pi, p) = U (φ, p) :=
    fun φ p => by dsimp [U]; rw [quarticFKMParam_periodic]
  let E_stiefel : ℝ := IV.eval
    (fun p => cInt 0 (2 * Real.pi) (fun φ => fGrad (quarticFKMCarrierParam k hk (φ, p))))
    (cInt_continuous_param h2pi
      (F := fun q : ℝ × StiefelV2 k => fGrad (quarticFKMCarrierParam k hk q))
      (hfGrad_c.comp (continuous_quarticFKMCarrierParam k hk)))
  -- Apply `parametric_fejer_mode_lower_bound` on `U` when `Λ > 0` (trivial when `Λ = 0`):
  have hStiefel_bound :
      Λ * IV.eval
        (fun p => cInt 0 (2 * Real.pi) (fun φ => fSq (quarticFKMCarrierParam k hk (φ, p))))
        (cInt_continuous_param h2pi
          (F := fun q : ℝ × StiefelV2 k => fSq (quarticFKMCarrierParam k hk q))
          (hfSq_c.comp (continuous_quarticFKMCarrierParam k hk))) ≤
      E_stiefel := by
    rcases eq_or_lt_of_le hΛ with rfl | hΛ_pos
    · rw [zero_mul]
      exact IV.nonneg_of_pointwise _ _ (fun p =>
        cInt_nonneg h2pi
          ((hfGrad_c.comp (continuous_quarticFKMCarrierParam k hk)).comp
            (continuous_id.prodMk continuous_const)).continuousOn
          (fun _ _ => vecNormSq_nonneg _))
    · have hcomm_U := IV.cInt_comm h2pi (pcont_sq hU_c)
      have hlhs_eq :
          IV.eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ => fSq (quarticFKMCarrierParam k hk (φ, p))))
            (cInt_continuous_param h2pi
              (F := fun q : ℝ × StiefelV2 k => fSq (quarticFKMCarrierParam k hk q))
              (hfSq_c.comp (continuous_quarticFKMCarrierParam k hk))) =
          cInt 0 (2 * Real.pi) (fun φ =>
            IV.eval (fun p => (U (φ, p)) ^ 2)
              (pcont_sq (hU_c.comp (continuous_const.prodMk continuous_id)))) := by
        refine (IV.eval_congr _ (cInt_continuous_param h2pi (pcont_sq hU_c))
          (fun _ => rfl)).trans (hcomm_U.trans ?_)
        exact cInt_congr h2pi (fun φ _ => IV.eval_congr _ _ (fun _ => rfl))
      rw [hlhs_eq, ← le_div_iff₀' hΛ_pos]
      refine parametric_fejer_mode_lower_bound IV hU_c hU_per (fun N => ?_)
      rw [le_div_iff₀' hΛ_pos]
      -- Multiply the cutoff-`N` sum by `Λ` and bound via `hMode0`, `hModePos`, and `fkm_pointwise_fourier_bessel_grad`:
      have hc0 := continuous_fkmModeZeroDensity (fkmStiefelEmbed_mem_fkmParamOpenSet hk)
        (fkmMeanModeAmb_hasContPartialsOn k huCont hdu)
      have hcl : ∀ l : ℕ, Continuous (fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
          (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
          (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l)) :=
        fun l => continuous_fkmModePosDensity _ (isOpen_fkmParamOpenSet k)
          (fkmStiefelEmbed_mem_fkmParamOpenSet hk)
          (fkmCosModeAmb_hasContPartialsOn k huCont hdu l)
          (fkmSinModeAmb_hasContPartialsOn k huCont hdu l)
      have h0_eq :
          IV.eval (fun p => (phiMeanMode U p) ^ 2) (pcont_sq (continuous_phiMeanMode hU_c)) =
          IV.eval (fun p => (fkmMeanModeAmb k u (fkmStiefelEmbed k p)) ^ 2)
            (pcont_sq (((fkmMeanModeAmb_hasContPartialsOn k huCont hdu).continuousOn_of_isOpen
              (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
              (fkmStiefelEmbed_mem_fkmParamOpenSet hk))) :=
        IV.eval_congr _ _ (fun p => by
          dsimp [U]; unfold phiMeanMode fkmMeanModeAmb; simp_rw [fkmParamAmbient_embed])
      have hl_eq : ∀ l : ℕ,
          IV.eval (fun p => (phiCosMode U l p) ^ 2 + (phiSinMode U l p) ^ 2)
            (pcont_add (pcont_sq (continuous_phiCosMode hU_c l))
              (pcont_sq (continuous_phiSinMode hU_c l))) =
          IV.eval (fun p => (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
              (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2)
            (pcont_add
              (pcont_sq (((fkmCosModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
                (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
                (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))
              (pcont_sq (((fkmSinModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
                (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
                (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))) :=
        fun l => IV.eval_congr _ _ (fun p => by
          dsimp [U]; unfold phiCosMode phiSinMode fkmCosModeAmb fkmSinModeAmb
          simp_rw [fkmParamAmbient_embed])
      rw [h0_eq, Finset.sum_congr rfl (fun l _ => hl_eq l)]
      have hsum_modes :
          Λ * (∑ l ∈ Finset.range N,
            IV.eval (fun p => (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
                (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2)
              (pcont_add
                (pcont_sq (((fkmCosModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
                  (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
                  (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))
                (pcont_sq (((fkmSinModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
                  (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
                  (fkmStiefelEmbed_mem_fkmParamOpenSet hk))))) ≤
          ∑ l ∈ Finset.range N,
            IV.eval (fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
              (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
              (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l)) (hcl l) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun l _ => hModePos l)
      have hc_sq0 : Continuous (fun p : StiefelV2 k => (fkmMeanModeAmb k u (fkmStiefelEmbed k p)) ^ 2) :=
        pcont_sq (((fkmMeanModeAmb_hasContPartialsOn k huCont hdu).continuousOn_of_isOpen
          (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
          (fkmStiefelEmbed_mem_fkmParamOpenSet hk))
      have hc_sql : ∀ l : ℕ, Continuous (fun p : StiefelV2 k =>
          (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
            (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2) :=
        fun l => pcont_add
          (pcont_sq (((fkmCosModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
            (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
            (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))
          (pcont_sq (((fkmSinModeAmb_hasContPartialsOn k huCont hdu l).continuousOn_of_isOpen
            (isOpen_fkmParamOpenSet k)).comp_continuous (continuous_fkmStiefelEmbed k)
            (fkmStiefelEmbed_mem_fkmParamOpenSet hk)))
      have hstep1 :
          Λ * (2 * Real.pi * IV.eval (fun p => (fkmMeanModeAmb k u (fkmStiefelEmbed k p)) ^ 2) hc_sq0 +
            Real.pi * ∑ l ∈ Finset.range N,
              IV.eval (fun p => (fkmCosModeAmb k u l (fkmStiefelEmbed k p)) ^ 2 +
                (fkmSinModeAmb k u l (fkmStiefelEmbed k p)) ^ 2) (hc_sql l)) ≤
          2 * Real.pi * IV.eval (fkmModeZeroDensity k (fkmMeanModeAmbGrad k du)) hc0 +
            Real.pi * ∑ l ∈ Finset.range N,
              IV.eval (fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
                (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
                (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l)) (hcl l) := by
        have hm0' := mul_le_mul_of_nonneg_left hMode0 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hms' := mul_le_mul_of_nonneg_left hsum_modes (le_of_lt Real.pi_pos)
        linarith
      refine le_trans hstep1 ?_
      -- Integrate `fkm_pointwise_fourier_bessel_grad` over `p : StiefelV2 k`:
      have hcsum := continuous_finsetSum (Finset.range N) (fun l _ => hcl l)
      have hsum_eval := IV.eval_finset_sum (Finset.range N)
        (fun l => fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
          (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
          (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l))
        hcl
      have hrw_sum :
          (∑ l ∈ Finset.range N,
            IV.eval (fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
              (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
              (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l)) (hcl l)) =
          IV.eval (fun p => ∑ l ∈ Finset.range N,
            fkmModePosDensity k ((l + 1 : ℕ) : ℝ)
              (fkmCosModeAmb k u l) (fkmSinModeAmb k u l)
              (fkmCosModeAmbGrad k du l) (fkmSinModeAmbGrad k du l) p) hcsum := by
        rw [hsum_eval]
      rw [hrw_sum,
        ← IV.map_const_mul (2 * Real.pi) _ hc0 (hcf := pcont_const_mul (2 * Real.pi) hc0),
        ← IV.map_const_mul Real.pi _ hcsum (hcf := pcont_const_mul Real.pi hcsum),
        ← IV.map_add _ _ (pcont_const_mul (2 * Real.pi) hc0) (pcont_const_mul Real.pi hcsum)
          (hab := pcont_add (pcont_const_mul (2 * Real.pi) hc0) (pcont_const_mul Real.pi hcsum))]
      exact IV.mono (pcont_add (pcont_const_mul _ hc0) (pcont_const_mul _ hcsum)) _
        (fun p => fkm_pointwise_fourier_bessel_grad hk huCont hdu p N)
  -- Cancel positive volume proportionality factors `(2π * VV) / VM > 0`:
  have hscale :
      (2 * Real.pi * IV.eval (fun _ => (1 : ℝ)) (pcont_const 1)) * (Λ * IM.eval fSq hfSq_c) ≤
      (2 * Real.pi * IV.eval (fun _ => (1 : ℝ)) (pcont_const 1)) * IM.eval fGrad hfGrad_c := by
    have h1 : (2 * Real.pi * IV.eval (fun _ => (1 : ℝ)) (pcont_const 1)) * (Λ * IM.eval fSq hfSq_c) =
        IM.eval (fun _ => (1 : ℝ)) (pcont_const 1) *
          (Λ * IV.eval
            (fun p => cInt 0 (2 * Real.pi) (fun φ => fSq (quarticFKMCarrierParam k hk (φ, p))))
            (cInt_continuous_param h2pi
              (F := fun q : ℝ × StiefelV2 k => fSq (quarticFKMCarrierParam k hk q))
              (hfSq_c.comp (continuous_quarticFKMCarrierParam k hk)))) := by
      linear_combination Λ * hprop_sq
    rw [h1, hprop_grad]
    exact mul_le_mul_of_nonneg_left hStiefel_bound (le_of_lt hVM_pos)
  exact le_of_mul_le_mul_left hscale (by positivity)

end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
