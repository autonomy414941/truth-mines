import TruthMines.UnconditionalPrimeGaps.BackgroundSimplexPeel

/-!
# Active-Background Peel (`canonCfg0..4`) and 1-Site Backward Correlation Operator

Peels the `m_sub3 + 3` background `.none` sites of `multiSitePairing` into `bgCorrW` and
inductively peels the `1..4` active probe sites (`canonCfg0..4`) for coordinate-symmetric
tagged Chebyshev profiles `symChebProfile` via the linear 1-site backward correlation operator
`oneSiteCorrStep`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set
open TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 4: Active-Background Peel (`canonCfg0..4`) and 1-Site Backward Correlation Operator -/

/-- Extended prefix tag vector `(1, Φ 0, ..., Φ (T_extra - 1))`. -/
def extPrefix {T_extra : ℕ} (Φ : Fin T_extra → ℝ) : Fin (T_extra + 1) → ℝ :=
  Fin.cases 1 Φ

lemma sum_extPrefix_zero {T_extra : ℕ} (M : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ) :
    (∑ u : Fin (T_extra + 1), ∑ v : Fin (T_extra + 1),
      extPrefix (fun _ => 0) u * extPrefix (fun _ => 0) v * M u v) = M 0 0 := by
  rw [Fin.sum_univ_succ]
  simp [extPrefix, Fin.sum_univ_succ]

/-- Scaled `H`-coefficient vector `(H_0, n⁻¹ H_1, ..., n⁻¹ H_{T_extra})`. -/
noncomputable def scaledHVec {T_extra : ℕ} (n S : ℕ) (γ : ℝ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) : Fin (T_extra + 1) → ℝ → ℝ :=
  Fin.cases (evalChebScaled S γ cH0)
    (fun a x => ((n : ℝ)⁻¹) * evalChebScaled S γ (cH a) x)

lemma continuous_scaledHVec {T_extra : ℕ} (n S : ℕ) (γ : ℝ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) (p : Fin (T_extra + 1)) :
    Continuous (scaledHVec n S γ cH0 cH p) := by
  refine Fin.cases (continuous_evalChebScaled S γ cH0)
    (fun a => continuous_const.mul (continuous_evalChebScaled S γ (cH a))) p

/-- Shifted `m`-coordinate symmetric profile after peeling active coordinates with product `GX`,
sum `X`, and tag sums `ΦX`. -/
noncomputable def shiftedSymProfile (m T_extra : ℕ) (γ : ℝ)
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (H : Fin (T_extra + 1) → ℝ → ℝ)
    (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (s : Fin m → ℝ) : ℝ :=
  open Classical in
  if s ∈ dilatedSimplex m (γ - X) then
    GX * (∏ j : Fin m, g (s j)) *
      (H 0 (X + ∑ j : Fin m, s j) +
        ∑ a : Fin T_extra, H a.succ (X + ∑ j : Fin m, s j) *
          (ΦX a + ∑ j : Fin m, φ a (s j)))
  else 0

lemma truncSimplex_symChebProfile_eq_shifted {n T_extra : ℕ} (S : ℕ) (α γ : ℝ)
    (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH0 : List ℤ) (cH : Fin T_extra → List ℤ) (s : Fin n → ℝ) :
    truncSimplex n γ (symChebProfile n T_extra S α γ cg cphis cH0 cH) s =
      shiftedSymProfile n T_extra γ (evalChebScaled S α cg)
        (fun a => evalChebScaled S α (cphis a))
        (scaledHVec n S γ cH0 cH) 1 0 (fun _ => 0) s := by
  classical
  unfold truncSimplex shiftedSymProfile symChebProfile scaledHVec
  rw [sub_zero]
  by_cases hs : s ∈ dilatedSimplex n γ
  · rw [ite_eq_left hs, ite_eq_left hs, one_mul, zero_add]
    simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
    congr 1; congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · rw [ite_eq_right hs, ite_eq_right hs]

lemma shiftedSymProfile_cons {m T_extra : ℕ} (γ : ℝ)
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (H : Fin (T_extra + 1) → ℝ → ℝ)
    (GX X : ℝ) (ΦX : Fin T_extra → ℝ)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (s' : Fin m → ℝ) :
    shiftedSymProfile (m + 1) T_extra γ g φ H GX X ΦX (Fin.cons x₀ s') =
      shiftedSymProfile m T_extra γ g φ H (GX * g x₀) (X + x₀) (fun a => ΦX a + φ a x₀) s' := by
  classical
  set s : Fin (m + 1) → ℝ := Fin.cons (α := fun _ => ℝ) x₀ s' with hs_def
  unfold shiftedSymProfile
  have hsc : (∑ i : Fin (m + 1), s i) = x₀ + ∑ j : Fin m, s' j := by
    rw [hs_def]; exact Fin.sum_cons x₀ s'
  have hmem : s ∈ dilatedSimplex (m + 1) (γ - X) ↔
      s' ∈ dilatedSimplex m (γ - (X + x₀)) := by
    change ((∀ i : Fin (m + 1), 0 ≤ s i) ∧ ∑ i : Fin (m + 1), s i ≤ γ - X) ↔
      ((∀ j : Fin m, 0 ≤ s' j) ∧ ∑ j : Fin m, s' j ≤ γ - (X + x₀))
    rw [hsc]
    constructor
    · rintro ⟨hnn, hsum⟩; exact ⟨fun j => by simpa [hs_def] using hnn j.succ, by linarith⟩
    · rintro ⟨hnn, hsum⟩
      refine ⟨fun i => ?_, by linarith⟩
      rw [hs_def]; exact Fin.cases hx₀ (fun j => hnn j) i
  by_cases hs' : s' ∈ dilatedSimplex m (γ - (X + x₀))
  · rw [ite_eq_left (hmem.mpr hs'), ite_eq_left hs']
    have hp : (∏ j : Fin (m + 1), g (s j)) = g x₀ * ∏ i : Fin m, g (s' i) := by
      rw [hs_def, Fin.prod_univ_succ]; rfl
    have hph : ∀ a : Fin T_extra,
        (∑ j : Fin (m + 1), φ a (s j)) = φ a x₀ + ∑ i : Fin m, φ a (s' i) := by
      intro a; rw [hs_def, Fin.sum_univ_succ]; rfl
    rw [hp, hsc]; simp_rw [hph]
    have h1 : GX * (g x₀ * ∏ i : Fin m, g (s' i)) = (GX * g x₀) * ∏ i : Fin m, g (s' i) := by ring
    have h2 : X + (x₀ + ∑ i : Fin m, s' i) = X + x₀ + ∑ i : Fin m, s' i := by ring
    have h3 : ∀ a : Fin T_extra,
        ΦX a + (φ a x₀ + ∑ i : Fin m, φ a (s' i)) = ΦX a + φ a x₀ + ∑ i : Fin m, φ a (s' i) :=
      fun _ => by ring
    rw [h1, h2]; simp_rw [h3]
  · have hns : s ∉ dilatedSimplex (m + 1) (γ - X) := fun h => hs' (hmem.mp h)
    rw [ite_eq_right hns, ite_eq_right hs']

/-- Pure algebraic rearrangement grouping `(h₁₀ + ∑_a ΦX_a h₁_{a+1}) (h₂₀ + ∑_b ΦY_b h₂_{b+1})`
against an arbitrary matrix `R : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ`. -/
private lemma opaque_bgCorr_algebra {T_extra : ℕ}
    (R : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ)
    (h₁ h₂ : Fin (T_extra + 1) → ℝ)
    (ΦX ΦY : Fin T_extra → ℝ) :
    (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
      R p q *
        (Fin.cases (h₁ 0 + ∑ a : Fin T_extra, ΦX a * h₁ a.succ) (fun a => h₁ a.succ) p) *
        (Fin.cases (h₂ 0 + ∑ b : Fin T_extra, ΦY b * h₂ b.succ) (fun b => h₂ b.succ) q)) =
      ∑ amk : Fin (T_extra + 1), ∑ bmk : Fin (T_extra + 1),
        extPrefix ΦX amk * extPrefix ΦY bmk *
          (Fin.cases
            (Fin.cases
              (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1), R p q * h₁ p * h₂ q)
              (fun b => ∑ p : Fin (T_extra + 1), R p 0 * h₁ p * h₂ b.succ) bmk)
            (fun a => Fin.cases
              (∑ q : Fin (T_extra + 1), R 0 q * h₁ a.succ * h₂ q)
              (fun b => R 0 0 * h₁ a.succ * h₂ b.succ) bmk) amk) := by
  simp only [Fin.sum_univ_succ, extPrefix, Fin.cases_zero, Fin.cases_succ,
    one_mul, mul_one, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  have ha1 : (∑ a : Fin T_extra, R 0 0 * (ΦX a * h₁ a.succ) * h₂ 0) =
      ∑ a : Fin T_extra, ΦX a * (R 0 0 * h₁ a.succ * h₂ 0) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have hb1 : (∑ b : Fin T_extra, R 0 0 * h₁ 0 * (ΦY b * h₂ b.succ)) =
      ∑ b : Fin T_extra, ΦY b * (R 0 0 * h₁ 0 * h₂ b.succ) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have hab00 : (∑ b : Fin T_extra, ∑ a : Fin T_extra, R 0 0 * (ΦX a * h₁ a.succ) * (ΦY b * h₂ b.succ)) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * (ΦY b * (R 0 0 * h₁ a.succ * h₂ b.succ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hab00_r : (∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * ΦY b * (R 0 0 * h₁ a.succ * h₂ b.succ)) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * (ΦY b * (R 0 0 * h₁ a.succ * h₂ b.succ)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hba : (∑ b : Fin T_extra, ∑ a : Fin T_extra, R 0 b.succ * (ΦX a * h₁ a.succ) * h₂ b.succ) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * (R 0 b.succ * h₁ a.succ * h₂ b.succ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have hab : (∑ a : Fin T_extra, ∑ b : Fin T_extra, R a.succ 0 * h₁ a.succ * (ΦY b * h₂ b.succ)) =
      ∑ b : Fin T_extra, ∑ a : Fin T_extra, ΦY b * (R a.succ 0 * h₁ a.succ * h₂ b.succ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [ha1, hb1, hab00, hab00_r, hba, hab]
  ring

/-- Integrand of the `(m_sub3 + 3)`-site background correlation kernel `bgCorrW`. -/
noncomputable def bgCorrIntegrand {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ) (m_sub3 : ℕ)
    (H₁ H₂ : Fin (T_extra + 1) → ℝ → ℝ)
    (amk bmk : Fin (T_extra + 1)) (X Y τ : ℝ) : ℝ :=
  Fin.cases
    (Fin.cases
      (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ * H₁ p (X + τ) * H₂ q (Y + τ))
      (fun b =>
        ∑ p : Fin (T_extra + 1),
          bgDensity g φ m_sub3 p 0 τ * H₁ p (X + τ) * H₂ b.succ (Y + τ))
      bmk)
    (fun a =>
      Fin.cases
        (∑ q : Fin (T_extra + 1),
          bgDensity g φ m_sub3 0 q τ * H₁ a.succ (X + τ) * H₂ q (Y + τ))
        (fun b =>
          bgDensity g φ m_sub3 0 0 τ * H₁ a.succ (X + τ) * H₂ b.succ (Y + τ))
        bmk)
    amk

/-- 2D background correlation kernel `W_m(X, Y)` on `m = m_sub3 + 3` `.none` sites. -/
noncomputable def bgCorrW {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ) (m_sub3 : ℕ)
    (Y₁ : ℝ) (H₁ : Fin (T_extra + 1) → ℝ → ℝ)
    (Y₂ : ℝ) (H₂ : Fin (T_extra + 1) → ℝ → ℝ)
    (amk bmk : Fin (T_extra + 1)) (X Y : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..(max 0 (min (Y₁ - X) (Y₂ - Y))),
    bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk X Y τ

lemma continuous_bgCorrIntegrand {T_extra : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ)
    {H₁ H₂ : Fin (T_extra + 1) → ℝ → ℝ}
    (hH₁ : ∀ p, Continuous (H₁ p)) (hH₂ : ∀ q, Continuous (H₂ q))
    (amk bmk : Fin (T_extra + 1)) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk q.1.1 q.1.2 q.2) := by
  have hX : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2) :=
    (continuous_fst.comp continuous_fst).add continuous_snd
  have hY : Continuous (fun q : (ℝ × ℝ) × ℝ => q.1.2 + q.2) :=
    (continuous_snd.comp continuous_fst).add continuous_snd
  unfold bgCorrIntegrand
  refine Fin.cases ?_ (fun a => ?_) amk
  · refine Fin.cases ?_ (fun b => ?_) bmk
    · simp only [Fin.cases_zero]
      refine continuous_finsetSum Finset.univ (fun p _ =>
        continuous_finsetSum Finset.univ (fun r _ => ?_))
      exact (((continuous_bgDensity hg hφ m_sub3 p r).comp continuous_snd).mul
        ((hH₁ p).comp hX)).mul ((hH₂ r).comp hY)
    · simp only [Fin.cases_zero, Fin.cases_succ]
      refine continuous_finsetSum Finset.univ (fun p _ => ?_)
      exact (((continuous_bgDensity hg hφ m_sub3 p 0).comp continuous_snd).mul
        ((hH₁ p).comp hX)).mul ((hH₂ b.succ).comp hY)
  · refine Fin.cases ?_ (fun b => ?_) bmk
    · simp only [Fin.cases_zero, Fin.cases_succ]
      refine continuous_finsetSum Finset.univ (fun r _ => ?_)
      exact (((continuous_bgDensity hg hφ m_sub3 0 r).comp continuous_snd).mul
        ((hH₁ a.succ).comp hX)).mul ((hH₂ r).comp hY)
    · simp only [Fin.cases_succ]
      exact (((continuous_bgDensity hg hφ m_sub3 0 0).comp continuous_snd).mul
        ((hH₁ a.succ).comp hX)).mul ((hH₂ b.succ).comp hY)

lemma continuous_bgCorrW {T_extra : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ) (Y₁ : ℝ)
    {H₁ : Fin (T_extra + 1) → ℝ → ℝ} (hH₁ : ∀ p, Continuous (H₁ p))
    (Y₂ : ℝ)
    {H₂ : Fin (T_extra + 1) → ℝ → ℝ} (hH₂ : ∀ q, Continuous (H₂ q))
    (amk bmk : Fin (T_extra + 1)) :
    Continuous (Function.uncurry (bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂ amk bmk)) := by
  have hL : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (min (Y₁ - p.1) (Y₂ - p.2))) :=
    continuous_const.max
      ((continuous_const.sub continuous_fst).min (continuous_const.sub continuous_snd))
  exact continuous_parametric_intervalIntegral_varUpper
    (continuous_bgCorrIntegrand hg hφ m_sub3 hH₁ hH₂ amk bmk) hL

/-- Base `.none`-only pairing collapse on `m_sub3 + 3` coordinates for `shiftedSymProfile`. -/
theorem peel_base_none {T_extra : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ)
    (Y₁ : ℝ) {H₁ : Fin (T_extra + 1) → ℝ → ℝ} (hH₁ : ∀ p, Continuous (H₁ p))
    (Y₂ : ℝ) {H₂ : Fin (T_extra + 1) → ℝ → ℝ} (hH₂ : ∀ q, Continuous (H₂ q))
    (GX X : ℝ) (ΦX : Fin T_extra → ℝ)
    (GY Y : ℝ) (ΦY : Fin T_extra → ℝ) :
    multiSitePairing (m_sub3 + 3) (canonCfg0 (m_sub3 + 3))
      (fun s₁ s₂ =>
        shiftedSymProfile (m_sub3 + 3) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
          shiftedSymProfile (m_sub3 + 3) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
    GX * GY *
      ∑ amk : Fin (T_extra + 1), ∑ bmk : Fin (T_extra + 1),
        extPrefix ΦX amk * extPrefix ΦY bmk *
          bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂ amk bmk X Y := by
  classical
  let m : ℕ := m_sub3 + 3
  let T : ℝ := min (Y₁ - X) (Y₂ - Y)
  let A : Fin (T_extra + 1) → ℝ → ℝ :=
    Fin.cases
      (fun τ => H₁ 0 (X + τ) + ∑ a : Fin T_extra, ΦX a * H₁ a.succ (X + τ))
      (fun a τ => H₁ a.succ (X + τ))
  let B : Fin (T_extra + 1) → ℝ → ℝ :=
    Fin.cases
      (fun τ => H₂ 0 (Y + τ) + ∑ b : Fin T_extra, ΦY b * H₂ b.succ (Y + τ))
      (fun b τ => H₂ b.succ (Y + τ))
  have hA : ∀ p, Continuous (A p) := by
    intro p; refine Fin.cases ?_ (fun a => (hH₁ a.succ).comp (continuous_const.add continuous_id)) p
    exact ((hH₁ 0).comp (continuous_const.add continuous_id)).add
      (continuous_finsetSum Finset.univ (fun a _ =>
        continuous_const.mul ((hH₁ a.succ).comp (continuous_const.add continuous_id))))
  have hB : ∀ q, Continuous (B q) := by
    intro q; refine Fin.cases ?_ (fun b => (hH₂ b.succ).comp (continuous_const.add continuous_id)) q
    exact ((hH₂ 0).comp (continuous_const.add continuous_id)).add
      (continuous_finsetSum Finset.univ (fun b _ =>
        continuous_const.mul ((hH₂ b.succ).comp (continuous_const.add continuous_id))))
  let core : (Fin m → ℝ) → ℝ := fun s =>
    GX * GY * ((∏ j : Fin m, (g (s j)) ^ 2) *
      (A 0 (∑ j, s j) + ∑ a, A a.succ (∑ j, s j) * ∑ j, φ a (s j)) *
      (B 0 (∑ j, s j) + ∑ b, B b.succ (∑ j, s j) * ∑ j, φ b (s j)))
  have hcore_cont : Continuous core := by
    have hsum_c : Continuous (fun s : Fin m → ℝ => ∑ j : Fin m, s j) :=
      continuous_finsetSum Finset.univ (fun j _ => continuous_apply j)
    refine continuous_const.mul ?_
    refine ((continuous_finsetProd Finset.univ (fun j _ => (hg.comp (continuous_apply j)).pow 2)).mul ?_).mul ?_
    · exact ((hA 0).comp hsum_c).add (continuous_finsetSum Finset.univ (fun a _ =>
        ((hA a.succ).comp hsum_c).mul (continuous_finsetSum Finset.univ (fun j _ => (hφ a).comp (continuous_apply j)))))
    · exact ((hB 0).comp hsum_c).add (continuous_finsetSum Finset.univ (fun b _ =>
        ((hB b.succ).comp hsum_c).mul (continuous_finsetSum Finset.univ (fun j _ => (hφ b).comp (continuous_apply j)))))
  have hmem_inter : ∀ s : Fin m → ℝ,
      (s ∈ dilatedSimplex m (Y₁ - X) ∧ s ∈ dilatedSimplex m (Y₂ - Y)) ↔
        s ∈ dilatedSimplex m T := by
    intro s
    change (((∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ Y₁ - X) ∧ ((∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ Y₂ - Y)) ↔
      ((∀ i, 0 ≤ s i) ∧ ∑ i, s i ≤ min (Y₁ - X) (Y₂ - Y))
    rw [le_min_iff]; tauto
  have hdiag : (fun s : Fin m → ℝ =>
      shiftedSymProfile m T_extra Y₁ g φ H₁ GX X ΦX s *
        shiftedSymProfile m T_extra Y₂ g φ H₂ GY Y ΦY s) =
      (dilatedSimplex m T).indicator core := by
    ext s
    unfold shiftedSymProfile
    by_cases hs : s ∈ dilatedSimplex m T
    · rcases (hmem_inter s).mpr hs with ⟨hs1, hs2⟩
      rw [Set.indicator_of_mem hs, ite_eq_left hs1, ite_eq_left hs2]
      dsimp only [core, A, B, Fin.cases_zero, Fin.cases_succ]
      have hp2 : (∏ j : Fin m, g (s j)) * (∏ j : Fin m, g (s j)) = ∏ j : Fin m, (g (s j)) ^ 2 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun _ _ => (sq _).symm)
      have hlin1 : H₁ 0 (X + ∑ j, s j) +
          ∑ a, H₁ a.succ (X + ∑ j, s j) * (ΦX a + ∑ j, φ a (s j)) =
          (H₁ 0 (X + ∑ j, s j) + ∑ a, ΦX a * H₁ a.succ (X + ∑ j, s j)) +
            ∑ a, H₁ a.succ (X + ∑ j, s j) * ∑ j, φ a (s j) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hc : (∑ a : Fin T_extra, H₁ a.succ (X + ∑ j, s j) * ΦX a) =
            ∑ a : Fin T_extra, ΦX a * H₁ a.succ (X + ∑ j, s j) :=
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [hc]; ring
      have hlin2 : H₂ 0 (Y + ∑ j, s j) +
          ∑ b, H₂ b.succ (Y + ∑ j, s j) * (ΦY b + ∑ j, φ b (s j)) =
          (H₂ 0 (Y + ∑ j, s j) + ∑ b, ΦY b * H₂ b.succ (Y + ∑ j, s j)) +
            ∑ b, H₂ b.succ (Y + ∑ j, s j) * ∑ j, φ b (s j) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hc : (∑ b : Fin T_extra, H₂ b.succ (Y + ∑ j, s j) * ΦY b) =
            ∑ b : Fin T_extra, ΦY b * H₂ b.succ (Y + ∑ j, s j) :=
          Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [hc]; ring
      rw [hlin1, hlin2, ← hp2]
      ring
    · rw [Set.indicator_of_notMem hs]
      by_cases hs1 : s ∈ dilatedSimplex m (Y₁ - X)
      · have hs2 : s ∉ dilatedSimplex m (Y₂ - Y) := fun h2 => hs ((hmem_inter s).mp ⟨hs1, h2⟩)
        rw [ite_eq_right hs2, mul_zero]
      · rw [ite_eq_right hs1, zero_mul]
  have hInd_int : Integrable ((dilatedSimplex m T).indicator core) volume := by
    by_cases hT : 0 ≤ T
    · exact (hcore_cont.continuousOn.integrableOn_compact
        (isCompact_dilatedSimplex m hT)).integrable_indicator (measurableSet_dilatedSimplex m T)
    · push Not at hT
      rw [dilatedSimplex_eq_empty_of_neg hT, Set.indicator_empty]
      exact integrable_zero _ _ _
  have hsupp : ∀ s : Fin m → ℝ, ¬ (∀ i : Fin m, 0 ≤ s i) →
      shiftedSymProfile m T_extra Y₁ g φ H₁ GX X ΦX s *
        shiftedSymProfile m T_extra Y₂ g φ H₂ GY Y ΦY s = 0 := by
    intro s hnot
    have hns : s ∉ dilatedSimplex m T := fun h => hnot h.1
    have hv := congrFun hdiag s
    rw [hv, Set.indicator_of_notMem hns]
  have hint_diag : Integrable
      (fun s : Fin m → ℝ =>
        shiftedSymProfile m T_extra Y₁ g φ H₁ GX X ΦX s *
          shiftedSymProfile m T_extra Y₂ g φ H₂ GY Y ΦY s) volume := by
    rwa [hdiag]
  unfold canonCfg0
  rw [multiSitePairing_all_none_eq_integral m _ hint_diag hsupp, hdiag,
    MeasureTheory.integral_indicator (measurableSet_dilatedSimplex m T)]
  dsimp only [core]
  rw [MeasureTheory.integral_const_mul,
    setIntegral_dilatedSimplex_taggedBilinear hg hφ m_sub3 hA hB T]
  congr 1
  have hpt : ∀ τ : ℝ,
      (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        bgDensity g φ m_sub3 p q τ * A p τ * B q τ) =
      ∑ amk : Fin (T_extra + 1), ∑ bmk : Fin (T_extra + 1),
        extPrefix ΦX amk * extPrefix ΦY bmk *
          bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk X Y τ := by
    intro τ
    have hA_eq : ∀ p, A p τ =
        Fin.cases (H₁ 0 (X + τ) + ∑ a : Fin T_extra, ΦX a * H₁ a.succ (X + τ))
          (fun a => H₁ a.succ (X + τ)) p := by
      intro p; refine Fin.cases rfl (fun _ => rfl) p
    have hB_eq : ∀ q, B q τ =
        Fin.cases (H₂ 0 (Y + τ) + ∑ b : Fin T_extra, ΦY b * H₂ b.succ (Y + τ))
          (fun b => H₂ b.succ (Y + τ)) q := by
      intro q; refine Fin.cases rfl (fun _ => rfl) q
    simp_rw [hA_eq, hB_eq]
    unfold bgCorrIntegrand
    exact opaque_bgCorr_algebra
      (fun p q => bgDensity g φ m_sub3 p q τ)
      (fun p => H₁ p (X + τ)) (fun q => H₂ q (Y + τ)) ΦX ΦY
  simp_rw [hpt]
  have hc_tau : ∀ (amk bmk : Fin (T_extra + 1)),
      Continuous (fun τ : ℝ => bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk X Y τ) := by
    intro amk bmk
    have hX_c : Continuous (fun τ : ℝ => X + τ) := continuous_const.add continuous_id
    have hY_c : Continuous (fun τ : ℝ => Y + τ) := continuous_const.add continuous_id
    unfold bgCorrIntegrand
    refine Fin.cases ?_ (fun a => ?_) amk
    · refine Fin.cases ?_ (fun b => ?_) bmk
      · simp only [Fin.cases_zero]
        exact continuous_finsetSum Finset.univ (fun p _ =>
          continuous_finsetSum Finset.univ (fun r _ =>
            ((continuous_bgDensity hg hφ m_sub3 p r).mul ((hH₁ p).comp hX_c)).mul ((hH₂ r).comp hY_c)))
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact continuous_finsetSum Finset.univ (fun p _ =>
          ((continuous_bgDensity hg hφ m_sub3 p 0).mul ((hH₁ p).comp hX_c)).mul ((hH₂ b.succ).comp hY_c))
    · refine Fin.cases ?_ (fun b => ?_) bmk
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact continuous_finsetSum Finset.univ (fun r _ =>
          ((continuous_bgDensity hg hφ m_sub3 0 r).mul ((hH₁ a.succ).comp hX_c)).mul ((hH₂ r).comp hY_c))
      · simp only [Fin.cases_succ]
        exact ((continuous_bgDensity hg hφ m_sub3 0 0).mul ((hH₁ a.succ).comp hX_c)).mul ((hH₂ b.succ).comp hY_c)
  have hint_term : ∀ (amk bmk : Fin (T_extra + 1)),
      IntervalIntegrable
        (fun τ => extPrefix ΦX amk * extPrefix ΦY bmk *
          bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk X Y τ)
        volume 0 (max 0 T) :=
    fun amk bmk => (continuous_const.mul (hc_tau amk bmk)).intervalIntegrable 0 (max 0 T)
  have hint_row : ∀ amk : Fin (T_extra + 1),
      IntervalIntegrable
        (fun τ => ∑ bmk : Fin (T_extra + 1),
          extPrefix ΦX amk * extPrefix ΦY bmk *
            bgCorrIntegrand g φ m_sub3 H₁ H₂ amk bmk X Y τ)
        volume 0 (max 0 T) :=
    fun amk => (continuous_finsetSum Finset.univ (fun bmk _ =>
      continuous_const.mul (hc_tau amk bmk))).intervalIntegrable 0 (max 0 T)
  rw [intervalIntegral.integral_finsetSum (fun amk _ => hint_row amk)]
  refine Finset.sum_congr rfl (fun amk _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun bmk _ => hint_term amk bmk)]
  refine Finset.sum_congr rfl (fun bmk _ => ?_)
  rw [intervalIntegral.integral_const_mul]
  rfl

/-- Single-step tagged integrand matrix `stepTagIntegrand g φ U u v X Y ξ η`. -/
def stepTagIntegrand {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ)
    (U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ)
    (u v : Fin (T_extra + 1)) (X Y ξ η : ℝ) : ℝ :=
  g ξ * g η *
    Fin.cases
      (Fin.cases
        (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
          extTagFn φ p ξ * extTagFn φ q η * U p q (X + ξ) (Y + η))
        (fun b =>
          ∑ p : Fin (T_extra + 1),
            extTagFn φ p ξ * U p b.succ (X + ξ) (Y + η))
        v)
      (fun a =>
        Fin.cases
          (∑ q : Fin (T_extra + 1),
            extTagFn φ q η * U a.succ q (X + ξ) (Y + η))
          (fun b =>
            U a.succ b.succ (X + ξ) (Y + η))
          v)
      u

/-- 1-site backward correlation operator `oneSiteCorrStep g φ ins U` clamped to `[0, ∞)^2`. -/
noncomputable def oneSiteCorrStep {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ) (ins : SiteInsertion)
    (U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ)
    (u v : Fin (T_extra + 1)) (X Y : ℝ) : ℝ :=
  open Classical in
  if 0 ≤ X ∧ 0 ≤ Y then
    siteInsertionApply ins (stepTagIntegrand g φ U u v X Y)
  else 0

lemma oneSiteCorrStep_of_nonneg {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ) (ins : SiteInsertion)
    (U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ)
    (u v : Fin (T_extra + 1)) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    oneSiteCorrStep g φ ins U u v X Y =
      siteInsertionApply ins (stepTagIntegrand g φ U u v X Y) := by
  unfold oneSiteCorrStep
  exact ite_eq_left ⟨hX, hY⟩

private lemma opaque_stepTag_algebra {T_extra : ℕ}
    (M : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ)
    (g_ξ g_η : ℝ) (φ_ξ φ_η ΦX ΦY : Fin T_extra → ℝ) :
    g_ξ * g_η *
      (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
        extPrefix (fun a => ΦX a + φ_ξ a) p * extPrefix (fun b => ΦY b + φ_η b) q * M p q) =
      ∑ u : Fin (T_extra + 1), ∑ v : Fin (T_extra + 1),
        extPrefix ΦX u * extPrefix ΦY v *
          (g_ξ * g_η *
            Fin.cases
              (Fin.cases
                (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
                  Fin.cases 1 φ_ξ p * Fin.cases 1 φ_η q * M p q)
                (fun b => ∑ p : Fin (T_extra + 1), Fin.cases 1 φ_ξ p * M p b.succ) v)
              (fun a => Fin.cases
                (∑ q : Fin (T_extra + 1), Fin.cases 1 φ_η q * M a.succ q)
                (fun b => M a.succ b.succ) v) u) := by
  simp only [Fin.sum_univ_succ, extPrefix, Fin.cases_zero, Fin.cases_succ,
    one_mul, mul_one, mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
  have h_comm :
      (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (ΦY b * (φ_ξ a * M a.succ b.succ))) =
      ∑ b : Fin T_extra, ∑ a : Fin T_extra, ΦY b * (g_ξ * g_η * (φ_ξ a * M a.succ b.succ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h1 : (∑ b : Fin T_extra, g_ξ * g_η * (ΦY b * M 0 b.succ)) =
      ∑ b : Fin T_extra, ΦY b * (g_ξ * g_η * M 0 b.succ) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have h2 : (∑ a : Fin T_extra, g_ξ * g_η * (ΦX a * M a.succ 0)) =
      ∑ a : Fin T_extra, ΦX a * (g_ξ * g_η * M a.succ 0) :=
    Finset.sum_congr rfl (fun _ _ => by ring)
  have h3 : (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (ΦX a * (φ_η b * M a.succ b.succ))) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * (g_ξ * g_η * (φ_η b * M a.succ b.succ)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h4 : (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (ΦX a * (ΦY b * M a.succ b.succ))) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * ΦY b * (g_ξ * g_η * M a.succ b.succ) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h_lhs_ba :
      (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (φ_ξ a * (ΦY b * M a.succ b.succ))) =
      ∑ b : Fin T_extra, ∑ a : Fin T_extra, ΦY b * (g_ξ * g_η * (φ_ξ a * M a.succ b.succ)) := by
    rw [← h_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h_lhs_xa :
      (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (ΦX a * ΦY b * M a.succ b.succ)) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * ΦY b * (g_ξ * g_η * M a.succ b.succ) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h_lhs_xph :
      (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (ΦX a * φ_η b * M a.succ b.succ)) =
      ∑ a : Fin T_extra, ∑ b : Fin T_extra, ΦX a * (g_ξ * g_η * (φ_η b * M a.succ b.succ)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  have h_lhs_yph :
      (∑ a : Fin T_extra, ∑ b : Fin T_extra, g_ξ * g_η * (φ_ξ a * ΦY b * M a.succ b.succ)) =
      ∑ b : Fin T_extra, ∑ a : Fin T_extra, ΦY b * (g_ξ * g_η * (φ_ξ a * M a.succ b.succ)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [h1, h2, h_lhs_xa, h_lhs_xph, h_lhs_yph]
  ring

/-- Nonnegative-orthant box-boundedness predicate on `ℝ × ℝ` for a single 2D kernel. -/
def IsOrthBoxBounded1 (B : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (B < x ∨ B < y) → F x y = 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ B → 0 ≤ y → y ≤ B → |F x y| ≤ M

/-- Nonnegative-orthant box-boundedness predicate for a `(T_extra + 1) × (T_extra + 1)` tag-matrix kernel. -/
def IsOrthBoxBounded {T_extra : ℕ} (B : ℝ)
    (U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ) : Prop :=
  ∀ u v : Fin (T_extra + 1), IsOrthBoxBounded1 B (U u v)

private noncomputable def boxClamp1 (B : ℝ) (F : ℝ → ℝ → ℝ) (x y : Fin 1 → ℝ) : ℝ :=
  open Classical in
  if (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B) then F (x 0) (y 0) else 0

private lemma isBoxBounded2_boxClamp1 {B : ℝ} {F : ℝ → ℝ → ℝ} (hF : IsOrthBoxBounded1 B F) :
    IsBoxBounded2 1 B (boxClamp1 B F) := by
  classical
  rcases hF with ⟨hFm, _, M, hM, hFbd⟩
  have hcond_m : MeasurableSet {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) |
      (0 ≤ p.1 0 ∧ p.1 0 ≤ B) ∧ (0 ≤ p.2 0 ∧ p.2 0 ≤ B)} :=
    ((measurableSet_Icc.preimage ((measurable_pi_apply 0).comp measurable_fst))).inter
      (measurableSet_Icc.preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hm : Measurable (Function.uncurry (boxClamp1 B F)) := by
    refine Measurable.ite hcond_m ?_ measurable_const
    let proj : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ × ℝ := fun p => (p.1 0, p.2 0)
    have hproj : Measurable proj :=
      ((measurable_pi_apply (0 : Fin 1)).comp measurable_fst).prodMk
        ((measurable_pi_apply (0 : Fin 1)).comp measurable_snd)
    exact hFm.comp hproj
  refine ⟨hm, ?_, M, hM, ?_⟩
  · intro x y hnot
    unfold boxClamp1
    have hn : ¬ ((0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)) := fun h =>
      hnot ⟨fun i => by rw [Subsingleton.elim i 0]; exact h.1,
            fun i => by rw [Subsingleton.elim i 0]; exact h.2⟩
    exact ite_eq_right hn
  · intro x y
    unfold boxClamp1
    by_cases h : (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)
    · rw [ite_eq_left h]; exact hFbd (x 0) (y 0) h.1.1 h.1.2 h.2.1 h.2.2
    · rw [ite_eq_right h, abs_zero]; exact hM

private lemma siteInsertionApply_eq_pairing_boxClamp1 (ins : SiteInsertion)
    {B : ℝ} {F : ℝ → ℝ → ℝ} (hF : IsOrthBoxBounded1 B F) :
    siteInsertionApply ins F = multiSitePairing 1 (fun _ => ins) (boxClamp1 B F) := by
  have h1 : siteInsertionApply ins F =
      multiSitePairing 1 (fun _ => ins) (fun x y : Fin 1 → ℝ => F (x 0) (y 0)) := by
    dsimp [multiSitePairing]
    rfl
  rw [h1]
  refine multiSitePairing_congr_orthant 1 (fun _ => ins) (fun x y hx hy => ?_)
  unfold boxClamp1
  by_cases h : (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)
  · exact (ite_eq_left h).symm
  · rw [ite_eq_right h]
    have hgt : B < x 0 ∨ B < y 0 := by
      by_contra hle; push Not at hle
      exact h ⟨⟨hx 0, hle.1⟩, ⟨hy 0, hle.2⟩⟩
    exact hF.2.1 (x 0) (y 0) (hx 0) (hy 0) hgt

lemma siteInsertionApply_add_orth {B : ℝ} (hB : 0 ≤ B) (ins : SiteInsertion)
    {F₁ F₂ : ℝ → ℝ → ℝ} (h1 : IsOrthBoxBounded1 B F₁) (h2 : IsOrthBoxBounded1 B F₂) :
    siteInsertionApply ins (fun x y => F₁ x y + F₂ x y) =
      siteInsertionApply ins F₁ + siteInsertionApply ins F₂ := by
  have h12 : IsOrthBoxBounded1 B (fun x y => F₁ x y + F₂ x y) := by
    rcases h1 with ⟨hm1, hs1, M1, hM1, hbd1⟩
    rcases h2 with ⟨hm2, hs2, M2, hM2, hbd2⟩
    refine ⟨hm1.add hm2, fun x y hx hy hgt => by dsimp only; rw [hs1 x y hx hy hgt, hs2 x y hx hy hgt, add_zero],
      M1 + M2, add_nonneg hM1 hM2, fun x y hx0 hxB hy0 hyB =>
        (abs_add_le _ _).trans (add_le_add (hbd1 x y hx0 hxB hy0 hyB) (hbd2 x y hx0 hxB hy0 hyB))⟩
  rw [siteInsertionApply_eq_pairing_boxClamp1 ins h12,
    siteInsertionApply_eq_pairing_boxClamp1 ins h1,
    siteInsertionApply_eq_pairing_boxClamp1 ins h2]
  have hcl : boxClamp1 B (fun x y => F₁ x y + F₂ x y) =
      fun x y => boxClamp1 B F₁ x y + boxClamp1 B F₂ x y := by
    ext x y; unfold boxClamp1
    by_cases h : (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  rw [hcl]
  exact multiSitePairing_add 1 (fun _ => ins) hB (isBoxBounded2_boxClamp1 h1) (isBoxBounded2_boxClamp1 h2)

lemma siteInsertionApply_finsetSum_orth {ι : Type*} (S : Finset ι)
    {B : ℝ} (hB : 0 ≤ B) (ins : SiteInsertion)
    {F : ι → ℝ → ℝ → ℝ} (hF : ∀ i ∈ S, IsOrthBoxBounded1 B (F i)) :
    siteInsertionApply ins (fun x y => ∑ i ∈ S, F i x y) =
      ∑ i ∈ S, siteInsertionApply ins (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : siteInsertionApply ins (fun _ _ => (0 : ℝ)) =
          multiSitePairing 1 (fun _ => ins) (fun _ _ => 0) := rfl
      rw [h0, multiSitePairing_zero_fn]
  | @insert a s ha ih =>
      have hFa : IsOrthBoxBounded1 B (F a) := hF a (Finset.mem_insert_self a s)
      have hFs_each : ∀ i ∈ s, IsOrthBoxBounded1 B (F i) :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hFs : IsOrthBoxBounded1 B (fun x y => ∑ i ∈ s, F i x y) := by
        have h_m : Measurable (Function.uncurry (fun x y => ∑ i ∈ s, F i x y)) :=
          Finset.measurable_sum s (fun i hi => (hFs_each i hi).1)
        have h_supp : ∀ x y, 0 ≤ x → 0 ≤ y → (B < x ∨ B < y) → (∑ i ∈ s, F i x y) = 0 :=
          fun x y hx hy hgt => Finset.sum_eq_zero (fun i hi => (hFs_each i hi).2.1 x y hx hy hgt)
        choose M_fn hM_nn hM_bd using fun i : {i // i ∈ s} => (hFs_each i.1 i.2).2.2
        refine ⟨h_m, h_supp, ∑ i : {i // i ∈ s}, M_fn i,
          Finset.sum_nonneg (fun i _ => hM_nn i), fun x y hx0 hxB hy0 hyB => ?_⟩
        dsimp only
        rw [← Finset.sum_attach s]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun i _ => hM_bd i x y hx0 hxB hy0 hyB))
      simp_rw [Finset.sum_insert ha]
      rw [siteInsertionApply_add_orth hB ins hFa hFs, ih hFs_each]

lemma isOrthBoxBounded_bgCorrW {T_extra : ℕ}
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (m_sub3 : ℕ) (Y₁ : ℝ)
    {H₁ : Fin (T_extra + 1) → ℝ → ℝ} (hH₁ : ∀ p, Continuous (H₁ p))
    (Y₂ : ℝ)
    {H₂ : Fin (T_extra + 1) → ℝ → ℝ} (hH₂ : ∀ q, Continuous (H₂ q)) :
    IsOrthBoxBounded (max 0 (max Y₁ Y₂)) (bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂) := by
  let B : ℝ := max 0 (max Y₁ Y₂)
  have hB0 : 0 ≤ B := le_max_left 0 _
  have hY1B : Y₁ ≤ B := (le_max_left Y₁ Y₂).trans (le_max_right 0 _)
  have hY2B : Y₂ ≤ B := (le_max_right Y₁ Y₂).trans (le_max_right 0 _)
  intro amk bmk
  have hcont := continuous_bgCorrW hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂ amk bmk
  refine ⟨hcont.measurable, ?_, ?_⟩
  · intro x y _ _ hgt
    unfold bgCorrW
    have hmax0 : max (0 : ℝ) (min (Y₁ - x) (Y₂ - y)) = 0 := by
      refine max_eq_left ?_
      rcases hgt with hBx | hBy
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    rw [hmax0, intervalIntegral.integral_same]
  · have hK : IsCompact (Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) B) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) B ×ˢ Icc (0 : ℝ) B).Nonempty :=
      ⟨(0, 0), ⟨le_rfl, hB0⟩, ⟨le_rfl, hB0⟩⟩
    rcases hK.exists_isMaxOn hne (hcont.abs.continuousOn) with ⟨p₀, _, hp₀⟩
    have hp₀' := isMaxOn_iff.mp hp₀
    refine ⟨|bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂ amk bmk p₀.1 p₀.2|, abs_nonneg _, ?_⟩
    intro x y hx0 hxB hy0 hyB
    exact hp₀' (x, y) ⟨⟨hx0, hxB⟩, ⟨hy0, hyB⟩⟩

lemma isOrthBoxBounded1_stepTagIntegrand {T_extra : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    {U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (hU : IsOrthBoxBounded B U)
    (u v : Fin (T_extra + 1)) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    IsOrthBoxBounded1 B (stepTagIntegrand g φ U u v X Y) := by
  have hg_K : ∃ Mg ≥ 0, ∀ x ∈ Icc 0 B, |g x| ≤ Mg := by
    rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB⟩ hg.abs.continuousOn with ⟨x₀, _, hx₀⟩
    exact ⟨|g x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  rcases hg_K with ⟨Mg, hMg0, hg_bd⟩
  have hex_φ : ∀ p : Fin (T_extra + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc 0 B, |extTagFn φ p x| ≤ M := by
    intro p
    have hc := continuous_extTagFn hφ p
    rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB⟩ hc.abs.continuousOn with ⟨x₀, _, hx₀⟩
    exact ⟨|extTagFn φ p x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  choose Mφ hMφ0 hφ_bd using hex_φ
  choose MU hMU0 hU_bd using fun pq : Fin (T_extra + 1) × Fin (T_extra + 1) =>
    (hU pq.1 pq.2).2.2
  have hU_val_bd : ∀ (p q : Fin (T_extra + 1)) {ξ η : ℝ},
      0 ≤ ξ → 0 ≤ η → |U p q (X + ξ) (Y + η)| ≤ MU (p, q) := by
    intro p q ξ η hξ0 hη0
    by_cases hle : X + ξ ≤ B ∧ Y + η ≤ B
    · exact hU_bd (p, q) (X + ξ) (Y + η) (by linarith) hle.1 (by linarith) hle.2
    · have hgt : B < X + ξ ∨ B < Y + η := by
        by_contra h; push Not at h; exact hle h
      rw [(hU p q).2.1 (X + ξ) (Y + η) (by linarith) (by linarith) hgt, abs_zero]
      exact hMU0 (p, q)
  have hU_m : ∀ p q, Measurable (fun w : ℝ × ℝ => U p q (X + w.1) (Y + w.2)) :=
    fun p q => (hU p q).1.comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.add measurable_snd))
  have hm_all : Measurable (Function.uncurry (stepTagIntegrand g φ U u v X Y)) := by
    have hg_m : Measurable (fun w : ℝ × ℝ => g w.1 * g w.2) :=
      (hg.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
    refine hg_m.mul ?_
    refine Fin.cases ?_ (fun a => ?_) u
    · refine Fin.cases ?_ (fun b => ?_) v
      · exact Finset.measurable_sum Finset.univ (fun p _ =>
          Finset.measurable_sum Finset.univ (fun q _ =>
            (((continuous_extTagFn hφ p).measurable.comp measurable_fst).mul
              ((continuous_extTagFn hφ q).measurable.comp measurable_snd)).mul (hU_m p q)))
      · exact Finset.measurable_sum Finset.univ (fun p _ =>
          ((continuous_extTagFn hφ p).measurable.comp measurable_fst).mul (hU_m p b.succ))
    · refine Fin.cases ?_ (fun b => hU_m a.succ b.succ) v
      exact Finset.measurable_sum Finset.univ (fun q _ =>
        ((continuous_extTagFn hφ q).measurable.comp measurable_snd).mul (hU_m a.succ q))
  have hsupp_all : ∀ ξ η : ℝ, 0 ≤ ξ → 0 ≤ η → (B < ξ ∨ B < η) →
      stepTagIntegrand g φ U u v X Y ξ η = 0 := by
    intro ξ η hξ0 hη0 hgt
    have hgt' : B < X + ξ ∨ B < Y + η := by
      rcases hgt with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hz : ∀ p q, U p q (X + ξ) (Y + η) = 0 :=
      fun p q => (hU p q).2.1 (X + ξ) (Y + η) (by linarith) (by linarith) hgt'
    unfold stepTagIntegrand
    refine Fin.cases ?_ (fun a => ?_) u
    · refine Fin.cases ?_ (fun b => ?_) v
      · simp [hz]
      · simp [hz]
    · refine Fin.cases ?_ (fun b => ?_) v
      · simp [hz]
      · simp [hz]
  let M_tot : ℝ := Mg * Mg *
    (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
      (Mφ p + 1) * (Mφ q + 1) * MU (p, q))
  have hM_tot_nn : 0 ≤ M_tot := by
    refine mul_nonneg (mul_nonneg hMg0 hMg0) (Finset.sum_nonneg (fun p _ =>
      Finset.sum_nonneg (fun q _ => mul_nonneg (mul_nonneg ?_ ?_) (hMU0 (p, q)))))
    · linarith [hMφ0 p]
    · linarith [hMφ0 q]
  refine ⟨hm_all, hsupp_all, M_tot, hM_tot_nn, ?_⟩
  intro ξ η hξ0 hξB hη0 hηB
  unfold stepTagIntegrand
  rw [abs_mul, abs_mul]
  have hg1 := hg_bd ξ ⟨hξ0, hξB⟩
  have hg2 := hg_bd η ⟨hη0, hηB⟩
  refine mul_le_mul (mul_le_mul hg1 hg2 (abs_nonneg _) hMg0) ?_ (abs_nonneg _) (mul_nonneg hMg0 hMg0)
  have hterm_le : ∀ p q : Fin (T_extra + 1),
      |extTagFn φ p ξ * extTagFn φ q η * U p q (X + ξ) (Y + η)| ≤
        (Mφ p + 1) * (Mφ q + 1) * MU (p, q) := by
    intro p q
    rw [abs_mul, abs_mul]
    have hp1 : |extTagFn φ p ξ| ≤ Mφ p + 1 := (hφ_bd p ξ ⟨hξ0, hξB⟩).trans (by linarith)
    have hq1 : |extTagFn φ q η| ≤ Mφ q + 1 := (hφ_bd q η ⟨hη0, hηB⟩).trans (by linarith)
    exact mul_le_mul (mul_le_mul hp1 hq1 (abs_nonneg _) (by linarith [hMφ0 p]))
      (hU_val_bd p q hξ0 hη0) (abs_nonneg _)
      (mul_nonneg (by linarith [hMφ0 p]) (by linarith [hMφ0 q]))
  refine Fin.cases ?_ (fun a => ?_) u
  · refine Fin.cases ?_ (fun b => ?_) v
    · simp only [Fin.cases_zero]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q _ => hterm_le p q))
    · simp only [Fin.cases_zero, Fin.cases_succ]
      have hstep : |∑ p : Fin (T_extra + 1), extTagFn φ p ξ * U p b.succ (X + ξ) (Y + η)| ≤
          ∑ p : Fin (T_extra + 1), (Mφ p + 1) * MU (p, b.succ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
        rw [abs_mul]
        exact mul_le_mul ((hφ_bd p ξ ⟨hξ0, hξB⟩).trans (by linarith))
          (hU_val_bd p b.succ hξ0 hη0) (abs_nonneg _) (by linarith [hMφ0 p])
      refine hstep.trans (Finset.sum_le_sum (fun p _ => ?_))
      have hle1 : (Mφ p + 1) * MU (p, b.succ) ≤ (Mφ p + 1) * (Mφ b.succ + 1) * MU (p, b.succ) := by
        have h1 : (Mφ p + 1) * 1 ≤ (Mφ p + 1) * (Mφ b.succ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hMφ0 b.succ]) (by linarith [hMφ0 p])
        simpa [mul_one] using mul_le_mul_of_nonneg_right h1 (hMU0 (p, b.succ))
      exact hle1.trans (Finset.single_le_sum
        (f := fun q => (Mφ p + 1) * (Mφ q + 1) * MU (p, q))
        (fun q _ => mul_nonneg (mul_nonneg (by linarith [hMφ0 p]) (by linarith [hMφ0 q])) (hMU0 (p, q)))
        (Finset.mem_univ b.succ))
  · refine Fin.cases ?_ (fun b => ?_) v
    · simp only [Fin.cases_zero, Fin.cases_succ]
      have hstep : |∑ q : Fin (T_extra + 1), extTagFn φ q η * U a.succ q (X + ξ) (Y + η)| ≤
          ∑ q : Fin (T_extra + 1), (Mφ q + 1) * MU (a.succ, q) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q _ => ?_))
        rw [abs_mul]
        exact mul_le_mul ((hφ_bd q η ⟨hη0, hηB⟩).trans (by linarith))
          (hU_val_bd a.succ q hξ0 hη0) (abs_nonneg _) (by linarith [hMφ0 q])
      have hstep2 : (∑ q : Fin (T_extra + 1), (Mφ q + 1) * MU (a.succ, q)) ≤
          ∑ q : Fin (T_extra + 1), (Mφ a.succ + 1) * (Mφ q + 1) * MU (a.succ, q) := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        have h1 : 1 * (Mφ q + 1) ≤ (Mφ a.succ + 1) * (Mφ q + 1) :=
          mul_le_mul_of_nonneg_right (by linarith [hMφ0 a.succ]) (by linarith [hMφ0 q])
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (hMU0 (a.succ, q))
      exact (hstep.trans hstep2).trans (Finset.single_le_sum
        (f := fun p => ∑ q : Fin (T_extra + 1), (Mφ p + 1) * (Mφ q + 1) * MU (p, q))
        (fun p _ => Finset.sum_nonneg (fun q _ =>
          mul_nonneg (mul_nonneg (by linarith [hMφ0 p]) (by linarith [hMφ0 q])) (hMU0 (p, q))))
        (Finset.mem_univ a.succ))
    · simp only [Fin.cases_succ]
      refine (hU_val_bd a.succ b.succ hξ0 hη0).trans ?_
      have h1 : MU (a.succ, b.succ) ≤ (Mφ a.succ + 1) * (Mφ b.succ + 1) * MU (a.succ, b.succ) := by
        have hge1 : (1 : ℝ) ≤ (Mφ a.succ + 1) * (Mφ b.succ + 1) := by
          nlinarith [hMφ0 a.succ, hMφ0 b.succ]
        nlinarith [hMU0 (a.succ, b.succ), hge1]
      refine h1.trans ?_
      refine (Finset.single_le_sum
        (f := fun q => (Mφ a.succ + 1) * (Mφ q + 1) * MU (a.succ, q))
        (fun q _ => mul_nonneg (mul_nonneg (by linarith [hMφ0 a.succ]) (by linarith [hMφ0 q])) (hMU0 (a.succ, q)))
        (Finset.mem_univ b.succ)).trans ?_
      exact Finset.single_le_sum
        (f := fun p => ∑ q : Fin (T_extra + 1), (Mφ p + 1) * (Mφ q + 1) * MU (p, q))
        (fun p _ => Finset.sum_nonneg (fun q _ =>
          mul_nonneg (mul_nonneg (by linarith [hMφ0 p]) (by linarith [hMφ0 q])) (hMU0 (p, q))))
        (Finset.mem_univ a.succ)

lemma isOrthBoxBounded_oneSiteCorrStep {T_extra : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (ins : SiteInsertion)
    {U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (hU : IsOrthBoxBounded B U) :
    IsOrthBoxBounded B (oneSiteCorrStep g φ ins U) := by
  classical
  intro u v
  -- Clamp `(X, Y, ξ, η)` to `[0, B]^4` and apply `measurable_and_bounded_param_multiSitePairing`:
  let Ψ : (ℝ × ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun p x y =>
    if (0 ≤ p.1 ∧ p.1 ≤ B) ∧ (0 ≤ p.2 ∧ p.2 ≤ B) ∧
       (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B) then
      stepTagIntegrand g φ U u v p.1 p.2 (x 0) (y 0)
    else 0
  rcases isOrthBoxBounded1_stepTagIntegrand hB hg hφ hU u v le_rfl le_rfl with ⟨_, _, _, _, _⟩
  -- Uniform bound on Ψ over `[0, B]^4`:
  have hg_K : ∃ Mg ≥ 0, ∀ x ∈ Icc 0 B, |g x| ≤ Mg := by
    rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB⟩ hg.abs.continuousOn with ⟨x₀, _, hx₀⟩
    exact ⟨|g x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  rcases hg_K with ⟨Mg, hMg0, hg_bd⟩
  have hex_φ : ∀ p : Fin (T_extra + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc 0 B, |extTagFn φ p x| ≤ M := by
    intro p
    have hc := continuous_extTagFn hφ p
    rcases isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hB⟩ hc.abs.continuousOn with ⟨x₀, _, hx₀⟩
    exact ⟨|extTagFn φ p x₀|, abs_nonneg _, fun x hx => hx₀ hx⟩
  choose Mφ hMφ0 hφ_bd using hex_φ
  choose MU hMU0 hU_bd using fun pq : Fin (T_extra + 1) × Fin (T_extra + 1) =>
    (hU pq.1 pq.2).2.2
  let M_Ψ : ℝ := Mg * Mg *
    (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
      (Mφ p + 1) * (Mφ q + 1) * MU (p, q))
  have hM_Ψ_nn : 0 ≤ M_Ψ :=
    mul_nonneg (mul_nonneg hMg0 hMg0) (Finset.sum_nonneg (fun p _ =>
      Finset.sum_nonneg (fun q _ => mul_nonneg
        (mul_nonneg (by linarith [hMφ0 p]) (by linarith [hMφ0 q])) (hMU0 (p, q)))))
  have hΨ_m : Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => Ψ q.1 q.2.1 q.2.2) := by
    have hcond : MeasurableSet {q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) |
        (0 ≤ q.1.1 ∧ q.1.1 ≤ B) ∧ (0 ≤ q.1.2 ∧ q.1.2 ≤ B) ∧
        (0 ≤ q.2.1 0 ∧ q.2.1 0 ≤ B) ∧ (0 ≤ q.2.2 0 ∧ q.2.2 0 ≤ B)} :=
      (measurableSet_Icc.preimage (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_Icc.preimage (measurable_snd.comp measurable_fst)).inter
          ((measurableSet_Icc.preimage (((measurable_pi_apply 0).comp measurable_fst).comp measurable_snd)).inter
            (measurableSet_Icc.preimage (((measurable_pi_apply 0).comp measurable_snd).comp measurable_snd))))
    refine Measurable.ite hcond ?_ measurable_const
    have hξ : Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.2.1 0) :=
      ((measurable_pi_apply 0).comp measurable_fst).comp measurable_snd
    have hη : Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.2.2 0) :=
      ((measurable_pi_apply 0).comp measurable_snd).comp measurable_snd
    have hXξ : Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.1.1 + q.2.1 0) :=
      (measurable_fst.comp measurable_fst).add hξ
    have hYη : Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) => q.1.2 + q.2.2 0) :=
      (measurable_snd.comp measurable_fst).add hη
    have hUm : ∀ p' q', Measurable (fun q : (ℝ × ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        U p' q' (q.1.1 + q.2.1 0) (q.1.2 + q.2.2 0)) :=
      fun p' q' => (hU p' q').1.comp (hXξ.prodMk hYη)
    refine ((hg.measurable.comp hξ).mul (hg.measurable.comp hη)).mul ?_
    refine Fin.cases ?_ (fun a => ?_) u
    · refine Fin.cases ?_ (fun b => ?_) v
      · exact Finset.measurable_sum Finset.univ (fun p' _ =>
          Finset.measurable_sum Finset.univ (fun q' _ =>
            (((continuous_extTagFn hφ p').measurable.comp hξ).mul
              ((continuous_extTagFn hφ q').measurable.comp hη)).mul (hUm p' q')))
      · exact Finset.measurable_sum Finset.univ (fun p' _ =>
          ((continuous_extTagFn hφ p').measurable.comp hξ).mul (hUm p' b.succ))
    · refine Fin.cases ?_ (fun b => hUm a.succ b.succ) v
      exact Finset.measurable_sum Finset.univ (fun q' _ =>
        ((continuous_extTagFn hφ q').measurable.comp hη).mul (hUm a.succ q'))
  have hΨ_supp : ∀ (p : ℝ × ℝ) (x y : Fin 1 → ℝ),
      ¬ ((∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ B) ∧ (∀ i : Fin 1, 0 ≤ y i ∧ y i ≤ B)) → Ψ p x y = 0 := by
    intro p x y hnot
    dsimp [Ψ]
    refine ite_eq_right (fun h => hnot ⟨fun i => ?_, fun i => ?_⟩)
    · rw [Subsingleton.elim i 0]; exact h.2.2.1
    · rw [Subsingleton.elim i 0]; exact h.2.2.2
  have hΨ_bd : ∀ (p : ℝ × ℝ) (x y : Fin 1 → ℝ), |Ψ p x y| ≤ M_Ψ := by
    intro p x y
    dsimp [Ψ]
    by_cases h : (0 ≤ p.1 ∧ p.1 ≤ B) ∧ (0 ≤ p.2 ∧ p.2 ≤ B) ∧
        (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)
    · rw [ite_eq_left h]
      -- Identical bound via isOrthBoxBounded1_stepTagIntegrand or direct:
      have hU_v : ∀ p' q', |U p' q' (p.1 + x 0) (p.2 + y 0)| ≤ MU (p', q') := by
        intro p' q'
        by_cases hle : p.1 + x 0 ≤ B ∧ p.2 + y 0 ≤ B
        · exact hU_bd (p', q') _ _ (by linarith [h.1.1, h.2.2.1.1]) hle.1
            (by linarith [h.2.1.1, h.2.2.2.1]) hle.2
        · have hgt : B < p.1 + x 0 ∨ B < p.2 + y 0 := by
            by_contra hc; push Not at hc; exact hle hc
          rw [(hU p' q').2.1 _ _ (by linarith [h.1.1, h.2.2.1.1])
            (by linarith [h.2.1.1, h.2.2.2.1]) hgt, abs_zero]
          exact hMU0 (p', q')
      unfold stepTagIntegrand
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (hg_bd (x 0) h.2.2.1) (hg_bd (y 0) h.2.2.2) (abs_nonneg _) hMg0)
        ?_ (abs_nonneg _) (mul_nonneg hMg0 hMg0)
      refine Fin.cases ?_ (fun a => ?_) u
      · refine Fin.cases ?_ (fun b => ?_) v
        · simp only [Fin.cases_zero]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p' _ => ?_))
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q' _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul ((hφ_bd p' (x 0) h.2.2.1).trans (by linarith))
            ((hφ_bd q' (y 0) h.2.2.2).trans (by linarith)) (abs_nonneg _) (by linarith [hMφ0 p']))
            (hU_v p' q') (abs_nonneg _) (mul_nonneg (by linarith [hMφ0 p']) (by linarith [hMφ0 q']))
        · simp only [Fin.cases_zero, Fin.cases_succ]
          have hstep : |∑ p' : Fin (T_extra + 1), extTagFn φ p' (x 0) * U p' b.succ (p.1 + x 0) (p.2 + y 0)| ≤
              ∑ p' : Fin (T_extra + 1), (Mφ p' + 1) * MU (p', b.succ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p' _ => ?_))
            rw [abs_mul]
            exact mul_le_mul ((hφ_bd p' (x 0) h.2.2.1).trans (by linarith))
              (hU_v p' b.succ) (abs_nonneg _) (by linarith [hMφ0 p'])
          refine hstep.trans (Finset.sum_le_sum (fun p' _ => ?_))
          have hle1 : (Mφ p' + 1) * MU (p', b.succ) ≤ (Mφ p' + 1) * (Mφ b.succ + 1) * MU (p', b.succ) := by
            have h1 : (Mφ p' + 1) * 1 ≤ (Mφ p' + 1) * (Mφ b.succ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hMφ0 b.succ]) (by linarith [hMφ0 p'])
            simpa [mul_one] using mul_le_mul_of_nonneg_right h1 (hMU0 (p', b.succ))
          exact hle1.trans (Finset.single_le_sum
            (f := fun q' => (Mφ p' + 1) * (Mφ q' + 1) * MU (p', q'))
            (fun q' _ => mul_nonneg (mul_nonneg (by linarith [hMφ0 p']) (by linarith [hMφ0 q'])) (hMU0 (p', q')))
            (Finset.mem_univ b.succ))
      · refine Fin.cases ?_ (fun b => ?_) v
        · simp only [Fin.cases_zero, Fin.cases_succ]
          have hstep : |∑ q' : Fin (T_extra + 1), extTagFn φ q' (y 0) * U a.succ q' (p.1 + x 0) (p.2 + y 0)| ≤
              ∑ q' : Fin (T_extra + 1), (Mφ q' + 1) * MU (a.succ, q') := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q' _ => ?_))
            rw [abs_mul]
            exact mul_le_mul ((hφ_bd q' (y 0) h.2.2.2).trans (by linarith))
              (hU_v a.succ q') (abs_nonneg _) (by linarith [hMφ0 q'])
          have hstep2 : (∑ q' : Fin (T_extra + 1), (Mφ q' + 1) * MU (a.succ, q')) ≤
              ∑ q' : Fin (T_extra + 1), (Mφ a.succ + 1) * (Mφ q' + 1) * MU (a.succ, q') := by
            refine Finset.sum_le_sum (fun q' _ => ?_)
            have h1 : 1 * (Mφ q' + 1) ≤ (Mφ a.succ + 1) * (Mφ q' + 1) :=
              mul_le_mul_of_nonneg_right (by linarith [hMφ0 a.succ]) (by linarith [hMφ0 q'])
            simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (hMU0 (a.succ, q'))
          exact (hstep.trans hstep2).trans (Finset.single_le_sum
            (f := fun p' => ∑ q' : Fin (T_extra + 1), (Mφ p' + 1) * (Mφ q' + 1) * MU (p', q'))
            (fun p' _ => Finset.sum_nonneg (fun q' _ =>
              mul_nonneg (mul_nonneg (by linarith [hMφ0 p']) (by linarith [hMφ0 q'])) (hMU0 (p', q'))))
            (Finset.mem_univ a.succ))
        · simp only [Fin.cases_succ]
          refine (hU_v a.succ b.succ).trans ?_
          have h1 : MU (a.succ, b.succ) ≤ (Mφ a.succ + 1) * (Mφ b.succ + 1) * MU (a.succ, b.succ) := by
            have hge1 : (1 : ℝ) ≤ (Mφ a.succ + 1) * (Mφ b.succ + 1) := by
              nlinarith [hMφ0 a.succ, hMφ0 b.succ]
            nlinarith [hMU0 (a.succ, b.succ), hge1]
          refine h1.trans ((Finset.single_le_sum
            (f := fun q' => (Mφ a.succ + 1) * (Mφ q' + 1) * MU (a.succ, q'))
            (fun q' _ => mul_nonneg (mul_nonneg (by linarith [hMφ0 a.succ]) (by linarith [hMφ0 q'])) (hMU0 (a.succ, q')))
            (Finset.mem_univ b.succ)).trans ?_)
          exact Finset.single_le_sum
            (f := fun p' => ∑ q' : Fin (T_extra + 1), (Mφ p' + 1) * (Mφ q' + 1) * MU (p', q'))
            (fun p' _ => Finset.sum_nonneg (fun q' _ =>
              mul_nonneg (mul_nonneg (by linarith [hMφ0 p']) (by linarith [hMφ0 q'])) (hMU0 (p', q'))))
            (Finset.mem_univ a.succ)
    · rw [ite_eq_right h, abs_zero]; exact hM_Ψ_nn
  rcases measurable_and_bounded_param_multiSitePairing (ℝ × ℝ) 1 (fun _ => ins) hB hM_Ψ_nn
    hΨ_m hΨ_supp hΨ_bd with ⟨h_pair_m, h_pair_bd⟩
  have hEq_all : Function.uncurry (oneSiteCorrStep g φ ins U u v) =
      fun p : ℝ × ℝ => multiSitePairing 1 (fun _ => ins) (Ψ p) := by
    ext ⟨X, Y⟩
    dsimp [Function.uncurry, oneSiteCorrStep]
    by_cases hXY : 0 ≤ X ∧ 0 ≤ Y
    · rw [ite_eq_left hXY]
      change multiSitePairing 1 (fun _ => ins)
          (fun x y : Fin 1 → ℝ => stepTagIntegrand g φ U u v X Y (x 0) (y 0)) =
        multiSitePairing 1 (fun _ => ins) (Ψ (X, Y))
      refine multiSitePairing_congr_orthant 1 (fun _ => ins) (fun x y hx hy => ?_)
      dsimp [Ψ]
      by_cases hbox : (0 ≤ X ∧ X ≤ B) ∧ (0 ≤ Y ∧ Y ≤ B) ∧
          (0 ≤ x 0 ∧ x 0 ≤ B) ∧ (0 ≤ y 0 ∧ y 0 ≤ B)
      · exact (ite_eq_left hbox).symm
      · rw [ite_eq_right hbox]
        have hgt : B < X + x 0 ∨ B < Y + y 0 := by
          by_contra hle; push Not at hle
          exact hbox ⟨⟨hXY.1, by linarith [hx 0, hle.1]⟩,
            ⟨hXY.2, by linarith [hy 0, hle.2]⟩,
            ⟨hx 0, by linarith [hXY.1, hle.1]⟩,
            ⟨hy 0, by linarith [hXY.2, hle.2]⟩⟩
        have hz : ∀ p' q', U p' q' (X + x 0) (Y + y 0) = 0 :=
          fun p' q' => (hU p' q').2.1 _ _ (by linarith [hXY.1, hx 0])
            (by linarith [hXY.2, hy 0]) hgt
        unfold stepTagIntegrand
        refine Fin.cases ?_ (fun a => ?_) u
        · refine Fin.cases ?_ (fun b => ?_) v <;> simp [hz]
        · refine Fin.cases ?_ (fun b => ?_) v <;> simp [hz]
    · rw [ite_eq_right hXY]
      have h0 : Ψ (X, Y) = fun _ _ => 0 := by
        ext x y; dsimp [Ψ]
        exact ite_eq_right (fun h => hXY ⟨h.1.1, h.2.1.1⟩)
      rw [h0, multiSitePairing_zero_fn]
  refine ⟨by rw [hEq_all]; exact h_pair_m, ?_,
    M_Ψ * (∏ i : Fin 1, siteInsertionBoxWeight ins B) * (max 1 B) ^ 1,
    (abs_nonneg _).trans (h_pair_bd (0, 0)),
    fun x y _ _ _ _ => ?_⟩
  · intro x y hx hy hgt
    have hv := congrFun hEq_all (x, y)
    dsimp [Function.uncurry] at hv
    rw [hv]
    have h0 : Ψ (x, y) = fun _ _ => 0 := by
      ext u1 v1; dsimp [Ψ]
      refine ite_eq_right (fun h => ?_)
      rcases hgt with hBx | hBy
      · linarith [h.1.2]
      · linarith [h.2.1.2]
    rw [h0, multiSitePairing_zero_fn]
  · have hv := congrFun hEq_all (x, y)
    dsimp [Function.uncurry] at hv
    rw [hv]
    exact h_pair_bd (x, y)

/-- **Inductive 1-Site Backward Peel Theorem**:
Peeling site `0` of `multiSitePairing (m + 1) cfg` updates any inner tag-matrix kernel `U`
to `oneSiteCorrStep g φ (cfg 0) U`. -/
theorem peel_one_site {m T_extra : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (cfg : Fin (m + 1) → SiteInsertion)
    (Y₁ : ℝ) (H₁ : Fin (T_extra + 1) → ℝ → ℝ)
    (Y₂ : ℝ) (H₂ : Fin (T_extra + 1) → ℝ → ℝ)
    {U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (hU_box : IsOrthBoxBounded B U)
    (hU_eq : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
        multiSitePairing m (Fin.tail cfg)
          (fun s₁ s₂ =>
            shiftedSymProfile m T_extra Y₁ g φ H₁ GX X ΦX s₁ *
              shiftedSymProfile m T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
        GX * GY *
          ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
            extPrefix ΦX p * extPrefix ΦY q * U p q X Y)
    (GX X : ℝ) (ΦX : Fin T_extra → ℝ)
    (GY Y : ℝ) (ΦY : Fin T_extra → ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    multiSitePairing (m + 1) cfg
      (fun s₁ s₂ =>
        shiftedSymProfile (m + 1) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
          shiftedSymProfile (m + 1) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
    GX * GY *
      ∑ u : Fin (T_extra + 1), ∑ v : Fin (T_extra + 1),
        extPrefix ΦX u * extPrefix ΦY v *
          oneSiteCorrStep g φ (cfg 0) U u v X Y := by
  dsimp only [multiSitePairing]
  have horth :
      siteInsertionApply (cfg 0)
        (fun x₀ y₀ =>
          multiSitePairing m (Fin.tail cfg)
            (fun x' y' =>
              shiftedSymProfile (m + 1) T_extra Y₁ g φ H₁ GX X ΦX (Fin.cons x₀ x') *
                shiftedSymProfile (m + 1) T_extra Y₂ g φ H₂ GY Y ΦY (Fin.cons y₀ y'))) =
      siteInsertionApply (cfg 0)
        (fun ξ η =>
          GX * GY *
            ∑ u : Fin (T_extra + 1), ∑ v : Fin (T_extra + 1),
              extPrefix ΦX u * extPrefix ΦY v *
                stepTagIntegrand g φ U u v X Y ξ η) := by
    have hcongr : ∀ (ins : SiteInsertion) (f₁ f₂ : ℝ → ℝ → ℝ),
        (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f₁ x y = f₂ x y) →
        siteInsertionApply ins f₁ = siteInsertionApply ins f₂ := by
      intro ins f₁ f₂ h
      cases ins with
      | none =>
          dsimp only [siteInsertionApply]; congr 1; ext t; by_cases ht : 0 ≤ t
          · rw [ite_eq_left ht, ite_eq_left ht, h t t ht ht]
          · rw [ite_eq_right ht, ite_eq_right ht]
      | one P =>
          dsimp only [siteInsertionApply]; congr 1; ext x; congr 1; ext y; by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, ite_eq_left hxy, h x y hxy.1 hxy.2]
          · rw [ite_eq_right hxy, ite_eq_right hxy]
      | two P1 P2 =>
          dsimp only [siteInsertionApply]; congr 1; ext x; congr 1; ext y; by_cases hxy : 0 ≤ x ∧ 0 ≤ y
          · rw [ite_eq_left hxy, ite_eq_left hxy, h x y hxy.1 hxy.2]
          · rw [ite_eq_right hxy, ite_eq_right hxy]
    refine hcongr (cfg 0) _ _ (fun x₀ y₀ hx0 hy0 => ?_)
    simp_rw [shiftedSymProfile_cons Y₁ g φ H₁ GX X ΦX hx0,
      shiftedSymProfile_cons Y₂ g φ H₂ GY Y ΦY hy0]
    rw [hU_eq (GX * g x₀) (X + x₀) (fun a => ΦX a + φ a x₀)
      (GY * g y₀) (Y + y₀) (fun b => ΦY b + φ b y₀)
      (by linarith) (by linarith)]
    have hmul : (GX * g x₀) * (GY * g y₀) *
        (∑ p, ∑ q, extPrefix (fun a => ΦX a + φ a x₀) p *
          extPrefix (fun b => ΦY b + φ b y₀) q * U p q (X + x₀) (Y + y₀)) =
        GX * GY * (g x₀ * g y₀ *
          (∑ p, ∑ q, extPrefix (fun a => ΦX a + φ a x₀) p *
            extPrefix (fun b => ΦY b + φ b y₀) q * U p q (X + x₀) (Y + y₀))) := by ring
    rw [hmul]
    congr 1
    have hext : ∀ (p : Fin (T_extra + 1)) (z : ℝ),
        extTagFn φ p z = Fin.cases 1 (fun a => φ a z) p :=
      fun p _ => Fin.cases rfl (fun _ => rfl) p
    unfold stepTagIntegrand
    simp_rw [hext]
    exact opaque_stepTag_algebra (fun p q => U p q (X + x₀) (Y + y₀))
      (g x₀) (g y₀) (fun a => φ a x₀) (fun b => φ b y₀) ΦX ΦY
  rw [horth, siteInsertionApply_const_mul]
  congr 1
  have hterm_box : ∀ u v : Fin (T_extra + 1),
      IsOrthBoxBounded1 B (fun ξ η =>
        extPrefix ΦX u * extPrefix ΦY v * stepTagIntegrand g φ U u v X Y ξ η) := by
    intro u v
    rcases isOrthBoxBounded1_stepTagIntegrand hB hg hφ hU_box u v hX hY with ⟨hm, hs, M, hM, hbd⟩
    let c : ℝ := extPrefix ΦX u * extPrefix ΦY v
    refine ⟨measurable_const.mul hm,
      fun ξ η hξ hη hgt => by dsimp only; rw [hs ξ η hξ hη hgt, mul_zero],
      |c| * M, mul_nonneg (abs_nonneg c) hM,
      fun ξ η hξ0 hξB hη0 hηB => ?_⟩
    dsimp only; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbd ξ η hξ0 hξB hη0 hηB) (abs_nonneg c)
  have hrow_box : ∀ u : Fin (T_extra + 1),
      IsOrthBoxBounded1 B (fun ξ η =>
        ∑ v : Fin (T_extra + 1),
          extPrefix ΦX u * extPrefix ΦY v * stepTagIntegrand g φ U u v X Y ξ η) := by
    intro u
    choose Mv hMv_nn hMv_bd using fun v : Fin (T_extra + 1) => (hterm_box u v).2.2
    refine ⟨Finset.measurable_sum Finset.univ (fun v _ => (hterm_box u v).1),
      fun ξ η hξ hη hgt => Finset.sum_eq_zero (fun v _ => (hterm_box u v).2.1 ξ η hξ hη hgt),
      ∑ v, Mv v, Finset.sum_nonneg (fun v _ => hMv_nn v),
      fun ξ η hξ0 hξB hη0 hηB =>
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun v _ => hMv_bd v ξ η hξ0 hξB hη0 hηB))⟩
  rw [siteInsertionApply_finsetSum_orth Finset.univ hB (cfg 0) (fun u _ => hrow_box u)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [siteInsertionApply_finsetSum_orth Finset.univ hB (cfg 0) (fun v _ => hterm_box u v)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [siteInsertionApply_const_mul, oneSiteCorrStep_of_nonneg g φ (cfg 0) U u v hX hY]

/-! ### Canonical `0..4`-Active-Site Evaluation Formulas for `symChebProfile` -/

private lemma tail_canonCfg1 (m : ℕ) (i₀ : SiteInsertion) :
    Fin.tail (canonCfg1 (m + 1) i₀) = canonCfg0 m := by
  ext l; simp [Fin.tail, canonCfg1, canonCfg0]

private lemma tail_canonCfg2 (m : ℕ) (i₀ i₁ : SiteInsertion) :
    Fin.tail (canonCfg2 (m + 2) i₀ i₁) = canonCfg1 (m + 1) i₁ := by
  ext l; dsimp [Fin.tail, canonCfg2, canonCfg1]; split_ifs <;> (first | rfl | omega)

private lemma tail_canonCfg3 (m : ℕ) (i₀ i₁ i₂ : SiteInsertion) :
    Fin.tail (canonCfg3 (m + 3) i₀ i₁ i₂) = canonCfg2 (m + 2) i₁ i₂ := by
  ext l; dsimp [Fin.tail, canonCfg3, canonCfg2]; split_ifs <;> (first | rfl | omega)

private lemma tail_canonCfg4 (m : ℕ) (i₀ i₁ i₂ i₃ : SiteInsertion) :
    Fin.tail (canonCfg4 (m + 4) i₀ i₁ i₂ i₃) = canonCfg3 (m + 3) i₁ i₂ i₃ := by
  ext l; dsimp [Fin.tail, canonCfg4, canonCfg3]; split_ifs <;> (first | rfl | omega)

theorem multiSitePairing_canonCfg0_symCheb {T_extra : ℕ} (m_sub3 S : ℕ)
    (α Y₁ Y₂ : ℝ) (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH₁0 : List ℤ) (cH₁ : Fin T_extra → List ℤ)
    (cH₂0 : List ℤ) (cH₂ : Fin T_extra → List ℤ) :
    let n := m_sub3 + 3
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H₁ := scaledHVec n S Y₁ cH₁0 cH₁
    let H₂ := scaledHVec n S Y₂ cH₂0 cH₂
    multiSitePairing n (canonCfg0 n)
      (fun x y =>
        truncSimplex n Y₁ (symChebProfile n T_extra S α Y₁ cg cphis cH₁0 cH₁) x *
          truncSimplex n Y₂ (symChebProfile n T_extra S α Y₂ cg cphis cH₂0 cH₂) y) =
    bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂ 0 0 0 0 := by
  intro n g φ H₁ H₂
  simp_rw [truncSimplex_symChebProfile_eq_shifted]
  rw [peel_base_none (continuous_evalChebScaled S α cg)
    (fun a => continuous_evalChebScaled S α (cphis a))
    m_sub3 Y₁ (continuous_scaledHVec n S Y₁ cH₁0 cH₁)
    Y₂ (continuous_scaledHVec n S Y₂ cH₂0 cH₂),
    one_mul, one_mul, sum_extPrefix_zero]

theorem multiSitePairing_canonCfg1_symCheb {T_extra : ℕ} (m_sub3 S : ℕ)
    (α Y₁ Y₂ : ℝ) (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH₁0 : List ℤ) (cH₁ : Fin T_extra → List ℤ)
    (cH₂0 : List ℤ) (cH₂ : Fin T_extra → List ℤ)
    (i₀ : SiteInsertion) :
    let n := m_sub3 + 4
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H₁ := scaledHVec n S Y₁ cH₁0 cH₁
    let H₂ := scaledHVec n S Y₂ cH₂0 cH₂
    let W := bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂
    multiSitePairing n (canonCfg1 n i₀)
      (fun x y =>
        truncSimplex n Y₁ (symChebProfile n T_extra S α Y₁ cg cphis cH₁0 cH₁) x *
          truncSimplex n Y₂ (symChebProfile n T_extra S α Y₂ cg cphis cH₂0 cH₂) y) =
    oneSiteCorrStep g φ i₀ W 0 0 0 0 := by
  intro n g φ H₁ H₂ W
  have hg := continuous_evalChebScaled S α cg
  have hφ := fun a => continuous_evalChebScaled S α (cphis a)
  have hH₁ := continuous_scaledHVec n S Y₁ cH₁0 cH₁
  have hH₂ := continuous_scaledHVec n S Y₂ cH₂0 cH₂
  let B := max (0 : ℝ) (max Y₁ Y₂)
  have hB : 0 ≤ B := le_max_left 0 _
  have hW_box : IsOrthBoxBounded B W := isOrthBoxBounded_bgCorrW hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂
  simp_rw [truncSimplex_symChebProfile_eq_shifted]
  have h1 := peel_one_site hB hg hφ (canonCfg1 (m_sub3 + 3 + 1) i₀) Y₁ H₁ Y₂ H₂ hW_box
    (fun GX X ΦX GY Y ΦY _ _ => by
      rw [tail_canonCfg1]; exact peel_base_none hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂ GX X ΦX GY Y ΦY)
    1 0 (fun _ => 0) 1 0 (fun _ => 0) le_rfl le_rfl
  have h0 : canonCfg1 (m_sub3 + 3 + 1) i₀ 0 = i₀ := rfl
  rw [h0, one_mul, one_mul, sum_extPrefix_zero] at h1
  exact h1

theorem multiSitePairing_canonCfg2_symCheb {T_extra : ℕ} (m_sub3 S : ℕ)
    (α Y₁ Y₂ : ℝ) (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH₁0 : List ℤ) (cH₁ : Fin T_extra → List ℤ)
    (cH₂0 : List ℤ) (cH₂ : Fin T_extra → List ℤ)
    (i₀ i₁ : SiteInsertion) :
    let n := m_sub3 + 5
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H₁ := scaledHVec n S Y₁ cH₁0 cH₁
    let H₂ := scaledHVec n S Y₂ cH₂0 cH₂
    let W := bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂
    multiSitePairing n (canonCfg2 n i₀ i₁)
      (fun x y =>
        truncSimplex n Y₁ (symChebProfile n T_extra S α Y₁ cg cphis cH₁0 cH₁) x *
          truncSimplex n Y₂ (symChebProfile n T_extra S α Y₂ cg cphis cH₂0 cH₂) y) =
    oneSiteCorrStep g φ i₀ (oneSiteCorrStep g φ i₁ W) 0 0 0 0 := by
  intro n g φ H₁ H₂ W
  have hg := continuous_evalChebScaled S α cg
  have hφ := fun a => continuous_evalChebScaled S α (cphis a)
  have hH₁ := continuous_scaledHVec n S Y₁ cH₁0 cH₁
  have hH₂ := continuous_scaledHVec n S Y₂ cH₂0 cH₂
  let B := max (0 : ℝ) (max Y₁ Y₂)
  have hB : 0 ≤ B := le_max_left 0 _
  have hW_box : IsOrthBoxBounded B W := isOrthBoxBounded_bgCorrW hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂
  have h1_box : IsOrthBoxBounded B (oneSiteCorrStep g φ i₁ W) :=
    isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁ hW_box
  have hstep1 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 4) (canonCfg1 (m_sub3 + 4) i₁)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 4) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 4) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q * (oneSiteCorrStep g φ i₁ W) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg1 (m_sub3 + 3 + 1) i₁) Y₁ H₁ Y₂ H₂ hW_box
      (fun GX' X' ΦX' GY' Y' ΦY' _ _ => by
        rw [tail_canonCfg1]; exact peel_base_none hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂ GX' X' ΦX' GY' Y' ΦY')
      GX X ΦX GY Y ΦY hX hY
  simp_rw [truncSimplex_symChebProfile_eq_shifted]
  have h2 := peel_one_site hB hg hφ (canonCfg2 (m_sub3 + 3 + 2) i₀ i₁) Y₁ H₁ Y₂ H₂ h1_box
    (fun GX X ΦX GY Y ΦY hX hY => by rw [tail_canonCfg2]; exact hstep1 GX X ΦX GY Y ΦY hX hY)
    1 0 (fun _ => 0) 1 0 (fun _ => 0) le_rfl le_rfl
  have h0 : canonCfg2 (m_sub3 + 3 + 2) i₀ i₁ 0 = i₀ := rfl
  rw [h0, one_mul, one_mul, sum_extPrefix_zero] at h2
  exact h2

theorem multiSitePairing_canonCfg3_symCheb {T_extra : ℕ} (m_sub3 S : ℕ)
    (α Y₁ Y₂ : ℝ) (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH₁0 : List ℤ) (cH₁ : Fin T_extra → List ℤ)
    (cH₂0 : List ℤ) (cH₂ : Fin T_extra → List ℤ)
    (i₀ i₁ i₂ : SiteInsertion) :
    let n := m_sub3 + 6
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H₁ := scaledHVec n S Y₁ cH₁0 cH₁
    let H₂ := scaledHVec n S Y₂ cH₂0 cH₂
    let W := bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂
    multiSitePairing n (canonCfg3 n i₀ i₁ i₂)
      (fun x y =>
        truncSimplex n Y₁ (symChebProfile n T_extra S α Y₁ cg cphis cH₁0 cH₁) x *
          truncSimplex n Y₂ (symChebProfile n T_extra S α Y₂ cg cphis cH₂0 cH₂) y) =
    oneSiteCorrStep g φ i₀ (oneSiteCorrStep g φ i₁ (oneSiteCorrStep g φ i₂ W)) 0 0 0 0 := by
  intro n g φ H₁ H₂ W
  have hg := continuous_evalChebScaled S α cg
  have hφ := fun a => continuous_evalChebScaled S α (cphis a)
  have hH₁ := continuous_scaledHVec n S Y₁ cH₁0 cH₁
  have hH₂ := continuous_scaledHVec n S Y₂ cH₂0 cH₂
  let B := max (0 : ℝ) (max Y₁ Y₂)
  have hB : 0 ≤ B := le_max_left 0 _
  have hW_box : IsOrthBoxBounded B W := isOrthBoxBounded_bgCorrW hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂
  have h1_box := isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ hW_box
  have h2_box := isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁ h1_box
  have hstep1 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 4) (canonCfg1 (m_sub3 + 4) i₂)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 4) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 4) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q * (oneSiteCorrStep g φ i₂ W) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg1 (m_sub3 + 3 + 1) i₂) Y₁ H₁ Y₂ H₂ hW_box
      (fun GX' X' ΦX' GY' Y' ΦY' _ _ => by
        rw [tail_canonCfg1]; exact peel_base_none hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂ GX' X' ΦX' GY' Y' ΦY')
      GX X ΦX GY Y ΦY hX hY
  have hstep2 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 5) (canonCfg2 (m_sub3 + 5) i₁ i₂)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 5) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 5) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q *
        (oneSiteCorrStep g φ i₁ (oneSiteCorrStep g φ i₂ W)) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg2 (m_sub3 + 3 + 2) i₁ i₂) Y₁ H₁ Y₂ H₂ h1_box
      (fun GX' X' ΦX' GY' Y' ΦY' hX' hY' => by
        rw [tail_canonCfg2]; exact hstep1 GX' X' ΦX' GY' Y' ΦY' hX' hY')
      GX X ΦX GY Y ΦY hX hY
  simp_rw [truncSimplex_symChebProfile_eq_shifted]
  have h3 := peel_one_site hB hg hφ (canonCfg3 (m_sub3 + 3 + 3) i₀ i₁ i₂) Y₁ H₁ Y₂ H₂ h2_box
    (fun GX X ΦX GY Y ΦY hX hY => by rw [tail_canonCfg3]; exact hstep2 GX X ΦX GY Y ΦY hX hY)
    1 0 (fun _ => 0) 1 0 (fun _ => 0) le_rfl le_rfl
  have h0 : canonCfg3 (m_sub3 + 3 + 3) i₀ i₁ i₂ 0 = i₀ := rfl
  rw [h0, one_mul, one_mul, sum_extPrefix_zero] at h3
  exact h3

theorem multiSitePairing_canonCfg4_symCheb {T_extra : ℕ} (m_sub3 S : ℕ)
    (α Y₁ Y₂ : ℝ) (cg : List ℤ) (cphis : Fin T_extra → List ℤ)
    (cH₁0 : List ℤ) (cH₁ : Fin T_extra → List ℤ)
    (cH₂0 : List ℤ) (cH₂ : Fin T_extra → List ℤ)
    (i₀ i₁ i₂ i₃ : SiteInsertion) :
    let n := m_sub3 + 7
    let g := evalChebScaled S α cg
    let φ := fun a => evalChebScaled S α (cphis a)
    let H₁ := scaledHVec n S Y₁ cH₁0 cH₁
    let H₂ := scaledHVec n S Y₂ cH₂0 cH₂
    let W := bgCorrW g φ m_sub3 Y₁ H₁ Y₂ H₂
    multiSitePairing n (canonCfg4 n i₀ i₁ i₂ i₃)
      (fun x y =>
        truncSimplex n Y₁ (symChebProfile n T_extra S α Y₁ cg cphis cH₁0 cH₁) x *
          truncSimplex n Y₂ (symChebProfile n T_extra S α Y₂ cg cphis cH₂0 cH₂) y) =
    oneSiteCorrStep g φ i₀
      (oneSiteCorrStep g φ i₁ (oneSiteCorrStep g φ i₂ (oneSiteCorrStep g φ i₃ W))) 0 0 0 0 := by
  intro n g φ H₁ H₂ W
  have hg := continuous_evalChebScaled S α cg
  have hφ := fun a => continuous_evalChebScaled S α (cphis a)
  have hH₁ := continuous_scaledHVec n S Y₁ cH₁0 cH₁
  have hH₂ := continuous_scaledHVec n S Y₂ cH₂0 cH₂
  let B := max (0 : ℝ) (max Y₁ Y₂)
  have hB : 0 ≤ B := le_max_left 0 _
  have hW_box : IsOrthBoxBounded B W := isOrthBoxBounded_bgCorrW hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂
  have h1_box := isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ hW_box
  have h2_box := isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ h1_box
  have h3_box := isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁ h2_box
  have hstep1 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 4) (canonCfg1 (m_sub3 + 4) i₃)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 4) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 4) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q * (oneSiteCorrStep g φ i₃ W) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg1 (m_sub3 + 3 + 1) i₃) Y₁ H₁ Y₂ H₂ hW_box
      (fun GX' X' ΦX' GY' Y' ΦY' _ _ => by
        rw [tail_canonCfg1]; exact peel_base_none hg hφ m_sub3 Y₁ hH₁ Y₂ hH₂ GX' X' ΦX' GY' Y' ΦY')
      GX X ΦX GY Y ΦY hX hY
  have hstep2 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 5) (canonCfg2 (m_sub3 + 5) i₂ i₃)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 5) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 5) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q *
        (oneSiteCorrStep g φ i₂ (oneSiteCorrStep g φ i₃ W)) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg2 (m_sub3 + 3 + 2) i₂ i₃) Y₁ H₁ Y₂ H₂ h1_box
      (fun GX' X' ΦX' GY' Y' ΦY' hX' hY' => by
        rw [tail_canonCfg2]; exact hstep1 GX' X' ΦX' GY' Y' ΦY' hX' hY')
      GX X ΦX GY Y ΦY hX hY
  have hstep3 : ∀ (GX X : ℝ) (ΦX : Fin T_extra → ℝ) (GY Y : ℝ) (ΦY : Fin T_extra → ℝ),
      0 ≤ X → 0 ≤ Y →
      multiSitePairing (m_sub3 + 6) (canonCfg3 (m_sub3 + 6) i₁ i₂ i₃)
        (fun s₁ s₂ =>
          shiftedSymProfile (m_sub3 + 6) T_extra Y₁ g φ H₁ GX X ΦX s₁ *
            shiftedSymProfile (m_sub3 + 6) T_extra Y₂ g φ H₂ GY Y ΦY s₂) =
      GX * GY * ∑ p, ∑ q, extPrefix ΦX p * extPrefix ΦY q *
        (oneSiteCorrStep g φ i₁ (oneSiteCorrStep g φ i₂ (oneSiteCorrStep g φ i₃ W))) p q X Y := by
    intro GX X ΦX GY Y ΦY hX hY
    exact peel_one_site hB hg hφ (canonCfg3 (m_sub3 + 3 + 3) i₁ i₂ i₃) Y₁ H₁ Y₂ H₂ h2_box
      (fun GX' X' ΦX' GY' Y' ΦY' hX' hY' => by
        rw [tail_canonCfg3]; exact hstep2 GX' X' ΦX' GY' Y' ΦY' hX' hY')
      GX X ΦX GY Y ΦY hX hY
  simp_rw [truncSimplex_symChebProfile_eq_shifted]
  have h4 := peel_one_site hB hg hφ (canonCfg4 (m_sub3 + 3 + 4) i₀ i₁ i₂ i₃) Y₁ H₁ Y₂ H₂ h3_box
    (fun GX X ΦX GY Y ΦY hX hY => by rw [tail_canonCfg4]; exact hstep3 GX X ΦX GY Y ΦY hX hY)
    1 0 (fun _ => 0) 1 0 (fun _ => 0) le_rfl le_rfl
  have h0 : canonCfg4 (m_sub3 + 3 + 4) i₀ i₁ i₂ i₃ 0 = i₀ := rfl
  rw [h0, one_mul, one_mul, sum_extPrefix_zero] at h4
  exact h4

/-! ### Linearity of `oneSiteCorrStep` -/

lemma oneSiteCorrStep_const_mul {T_extra : ℕ}
    (g : ℝ → ℝ) (φ : Fin T_extra → ℝ → ℝ) (ins : SiteInsertion)
    (c : ℝ) (U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ)
    (u v : Fin (T_extra + 1)) (X Y : ℝ) :
    oneSiteCorrStep g φ ins (fun p q x y => c * U p q x y) u v X Y =
      c * oneSiteCorrStep g φ ins U u v X Y := by
  classical
  unfold oneSiteCorrStep
  by_cases hXY : 0 ≤ X ∧ 0 ≤ Y
  · rw [ite_eq_left hXY, ite_eq_left hXY, ← siteInsertionApply_const_mul]
    congr 1; ext ξ η
    unfold stepTagIntegrand
    refine Fin.cases ?_ (fun a => ?_) u
    · refine Fin.cases ?_ (fun b => ?_) v
      · simp only [Fin.cases_zero]
        have hsum : (∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
            extTagFn φ p ξ * extTagFn φ q η * (c * U p q (X + ξ) (Y + η))) =
            c * ∑ p : Fin (T_extra + 1), ∑ q : Fin (T_extra + 1),
              extTagFn φ p ξ * extTagFn φ q η * U p q (X + ξ) (Y + η) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun q _ => by ring)
        rw [hsum]; ring
      · simp only [Fin.cases_zero, Fin.cases_succ]
        have hsum : (∑ p : Fin (T_extra + 1),
            extTagFn φ p ξ * (c * U p b.succ (X + ξ) (Y + η))) =
            c * ∑ p : Fin (T_extra + 1),
              extTagFn φ p ξ * U p b.succ (X + ξ) (Y + η) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun p _ => by ring)
        rw [hsum]; ring
    · refine Fin.cases ?_ (fun b => ?_) v
      · simp only [Fin.cases_zero, Fin.cases_succ]
        have hsum : (∑ q : Fin (T_extra + 1),
            extTagFn φ q η * (c * U a.succ q (X + ξ) (Y + η))) =
            c * ∑ q : Fin (T_extra + 1),
              extTagFn φ q η * U a.succ q (X + ξ) (Y + η) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun q _ => by ring)
        rw [hsum]; ring
      · simp only [Fin.cases_succ]; ring
  · rw [ite_eq_right hXY, ite_eq_right hXY, mul_zero]

lemma oneSiteCorrStep_add {T_extra : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (ins : SiteInsertion)
    {U₁ U₂ : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (h1 : IsOrthBoxBounded B U₁) (h2 : IsOrthBoxBounded B U₂)
    (u v : Fin (T_extra + 1)) (X Y : ℝ) :
    oneSiteCorrStep g φ ins (fun p q x y => U₁ p q x y + U₂ p q x y) u v X Y =
      oneSiteCorrStep g φ ins U₁ u v X Y + oneSiteCorrStep g φ ins U₂ u v X Y := by
  classical
  unfold oneSiteCorrStep
  by_cases hXY : 0 ≤ X ∧ 0 ≤ Y
  · rw [ite_eq_left hXY, ite_eq_left hXY, ite_eq_left hXY]
    have hpt : stepTagIntegrand g φ (fun p q x y => U₁ p q x y + U₂ p q x y) u v X Y =
        fun ξ η => stepTagIntegrand g φ U₁ u v X Y ξ η + stepTagIntegrand g φ U₂ u v X Y ξ η := by
      ext ξ η; unfold stepTagIntegrand
      refine Fin.cases ?_ (fun a => ?_) u
      · refine Fin.cases ?_ (fun b => ?_) v
        · simp only [Fin.cases_zero, mul_add, Finset.sum_add_distrib]
        · simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.sum_add_distrib]
      · refine Fin.cases ?_ (fun b => ?_) v
        · simp only [Fin.cases_zero, Fin.cases_succ, mul_add, Finset.sum_add_distrib]
        · simp only [Fin.cases_succ, mul_add]
    rw [hpt]
    exact siteInsertionApply_add_orth hB ins
      (isOrthBoxBounded1_stepTagIntegrand hB hg hφ h1 u v hXY.1 hXY.2)
      (isOrthBoxBounded1_stepTagIntegrand hB hg hφ h2 u v hXY.1 hXY.2)
  · rw [ite_eq_right hXY, ite_eq_right hXY, ite_eq_right hXY, add_zero]

end TruthMines.UnconditionalPrimeGaps
