module

public import TruthMines.YangMills4DMassGap.ChessboardPeierlsAndGaussianBochnerCorrelator

/-!
# Exact 4D Periodic Reflection-Positivity Chessboard Theorem, Multi-Plaquette Kotecký–Preiss / Balaban Polymer Peierls Concentration, Large-Field Percolation Suppression, and Constructive Weak-Coupling Survival

Removes the dyadic block-link replication loss (`441 / 16` and `1029 / 16`), the single-plaquette
restriction, the isotropic-torus restriction on weak-coupling Wilson-loop string-tension decay, and
non-constructive compactness thresholds (`∃ β₀`) in 4D non-Abelian `SU(N)` (`N ≥ 2`) Wilson lattice
gauge theory:

1. **Exact 1D & 4D Periodic Reflection-Positivity Chessboard Theorem (`periodic_chessboard_1d`,
   `planePlaqExpect_chessboard_4D`)**:
   - Proves the general Biskup / Fröhlich–Israel–Lieb–Simon 1D periodic chessboard inequality
     `(E a₀)^n ≤ ∏_{u ∈ ℤ/nℤ} E(const (a₀ u))` on any even periodic ring `n = 2 * M` (`M ≥ 1`,
     odd or even `M`, with **zero power-of-two `2^r` restriction**) via finite-maximizer constant-run
     doubling.
   - Combines Osterwalder–Schrader site-hyperplane reflection positivity (for in-plane directions)
     and mid-plane link-hyperplane reflection positivity (for orthogonal directions, via the modular
     shift identity `(1 - t) - 1 = -(t - 1) - 1`) with `S₄` hypercubic transport to prove the
     **exact 4D periodic chessboard theorem** across all 6 coordinate planes and arbitrary
     **signed / inhomogeneous** site weights on every even 4D periodic torus `L μ = 2 * M μ`
     (`2 ≤ M μ`, `0 ≤ β`).

2. **Multi-Plaquette Kotecký–Preiss / Balaban Polymer Peierls Concentration & All-Order Joint
   Curvature Moments (`singlePlane_polymer_peierls_exp_le`, `polymer_largeField_peierls_exp_le`,
   `polymer_largeField_simultaneous_prob_le`, `joint_plaquette_frobNormSq_moment_le`)**:
   - Because every 2D coordinate plane in 4D spacetime avoids at least one spatial axis
     `i.succ ∈ {1, 2, 3}`, Stage-1 Haar peeling requires **only** spatial logarithmic volume
     `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (with **arbitrary** even temporal extent `L 0 ≥ 4`
     and zero `Real.log β ≤ L 0` hypothesis), proving exact-exponent single-plane (`0 ≤ γ ≤ β`,
     sharpening `balabanPeierlsConst` by `441 / 16 = 27.5625×`) and 6-plane Hölder multi-plaquette
     polymer Peierls exponential bounds (`0 ≤ γ ≤ β / 6`) across **arbitrary** plaquette polymers
     `Γ : Finset (Plaquette4D L)`, exponential simultaneous large-field polymer probability decay,
     and all-order joint multi-plaquette Frobenius curvature `O_N(β^{-k |Γ|})` moment scaling.

3. **Volume-Independent 4D Large-Field Connected Polymer Percolation Suppression
   (`card_connectedPlaqPolymers_le`, `connected_largeField_polymer_cluster_prob_le`)**:
   - Bounds the number of link-connected plaquette polymers of size `m ≥ 1` containing any anchor
     plaquette `p₀` by `625 ^ (m - 1)` uniformly in `L` via an explicit `[some c, none]`
     stack-splicing tree-walk decoder, establishing 4D-volume-independent exponential suppression
     of macroscopic connected large-field disorder / vortex clusters as `β * δ` exceeds
     `stage1CancelRate N + 6 * Real.log 625`.

4. **Pointwise Anisotropic `O_N(β⁻¹)` Plaquette Defect, Anisotropic Even Wilson-Loop String
   Tension, and Constructive (`∃ β₀`-Free) All-Time Positive-Time Correlator Survival
   (`individual_plaquetteDefect_le_inv_beta`, `anisotropic_rectWilsonLoop_logPerArea_le_inv_beta`,
   `constructive_weakCoupling_correlator_poly_survival_all_times`)**:
   - Proves `1 - ⟨Re Tr(U_p) / N⟩_β ≤ stage1CancelRate N / β` pointwise for every individual
     plaquette `p` on every anisotropic even 4D torus (`∀ i : Fin 3, Real.log β ≤ L i.succ`),
     extends the `O_N(β⁻¹)` Wilson-loop log-per-area upper bound from `isoTorus` to arbitrary
     anisotropic even 4D tori, and replaces non-constructive compactness thresholds `∃ β₀` with
     the explicit closed-form `O(N² ln N)` threshold `constructiveWeakCouplingThreshold N =
     max 2 (2 * stage1CancelRate N)`, certifying polynomial-in-`β⁻¹` positive-time correlator
     survival across **all** Euclidean time lags `1 ≤ τ ≤ M 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Exact 1D & 4D Periodic Reflection-Positivity Chessboard Theorem -/

/-- Half-period reflection splice of two configurations `b, c : ZMod n → α` across `[0, M)` and
`[M, 2M)` via the involutive site reflection `u ↦ -u - 1`. -/
def periodicSplice (M : ℕ) {n : ℕ} {α : Type*} (b c : ZMod n → α) (u : ZMod n) : α :=
  if u.val < M then b u else c (-u - 1)

private theorem zmod_val_neg_sub_one_lt_iff {n M : ℕ} [NeZero n] (heven : n = 2 * M)
    (u : ZMod n) :
    (-u - 1).val < M ↔ ¬ u.val < M := by
  have hlt : u.val < n := ZMod.val_lt u
  rw [zmod_val_neg_sub_one]
  omega

private theorem periodicSplice_self_refl (M : ℕ) {n : ℕ} {α : Type*} (b : ZMod n → α) :
    periodicSplice M b (fun u => b (-u - 1)) = b := by
  funext u
  unfold periodicSplice
  by_cases h : u.val < M
  · simp [h]
  · have hinv : -(-u - 1) - 1 = u := by ring
    simp only [h, ↓reduceIte, hinv]

private theorem prod_periodicSplice_eq_mul_half {n M : ℕ} [NeZero n] (heven : n = 2 * M)
    {α : Type*} (g : α → ℝ) (b c : ZMod n → α) :
    (∏ u : ZMod n, g (periodicSplice M b c u)) =
      (∏ u ∈ Finset.univ.filter (fun u : ZMod n => u.val < M), g (b u)) *
        (∏ u ∈ Finset.univ.filter (fun u : ZMod n => u.val < M), g (c u)) := by
  have hsplit := (Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (ZMod n)) (fun u : ZMod n => u.val < M)
    (fun u => g (periodicSplice M b c u))).symm
  rw [hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun u hu => ?_
    have hlt : u.val < M := (Finset.mem_filter.mp hu).2
    simp [periodicSplice, hlt]
  · refine Finset.prod_bij (fun u _ => -u - 1) ?_ ?_ ?_ ?_
    · intro u hu
      have hnot : ¬ u.val < M := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (zmod_val_neg_sub_one_lt_iff heven u).mpr hnot⟩
    · intro u₁ _ u₂ _ heq
      have h1 : -(-u₁ - 1) - 1 = -(-u₂ - 1) - 1 := by rw [heq]
      have hi1 : -(-u₁ - 1) - 1 = u₁ := by ring
      have hi2 : -(-u₂ - 1) - 1 = u₂ := by ring
      rwa [hi1, hi2] at h1
    · intro v hv
      have hlt : v.val < M := (Finset.mem_filter.mp hv).2
      refine ⟨-v - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      intro hbad
      exact ((zmod_val_neg_sub_one_lt_iff heven (-v - 1)).mp (by
        have hi : -(-v - 1) - 1 = v := by ring
        rwa [hi])) hbad
    · intro u hu
      have hnot : ¬ u.val < M := (Finset.mem_filter.mp hu).2
      simp [periodicSplice, hnot]

private def runSeq (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 * min (runSeq M t) M

private theorem min_succ_le_runSeq {M : ℕ} (hM : 1 ≤ M) :
    ∀ t : ℕ, min (t + 1) M ≤ runSeq M t
  | 0 => by simp [runSeq]
  | t + 1 => by
      have ih := min_succ_le_runSeq hM t
      simp only [runSeq]
      by_cases hle : runSeq M t < M
      · have ht : t + 1 ≤ runSeq M t := by
          by_cases h1 : t + 1 ≤ M
          · rwa [min_eq_left h1] at ih
          · omega
        have hmin : min (runSeq M t) M = runSeq M t := min_eq_left (le_of_lt hle)
        rw [hmin]
        have : min (t + 2) M ≤ t + 2 := min_le_left _ _
        omega
      · have hmin : min (runSeq M t) M = M := min_eq_right (Nat.not_lt.mp hle)
        rw [hmin]
        have : min (t + 2) M ≤ M := min_le_right _ _
        omega

/-- **Exact 1D Periodic Reflection-Positivity Chessboard Inequality**
(Fröhlich–Israel–Lieb–Simon / Biskup finite-maximizer constant-run doubling):
On any periodic ring `ZMod n` of even order `n = 2 * M` (`1 ≤ M`, odd or even `M` with **zero
dyadic `2^r` restriction**), every positive shift-invariant functional `E : (ZMod n → α) → ℝ`
(`Fintype α`) satisfying reflection Cauchy–Schwarz
`(E (periodicSplice M b c))² ≤ E (periodicSplice M b b) * E (periodicSplice M c c)`
satisfies the exact periodic chessboard bound
`(E a₀)^n ≤ ∏ u : ZMod n, E (fun _ => a₀ u)`. -/
theorem periodic_chessboard_1d {n M : ℕ} [NeZero n] (heven : n = 2 * M) (hM : 1 ≤ M)
    {α : Type*} [Fintype α]
    (E : (ZMod n → α) → ℝ)
    (hE_pos : ∀ a, 0 < E a)
    (hE_shift : ∀ (s : ZMod n) (a : ZMod n → α), E (fun u => a (u + s)) = E a)
    (hE_cs : ∀ b c : ZMod n → α,
      (E (periodicSplice M b c)) ^ 2 ≤ E (periodicSplice M b b) * E (periodicSplice M c c))
    (a₀ : ZMod n → α) :
    (E a₀) ^ n ≤ ∏ u : ZMod n, E (fun _ => a₀ u) := by
  let D : (ZMod n → α) → ℝ := fun a => ∏ u : ZMod n, E (fun _ => a u)
  have hD_pos : ∀ a, 0 < D a := fun a => Finset.prod_pos fun u _ => hE_pos _
  let Φ : (ZMod n → α) → ℝ := fun a => (E a) ^ n / D a
  have hΦ_pos : ∀ a, 0 < Φ a := fun a => div_pos (pow_pos (hE_pos a) n) (hD_pos a)
  have hΦ_shift : ∀ (s : ZMod n) (a : ZMod n → α), Φ (fun u => a (u + s)) = Φ a := by
    intro s a
    have hD_sh : D (fun u => a (u + s)) = D a :=
      Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ => rfl
    dsimp only [Φ]
    rw [hE_shift s a, hD_sh]
  have hD_splice_sq : ∀ b c : ZMod n → α,
      (D (periodicSplice M b c)) ^ 2 =
        D (periodicSplice M b b) * D (periodicSplice M c c) := by
    intro b c
    dsimp only [D]
    rw [prod_periodicSplice_eq_mul_half heven (fun x => E (fun _ => x)) b c,
      prod_periodicSplice_eq_mul_half heven (fun x => E (fun _ => x)) b b,
      prod_periodicSplice_eq_mul_half heven (fun x => E (fun _ => x)) c c]
    ring
  have hΦ_cs : ∀ b c : ZMod n → α,
      (Φ (periodicSplice M b c)) ^ 2 ≤
        Φ (periodicSplice M b b) * Φ (periodicSplice M c c) := by
    intro b c
    have hpow : ((E (periodicSplice M b c)) ^ n) ^ 2 ≤
        (E (periodicSplice M b b)) ^ n * (E (periodicSplice M c c)) ^ n := by
      calc ((E (periodicSplice M b c)) ^ n) ^ 2
          = ((E (periodicSplice M b c)) ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (E (periodicSplice M b b) * E (periodicSplice M c c)) ^ n :=
            pow_le_pow_left₀ (sq_nonneg _) (hE_cs b c) n
        _ = (E (periodicSplice M b b)) ^ n * (E (periodicSplice M c c)) ^ n := mul_pow _ _ _
    dsimp only [Φ]
    rw [div_pow, div_mul_div_comm, hD_splice_sq b c]
    exact div_le_div_of_nonneg_right hpow
      (le_of_lt (mul_pos (hD_pos (periodicSplice M b b)) (hD_pos (periodicSplice M c c))))
  have hΦ_const : ∀ x₀ : α, Φ (fun _ => x₀) = 1 := by
    intro x₀
    have hD_c : D (fun _ => x₀) = (E (fun _ => x₀)) ^ n := by
      dsimp only [D]
      rw [Finset.prod_const, Finset.card_univ, ZMod.card]
    dsimp only [Φ]
    rw [hD_c, div_self (ne_of_gt (pow_pos (hE_pos _) n))]
  have hmax_splice : ∀ a : ZMod n → α, (∀ b, Φ b ≤ Φ a) →
      (∀ b, Φ b ≤ Φ (periodicSplice M a a)) := by
    intro a hmax
    let ar : ZMod n → α := fun u => a (-u - 1)
    have h1 := hΦ_cs a ar
    rw [periodicSplice_self_refl M a] at h1
    have hle1 : Φ (periodicSplice M a a) ≤ Φ a := hmax _
    have hle2 : Φ (periodicSplice M ar ar) ≤ Φ a := hmax _
    have heq : Φ (periodicSplice M a a) = Φ a := by
      by_contra hne
      have hlt : Φ (periodicSplice M a a) < Φ a := lt_of_le_of_ne hle1 hne
      have hprod_lt :
          Φ (periodicSplice M a a) * Φ (periodicSplice M ar ar) < (Φ a) ^ 2 := by
        calc Φ (periodicSplice M a a) * Φ (periodicSplice M ar ar)
            ≤ Φ (periodicSplice M a a) * Φ a :=
              mul_le_mul_of_nonneg_left hle2 (le_of_lt (hΦ_pos _))
          _ < Φ a * Φ a := mul_lt_mul_of_pos_right hlt (hΦ_pos a)
          _ = (Φ a) ^ 2 := (sq _).symm
      linarith
    intro b
    rw [heq]
    exact hmax b
  let HasRun : ℕ → Prop := fun k =>
    ∃ (a : ZMod n → α) (x₀ : α), (∀ b, Φ b ≤ Φ a) ∧
      ∀ j : ℕ, j < k → a (j : ZMod n) = x₀
  obtain ⟨a_star, _, ha_star⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ZMod n → α)) Φ ⟨a₀, Finset.mem_univ a₀⟩
  have hrun0 : HasRun 1 := by
    refine ⟨a_star, a_star 0, fun b => ha_star b (Finset.mem_univ b), ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  have hrun_double : ∀ {k : ℕ}, HasRun k → HasRun (2 * min k M) := by
    intro k ⟨a, x₀, hmax, hconst⟩
    let r : ℕ := min k M
    have hr_le_k : r ≤ k := min_le_left k M
    have hr_le_M : r ≤ M := min_le_right k M
    let a' : ZMod n → α := fun w => periodicSplice M a a (w + (-((r : ℕ) : ZMod n)))
    have hmax' : ∀ b, Φ b ≤ Φ a' := by
      have hsh := hΦ_shift (-((r : ℕ) : ZMod n)) (periodicSplice M a a)
      intro b
      rw [show a' = (fun u => periodicSplice M a a (u + (-((r : ℕ) : ZMod n)))) from rfl, hsh]
      exact hmax_splice a hmax b
    refine ⟨a', x₀, hmax', fun m hm => ?_⟩
    by_cases hmr : r ≤ m
    · set j : ℕ := m - r
      have hj_lt_r : j < r := by omega
      have hj_lt_M : j < M := lt_of_lt_of_le hj_lt_r hr_le_M
      have hm_eq : m = j + r := by omega
      have hw_eq : (m : ZMod n) + (-((r : ℕ) : ZMod n)) = (j : ZMod n) := by
        rw [hm_eq, Nat.cast_add]; ring
      dsimp only [a']
      rw [hw_eq]
      have hval : ((j : ℕ) : ZMod n).val = j := ZMod.val_natCast_of_lt (by omega)
      have hlt_val : ((j : ℕ) : ZMod n).val < M := by omega
      unfold periodicSplice
      simp only [hlt_val, ↓reduceIte]
      exact hconst j (lt_of_lt_of_le hj_lt_r hr_le_k)
    · set j : ℕ := r - 1 - m
      have hj_lt_r : j < r := by omega
      have hj_lt_M : j < M := lt_of_lt_of_le hj_lt_r hr_le_M
      have hr_eq : r = m + j + 1 := by omega
      have hw_eq : (m : ZMod n) + (-((r : ℕ) : ZMod n)) = -((j : ℕ) : ZMod n) - 1 := by
        rw [hr_eq]; push_cast; ring
      dsimp only [a']
      rw [hw_eq]
      have hj_val : ((j : ℕ) : ZMod n).val = j := ZMod.val_natCast_of_lt (by omega)
      have hnot_lt : ¬ (-((j : ℕ) : ZMod n) - 1).val < M := by
        intro hbad
        have h1 := (zmod_val_neg_sub_one_lt_iff heven ((j : ℕ) : ZMod n)).mp hbad
        rw [hj_val] at h1
        exact h1 hj_lt_M
      unfold periodicSplice
      simp only [hnot_lt, ↓reduceIte]
      have hi : -(-((j : ℕ) : ZMod n) - 1) - 1 = ((j : ℕ) : ZMod n) := by ring
      rw [hi]
      exact hconst j (lt_of_lt_of_le hj_lt_r hr_le_k)
  have hrun_seq : ∀ t : ℕ, HasRun (runSeq M t) := by
    intro t
    induction t with
    | zero => exact hrun0
    | succ t ih => exact hrun_double ih
  have hseq_M : runSeq M M = n := by
    have hle : M ≤ runSeq M (M - 1) := by
      have h1 := min_succ_le_runSeq hM (M - 1)
      rwa [show (M - 1) + 1 = M by omega, min_self] at h1
    have hstep : runSeq M M = 2 * min (runSeq M (M - 1)) M := by
      have harg : runSeq M M = runSeq M ((M - 1) + 1) := congrArg (runSeq M) (by omega)
      rw [harg]; rfl
    rw [hstep, min_eq_right hle]
    omega
  have hrun_n : HasRun n := hseq_M ▸ hrun_seq M
  rcases hrun_n with ⟨a_hom, x₀, hmax_hom, hconst_hom⟩
  have ha_hom_eq : a_hom = fun _ => x₀ := by
    funext u
    rw [← ZMod.natCast_zmod_val u]
    exact hconst_hom u.val (ZMod.val_lt u)
  have hΦ_le1 : Φ a₀ ≤ 1 := by
    calc Φ a₀ ≤ Φ a_hom := hmax_hom a₀
      _ = Φ (fun _ => x₀) := by rw [ha_hom_eq]
      _ = 1 := hΦ_const x₀
  dsimp only [Φ] at hΦ_le1
  exact (div_le_one (hD_pos a₀)).mp hΦ_le1

/-- Real specialization of `wilsonExpectationC_siteReflect_cauchy_schwarz`: for continuous
real observables `f, g : GaugeConfig N L → ℝ` supported on `IsClosedPosHalfLink M`,
`⟨(f ∘ Θ_site) * g⟩_β² ≤ ⟨(f ∘ Θ_site) * f⟩_β * ⟨(g ∘ Θ_site) * g⟩_β` for **every** `β : ℝ`
and `L 0 = 2 * M`. -/
private theorem wilsonExpectation_siteReflect_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {f g : GaugeConfig N L → ℝ}
    (hf_cont : Continuous f)
    (hf_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → f U₁ = f U₂)
    (hg_cont : Continuous g)
    (hg_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → g U₁ = g U₂) :
    (wilsonExpectation N L β (fun U => f (siteReflectConfig U) * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => f (siteReflectConfig U) * f U) *
        wilsonExpectation N L β (fun U => g (siteReflectConfig U) * g U) := by
  have hre_ofReal : ∀ (h : GaugeConfig N L → ℝ), Continuous h →
      (wilsonExpectationC N L β (fun U => (h U : ℂ))).re = wilsonExpectation N L β h := by
    intro h hh_cont
    unfold wilsonExpectationC wilsonExpectation
    rw [Complex.div_ofReal_re]
    congr 1
    have hcont : Continuous (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ) * (h U : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
        (Complex.continuous_ofReal.comp hh_cont)
    have hre_comm :
        (∫ U : GaugeConfig N L, (boltzmannWeight β U : ℂ) * (h U : ℂ) ∂(configHaar N L)).re =
          ∫ U : GaugeConfig N L, ((boltzmannWeight β U : ℂ) * (h U : ℂ)).re ∂(configHaar N L) :=
      (integral_re (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    rw [hre_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp [mul_comm]
  have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz (N := N) heven β
    (ι := Unit)
    (F := fun _ U => (f U : ℂ))
    (G := fun _ U => (g U : ℂ))
    (fun _ => Complex.continuous_ofReal.comp hf_cont)
    (fun _ => Complex.continuous_ofReal.comp hg_cont)
    (fun _ U₁ U₂ heq => congrArg Complex.ofReal (hf_supp U₁ U₂ heq))
    (fun _ U₁ U₂ heq => congrArg Complex.ofReal (hg_supp U₁ U₂ heq))
  simp only [Fintype.univ_punit, Finset.sum_singleton] at hcs
  have hprod : ∀ h₁ h₂ : GaugeConfig N L → ℝ,
      (fun U : GaugeConfig N L => star ((h₁ (siteReflectConfig U) : ℂ)) * (h₂ U : ℂ)) =
        fun U => ((h₁ (siteReflectConfig U) * h₂ U : ℝ) : ℂ) := by
    intro h₁ h₂; funext U
    simp
  rw [hprod f g, hprod f f, hprod g g,
    hre_ofReal (fun U => f (siteReflectConfig U) * f U)
      ((hf_cont.comp continuous_siteReflectConfig).mul hf_cont),
    hre_ofReal (fun U => g (siteReflectConfig U) * g U)
      ((hg_cont.comp continuous_siteReflectConfig).mul hg_cont)] at hcs
  have hre_le :
      (wilsonExpectation N L β (fun U => f (siteReflectConfig U) * g U)) ^ 2 ≤
        ‖wilsonExpectationC N L β (fun U => ((f (siteReflectConfig U) * g U : ℝ) : ℂ))‖ ^ 2 := by
    rw [← hre_ofReal (fun U => f (siteReflectConfig U) * g U)
      ((hf_cont.comp continuous_siteReflectConfig).mul hg_cont),
      ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact le_trans hre_le hcs

/-- Single-plane plaquette weight `w_label (f x)` on oriented coordinate plane `q` (`q.1.1 < q.1.2`)
and `0` on the remaining 5 coordinate planes. -/
def planePlaqWeight {L : Fin 4 → ℕ}
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) {α : Type*}
    (w_label : α → ℝ) (f : Site4D L → α) (p : Plaquette4D L) : ℝ :=
  if p.1.2 = q.1 then w_label (f p.1.1) else 0

private def evalSlice0 {L : Fin 4 → ℕ} {α : Type*}
    (a : ZMod (L 0) → (Site4D L → α)) (x : Site4D L) : α :=
  a (x 0) (Function.update x 0 0)

private theorem plaqWeightExp_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (w : Plaquette4D L → ℝ) (U : GaugeConfig N L) :
    plaqWeightExp w (siteReflectConfig U) =
      plaqWeightExp (fun p => w (reflectPlaquette p)) U := by
  let eRefl : Plaquette4D L ≃ Plaquette4D L :=
    { toFun := reflectPlaquette
      invFun := reflectPlaquette
      left_inv := reflectPlaquette_involutive
      right_inv := reflectPlaquette_involutive }
  unfold plaqWeightExp
  congr 1
  simp_rw [plaquetteHolonomy_siteReflectConfig_re_trace]
  exact Fintype.sum_equiv eRefl _ _ fun p => by
    simp only [eRefl, Equiv.coe_fn_mk, reflectPlaquette_involutive]

private theorem plaqWeightExp_congr_closedPosHalfLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {w : Plaquette4D L → ℝ}
    (hw_supp : ∀ p : Plaquette4D L, w p ≠ 0 → p.1.2.1 = 0 ∧ (p.1.1 0).val < M)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) :
    plaqWeightExp w U₁ = plaqWeightExp w U₂ := by
  unfold plaqWeightExp
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hwp : w p = 0
  · simp [hwp]
  · rcases hw_supp p hwp with ⟨hμ0, hltM⟩
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    dsimp only at hμ0 hltM
    subst hμ0
    have hν : ν ≠ 0 := ne_of_gt hlt
    have hc0 : IsClosedPosHalfLink M (x, 0) := by simp [IsClosedPosHalfLink, hltM]
    have hc1 : IsClosedPosHalfLink M (shiftSite x 0, ν) := by
      unfold IsClosedPosHalfLink
      simp only [hν, ↓reduceIte, shiftSite, Function.update_self]
      have hcast : x 0 + 1 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x 0)]
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    have hc2 : IsClosedPosHalfLink M (shiftSite x ν, 0) := by
      unfold IsClosedPosHalfLink
      simp [shiftSite, Function.update_of_ne (Ne.symm hν), hltM]
    have hc3 : IsClosedPosHalfLink M (x, ν) := by
      unfold IsClosedPosHalfLink
      simp only [hν, ↓reduceIte]; omega
    have hhol : plaquetteHolonomy U₁ ⟨(x, 0, ν), hlt⟩ =
        plaquetteHolonomy U₂ ⟨(x, 0, ν), hlt⟩ := by
      unfold plaquetteHolonomy
      dsimp only
      rw [heq _ hc0, heq _ hc1, heq _ hc2, heq _ hc3]
    rw [hhol]

private theorem zmod_sub_one_val_lt_iff {n M : ℕ} [NeZero n] (heven : n = 2 * M) (hM : 1 ≤ M)
    (t : ZMod n) :
    (t - 1).val < M ↔ (1 ≤ t.val ∧ t.val ≤ M) := by
  constructor
  · intro hlt
    have ht_eq : t = (((t - 1).val + 1 : ℕ) : ZMod n) := by
      calc t = (t - 1) + 1 := by ring
        _ = (((t - 1).val : ZMod n)) + 1 := by rw [ZMod.natCast_zmod_val]
        _ = (((t - 1).val + 1 : ℕ) : ZMod n) := by push_cast; ring
    rw [ht_eq, ZMod.val_natCast_of_lt (by omega)]
    omega
  · rintro ⟨h1, hle⟩
    have ht_eq : t - 1 = (((t.val - 1 : ℕ)) : ZMod n) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val t]
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [ht_eq, ZMod.val_natCast_of_lt (by omega)]
    omega

/-- Axis-`0` 1D periodic chessboard theorem for `planePlaqWeight`, combining OS site-hyperplane
reflection positivity (when `q.1.1 = 0`) and mid-plane link-hyperplane reflection positivity
(when `q.1.1 ≠ 0`) for arbitrary signed weights `w_label : α → ℝ`. -/
private theorem planePlaqExpect_chessboard_axis0 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 })
    {α : Type*} [Fintype α] (w_label : α → ℝ) (f : Site4D L → α) :
    (wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label f))) ^ (L 0) ≤
      ∏ t₀ : ZMod (L 0),
        wilsonExpectation N L β
          (plaqWeightExp (planePlaqWeight q w_label (fun x => f (Function.update x 0 t₀)))) := by
  have hM1 : 1 ≤ M := by omega
  let E₀ : (ZMod (L 0) → (Site4D L → α)) → ℝ := fun a =>
    wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label (evalSlice0 a)))
  have hE₀_pos : ∀ a, 0 < E₀ a := fun a =>
    wilsonExpectation_plaqWeightExp_pos β _
  have hE₀_shift : ∀ (s : ZMod (L 0)) (a : ZMod (L 0) → (Site4D L → α)),
      E₀ (fun u => a (u + s)) = E₀ a := by
    intro s a
    dsimp only [E₀]
    let z : Site4D L := Function.update 0 0 (-s)
    rw [← wilsonExpectation_configTranslate z β
      (plaqWeightExp (planePlaqWeight q w_label (evalSlice0 a)))]
    congr 1; funext U
    rw [plaqWeightExp_configTranslate]
    congr 1; funext p
    rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
    unfold planePlaqWeight evalSlice0
    change (if (μ, ν) = q.1 then _ else 0) = (if (μ, ν) = q.1 then _ else 0)
    by_cases hq : (μ, ν) = q.1
    · simp only [hq, ↓reduceIte]
      have ht0 : siteTranslate (-z) x 0 = x 0 + s := by
        simp [siteTranslate, z]
      have hupd : Function.update (siteTranslate (-z) x) 0 0 = Function.update x 0 0 := by
        funext ρ
        by_cases hρ : ρ = 0
        · subst hρ; simp
        · simp [Function.update_of_ne hρ, siteTranslate, z]
      dsimp only [plaquetteTranslateEquiv, Equiv.coe_fn_symm_mk]
      rw [ht0, hupd]
    · simp [hq]
  let a_f : ZMod (L 0) → (Site4D L → α) := fun t x => f (Function.update x 0 t)
  have heval_af : evalSlice0 a_f = f := by
    funext x
    unfold evalSlice0
    dsimp only [a_f]
    rw [Function.update_idem, Function.update_eq_self]
  have heval_const : ∀ t₀ : ZMod (L 0),
      evalSlice0 (fun _ => a_f t₀) = fun x => f (Function.update x 0 t₀) := by
    intro t₀; funext x
    unfold evalSlice0
    dsimp only [a_f]
    rw [Function.update_idem]
  by_cases hq0 : q.1.1 = 0
  · -- Case A (`q.1.1 = 0`): OS site-hyperplane reflection positivity
    have hE₀_cs : ∀ b c : ZMod (L 0) → (Site4D L → α),
        (E₀ (periodicSplice M b c)) ^ 2 ≤
          E₀ (periodicSplice M b b) * E₀ (periodicSplice M c c) := by
      intro b c
      let wHalf : (ZMod (L 0) → (Site4D L → α)) → Plaquette4D L → ℝ := fun d p =>
        if p.1.2 = q.1 ∧ (p.1.1 0).val < M then
          w_label (d (p.1.1 0) (Function.update p.1.1 0 0))
        else 0
      have hwHalf_supp : ∀ d p, wHalf d p ≠ 0 → p.1.2.1 = 0 ∧ (p.1.1 0).val < M := by
        intro d p hnz
        by_cases hc : p.1.2 = q.1 ∧ (p.1.1 0).val < M
        · exact ⟨by rw [hc.1, hq0], hc.2⟩
        · exfalso; exact hnz (by simp [wHalf, hc])
      have hprod_eq : ∀ d₁ d₂ : ZMod (L 0) → (Site4D L → α),
          (fun U : GaugeConfig N L =>
            plaqWeightExp (wHalf d₂) (siteReflectConfig U) * plaqWeightExp (wHalf d₁) U) =
          plaqWeightExp (planePlaqWeight q w_label (evalSlice0 (periodicSplice M d₁ d₂))) := by
        intro d₁ d₂; funext U
        rw [plaqWeightExp_siteReflectConfig, plaqWeightExp_mul]
        congr 1; funext p
        rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
        unfold planePlaqWeight evalSlice0 periodicSplice
        dsimp only [wHalf]
        by_cases hpq : (μ, ν) = q.1
        · have hμ0 : μ = 0 := by
            have := congrArg Prod.fst hpq; simpa [hq0] using this
          subst hμ0
          have hrefl : reflectPlaquette ⟨(x, 0, ν), hlt⟩ = ⟨(siteReflectShift x, 0, ν), hlt⟩ := by
            unfold reflectPlaquette; simp
          rw [hrefl]
          have hs0 : siteReflectShift x 0 = -x 0 - 1 := by simp [siteReflectShift]
          have hupd : Function.update (siteReflectShift x) 0 0 = Function.update x 0 0 := by
            funext ρ
            by_cases hρ : ρ = 0
            · subst hρ; simp
            · simp [Function.update_of_ne hρ, siteReflectShift]
          have hlt_iff : (-x 0 - 1).val < M ↔ ¬ (x 0).val < M :=
            zmod_val_neg_sub_one_lt_iff heven (x 0)
          simp only [hpq, true_and, hs0, hupd, hlt_iff]
          by_cases hxM : (x 0).val < M <;> simp [hxM]
        · have hrefl_plane : (reflectPlaquette ⟨(x, μ, ν), hlt⟩).1.2 = (μ, ν) := by
            unfold reflectPlaquette
            by_cases hμ0 : μ = 0 <;> simp [hμ0]
          simp [hpq, hrefl_plane]
      have hcs := wilsonExpectation_siteReflect_cauchy_schwarz (N := N) heven β
        (f := plaqWeightExp (wHalf c))
        (continuous_plaqWeightExp _)
        (fun U₁ U₂ heq => plaqWeightExp_congr_closedPosHalfLink heven (hwHalf_supp c) heq)
        (g := plaqWeightExp (wHalf b))
        (continuous_plaqWeightExp _)
        (fun U₁ U₂ heq => plaqWeightExp_congr_closedPosHalfLink heven (hwHalf_supp b) heq)
      rw [hprod_eq b c, hprod_eq c c, hprod_eq b b,
        mul_comm (E₀ (periodicSplice M c c)) (E₀ (periodicSplice M b b))] at hcs
      exact hcs
    have h1d := periodic_chessboard_1d heven hM1 E₀ hE₀_pos hE₀_shift hE₀_cs a_f
    dsimp only [E₀] at h1d
    rw [heval_af] at h1d
    refine le_trans h1d (le_of_eq ?_)
    refine Finset.prod_congr rfl fun t₀ _ => ?_
    rw [heval_const t₀]
  · -- Case B (`q.1.1 ≠ 0`): Mid-plane link-hyperplane reflection positivity via `u = t - 1`
    let E₁ : (ZMod (L 0) → (Site4D L → α)) → ℝ := fun a => E₀ (fun t => a (t - 1))
    have hE₁_pos : ∀ a, 0 < E₁ a := fun a => hE₀_pos _
    have hE₁_shift : ∀ (s : ZMod (L 0)) (a : ZMod (L 0) → (Site4D L → α)),
        E₁ (fun u => a (u + s)) = E₁ a := by
      intro s a
      dsimp only [E₁]
      have hfn : (fun t : ZMod (L 0) => a (t - 1 + s)) = fun t => a (t + s - 1) := by
        funext t; congr 1; ring
      rw [hfn, hE₀_shift s (fun t => a (t - 1))]
    have hE₁_cs : ∀ b c : ZMod (L 0) → (Site4D L → α),
        (E₁ (periodicSplice M b c)) ^ 2 ≤
          E₁ (periodicSplice M b b) * E₁ (periodicSplice M c c) := by
      intro b c
      let wLink : (ZMod (L 0) → (Site4D L → α)) → Plaquette4D L → ℝ := fun d p =>
        if p.1.2 = q.1 ∧ (1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ M) then
          w_label (d (p.1.1 0 - 1) (Function.update p.1.1 0 0))
        else 0
      have hwLink_supp : ∀ d p, wLink d p ≠ 0 → IsLinkPosPlaquette M p := by
        intro d p hnz
        by_cases hc : p.1.2 = q.1 ∧ (1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ M)
        · have hμ_ne : p.1.2.1 ≠ 0 := by rw [hc.1]; exact hq0
          unfold IsLinkPosPlaquette
          simp [hμ_ne, hc.2]
        · exfalso; exact hnz (by simp [wLink, hc])
      have hprod_eq : ∀ d₁ d₂ : ZMod (L 0) → (Site4D L → α),
          (fun U : GaugeConfig N L =>
            plaqWeightExp (wLink d₂) (linkReflectConfig U) * plaqWeightExp (wLink d₁) U) =
          plaqWeightExp (planePlaqWeight q w_label
            (evalSlice0 (fun t => periodicSplice M d₁ d₂ (t - 1)))) := by
        intro d₁ d₂; funext U
        rw [plaqWeightExp_linkReflectConfig, plaqWeightExp_mul]
        congr 1; funext p
        rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
        unfold planePlaqWeight evalSlice0 periodicSplice
        dsimp only [wLink]
        by_cases hpq : (μ, ν) = q.1
        · have hμ_ne : μ ≠ 0 := by
            have h1 : μ = q.1.1 := congrArg Prod.fst hpq
            rw [h1]; exact hq0
          have hrefl : linkReflectPlaquette ⟨(x, μ, ν), hlt⟩ = ⟨(linkReflectSite x, μ, ν), hlt⟩ := by
            rw [linkReflectPlaquette_apply]; simp [hμ_ne]
          rw [hrefl]
          have hs0 : linkReflectSite x 0 = 1 - x 0 := by
            simp [linkReflectSite, timeShiftSite, siteReflect]; ring
          have hupd : Function.update (linkReflectSite x) 0 0 = Function.update x 0 0 := by
            funext ρ
            by_cases hρ : ρ = 0
            · subst hρ; simp
            · simp [Function.update_of_ne hρ, linkReflectSite, timeShiftSite, siteReflect]
          have hsub_id : (1 - x 0) - 1 = -(x 0 - 1) - 1 := by ring
          have hpos_iff : (1 ≤ (x 0).val ∧ (x 0).val ≤ M) ↔ (x 0 - 1).val < M :=
            (zmod_sub_one_val_lt_iff heven hM1 (x 0)).symm
          have hrefl_iff : (1 ≤ (1 - x 0).val ∧ (1 - x 0).val ≤ M) ↔ ¬ (x 0 - 1).val < M := by
            rw [← zmod_sub_one_val_lt_iff heven hM1 (1 - x 0), hsub_id]
            exact zmod_val_neg_sub_one_lt_iff heven (x 0 - 1)
          simp only [hpq, true_and, hs0, hupd, hsub_id, hpos_iff, hrefl_iff]
          by_cases hxM : (x 0 - 1).val < M <;> simp [hxM]
        · have hrefl_plane : (linkReflectPlaquette ⟨(x, μ, ν), hlt⟩).1.2 = (μ, ν) := by
            rw [linkReflectPlaquette_apply]
            by_cases hμ0 : μ = 0 <;> simp [hμ0]
          simp [hpq, hrefl_plane]
      have hcs := wilsonExpectation_linkReflect_cauchy_schwarz (N := N) heven hM2 hβ
        (f := plaqWeightExp (wLink c))
        (continuous_plaqWeightExp _) (plaqWeightExp_gaugeTransform _)
        (fun U₁ U₂ heq => plaqWeightExp_congr_linkPosHalf heven hM2 (hwLink_supp c) heq)
        (g := plaqWeightExp (wLink b))
        (continuous_plaqWeightExp _) (plaqWeightExp_gaugeTransform _)
        (fun U₁ U₂ heq => plaqWeightExp_congr_linkPosHalf heven hM2 (hwLink_supp b) heq)
      rw [hprod_eq b c, hprod_eq c c, hprod_eq b b,
        mul_comm (E₁ (periodicSplice M c c)) (E₁ (periodicSplice M b b))] at hcs
      exact hcs
    have h1d := periodic_chessboard_1d heven hM1 E₁ hE₁_pos hE₁_shift hE₁_cs
      (fun u => a_f (u + 1))
    dsimp only [E₁, E₀] at h1d
    have hlhs : (fun t : ZMod (L 0) => a_f ((t - 1) + 1)) = a_f := by
      funext t; congr 1; ring
    rw [hlhs, heval_af] at h1d
    refine le_trans h1d ?_
    refine le_of_eq ?_
    refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (L 0))) _ _ fun u => ?_
    change wilsonExpectation N L β
        (plaqWeightExp (planePlaqWeight q w_label (evalSlice0 (fun _ => a_f (u + 1))))) =
      wilsonExpectation N L β
        (plaqWeightExp (planePlaqWeight q w_label (fun x => f (Function.update x 0 (u + 1)))))
    rw [heval_const (u + 1)]

private theorem permutePlaqPairFun_symm_eq_iff (σ : Equiv.Perm (Fin 4))
    (p_pair q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    (permutePlaqPairFun σ.symm p_pair).1 = q.1 ↔ p_pair.1 = (permutePlaqPairFun σ q).1 := by
  have hlinv : ∀ r : { r : Fin 4 × Fin 4 // r.1 < r.2 },
      permutePlaqPairFun σ (permutePlaqPairFun σ.symm r) = r := by
    intro ⟨⟨μ, ν⟩, hlt⟩
    ext1
    change (min (σ (min (σ.symm μ) (σ.symm ν))) (σ (max (σ.symm μ) (σ.symm ν))),
            max (σ (min (σ.symm μ) (σ.symm ν))) (σ (max (σ.symm μ) (σ.symm ν)))) = (μ, ν)
    have hne : σ.symm μ ≠ σ.symm ν := fun h => ne_of_lt hlt (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
        min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
        min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
  constructor
  · intro h
    have heq : permutePlaqPairFun σ.symm p_pair = q := Subtype.ext h
    rw [← heq, hlinv]
  · intro h
    have heq : p_pair = permutePlaqPairFun σ q := Subtype.ext h
    subst heq
    have hrinv : permutePlaqPairFun σ.symm (permutePlaqPairFun σ q) = q := by
      have := hlinv (permutePlaqPairFun σ q)
      exact (Subtype.ext_iff.mp (by
        have h2 := congrArg (permutePlaqPairFun σ.symm)
          (show permutePlaqPairFun σ (permutePlaqPairFun σ.symm (permutePlaqPairFun σ q)) =
            permutePlaqPairFun σ q from this)
        exact Subtype.ext (by
          rcases q with ⟨⟨μ, ν⟩, hlt⟩
          change (min (σ.symm (min (σ μ) (σ ν))) (σ.symm (max (σ μ) (σ ν))),
                  max (σ.symm (min (σ μ) (σ ν))) (σ.symm (max (σ μ) (σ ν)))) = (μ, ν)
          have hne : σ μ ≠ σ ν := fun h' => ne_of_lt hlt (σ.injective h')
          rcases lt_or_gt_of_ne hne with h1 | h2
          · simp [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
              min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          · simp [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2),
              min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]))) |> Subtype.ext
    rw [hrinv]

private theorem planePlaqWeight_comp_permutePlaquetteEquiv_symm {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4))
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) {α : Type*}
    (w_label : α → ℝ) (f : Site4D L → α) :
    (fun p' : Plaquette4D (permuteDim σ L) =>
      planePlaqWeight q w_label f ((permutePlaquetteEquiv σ L).symm p')) =
    planePlaqWeight (permutePlaqPairFun σ q) w_label
      (fun x' => f ((permuteSiteEquiv σ L).symm x')) := by
  funext p'
  unfold planePlaqWeight
  have hplane :
      (((permutePlaquetteEquiv σ L).symm p').1.2 = q.1) ↔
        (p'.1.2 = (permutePlaqPairFun σ q).1) :=
    permutePlaqPairFun_symm_eq_iff σ ⟨p'.1.2, p'.2⟩ q
  have hsite : ((permutePlaquetteEquiv σ L).symm p').1.1 =
      (permuteSiteEquiv σ L).symm p'.1.1 := rfl
  rw [hsite]
  by_cases hp : p'.1.2 = (permutePlaqPairFun σ q).1
  · have hpL : ((permutePlaquetteEquiv σ L).symm p').1.2 = q.1 := hplane.mpr hp
    simp only [hpL, hp, ↓reduceIte]
  · have hpL : ¬ (((permutePlaquetteEquiv σ L).symm p').1.2 = q.1) := fun h => hp (hplane.mp h)
    simp only [hpL, hp, ↓reduceIte]

private theorem permuteSiteEquiv_symm_update_zero {L : Fin 4 → ℕ}
    (σ : Equiv.Perm (Fin 4)) (x' : Site4D (permuteDim σ L))
    (t₀ : ZMod (L (σ.symm 0))) :
    (permuteSiteEquiv σ L).symm (Function.update x' 0 t₀) =
      Function.update ((permuteSiteEquiv σ L).symm x') (σ.symm 0) t₀ := by
  apply (permuteSiteEquiv σ L).injective
  rw [Equiv.apply_symm_apply]
  funext ν
  rw [permuteSiteEquiv_apply]
  by_cases hν : ν = 0
  · subst hν
    rw [Function.update_self, Function.update_self]
  · have hne : σ.symm ν ≠ σ.symm 0 := fun h => hν (σ.symm.injective h)
    rw [Function.update_of_ne hν, Function.update_of_ne hne]
    exact (congrFun ((permuteSiteEquiv σ L).apply_symm_apply x') ν).symm

/-- General-axis (`ρ : Fin 4`) 1D periodic chessboard theorem for `planePlaqWeight` via `S₄`
hypercubic transport from axis `0`. -/
private theorem planePlaqExpect_chessboard_axis {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (ρ : Fin 4) {M : ℕ} (heven : L ρ = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 })
    {α : Type*} [Fintype α] (w_label : α → ℝ) (f : Site4D L → α) :
    (wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label f))) ^ (L ρ) ≤
      ∏ t₀ : ZMod (L ρ),
        wilsonExpectation N L β
          (plaqWeightExp (planePlaqWeight q w_label (fun x => f (Function.update x ρ t₀)))) := by
  have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ.symm 0 = ρ := ⟨Equiv.swap 0 ρ, by simp⟩
  rcases hσ_ex with ⟨σ, rfl⟩
  have hpull : ∀ g : Site4D L → α,
      wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label g)) =
        wilsonExpectation N (permuteDim σ L) β
          (plaqWeightExp (planePlaqWeight (permutePlaqPairFun σ q) w_label
            (fun x' => g ((permuteSiteEquiv σ L).symm x')))) := by
    intro g
    rw [← wilsonExpectation_pullPermute σ β (plaqWeightExp (planePlaqWeight q w_label g))]
    congr 1; funext U'
    rw [plaqWeightExp_pullPermute, planePlaqWeight_comp_permutePlaquetteEquiv_symm]
  rw [hpull f]
  have h0 := planePlaqExpect_chessboard_axis0 (N := N) (L := permuteDim σ L)
    (heven : permuteDim σ L 0 = 2 * M) hM2 hβ (permutePlaqPairFun σ q) w_label
    (fun x' => f ((permuteSiteEquiv σ L).symm x'))
  refine le_trans h0 (le_of_eq ?_)
  refine Finset.prod_congr rfl fun t₀ _ => ?_
  rw [hpull (fun x => f (Function.update x (σ.symm 0) t₀))]
  congr 1; congr 1
  have hfn :
      (fun x' : Site4D (permuteDim σ L) =>
        f ((permuteSiteEquiv σ L).symm (Function.update x' 0 t₀))) =
      fun x' => f (Function.update ((permuteSiteEquiv σ L).symm x') (σ.symm 0) t₀) := by
    funext x'; rw [permuteSiteEquiv_symm_update_zero]
  rw [hfn]

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι)
    (A B : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (hle : ∀ i ∈ s, A i ≤ B i) :
    ∏ i ∈ s, A i ≤ ∏ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_nn : 0 ≤ A a := hA a (Finset.mem_insert_self a t)
      have ha_le : A a ≤ B a := hle a (Finset.mem_insert_self a t)
      have ht_nn : 0 ≤ ∏ i ∈ t, A i :=
        Finset.prod_nonneg fun i hi => hA i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul ha_le
        (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        ht_nn (le_trans ha_nn ha_le)

private theorem pow_prod_le_prod {ι : Type*} (s : Finset ι) (k : ℕ)
    (A : ι → ℝ) (B : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (hle : ∀ i ∈ s, (A i) ^ k ≤ B i) :
    (∏ i ∈ s, A i) ^ k ≤ ∏ i ∈ s, B i := by
  rw [← Finset.prod_pow]
  exact finset_prod_le_prod_real s (fun i => (A i) ^ k) B
    (fun i hi => pow_nonneg (hA i hi) k) hle

/-- **Exact 4D Periodic Reflection-Positivity Chessboard Theorem**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`, with **zero power-of-two `2^r`
restriction** on `M μ`), for every `N : ℕ`, every coupling `0 ≤ β`, every oriented coordinate
plane `q : { q : Fin 4 × Fin 4 // q.1 < q.2 }`, every finite label set `α`, **arbitrary signed /
inhomogeneous** weights `w_label : α → ℝ`, and every label configuration `f : Site4D L → α`,
`⟨exp(∑_x w_label(f(x)) (1 - Re Tr U_{x, q} / N))⟩_β ^ |Site4D L| ≤
  ∏_{y ∈ Site4D L} ⟨exp(w_label(f(y)) ∑_x (1 - Re Tr U_{x, q} / N))⟩_β`. -/
theorem planePlaqExpect_chessboard_4D {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 0 ≤ β)
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 })
    {α : Type*} [Fintype α] (w_label : α → ℝ) (f : Site4D L → α) :
    (wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label f))) ^
        (Fintype.card (Site4D L)) ≤
      ∏ y : Site4D L,
        wilsonExpectation N L β
          (plaqWeightExp (planePlaqWeight q w_label (fun _ => f y))) := by
  let E : (Site4D L → α) → ℝ := fun g =>
    wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_label g))
  have hE_nn : ∀ g, 0 ≤ E g := fun g => le_of_lt (wilsonExpectation_plaqWeightExp_pos β _)
  have hcard : Fintype.card (Site4D L) = ((L 0 * L 1) * L 2) * L 3 := by
    change Fintype.card ((μ : Fin 4) → ZMod (L μ)) = _
    rw [Fintype.card_pi]
    have hp : (∏ μ : Fin 4, Fintype.card (ZMod (L μ))) = ∏ μ : Fin 4, L μ :=
      Finset.prod_congr rfl fun μ _ => ZMod.card _
    rw [hp, Fin.prod_univ_four]
  have h0 : (E f) ^ (L 0) ≤
      ∏ t₀ : ZMod (L 0), E (fun x => f (Function.update x 0 t₀)) :=
    planePlaqExpect_chessboard_axis 0 (heven 0) (hM2 0) hβ q w_label f
  have h01 : (E f) ^ (L 0 * L 1) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1),
        E (fun x => f (Function.update (Function.update x 1 t₁) 0 t₀)) := by
    rw [pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg (hE_nn f) _) h0 (L 1))
      (pow_prod_le_prod Finset.univ (L 1) _ _ (fun _ _ => hE_nn _) fun t₀ _ =>
        planePlaqExpect_chessboard_axis 1 (heven 1) (hM2 1) hβ q w_label
          (fun x => f (Function.update x 0 t₀)))
  have h012 : (E f) ^ ((L 0 * L 1) * L 2) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2),
        E (fun x => f (Function.update (Function.update (Function.update x 2 t₂) 1 t₁) 0 t₀)) := by
    rw [pow_mul]
    refine le_trans (pow_le_pow_left₀ (pow_nonneg (hE_nn f) _) h01 (L 2)) ?_
    refine pow_prod_le_prod Finset.univ (L 2) _ _
      (fun _ _ => Finset.prod_nonneg fun _ _ => hE_nn _) fun t₀ _ => ?_
    exact pow_prod_le_prod Finset.univ (L 2) _ _ (fun _ _ => hE_nn _) fun t₁ _ =>
      planePlaqExpect_chessboard_axis 2 (heven 2) (hM2 2) hβ q w_label
        (fun x => f (Function.update (Function.update x 1 t₁) 0 t₀))
  have h0123 : (E f) ^ (((L 0 * L 1) * L 2) * L 3) ≤
      ∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2), ∏ t₃ : ZMod (L 3),
        E (fun x => f (Function.update (Function.update
          (Function.update (Function.update x 3 t₃) 2 t₂) 1 t₁) 0 t₀)) := by
    rw [pow_mul]
    refine le_trans (pow_le_pow_left₀ (pow_nonneg (hE_nn f) _) h012 (L 3)) ?_
    refine pow_prod_le_prod Finset.univ (L 3) _ _
      (fun _ _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hE_nn _)
      fun t₀ _ => ?_
    refine pow_prod_le_prod Finset.univ (L 3) _ _
      (fun _ _ => Finset.prod_nonneg fun _ _ => hE_nn _) fun t₁ _ => ?_
    exact pow_prod_le_prod Finset.univ (L 3) _ _ (fun _ _ => hE_nn _) fun t₂ _ =>
      planePlaqExpect_chessboard_axis 3 (heven 3) (hM2 3) hβ q w_label
        (fun x => f (Function.update (Function.update (Function.update x 2 t₂) 1 t₁) 0 t₀))
  change (E f) ^ (Fintype.card (Site4D L)) ≤ ∏ y : Site4D L, E (fun _ => f y)
  rw [hcard]
  refine le_trans h0123 (le_of_eq ?_)
  let eSite : (ZMod (L 0) × ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) ≃ Site4D L :=
    { toFun := fun ⟨t₀, t₁, t₂, t₃⟩ μ =>
        match μ with
        | ⟨0, _⟩ => t₀
        | ⟨1, _⟩ => t₁
        | ⟨2, _⟩ => t₂
        | ⟨3, _⟩ => t₃
      invFun := fun y => (y 0, y 1, y 2, y 3)
      left_inv := fun ⟨t₀, t₁, t₂, t₃⟩ => rfl
      right_inv := fun y => by
        funext μ; fin_cases μ <;> rfl }
  have hprod_equiv :
      (∏ t₀ : ZMod (L 0), ∏ t₁ : ZMod (L 1), ∏ t₂ : ZMod (L 2), ∏ t₃ : ZMod (L 3),
        E (fun _ => f (eSite (t₀, t₁, t₂, t₃)))) =
      ∏ y : Site4D L, E (fun _ => f y) := by
    rw [← Fintype.prod_equiv eSite
      (fun t => E (fun _ => f (eSite t)))
      (fun y => E (fun _ => f y)) (fun _ => rfl)]
    simp only [Fintype.prod_prod_type]
  rw [← hprod_equiv]
  refine Finset.prod_congr rfl fun t₀ _ => Finset.prod_congr rfl fun t₁ _ =>
    Finset.prod_congr rfl fun t₂ _ => Finset.prod_congr rfl fun t₃ _ => ?_
  congr 1; funext x; congr 1; funext μ
  fin_cases μ <;> rfl

/-! ## Section 2: Multi-Plaquette Kotecký–Preiss / Balaban Polymer Peierls Concentration & All-Order Joint Curvature Moments -/

/-- Every 2D coordinate plane `q` (`q.1.1 < q.1.2`) in 4D spacetime avoids at least one spatial
axis `i.succ ∈ {1, 2, 3}` (pigeonhole across 3 spatial axes and at most 2 in-plane axes). -/
private theorem exists_avoided_spatial_axis (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    ∃ i : Fin 3, q.1.1 ≠ i.succ ∧ q.1.2 ≠ i.succ := by
  rcases q with ⟨⟨μ, ν⟩, hlt⟩
  change ∃ i : Fin 3, μ ≠ i.succ ∧ ν ≠ i.succ
  revert hlt
  fin_cases μ <;> fin_cases ν <;> intro hlt
  · exact absurd hlt (by decide)
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact ⟨0, by decide, by decide⟩
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private theorem uniform_plane_plaqWeightExp_le_stage1 {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL2 : ∀ μ : Fin 4, 2 ≤ L μ)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 }) :
    wilsonExpectation N L β (plaqWeightExp (fun p => if p.1.2 = q.1 then γ else 0)) ≤
      Real.exp (stage1CancelRate N * (Fintype.card (Site4D L) : ℝ)) := by
  rcases exists_avoided_spatial_axis q with ⟨i, hq1, hq2⟩
  have hσ_ex : ∃ σ : Equiv.Perm (Fin 4), σ.symm 3 = i.succ := ⟨Equiv.swap 3 i.succ, by simp⟩
  rcases hσ_ex with ⟨σ, hσ3⟩
  let q' := permutePlaqPairFun σ q
  have hq'_ne3 : q'.1.2 ≠ 3 := by
    intro h3
    have hmax : max (σ q.1.1) (σ q.1.2) = 3 := h3
    have hor : σ q.1.1 = 3 ∨ σ q.1.2 = 3 := by
      rcases le_total (σ q.1.1) (σ q.1.2) with hle | hge
      · right; rwa [max_eq_right hle] at hmax
      · left; rwa [max_eq_left hge] at hmax
    rcases hor with h | h
    · exact hq1 (by rw [← hσ3, ← h, σ.symm_apply_apply])
    · exact hq2 (by rw [← hσ3, ← h, σ.symm_apply_apply])
  rw [← wilsonExpectation_pullPermute σ β
    (plaqWeightExp (fun p => if p.1.2 = q.1 then γ else 0))]
  have hrew :
      (fun U' : GaugeConfig N (permuteDim σ L) =>
        plaqWeightExp (fun p => if p.1.2 = q.1 then γ else 0) (pullPermute N L σ U')) =
      plaqWeightExp (fun p' : Plaquette4D (permuteDim σ L) => if p'.1.2 = q'.1 then γ else 0) := by
    funext U'
    rw [plaqWeightExp_pullPermute]
    have h := planePlaqWeight_comp_permutePlaquetteEquiv_symm (L := L) σ q
      (fun _ : Unit => γ) (fun _ => ())
    exact congrFun (congrArg (plaqWeightExp (N := N)) h) U'
  rw [hrew]
  have hcard : Fintype.card (Site4D (permuteDim σ L)) = Fintype.card (Site4D L) :=
    Fintype.card_congr (permuteSiteEquiv σ L).symm
  rw [← hcard]
  refine wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 hN
    (fun μ => hL2 (σ.symm μ)) hβ
    (by rw [hσ3]; exact hlogLs i)
    _ (fun p' => by split_ifs <;> linarith)
    (fun p' => by split_ifs <;> linarith)
    (fun p' hnz => ?_)
  by_cases hp : p'.1.2 = q'.1
  · rw [hp]; exact hq'_ne3
  · exfalso; exact hnz (by simp [hp])

/-- **Exact-Exponent Single-Plane Polymer Peierls Exponential Concentration**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with spatial
logarithmic extent `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (and **arbitrary** even temporal
extent `L 0 ≥ 4` with zero `Real.log β ≤ L 0` hypothesis!), every single-plane plaquette polymer
`Γ : Finset (Plaquette4D L)` (`∀ p ∈ Γ, p.1.2 = q.1`) and weight `0 ≤ γ ≤ β` satisfies
`⟨exp(γ ∑_{p ∈ Γ} (1 - Re Tr(U_p) / N))⟩_β ≤ exp(stage1CancelRate N * |Γ|)`,
sharpening the single-plaquette `balabanPeierlsConst` exponent by `441 / 16 = 27.5625×` and
extending cleanly to arbitrary multi-plaquette polymers in plane `q`. -/
theorem singlePlane_polymer_peierls_exp_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ0 : 0 ≤ γ) (hγβ : γ ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (q : { q : Fin 4 × Fin 4 // q.1 < q.2 })
    (Γ : Finset (Plaquette4D L)) (hΓ_plane : ∀ p ∈ Γ, p.1.2 = q.1) :
    wilsonExpectation N L β
        (plaqWeightExp (fun p => if p ∈ Γ then γ else 0)) ≤
      Real.exp (stage1CancelRate N * (Γ.card : ℝ)) := by
  classical
  have hβ_nn : 0 ≤ β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let S_sites : Finset (Site4D L) := Γ.image (fun p => p.1.1)
  have hS_card : S_sites.card = Γ.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hsite => ?_
    ext1
    exact Prod.ext hsite ((hΓ_plane p₁ hp₁).trans (hΓ_plane p₂ hp₂).symm)
  let w_site : Site4D L → ℝ := fun x => if x ∈ S_sites then γ else 0
  have hw_eq : (fun p : Plaquette4D L => if p ∈ Γ then γ else 0) =
      planePlaqWeight q w_site id := by
    funext p
    unfold planePlaqWeight
    dsimp only [w_site, id]
    by_cases hp : p ∈ Γ
    · have hmem : p.1.1 ∈ S_sites := Finset.mem_image_of_mem _ hp
      simp [hp, hΓ_plane p hp, hmem]
    · by_cases hpq : p.1.2 = q.1
      · have hnot : p.1.1 ∉ S_sites := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨p', hp', hsite⟩
          have hp_eq : p' = p := by
            ext1; exact Prod.ext hsite ((hΓ_plane p' hp').trans hpq.symm)
          exact hp (hp_eq ▸ hp')
        simp [hp, hpq, hnot]
      · simp [hp, hpq]
  rw [hw_eq, ← hS_card]
  set V : ℕ := Fintype.card (Site4D L)
  have hV_pos : 0 < V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hchess := planePlaqExpect_chessboard_4D (N := N) heven hM2 hβ_nn q w_site id
  have hfactor : ∀ y : Site4D L,
      wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_site (fun _ => y))) ≤
        if y ∈ S_sites then Real.exp (stage1CancelRate N * (V : ℝ)) else 1 := by
    intro y
    by_cases hy : y ∈ S_sites
    · simp only [hy, ↓reduceIte]
      have hfn : planePlaqWeight q w_site (fun _ => y) =
          fun p : Plaquette4D L => if p.1.2 = q.1 then γ else 0 := by
        funext p; unfold planePlaqWeight; simp [w_site, hy]
      rw [hfn]
      exact uniform_plane_plaqWeightExp_le_stage1 hN hL2 hβ hγ0 hγβ hlogLs q
    · simp only [hy, ↓reduceIte]
      have hfn : planePlaqWeight (L := L) q w_site (fun _ => y) =
          fun _ : Plaquette4D L => (0 : ℝ) := by
        funext p; unfold planePlaqWeight; simp [w_site, hy]
      rw [hfn]
      have h1 : plaqWeightExp (N := N) (fun _ : Plaquette4D L => (0 : ℝ)) = fun _ => 1 := by
        funext U; exact plaqWeightExp_zero U
      rw [h1, wilsonExpectation_const]
  have hprod_le :
      (∏ y : Site4D L,
        wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_site (fun _ => y)))) ≤
      (Real.exp (stage1CancelRate N * (S_sites.card : ℝ))) ^ V := by
    calc (∏ y : Site4D L,
            wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_site (fun _ => y))))
        ≤ ∏ y : Site4D L,
            (if y ∈ S_sites then Real.exp (stage1CancelRate N * (V : ℝ)) else 1) :=
          finset_prod_le_prod_real Finset.univ _ _
            (fun y _ => le_of_lt (wilsonExpectation_plaqWeightExp_pos β _))
            (fun y _ => hfactor y)
      _ = (Real.exp (stage1CancelRate N * (V : ℝ))) ^ S_sites.card := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
            Finset.univ_inter, Finset.prod_const]
      _ = (Real.exp (stage1CancelRate N * (S_sites.card : ℝ))) ^ V := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1; ring
  have hpow_le :
      (wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q w_site id))) ^ V ≤
        (Real.exp (stage1CancelRate N * (S_sites.card : ℝ))) ^ V :=
    le_trans hchess hprod_le
  exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hV_pos)
    (le_of_lt (Real.exp_pos _)) hpow_le

/-- Elementary 6-term AM-GM inequality `6 * ∏_{i : Fin 6} x i ≤ ∑_{i : Fin 6} (x i) ^ 6` for
nonnegative reals (proved purely polynomially with zero `Real.rpow`). -/
private theorem six_mul_prod_le_sum_pow_six (x : Fin 6 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    6 * (∏ i : Fin 6, x i) ≤ ∑ i : Fin 6, (x i) ^ 6 := by
  have h3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    intro a b c ha hb hc
    have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
        ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) / 2 := by ring
    have hnn : 0 ≤ ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
    linarith
  have habc := h3 (x 0 * x 1) (x 2 * x 3) (x 4 * x 5)
    (mul_nonneg (hx 0) (hx 1)) (mul_nonneg (hx 2) (hx 3)) (mul_nonneg (hx 4) (hx 5))
  have hp01 : 2 * ((x 0) ^ 3 * (x 1) ^ 3) ≤ (x 0) ^ 6 + (x 1) ^ 6 := by
    have := sq_nonneg ((x 0) ^ 3 - (x 1) ^ 3); nlinarith
  have hp23 : 2 * ((x 2) ^ 3 * (x 3) ^ 3) ≤ (x 2) ^ 6 + (x 3) ^ 6 := by
    have := sq_nonneg ((x 2) ^ 3 - (x 3) ^ 3); nlinarith
  have hp45 : 2 * ((x 4) ^ 3 * (x 5) ^ 3) ≤ (x 4) ^ 6 + (x 5) ^ 6 := by
    have := sq_nonneg ((x 4) ^ 3 - (x 5) ^ 3); nlinarith
  rw [Fin.prod_univ_six, Fin.sum_univ_six]
  nlinarith

/-- Six-factor Wilson Gibbs Hölder inequality (free of `Real.rpow`): if each nonnegative continuous
factor `F i` (`i : Fin 6`) satisfies `⟨(F i)^6⟩_β ≤ (B i)^6` (`0 < B i`), then
`⟨∏_{i : Fin 6} F i⟩_β ≤ ∏_{i : Fin 6} B i`. -/
private theorem six_factor_wilsonExpectation_holder {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (F : Fin 6 → GaugeConfig N L → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hF_nn : ∀ i U, 0 ≤ F i U)
    (B : Fin 6 → ℝ) (hB_pos : ∀ i, 0 < B i)
    (hB_bound : ∀ i, wilsonExpectation N L β (fun U => (F i U) ^ 6) ≤ (B i) ^ 6) :
    wilsonExpectation N L β (fun U => ∏ i : Fin 6, F i U) ≤ ∏ i : Fin 6, B i := by
  have hprodB_pos : 0 < ∏ i : Fin 6, B i := Finset.prod_pos fun i _ => hB_pos i
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hpt : ∀ U : GaugeConfig N L,
      (∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i) ≤
        (1 / 6 : ℝ) * ∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6 := by
    intro U
    rw [← Finset.prod_div_distrib]
    have hamgm := six_mul_prod_le_sum_pow_six (fun i => F i U / B i)
      (fun i => div_nonneg (hF_nn i U) (le_of_lt (hB_pos i)))
    simp_rw [div_pow] at hamgm
    linarith
  have hcont_lhs : Continuous (fun U : GaugeConfig N L =>
      ((∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i)) * boltzmannWeight β U) :=
    ((continuous_finsetProd Finset.univ fun i _ => hF_cont i).div_const _).mul
      (continuous_boltzmannWeight β)
  have hcont_rhs : Continuous (fun U : GaugeConfig N L =>
      ((1 / 6 : ℝ) * ∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6) * boltzmannWeight β U) :=
    (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ => ((hF_cont i).pow 6).div_const _)).mul
      (continuous_boltzmannWeight β)
  have hint_le :
      wilsonExpectation N L β (fun U => (∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i)) ≤
        wilsonExpectation N L β
          (fun U => (1 / 6 : ℝ) * ∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6) := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono
      (hcont_lhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  have hlhs_eq :
      wilsonExpectation N L β (fun U => (∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i)) =
        wilsonExpectation N L β (fun U => ∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i) := by
    have hfn : (fun U : GaugeConfig N L => (∏ i : Fin 6, F i U) / (∏ i : Fin 6, B i)) =
        fun U => ((∏ i : Fin 6, B i)⁻¹) * (∏ i : Fin 6, F i U) := by
      funext U; ring
    rw [hfn, wilsonExpectation_const_mul, inv_mul_eq_div]
  have hrhs_le :
      wilsonExpectation N L β (fun U => (1 / 6 : ℝ) * ∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6) ≤ 1 := by
    rw [wilsonExpectation_const_mul]
    have hsum_eq :
        wilsonExpectation N L β (fun U => ∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6) =
          ∑ i : Fin 6, wilsonExpectation N L β (fun U => (F i U) ^ 6) / (B i) ^ 6 := by
      unfold wilsonExpectation
      have hfn : (fun U : GaugeConfig N L =>
          (∑ i : Fin 6, (F i U) ^ 6 / (B i) ^ 6) * boltzmannWeight β U) =
          fun U => ∑ i : Fin 6, (((B i) ^ 6)⁻¹ * ((F i U) ^ 6 * boltzmannWeight β U)) := by
        funext U
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn, integral_finsetSum Finset.univ fun i _ => by
        exact (continuous_const.mul (((hF_cont i).pow 6).mul
          (continuous_boltzmannWeight β))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]
      ring
    rw [hsum_eq]
    have h6 : ∑ i : Fin 6, wilsonExpectation N L β (fun U => (F i U) ^ 6) / (B i) ^ 6 ≤ 6 := by
      calc ∑ i : Fin 6, wilsonExpectation N L β (fun U => (F i U) ^ 6) / (B i) ^ 6
          ≤ ∑ _i : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              (div_le_one (pow_pos (hB_pos i) 6)).mpr (hB_bound i)
        _ = 6 := by simp
    linarith
  rw [hlhs_eq] at hint_le
  exact (div_le_one hprodB_pos).mp (le_trans hint_le hrhs_le)

private def plaqPlaneToFin (p : Fin 4 × Fin 4) : Fin 6 :=
  if p = (0, 1) then 0
  else if p = (0, 2) then 1
  else if p = (0, 3) then 2
  else if p = (1, 2) then 3
  else if p = (1, 3) then 4
  else 5

private def plaqFinToPlane : Fin 6 → { q : Fin 4 × Fin 4 // q.1 < q.2 }
  | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
  | ⟨5, _⟩ => ⟨(2, 3), by decide⟩

private def plaqPlaneEquivFin6 : Fin 6 ≃ { q : Fin 4 × Fin 4 // q.1 < q.2 } where
  toFun := plaqFinToPlane
  invFun q := plaqPlaneToFin q.1
  left_inv i := by fin_cases i <;> decide
  right_inv q := by
    rcases q with ⟨⟨μ, ν⟩, hlt⟩
    apply Subtype.ext
    have hvalid : μ < ν → (plaqFinToPlane (plaqPlaneToFin (μ, ν))).1 = (μ, ν) := by
      fin_cases μ <;> fin_cases ν <;> decide
    exact hvalid hlt

/-- **Multi-Plaquette Kotecký–Preiss / Balaban Polymer Peierls Exponential Concentration**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with spatial
logarithmic extent `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (and **arbitrary** even temporal
extent `L 0 ≥ 4`), **every** finite plaquette polymer `Γ : Finset (Plaquette4D L)` (of arbitrary
geometry across all 6 spacetime planes) and every weight `0 ≤ γ ≤ β / 6` satisfies
`⟨exp(γ ∑_{p ∈ Γ} (1 - Re Tr(U_p) / N))⟩_β ≤ exp((stage1CancelRate N / 6) * |Γ|)`. -/
theorem polymer_largeField_peierls_exp_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β γ : ℝ} (hβ : 1 ≤ β) (hγ0 : 0 ≤ γ) (hγ6 : γ ≤ β / 6)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (Γ : Finset (Plaquette4D L)) :
    wilsonExpectation N L β
        (plaqWeightExp (fun p => if p ∈ Γ then γ else 0)) ≤
      Real.exp ((stage1CancelRate N / 6) * (Γ.card : ℝ)) := by
  classical
  let Γi : Fin 6 → Finset (Plaquette4D L) := fun i =>
    Γ.filter (fun p => p.1.2 = (plaqPlaneEquivFin6 i).1)
  have hpart_card : (∑ i : Fin 6, ((Γi i).card : ℝ)) = (Γ.card : ℝ) := by
    have hnat : (∑ i : Fin 6, (Γi i).card) = Γ.card := by
      have hdisj : (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint Γi := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro p hpi hpj
        have hi := (Finset.mem_filter.mp hpi).2
        have hj := (Finset.mem_filter.mp hpj).2
        exact hij (plaqPlaneEquivFin6.injective (Subtype.ext (hi.symm.trans hj)))
      have hbi : Finset.univ.biUnion Γi = Γ := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Γi, Finset.mem_filter]
        refine ⟨fun ⟨_, hp, _⟩ => hp, fun hp => ?_⟩
        refine ⟨plaqPlaneEquivFin6.symm ⟨p.1.2, p.2⟩, hp, ?_⟩
        rw [Equiv.apply_symm_apply]
      rw [← hbi, Finset.card_biUnion hdisj]
    exact_mod_cast hnat
  let F : Fin 6 → GaugeConfig N L → ℝ := fun i =>
    plaqWeightExp (fun p => if p ∈ Γi i then γ else 0)
  have hprod_F : (fun U : GaugeConfig N L => ∏ i : Fin 6, F i U) =
      plaqWeightExp (fun p => if p ∈ Γ then γ else 0) := by
    funext U
    dsimp only [F]
    unfold plaqWeightExp
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    by_cases hp : p ∈ Γ
    · let i₀ : Fin 6 := plaqPlaneEquivFin6.symm ⟨p.1.2, p.2⟩
      rw [Finset.sum_eq_single i₀]
      · have hmem : p ∈ Γi i₀ := by
          simp only [Γi, Finset.mem_filter, hp, true_and, i₀, Equiv.apply_symm_apply]
        simp [hp, hmem]
      · intro i _ hne
        have hnot : p ∉ Γi i := by
          intro hmem
          have hq := (Finset.mem_filter.mp hmem).2
          have : plaqPlaneEquivFin6 i = ⟨p.1.2, p.2⟩ := Subtype.ext hq.symm
          exact hne (by dsimp only [i₀]; rw [← this, Equiv.symm_apply_apply])
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : p ∉ Γi i := fun hmem => hp (Finset.mem_filter.mp hmem).1
      simp [hnot]
  let B : Fin 6 → ℝ := fun i => Real.exp ((stage1CancelRate N / 6) * ((Γi i).card : ℝ))
  have hB_bound : ∀ i : Fin 6,
      wilsonExpectation N L β (fun U => (F i U) ^ 6) ≤ (B i) ^ 6 := by
    intro i
    have hF6 : (fun U : GaugeConfig N L => (F i U) ^ 6) =
        plaqWeightExp (fun p => if p ∈ Γi i then 6 * γ else 0) := by
      funext U
      dsimp only [F]
      unfold plaqWeightExp
      rw [← Real.exp_nat_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p ∈ Γi i
      · simp [hp]; ring
      · simp [hp]
    have hB6 : (B i) ^ 6 = Real.exp (stage1CancelRate N * ((Γi i).card : ℝ)) := by
      dsimp only [B]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hF6, hB6]
    exact singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (by linarith) (by linarith) hlogLs
      (plaqPlaneEquivFin6 i) (Γi i) (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [← hprod_F]
  have hhold := six_factor_wilsonExpectation_holder (N := N) β F
    (fun _ => continuous_plaqWeightExp _)
    (fun _ U => le_of_lt (plaqWeightExp_pos _ U))
    B (fun _ => Real.exp_pos _) hB_bound
  refine le_trans hhold (le_of_eq ?_)
  dsimp only [B]
  rw [← Real.exp_sum, ← Finset.mul_sum, hpart_card]

/-- Normalized 4D Wilson Gibbs probability `ℙ_{N, L, β}(E)` of a configuration event `E`. -/
noncomputable def wilsonProb (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (E : Set (GaugeConfig N L)) : ℝ :=
  (∫ U in E, boltzmannWeight β U ∂(configHaar N L)) / partitionFunction N L β

/-- Simultaneous large-field polymer event `{U | ∀ p ∈ Γ, δ ≤ 1 - Re Tr(U_p) / N}`. -/
def largeFieldPolymerEvent (N : ℕ) {L : Fin 4 → ℕ}
    (Γ : Finset (Plaquette4D L)) (δ : ℝ) : Set (GaugeConfig N L) :=
  {U : GaugeConfig N L | ∀ p ∈ Γ, δ ≤ 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)}

private theorem measurableSet_largeFieldPolymerEvent (N : ℕ) {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)]
    (Γ : Finset (Plaquette4D L)) (δ : ℝ) :
    MeasurableSet (largeFieldPolymerEvent N Γ δ) := by
  classical
  induction Γ using Finset.induction_on with
  | empty =>
      have heq : largeFieldPolymerEvent N (∅ : Finset (Plaquette4D L)) δ = Set.univ := by
        ext U; simp [largeFieldPolymerEvent]
      rw [heq]
      exact MeasurableSet.univ
  | @insert p s _hp ih =>
      have heq : largeFieldPolymerEvent N (insert p s) δ =
          {U : GaugeConfig N L | δ ≤ 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)} ∩
            largeFieldPolymerEvent N s δ := by
        ext U
        change (∀ q ∈ insert p s, _) ↔
          (δ ≤ 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ∧ (∀ q ∈ s, _)
        exact ⟨fun h => ⟨h p (Finset.mem_insert_self p s),
            fun q hq => h q (Finset.mem_insert_of_mem hq)⟩,
          fun ⟨hp_u, hs_u⟩ q hq => by
            rcases Finset.mem_insert.mp hq with rfl | hqs
            · exact hp_u
            · exact hs_u q hqs⟩
      rw [heq]
      have hcont : Continuous (fun U : GaugeConfig N L =>
          1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
        continuous_const.sub
          ((Complex.continuous_re.comp
            (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _)
      exact (isClosed_le continuous_const hcont).measurableSet.inter ih

/-- **Kotecký–Preiss / Balaban Simultaneous Large-Field Polymer Probability Bound**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with
`∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (`N ≥ 2`), for **every** plaquette polymer
`Γ : Finset (Plaquette4D L)` and threshold `δ : ℝ`,
`wilsonProb N L β (largeFieldPolymerEvent N Γ δ) ≤ (exp((stage1CancelRate N - β * δ) / 6)) ^ |Γ|`. -/
theorem polymer_largeField_simultaneous_prob_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (Γ : Finset (Plaquette4D L)) (δ : ℝ) :
    wilsonProb N L β (largeFieldPolymerEvent N Γ δ) ≤
      (Real.exp ((stage1CancelRate N - β * δ) / 6)) ^ Γ.card := by
  classical
  have hβ_nn : 0 ≤ β := by linarith
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hmeas := measurableSet_largeFieldPolymerEvent N Γ δ
  let wΓ : Plaquette4D L → ℝ := fun p => if p ∈ Γ then β / 6 else 0
  unfold wilsonProb
  rw [← integral_indicator hmeas]
  have hdom_cont : Continuous (fun U : GaugeConfig N L =>
      Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) *
        (plaqWeightExp wΓ U * boltzmannWeight β U)) :=
    continuous_const.mul ((continuous_plaqWeightExp wΓ).mul (continuous_boltzmannWeight β))
  have hpt : ∀ U : GaugeConfig N L,
      (largeFieldPolymerEvent N Γ δ).indicator (boltzmannWeight β) U ≤
        Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) *
          (plaqWeightExp wΓ U * boltzmannWeight β U) := by
    intro U
    by_cases hU : U ∈ largeFieldPolymerEvent N Γ δ
    · rw [Set.indicator_of_mem hU]
      have hsum_ge :
          (β * δ / 6) * (Γ.card : ℝ) ≤
            ∑ p : Plaquette4D L,
              wΓ p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        have h1 :
            (∑ p : Plaquette4D L,
              wΓ p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
            ∑ p ∈ Γ, (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
          dsimp only [wΓ]
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1]
        calc (β * δ / 6) * (Γ.card : ℝ)
            = ∑ _p ∈ Γ, (β / 6) * δ := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ p ∈ Γ, (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
              Finset.sum_le_sum fun p hp =>
                mul_le_mul_of_nonneg_left (hU p hp) (by positivity)
      have hexp1 : (1 : ℝ) ≤ Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) * plaqWeightExp wΓ U := by
        unfold plaqWeightExp
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc boltzmannWeight β U
          = 1 * boltzmannWeight β U := (one_mul _).symm
        _ ≤ (Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) * plaqWeightExp wΓ U) *
              boltzmannWeight β U :=
            mul_le_mul_of_nonneg_right hexp1 (le_of_lt (boltzmannWeight_pos β U))
        _ = Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) *
              (plaqWeightExp wΓ U * boltzmannWeight β U) := by ring
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (mul_nonneg (le_of_lt (plaqWeightExp_pos _ U)) (le_of_lt (boltzmannWeight_pos β U)))
  have hint_le :
      (∫ U, (largeFieldPolymerEvent N Γ δ).indicator (boltzmannWeight β) U ∂(configHaar N L)) /
          partitionFunction N L β ≤
        Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) *
          wilsonExpectation N L β (plaqWeightExp wΓ) := by
    have hmono := integral_mono
      (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _)).indicator hmeas)
      (hdom_cont.integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))
      hpt
    rw [integral_const_mul] at hmono
    unfold wilsonExpectation
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmono (le_of_lt hZ_pos)
  refine le_trans hint_le ?_
  have hpeierls := polymer_largeField_peierls_exp_le hN heven hM2 hβ (by positivity) (le_refl _)
    hlogLs Γ
  calc Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) * wilsonExpectation N L β (plaqWeightExp wΓ)
      ≤ Real.exp (-((β * δ / 6) * (Γ.card : ℝ))) *
          Real.exp ((stage1CancelRate N / 6) * (Γ.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _))
    _ = (Real.exp ((stage1CancelRate N - β * δ) / 6)) ^ Γ.card := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1; ring

/-- **All-Order Joint Multi-Plaquette Frobenius Curvature Moment Scaling**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with
`∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (`N ≥ 2`), for **every** finite plaquette set
`Γ : Finset (Plaquette4D L)` and **every** integer moment order `k : ℕ`,
`⟨∏_{p ∈ Γ} ‖U_p - I_N‖_F^{2 k}⟩_β ≤ (k! * exp(stage1CancelRate N / 6)) ^ |Γ| * (12 N / β) ^ (k |Γ|)`,
establishing joint perturbative `O_N(β^{-k |Γ|})` curvature moment scaling non-perturbatively
with factorial moment growth `(k!) ^ |Γ|`. -/
theorem joint_plaquette_frobNormSq_moment_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (Γ : Finset (Plaquette4D L)) (k : ℕ) :
    wilsonExpectation N L β
        (fun U => ∏ p ∈ Γ, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) ≤
      ((k.factorial : ℝ) * Real.exp (stage1CancelRate N / 6)) ^ Γ.card *
        ((12 * (N : ℝ)) / β) ^ (k * Γ.card) := by
  classical
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let wΓ : Plaquette4D L → ℝ := fun p => if p ∈ Γ then β / 6 else 0
  let scale : ℝ := (β / (12 * (N : ℝ))) ^ (k * Γ.card)
  have hscale_pos : 0 < scale := pow_pos (by positivity) _
  have hpt : ∀ U : GaugeConfig N L,
      scale * (∏ p ∈ Γ, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) ≤
        ((k.factorial : ℝ) ^ Γ.card) * plaqWeightExp wΓ U := by
    intro U
    have hfactor : ∀ p ∈ Γ,
        ((β / (12 * (N : ℝ))) ^ k) * (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k ≤
          (k.factorial : ℝ) *
            Real.exp ((β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
      intro p _
      have hunit : (plaquetteHolonomy U p).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1
      have hfrob := frobNormSq_sub_one_of_mem_unitaryGroup hunit
      set t : ℝ := (β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))
      have ht_eq : (β / (12 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1) = t := by
        dsimp only [t]
        rw [hfrob]
        field_simp [ne_of_gt hNr_pos]
        ring
      have hfrob_nn : 0 ≤ frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        unfold frobNormSq
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have ht_nn : 0 ≤ t := by rw [← ht_eq]; exact mul_nonneg (by positivity) hfrob_nn
      rw [← mul_pow, ht_eq]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpow := Real.pow_div_factorial_le_exp t ht_nn k
      calc t ^ k = (t ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) := by
            rw [div_mul_cancel₀ _ (ne_of_gt hfac_pos)]
        _ ≤ Real.exp t * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (le_of_lt hfac_pos)
        _ = (k.factorial : ℝ) * Real.exp t := mul_comm _ _
    have hprod_lhs :
        scale * (∏ p ∈ Γ, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) =
          ∏ p ∈ Γ, (((β / (12 * (N : ℝ))) ^ k) *
            (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) := by
      symm
      dsimp only [scale]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm]
    have hprod_rhs :
        (∏ p ∈ Γ, ((k.factorial : ℝ) *
          Real.exp ((β / 6) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))))) =
        ((k.factorial : ℝ) ^ Γ.card) * plaqWeightExp wΓ U := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      congr 1
      unfold plaqWeightExp
      congr 1
      dsimp only [wΓ]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hprod_lhs, ← hprod_rhs]
    exact finset_prod_le_prod_real Γ _ _
      (fun p _ => mul_nonneg (by positivity) (pow_nonneg (by
        unfold frobNormSq
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) k))
      hfactor
  have hcont_frob : ∀ p : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) := by
    intro p
    have hbase : Continuous (fun U : GaugeConfig N L =>
        frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      have hunit_eq : (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          fun U => 2 * ((N : ℝ) - (plaquetteHolonomy U p).1.trace.re) := by
        funext U
        exact frobNormSq_sub_one_of_mem_unitaryGroup
          (Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1
      rw [hunit_eq]
      exact continuous_const.mul (continuous_const.sub
        (Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)))
    exact hbase.pow k
  have hexpect_le :
      scale * wilsonExpectation N L β
          (fun U => ∏ p ∈ Γ, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) ≤
        ((k.factorial : ℝ) ^ Γ.card) * wilsonExpectation N L β (plaqWeightExp wΓ) := by
    rw [← wilsonExpectation_const_mul, ← wilsonExpectation_const_mul]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    have hc1 : Continuous (fun U : GaugeConfig N L =>
        (scale * ∏ p ∈ Γ, (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ k) *
          boltzmannWeight β U) :=
      (continuous_const.mul (continuous_finsetProd Γ fun p _ => hcont_frob p)).mul
        (continuous_boltzmannWeight β)
    have hc2 : Continuous (fun U : GaugeConfig N L =>
        (((k.factorial : ℝ) ^ Γ.card) * plaqWeightExp wΓ U) * boltzmannWeight β U) :=
      (continuous_const.mul (continuous_plaqWeightExp wΓ)).mul (continuous_boltzmannWeight β)
    exact integral_mono
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  have hpeierls := polymer_largeField_peierls_exp_le hN heven hM2 hβ (by positivity) (le_refl _)
    hlogLs Γ
  have hrhs :
      ((k.factorial : ℝ) ^ Γ.card) * wilsonExpectation N L β (plaqWeightExp wΓ) ≤
        ((k.factorial : ℝ) * Real.exp (stage1CancelRate N / 6)) ^ Γ.card := by
    calc ((k.factorial : ℝ) ^ Γ.card) * wilsonExpectation N L β (plaqWeightExp wΓ)
        ≤ ((k.factorial : ℝ) ^ Γ.card) * Real.exp ((stage1CancelRate N / 6) * (Γ.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hpeierls (by positivity)
      _ = ((k.factorial : ℝ) * Real.exp (stage1CancelRate N / 6)) ^ Γ.card := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hcomb := le_trans hexpect_le hrhs
  have hinv : scale⁻¹ = ((12 * (N : ℝ)) / β) ^ (k * Γ.card) := by
    dsimp only [scale]
    rw [← inv_pow, inv_div]
  have hm := mul_le_mul_of_nonneg_right hcomb (le_of_lt (inv_pos.mpr hscale_pos))
  rwa [mul_comm scale _, mul_assoc, mul_inv_cancel₀ (ne_of_gt hscale_pos), mul_one, hinv] at hm

/-! ## Section 3: Volume-Independent 4D Large-Field Connected Polymer Percolation Suppression -/

/-- Link-sharing adjacency between two 4D plaquettes `p, q : Plaquette4D L`. -/
def PlaqLinkAdj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (p q : Plaquette4D L) : Prop :=
  ∃ e : Link4D L, e ∈ boundaryFinset p ∧ e ∈ boundaryFinset q

/-- A finite plaquette polymer `Γ : Finset (Plaquette4D L)` containing anchor plaquette `p₀` is
link-connected if every `q ∈ Γ` is reachable from `p₀` by a chain of link-sharing plaquettes in `Γ`. -/
def IsLinkConnectedPlaqPolymer {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p₀ : Plaquette4D L) (Γ : Finset (Plaquette4D L)) : Prop :=
  p₀ ∈ Γ ∧ ∀ q ∈ Γ, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ PlaqLinkAdj a b) p₀ q

/-- Finite set of all link-connected plaquette polymers of cardinality `m` containing `p₀`. -/
noncomputable def connectedPlaqPolymers {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p₀ : Plaquette4D L) (m : ℕ) : Finset (Finset (Plaquette4D L)) :=
  @Finset.filter (Finset (Plaquette4D L))
    (fun Γ => Γ.card = m ∧ IsLinkConnectedPlaqPolymer p₀ Γ)
    (Classical.decPred _)
    (Finset.univ : Finset (Plaquette4D L)).powerset

private theorem mem_connectedPlaqPolymers_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p₀ : Plaquette4D L} {m : ℕ} {Γ : Finset (Plaquette4D L)} :
    Γ ∈ connectedPlaqPolymers p₀ m ↔ Γ.card = m ∧ IsLinkConnectedPlaqPolymer p₀ Γ := by
  unfold connectedPlaqPolymers
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mpr (Finset.subset_univ Γ), h⟩⟩

private abbrev PlaqStepCode : Type := Fin 4 × Fin 3 × Bool

private def mkPlaqNeighborFromLink {L : Fin 4 → ℕ} (e : Link4D L) (j : Fin 3) (b : Bool) :
    Plaquette4D L :=
  let y := e.1
  let ρ := e.2
  let σ := ρ.succAbove j
  let base : Site4D L := if b then y else Function.update y σ (y σ - 1)
  ⟨(base, min ρ σ, max ρ σ), by
    rcases lt_or_gt_of_ne (Fin.succAbove_ne ρ j).symm with h1 | h2
    · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]; exact h1
    · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; exact h2⟩

private def plaqNeighbor {L : Fin 4 → ℕ} (p : Plaquette4D L) (c : PlaqStepCode) : Plaquette4D L :=
  mkPlaqNeighborFromLink (plaquetteBoundaryLinks p c.1) c.2.1 c.2.2

private theorem exists_succAbove_fin4 (ρ σ : Fin 4) (hne : σ ≠ ρ) :
    ∃ j : Fin 3, ρ.succAbove j = σ := by
  revert hne
  fin_cases ρ <;> fin_cases σ <;> decide

private theorem update_shiftSite_sub_one {L : Fin 4 → ℕ} (x : Site4D L) (τ : Fin 4) :
    Function.update (shiftSite x τ) τ (shiftSite x τ τ - 1) = x := by
  unfold shiftSite
  rw [Function.update_self, Function.update_idem, add_sub_cancel_right, Function.update_eq_self]

private theorem exists_plaqStepCode_of_plaqLinkAdj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p q : Plaquette4D L} (hadj : PlaqLinkAdj p q) :
    ∃ c : PlaqStepCode, plaqNeighbor p c = q := by
  rcases hadj with ⟨e, hep, heq⟩
  rcases Finset.mem_image.mp hep with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp heq with ⟨k, _, hk⟩
  rcases q with ⟨⟨x, μ, ν⟩, hlt⟩
  have hlt' : μ < ν := hlt
  have hle' : μ ≤ ν := le_of_lt hlt'
  have hμν : μ ≠ ν := ne_of_lt hlt'
  fin_cases k
  · dsimp only [plaquetteBoundaryLinks] at hk
    have hx : x = e.1 := congrArg Prod.fst hk
    have hμ : μ = e.2 := congrArg Prod.snd hk
    rcases exists_succAbove_fin4 e.2 ν (by rw [← hμ]; exact hμν.symm) with ⟨j, hj⟩
    refine ⟨(i, j, true), ?_⟩
    unfold plaqNeighbor
    rw [hi]
    apply Subtype.ext
    dsimp only [mkPlaqNeighborFromLink]
    rw [hj, ← hx, ← hμ, min_eq_left hle', max_eq_right hle']
    simp
  · dsimp only [plaquetteBoundaryLinks] at hk
    have hy : shiftSite x μ = e.1 := congrArg Prod.fst hk
    have hν : ν = e.2 := congrArg Prod.snd hk
    rcases exists_succAbove_fin4 e.2 μ (by rw [← hν]; exact hμν) with ⟨j, hj⟩
    refine ⟨(i, j, false), ?_⟩
    unfold plaqNeighbor
    rw [hi]
    apply Subtype.ext
    dsimp only [mkPlaqNeighborFromLink]
    rw [hj, ← hy, ← hν, update_shiftSite_sub_one, min_eq_right hle', max_eq_left hle']
    simp
  · dsimp only [plaquetteBoundaryLinks] at hk
    have hy : shiftSite x ν = e.1 := congrArg Prod.fst hk
    have hμ : μ = e.2 := congrArg Prod.snd hk
    rcases exists_succAbove_fin4 e.2 ν (by rw [← hμ]; exact hμν.symm) with ⟨j, hj⟩
    refine ⟨(i, j, false), ?_⟩
    unfold plaqNeighbor
    rw [hi]
    apply Subtype.ext
    dsimp only [mkPlaqNeighborFromLink]
    rw [hj, ← hy, ← hμ, update_shiftSite_sub_one, min_eq_left hle', max_eq_right hle']
    simp
  · dsimp only [plaquetteBoundaryLinks] at hk
    have hx : x = e.1 := congrArg Prod.fst hk
    have hν : ν = e.2 := congrArg Prod.snd hk
    rcases exists_succAbove_fin4 e.2 μ (by rw [← hν]; exact hμν) with ⟨j, hj⟩
    refine ⟨(i, j, true), ?_⟩
    unfold plaqNeighbor
    rw [hi]
    apply Subtype.ext
    dsimp only [mkPlaqNeighborFromLink]
    rw [hj, ← hx, ← hν, min_eq_right hle', max_eq_left hle']
    simp

private noncomputable def bfsLayer {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (Γ : Finset (Plaquette4D L)) (p₀ : Plaquette4D L) : ℕ → Finset (Plaquette4D L)
  | 0 => {p₀}
  | d + 1 =>
      let prev := bfsLayer Γ p₀ d
      prev ∪ @Finset.filter (Plaquette4D L)
        (fun q => ∃ p ∈ prev, PlaqLinkAdj p q)
        (Classical.decPred _) Γ

private theorem mem_bfsLayer_succ_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Γ : Finset (Plaquette4D L)} {p₀ q : Plaquette4D L} {d : ℕ} :
    q ∈ bfsLayer Γ p₀ (d + 1) ↔
      q ∈ bfsLayer Γ p₀ d ∨ (q ∈ Γ ∧ ∃ p ∈ bfsLayer Γ p₀ d, PlaqLinkAdj p q) := by
  change q ∈ bfsLayer Γ p₀ d ∪
      @Finset.filter (Plaquette4D L)
        (fun r => ∃ p ∈ bfsLayer Γ p₀ d, PlaqLinkAdj p r)
        (Classical.decPred _) Γ ↔ _
  rw [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _)]

private theorem bfsLayer_subset {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Γ : Finset (Plaquette4D L)} {p₀ : Plaquette4D L} (hp₀ : p₀ ∈ Γ) :
    ∀ d : ℕ, bfsLayer Γ p₀ d ⊆ Γ
  | 0 => Finset.singleton_subset_iff.mpr hp₀
  | d + 1 => fun q hq => by
      rcases mem_bfsLayer_succ_iff.mp hq with hprev | hfilt
      · exact bfsLayer_subset hp₀ d hprev
      · exact hfilt.1

private theorem bfsLayer_mono {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (Γ : Finset (Plaquette4D L)) (p₀ : Plaquette4D L) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    bfsLayer Γ p₀ d₁ ⊆ bfsLayer Γ p₀ d₂ := by
  induction hle with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => exact ih.trans (fun _ h => mem_bfsLayer_succ_iff.mpr (Or.inl h))

private theorem bfsLayer_reachable_in {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (Γ S : Finset (Plaquette4D L)) (p₀ : Plaquette4D L) :
    ∀ (d : ℕ), bfsLayer Γ p₀ d ⊆ S →
      ∀ q ∈ bfsLayer Γ p₀ d,
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ PlaqLinkAdj a b) p₀ q
  | 0, _, q, hq => by
      rw [bfsLayer, Finset.mem_singleton] at hq
      subst hq
      exact Relation.ReflTransGen.refl
  | d + 1, hsub, q, hq => by
      have hprev_sub : bfsLayer Γ p₀ d ⊆ S :=
        fun _ h => hsub (mem_bfsLayer_succ_iff.mpr (Or.inl h))
      rcases mem_bfsLayer_succ_iff.mp hq with hprev | ⟨_, p, hp, hadj⟩
      · exact bfsLayer_reachable_in Γ S p₀ d hprev_sub q hprev
      · exact (bfsLayer_reachable_in Γ S p₀ d hprev_sub p hp).tail
          ⟨hprev_sub hp, hsub hq, hadj⟩

private theorem exists_peel_leaf_of_connected {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {p₀ : Plaquette4D L} {Γ : Finset (Plaquette4D L)}
    (hconn : IsLinkConnectedPlaqPolymer p₀ Γ) (hcard : 2 ≤ Γ.card) :
    ∃ (p_par q_leaf : Plaquette4D L),
      q_leaf ∈ Γ ∧ q_leaf ≠ p₀ ∧ p_par ∈ Γ.erase q_leaf ∧
        PlaqLinkAdj p_par q_leaf ∧ IsLinkConnectedPlaqPolymer p₀ (Γ.erase q_leaf) := by
  have hex_d : ∀ q ∈ Γ, ∃ d : ℕ, q ∈ bfsLayer Γ p₀ d := by
    intro q hq
    have hrel := hconn.2 q hq
    induction hrel with
    | refl => exact ⟨0, Finset.mem_singleton_self p₀⟩
    | @tail b c _ hstep ih =>
        rcases ih hstep.1 with ⟨d, hd⟩
        exact ⟨d + 1, mem_bfsLayer_succ_iff.mpr (Or.inr ⟨hstep.2.1, b, hd, hstep.2.2⟩)⟩
  have hex_D : ∃ D : ℕ, bfsLayer Γ p₀ D = Γ := by
    have hfin : ∀ s : Finset (Plaquette4D L), s ⊆ Γ → ∃ D : ℕ, s ⊆ bfsLayer Γ p₀ D := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, Finset.empty_subset _⟩
      | @insert a t _ ih =>
          intro hsub
          have ha : a ∈ Γ := hsub (Finset.mem_insert_self a t)
          rcases hex_d a ha with ⟨d₁, hd₁⟩
          rcases ih ((Finset.subset_insert a t).trans hsub) with ⟨d₂, hd₂⟩
          refine ⟨max d₁ d₂, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
          · exact bfsLayer_mono Γ p₀ (le_max_left d₁ d₂) hd₁
          · exact hd₂.trans (bfsLayer_mono Γ p₀ (le_max_right d₁ d₂))
    rcases hfin Γ (Finset.Subset.refl Γ) with ⟨D, hD⟩
    exact ⟨D, Finset.Subset.antisymm (bfsLayer_subset hconn.1 D) hD⟩
  rcases hex_D with ⟨D, hD⟩
  have hpeel : ∀ n : ℕ, bfsLayer Γ p₀ n = Γ →
      ∃ (p_par q_leaf : Plaquette4D L),
        q_leaf ∈ Γ ∧ q_leaf ≠ p₀ ∧ p_par ∈ Γ.erase q_leaf ∧
          PlaqLinkAdj p_par q_leaf ∧ IsLinkConnectedPlaqPolymer p₀ (Γ.erase q_leaf) := by
    intro n
    induction n with
    | zero =>
        intro h0
        exfalso
        rw [← h0, bfsLayer, Finset.card_singleton] at hcard
        omega
    | succ d ih =>
        intro hd1
        by_cases hprev : bfsLayer Γ p₀ d = Γ
        · exact ih hprev
        · have hsub_d : bfsLayer Γ p₀ d ⊆ Γ := bfsLayer_subset hconn.1 d
          have hex_not : ∃ q_leaf ∈ Γ, q_leaf ∉ bfsLayer Γ p₀ d := by
            by_contra hnone
            have hsup : Γ ⊆ bfsLayer Γ p₀ d :=
              fun q hq => by_contra fun hnot => hnone ⟨q, hq, hnot⟩
            exact hprev (Finset.Subset.antisymm hsub_d hsup)
          rcases hex_not with ⟨q_leaf, hq_mem, hq_not⟩
          have hp₀_d : p₀ ∈ bfsLayer Γ p₀ d :=
            bfsLayer_mono Γ p₀ (Nat.zero_le d) (Finset.mem_singleton_self p₀)
          have hq_ne_p₀ : q_leaf ≠ p₀ := fun heq => hq_not (heq ▸ hp₀_d)
          have hsub_erase : bfsLayer Γ p₀ d ⊆ Γ.erase q_leaf := by
            intro r hr
            exact Finset.mem_erase.mpr ⟨fun heq => hq_not (heq ▸ hr), hsub_d hr⟩
          have hq_in_succ : q_leaf ∈ bfsLayer Γ p₀ (d + 1) := by rwa [hd1]
          rcases mem_bfsLayer_succ_iff.mp hq_in_succ with hbad | ⟨_, p_par, hp_par_d, hadj⟩
          · exact absurd hbad hq_not
          · refine ⟨p_par, q_leaf, hq_mem, hq_ne_p₀, hsub_erase hp_par_d, hadj, ?_⟩
            refine ⟨hsub_erase hp₀_d, fun r hr => ?_⟩
            by_cases hr_d : r ∈ bfsLayer Γ p₀ d
            · exact bfsLayer_reachable_in Γ (Γ.erase q_leaf) p₀ d hsub_erase r hr_d
            · have hr_succ : r ∈ bfsLayer Γ p₀ (d + 1) := by
                rw [hd1]; exact Finset.mem_of_mem_erase hr
              rcases mem_bfsLayer_succ_iff.mp hr_succ with hbad | ⟨_, p_r, hp_r_d, hadj_r⟩
              · exact absurd hbad hr_d
              · exact (bfsLayer_reachable_in Γ (Γ.erase q_leaf) p₀ d hsub_erase p_r hp_r_d).tail
                  ⟨hsub_erase hp_r_d, hr, hadj_r⟩
  exact hpeel D hD

private def traceStack {L : Fin 4 → ℕ} :
    List (Plaquette4D L) → List (Option PlaqStepCode) →
      List (Plaquette4D L) × List (Plaquette4D L)
  | stk, [] => (stk, [])
  | [], _ :: rest => traceStack [] rest
  | cur :: stk, some c :: rest =>
      let nxt := plaqNeighbor cur c
      let res := traceStack (nxt :: cur :: stk) rest
      (res.1, nxt :: res.2)
  | _ :: stk, none :: rest =>
      traceStack stk rest

private theorem traceStack_append {L : Fin 4 → ℕ}
    (w₁ w₂ : List (Option PlaqStepCode)) :
    ∀ stk : List (Plaquette4D L),
      traceStack stk (w₁ ++ w₂) =
        ((traceStack (traceStack stk w₁).1 w₂).1,
          (traceStack stk w₁).2 ++ (traceStack (traceStack stk w₁).1 w₂).2) := by
  induction w₁ with
  | nil =>
      intro stk
      simp [traceStack]
  | cons opt rest ih =>
      intro stk
      cases stk with
      | nil =>
          dsimp only [List.cons_append, traceStack]
          exact ih []
      | cons cur tail =>
          cases opt with
          | none =>
              dsimp only [List.cons_append, traceStack]
              exact ih tail
          | some c =>
              dsimp only [List.cons_append, traceStack]
              rw [ih (plaqNeighbor cur c :: cur :: tail)]

private theorem exists_traceStack_code_of_connected {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p₀ : Plaquette4D L) :
    ∀ (k : ℕ) (Γ : Finset (Plaquette4D L)),
      Γ.card = k + 1 → IsLinkConnectedPlaqPolymer p₀ Γ →
        ∃ w : List (Option PlaqStepCode),
          w.length = 2 * k ∧
          (∀ r : Plaquette4D L, (r = p₀ ∨ r ∈ (traceStack [p₀] w).2) ↔ r ∈ Γ) ∧
          (∀ p ∈ Γ, ∃ w₁ w₂ stk, w = w₁ ++ w₂ ∧ (traceStack [p₀] w₁).1 = p :: stk) := by
  intro k
  induction k with
  | zero =>
      intro Γ hcard hconn
      have hsing : Γ = {p₀} := by
        rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
        have hp : p₀ ∈ ({a} : Finset (Plaquette4D L)) := ha ▸ hconn.1
        have hpa : p₀ = a := Finset.mem_singleton.mp hp
        subst hpa
        exact ha
      refine ⟨[], by simp, fun r => ?_, fun p hp => ?_⟩
      · rw [hsing]; simp [traceStack]
      · rw [hsing, Finset.mem_singleton] at hp
        subst hp
        exact ⟨[], [], [], rfl, rfl⟩
  | succ k ih =>
      intro Γ hcard hconn
      rcases exists_peel_leaf_of_connected hconn (by omega) with
        ⟨p_par, q_leaf, hq_mem, _hq_ne, hp_par_mem, hadj, hconn'⟩
      let Γ' : Finset (Plaquette4D L) := Γ.erase q_leaf
      have hcard' : Γ'.card = k + 1 := by
        have h : Γ'.card = Γ.card - 1 := Finset.card_erase_of_mem hq_mem
        omega
      rcases exists_plaqStepCode_of_plaqLinkAdj hadj with ⟨c, hc⟩
      rcases ih Γ' hcard' hconn' with ⟨w', hw'_len, hw'_vis, hw'_top⟩
      rcases hw'_top p_par hp_par_mem with ⟨w₁, w₂, stk, hw'_split, hw₁_top⟩
      let w : List (Option PlaqStepCode) := w₁ ++ ([some c, none] ++ w₂)
      have hw_len : w.length = 2 * (k + 1) := by
        have hlen' : w₁.length + w₂.length = 2 * k := by
          rw [← List.length_append, ← hw'_split, hw'_len]
        dsimp only [w]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hdetour : traceStack (p_par :: stk) [some c, none] = (p_par :: stk, [q_leaf]) := by
        dsimp only [traceStack]
        rw [hc]
      have hw₁_det :
          traceStack [p₀] (w₁ ++ [some c, none]) =
            (p_par :: stk, (traceStack [p₀] w₁).2 ++ [q_leaf]) := by
        rw [traceStack_append w₁ [some c, none] [p₀], hw₁_top, hdetour]
      have hw_trace :
          (traceStack [p₀] w).2 =
            ((traceStack [p₀] w₁).2 ++ [q_leaf]) ++ (traceStack (p_par :: stk) w₂).2 := by
        have hassoc : w = (w₁ ++ [some c, none]) ++ w₂ := (List.append_assoc _ _ _).symm
        rw [hassoc, traceStack_append (w₁ ++ [some c, none]) w₂ [p₀], hw₁_det]
      have hw'_trace :
          (traceStack [p₀] w').2 =
            (traceStack [p₀] w₁).2 ++ (traceStack (p_par :: stk) w₂).2 := by
        rw [hw'_split, traceStack_append w₁ w₂ [p₀], hw₁_top]
      refine ⟨w, hw_len, fun r => ?_, fun p hp => ?_⟩
      · rw [hw_trace]
        have hmem_w : r ∈ ((traceStack [p₀] w₁).2 ++ [q_leaf]) ++
            (traceStack (p_par :: stk) w₂).2 ↔
            r = q_leaf ∨ r ∈ (traceStack [p₀] w').2 := by
          rw [hw'_trace]
          simp only [List.mem_append, List.mem_singleton]
          tauto
        rw [hmem_w]
        have hmem_Γ : r ∈ Γ ↔ r = q_leaf ∨ r ∈ Γ' := by
          dsimp only [Γ']
          by_cases hrq : r = q_leaf
          · subst hrq; simp [hq_mem]
          · simp [Finset.mem_erase, hrq]
        rw [hmem_Γ, ← hw'_vis r]
        tauto
      · by_cases hpq : p = q_leaf
        · subst hpq
          refine ⟨w₁ ++ [some c], [none] ++ w₂, p_par :: stk, ?_, ?_⟩
          · dsimp only [w]; simp [List.append_assoc]
          · rw [traceStack_append w₁ [some c] [p₀], hw₁_top]
            dsimp only [traceStack]
            rw [hc]
        · have hp' : p ∈ Γ' := Finset.mem_erase.mpr ⟨hpq, hp⟩
          rcases hw'_top p hp' with ⟨a₁, a₂, stk_p, ha_split, ha₁_top⟩
          have hsplit_eq : w₁ ++ w₂ = a₁ ++ a₂ := hw'_split.symm.trans ha_split
          rcases List.append_eq_append_iff.mp hsplit_eq with
            ⟨t, ha₁_eq, hw₂_eq⟩ | ⟨t, hw₁_eq, ha₂_eq⟩
          · refine ⟨(w₁ ++ [some c, none]) ++ t, a₂, stk_p, ?_, ?_⟩
            · dsimp only [w]
              rw [hw₂_eq]
              simp [List.append_assoc]
            · rw [traceStack_append (w₁ ++ [some c, none]) t [p₀], hw₁_det]
              have ha₁_tr : (traceStack [p₀] a₁).1 = (traceStack (p_par :: stk) t).1 := by
                rw [ha₁_eq, traceStack_append w₁ t [p₀], hw₁_top]
              rw [← ha₁_tr, ha₁_top]
          · refine ⟨a₁, t ++ ([some c, none] ++ w₂), stk_p, ?_, ha₁_top⟩
            dsimp only [w]
            rw [hw₁_eq, List.append_assoc]

private def pairsToList :
    ∀ {k : ℕ}, (Fin k → Option PlaqStepCode × Option PlaqStepCode) → List (Option PlaqStepCode)
  | 0, _ => []
  | _ + 1, f => (f 0).1 :: (f 0).2 :: pairsToList (fun i => f i.succ)

private theorem exists_pairsToList_eq :
    ∀ {k : ℕ} (w : List (Option PlaqStepCode)),
      w.length = 2 * k →
        ∃ f : Fin k → Option PlaqStepCode × Option PlaqStepCode, pairsToList f = w
  | 0, w, hlen => by
      cases w with
      | nil => exact ⟨Fin.elim0, rfl⟩
      | cons _ _ => simp at hlen
  | k + 1, w, hlen => by
      rcases w with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
      · simp at hlen
      · simp at hlen; omega
      · simp only [List.length_cons] at hlen
        rcases exists_pairsToList_eq rest (by omega : rest.length = 2 * k) with ⟨g, hg⟩
        refine ⟨Fin.cases (x₁, x₂) g, ?_⟩
        dsimp only [pairsToList]
        simp [hg]

private def decodePlaqPolymer {L : Fin 4 → ℕ} (p₀ : Plaquette4D L) {k : ℕ}
    (f : Fin k → Option PlaqStepCode × Option PlaqStepCode) : Finset (Plaquette4D L) :=
  insert p₀ (traceStack [p₀] (pairsToList f)).2.toFinset

/-- **4D-Volume-Uniform Connected Plaquette Polymer Growth Bound (`≤ 625 ^ (m - 1)`)**:
On **every** 4D periodic torus `L` (`∀ μ, NeZero (L μ)`), for **every** anchor plaquette
`p₀ : Plaquette4D L` and **every** polymer size `1 ≤ m`, the number of link-connected plaquette
polymers `Γ` of cardinality `m` containing `p₀` satisfies
`(connectedPlaqPolymers p₀ m).card ≤ 625 ^ (m - 1)`
with branching constant `625 = (4 * 3 * 2 + 1) ^ 2` **completely independent of `L`**. -/
theorem card_connectedPlaqPolymers_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (p₀ : Plaquette4D L) {m : ℕ} (hm : 1 ≤ m) :
    (connectedPlaqPolymers p₀ m).card ≤ 625 ^ (m - 1) := by
  let k : ℕ := m - 1
  have hm_eq : m = k + 1 := by omega
  let S_codes : Finset (Fin k → Option PlaqStepCode × Option PlaqStepCode) := Finset.univ
  have hsub : connectedPlaqPolymers p₀ m ⊆ S_codes.image (decodePlaqPolymer p₀) := by
    intro Γ hΓ
    rcases mem_connectedPlaqPolymers_iff.mp hΓ with ⟨hcard_m, hconn⟩
    rw [hm_eq] at hcard_m
    rcases exists_traceStack_code_of_connected p₀ k Γ hcard_m hconn with ⟨w, hw_len, hw_vis, _⟩
    rcases exists_pairsToList_eq w hw_len with ⟨f, hf⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    ext r
    unfold decodePlaqPolymer
    rw [hf, Finset.mem_insert, List.mem_toFinset]
    exact hw_vis r
  have hcard_codes :
      Fintype.card (Fin k → Option PlaqStepCode × Option PlaqStepCode) = 625 ^ k := by
    have hc_pair : Fintype.card (Option PlaqStepCode × Option PlaqStepCode) = 625 := by
      unfold PlaqStepCode
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    rw [Fintype.card_fun, hc_pair, Fintype.card_fin]
  calc (connectedPlaqPolymers p₀ m).card
      ≤ (S_codes.image (decodePlaqPolymer p₀)).card := Finset.card_le_card hsub
    _ ≤ S_codes.card := Finset.card_image_le
    _ = Fintype.card (Fin k → Option PlaqStepCode × Option PlaqStepCode) := Finset.card_univ
    _ = 625 ^ (m - 1) := hcard_codes

private theorem wilsonProb_biUnion_polymers_le {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (δ : ℝ) (ℱ : Finset (Finset (Plaquette4D L))) :
    MeasurableSet {U : GaugeConfig N L | ∃ Γ ∈ ℱ, U ∈ largeFieldPolymerEvent N Γ δ} ∧
      wilsonProb N L β {U : GaugeConfig N L | ∃ Γ ∈ ℱ, U ∈ largeFieldPolymerEvent N Γ δ} ≤
        ∑ Γ ∈ ℱ, wilsonProb N L β (largeFieldPolymerEvent N Γ δ) := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  induction ℱ using Finset.induction_on with
  | empty =>
      have hempty :
          {U : GaugeConfig N L | ∃ Γ ∈ (∅ : Finset (Finset (Plaquette4D L))),
            U ∈ largeFieldPolymerEvent N Γ δ} = ∅ := by
        ext U; simp
      rw [hempty]
      refine ⟨MeasurableSet.empty, ?_⟩
      unfold wilsonProb
      simp
  | @insert Γ₀ s hnot ih =>
      let Es : Set (GaugeConfig N L) :=
        {U : GaugeConfig N L | ∃ Γ ∈ s, U ∈ largeFieldPolymerEvent N Γ δ}
      have hunion :
          {U : GaugeConfig N L | ∃ Γ ∈ insert Γ₀ s, U ∈ largeFieldPolymerEvent N Γ δ} =
            largeFieldPolymerEvent N Γ₀ δ ∪ Es := by
        ext U
        change (∃ Γ ∈ insert Γ₀ s, U ∈ largeFieldPolymerEvent N Γ δ) ↔
          U ∈ largeFieldPolymerEvent N Γ₀ δ ∨ (∃ Γ ∈ s, U ∈ largeFieldPolymerEvent N Γ δ)
        constructor
        · rintro ⟨Γ, hmem, hU⟩
          rcases Finset.mem_insert.mp hmem with rfl | hs
          · exact Or.inl hU
          · exact Or.inr ⟨Γ, hs, hU⟩
        · rintro (h0 | ⟨Γ, hs, hU⟩)
          · exact ⟨Γ₀, Finset.mem_insert_self Γ₀ s, h0⟩
          · exact ⟨Γ, Finset.mem_insert_of_mem hs, hU⟩
      have hm₀ := measurableSet_largeFieldPolymerEvent N Γ₀ δ
      have hms : MeasurableSet Es := ih.1
      rw [hunion, Finset.sum_insert hnot]
      refine ⟨hm₀.union hms, ?_⟩
      have hsub_add :
          wilsonProb N L β (largeFieldPolymerEvent N Γ₀ δ ∪ Es) ≤
            wilsonProb N L β (largeFieldPolymerEvent N Γ₀ δ) + wilsonProb N L β Es := by
        unfold wilsonProb
        rw [← integral_indicator (hm₀.union hms), ← integral_indicator hm₀,
          ← integral_indicator hms, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        have hi₀ : Integrable ((largeFieldPolymerEvent N Γ₀ δ).indicator (boltzmannWeight β))
            (configHaar N L) :=
          ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport (μ := configHaar N L)
            (HasCompactSupport.of_compactSpace _)).indicator hm₀
        have his : Integrable (Es.indicator (boltzmannWeight β)) (configHaar N L) :=
          ((continuous_boltzmannWeight β).integrable_of_hasCompactSupport (μ := configHaar N L)
            (HasCompactSupport.of_compactSpace _)).indicator hms
        rw [← integral_add hi₀ his]
        refine integral_mono
          (((continuous_boltzmannWeight β).integrable_of_hasCompactSupport (μ := configHaar N L)
            (HasCompactSupport.of_compactSpace _)).indicator (hm₀.union hms))
          (hi₀.add his) fun U => ?_
        dsimp only [Pi.add_apply]
        have hbw : 0 ≤ boltzmannWeight β U := le_of_lt (boltzmannWeight_pos β U)
        by_cases h1 : U ∈ largeFieldPolymerEvent N Γ₀ δ
        · have hu : U ∈ largeFieldPolymerEvent N Γ₀ δ ∪ Es := Or.inl h1
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1]
          have h2_nn : 0 ≤ Es.indicator (boltzmannWeight β) U :=
            Set.indicator_nonneg (fun _ _ => le_of_lt (boltzmannWeight_pos β _)) U
          linarith
        · by_cases h2 : U ∈ Es
          · have hu : U ∈ largeFieldPolymerEvent N Γ₀ δ ∪ Es := Or.inr h2
            rw [Set.indicator_of_mem hu, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
            linarith
          · have hu : U ∉ largeFieldPolymerEvent N Γ₀ δ ∪ Es := by
              rintro (ha | hb); exact h1 ha; exact h2 hb
            rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
            linarith
      have hih : wilsonProb N L β Es ≤
          ∑ Γ ∈ s, wilsonProb N L β (largeFieldPolymerEvent N Γ δ) := ih.2
      linarith

/-- **Volume-Independent 4D Large-Field Connected Polymer Percolation Suppression**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with spatial
logarithmic extent `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (`N ≥ 2`), for **every** anchor
plaquette `p₀ : Plaquette4D L` and defect threshold `δ : ℝ`:
1. **Exact cluster-size `m ≥ 1` bound**: the Gibbs probability that `p₀` belongs to a
   link-connected large-field polymer of size `m` (`∀ p ∈ Γ, δ ≤ 1 - Re Tr(U_p) / N`) is at most
   `625 ^ (m - 1) * (exp((stage1CancelRate N - β * δ) / 6)) ^ m`;
2. **Macroscopic tail `m ≥ m₀` (`1 ≤ m₀`)**: whenever
   `r := 625 * exp((stage1CancelRate N - β * δ) / 6) < 1` (i.e. `β * δ > stage1CancelRate N + 6 ln 625`),
   the Gibbs probability that `p₀` belongs to **any** connected large-field disorder / vortex
   cluster of size `≥ m₀` is bounded uniformly in the 4D volume `L 0, L 1, L 2, L 3` by
   `((625 : ℝ)⁻¹ / (1 - r)) * r ^ m₀`. -/
theorem connected_largeField_polymer_cluster_prob_le {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p₀ : Plaquette4D L) (δ : ℝ) :
    let q_rate : ℝ := Real.exp ((stage1CancelRate N - β * δ) / 6)
    let r : ℝ := 625 * q_rate
    (∀ {m : ℕ}, 1 ≤ m →
      wilsonProb N L β
        {U : GaugeConfig N L |
          ∃ Γ : Finset (Plaquette4D L),
            Γ.card = m ∧ IsLinkConnectedPlaqPolymer p₀ Γ ∧ U ∈ largeFieldPolymerEvent N Γ δ} ≤
        (625 : ℝ) ^ (m - 1) * q_rate ^ m) ∧
    (r < 1 → ∀ {m₀ : ℕ}, 1 ≤ m₀ →
      wilsonProb N L β
        {U : GaugeConfig N L |
          ∃ Γ : Finset (Plaquette4D L),
            m₀ ≤ Γ.card ∧ IsLinkConnectedPlaqPolymer p₀ Γ ∧ U ∈ largeFieldPolymerEvent N Γ δ} ≤
        ((625 : ℝ)⁻¹ / (1 - r)) * r ^ m₀) := by
  intro q_rate r
  have hq_pos : 0 < q_rate := Real.exp_pos _
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hfixed : ∀ {m : ℕ}, 1 ≤ m →
      wilsonProb N L β
        {U : GaugeConfig N L |
          ∃ Γ : Finset (Plaquette4D L),
            Γ.card = m ∧ IsLinkConnectedPlaqPolymer p₀ Γ ∧ U ∈ largeFieldPolymerEvent N Γ δ} ≤
        (625 : ℝ) ^ (m - 1) * q_rate ^ m := by
    intro m hm
    have hev :
        {U : GaugeConfig N L |
          ∃ Γ : Finset (Plaquette4D L),
            Γ.card = m ∧ IsLinkConnectedPlaqPolymer p₀ Γ ∧ U ∈ largeFieldPolymerEvent N Γ δ} =
        {U : GaugeConfig N L |
          ∃ Γ ∈ connectedPlaqPolymers p₀ m, U ∈ largeFieldPolymerEvent N Γ δ} := by
      ext U
      change (∃ Γ : Finset (Plaquette4D L), _) ↔ (∃ Γ ∈ connectedPlaqPolymers p₀ m, _)
      constructor
      · rintro ⟨Γ, hcm, hc, hU⟩
        exact ⟨Γ, mem_connectedPlaqPolymers_iff.mpr ⟨hcm, hc⟩, hU⟩
      · rintro ⟨Γ, hmem, hU⟩
        rcases mem_connectedPlaqPolymers_iff.mp hmem with ⟨hcm, hc⟩
        exact ⟨Γ, hcm, hc, hU⟩
    rw [hev]
    have hub := (wilsonProb_biUnion_polymers_le (N := N) (L := L) β δ
      (connectedPlaqPolymers p₀ m)).2
    have hsum_le :
        ∑ Γ ∈ connectedPlaqPolymers p₀ m, wilsonProb N L β (largeFieldPolymerEvent N Γ δ) ≤
          ((connectedPlaqPolymers p₀ m).card : ℝ) * q_rate ^ m := by
      calc ∑ Γ ∈ connectedPlaqPolymers p₀ m, wilsonProb N L β (largeFieldPolymerEvent N Γ δ)
          ≤ ∑ _Γ ∈ connectedPlaqPolymers p₀ m, q_rate ^ m := by
              refine Finset.sum_le_sum fun Γ hΓ => ?_
              have hcm : Γ.card = m := (mem_connectedPlaqPolymers_iff.mp hΓ).1
              have hp := polymer_largeField_simultaneous_prob_le hN heven hM2 hβ hlogLs Γ δ
              rwa [hcm] at hp
        _ = ((connectedPlaqPolymers p₀ m).card : ℝ) * q_rate ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_r : ((connectedPlaqPolymers p₀ m).card : ℝ) ≤ (625 : ℝ) ^ (m - 1) := by
      exact_mod_cast card_connectedPlaqPolymers_le p₀ hm
    exact le_trans hub (le_trans hsum_le
      (mul_le_mul_of_nonneg_right hcard_r (pow_nonneg (le_of_lt hq_pos) m)))
  refine ⟨hfixed, fun hr1 m₀ hm₀ => ?_⟩
  have h1mr_pos : 0 < 1 - r := by linarith
  let K : ℕ := Fintype.card (Plaquette4D L)
  let n_len : ℕ := (K + 1) - m₀
  let ℱ_tail : Finset (Finset (Plaquette4D L)) :=
    (Finset.range n_len).biUnion (fun j => connectedPlaqPolymers p₀ (m₀ + j))
  have hev_tail :
      {U : GaugeConfig N L |
        ∃ Γ : Finset (Plaquette4D L),
          m₀ ≤ Γ.card ∧ IsLinkConnectedPlaqPolymer p₀ Γ ∧ U ∈ largeFieldPolymerEvent N Γ δ} =
      {U : GaugeConfig N L | ∃ Γ ∈ ℱ_tail, U ∈ largeFieldPolymerEvent N Γ δ} := by
    ext U
    change (∃ Γ : Finset (Plaquette4D L), _) ↔ (∃ Γ ∈ ℱ_tail, _)
    constructor
    · rintro ⟨Γ, hm₀_le, hc, hU⟩
      have hle_K : Γ.card ≤ K := Finset.card_le_univ Γ
      refine ⟨Γ, Finset.mem_biUnion.mpr ⟨Γ.card - m₀, Finset.mem_range.mpr (by omega), ?_⟩, hU⟩
      exact mem_connectedPlaqPolymers_iff.mpr ⟨by omega, hc⟩
    · rintro ⟨Γ, hmem, hU⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩
      rcases mem_connectedPlaqPolymers_iff.mp hj with ⟨hcm, hc⟩
      exact ⟨Γ, by omega, hc, hU⟩
  rw [hev_tail]
  have hdisj : (↑(Finset.range n_len) : Set ℕ).PairwiseDisjoint
      (fun j => connectedPlaqPolymers p₀ (m₀ + j)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Γ h1 h2
    have hc1 := (mem_connectedPlaqPolymers_iff.mp h1).1
    have hc2 := (mem_connectedPlaqPolymers_iff.mp h2).1
    omega
  have hub_tail := (wilsonProb_biUnion_polymers_le (N := N) (L := L) β δ ℱ_tail).2
  rw [Finset.sum_biUnion hdisj] at hub_tail
  have hlayer : ∀ j : ℕ,
      ∑ Γ ∈ connectedPlaqPolymers p₀ (m₀ + j), wilsonProb N L β (largeFieldPolymerEvent N Γ δ) ≤
        (625 : ℝ)⁻¹ * r ^ (m₀ + j) := by
    intro j
    have hm_ge1 : 1 ≤ m₀ + j := by omega
    have h1 :
        ∑ Γ ∈ connectedPlaqPolymers p₀ (m₀ + j), wilsonProb N L β (largeFieldPolymerEvent N Γ δ) ≤
          (625 : ℝ) ^ (m₀ + j - 1) * q_rate ^ (m₀ + j) := by
      calc ∑ Γ ∈ connectedPlaqPolymers p₀ (m₀ + j),
              wilsonProb N L β (largeFieldPolymerEvent N Γ δ)
          ≤ ∑ _Γ ∈ connectedPlaqPolymers p₀ (m₀ + j), q_rate ^ (m₀ + j) := by
              refine Finset.sum_le_sum fun Γ hΓ => ?_
              have hcm := (mem_connectedPlaqPolymers_iff.mp hΓ).1
              have hp := polymer_largeField_simultaneous_prob_le hN heven hM2 hβ hlogLs Γ δ
              rwa [hcm] at hp
        _ = ((connectedPlaqPolymers p₀ (m₀ + j)).card : ℝ) * q_rate ^ (m₀ + j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (625 : ℝ) ^ (m₀ + j - 1) * q_rate ^ (m₀ + j) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_connectedPlaqPolymers_le p₀ hm_ge1)
                (pow_nonneg (le_of_lt hq_pos) _)
    have hpow_id : (625 : ℝ) ^ (m₀ + j - 1) * q_rate ^ (m₀ + j) =
        (625 : ℝ)⁻¹ * r ^ (m₀ + j) := by
      have hm_succ : m₀ + j = (m₀ + j - 1) + 1 := by omega
      dsimp only [r]
      rw [mul_pow]
      conv_rhs => rw [hm_succ, pow_succ]
      have h625 : (625 : ℝ) ≠ 0 := by norm_num
      field_simp [h625]
      rw [← hm_succ]
    rwa [hpow_id] at h1
  have hgeom : ∀ n : ℕ, (1 - r) * (∑ j ∈ Finset.range n, r ^ (m₀ + j)) =
      r ^ m₀ - r ^ (m₀ + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hadd : m₀ + (n + 1) = (m₀ + n) + 1 := by omega
        rw [hadd, pow_succ]
        ring
  have hsum_geom : ∑ j ∈ Finset.range n_len, r ^ (m₀ + j) ≤ r ^ m₀ / (1 - r) := by
    rw [le_div_iff₀ h1mr_pos, mul_comm]
    rw [hgeom n_len]
    have hpow_nn : 0 ≤ r ^ (m₀ + n_len) := pow_nonneg hr_nn _
    linarith
  calc wilsonProb N L β {U : GaugeConfig N L | ∃ Γ ∈ ℱ_tail, U ∈ largeFieldPolymerEvent N Γ δ}
      ≤ ∑ j ∈ Finset.range n_len, ((625 : ℝ)⁻¹ * r ^ (m₀ + j)) :=
        le_trans hub_tail (Finset.sum_le_sum fun j _ => hlayer j)
    _ = (625 : ℝ)⁻¹ * ∑ j ∈ Finset.range n_len, r ^ (m₀ + j) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (625 : ℝ)⁻¹ * (r ^ m₀ / (1 - r)) :=
        mul_le_mul_of_nonneg_left hsum_geom (by norm_num)
    _ = ((625 : ℝ)⁻¹ / (1 - r)) * r ^ m₀ := by ring

/-! ## Section 4: Pointwise Anisotropic `O_N(β⁻¹)` Plaquette Defect, Anisotropic Even Wilson-Loop String Tension, and Constructive (`∃ β₀`-Free) All-Time Positive-Time Correlator Survival -/

private theorem singlePlaquette_defect_le_of_peierls {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) (p : Plaquette4D L)
    (hpeierls :
      wilsonExpectation N L β
          (plaqWeightExp (fun p' => if p' ∈ ({p} : Finset (Plaquette4D L)) then β else 0)) ≤
        Real.exp (stage1CancelRate N)) :
    1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ≤
      stage1CancelRate N / β := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  let P : GaugeConfig N L → ℝ := fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  have hP_cont : Continuous P :=
    (Complex.continuous_re.comp
      (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _
  let g : GaugeConfig N L → ℝ := fun U => β * (1 - P U)
  have hg_cont : Continuous g := continuous_const.mul (continuous_const.sub hP_cont)
  set μ_g : ℝ := wilsonExpectation N L β g
  let w_p : Plaquette4D L → ℝ := fun p' => if p' ∈ ({p} : Finset (Plaquette4D L)) then β else 0
  have hexp_g : ∀ U : GaugeConfig N L, Real.exp (g U) = plaqWeightExp w_p U := by
    intro U
    unfold plaqWeightExp
    congr 1
    rw [Finset.sum_eq_single p]
    · simp [w_p, g, P]
    · intro p' _ hne; simp [w_p, hne]
    · intro hnot; exact absurd (Finset.mem_univ p) hnot
  have hpt : ∀ U : GaugeConfig N L,
      (1 - μ_g) + g U ≤ Real.exp (-μ_g) * plaqWeightExp w_p U := by
    intro U
    have h1 := Real.add_one_le_exp (g U - μ_g)
    have h2 : Real.exp (g U - μ_g) = Real.exp (-μ_g) * plaqWeightExp w_p U := by
      rw [← hexp_g U, ← Real.exp_add]; congr 1; ring
    linarith
  have hlhs_one : wilsonExpectation N L β (fun U => (1 - μ_g) + g U) = 1 := by
    rw [wilsonExpectation_add β continuous_const hg_cont, wilsonExpectation_const]
    dsimp only [μ_g]; ring
  have hint_le :
      (1 : ℝ) ≤ Real.exp (-μ_g) * wilsonExpectation N L β (plaqWeightExp w_p) := by
    rw [← hlhs_one, ← wilsonExpectation_const_mul]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono
      (((continuous_const.add hg_cont).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))
      (((continuous_const.mul (continuous_plaqWeightExp w_p)).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  have h1_le_exp : (1 : ℝ) ≤ Real.exp (stage1CancelRate N - μ_g) := by
    calc (1 : ℝ) ≤ Real.exp (-μ_g) * wilsonExpectation N L β (plaqWeightExp w_p) := hint_le
      _ ≤ Real.exp (-μ_g) * Real.exp (stage1CancelRate N) :=
          mul_le_mul_of_nonneg_left hpeierls (le_of_lt (Real.exp_pos _))
      _ = Real.exp (stage1CancelRate N - μ_g) := by rw [← Real.exp_add]; congr 1; ring
  have hμ_le : μ_g ≤ stage1CancelRate N := by
    have hnn : 0 ≤ stage1CancelRate N - μ_g := Real.one_le_exp_iff.mp h1_le_exp
    linarith
  have hμ_eq : μ_g = β * (1 - wilsonExpectation N L β P) := by
    dsimp only [μ_g, g]
    have hsub : (fun U : GaugeConfig N L => (1 : ℝ) - P U) =
        fun U => (1 : ℝ) + (-1 : ℝ) * P U := by funext U; ring
    rw [wilsonExpectation_const_mul, hsub,
      wilsonExpectation_add β (f := fun _ => (1 : ℝ)) (g := fun U => (-1 : ℝ) * P U)
        continuous_const (continuous_const.mul hP_cont),
      wilsonExpectation_const, wilsonExpectation_const_mul]
    ring
  rw [hμ_eq] at hμ_le
  exact (le_div_iff₀' hβ).mpr hμ_le

/-- **Pointwise Anisotropic `O_N(β⁻¹)` Individual-Plaquette Defect Bound**:
On **every** even 4D periodic torus `L μ = 2 * M μ` (`2 ≤ M μ`) at coupling `1 ≤ β` with spatial
logarithmic extent `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (and **arbitrary** even temporal
extent `L 0 ≥ 4` with zero `Real.log β ≤ L 0` hypothesis), **every individual plaquette**
`p : Plaquette4D L` (temporal or spatial, with no `avgPlaquette` lattice averaging) satisfies
`1 - ⟨Re Tr(U_p) / N⟩_β ≤ stage1CancelRate N / β`. -/
theorem individual_plaquetteDefect_le_inv_beta {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L) :
    1 - wilsonExpectation N L β (fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ≤
      stage1CancelRate N / β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hpeierls := singlePlane_polymer_peierls_exp_le hN heven hM2 hβ (le_of_lt hβ_pos)
    (le_refl β) hlogLs ⟨p.1.2, p.2⟩ {p}
    (fun p' hp' => by rw [Finset.mem_singleton.mp hp'])
  rw [Finset.card_singleton, Nat.cast_one, mul_one] at hpeierls
  exact singlePlaquette_defect_le_of_peierls hβ_pos p hpeierls

/-- Explicit closed-form `O(N² ln N)` weak-coupling threshold `max 2 (2 * stage1CancelRate N)`
guaranteeing `(1 / 2) ≤ ⟨Re Tr(U_p) / N⟩_β` constructively for every plaquette `p` with zero
non-constructive compactness existential `∃ β₀`. -/
noncomputable def constructiveWeakCouplingThreshold (N : ℕ) : ℝ :=
  max 2 (2 * stage1CancelRate N)

/-- **Anisotropic Even-Torus Rectangular Wilson-Loop Strict Positivity & `O_N(β⁻¹)` Log-Per-Area
String-Tension Upper Bound**:
Removes the isotropic-torus (`isoTorus (2 * M)`) and `1024 N⁵` restrictions of
`plaquetteDefect_and_stringTension_twoSided_inv_beta`: on **every** anisotropic even 4D periodic
torus `L μ = 2 * M μ` (`2 ≤ M μ`), for every `x₀ : Site4D L`, `1 ≤ r ≤ M 0`, `1 ≤ t ≤ M 1`, and
`β ≥ constructiveWeakCouplingThreshold N` with **only** `Real.log β ≤ (L 3 : ℝ)`,
`0 < (⟨W_{(2r)×(2t)}(x₀)⟩_β).re` and
`-ln(Re ⟨W_{(2r)×(2t)}(x₀)⟩_β) / ((2r)(2t)) ≤ (2 * stage1CancelRate N) / β`. -/
theorem anisotropic_rectWilsonLoop_logPerArea_le_inv_beta {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (x₀ : Site4D L) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrM : r ≤ M 0) (ht1 : 1 ≤ t) (htM : t ≤ M 1) :
    0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re ∧
      (-Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) /
          ((2 * r : ℝ) * (2 * t : ℝ)) ≤
        (2 * stage1CancelRate N) / β := by
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  let q01 : { q : Fin 4 × Fin 4 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
  let p01 : Plaquette4D L := ⟨(x₀, 0, 1), show (0 : Fin 4) < 1 by decide⟩
  -- Plane `(0, 1)` avoids axis `3` directly, requiring only `Real.log β ≤ (L 3 : ℝ)`!
  have hpeierls01 :
      wilsonExpectation N L β
          (plaqWeightExp (fun p' => if p' ∈ ({p01} : Finset (Plaquette4D L)) then β else 0)) ≤
        Real.exp (stage1CancelRate N) := by
    let w_site : Site4D L → ℝ := fun x => if x = x₀ then β else 0
    have hw_eq : (fun p' : Plaquette4D L =>
        if p' ∈ ({p01} : Finset (Plaquette4D L)) then β else 0) =
        planePlaqWeight q01 w_site id := by
      funext p'
      unfold planePlaqWeight
      dsimp only [w_site, id]
      by_cases hp' : p' = p01
      · subst hp'; simp [p01, q01]
      · simp only [Finset.mem_singleton, hp', ↓reduceIte]
        by_cases hq : p'.1.2 = q01.1
        · have hne_x : p'.1.1 ≠ x₀ := fun hx => hp' (by ext1; exact Prod.ext hx hq)
          simp [hq, hne_x]
        · simp [hq]
    rw [hw_eq]
    set V : ℕ := Fintype.card (Site4D L)
    have hV_pos : 0 < V := Fintype.card_pos_iff.mpr ⟨0⟩
    have hchess := planePlaqExpect_chessboard_4D (N := N) heven hM2 hβ_nn q01 w_site id
    have hfac : ∀ y : Site4D L,
        wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q01 w_site (fun _ => y))) ≤
          if y = x₀ then Real.exp (stage1CancelRate N * (V : ℝ)) else 1 := by
      intro y
      by_cases hy : y = x₀
      · subst hy; simp only [↓reduceIte]
        have hfn : planePlaqWeight q01 w_site (fun _ => y) =
            fun p' : Plaquette4D L => if p'.1.2 = q01.1 then β else 0 := by
          funext p'; unfold planePlaqWeight; simp [w_site]
        rw [hfn]
        exact wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 hN hL2 hβ1 hlogL3 _
          (fun _ => by split_ifs <;> linarith)
          (fun _ => by split_ifs <;> linarith)
          (fun p' hnz => by
            by_cases hp : p'.1.2 = q01.1
            · rw [hp]; decide
            · exfalso; exact hnz (by simp [hp]))
      · simp only [hy, ↓reduceIte]
        have hfn : planePlaqWeight (L := L) q01 w_site (fun _ => y) =
            fun _ : Plaquette4D L => (0 : ℝ) := by
          funext p'; unfold planePlaqWeight; simp [w_site, hy]
        rw [hfn]
        have h1 : plaqWeightExp (N := N) (fun _ : Plaquette4D L => (0 : ℝ)) = fun _ => 1 := by
          funext U; exact plaqWeightExp_zero U
        rw [h1, wilsonExpectation_const]
    have hprod_le :
        (∏ y : Site4D L,
          wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q01 w_site (fun _ => y)))) ≤
        (Real.exp (stage1CancelRate N)) ^ V := by
      calc (∏ y : Site4D L,
              wilsonExpectation N L β (plaqWeightExp (planePlaqWeight q01 w_site (fun _ => y))))
          ≤ ∏ y : Site4D L, (if y = x₀ then Real.exp (stage1CancelRate N * (V : ℝ)) else 1) :=
            finset_prod_le_prod_real Finset.univ _ _
              (fun _ _ => le_of_lt (wilsonExpectation_plaqWeightExp_pos β _))
              (fun y _ => hfac y)
        _ = Real.exp (stage1CancelRate N * (V : ℝ)) := by simp
        _ = (Real.exp (stage1CancelRate N)) ^ V := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hV_pos)
      (le_of_lt (Real.exp_pos _)) (le_trans hchess hprod_le)
  have hdef01 := singlePlaquette_defect_le_of_peierls hβ_pos p01 hpeierls01
  set u : ℝ := wilsonExpectation N L β (fun U => (plaquetteHolonomy U p01).1.trace.re / (N : ℝ))
  have hu_half : (1 / 2 : ℝ) ≤ u := by
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have hu_pos : 0 < u := by linarith
  have hu_le1 : u ≤ 1 := by
    have h1 : (1 : ℝ) = wilsonExpectation N L β (fun _ => (1 : ℝ)) :=
      (wilsonExpectation_const β 1).symm
    rw [h1]
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
    have hc : Continuous (fun U : GaugeConfig N L =>
        ((plaquetteHolonomy U p01).1.trace.re / (N : ℝ)) * boltzmannWeight β U) :=
      (((Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy p01).subtype_val).matrix_trace)).div_const _)).mul
        (continuous_boltzmannWeight β)
    exact integral_mono
      (hc.integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))
      (((continuous_const (y := (1 : ℝ))).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right
        (by
          have hdef_nn := plaquetteDefect_nonneg (N := N) (by omega) U p01
          linarith)
        (le_of_lt (boltzmannWeight_pos β U))
  have hrect11 : (wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)).re = u := by
    dsimp only [u]
    unfold wilsonExpectationC wilsonExpectation
    rw [Complex.div_ofReal_re]
    congr 1
    have hcont : Continuous (fun U : GaugeConfig N L =>
        (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U) :=
      (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
        (continuous_rectWilsonLoop x₀ 1 1)
    have hre_comm :
        (∫ U : GaugeConfig N L,
          (boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U ∂(configHaar N L)).re =
        ∫ U : GaugeConfig N L,
          ((boltzmannWeight β U : ℂ) * rectWilsonLoop x₀ 1 1 U).re ∂(configHaar N L) :=
      (integral_re (hcont.integrable_of_hasCompactSupport (μ := configHaar N L)
        (HasCompactSupport.of_compactSpace _))).symm
    rw [hre_comm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [Complex.re_ofReal_mul]
    have hhol : rectLoopHolonomy x₀ 1 1 U = plaquetteHolonomy U p01 := by
      unfold rectLoopHolonomy plaquetteHolonomy
      dsimp only [lineHolonomy, shiftSiteN, p01]
      simp
    unfold rectWilsonLoop
    rw [hhol, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    ring
  have hu_le_norm : u ≤ ‖wilsonExpectationC N L β (rectWilsonLoop x₀ 1 1)‖ := by
    rw [← hrect11]; exact Complex.re_le_norm _
  have hdom := rectWilsonLoop_even_ge_plaquette_pow (N := N) (by omega)
    (heven 0) (heven 1) (by linarith [hM2 0]) (by linarith [hM2 1]) β x₀ hrM htM
  have hpow_le : u ^ (4 * r * t) ≤
      (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re :=
    le_trans (pow_le_pow_left₀ (le_of_lt hu_pos) hu_le_norm _) hdom
  have hW_pos : 0 < (wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re :=
    lt_of_lt_of_le (pow_pos hu_pos _) hpow_le
  refine ⟨hW_pos, ?_⟩
  have harea_pos : (0 : ℝ) < (2 * r : ℝ) * (2 * t : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
    positivity
  have hlog_le :
      (-Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) /
          ((2 * r : ℝ) * (2 * t : ℝ)) ≤ -Real.log u := by
    rw [div_le_iff₀ harea_pos]
    have h1 := Real.log_le_log (pow_pos hu_pos _) hpow_le
    rw [Real.log_pow] at h1
    have hcast : ((4 * r * t : ℕ) : ℝ) = (2 * r : ℝ) * (2 * t : ℝ) := by push_cast; ring
    rw [hcast] at h1
    linarith
  have hneg_log : -Real.log u ≤ 2 * (1 - u) := by
    rw [← Real.log_inv u]
    have h1 : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    have h2 : u⁻¹ - 1 ≤ 2 * (1 - u) := by
      have h3 : u⁻¹ - 1 = (1 - u) / u := by field_simp [ne_of_gt hu_pos]
      rw [h3, div_le_iff₀ hu_pos]
      nlinarith
    exact le_trans h1 h2
  calc (-Real.log ((wilsonExpectationC N L β (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) /
          ((2 * r : ℝ) * (2 * t : ℝ))
      ≤ -Real.log u := hlog_le
    _ ≤ 2 * (1 - u) := hneg_log
    _ ≤ 2 * (stage1CancelRate N / β) := mul_le_mul_of_nonneg_left hdef01 (by norm_num)
    _ = (2 * stage1CancelRate N) / β := by ring

private theorem indexedPlaquette_avg_variance_ge_inv_beta_sq {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    {ι : Type*} [Fintype ι] (i₀ : ι) (ps : ι → Plaquette4D L) :
    let O : GaugeConfig N L → ℝ :=
      fun U => (∑ i : ι, (plaquetteHolonomy U (ps i)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ))
    (((N : ℝ) ^ 2 - 1) / (1152 * (Fintype.card ι : ℝ) ^ 2 * (N : ℝ) ^ 2)) / β ^ 2 ≤
      sliceConnectedCorrelator N L β O 0 := by
  intro O
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have h1 := heven μ; have h2 := hM2 μ; omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  let e₀ : Link4D L := plaquetteBoundaryLinks (ps i₀) 0
  let w : ι → ℝ := fun _ => (1 : ℝ) / (Fintype.card ι : ℝ)
  have hO_idx :
      (fun U : GaugeConfig N L =>
        (∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + 0) = O := by
    funext U
    dsimp only [O, w]
    rw [add_zero, ← Finset.mul_sum, ← Finset.sum_div]
    field_simp [ne_of_gt hNr_pos, ne_of_gt hcard_pos]
  have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq hN hL2 hβ_pos e₀ ps w 0
  dsimp only at hds
  have hrhs_idx :
      (fun U : GaugeConfig N L =>
        ((∑ i : ι, w i * (((plaquetteHolonomy U (ps i)).1.trace.re) / (N : ℝ))) + 0 -
          linkGibbsUpdate e₀ β
            (fun W => (∑ i : ι, w i * (((plaquetteHolonomy W (ps i)).1.trace.re) / (N : ℝ))) + 0)
            U) ^ 2) =
      fun U => (O U - linkGibbsUpdate e₀ β O U) ^ 2 := by
    funext U; have hu := congrFun hO_idx U; rw [hu, hO_idx]
  rw [hrhs_idx] at hds
  have hμ_ge_half : ∀ i : ι,
      (1 / 2 : ℝ) ≤ wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ)) := by
    intro i
    have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs (ps i)
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  let S_inc := (Finset.univ : Finset ι).filter (fun i => e₀ ∈ boundaryFinset (ps i))
  have hi₀_mem : i₀ ∈ S_inc :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      Finset.mem_image_of_mem (plaquetteBoundaryLinks (ps i₀)) (Finset.mem_univ (0 : Fin 4))⟩
  have hsum_ge :
      1 / (2 * (Fintype.card ι : ℝ)) ≤
        ∑ i ∈ S_inc, w i * wilsonExpectation N L β
          (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ)) := by
    have hsingle := Finset.single_le_sum
      (f := fun i : ι => w i * wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ)))
      (fun i _ => mul_nonneg (by dsimp only [w]; positivity)
        (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (hμ_ge_half i)))
      hi₀_mem
    refine le_trans ?_ hsingle
    dsimp only [w]
    calc 1 / (2 * (Fintype.card ι : ℝ))
        = (1 / (Fintype.card ι : ℝ)) * (1 / 2 : ℝ) := by ring
      _ ≤ (1 / (Fintype.card ι : ℝ)) *
            wilsonExpectation N L β
              (fun U => (plaquetteHolonomy U (ps i₀)).1.trace.re / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hμ_ge_half i₀) (by positivity)
  have hsq_ge :
      1 / (4 * (Fintype.card ι : ℝ) ^ 2) ≤
        (∑ i ∈ S_inc, w i * wilsonExpectation N L β
          (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ))) ^ 2 := by
    calc 1 / (4 * (Fintype.card ι : ℝ) ^ 2)
        = (1 / (2 * (Fintype.card ι : ℝ))) ^ 2 := by ring
      _ ≤ (∑ i ∈ S_inc, w i * wilsonExpectation N L β
            (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_ge 2
  have hO_cont : Continuous O := by
    dsimp only [O]
    exact (continuous_finsetSum Finset.univ fun i _ =>
      Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy (ps i)).subtype_val).matrix_trace)).div_const _
  have hvar_decomp := wilsonVariance_eq_linkGibbsUpdate_fluct_add e₀ β hO_cont
  have hvar_rem_nn : 0 ≤ wilsonVariance N L β (linkGibbsUpdate e₀ β O) := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hC0_eq : sliceConnectedCorrelator N L β O 0 = wilsonVariance N L β O := by
    unfold sliceConnectedCorrelator wilsonVariance
    congr 1; funext U
    rw [Nat.cast_zero, timeShiftConfig_zero, sq]
  rw [hC0_eq]
  have hfluct_le : wilsonExpectation N L β (fun U => (O U - linkGibbsUpdate e₀ β O U) ^ 2) ≤
      wilsonVariance N L β O := by linarith
  refine le_trans ?_ (le_trans hds hfluct_le)
  calc (((N : ℝ) ^ 2 - 1) / (1152 * (Fintype.card ι : ℝ) ^ 2 * (N : ℝ) ^ 2)) / β ^ 2
      = (((N : ℝ) ^ 2 - 1) * (1 / (4 * (Fintype.card ι : ℝ) ^ 2))) /
          (288 * (N : ℝ) ^ 2 * β ^ 2) := by
          field_simp [ne_of_gt hcard_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
          ring
    _ ≤ (((N : ℝ) ^ 2 - 1) *
          (∑ i ∈ S_inc, w i * wilsonExpectation N L β
            (fun U => (plaquetteHolonomy U (ps i)).1.trace.re / (N : ℝ))) ^ 2) /
          (288 * (N : ℝ) ^ 2 * β ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hN21_pos))
          (by positivity)

private theorem allTime_poly_survival_of_sq_le_and_var {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ : ℕ}
    (heven0 : L 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β c₀ K : ℝ} {D : ℕ} (hβ1 : 1 ≤ β) (hc₀ : 0 < c₀) (hK : 0 < K)
    {O : GaugeConfig N L → ℝ}
    (hO_zero : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hsq : (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
      K * β ^ D * sliceConnectedCorrelator N L β O 1)
    (hvar : c₀ / β ^ 2 ≤ sliceConnectedCorrelator N L β O 0) :
    let C := sliceConnectedCorrelator N L β O
    (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C 1 ∧
      Real.log (C 0 / C 1) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β ∧
      ∀ {τ : ℕ}, τ ≤ M₀ →
        (c₀ / β ^ 2) * ((c₀ / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧
          Real.log (C 0 / C τ) ≤
            (τ : ℝ) * (Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
  intro C
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hC0_pos : 0 < C 0 := lt_of_lt_of_le (div_pos hc₀ (pow_pos hβ_pos 2)) hvar
  have hC1_nn : 0 ≤ C 1 :=
    sliceConnectedCorrelator_nonneg_all_times heven0 hM₀ hβ_nn hO_zero hO_gauge hO_cont 1
  have hKD_pos : 0 < K * β ^ D := mul_pos hK (pow_pos hβ_pos D)
  have hsq_lb : (c₀ / β ^ 2) ^ 2 ≤ K * β ^ D * C 1 :=
    le_trans (pow_le_pow_left₀ (by positivity) hvar 2) hsq
  have hC1_lb : (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C 1 := by
    have h1 : (c₀ / β ^ 2) ^ 2 / (K * β ^ D) ≤ C 1 := (div_le_iff₀' hKD_pos).mpr hsq_lb
    have h2 : (c₀ / β ^ 2) ^ 2 / (K * β ^ D) = (c₀ ^ 2 / K) / β ^ (D + 4) := by
      rw [div_pow, pow_add]
      field_simp [ne_of_gt hK, ne_of_gt hβ_pos]
    rwa [h2] at h1
  have hC1_pos : 0 < C 1 := lt_of_lt_of_le (by positivity) hC1_lb
  have hrat_ub : C 0 / C 1 ≤ (K / c₀) * β ^ (D + 2) := by
    rw [div_le_iff₀ hC1_pos]
    have h1 : C 0 * (c₀ / β ^ 2) ≤ K * β ^ D * C 1 := by
      have hm := mul_le_mul_of_nonneg_left hvar (le_of_lt hC0_pos)
      change C 0 * (c₀ / β ^ 2) ≤ C 0 * C 0 at hm
      rw [← sq] at hm
      exact le_trans hm hsq
    have hcb_pos : 0 < c₀ / β ^ 2 := by positivity
    have h2 : C 0 ≤ (K * β ^ D * C 1) / (c₀ / β ^ 2) := (le_div_iff₀ hcb_pos).mpr h1
    have h3 : (K * β ^ D * C 1) / (c₀ / β ^ 2) = (K / c₀) * β ^ (D + 2) * C 1 := by
      rw [pow_add]
      field_simp [ne_of_gt hc₀, ne_of_gt hβ_pos]
    rwa [h3] at h2
  have hlog1 : Real.log (C 0 / C 1) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β := by
    have h := Real.log_le_log (div_pos hC0_pos hC1_pos) hrat_ub
    rwa [Real.log_mul (ne_of_gt (div_pos hK hc₀)) (ne_of_gt (pow_pos hβ_pos _)),
      Real.log_pow] at h
  have hrat_lb : (c₀ / K) / β ^ (D + 2) ≤ C 1 / C 0 := by
    have hinv := inv_anti₀ (div_pos hC0_pos hC1_pos) hrat_ub
    rw [inv_div] at hinv
    have hrew : ((K / c₀) * β ^ (D + 2))⁻¹ = (c₀ / K) / β ^ (D + 2) := by
      field_simp [ne_of_gt hK, ne_of_gt hc₀, ne_of_gt hβ_pos]
    rwa [hrew] at hinv
  refine ⟨hC1_lb, hlog1, fun {τ} hτ => ?_⟩
  have hpow_tau := sliceConnectedCorrelator_ge_pow_unit_ratio heven0 hM₀ hβ_nn
    hO_zero hO_gauge hO_cont hτ
  change C 0 * (C 1 / C 0) ^ τ ≤ C τ at hpow_tau
  have htau_lb : (c₀ / β ^ 2) * ((c₀ / K) / β ^ (D + 2)) ^ τ ≤ C τ := by
    refine le_trans ?_ hpow_tau
    exact mul_le_mul hvar (pow_le_pow_left₀ (by positivity) hrat_lb τ)
      (by positivity) (le_of_lt hC0_pos)
  have hCτ_pos : 0 < C τ := lt_of_lt_of_le (by positivity) htau_lb
  have hdiv_tau : C 0 / C τ ≤ (C 0 / C 1) ^ τ := by
    have hp_pos : 0 < (C 1 / C 0) ^ τ := pow_pos (div_pos hC1_pos hC0_pos) τ
    have h1 : C 0 / C τ ≤ C 0 / (C 0 * (C 1 / C 0) ^ τ) :=
      div_le_div_of_nonneg_left (le_of_lt hC0_pos) (mul_pos hC0_pos hp_pos) hpow_tau
    have h2 : C 0 / (C 0 * (C 1 / C 0) ^ τ) = (C 0 / C 1) ^ τ := by
      rw [div_mul_eq_div_div, div_self (ne_of_gt hC0_pos), one_div, ← inv_pow, inv_div]
    rwa [h2] at h1
  have hlog_tau :
      Real.log (C 0 / C τ) ≤
        (τ : ℝ) * (Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
    have h1 := Real.log_le_log (div_pos hC0_pos hCτ_pos) hdiv_tau
    rw [Real.log_pow] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg τ))
  exact ⟨htau_lb, hlog_tau⟩

/-- **Constructive (`∃ β₀`-Free) All-Time Polynomial Weak-Coupling Positive-Time Correlator
Survival & Logarithmic Effective-Mass Ceiling**:
Eliminates the non-constructive compactness existential `∃ β₀` from
`weakCoupling_positiveTime_correlator_poly_lower_and_log_mass_ceiling` and extends polynomial
survival from `τ = 1` to **all Euclidean time lags `0 ≤ τ ≤ M 0`**: for every `N ≥ 2`, every even
4D periodic torus `L μ = 2 * M μ`, and **every** `β ≥ constructiveWeakCouplingThreshold N`
(`= max 2 (2 * stage1CancelRate N)`) with spatial logarithmic extent
`∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)` (and **zero** `Real.log β ≤ L 0` requirement!):
1. **Single spatial plaquette `zeroSliceSpatialPlaquette x`** (`∀ μ, 2 ≤ M μ`): sharp `(4 N² + 4)`
   unit-time polynomial lower bound, `O(N² ln β)` effective-mass ceiling, and all-time survival
   `(c_var_sp / β²) * ((c_var_sp / spatialPlaqSharpPolyConst N) / β ^ (4 N² + 2)) ^ τ ≤ C_sp τ`
   for all `τ ≤ M 0`;
2. **`S₃`-symmetric cubic scalar plaquette `zeroSliceCubicScalarPlaquette x`** (`∀ μ, 2 ≤ M μ`):
   unit-time polynomial lower bound, `O_N(ln β)` effective-mass ceiling, and all-time polynomial
   survival across all `τ ≤ M 0`;
3. **12-plaquette `O_h`-symmetric scalar glueball clover `zeroSliceOctahedralScalarPlaquette x`**
   (`2 ≤ M 0`, `∀ i : Fin 3, 3 ≤ M i.succ`): 4× sharper unit-time prefactor (`c_var_oct =
   (N² - 1) / (165888 N²)`, improving `1 / 331776` by `2×`), `O_N(ln β)` effective-mass ceiling,
   and all-time polynomial survival across all `τ ≤ M 0`. -/
theorem constructive_weakCoupling_correlator_poly_survival_all_times {N : ℕ} (hN : 2 ≤ N) :
    let c_var_sp : ℝ := ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2)
    let c_var_cub : ℝ := ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2)
    let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2)
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x : Site4D L),
        let C_sp := sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x)
        (c_var_sp ^ 2 / spatialPlaqSharpPolyConst N) / β ^ (4 * N ^ 2 + 4) ≤ C_sp 1 ∧
        Real.log (C_sp 0 / C_sp 1) ≤
          Real.log (spatialPlaqSharpPolyConst N / c_var_sp) +
            ((4 * N ^ 2 + 2 : ℕ) : ℝ) * Real.log β ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var_sp / β ^ 2) *
            ((c_var_sp / spatialPlaqSharpPolyConst N) / β ^ (4 * N ^ 2 + 2)) ^ τ ≤ C_sp τ ∧
          Real.log (C_sp 0 / C_sp τ) ≤
            (τ : ℝ) * (Real.log (spatialPlaqSharpPolyConst N / c_var_sp) +
              ((4 * N ^ 2 + 2 : ℕ) : ℝ) * Real.log β))) ∧
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x : Site4D L),
        let C_cub := sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x)
        (c_var_cub ^ 2 / cubicPlaqPolyConst N) / β ^ (cubicPlaqPolyDeg N + 4) ≤ C_cub 1 ∧
        Real.log (C_cub 0 / C_cub 1) ≤
          Real.log (cubicPlaqPolyConst N / c_var_cub) +
            ((cubicPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var_cub / β ^ 2) *
            ((c_var_cub / cubicPlaqPolyConst N) / β ^ (cubicPlaqPolyDeg N + 2)) ^ τ ≤ C_cub τ ∧
          Real.log (C_cub 0 / C_cub τ) ≤
            (τ : ℝ) * (Real.log (cubicPlaqPolyConst N / c_var_cub) +
              ((cubicPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β))) ∧
    (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
      (∀ μ : Fin 4, L μ = 2 * M μ) → 2 ≤ M 0 → (∀ i : Fin 3, 3 ≤ M i.succ) →
      ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x : Site4D L),
        let C_oct := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
        (c_var_oct ^ 2 / octahedralPlaqPolyConst N) / β ^ (octahedralPlaqPolyDeg N + 4) ≤ C_oct 1 ∧
        Real.log (C_oct 0 / C_oct 1) ≤
          Real.log (octahedralPlaqPolyConst N / c_var_oct) +
            ((octahedralPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var_oct / β ^ 2) *
            ((c_var_oct / octahedralPlaqPolyConst N) / β ^ (octahedralPlaqPolyDeg N + 2)) ^ τ ≤
              C_oct τ ∧
          Real.log (C_oct 0 / C_oct τ) ≤
            (τ : ℝ) * (Real.log (octahedralPlaqPolyConst N / c_var_oct) +
              ((octahedralPlaqPolyDeg N + 2 : ℕ) : ℝ) * Real.log β))) := by
  intro c_var_sp c_var_cub c_var_oct
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hc_sp_pos : 0 < c_var_sp := by dsimp only [c_var_sp]; positivity
  have hc_cub_pos : 0 < c_var_cub := by dsimp only [c_var_cub]; positivity
  have hc_oct_pos : 0 < c_var_oct := by dsimp only [c_var_oct]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro L _ M heven hM2 β hβ hlogLs x
    have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := by linarith
    have hvar_raw := indexedPlaquette_avg_variance_ge_inv_beta_sq hN heven hM2 hβ hlogLs
      () (fun _ : Unit => zeroSlicePlaquette12 x)
    dsimp only at hvar_raw
    have hO_sp :
        (fun U : GaugeConfig N L =>
          (∑ _i : Unit, (plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re) /
            ((Fintype.card Unit : ℝ) * (N : ℝ))) = zeroSliceSpatialPlaquette x := by
      funext U; unfold zeroSliceSpatialPlaquette; simp
    have hc_eq :
        ((N : ℝ) ^ 2 - 1) / (1152 * (Fintype.card Unit : ℝ) ^ 2 * (N : ℝ) ^ 2) = c_var_sp := by
      dsimp only [c_var_sp]; simp
    rw [hO_sp, hc_eq] at hvar_raw
    have hsq := zeroSliceSpatialPlaquette_correlator_zero_sq_le_sharp_poly_one_of_log_le
      hN heven hM2 hβ2 (hlogLs 2) x
    exact allTime_poly_survival_of_sq_le_and_var (heven 0) (hM2 0) hβ1 hc_sp_pos
      (spatialPlaqSharpPolyConst_pos N)
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x)
      hsq hvar_raw
  · intro L _ M heven hM2 β hβ hlogLs x
    have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := by linarith
    let q0 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    have hvar_raw := indexedPlaquette_avg_variance_ge_inv_beta_sq hN heven hM2 hβ hlogLs
      q0 (zeroSliceSpatialPlanePlaquette x)
    dsimp only at hvar_raw
    have hcard3 : (Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) = 3 := by
      have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
      exact_mod_cast hc
    have hO_cub :
        (fun U : GaugeConfig N L =>
          (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
            ((Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) * (N : ℝ))) =
        zeroSliceCubicScalarPlaquette x := by
      funext U; unfold zeroSliceCubicScalarPlaquette; rw [hcard3]
    have hc_eq :
        ((N : ℝ) ^ 2 - 1) /
          (1152 * (Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) ^ 2 * (N : ℝ) ^ 2) =
        c_var_cub := by
      rw [hcard3]; dsimp only [c_var_cub]; ring
    rw [hO_cub, hc_eq] at hvar_raw
    have hK_cub : 0 < cubicPlaqPolyConst N := by
      unfold cubicPlaqPolyConst; positivity
    have hsq := zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_poly_one hN heven hM2 hβ2 x
    exact allTime_poly_survival_of_sq_le_and_var (heven 0) (hM2 0) hβ1 hc_cub_pos hK_cub
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
      (zeroSliceCubicScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceCubicScalarPlaquette x)
      hsq hvar_raw
  · intro L _ M heven hM0 hMs3 β hβ hlogLs x
    have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
    have hβ1 : 1 ≤ β := by linarith
    have hM2 : ∀ μ : Fin 4, 2 ≤ M μ :=
      Fin.cases hM0 (fun i => le_trans (by decide : 2 ≤ 3) (hMs3 i))
    let c0 : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    have hvar_raw := indexedPlaquette_avg_variance_ge_inv_beta_sq hN heven hM2 hβ hlogLs
      c0 (zeroSliceCloverPlaquette x)
    dsimp only at hvar_raw
    have hcard12 : (Fintype.card CloverIdx : ℝ) = 12 := by
      rw [card_cloverIdx]; norm_num
    have hO_oct :
        (fun U : GaugeConfig N L =>
          (∑ c : CloverIdx, (plaquetteHolonomy U (zeroSliceCloverPlaquette x c)).1.trace.re) /
            ((Fintype.card CloverIdx : ℝ) * (N : ℝ))) =
        zeroSliceOctahedralScalarPlaquette x := by
      funext U; unfold zeroSliceOctahedralScalarPlaquette; rw [hcard12]
    have hc_eq :
        ((N : ℝ) ^ 2 - 1) / (1152 * (Fintype.card CloverIdx : ℝ) ^ 2 * (N : ℝ) ^ 2) =
        c_var_oct := by
      rw [hcard12]; dsimp only [c_var_oct]; ring
    rw [hO_oct, hc_eq] at hvar_raw
    have hsq := zeroSliceOctahedralScalarPlaquette_correlator_zero_sq_le_poly_one
      hN heven hM0 hMs3 hβ2 x
    exact allTime_poly_survival_of_sq_le_and_var (heven 0) hM0 hβ1 hc_oct_pos
      (octahedralPlaqPolyConst_pos N)
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceOctahedralScalarPlaquette x)
      hsq hvar_raw

end TruthMines.YangMills4DMassGap


