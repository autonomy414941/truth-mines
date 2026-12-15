module

public import TruthMines.TwinPrimeParityBarrier.CollarRoughRangeDecomposition

/-!
# Subdivision-Free Ramanujan-`L²` Fourth-Moment Dispersion and Unconditional Exponent Reduction `(log N)^{-59} → (log N)^{-23}`

This module unconditionally weakens the fourth-moment off-diagonal saving hypothesis in the unified
sub-BV master reduction for `TwinPrimeConjecture` ($H_1 = 2$) by **36 powers of `log N`**, lowering
the required saving exponent from **`59`** (`4 * (A + H_dyad) + 19` at `A = 1, H_dyad = 9`) down to
the **subdivision-independent sharp threshold `23`** (`4 * A + 19` at `A = 1`, completely free of
the dyadic subdivision parameter `H_dyad`):

1. **Harmonic Ramanujan Divisor Second Moment (`sum_Icc_divisors_card_sq_div_le`)**:
   Using `sum_Icc_divisors_card_sq_le` (`∑_{u ≤ X} τ(u)^2 ≤ X (1 + log X)^3`) across dyadic shells
   `2^k ≤ u < 2^{k+1}`, proves unconditionally for all `1 ≤ N`:
   `∑_{u = 1}^{N} τ(u)^2 / u ≤ 4 * (1 + log N)^4`.

2. **Pairwise-Disjoint Hyperbola Tiling `L²` Weight Bound
   (`sum_disjoint_boxes_vaughanAlpha_sq_mul_width_le`)**:
   Instead of bounding `∑_{u ∈ (U₁ b, U₂ b]} α_u^2 ≤ ∑_{u = 1}^{U₂ b} τ(u)^2 ≤ C_dyad (log N)^{18} ΔU (1 + log N)^3`
   on each subdivided interval (which overcounted `τ(u)^2` by the subdivision count `M(N) ≍ (log N)^{18}`
   and added `4 * H_dyad = 36` powers of `log N`), sums `(∑_{u ∈ I_b} α_u^2) * ΔV_b = ∑_{(u,v) ∈ Box(b)} α_u^2`
   across the **pairwise-disjoint** boxes `b ∈ B` inside `typeIIHyperbolaSet U₀ V₀ D N`, proving
   `∑_{b ∈ B} S_α(b) * ΔV(b) ≤ 4 * N * (1 + log N)^4` with **zero dependence on box fineness**.

3. **Subdivision-Free Residue-Averaged Type-II Dispersion & Exponent-`23` Budget Convergence
   (`abs_vaughanTypeIISmoothBoxFiberSum_le_subdivisionFree`,
   `subdivisionFreeFourthMomentBudget_eventually_lt_of_exp23`,
   `twinPrimeConjecture_of_exp23_quadOffDiag_and_roughPartSlices`)**:
   Applies Cauchy–Schwarz across `b ∈ B` to `√(S_α(b) ΔV(b)) * √(ΔU(b) ΔV(b))`, proving that
   `η_quad(N) ≤ C_quad / (1 + log N)^{23}` suffices unconditionally for the unified sub-BV master
   reduction to `TwinPrimeConjecture`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Unconditional Harmonic Ramanujan Second Moment `∑_{u ≤ N} τ(u)^2 / u ≤ 4 (1 + log N)^4` -/

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have hexp_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
    rw [hprod] at hmul
    linarith
  have hlog := Real.log_le_log hexp_pos hexp_le
  rwa [Real.log_exp] at hlog

/-- **Unconditional Harmonic Second Moment of the Divisor Function**:
For every `N ≥ 1`, `∑_{u = 1}^{N} τ(u)^2 / u ≤ 4 * (1 + log N)^4`. -/
theorem sum_Icc_divisors_card_sq_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ u ∈ Finset.Icc 1 N, ((u.divisors.card : ℝ) ^ 2) / (u : ℝ)) ≤
      4 * (1 + Real.log (N : ℝ)) ^ 4 := by
  set K := Nat.log 2 N
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlogN_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
  have hL_nn : (0 : ℝ) ≤ L := by dsimp [L]; linarith
  -- Partition `u ∈ Icc 1 N` by `k = Nat.log 2 u ∈ range (K + 1)`:
  have hpart :
      (∑ u ∈ Finset.Icc 1 N, ((u.divisors.card : ℝ) ^ 2) / (u : ℝ)) =
      ∑ k ∈ Finset.range (K + 1),
        ∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
          ((u.divisors.card : ℝ) ^ 2) / (u : ℝ) := by
    symm
    rw [← Finset.sum_biUnion]
    · congr 1
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, hu, _⟩; exact hu
      · rintro ⟨hu1, huN⟩
        refine ⟨Nat.log 2 u, ?_, ⟨hu1, huN⟩, rfl⟩
        have hmono : Nat.log 2 u ≤ K := Nat.log_mono_right huN
        omega
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ u hu
      have h1 := (Finset.mem_filter.mp (hs₁ hu)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hu)).2
      exact absurd (h1.symm.trans h2) hne
  rw [hpart]
  -- Each dyadic shell `k` contributes at most `2 * L ^ 3`:
  have hshell : ∀ k ∈ Finset.range (K + 1),
      (∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
        ((u.divisors.card : ℝ) ^ 2) / (u : ℝ)) ≤ 2 * L ^ 3 := by
    intro k _
    let X_k := min N (2 ^ (k + 1))
    have hXk_ge1 : 1 ≤ X_k := le_min hN (Nat.one_le_pow _ 2 (by decide))
    have hXk_le_N : X_k ≤ N := min_le_left _ _
    have hXk_le_pow : X_k ≤ 2 ^ (k + 1) := min_le_right _ _
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.one_le_pow k 2 (by decide))
    have hsub : (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k) ⊆ Finset.Icc 1 X_k := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hlog⟩
      rcases Finset.mem_Icc.mp huI with ⟨hu1, huN⟩
      have hlt : u < 2 ^ (k + 1) := by
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
      exact Finset.mem_Icc.mpr ⟨hu1, le_min huN (le_of_lt hlt)⟩
    have hterm : ∀ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
        ((u.divisors.card : ℝ) ^ 2) / (u : ℝ) ≤
          ((u.divisors.card : ℝ) ^ 2) / ((2 ^ k : ℕ) : ℝ) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hlog⟩
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp huI).1
      have hlo : 2 ^ k ≤ u := by
        rw [← hlog]
        exact Nat.pow_log_le_self 2 (by omega : u ≠ 0)
      exact div_le_div_of_nonneg_left (sq_nonneg _) hpow_pos (Nat.cast_le.mpr hlo)
    have hlogXk_le : 1 + Real.log (X_k : ℝ) ≤ L := by
      dsimp [L]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hXk_ge1) (Nat.cast_le.mpr hXk_le_N)]
    have hXk_r : (X_k : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
      have h1 : (X_k : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hXk_le_pow
      have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      linarith
    calc
      (∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
        ((u.divisors.card : ℝ) ^ 2) / (u : ℝ))
          ≤ ∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
              ((u.divisors.card : ℝ) ^ 2) / ((2 ^ k : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
            (u.divisors.card : ℝ) ^ 2) / ((2 ^ k : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ u ∈ Finset.Icc 1 X_k, (u.divisors.card : ℝ) ^ 2) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _) hpow_pos.le
      _ ≤ ((X_k : ℝ) * (1 + Real.log (X_k : ℝ)) ^ 3) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (sum_Icc_divisors_card_sq_le hXk_ge1) hpow_pos.le
      _ ≤ ((2 * ((2 ^ k : ℕ) : ℝ)) * L ^ 3) / ((2 ^ k : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hpow_pos.le
          refine mul_le_mul hXk_r (pow_le_pow_left₀ ?_ hlogXk_le 3) ?_ (by positivity)
          · have := Real.log_nonneg (Nat.one_le_cast.mpr hXk_ge1); linarith
          · have := Real.log_nonneg (Nat.one_le_cast.mpr hXk_ge1); positivity
      _ = 2 * L ^ 3 := by
          have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := ne_of_gt hpow_pos
          field_simp [hne]
  -- Bound the shell count `(K + 1 : ℝ) ≤ 2 * L`:
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hpow_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hpow_r : (2 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast hpow_le
    have hlog_pow : Real.log ((2 : ℝ) ^ K) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_pow
    have hlog2 := half_le_log_two
    have hK_r : (K : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    push_cast
    dsimp [L]
    linarith
  calc
    (∑ k ∈ Finset.range (K + 1),
      ∑ u ∈ (Finset.Icc 1 N).filter (fun u => Nat.log 2 u = k),
        ((u.divisors.card : ℝ) ^ 2) / (u : ℝ))
        ≤ ∑ _k ∈ Finset.range (K + 1), (2 * L ^ 3) := Finset.sum_le_sum hshell
    _ = ((K + 1 : ℕ) : ℝ) * (2 * L ^ 3) := by simp
    _ ≤ (2 * L) * (2 * L ^ 3) := mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 4 * L ^ 4 := by ring

/-! ### Part 2: Pairwise-Disjoint Hyperbola Tiling `L²` Weight Bound -/

/-- **Subdivision-Free `L²` Weight Sum Across Any Pairwise-Disjoint Tiling of `typeIIHyperbolaSet`**:
Because the boxes `typeIIBox U₁ U₂ V₁ V₂ b` (`b ∈ B`) are pairwise disjoint inside
`typeIIHyperbolaSet U₀ V₀ D N`, summing `(∑_{u ∈ (U₁ b, U₂ b]} α_u^2) * (V₂ b - V₁ b)` across all
`b ∈ B` avoids overcounting by box fineness and satisfies `≤ 4 * N * (1 + log N)^4`. -/
theorem sum_disjoint_boxes_vaughanAlpha_sq_mul_width_le
    {U₀ V₀ D N : ℕ} (hN : 1 ≤ N)
    (B : Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (_hV_ord : ∀ b ∈ B, V₁ b ≤ V₂ b)
    (hbox_sub : ∀ b ∈ B, typeIIBox U₁ U₂ V₁ V₂ b ⊆ typeIIHyperbolaSet U₀ V₀ D N)
    (hbox_disj : (B : Set ℕ).PairwiseDisjoint (typeIIBox U₁ U₂ V₁ V₂)) :
    (∑ b ∈ B,
      (∑ u ∈ Finset.Ioc (U₁ b) (U₂ b), (vaughanAlpha V₀ u) ^ 2) *
        ((V₂ b - V₁ b : ℕ) : ℝ)) ≤
      4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 := by
  -- Rewrite each box product as `∑ uv ∈ typeIIBox b, (vaughanAlpha V₀ uv.1) ^ 2`:
  have hbox_eq : ∀ b ∈ B,
      (∑ u ∈ Finset.Ioc (U₁ b) (U₂ b), (vaughanAlpha V₀ u) ^ 2) * ((V₂ b - V₁ b : ℕ) : ℝ) =
        ∑ uv ∈ typeIIBox U₁ U₂ V₁ V₂ b, (vaughanAlpha V₀ uv.1) ^ 2 := by
    intro b hb
    unfold typeIIBox
    rw [Finset.sum_product]
    have hcardV : ((Finset.Ioc (V₁ b) (V₂ b)).card : ℝ) = ((V₂ b - V₁ b : ℕ) : ℝ) := by
      rw [Nat.card_Ioc]
    rw [← hcardV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mul_comm]
  rw [Finset.sum_congr rfl hbox_eq, ← Finset.sum_biUnion hbox_disj]
  have hunion_sub : B.biUnion (typeIIBox U₁ U₂ V₁ V₂) ⊆
      (Finset.Icc 1 N).biUnion (fun u => (Finset.Icc 1 (N / u)).image (fun v => (u, v))) := by
    intro ⟨u, v⟩ huv
    rcases Finset.mem_biUnion.mp huv with ⟨b, hb, hbox⟩
    have hhyp := hbox_sub b hb hbox
    unfold typeIIHyperbolaSet at hhyp
    rcases Finset.mem_filter.mp hhyp with ⟨hprod, _, huv_le⟩
    rcases Finset.mem_product.mp hprod with ⟨hu_ioc, hv_ioc⟩
    rcases Finset.mem_Ioc.mp hu_ioc with ⟨hu_gt, hu_le⟩
    rcases Finset.mem_Ioc.mp hv_ioc with ⟨hv_gt, _⟩
    have hu1 : 1 ≤ u := by omega
    have hv1 : 1 ≤ v := by omega
    have hv_div : v ≤ N / u := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by rw [mul_comm]; exact huv_le)
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_Icc.mpr ⟨hu1, hu_le⟩, Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv1, hv_div⟩, rfl⟩⟩
  calc
    (∑ uv ∈ B.biUnion (typeIIBox U₁ U₂ V₁ V₂), (vaughanAlpha V₀ uv.1) ^ 2)
        ≤ ∑ uv ∈ (Finset.Icc 1 N).biUnion
            (fun u => (Finset.Icc 1 (N / u)).image (fun v => (u, v))),
            (vaughanAlpha V₀ uv.1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => sq_nonneg _)
    _ = ∑ u ∈ Finset.Icc 1 N,
          ∑ uv ∈ (Finset.Icc 1 (N / u)).image (fun v => (u, v)),
            (vaughanAlpha V₀ uv.1) ^ 2 := by
          refine Finset.sum_biUnion fun u₁ _ u₂ _ hne s hs₁ hs₂ ⟨u, v⟩ huv => ?_
          rcases Finset.mem_image.mp (hs₁ huv) with ⟨_, _, h1⟩
          rcases Finset.mem_image.mp (hs₂ huv) with ⟨_, _, h2⟩
          have eq1 : u₁ = u := (Prod.mk.inj h1).1
          have eq2 : u₂ = u := (Prod.mk.inj h2).1
          exact absurd (eq1.trans eq2.symm) hne
    _ = ∑ u ∈ Finset.Icc 1 N, (vaughanAlpha V₀ u) ^ 2 * ((N / u : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hinj : Set.InjOn (fun v : ℕ => (u, v)) (Finset.Icc 1 (N / u) : Set ℕ) := by
            intro v₁ _ v₂ _ h; exact (Prod.mk.inj h).2
          rw [Finset.sum_image hinj]
          simp [Nat.card_Icc, mul_comm]
    _ ≤ ∑ u ∈ Finset.Icc 1 N, ((u.divisors.card : ℝ) ^ 2) * ((N : ℝ) / (u : ℝ)) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hu).1
          have hα : (vaughanAlpha V₀ u) ^ 2 ≤ (u.divisors.card : ℝ) ^ 2 := by
            have habs := abs_vaughanAlpha_le_divisors_card V₀ u
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
          have hdiv : ((N / u : ℕ) : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
            rw [le_div_iff₀ hu_pos]
            exact_mod_cast Nat.div_mul_le_self N u
          exact mul_le_mul hα hdiv (Nat.cast_nonneg _) (sq_nonneg _)
    _ = (N : ℝ) * ∑ u ∈ Finset.Icc 1 N, ((u.divisors.card : ℝ) ^ 2) / (u : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_; ring
    _ ≤ (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (sum_Icc_divisors_card_sq_div_le hN) (Nat.cast_nonneg _)
    _ = 4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 := by ring

/-! ### Part 3: Subdivision-Free Type-II Dispersion & Exponent-`23` Master Reduction -/

/-- Sum of `(vaughanAlpha V₀ u)^2` across pairwise-disjoint residue fibers `a ∈ unitResiduesMod e`
is bounded by the interval sum on `Ioc U₁ U₂` (without passing through `Icc 1 U₂`). -/
private theorem sum_unitResiduesMod_vaughanAlpha_sq_le_Ioc
    (V₀ U₁ U₂ e : ℕ) :
    (∑ a ∈ unitResiduesMod e,
      ∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) ≤
      ∑ u ∈ Finset.Ioc U₁ U₂, (vaughanAlpha V₀ u) ^ 2 := by
  have hdisj : (unitResiduesMod e : Set ℕ).PairwiseDisjoint
      (fun a => residueFiber (Finset.Ioc U₁ U₂) e a) := by
    intro a₁ _ a₂ _ hne s hs₁ hs₂ u hu
    have h1 := (Finset.mem_filter.mp (hs₁ hu)).2
    have h2 := (Finset.mem_filter.mp (hs₂ hu)).2
    exact absurd (h1.symm.trans h2) hne
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro u hu
  rcases Finset.mem_biUnion.mp hu with ⟨a, _, hua⟩
  exact (Finset.mem_filter.mp hua).1

/-- **Subdivision-Free Residue-Averaged Fourth-Moment Bound on `vaughanTypeIISmoothBoxFiberSum`**:
Eliminates `C_dyad` (`(log N)^{18}`) completely from the off-diagonal fourth-moment term by applying
Cauchy–Schwarz across the pairwise-disjoint tiling `B` of `typeIIHyperbolaSet U₀ V₀ D N`. -/
theorem abs_vaughanTypeIISmoothBoxFiberSum_le_subdivisionFree
    (B : Finset ℕ) {z E₀ U₀ V₀ D N : ℕ} {η₄ : ℝ}
    (hN : 1 ≤ N) (hE₀ : 1 ≤ E₀) (hη_nn : 0 ≤ η₄)
    (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hbox_sub : ∀ b ∈ B, typeIIBox U₁ U₂ V₁ V₂ b ⊆ typeIIHyperbolaSet U₀ V₀ D N)
    (hbox_disj : (B : Set ℕ).PairwiseDisjoint (typeIIBox U₁ U₂ V₁ V₂))
    (hbox : ∀ b ∈ B,
      1 ≤ U₂ b ∧ 2 ≤ V₂ b ∧ V₁ b ≤ V₂ b ∧ E₀ ≤ V₂ b - V₁ b)
    (havg : ∀ b ∈ B, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))) ≤
        η₄ * (((U₂ b - U₁ b : ℕ) : ℝ) ^ 2 * ((V₂ b - V₁ b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :
    |vaughanTypeIISmoothBoxFiberSum z E₀ U₀ V₀ B U₁ U₂ V₁ V₂| ≤
      (∑ b ∈ B,
        4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
          Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
      4 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ)) *
        Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
        Real.sqrt (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) := by
  unfold vaughanTypeIISmoothBoxFiberSum
  let dom := B.sigma fun _b => (smoothShortOddModuli z E₀).sigma fun e => unitResiduesMod e
  let enc : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x => encodeFiberIdx x.1 x.2.1 x.2.2
  have hinj : Set.InjOn enc (dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, e₁, a₁⟩ _ ⟨b₂, e₂, a₂⟩ _ heq
    have h := congrArg decodeFiberIdx heq
    simp only [enc, decodeFiberIdx_encodeFiberIdx] at h
    rcases Prod.mk.inj h with ⟨hb, h2⟩
    rcases Prod.mk.inj h2 with ⟨he, ha⟩
    subst hb he ha
    rfl
  have hstep_abs :
      |∑ j ∈ smoothShortFiberSet B z E₀,
        ((ArithmeticFunction.moebius (decodeFiberIdx j).2.1 : ℝ) /
          Real.log (((U₂ (decodeFiberIdx j).1 * V₂ (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
          bilinearCorrelation
            (shortModulusUFiber U₁ U₂ j) (shortModulusVFiber V₁ V₂ j)
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
        ∑ b ∈ B, ∑ e ∈ smoothShortOddModuli z E₀, ∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))| := by
    change |∑ j ∈ dom.image enc, _| ≤ _
    rw [Finset.sum_image hinj, Finset.sum_sigma]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [Finset.sum_sigma]
    rcases hbox b hb with ⟨hU₂, hV₂, _, _⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    simp only [enc, shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx]
    have hlog_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < U₂ b * V₂ b by nlinarith))
    rw [abs_mul, abs_div, abs_of_pos hlog_pos]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact div_le_div_of_nonneg_right (by simpa using abs_moebius_cast_le_one e) hlog_pos.le
  let Sα : ℕ → ℝ := fun b => ∑ u ∈ Finset.Ioc (U₁ b) (U₂ b), (vaughanAlpha V₀ u) ^ 2
  have hSα_nn : ∀ b, 0 ≤ Sα b := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Bound each box `b ∈ B` without introducing `C_dyad`:
  have hbox_pt : ∀ b ∈ B,
      (∑ e ∈ smoothShortOddModuli z E₀, ∑ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
      (4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
        Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
      (2 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ))) *
        (Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) *
          Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ))) := by
    intro b hb
    rcases hbox b hb with ⟨hU₂, hV₂, _, hEV⟩
    let ΔU : ℝ := ((U₂ b - U₁ b : ℕ) : ℝ)
    let ΔV : ℝ := ((V₂ b - V₁ b : ℕ) : ℝ)
    let L3 : ℝ := (1 + Real.log (U₂ b : ℝ)) ^ 3
    have hΔU_nn : 0 ≤ ΔU := Nat.cast_nonneg _
    have hΔV_nn : 0 ≤ ΔV := Nat.cast_nonneg _
    have hlogV_pos : 0 < Real.log (V₂ b : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < V₂ b by omega))
    have hlog_le : Real.log (V₂ b : ℝ) ≤ Real.log ((U₂ b * V₂ b : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_left (V₂ b) hU₂))
    have hlogUV_pos : 0 < Real.log ((U₂ b * V₂ b : ℕ) : ℝ) := lt_of_lt_of_le hlogV_pos hlog_le
    have he_bound : ∀ e ∈ smoothShortOddModuli z E₀,
        (∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
          (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
            (2 * Real.sqrt (Real.sqrt η₄) *
              (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) * ((1 : ℝ) / (e : ℝ)) := by
      intro e he_sm
      have he_sh := smoothShortOddModuli_subset_shortOddModuli z E₀ he_sm
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_sh).1 with ⟨he1, heE₀⟩
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      let A : ℕ → ℝ := fun a =>
        ∑ u ∈ residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a, (vaughanAlpha V₀ u) ^ 2
      let Q : ℕ → ℝ := fun a =>
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
          (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
      have hA_nn : ∀ a, 0 ≤ A a := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hQ_nn : ∀ a, 0 ≤ Q a := fun _ => fourthMomentProgressionOffDiag_nonneg _ _
      have hpt_a : ∀ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
            ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) +
              Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
        intro a ha_mem
        let U_a := residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a
        let V_a := residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a)
        let B_a : ℝ := ∑ v ∈ V_a, (vaughanBeta U₀ v) ^ 2
        have ha_cop : Nat.Coprime a e := (Finset.mem_filter.mp ha_mem).2
        have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 ha_cop
        have hU_pos : ∀ u ∈ U_a, 1 ≤ u := fun u hu => by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1; omega
        have hdisp := abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment
          U_a V_a (vaughanAlpha V₀) (vaughanBeta U₀) hU_pos
        have hB_le : B_a ≤ (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by
          calc
            B_a ≤ ∑ _v ∈ V_a, (Real.log (V₂ b : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun v hv => ?_
              rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1 with ⟨hv_lo, hv_hi⟩
              have habs : |vaughanBeta U₀ v| ≤ Real.log (V₂ b : ℝ) :=
                (abs_vaughanBeta_le_log U₀ v).trans
                  (Real.log_le_log (by exact_mod_cast (show 0 < v by omega)) (Nat.cast_le.mpr hv_hi))
              have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
              rwa [sq_abs] at hsq
            _ = (Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ) := by simp [mul_comm]
        have hVa_le : (V_a.card : ℝ) ≤ (2 * ΔV) / (e : ℝ) := by
          have hcb := (card_residueFiber_Ioc_bounds (V₁ b) (V₂ b) he1 hp_lt).2
          have hdiv_le : (((V₂ b - V₁ b) / e : ℕ) : ℝ) ≤ ΔV / (e : ℝ) := by
            dsimp [ΔV]; rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (V₂ b - V₁ b) e
          have h1_le : (1 : ℝ) ≤ ΔV / (e : ℝ) := by
            dsimp [ΔV]; rw [le_div_iff₀ he_pos, one_mul]; exact Nat.cast_le.mpr (heE₀.trans hEV)
          have hcb_r : (V_a.card : ℝ) ≤ (((V₂ b - V₁ b) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
          linarith [show (2 * ΔV) / (e : ℝ) = ΔV / (e : ℝ) + ΔV / (e : ℝ) by ring]
        have hsqrt_AB :
            (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a) ≤
              Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := by
          have h1 : Real.sqrt (A a * B_a) ≤
              Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
            calc
              Real.sqrt (A a * B_a)
                  ≤ Real.sqrt (A a * ((Real.log (V₂ b : ℝ)) ^ 2 * (V_a.card : ℝ))) :=
                    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le (hA_nn a))
              _ = Real.sqrt ((Real.log (V₂ b : ℝ)) ^ 2 * (A a * (V_a.card : ℝ))) := by ring_nf
              _ = Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by
                    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogV_pos.le,
                      Real.sqrt_mul (hA_nn a)]
          have hrat : Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ) ≤ 1 :=
            (div_le_one hlogUV_pos).mpr hlog_le
          calc
            (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)
                ≤ (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                    (Real.log (V₂ b : ℝ) * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (Real.log (V₂ b : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                  (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) := by ring
            _ ≤ 1 * (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hrat (by positivity)
            _ = Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ) := one_mul _
        have hdiag :
            (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a * (V_a.card : ℝ)) ≤
              ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) := by
          rw [Real.sqrt_mul (mul_nonneg (hA_nn a) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
            ← mul_assoc]
          calc
            ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
                Real.sqrt (V_a.card : ℝ)
                ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (V_a.card : ℝ) :=
                  mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
            _ = (V_a.card : ℝ) * Real.sqrt (A a) := by
                  rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
            _ ≤ ((2 * ΔV) / (e : ℝ)) * Real.sqrt (A a) :=
                  mul_le_mul_of_nonneg_right hVa_le (Real.sqrt_nonneg _)
        have hoff :
            (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
                (Real.sqrt (A a * B_a) * Real.sqrt (Real.sqrt (Q a))) ≤
              Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
          rw [← mul_assoc]
          calc
            ((1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) * Real.sqrt (A a * B_a)) *
                Real.sqrt (Real.sqrt (Q a))
                ≤ (Real.sqrt (A a) * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (Real.sqrt (Q a)) :=
                  mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
            _ = Real.sqrt (V_a.card : ℝ) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by ring
            _ ≤ Real.sqrt ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVa_le) (by positivity)
        have hmul_disp := mul_le_mul_of_nonneg_left hdisp
          (by positivity : 0 ≤ (1 : ℝ) / Real.log ((U₂ b * V₂ b : ℕ) : ℝ))
        rw [mul_add] at hmul_disp
        exact hmul_disp.trans (add_le_add hdiag hoff)
      have hcard_le_e : ((unitResiduesMod e).card : ℝ) ≤ (e : ℝ) := by
        have hsub : unitResiduesMod e ⊆ Finset.range e := Finset.filter_subset _ _
        exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))
      have hsum_A_U₂ : (∑ a ∈ unitResiduesMod e, A a) ≤ (U₂ b : ℝ) * L3 :=
        sum_unitResiduesMod_vaughanAlpha_sq_le V₀ (U₁ b) (U₂ b) e hU₂
      have hsum_A_Ioc : (∑ a ∈ unitResiduesMod e, A a) ≤ Sα b :=
        sum_unitResiduesMod_vaughanAlpha_sq_le_Ioc V₀ (U₁ b) (U₂ b) e
      have hcs_diag :
          (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
            Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
          (fun _ => (1 : ℝ)) (fun a => Real.sqrt (A a))
        have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
            ∑ a ∈ unitResiduesMod e, A a :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        rw [hsqA] at hcs
        exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hcard_le_e)
          (Real.sqrt_le_sqrt hsum_A_U₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hcs_Q1 :
          (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
            Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ)) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
          (fun _ => (1 : ℝ)) (fun a => Real.sqrt (Q a))
        have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Q a)) ^ 2) =
            ∑ a ∈ unitResiduesMod e, Q a :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hQ_nn a)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        rw [hsqQ] at hcs
        have hprod_Q :
            ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a) ≤
              η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
          calc
            ((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)
                ≤ (e : ℝ) * (η₄ * (ΔU ^ 2 * ΔV ^ 2) / (e : ℝ) ^ 3) :=
                  mul_le_mul hcard_le_e (havg b hb e he_sm)
                    (Finset.sum_nonneg fun a _ => hQ_nn a) he_pos.le
            _ = η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2 := by
                  have hne : (e : ℝ) ≠ 0 := ne_of_gt he_pos
                  field_simp [hne]
        calc
          (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
              ≤ Real.sqrt ((unitResiduesMod e).card : ℝ) *
                  Real.sqrt (∑ a ∈ unitResiduesMod e, Q a) := hcs
          _ = Real.sqrt (((unitResiduesMod e).card : ℝ) * (∑ a ∈ unitResiduesMod e, Q a)) :=
                (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
          _ ≤ Real.sqrt (η₄ * ((ΔU * ΔV) / (e : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_Q
          _ = Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ)) := by
                rw [Real.sqrt_mul hη_nn, Real.sqrt_sq (by positivity)]
      have hcs_off :
          (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
            Real.sqrt (Sα b) * (Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ))) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
          (fun a => Real.sqrt (A a)) (fun a => Real.sqrt (Real.sqrt (Q a)))
        have hsqA : (∑ a ∈ unitResiduesMod e, (Real.sqrt (A a)) ^ 2) =
            ∑ a ∈ unitResiduesMod e, A a :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hA_nn a)
        have hsqQ : (∑ a ∈ unitResiduesMod e, (Real.sqrt (Real.sqrt (Q a))) ^ 2) =
            ∑ a ∈ unitResiduesMod e, Real.sqrt (Q a) :=
          Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Real.sqrt_nonneg _)
        rw [hsqA, hsqQ] at hcs
        have hsQ : Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a)) ≤
            Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) := by
          calc
            Real.sqrt (∑ a ∈ unitResiduesMod e, Real.sqrt (Q a))
                ≤ Real.sqrt (Real.sqrt η₄ * ((ΔU * ΔV) / (e : ℝ))) := Real.sqrt_le_sqrt hcs_Q1
            _ = Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)) :=
                  Real.sqrt_mul (Real.sqrt_nonneg _) _
        exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hsum_A_Ioc) hsQ
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hsum_a :
          (∑ a ∈ unitResiduesMod e,
            (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
              |bilinearCorrelation
                (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
                (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
                (vaughanAlpha V₀) (vaughanBeta U₀)
                (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
            ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) +
              Real.sqrt ((2 * ΔV) / (e : ℝ)) *
                (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) := by
        refine (Finset.sum_le_sum hpt_a).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hdiag_e :
          ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a)) ≤
            (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
        have hsq_e : Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) = (e : ℝ) := Real.mul_self_sqrt he_pos.le
        have hne_se : Real.sqrt (e : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr he_pos)
        calc
          ((2 * ΔV) / (e : ℝ)) * (∑ a ∈ unitResiduesMod e, Real.sqrt (A a))
              ≤ ((2 * ΔV) / (e : ℝ)) * (Real.sqrt (e : ℝ) * Real.sqrt ((U₂ b : ℝ) * L3)) :=
                mul_le_mul_of_nonneg_left hcs_diag (by positivity)
          _ = (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
                nth_rw 1 [← hsq_e]; field_simp [hne_se]
      have hoff_e :
          Real.sqrt ((2 * ΔV) / (e : ℝ)) *
              (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a))) ≤
            (2 * Real.sqrt (Real.sqrt η₄) *
              (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) * ((1 : ℝ) / (e : ℝ)) := by
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have hsV : Real.sqrt ((2 * ΔV) / (e : ℝ)) ≤ 2 * Real.sqrt (ΔV / (e : ℝ)) := by
          rw [show (2 * ΔV) / (e : ℝ) = 2 * (ΔV / (e : ℝ)) by ring, Real.sqrt_mul zero_le_two]
          exact mul_le_mul_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg _)
        have hsUV : Real.sqrt ((ΔU * ΔV) / (e : ℝ)) = Real.sqrt ΔU * Real.sqrt (ΔV / (e : ℝ)) := by
          rw [show (ΔU * ΔV) / (e : ℝ) = ΔU * (ΔV / (e : ℝ)) by ring, Real.sqrt_mul hΔU_nn]
        have hsqVe : Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (ΔV / (e : ℝ)) = ΔV / (e : ℝ) :=
          Real.mul_self_sqrt (div_nonneg hΔV_nn he_pos.le)
        have hprod_sqrt :
            Real.sqrt (Sα b) * Real.sqrt ΔU * ΔV =
              Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV) := by
          rw [Real.sqrt_mul (hSα_nn b), Real.sqrt_mul hΔU_nn]
          have hsqV : Real.sqrt ΔV * Real.sqrt ΔV = ΔV := Real.mul_self_sqrt hΔV_nn
          calc
            Real.sqrt (Sα b) * Real.sqrt ΔU * ΔV
                = Real.sqrt (Sα b) * Real.sqrt ΔU * (Real.sqrt ΔV * Real.sqrt ΔV) := by rw [hsqV]
            _ = (Real.sqrt (Sα b) * Real.sqrt ΔV) * (Real.sqrt ΔU * Real.sqrt ΔV) := by ring
        calc
          Real.sqrt ((2 * ΔV) / (e : ℝ)) *
              (∑ a ∈ unitResiduesMod e, Real.sqrt (A a) * Real.sqrt (Real.sqrt (Q a)))
              ≤ (2 * Real.sqrt (ΔV / (e : ℝ))) *
                  (Real.sqrt (Sα b) * (Real.sqrt (Real.sqrt η₄) * Real.sqrt ((ΔU * ΔV) / (e : ℝ)))) :=
                mul_le_mul hsV hcs_off (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 2 * Real.sqrt (Real.sqrt η₄) * (Real.sqrt (Sα b) * Real.sqrt ΔU) *
                (Real.sqrt (ΔV / (e : ℝ)) * Real.sqrt (ΔV / (e : ℝ))) := by
                rw [hsUV]; ring
          _ = 2 * Real.sqrt (Real.sqrt η₄) * (Real.sqrt (Sα b) * Real.sqrt ΔU * ΔV) *
                ((1 : ℝ) / (e : ℝ)) := by
                rw [hsqVe]; ring
          _ = (2 * Real.sqrt (Real.sqrt η₄) *
                (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) * ((1 : ℝ) / (e : ℝ)) := by
                rw [hprod_sqrt]
      exact hsum_a.trans (add_le_add hdiag_e hoff_e)
    have hsub_Icc : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
      (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
    calc
      (∑ e ∈ smoothShortOddModuli z E₀, ∑ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
            (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|)
          ≤ ∑ e ∈ smoothShortOddModuli z E₀,
              ((2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
                (2 * Real.sqrt (Real.sqrt η₄) *
                  (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) * ((1 : ℝ) / (e : ℝ))) :=
            Finset.sum_le_sum he_bound
      _ ≤ ∑ e ∈ Finset.Icc 1 E₀,
            ((2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * ((1 : ℝ) / Real.sqrt (e : ℝ)) +
              (2 * Real.sqrt (Real.sqrt η₄) *
                (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) * ((1 : ℝ) / (e : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
      _ = (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) *
            (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / Real.sqrt (e : ℝ)) +
          (2 * Real.sqrt (Real.sqrt η₄) *
            (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) *
            (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) * (2 * Real.sqrt (E₀ : ℝ)) +
          (2 * Real.sqrt (Real.sqrt η₄) *
            (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV))) *
            (1 + Real.log (E₀ : ℝ)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (sum_Icc_inv_sqrt_le_two_mul_sqrt E₀) (by positivity))
              (mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hE₀) (by positivity))
      _ = (4 * Real.sqrt (E₀ : ℝ) * ΔV * Real.sqrt ((U₂ b : ℝ) * L3)) +
          (2 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ))) *
            (Real.sqrt (Sα b * ΔV) * Real.sqrt (ΔU * ΔV)) := by ring
  -- Sum over `b ∈ B` via Cauchy–Schwarz and `sum_disjoint_boxes_vaughanAlpha_sq_mul_width_le`:
  have hcs_B :
      (∑ b ∈ B,
        Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) *
          Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ))) ≤
      (2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
        Real.sqrt (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt B
      (fun b => Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)))
      (fun b => Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)))
    have hsq1 : (∑ b ∈ B, (Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ))) ^ 2) =
        ∑ b ∈ B, Sα b * ((V₂ b - V₁ b : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun b _ =>
        Real.sq_sqrt (mul_nonneg (hSα_nn b) (Nat.cast_nonneg _))
    have hsq2 : (∑ b ∈ B, (Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ))) ^ 2) =
        ∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun b _ =>
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [hsq1, hsq2] at hcs
    have hV_ord : ∀ b ∈ B, V₁ b ≤ V₂ b := fun b hb => (hbox b hb).2.2.1
    have hdisj_sum := sum_disjoint_boxes_vaughanAlpha_sq_mul_width_le
      (U₀ := U₀) (V₀ := V₀) (D := D) hN B U₁ U₂ V₁ V₂ hV_ord hbox_sub hbox_disj
    have h1log_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN))
    have hsqrt_4N : Real.sqrt (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4) =
        2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
      have hp4 : (1 + Real.log (N : ℝ)) ^ 4 = ((1 + Real.log (N : ℝ)) ^ 2) ^ 2 := by ring
      rw [hp4, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        Real.sqrt_sq (pow_nonneg h1log_nn 2)]
    exact hcs.trans (mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt hdisj_sum).trans_eq hsqrt_4N) (Real.sqrt_nonneg _))
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀))
  calc
    |vaughanTypeIISmoothBoxFiberSum z E₀ U₀ V₀ B U₁ U₂ V₁ V₂|
        ≤ ∑ b ∈ B,
            ((4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
                Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
              (2 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ))) *
                (Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) *
                  Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)))) :=
          hstep_abs.trans (Finset.sum_le_sum hbox_pt)
    _ = (∑ b ∈ B,
          4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
        (2 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ))) *
          ∑ b ∈ B,
            Real.sqrt (Sα b * ((V₂ b - V₁ b : ℕ) : ℝ)) *
              Real.sqrt (((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ b ∈ B,
          4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
        (2 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ))) *
          ((2 * Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) *
            Real.sqrt (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ))) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hcs_B (by positivity))
    _ = (∑ b ∈ B,
          4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3)) +
        4 * Real.sqrt (Real.sqrt η₄) * (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
          Real.sqrt (∑ b ∈ B, ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ)) := by ring

/-- **Unconditional Convergence of the Subdivision-Free Fourth-Moment Budget at Sharp Exponent `23`**:
Because `(1 + log E₀) * (1 + log N)^2 * √(1 + log N) * (log N)^2 ≤ (1 + log N)^{11/2}` whose fourth
power is `(1 + log N)^{22}`, saving exponent **`23`** (`η₄ N ≤ C₄ / (1 + log N)^{23}`, completely
independent of box subdivision fineness) guarantees strict `< ε₀ * twinSieveScale C₂ N` convergence
for every `C₄ ≥ 0` and `ε₀ > 0`. -/
theorem subdivisionFreeFourthMomentBudget_eventually_lt_of_exp23
    {C₂ C₄ θ_E ε₀ : ℝ}
    (hC₂ : 0 < C₂) (_hC₄ : 0 ≤ C₄)
    (_hθE0 : 0 ≤ θ_E) (hθE1 : θ_E ≤ 1) (hε₀ : 0 < ε₀)
    (η₄ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ C₄ / (1 + Real.log (N : ℝ)) ^ 23) :
    ∀ᶠ N : ℕ in Filter.atTop,
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (1 + Real.log (N : ℝ)) <
        ε₀ * twinSieveScale C₂ N := by
  let T_c : ℝ := 2 * C₂ * ε₀
  have hTc_pos : 0 < T_c := by dsimp [T_c]; positivity
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3, hη_nn, hη_hi,
    hlog_top.eventually_gt_atTop (max 1 ((256 * C₄ + 1) / T_c ^ 4))]
    with N hN3 hη0 hη_le hlog_big
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hlog_le_L : Real.log (N : ℝ) ≤ L := by dsimp [L]; linarith
  have h1logE_le_L : 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) ≤ L := by
    have hE_le : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) := by
      unfold R_scale
      have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      have hfl : ((⌊(N : ℝ) ^ θ_E⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) :=
        (Nat.floor_le (Real.rpow_nonneg hN_pos.le _)).trans
          ((Real.rpow_le_rpow_of_exponent_le h1 hθE1).trans_eq (Real.rpow_one _))
      push_cast
      exact max_le h1 hfl
    have hE_pos : (0 : ℝ) < ((R_scale θ_E N : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (one_le_R_scale θ_E N)
    dsimp [L]
    linarith [Real.log_le_log hE_pos hE_le]
  let F : ℝ :=
    4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
      L ^ 2 * Real.sqrt L * (Real.log (N : ℝ)) ^ 2
  let F_hi : ℝ := 4 * Real.sqrt (Real.sqrt (η₄ N)) * L ^ 5 * Real.sqrt L
  have hF_le_Fhi : F ≤ F_hi := by
    have h1 : (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤ L * L ^ 2 :=
      mul_le_mul h1logE_le_L (pow_le_pow_left₀ hlog_pos.le hlog_le_L 2)
        (sq_nonneg _) hL_pos.le
    calc
      F = (4 * Real.sqrt (Real.sqrt (η₄ N)) * L ^ 2 * Real.sqrt L) *
            ((1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
            dsimp [F]; ring
      _ ≤ (4 * Real.sqrt (Real.sqrt (η₄ N)) * L ^ 2 * Real.sqrt L) * (L * L ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = F_hi := by dsimp [F_hi]; ring
  have hFhi_sq : F_hi ^ 2 = 16 * Real.sqrt (η₄ N) * L ^ 11 := by
    have hs1 : (Real.sqrt (Real.sqrt (η₄ N))) ^ 2 = Real.sqrt (η₄ N) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs2 : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
    calc
      F_hi ^ 2 = 16 * (Real.sqrt (Real.sqrt (η₄ N))) ^ 2 * (L ^ 5) ^ 2 * (Real.sqrt L) ^ 2 := by
        dsimp [F_hi]; ring
      _ = 16 * Real.sqrt (η₄ N) * L ^ 11 := by rw [hs1, hs2]; ring
  have hFhi_pow4 : (F_hi ^ 2) ^ 2 ≤ (256 * C₄) / L := by
    have hs1 : (Real.sqrt (η₄ N)) ^ 2 = η₄ N := Real.sq_sqrt hη0
    have hL23 : L ^ 23 = L ^ 22 * L := by ring
    have hL22_ne : L ^ 22 ≠ 0 := ne_of_gt (pow_pos hL_pos 22)
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    calc
      (F_hi ^ 2) ^ 2 = 256 * (Real.sqrt (η₄ N)) ^ 2 * (L ^ 11) ^ 2 := by
        rw [hFhi_sq]; ring
      _ = 256 * η₄ N * L ^ 22 := by rw [hs1]; ring
      _ ≤ 256 * (C₄ / L ^ 23) * L ^ 22 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num)) (by positivity)
      _ = (256 * C₄) / L := by
        rw [hL23]; field_simp [hL22_ne, hL_ne]
  have hFhi4_lt : (F_hi ^ 2) ^ 2 < (T_c ^ 2) ^ 2 := by
    have hgt : (256 * C₄ + 1) / T_c ^ 4 < L :=
      ((le_max_right _ _).trans_lt hlog_big).trans_le hlog_le_L
    have hmul_lt : 256 * C₄ < T_c ^ 4 * L := by
      have := (div_lt_iff₀ (pow_pos hTc_pos 4)).mp hgt
      linarith
    have hdiv_lt : (256 * C₄) / L < T_c ^ 4 := (div_lt_iff₀ hL_pos).mpr hmul_lt
    exact hFhi_pow4.trans_lt (hdiv_lt.trans_eq (by ring))
  have hFhi2_lt : F_hi ^ 2 < T_c ^ 2 := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (sq_nonneg T_c) hge 2
    linarith
  have hFhi_lt : F_hi < T_c := by
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hTc_pos.le hge 2
    linarith
  have hF_lt : F < T_c := hF_le_Fhi.trans_lt hFhi_lt
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc
    (4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
        (N : ℝ) * L ^ 2 * Real.sqrt L) * (Real.log (N : ℝ)) ^ 2
        = (N : ℝ) * F := by dsimp [F]; ring
    _ < (N : ℝ) * T_c := mul_lt_mul_of_pos_left hF_lt hN_pos
    _ = ε₀ * (2 * C₂ * (N : ℝ)) := by dsimp [T_c]; ring

open Classical in
/-- **Unified Sub-BV Master Reduction at Sharp Subdivision-Free Fourth-Moment Exponent `23`**:
Weakens the fourth-moment hypothesis on `positiveShiftQuadOffDiag` unconditionally from
`(1 + log N)^{-59}` down to **`(1 + log N)^{-23}`** (saving 36 powers of `log N` and decoupling the
hypothesis completely from the box subdivision parameter `H_dyad`), while preserving the
`IsOddWellFactorable` switched-triprime bound and the zero-error 4-slice `R₀ + R₁ + R₂ + R₃`
Crossing-Collar Regime-II decomposition. -/
theorem twinPrimeConjecture_of_exp23_quadOffDiag_and_roughPartSlices
    {C₂ C_BV C_quad θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCqu : 0 ≤ C_quad)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η_quad : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_quad N)
    (hη_exp23 : ∀ᶠ N : ℕ in Filter.atTop,
      η_quad N ≤ C_quad / (1 + Real.log (N : ℝ)) ^ 23)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeDecoupledMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeDecoupledDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftQuadOffDiag
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            η_quad N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let η₄ : ℕ → ℝ := fun N => η_quad N + 2 / (1 + Real.log (N : ℝ)) ^ 59
  have hη₄_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₄ N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_nn] with N hN1 h0
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    dsimp [η₄]; positivity
  have hη₄_hi23 : ∀ᶠ N : ℕ in Filter.atTop,
      η₄ N ≤ (C_quad + 2) / (1 + Real.log (N : ℝ)) ^ 23 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_exp23] with N hN1 hhi
    have h1_le_L : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have := Real.log_nonneg (Nat.one_le_cast.mpr hN1); linarith
    have hpow_le : (1 + Real.log (N : ℝ)) ^ 23 ≤ (1 + Real.log (N : ℝ)) ^ 59 :=
      pow_le_pow_right₀ h1_le_L (by decide)
    have hdiv_le : 2 / (1 + Real.log (N : ℝ)) ^ 59 ≤ 2 / (1 + Real.log (N : ℝ)) ^ 23 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 23) hpow_le
    dsimp [η₄]
    rw [add_div]
    linarith only [hhi, hdiv_le]
  have hev_D2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 2] with N hN
    exact Nat.le_floor hN
  have hev_pp := oddRoughNonPrimeVonMangoldtSum_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 1000 : ℝ)) hC₂ (by norm_num) Dfn Dfn (hev_D2.mono fun _ h => by omega)
  have hev_typeI := vaughanTypeIOddSmoothSum_eventually_lt_of_levelThird_liouville_bv
    (C₂ := C₂) (C_BV := C_BV) (ε₀ := (1 / 1000 : ℝ))
    hC₂ hCBV (by norm_num) M_BV hM_nn hM_ap hbv_liouville
  have hev_tri_unc := eventually_triprimeUncoveredTriples_card_lt
    (C₂ := C₂) (ε₀ := (1 / 2000 : ℝ)) hC₂ (by norm_num)
  have hev_swap := eventually_subBV_residueAvg_of_longInnerPositiveShift
  have hev_rw := eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_slices := eventually_subBV_shiftedPrimeSum_eq_roughPartSlices
  have hCd : (0 : ℝ) ≤ (2 : ℝ) ^ 19 := pow_nonneg zero_le_two 19
  have hCl : (0 : ℝ) ≤ 3 * (3 : ℝ) ^ 18 :=
    mul_nonneg zero_le_three (pow_nonneg zero_le_three 18)
  have hCunc : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ 18 :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg zero_le_three 18)
  have hbox_mass_zero : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_subBVFineBoxes_mass,
      eventually_subBVFineBoxes_fine] with N hN1 hmassN hfineN
    have h1log_nn : 0 ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
    calc
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - 0 : ℕ) : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ ∑ b ∈ subBVFineBoxes N, ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hfineN b hb with ⟨_, _, _, _, _, _, _, _, _, _, hdy, _⟩
            simp only [Nat.sub_zero]
            calc
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)
                  ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
                      ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
                    mul_le_mul_of_nonneg_right hdy (Nat.cast_nonneg _)
              _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
                    (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                      ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
      _ = ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9)) *
            ((1 : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 1) :=
          mul_le_mul_of_nonneg_left hmassN (mul_nonneg hCd (pow_nonneg h1log_nn _))
      _ = ((2 : ℝ) ^ 19 * 1) * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (1 + 2 * 9) := by
          rw [pow_add]; ring
  have hbox_u_zero : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        concreteU₂ N b ≤ N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (concreteU₂ N b : ℝ) ∧
        (concreteU₂ N b : ℝ) ≤ (1 : ℝ) * ((concreteU₂ N b - 0 : ℕ) : ℝ) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨_, _, hUleN, hUlo, _, _, _, _, _, _, _, _⟩
      exact ⟨hUleN, hUlo, by simp⟩
  have hbox_fine_strip : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        1 ≤ concreteU₁ N b ∧ concreteU₁ N b ≤ concreteU₂ N b ∧ concreteU₂ N b ≤ N ∧
        1 ≤ concreteV₁ N b ∧ 2 ≤ concreteV₂ N b ∧ concreteV₁ N b ≤ concreteV₂ N b ∧
        concreteV₂ N b ≤ N ∧ 2 ≤ (concreteU₁ N b + 1) * (concreteV₁ N b + 1) ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b ∧
        (concreteU₂ N b : ℝ) ≤
          (2 : ℝ) ^ 19 * (1 + Real.log (N : ℝ)) ^ (2 * 9) *
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ∧
        Real.log (((concreteU₂ N b * concreteV₂ N b : ℕ) : ℝ) /
            (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((concreteU₁ N b + 1) * (concreteV₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          (3 * (3 : ℝ) ^ 18) / (1 + Real.log (N : ℝ)) ^ (1 + 9 + 7) :=
    eventually_subBVFineBoxes_fine.mono fun _ hfine b hb => by
      rcases hfine b hb with ⟨h1, h2, h3, _, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ subBVCutoff N ∧ subBVCutoff N ≤ N ∧ 1 ≤ subBVCutoff N ∧
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) ≤ (subBVCutoff N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, eventually_subBVCutoff_UV₀]
      with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega : 1 ≤ N)
      exact Nat.floor_le_of_le
        ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ (mul_nonneg hCd zero_le_one) zero_le_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    (1 + 2 * 9) subBVFineBoxes (fun _ _ => 0) concreteU₂ concreteV₁ concreteV₂
    hbox_mass_zero hbox_u_zero
  have hev_logDisc := vaughanTypeIILogDiscSum_eventually_lt_twinSieveScale
    hC₂ zero_le_one hCd hCl (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 1000)
    1 9 Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ eventually_subBVFineBoxes_mass hbox_fine_strip
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) < 14 / 100)
    (by norm_num : (10 / 100 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 1000)
    Dfn Dfn subBVCutoff subBVCutoff subBVFineBoxes
    concreteU₁ concreteU₂ concreteV₁ concreteV₂ concreteW₁ concreteW₂
    hU₀_geom eventually_subBVFineBoxes_cover
  have hev_off := subdivisionFreeFourthMomentBudget_eventually_lt_of_exp23
    hC₂ (by linarith only [hCqu] : 0 ≤ C_quad + 2)
    (by norm_num : (0 : ℝ) ≤ 10 / 100) (by norm_num : (10 / 100 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2000)
    η₄ hη₄_nn hη₄_hi23
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 2 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 1)
      (Filter.Eventually.and hev_D2
        (Filter.Eventually.and eventually_subBVCutoff_UV₀
          (Filter.Eventually.and eventually_subBVFineBoxes_tiling
            (Filter.Eventually.and hev_pp
              (Filter.Eventually.and hev_typeI
                (Filter.Eventually.and hev_tri_unc
                  (Filter.Eventually.and hev_swap
                    (Filter.Eventually.and hev_rw
                      (Filter.Eventually.and hev_m1
                        (Filter.Eventually.and hev_np
                          (Filter.Eventually.and hev_slices
                            (Filter.Eventually.and hev_diag
                              (Filter.Eventually.and hev_logDisc
                                (Filter.Eventually.and hev_unc
                                  (Filter.Eventually.and hev_off
                                    (Filter.Eventually.and hη₄_nn
                                      (Filter.Eventually.and eventually_subBVFineBoxes_mass
                                        eventually_subBVFineBoxes_fine))))))))))))))))))).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, hbud⟩,
    hN1_ge, hD2_N, ⟨hU₀1, hU₀D, hV₀1, _, _, _⟩, ⟨hbox_sub, hbox_disj⟩,
    hpp_lt, htypeI_lt, htri_unc_lt, hswap_fn, hrw_fn, ⟨_, hm1_lt⟩, hnp_lt, hslice_eq,
    hdiag_lt, hlog_lt, hunc_lt, hoff_lt, hη0, hmassN, hfineN⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1_ge
  have hDs1_r : (1 : ℝ) ≤ (D_switch N : ℝ) :=
    (Real.one_le_rpow hN1_r (by linarith only [hθ])).trans hDs_lo
  have hDs1 : 1 ≤ D_switch N := by exact_mod_cast hDs1_r
  have hDs_le_fl : D_switch N ≤ ⌊(N : ℝ) ^ θ_switch⌋₊ := Nat.le_floor hDs_hi
  have hwf_lift : IsOddWellFactorable ((N : ℝ) ^ θ_switch) (lamPlus N) :=
    ⟨isWellFactorable_mono hDs1_r hDs_hi hwf.1, hwf.2⟩
  have hrem_eq :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) =
      (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hDs_le_fl) fun d hd hnot => ?_
    rcases Finset.mem_Icc.mp hd with ⟨hd1, _⟩
    have hgt_nat : D_switch N < d := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hd1, not_lt.mp hle⟩)
    have hzero : lamPlus N d = 0 := hwf.1.1 d (Or.inr (Nat.cast_lt.mpr hgt_nat))
    rw [hzero, zero_mul]
  have hrem_hi :
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes (Dfn N) N,
            triprimeDecoupledDiscrepancy (Dfn N) N b d) ≤ E_switch_rem N := by
    rw [hrem_eq]
    exact (le_abs_self _).trans (hbfi (lamPlus N) hwf_lift)
  have hT_dec := siftedTriprimeShifts_card_le_decoupledMain_add_discrepancy
    (z := Dfn N) (D := Dfn N) (N := N) hDs1 (lamPlus N) hlam_nn hlam_pr
  have hT_hi :
      ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
        (1 / 2000 : ℝ) * twinSieveScale C₂ N +
          (2 / (θ_switch - ε)) *
            (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
            twinSieveScale C₂ N +
          E_switch_main N + E_switch_rem N := by
    dsimp [Dfn] at htri_unc_lt hsw_main hrem_hi hT_dec ⊢
    linarith only [hT_dec, htri_unc_lt, hsw_main, hrem_hi]
  -- Combine random-walk diagonal + 4-point quad off-diagonal + asymmetric box swap:
  have hlong_pos : ∀ b ∈ subBVLongInnerFineBoxes N,
      ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
        positiveShiftBoxFourthMoment
          (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
          (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    rw [positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag _ _ _ _ hodd]
    have hd := hrw_fn b hb_all e he
    have hq := hquad b hb e he
    have hadd :
        (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
        (1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 +
        η_quad N *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by ring
    linarith only [hd, hq, hadd]
  have havg_all : ∀ b ∈ subBVFineBoxes N,
      ∀ e ∈ smoothShortOddModuli (Dfn N) (R_scale (10 / 100) N),
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
          η₄ N *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hsw := hswap_fn (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) hlong_pos b hb e he
    have heq_η : (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) + 1 / (1 + Real.log (N : ℝ)) ^ 59 =
        η₄ N := by dsimp [η₄]; ring
    rwa [heq_η] at hsw
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧
        R_scale (10 / 100) N ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfineN b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have htypeII_abs := abs_vaughanTypeIISmoothBoxFiberSum_le_subdivisionFree
    (subBVFineBoxes N) (z := Dfn N) (E₀ := R_scale (10 / 100) N)
    (U₀ := subBVCutoff N) (V₀ := subBVCutoff N) (D := Dfn N) (N := N)
    hN1_ge (one_le_R_scale (10 / 100) N) hη0
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond havg_all
  have hoff_sum_le :
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
        Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
        Real.sqrt (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (1 + Real.log (N : ℝ)) := by
    have h1log_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg hN1_r)
    have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ) :=
      add_nonneg zero_le_one
        (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_R_scale (10 / 100) N)))
    have hsqrt_mass :
        Real.sqrt (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
          Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ)) := by
      have hm1 : (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤
          (N : ℝ) * (1 + Real.log (N : ℝ)) := by
        simpa using hmassN
      exact (Real.sqrt_le_sqrt hm1).trans_eq (Real.sqrt_mul (Nat.cast_nonneg N) _)
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg N)
    calc
      4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
          Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
          Real.sqrt (∑ b ∈ subBVFineBoxes N,
            ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ))
          ≤ 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
              Real.sqrt (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 *
              (Real.sqrt (N : ℝ) * Real.sqrt (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt_mass (by positivity)
      _ = 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 *
            Real.sqrt (1 + Real.log (N : ℝ)) := by ring
      _ = 4 * Real.sqrt (Real.sqrt (η₄ N)) * (1 + Real.log ((R_scale (10 / 100) N : ℕ) : ℝ)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 * Real.sqrt (1 + Real.log (N : ℝ)) := by
            rw [hsqN]
  have hexact := sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola
    (Dfn N) (R_scale (10 / 100) N) (subBVCutoff N) (subBVCutoff N) (Dfn N) N
    hD2_N hU₀1 hU₀D hV₀1 (subBVFineBoxes N)
    (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) hbox_sub hbox_disj
  have hcollar := oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum
    (Dfn N) (Dfn N) N (one_le_R_scale (10 / 100) N)
  have hregII_split := crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    (Dfn N) N (one_le_R_scale (10 / 100) N) (by omega : 1 ≤ Dfn N)
  have hregII_hi :
      crossingCollarRegimeIISum (Dfn N) (R_scale (10 / 100) N) (Dfn N) N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N) ≤
      (1 / 2000 : ℝ) * twinSieveScale C₂ N := by
    rw [hregII_split]
    dsimp only at hslice_eq
    dsimp [Dfn] at hslice_eq hm1_lt hnp_lt hbud ⊢
    rw [hslice_eq]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]
  have htypeI_hi : vaughanTypeIOddSmoothSum (Dfn N) (R_scale (10 / 100) N)
      (subBVCutoff N) (subBVCutoff N) (Dfn N) N ≤ (1 / 1000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans htypeI_lt.le
  have htypeII_box_hi :
      vaughanTypeIISmoothBoxFiberSum (Dfn N) (R_scale (10 / 100) N)
        (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N) ≤
        (3 / 2000 : ℝ) * twinSieveScale C₂ N := by
    have h1 := (le_abs_self _).trans htypeII_abs
    linarith only [h1, hdiag_lt, hoff_sum_le, hoff_lt]
  have hlog_hi := (le_abs_self _).trans hlog_lt.le
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  have hpp_lo := (abs_lt.mp hpp_lt).1
  have hcast_sum :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
        ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
    push_cast; rfl
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * (E_switch_main N + E_switch_rem N) ≤
        (6 / 1000 : ℝ) * twinSieveScale C₂ N := by
    rw [hcast_sum, hexact, hcollar]
    dsimp [Dfn] at htypeI_hi htypeII_box_hi hlog_hi hunc_hi hpp_lo hregII_hi ⊢
    linarith only [htypeI_hi, htypeII_box_hi, hlog_hi, hunc_hi, hpp_lo, hregII_hi]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (1 / 1000 : ℝ) * twinSieveScale C₂ N +
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N +
        2 * (E_switch_main N + E_switch_rem N) := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith only [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith only [hnet_pos, hε_hi]
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T hliouv_upper ⊢
  linarith only [hcand_hi, h2T, hliouv_upper, hmargin_W]

end TruthMines.TwinPrimeParityBarrier
