import TruthMines.CalibratedTuranSystems.AsymptoticRecords

/-!
# Asymmetric and Insertion Covering Code Records from Calibrated Turán Systems

This module derives new asymptotic upper bounds for two classical families of
covering codes directly from the calibrated bipartite order-statistic Turán
bounds in `FiniteBounds.lean` and `AsymptoticRecords.lean`:

1. **Asymmetric Binary Covering Codes** `K^+(n, ρ)` (Cooper–Ellis–Kahng 2002;
   Gao–Kuang–Pikhurko–Wang, `arXiv:2608.23967v1`, Lemma 2.1):
   For every fixed `ρ ≥ 2` and `ε > 0`, eventually as `n → ∞`,
   `K^+(n, ρ) ≤ (ρ! * 2^ρ * muStar ρ + ε) * 2^n / n^ρ`.
   In particular, at `ρ = 2` and `ρ = 3` we obtain
   `K^+(n, 2) ≤ (7448 / 125 + ε) * 2^n / n^2` (`59.584 < 64`) and
   `K^+(n, 3) ≤ (2808 / 5 + ε) * 2^n / n^3` (`561.6 < 673.71`), improving both
   Gao–Kuang–Pikhurko–Wang (2026) and Pikhurko (2025).

2. **Insertion Covering Codes** `minInsertionCoveringCodeSize n (r + ρ) r`
   (Lenz–Rashtchian–Siegel–Yaakobi 2021; Pikhurko–Verbitsky–Zhukovskii,
   *IEEE Trans. Inform. Theory* **71**(6), 2025 / `arXiv:2409.06425`):
   Using the symmetric permutation blow-up of a Turán `(r + ρ, r)`-system plus
   non-rainbow words, the asymptotic `(r + ρ, r)`-insertion covering density is
   bounded above by `turanDensity (r + ρ) r`, and hence for every `ρ ≥ 2` and
   `ε > 0`, eventually in `r` and `n`,
   `minInsertionCoveringCodeSize n (r + ρ) r / n^r < (muStar ρ + ε) / (r + ρ).choose ρ`.
-/

set_option autoImplicit false

namespace TruthMines.CalibratedTuranSystems

open scoped BigOperators
open Filter Topology
open TruthMines.Core.OrderStatisticTuran

noncomputable section

section AsymmetricCoveringCodes

/-- A binary code `D ⊆ (Fin n → Fin 2)` is an asymmetric covering code of
radius `ρ` if every binary vector `y` covers some codeword `x ∈ D` with
`x ≤ y` coordinatewise and Hamming weight difference at most `ρ` (i.e.,
`supp(x) ⊆ supp(y)` and `|supp(y) \ supp(x)| ≤ ρ`).

Note on orientation equivalence: Cooper–Ellis–Kahng (2002) and
Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`, Section 2) write the dual
inclusion where every vector `z` is covered by some codeword `c` with `z ≤ c`
coordinatewise and `wt(c) ≤ wt(z) + ρ`. Bitwise complementation (`v ↦ 1^n ⊕ v`)
is an involution on `Fin n → Fin 2` reversing coordinatewise order and
preserving Hamming weight differences, giving a cardinality-preserving bijection
between codes under the two conventions; hence `minAsymmetricCoveringCodeSize n ρ`
equals `K^+(n, ρ)` identically. -/
def IsAsymmetricCoveringCode (n ρ : ℕ) (D : Finset (Fin n → Fin 2)) : Prop :=
  ∀ y : Fin n → Fin 2, ∃ x ∈ D,
    (∀ i : Fin n, x i ≤ y i) ∧ (∑ i : Fin n, (y i : ℕ)) ≤ (∑ i : Fin n, (x i : ℕ)) + ρ

lemma isAsymmetricCoveringCode_univ (n ρ : ℕ) :
    IsAsymmetricCoveringCode n ρ Finset.univ := by
  intro y
  exact ⟨y, Finset.mem_univ y, fun _ => le_rfl, by omega⟩

/-- The minimum cardinality `K^+(n, ρ)` of a binary asymmetric covering code of
length `n` and radius `ρ`. -/
noncomputable def minAsymmetricCoveringCodeSize (n ρ : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ D : Finset (Fin n → Fin 2), IsAsymmetricCoveringCode n ρ D ∧ D.card = m}

theorem minAsymmetricCoveringCodeSize_le_of_isAsymmetricCoveringCode
    {n ρ : ℕ} {D : Finset (Fin n → Fin 2)} (hD : IsAsymmetricCoveringCode n ρ D) :
    minAsymmetricCoveringCodeSize n ρ ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- Indicator binary vector of a subset `s ⊆ Fin n`. -/
private def setToBinVec {n : ℕ} (s : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i => if i ∈ s then 1 else 0

private lemma sum_setToBinVec {n : ℕ} (s : Finset (Fin n)) :
    (∑ i : Fin n, (setToBinVec s i : ℕ)) = s.card := by
  classical
  have h : (∑ i : Fin n, (setToBinVec s i : ℕ)) = ∑ i : Fin n, if i ∈ s then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [setToBinVec, hi]
  rw [h, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

private lemma setToBinVec_le_iff {n : ℕ} {s : Finset (Fin n)} {y : Fin n → Fin 2} :
    (∀ i : Fin n, setToBinVec s i ≤ y i) ↔
      s ⊆ Finset.univ.filter (fun i => y i = 1) := by
  constructor
  · intro h i his
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hi := h i
    simp [setToBinVec, his] at hi
    have hy2 : (y i).1 < 2 := (y i).2
    have h1le : 1 ≤ (y i).1 := hi
    ext
    omega
  · intro h i
    by_cases his : i ∈ s
    · have hy1 : y i = 1 := (Finset.mem_filter.mp (h his)).2
      simp [setToBinVec, his, hy1]
    · simp [setToBinVec, his]

private lemma sum_binVec_eq_card_ones {n : ℕ} (y : Fin n → Fin 2) :
    (∑ i : Fin n, (y i : ℕ)) = (Finset.univ.filter (fun i => y i = 1)).card := by
  have h : (∑ i : Fin n, (y i : ℕ)) = ∑ i : Fin n, if y i = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (y i).1 < 2 := (y i).2
    have h01 : (y i).1 = 0 ∨ (y i).1 = 1 := by omega
    rcases h01 with h0 | h1
    · have hy0 : y i = 0 := Fin.ext h0
      simp [hy0]
    · have hy1 : y i = 1 := Fin.ext h1
      simp [hy1]
  rw [h, Finset.sum_boole, Nat.cast_id]

private lemma card_binVec_weight_eq {n w : ℕ} :
    (Finset.univ.filter (fun y : Fin n → Fin 2 =>
      (∑ i : Fin n, (y i : ℕ)) = w)).card = n.choose w := by
  have hbij : (Finset.univ.filter (fun y : Fin n → Fin 2 =>
      (∑ i : Fin n, (y i : ℕ)) = w)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard w).card := by
    refine Finset.card_bij
      (fun y _ => Finset.univ.filter (fun i : Fin n => y i = 1))
      (fun y hy => ?_)
      (fun y₁ _ y₂ _ h => ?_)
      (fun s hs => ?_)
    · refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [← sum_binVec_eq_card_ones]
      exact (Finset.mem_filter.mp hy).2
    · ext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => y₁ j = 1) ↔
          i ∈ Finset.univ.filter (fun j : Fin n => y₂ j = 1) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h1lt : (y₁ i).1 < 2 := (y₁ i).2
      have h2lt : (y₂ i).1 < 2 := (y₂ i).2
      have h1_01 : (y₁ i).1 = 0 ∨ (y₁ i).1 = 1 := by omega
      have h2_01 : (y₂ i).1 = 0 ∨ (y₂ i).1 = 1 := by omega
      rcases h1_01 with h1 | h1 <;> rcases h2_01 with h2 | h2
      · omega
      · have hy1 : y₁ i = 1 := hi.mpr (Fin.ext h2)
        have : (y₁ i).1 = 1 := congrArg Fin.val hy1
        omega
      · have hy2 : y₂ i = 1 := hi.mp (Fin.ext h1)
        have : (y₂ i).1 = 1 := congrArg Fin.val hy2
        omega
      · omega
    · rcases Finset.mem_powersetCard.mp hs with ⟨_, hsc⟩
      refine ⟨setToBinVec s, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [sum_setToBinVec, hsc]
      · ext i
        by_cases his : i ∈ s <;> simp [setToBinVec, his]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Covering-band Turán bound for asymmetric binary covering codes: for any
`n ≥ ρ` and weight window `[w_lo, w_hi]` with `ρ ≤ w_lo`, the Turán systems
`T(n, w, w - ρ)` across `w ∈ [w_lo, w_hi]` together with the vectors outside
the weight band form an asymmetric covering code of radius `ρ`. -/
theorem minAsymmetricCoveringCodeSize_le_band_sum {n ρ w_lo w_hi : ℕ}
    (hρ : 1 ≤ ρ) (hlo : ρ ≤ w_lo) (hhi : w_hi ≤ n) :
    minAsymmetricCoveringCodeSize n ρ ≤
      (Finset.Icc w_lo w_hi).sum (fun w => turanNumber n w (w - ρ)) +
        (Finset.univ.filter (fun y : Fin n → Fin 2 =>
          (∑ i : Fin n, (y i : ℕ)) < w_lo ∨ w_hi < (∑ i : Fin n, (y i : ℕ)))).card := by
  classical
  have hex : ∀ w : ℕ, ∃ G : Finset (Finset (Fin n)),
      (w ≤ n → IsTuranSystem n w (w - ρ) G ∧ G.card = turanNumber n w (w - ρ)) := by
    intro w
    by_cases hw : w ≤ n
    · obtain ⟨G, hG, hGc⟩ := exists_isTuranSystem_card_eq (n := n) (s := w) (r := w - ρ) (by omega)
      exact ⟨G, fun _ => ⟨hG, hGc⟩⟩
    · exact ⟨∅, fun h => absurd h hw⟩
  choose G hG using hex
  let D_band : Finset (Fin n → Fin 2) :=
    (Finset.Icc w_lo w_hi).biUnion (fun w => (G w).image setToBinVec)
  let D_tail : Finset (Fin n → Fin 2) :=
    Finset.univ.filter (fun y : Fin n → Fin 2 =>
      (∑ i : Fin n, (y i : ℕ)) < w_lo ∨ w_hi < (∑ i : Fin n, (y i : ℕ)))
  let D : Finset (Fin n → Fin 2) := D_band ∪ D_tail
  have hD : IsAsymmetricCoveringCode n ρ D := by
    intro y
    let wy := ∑ i : Fin n, (y i : ℕ)
    by_cases hband : w_lo ≤ wy ∧ wy ≤ w_hi
    · obtain ⟨hGt, _⟩ := hG wy (hband.2.trans hhi)
      let Y : Finset (Fin n) := Finset.univ.filter (fun i => y i = 1)
      have hY_card : Y.card = wy := (sum_binVec_eq_card_ones y).symm
      obtain ⟨e, heG, hesub⟩ := hGt.2 Y hY_card
      have he_card : e.card = wy - ρ := hGt.1 e heG
      refine ⟨setToBinVec e, Finset.mem_union_left _ ?_, ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨wy, Finset.mem_Icc.mpr hband,
          Finset.mem_image.mpr ⟨e, heG, rfl⟩⟩
      · exact setToBinVec_le_iff.mpr hesub
      · rw [sum_setToBinVec, he_card]
        have hρwy : ρ ≤ wy := hlo.trans hband.1
        change wy ≤ wy - ρ + ρ
        omega
    · refine ⟨y, Finset.mem_union_right _ ?_, fun _ => le_rfl, by omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_⟩
      change wy < w_lo ∨ w_hi < wy
      omega
  have hle := minAsymmetricCoveringCodeSize_le_of_isAsymmetricCoveringCode hD
  have hcard : D.card ≤ (Finset.Icc w_lo w_hi).sum (fun w => turanNumber n w (w - ρ)) +
      D_tail.card := by
    calc D.card ≤ D_band.card + D_tail.card := Finset.card_union_le D_band D_tail
      _ ≤ (Finset.Icc w_lo w_hi).sum (fun w => ((G w).image setToBinVec).card) +
          D_tail.card := add_le_add Finset.card_biUnion_le le_rfl
      _ ≤ (Finset.Icc w_lo w_hi).sum (fun w => turanNumber n w (w - ρ)) + D_tail.card := by
            refine add_le_add (Finset.sum_le_sum fun w hw => ?_) le_rfl
            have hwn : w ≤ n := (Finset.mem_Icc.mp hw).2.trans hhi
            calc ((G w).image setToBinVec).card ≤ (G w).card := Finset.card_image_le
              _ = turanNumber n w (w - ρ) := (hG w hwn).2
  exact hle.trans hcard

private lemma half_exp_add_exp_neg_le_exp_sq_half (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have h1 := h (-x) (neg_nonneg.mpr hx)
      simpa [add_comm, neg_sq] using h1
  intro u hu
  have hsinh_le : ∀ v : ℝ, 0 ≤ v →
      (Real.exp v - Real.exp (-v)) / 2 ≤ v * ((Real.exp v + Real.exp (-v)) / 2) := by
    intro v hv
    let φ : ℝ → ℝ := fun t => t * ((Real.exp t + Real.exp (-t)) / 2) - (Real.exp t - Real.exp (-t)) / 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (t * ((Real.exp t - Real.exp (-t)) / 2)) t := by
      intro t
      have h_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1
        · rfl
        · ring
      have h1 : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2)
          ((Real.exp t - Real.exp (-t)) / 2) t :=
        ((Real.hasDerivAt_exp t).add h_neg).div_const 2
      have h2 : HasDerivAt (fun s : ℝ => (Real.exp s - Real.exp (-s)) / 2)
          ((Real.exp t + Real.exp (-t)) / 2) t := by
        convert ((Real.hasDerivAt_exp t).sub h_neg).div_const 2 using 1
        ring
      have h3 := (hasDerivAt_id' t).mul h1
      convert h3.sub h2 using 1
      ring
    have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 ≤ t := le_of_lt ht
        rw [(hφ_deriv t).deriv]
        have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg ht0 (by linarith)
    have hφ0 : φ 0 = 0 := by dsimp only [φ]; simp
    have hφv : φ 0 ≤ φ v := hφ_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hv) hv
    dsimp only [φ] at hφ0 hφv
    linarith
  let f : ℝ → ℝ := fun t => Real.log ((Real.exp t + Real.exp (-t)) / 2) - t ^ 2 / 2
  have hcosh_pos : ∀ t : ℝ, 0 < (Real.exp t + Real.exp (-t)) / 2 := fun t => by positivity
  have hf_deriv : ∀ t : ℝ, HasDerivAt f
      (((Real.exp t - Real.exp (-t)) / 2) / ((Real.exp t + Real.exp (-t)) / 2) - t) t := by
    intro t
    have h_neg : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1
      · rfl
      · ring
    have h1 : HasDerivAt (fun s : ℝ => (Real.exp s + Real.exp (-s)) / 2)
        ((Real.exp t - Real.exp (-t)) / 2) t :=
      ((Real.hasDerivAt_exp t).add h_neg).div_const 2
    have hlog := h1.log (ne_of_gt (hcosh_pos t))
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    exact hlog.sub hsq
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [(hf_deriv t).deriv]
      have hdiv : ((Real.exp t - Real.exp (-t)) / 2) / ((Real.exp t + Real.exp (-t)) / 2) ≤ t := by
        rw [div_le_iff₀ (hcosh_pos t)]
        exact hsinh_le t ht0
      linarith
  have hf0 : f 0 = 0 := by dsimp only [f]; simp
  have hfu : f u ≤ f 0 := hf_anti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at hf0 hfu
  have hlog_le : Real.log ((Real.exp u + Real.exp (-u)) / 2) ≤ u ^ 2 / 2 := by linarith
  calc (Real.exp u + Real.exp (-u)) / 2
      = Real.exp (Real.log ((Real.exp u + Real.exp (-u)) / 2)) :=
        (Real.exp_log (hcosh_pos u)).symm
    _ ≤ Real.exp (u ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

private lemma sum_choose_ge_le_hoeffding {n : ℕ} (hn : 1 ≤ n) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
      (fun w => (n.choose w : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
  let t : ℝ := 4 * Δ / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_nonneg : 0 ≤ t := by positivity
  have hsum_mgf : (Finset.range (n + 1)).sum (fun w => (n.choose w : ℝ) * Real.exp (t * (w : ℝ))) =
      (1 + Real.exp t) ^ n := by
    rw [add_comm (1 : ℝ) (Real.exp t), add_pow]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [one_pow, mul_one, ← Real.exp_nat_mul, mul_comm (w : ℝ) t,
      mul_comm (Real.exp (t * (w : ℝ))) (n.choose w : ℝ)]
  have hfilter_le : ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
      (fun w => (n.choose w : ℝ) * Real.exp (t * ((n : ℝ) / 2 + Δ))) ≤
      (1 + Real.exp t) ^ n := by
    calc ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
          (fun w => (n.choose w : ℝ) * Real.exp (t * ((n : ℝ) / 2 + Δ)))
        ≤ ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
            (fun w => (n.choose w : ℝ) * Real.exp (t * (w : ℝ))) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hwΔ : (n : ℝ) / 2 + Δ ≤ (w : ℝ) := (Finset.mem_filter.mp hw).2
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwΔ ht_nonneg)) (by positivity)
      _ ≤ (Finset.range (n + 1)).sum (fun w => (n.choose w : ℝ) * Real.exp (t * (w : ℝ))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro w _ _; positivity
      _ = (1 + Real.exp t) ^ n := hsum_mgf
  rw [← Finset.sum_mul, ← le_div_iff₀ (Real.exp_pos _)] at hfilter_le
  have hcosh_pow : (1 + Real.exp t) ^ n =
      (2 : ℝ) ^ n * Real.exp (t * (n : ℝ) / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ n := by
    have h1 : 1 + Real.exp t = 2 * Real.exp (t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) := by
      have hsum_exp : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      have hzero_exp : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add]
        have hz : t / 2 + -(t / 2) = 0 := by ring
        rw [hz, Real.exp_zero]
      linarith [show 2 * Real.exp (t / 2) * ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) =
        Real.exp (t / 2) * Real.exp (t / 2) + Real.exp (t / 2) * Real.exp (-(t / 2)) by ring]
    rw [h1, mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    congr 1
    ring
  have hcosh_le : ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ n ≤
      Real.exp ((t / 2) ^ 2 / 2 * (n : ℝ)) := by
    calc ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ n
        ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ n :=
          pow_le_pow_left₀ (by positivity) (half_exp_add_exp_neg_le_exp_sq_half (t / 2)) n
      _ = Real.exp ((t / 2) ^ 2 / 2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
        (fun w => (n.choose w : ℝ))
      ≤ (1 + Real.exp t) ^ n / Real.exp (t * ((n : ℝ) / 2 + Δ)) := hfilter_le
    _ ≤ ((2 : ℝ) ^ n * Real.exp (t * (n : ℝ) / 2) * Real.exp ((t / 2) ^ 2 / 2 * (n : ℝ))) /
          Real.exp (t * ((n : ℝ) / 2 + Δ)) := by
            rw [hcosh_pow]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcosh_le (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
          have hexp_combine :
              ((2 : ℝ) ^ n * Real.exp (t * (n : ℝ) / 2) * Real.exp ((t / 2) ^ 2 / 2 * (n : ℝ))) /
                Real.exp (t * ((n : ℝ) / 2 + Δ)) =
              (2 : ℝ) ^ n * ((Real.exp (t * (n : ℝ) / 2) * Real.exp ((t / 2) ^ 2 / 2 * (n : ℝ))) /
                Real.exp (t * ((n : ℝ) / 2 + Δ))) := by ring
          rw [hexp_combine, ← Real.exp_add, ← Real.exp_sub]
          congr 2
          dsimp only [t]
          field_simp [ne_of_gt hn_pos]
          ring

private lemma binVec_tail_le_two_exp {n : ℕ} (hn : 1 ≤ n) {w_lo w_hi : ℕ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hlo : (w_lo : ℝ) ≤ (n : ℝ) / 2 - Δ) (hhi : (n : ℝ) / 2 + Δ ≤ (w_hi : ℝ)) :
    (((Finset.univ.filter (fun y : Fin n → Fin 2 =>
        (∑ i : Fin n, (y i : ℕ)) < w_lo ∨ w_hi < (∑ i : Fin n, (y i : ℕ)))).card : ℝ)) ≤
      2 * (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
  let S_lo : Finset (Fin n → Fin 2) :=
    Finset.univ.filter (fun y : Fin n → Fin 2 => (∑ i : Fin n, (y i : ℕ)) < w_lo)
  let S_hi : Finset (Fin n → Fin 2) :=
    Finset.univ.filter (fun y : Fin n → Fin 2 => w_hi < (∑ i : Fin n, (y i : ℕ)))
  have hsub : Finset.univ.filter (fun y : Fin n → Fin 2 =>
      (∑ i : Fin n, (y i : ℕ)) < w_lo ∨ w_hi < (∑ i : Fin n, (y i : ℕ))) = S_lo ∪ S_hi := by
    ext y; simp [S_lo, S_hi, Finset.mem_union]
  have hS_hi_card : (S_hi.card : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
    have hdecomp : S_hi = ((Finset.range (n + 1)).filter (fun w : ℕ => w_hi < w)).biUnion
        (fun w => Finset.univ.filter (fun y : Fin n → Fin 2 => (∑ i : Fin n, (y i : ℕ)) = w)) := by
      ext y
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro hy
        refine ⟨∑ i : Fin n, (y i : ℕ), ⟨?_, hy⟩, rfl⟩
        calc ∑ i : Fin n, (y i : ℕ) ≤ ∑ _i : Fin n, 1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have := (y i).2
              omega
          _ = n := by simp
          _ < n + 1 := Nat.lt_succ_self n
      · rintro ⟨w, ⟨_, hww⟩, hyw⟩
        omega
    have hle_sum : (S_hi.card : ℝ) ≤
        ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
          (fun w => (n.choose w : ℝ)) := by
      have hcard_le : S_hi.card ≤
          ((Finset.range (n + 1)).filter (fun w : ℕ => w_hi < w)).sum (fun w => n.choose w) := by
        rw [hdecomp]
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
        rw [card_binVec_weight_eq]
      have hcard_r : (S_hi.card : ℝ) ≤
          ((Finset.range (n + 1)).filter (fun w : ℕ => w_hi < w)).sum (fun w => (n.choose w : ℝ)) := by
        exact_mod_cast hcard_le
      refine hcard_r.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have hw1 : (w_hi : ℝ) < (w : ℝ) := by exact_mod_cast hw.2
      linarith
    exact hle_sum.trans (sum_choose_ge_le_hoeffding hn hΔ)
  have hS_lo_card : (S_lo.card : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
    have hw_lo_le_n : w_lo ≤ n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hr : (w_lo : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast hr
    let flip : (Fin n → Fin 2) → (Fin n → Fin 2) := fun y i => ⟨1 - (y i).1, by omega⟩
    have hflip_inj : Function.Injective flip := by
      intro y₁ y₂ h
      ext i
      have hi := congrArg (fun f => (f i).1) h
      dsimp [flip] at hi
      have h12 : (y₁ i).1 < 2 := (y₁ i).2
      have h22 : (y₂ i).1 < 2 := (y₂ i).2
      omega
    have hflip_sum : ∀ y : Fin n → Fin 2,
        (∑ i : Fin n, (flip y i : ℕ)) + (∑ i : Fin n, (y i : ℕ)) = n := by
      intro y
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, (flip y i : ℕ) + (y i : ℕ) = 1 := by
        intro i
        dsimp [flip]
        have := (y i).2
        omega
      simp [h1]
    let T_lo : Finset (Fin n → Fin 2) :=
      Finset.univ.filter (fun z : Fin n → Fin 2 => n - w_lo < (∑ i : Fin n, (z i : ℕ)))
    have hcard_S_lo : S_lo.card ≤ T_lo.card := by
      have hmap : S_lo.image flip ⊆ T_lo := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        have hy_lt : (∑ i : Fin n, (y i : ℕ)) < w_lo := (Finset.mem_filter.mp hy).2
        have hfs := hflip_sum y
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        generalize ∑ i : Fin n, (y i : ℕ) = sy at hy_lt hfs
        generalize ∑ i : Fin n, (flip y i : ℕ) = sf at hfs ⊢
        omega
      calc S_lo.card = (S_lo.image flip).card := (Finset.card_image_of_injective S_lo hflip_inj).symm
        _ ≤ T_lo.card := Finset.card_le_card hmap
    have hT_lo_card : (T_lo.card : ℝ) ≤ (2 : ℝ) ^ n * Real.exp (-2 * Δ ^ 2 / (n : ℝ)) := by
      have hdecomp : T_lo = ((Finset.range (n + 1)).filter (fun w : ℕ => n - w_lo < w)).biUnion
          (fun w => Finset.univ.filter (fun y : Fin n → Fin 2 => (∑ i : Fin n, (y i : ℕ)) = w)) := by
        ext y
        simp only [T_lo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range]
        constructor
        · intro hy
          refine ⟨∑ i : Fin n, (y i : ℕ), ⟨?_, hy⟩, rfl⟩
          calc ∑ i : Fin n, (y i : ℕ) ≤ ∑ _i : Fin n, 1 := by
                refine Finset.sum_le_sum fun i _ => ?_; have := (y i).2; omega
            _ = n := by simp
            _ < n + 1 := Nat.lt_succ_self n
        · rintro ⟨w, ⟨_, hww⟩, hyw⟩
          omega
      have hle_sum : (T_lo.card : ℝ) ≤
          ((Finset.range (n + 1)).filter (fun w : ℕ => (n : ℝ) / 2 + Δ ≤ (w : ℝ))).sum
            (fun w => (n.choose w : ℝ)) := by
        have hcard_le : T_lo.card ≤
            ((Finset.range (n + 1)).filter (fun w : ℕ => n - w_lo < w)).sum (fun w => n.choose w) := by
          rw [hdecomp]
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => ?_)
          rw [card_binVec_weight_eq]
        have hcard_r : (T_lo.card : ℝ) ≤
            ((Finset.range (n + 1)).filter (fun w : ℕ => n - w_lo < w)).sum (fun w => (n.choose w : ℝ)) := by
          exact_mod_cast hcard_le
        refine hcard_r.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_range] at hw ⊢
        refine ⟨hw.1, ?_⟩
        have hw_nat : n < w + w_lo := by omega
        have hw_real : (n : ℝ) < (w : ℝ) + (w_lo : ℝ) := by exact_mod_cast hw_nat
        linarith
      exact hle_sum.trans (sum_choose_ge_le_hoeffding hn hΔ)
    exact (Nat.cast_le.mpr hcard_S_lo).trans hT_lo_card
  rw [hsub]
  have hcu : ((S_lo ∪ S_hi).card : ℝ) ≤ (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S_lo S_hi
  linarith

private lemma choose_mul_factorial_ge_sub_pow (k ρ : ℕ) (hρk : ρ ≤ k) :
    ((k - ρ : ℕ) : ℝ) ^ ρ ≤ (k.choose ρ : ℝ) * (Nat.factorial ρ : ℝ) := by
  have hpow : (k - ρ) ^ ρ ≤ k.descFactorial ρ := by
    induction ρ generalizing k with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      have hkm : m ≤ k := Nat.le_of_succ_le hρk
      have h1 : (k - (m + 1)) ^ m ≤ (k - m) ^ m := Nat.pow_le_pow_left (by omega) m
      have h2 : (k - m) ^ m ≤ k.descFactorial m := ih k hkm
      have h3 : k - (m + 1) ≤ k - m := by omega
      exact Nat.mul_le_mul h3 (le_trans h1 h2)
  have hdesc : k.descFactorial ρ = k.choose ρ * Nat.factorial ρ :=
    (Nat.descFactorial_eq_factorial_mul_choose k ρ).trans (mul_comm _ _)
  have hreal : ((k - ρ : ℕ) : ℝ) ^ ρ ≤ ((k.choose ρ * Nat.factorial ρ : ℕ) : ℝ) := by
    exact_mod_cast hpow.trans_eq hdesc
  simpa [Nat.cast_mul] using hreal

private lemma eventually_choose_mul_turanRatio_le_muStar {ρ : ℕ} (hρ : 2 ≤ ρ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₀ : ℕ, ρ ≤ w₀ ∧ ∀ ⦃w n : ℕ⦄, w₀ ≤ w → w ≤ n →
      (w.choose ρ : ℝ) * turanRatio n w (w - ρ) ≤ muStar ρ + δ := by
  obtain ⟨r₀, hr₀⟩ := turanRatio_le_muStar hρ hδ
  refine ⟨r₀ + ρ, by omega, fun w n hww₀ hwn => ?_⟩
  have h_eq : (w - ρ) + ρ = w := by omega
  have hcall := hr₀ (w - ρ) (by omega) n (by omega)
  rwa [h_eq] at hcall

/-- **Asymmetric Binary Covering Code Record (`K^+(n, ρ)`)**:
for every `ρ ≥ 2` and `ε > 0`, eventually as `n → ∞`,
`K^+(n, ρ) ≤ (ρ! * 2^ρ * muStar ρ + ε) * 2^n / n^ρ`, strictly improving both
Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`, Lemma 2.1 + Prop. 5.1, `ρ! * 2^(2ρ+1)`)
and Pikhurko (*Adv. Math.* 2025, `ρ! * 2^ρ * muPikhurko ρ`) for every `ρ ≥ 2`. -/
theorem asymmetricCoveringCode_le_muStar {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (minAsymmetricCoveringCodeSize n ρ : ℝ) ≤
        (Nat.factorial ρ * (2 : ℝ) ^ ρ * muStar ρ + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
  let C := (Nat.factorial ρ : ℝ) * (2 : ℝ) ^ ρ
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := (ε / 4) / C
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨w₀, hw₀_geρ, hw₀⟩ := eventually_choose_mul_turanRatio_le_muStar hρ hδ_pos
  let Δ : ℕ → ℝ := fun n => Real.sqrt (((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ))
  have hΔ_div_n : Tendsto (fun n : ℕ => Δ n / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      exact h.comp tendsto_natCast_atTop_atTop
    have hsq_tendsto : Tendsto (fun n : ℕ => ((ρ : ℝ) + 1) * (Real.log (n : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (ρ : ℝ) + 1)).mul hlog_div
    have hsqrt_tendsto : Tendsto (fun n : ℕ =>
        Real.sqrt (((ρ : ℝ) + 1) * (Real.log (n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
      have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
      exact h0.comp hsq_tendsto
    have heq : ∀ᶠ n : ℕ in atTop,
        Δ n / (n : ℝ) = Real.sqrt (((ρ : ℝ) + 1) * (Real.log (n : ℝ) / (n : ℝ))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
      have hnum_nn : 0 ≤ ((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by positivity
      have hden : (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (le_of_lt hn_pos)).symm
      dsimp only [Δ]
      calc Real.sqrt (((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)
          = Real.sqrt (((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) ^ 2) := by
            conv_lhs => rhs; rw [hden]
        _ = Real.sqrt ((((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ^ 2) :=
            (Real.sqrt_div hnum_nn ((n : ℝ) ^ 2)).symm
        _ = Real.sqrt (((ρ : ℝ) + 1) * (Real.log (n : ℝ) / (n : ℝ))) := by
            congr 1
            field_simp [ne_of_gt hn_pos]
    exact hsqrt_tendsto.congr' (heq.mono fun _ h => h.symm)
  let w_lo : ℕ → ℕ := fun n => Nat.floor ((n : ℝ) / 2 - Δ n)
  let w_hi : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) / 2 + Δ n)
  have hw_lo_div : Tendsto (fun n : ℕ => (w_lo n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have hlo1 : Tendsto (fun n : ℕ => ((n : ℝ) / 2 - Δ n - 1) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) / 2 - Δ n - 1) / (n : ℝ) = 1 / 2 - Δ n / (n : ℝ) - 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp [hn0]
      rw [tendsto_congr' heq]
      have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hΔ_div_n).sub hz
    have hhi1 : Tendsto (fun n : ℕ => ((n : ℝ) / 2 - Δ n) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
      have heq : ∀ᶠ n : ℕ in atTop, ((n : ℝ) / 2 - Δ n) / (n : ℝ) = 1 / 2 - Δ n / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp [hn0]
      rw [tendsto_congr' heq]
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hΔ_div_n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo1 hhi1 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1,
        hΔ_div_n.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hΔ4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub_nn : 0 ≤ (n : ℝ) / 2 - Δ n := by
        have h1 : Δ n ≤ (1 / 4 : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hΔ4
        linarith
      exact div_le_div_of_nonneg_right (by linarith [Nat.sub_one_lt_floor ((n : ℝ) / 2 - Δ n)])
        (le_of_lt hn_pos)
    · filter_upwards [eventually_ge_atTop 1,
        hΔ_div_n.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hΔ4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub_nn : 0 ≤ (n : ℝ) / 2 - Δ n := by
        have h1 : Δ n ≤ (1 / 4 : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hΔ4
        linarith
      exact div_le_div_of_nonneg_right (Nat.floor_le hsub_nn) (le_of_lt hn_pos)
  have hw_lo_sub_div : Tendsto (fun n : ℕ => ((w_lo n - ρ : ℕ) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 / 2)) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        ((w_lo n - ρ : ℕ) : ℝ) / (n : ℝ) = (w_lo n : ℝ) / (n : ℝ) - (ρ : ℝ) / (n : ℝ) := by
      have hev_ge : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ (w_lo n : ℝ) / (n : ℝ) :=
        hw_lo_div.eventually (eventually_ge_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
      have hev_n : ∀ᶠ n : ℕ in atTop, 4 * ρ ≤ n := eventually_ge_atTop (4 * ρ)
      filter_upwards [hev_ge, hev_n, eventually_ge_atTop 1] with n h14 hn4 hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hρ_le : ρ ≤ w_lo n := by
        have h1 : (1 / 4 : ℝ) * (n : ℝ) ≤ (w_lo n : ℝ) := (le_div_iff₀ hn_pos).mp h14
        have h2 : (ρ : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
          have : (4 * ρ : ℕ) ≤ n := hn4
          have hr : (4 : ℝ) * (ρ : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        exact_mod_cast le_trans h2 h1
      rw [Nat.cast_sub hρ_le]
      field_simp [ne_of_gt hn_pos]
    rw [tendsto_congr' heq]
    have hz : Tendsto (fun n : ℕ => (ρ : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hw_lo_div.sub hz
  have hpow_ratio : Tendsto (fun n : ℕ => ((n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) ^ ρ)
      atTop (𝓝 ((2 : ℝ) ^ ρ)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) atTop (𝓝 2) := by
      have hinv := hw_lo_sub_div.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      have h2 : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
      rw [h2] at hinv
      simpa only [inv_div] using hinv
    exact h1.pow ρ
  have hev_pow : ∀ᶠ n : ℕ in atTop,
      (Nat.factorial ρ : ℝ) * (muStar ρ + δ) * ((n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) ^ ρ ≤
        (Nat.factorial ρ : ℝ) * (2 : ℝ) ^ ρ * muStar ρ + 3 * ε / 4 := by
    have hlim : (Nat.factorial ρ : ℝ) * (muStar ρ + δ) * (2 : ℝ) ^ ρ <
        (Nat.factorial ρ : ℝ) * (2 : ℝ) ^ ρ * muStar ρ + 3 * ε / 4 := by
      have hC_mul : C * δ = ε / 4 := mul_div_cancel₀ (ε / 4) (ne_of_gt hC_pos)
      have heq : (Nat.factorial ρ : ℝ) * (muStar ρ + δ) * (2 : ℝ) ^ ρ =
          (Nat.factorial ρ : ℝ) * (2 : ℝ) ^ ρ * muStar ρ + C * δ := by
        dsimp only [C]
        ring
      linarith
    have ht := (tendsto_const_nhds (x := (Nat.factorial ρ : ℝ) * (muStar ρ + δ))).mul hpow_ratio
    exact ht.eventually (eventually_le_nhds hlim)
  have hev_tail : ∀ᶠ n : ℕ in atTop, 2 / (n : ℝ) ^ (ρ + 2) ≤ ε / 4 := by
    have hz : Tendsto (fun n : ℕ => 2 / (n : ℝ) ^ (ρ + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega : ρ + 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    exact hz.eventually (eventually_le_nhds (by linarith))
  have hev_wlo : ∀ᶠ n : ℕ in atTop, max w₀ (ρ + 1) ≤ w_lo n := by
    have h1 : ∀ᶠ n : ℕ in atTop, (1 / 4 : ℝ) ≤ (w_lo n : ℝ) / (n : ℝ) :=
      hw_lo_div.eventually (eventually_ge_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    have h2 : ∀ᶠ n : ℕ in atTop, 4 * max w₀ (ρ + 1) ≤ n :=
      eventually_ge_atTop (4 * max w₀ (ρ + 1))
    filter_upwards [h1, h2, eventually_ge_atTop 1] with n hn1 hn2 hn_pos1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr1 : (1 / 4 : ℝ) * (n : ℝ) ≤ (w_lo n : ℝ) := (le_div_iff₀ hn_pos).mp hn1
    have hr2 : ((max w₀ (ρ + 1) : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      have : (4 * max w₀ (ρ + 1) : ℕ) ≤ n := hn2
      have hr : (4 : ℝ) * ((max w₀ (ρ + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    exact_mod_cast le_trans hr2 hr1
  have hev_whi : ∀ᶠ n : ℕ in atTop, w_hi n ≤ n := by
    have h1 := hΔ_div_n.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [h1, eventually_ge_atTop 4] with n hΔ4 hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hΔ_le : Δ n ≤ (1 / 4 : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hΔ4
    have hn_r : (n : ℝ) / 2 + Δ n ≤ (n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    exact Nat.ceil_le.mpr hn_r
  filter_upwards [hev_pow, hev_tail, hev_wlo, hev_whi, eventually_ge_atTop 2] with
    n hpow_le htail_le hwlo_ge hwhi_le hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hρ_le_wlo : ρ ≤ w_lo n :=
    le_trans (Nat.le_succ ρ) (le_trans (le_max_right w₀ (ρ + 1)) hwlo_ge)
  have hw₀_le_wlo : w₀ ≤ w_lo n := le_trans (le_max_left w₀ (ρ + 1)) hwlo_ge
  have hband := minAsymmetricCoveringCodeSize_le_band_sum (n := n) (ρ := ρ) (w_lo := w_lo n)
    (w_hi := w_hi n) (by omega) hρ_le_wlo hwhi_le
  have hband_real : (minAsymmetricCoveringCodeSize n ρ : ℝ) ≤
      ((Finset.Icc (w_lo n) (w_hi n)).sum (fun w => turanNumber n w (w - ρ)) : ℝ) +
      (((Finset.univ.filter (fun y : Fin n → Fin 2 =>
        (∑ i : Fin n, (y i : ℕ)) < w_lo n ∨ w_hi n < (∑ i : Fin n, (y i : ℕ)))).card : ℝ)) := by
    exact_mod_cast hband
  have hsum_band : ((Finset.Icc (w_lo n) (w_hi n)).sum (fun w => turanNumber n w (w - ρ)) : ℝ) ≤
      ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) * ((n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) ^ ρ) *
        (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
    have hw_each : ∀ w ∈ Finset.Icc (w_lo n) (w_hi n),
        (turanNumber n w (w - ρ) : ℝ) ≤
          ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) / ((w_lo n - ρ : ℕ) : ℝ) ^ ρ) *
            (n.choose (w - ρ) : ℝ) := by
      intro w hw
      have hw_mem := Finset.mem_Icc.mp hw
      have hww₀ : w₀ ≤ w := hw₀_le_wlo.trans hw_mem.1
      have hwn : w ≤ n := hw_mem.2.trans hwhi_le
      have h_tr := hw₀ hww₀ hwn
      have h_tr_le : turanRatio n w (w - ρ) ≤ (muStar ρ + δ) / (w.choose ρ : ℝ) := by
        have hwch_pos : (0 : ℝ) < (w.choose ρ : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        rwa [le_div_iff₀ hwch_pos, mul_comm]
      have h_choose_lb : ((w_lo n - ρ : ℕ) : ℝ) ^ ρ ≤ (w.choose ρ : ℝ) * (Nat.factorial ρ : ℝ) := by
        have h1 : ((w_lo n - ρ : ℕ) : ℝ) ^ ρ ≤ ((w - ρ : ℕ) : ℝ) ^ ρ := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le_sub_right hw_mem.1 ρ) ρ
        exact h1.trans (choose_mul_factorial_ge_sub_pow w ρ (by omega))
      have hwlo_sub_pos : (0 : ℝ) < ((w_lo n - ρ : ℕ) : ℝ) := by
        have : ρ + 1 ≤ w_lo n := le_trans (le_max_right w₀ (ρ + 1)) hwlo_ge
        exact_mod_cast (by omega : 0 < w_lo n - ρ)
      have hwch_pos : (0 : ℝ) < (w.choose ρ : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have h_inv : (muStar ρ + δ) / (w.choose ρ : ℝ) ≤
          (Nat.factorial ρ : ℝ) * (muStar ρ + δ) / ((w_lo n - ρ : ℕ) : ℝ) ^ ρ := by
        rw [div_le_div_iff₀ hwch_pos (by positivity)]
        have hmu_nn : 0 ≤ muStar ρ + δ := by
          have hmu_pos : 0 < muStar ρ := by
            unfold muStar
            have := calibratedRoot_pos hρ
            positivity
          linarith
        calc (muStar ρ + δ) * ((w_lo n - ρ : ℕ) : ℝ) ^ ρ
            ≤ (muStar ρ + δ) * ((w.choose ρ : ℝ) * (Nat.factorial ρ : ℝ)) :=
              mul_le_mul_of_nonneg_left h_choose_lb hmu_nn
          _ = (Nat.factorial ρ : ℝ) * (muStar ρ + δ) * (w.choose ρ : ℝ) := by ring
      have ht_eq : (turanNumber n w (w - ρ) : ℝ) =
          turanRatio n w (w - ρ) * (n.choose (w - ρ) : ℝ) := by
        unfold turanRatio
        have hch_pos : (0 : ℝ) < (n.choose (w - ρ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega)
        field_simp [ne_of_gt hch_pos]
      rw [ht_eq]
      exact mul_le_mul_of_nonneg_right (h_tr_le.trans h_inv) (by positivity)
    have hsum1 : (Finset.Icc (w_lo n) (w_hi n)).sum (fun w => (turanNumber n w (w - ρ) : ℝ)) ≤
        ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) / ((w_lo n - ρ : ℕ) : ℝ) ^ ρ) *
          (Finset.Icc (w_lo n) (w_hi n)).sum (fun w => (n.choose (w - ρ) : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hw_each
    have hsum_choose : (Finset.Icc (w_lo n) (w_hi n)).sum (fun w => (n.choose (w - ρ) : ℝ)) ≤
        (2 : ℝ) ^ n := by
      have hinj : Set.InjOn (fun w => w - ρ) (Finset.Icc (w_lo n) (w_hi n)) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha1 := (Finset.mem_Icc.mp ha).1
        have hb1 := (Finset.mem_Icc.mp hb).1
        omega
      have hmap : ((Finset.Icc (w_lo n) (w_hi n)).image (fun w => w - ρ)).sum
          (fun k => (n.choose k : ℝ)) =
          (Finset.Icc (w_lo n) (w_hi n)).sum (fun w => (n.choose (w - ρ) : ℝ)) :=
        Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)
      rw [← hmap]
      have hsub_rng : (Finset.Icc (w_lo n) (w_hi n)).image (fun w => w - ρ) ⊆ Finset.range (n + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨w, hw, rfl⟩
        have hw2 := (Finset.mem_Icc.mp hw).2
        rw [Finset.mem_range]
        omega
      calc ((Finset.Icc (w_lo n) (w_hi n)).image (fun w => w - ρ)).sum (fun k => (n.choose k : ℝ))
          ≤ (Finset.range (n + 1)).sum (fun k => (n.choose k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ n := by exact_mod_cast Nat.sum_range_choose n
    have hcoeff_nn : 0 ≤ (Nat.factorial ρ : ℝ) * (muStar ρ + δ) / ((w_lo n - ρ : ℕ) : ℝ) ^ ρ := by
      have hmu_pos : 0 < muStar ρ := by
        unfold muStar
        have := calibratedRoot_pos hρ
        positivity
      positivity
    calc (Finset.Icc (w_lo n) (w_hi n)).sum (fun w => (turanNumber n w (w - ρ) : ℝ))
        ≤ ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) / ((w_lo n - ρ : ℕ) : ℝ) ^ ρ) * (2 : ℝ) ^ n :=
          hsum1.trans (mul_le_mul_of_nonneg_left hsum_choose hcoeff_nn)
      _ = ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) * ((n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) ^ ρ) *
            (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
          have hwlo_sub_pos : (0 : ℝ) < ((w_lo n - ρ : ℕ) : ℝ) := by
            have : ρ + 1 ≤ w_lo n := le_trans (le_max_right w₀ (ρ + 1)) hwlo_ge
            exact_mod_cast (by omega : 0 < w_lo n - ρ)
          rw [div_pow]
          field_simp [ne_of_gt hn_pos, ne_of_gt hwlo_sub_pos]
  have htail_bound : (((Finset.univ.filter (fun y : Fin n → Fin 2 =>
        (∑ i : Fin n, (y i : ℕ)) < w_lo n ∨ w_hi n < (∑ i : Fin n, (y i : ℕ)))).card : ℝ)) ≤
      (ε / 4) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
    have hΔ_nn : 0 ≤ Δ n := Real.sqrt_nonneg _
    have hlo_r : (w_lo n : ℝ) ≤ (n : ℝ) / 2 - Δ n := by
      dsimp only [w_lo]
      apply Nat.floor_le
      by_contra hneg
      have h0 : Nat.floor ((n : ℝ) / 2 - Δ n) = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
      have hpos : 1 ≤ w_lo n :=
        le_trans (by omega : 1 ≤ ρ + 1) (le_trans (le_max_right w₀ (ρ + 1)) hwlo_ge)
      dsimp only [w_lo] at hpos
      omega
    have hhi_r : (n : ℝ) / 2 + Δ n ≤ (w_hi n : ℝ) := Nat.le_ceil _
    have htwo := binVec_tail_le_two_exp (n := n) (by omega) hΔ_nn hlo_r hhi_r
    have hexp_eq : Real.exp (-2 * (Δ n) ^ 2 / (n : ℝ)) = 1 / (n : ℝ) ^ (2 * ρ + 2) := by
      have hsq : (Δ n) ^ 2 = ((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) := by
        dsimp only [Δ]
        refine Real.sq_sqrt ?_
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1
        positivity
      rw [hsq]
      have harg : -2 * (((ρ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
          -(((2 * ρ + 2 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]
        push_cast
        ring
      rw [harg, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos _), one_div]
    rw [hexp_eq] at htwo
    have htwo' : 2 * (2 : ℝ) ^ n * (1 / (n : ℝ) ^ (2 * ρ + 2)) =
        (2 / (n : ℝ) ^ (ρ + 2)) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
      have hpow_eq : (n : ℝ) ^ (2 * ρ + 2) = (n : ℝ) ^ (ρ + 2) * (n : ℝ) ^ ρ := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_eq]
      field_simp [ne_of_gt hn_pos]
    rw [htwo'] at htwo
    exact htwo.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right htail_le (by positivity)) (by positivity))
  calc (minAsymmetricCoveringCodeSize n ρ : ℝ)
      ≤ ((Nat.factorial ρ : ℝ) * (muStar ρ + δ) * ((n : ℝ) / ((w_lo n - ρ : ℕ) : ℝ)) ^ ρ) *
          (2 : ℝ) ^ n / (n : ℝ) ^ ρ + (ε / 4) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ :=
          hband_real.trans (add_le_add hsum_band htail_bound)
    _ ≤ ((Nat.factorial ρ : ℝ) * (2 : ℝ) ^ ρ * muStar ρ + 3 * ε / 4) *
          (2 : ℝ) ^ n / (n : ℝ) ^ ρ + (ε / 4) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by
          gcongr
    _ = (Nat.factorial ρ * (2 : ℝ) ^ ρ * muStar ρ + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ ρ := by ring

/-- Explicit `ρ = 2` asymmetric covering code record:
`K^+(n, 2) ≤ (7448 / 125 + ε) * 2^n / n^2` (`59.584 + ε` vs. GKPW `64` and Pikhurko `74.139`). -/
theorem asymmetricCoveringCode_rho2_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (minAsymmetricCoveringCodeSize n 2 : ℝ) ≤ (7448 / 125 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
  have h := asymmetricCoveringCode_le_muStar (ρ := 2) (by omega) hε
  filter_upwards [h, eventually_ge_atTop 1] with n hn _
  have hmu : (Nat.factorial 2 : ℝ) * (2 : ℝ) ^ 2 * muStar 2 < 7448 / 125 := by
    have h2 := muStar_2_lt
    norm_num at h2 ⊢
    linarith
  have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by positivity
  calc (minAsymmetricCoveringCodeSize n 2 : ℝ)
      ≤ (Nat.factorial 2 * (2 : ℝ) ^ 2 * muStar 2 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := hn
    _ = (Nat.factorial 2 * (2 : ℝ) ^ 2 * muStar 2 + ε) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by ring
    _ ≤ (7448 / 125 + ε) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) h2n_pos
    _ = (7448 / 125 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by ring

/-- Explicit `ρ = 3` asymmetric covering code record:
`K^+(n, 3) ≤ (2808 / 5 + ε) * 2^n / n^3` (`561.6 + ε` vs. GKPW `768` and Pikhurko `673.71`). -/
theorem asymmetricCoveringCode_rho3_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (minAsymmetricCoveringCodeSize n 3 : ℝ) ≤ (2808 / 5 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 3 := by
  have h := asymmetricCoveringCode_le_muStar (ρ := 3) (by omega) hε
  filter_upwards [h, eventually_ge_atTop 1] with n hn _
  have hmu : (Nat.factorial 3 : ℝ) * (2 : ℝ) ^ 3 * muStar 3 < 2808 / 5 := by
    have h3 := muStar_3_lt
    norm_num at h3 ⊢
    linarith
  have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 3 := by positivity
  calc (minAsymmetricCoveringCodeSize n 3 : ℝ)
      ≤ (Nat.factorial 3 * (2 : ℝ) ^ 3 * muStar 3 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 3 := hn
    _ = (Nat.factorial 3 * (2 : ℝ) ^ 3 * muStar 3 + ε) * ((2 : ℝ) ^ n / (n : ℝ) ^ 3) := by ring
    _ ≤ (2808 / 5 + ε) * ((2 : ℝ) ^ n / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) h2n_pos
    _ = (2808 / 5 + ε) * (2 : ℝ) ^ n / (n : ℝ) ^ 3 := by ring

end AsymmetricCoveringCodes

section InsertionCoveringCodes

/-- A code `C ⊆ (Fin r → Fin n)` is an `(s, r)`-insertion covering code
(equivalently, a `(s - r)`-insertion covering code) over `[n]` if every word
`y : Fin s → Fin n` contains some codeword `x ∈ C` as a subsequence
(`List.Sublist (List.ofFn x) (List.ofFn y)`). -/
def IsInsertionCoveringCode (n s r : ℕ) (C : Finset (Fin r → Fin n)) : Prop :=
  ∀ y : Fin s → Fin n, ∃ x ∈ C, List.Sublist (List.ofFn x) (List.ofFn y)

lemma isInsertionCoveringCode_univ {n s r : ℕ} (hrs : r ≤ s) :
    IsInsertionCoveringCode n s r Finset.univ := by
  intro y
  let l := List.take r (List.ofFn y)
  have hlen : l.length = r := by
    dsimp [l]
    rw [List.length_take, List.length_ofFn]
    exact min_eq_left hrs
  let x : Fin r → Fin n := fun i => l[i.1]'(by rw [hlen]; exact i.2)
  refine ⟨x, Finset.mem_univ x, ?_⟩
  have hof : List.ofFn x = l := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen]
    · intro i _ _
      simp [x]
  rw [hof]
  exact List.take_sublist r (List.ofFn y)

/-- Minimum cardinality `K_n(s, r)` of an `(s, r)`-insertion covering code over `[n]`. -/
noncomputable def minInsertionCoveringCodeSize (n s r : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin r → Fin n), IsInsertionCoveringCode n s r C ∧ C.card = m}

theorem minInsertionCoveringCodeSize_le_of_isInsertionCoveringCode
    {n s r : ℕ} {C : Finset (Fin r → Fin n)} (hC : IsInsertionCoveringCode n s r C) :
    minInsertionCoveringCodeSize n s r ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

private lemma exists_sublist_mem_length {α : Type*} :
    ∀ (t : List α) {a : α} {m : ℕ}, a ∈ t → 1 ≤ m → m ≤ t.length →
      ∃ l' : List α, List.Sublist l' t ∧ l'.length = m ∧ a ∈ l'
  | [], _, _, ha, _, _ => by simp at ha
  | b :: t, a, m, ha, hm1, hm_len => by
    simp only [List.mem_cons] at ha
    rcases ha with rfl | hat
    · let l' := a :: List.take (m - 1) t
      refine ⟨l', ?_, ?_, by simp [l']⟩
      · exact List.Sublist.cons_cons a (List.take_sublist (m - 1) t)
      · simp only [l', List.length_cons, List.length_take]
        simp only [List.length_cons] at hm_len
        omega
    · by_cases hm_eq : m = t.length + 1
      · refine ⟨b :: t, List.Sublist.refl _, hm_eq.symm, by simp [hat]⟩
      · have hm_le : m ≤ t.length := by simp only [List.length_cons] at hm_len; omega
        obtain ⟨l', hl'_sub, hl'_len, hl'_mem⟩ := exists_sublist_mem_length t hat hm1 hm_le
        exact ⟨l', hl'_sub.cons b, hl'_len, hl'_mem⟩

private lemma exists_sublist_not_nodup_length {α : Type*} :
    ∀ (l : List α) {r : ℕ}, ¬ l.Nodup → 2 ≤ r → r ≤ l.length →
      ∃ x : List α, List.Sublist x l ∧ x.length = r ∧ ¬ x.Nodup
  | [], _, _, hr2, hlen => by simp at hlen; omega
  | a :: t, r, hnd, hr2, hlen => by
    rw [List.nodup_cons] at hnd
    by_cases hat : a ∈ t
    · have hm1 : 1 ≤ r - 1 := by omega
      have hm_len : r - 1 ≤ t.length := by simp only [List.length_cons] at hlen; omega
      obtain ⟨l', hl'_sub, hl'_len, hl'_mem⟩ := exists_sublist_mem_length t hat hm1 hm_len
      refine ⟨a :: l', List.Sublist.cons_cons a hl'_sub, ?_, ?_⟩
      · simp only [List.length_cons, hl'_len]; omega
      · rw [List.nodup_cons]; exact fun h => h.1 hl'_mem
    · have hnd_t : ¬ t.Nodup := fun ht => hnd ⟨hat, ht⟩
      by_cases hr_le : r ≤ t.length
      · obtain ⟨x, hx_sub, hx_len, hx_nd⟩ := exists_sublist_not_nodup_length t hnd_t hr2 hr_le
        exact ⟨x, hx_sub.cons a, hx_len, hx_nd⟩
      · have hr_eq : r = (a :: t).length := by simp only [List.length_cons] at hlen ⊢; omega
        refine ⟨a :: t, List.Sublist.refl _, hr_eq.symm, ?_⟩
        rw [List.nodup_cons]
        exact hnd

/-- **Symmetric Permutation Blow-Up Bound** (Pikhurko–Verbitsky–Zhukovskii,
*IEEE Trans. Inform. Theory* **71**(6), 2025 / `arXiv:2409.06425`):
for all `2 ≤ r ≤ s ≤ n`,
`minInsertionCoveringCodeSize n s r ≤ turanNumber n s r * r! + (n^r - n.descFactorial r)`. -/
theorem minInsertionCoveringCodeSize_le_turanNumber {n s r : ℕ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (_hsn : s ≤ n) :
    minInsertionCoveringCodeSize n s r ≤
      turanNumber n s r * Nat.factorial r + (n ^ r - Nat.descFactorial n r) := by
  classical
  obtain ⟨G, hG_turan, hG_card⟩ :=
    exists_isTuranSystem_card_eq (n := n) (s := s) (r := r) hrs
  let C_rainbow : Finset (Fin r → Fin n) :=
    Finset.univ.filter (fun x => Function.Injective x ∧ Finset.univ.image x ∈ G)
  let C_rep : Finset (Fin r → Fin n) :=
    Finset.univ.filter (fun x => ¬ Function.Injective x)
  let C : Finset (Fin r → Fin n) := C_rainbow ∪ C_rep
  have hC : IsInsertionCoveringCode n s r C := by
    intro y
    by_cases hy_inj : Function.Injective y
    · let S : Finset (Fin n) := Finset.univ.image y
      have hS_card : S.card = s := by
        rw [Finset.card_image_of_injective Finset.univ hy_inj, Finset.card_univ, Fintype.card_fin]
      obtain ⟨A, hAG, hAS⟩ := hG_turan.2 S hS_card
      let l : List (Fin n) := (List.ofFn y).filter (fun z => z ∈ A)
      have hl_sub : List.Sublist l (List.ofFn y) := List.filter_sublist
      have hl_nd : l.Nodup := (List.nodup_ofFn.mpr hy_inj).filter _
      have hl_toFinset : l.toFinset = A := by
        ext z
        simp only [l, List.mem_toFinset, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
        constructor
        · rintro ⟨_, hzA⟩; exact hzA
        · intro hzA
          have hzS : z ∈ S := hAS hzA
          rcases Finset.mem_image.mp hzS with ⟨i, _, rfl⟩
          exact ⟨⟨i, rfl⟩, hzA⟩
      have hl_len : l.length = r := by
        rw [← List.toFinset_card_of_nodup hl_nd, hl_toFinset]
        exact hG_turan.1 A hAG
      let x : Fin r → Fin n := fun i => l[i.1]'(by rw [hl_len]; exact i.2)
      have hx_ofFn : List.ofFn x = l := by
        apply List.ext_getElem
        · rw [List.length_ofFn, hl_len]
        · intro i _ _; simp [x]
      have hx_inj : Function.Injective x := by
        rw [← List.nodup_ofFn, hx_ofFn]
        exact hl_nd
      have hx_img : Finset.univ.image x = A := by
        rw [← hl_toFinset, ← hx_ofFn]
        ext z
        simp [List.mem_ofFn]
      refine ⟨x, Finset.mem_union_left _ ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_inj, hx_img ▸ hAG⟩
      · rw [hx_ofFn]; exact hl_sub
    · have hnd_y : ¬ (List.ofFn y).Nodup := by rwa [List.nodup_ofFn]
      have hr_len : r ≤ (List.ofFn y).length := by rw [List.length_ofFn]; exact hrs
      obtain ⟨l, hl_sub, hl_len, hl_nd⟩ :=
        exists_sublist_not_nodup_length (List.ofFn y) hnd_y hr hr_len
      let x : Fin r → Fin n := fun i => l[i.1]'(by rw [hl_len]; exact i.2)
      have hx_ofFn : List.ofFn x = l := by
        apply List.ext_getElem
        · rw [List.length_ofFn, hl_len]
        · intro i _ _; simp [x]
      have hx_not_inj : ¬ Function.Injective x := by
        rw [← List.nodup_ofFn, hx_ofFn]
        exact hl_nd
      refine ⟨x, Finset.mem_union_right _ ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_not_inj⟩
      · rw [hx_ofFn]; exact hl_sub
  have hC_rainbow_card : C_rainbow.card ≤ turanNumber n s r * Nat.factorial r := by
    have hdecomp : C_rainbow = G.biUnion (fun A =>
        Finset.univ.filter (fun x : Fin r → Fin n =>
          Function.Injective x ∧ Finset.univ.image x = A)) := by
      ext x
      simp only [C_rainbow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx_inj, hx_img⟩
        exact ⟨Finset.univ.image x, hx_img, hx_inj, rfl⟩
      · rintro ⟨A, hAG, hx_inj, rfl⟩
        exact ⟨hx_inj, hAG⟩
    rw [hdecomp]
    refine Finset.card_biUnion_le.trans ?_
    calc G.sum (fun A => (Finset.univ.filter (fun x : Fin r → Fin n =>
            Function.Injective x ∧ Finset.univ.image x = A)).card)
        ≤ G.sum (fun _ => Nat.factorial r) := by
          refine Finset.sum_le_sum fun A hAG => ?_
          have hA_card : A.card = r := hG_turan.1 A hAG
          let e : {z : Fin n // z ∈ A} ≃ Fin r :=
            Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hA_card)
          let S_A := Finset.univ.filter (fun x : Fin r → Fin n =>
            Function.Injective x ∧ Finset.univ.image x = A)
          have hinj_perm : ∀ x ∈ S_A, ∃ σ : Equiv.Perm (Fin r),
              ∀ i : Fin r, x i = (e.symm (σ i)).1 := by
            intro x hx
            rcases (Finset.mem_filter.mp hx).2 with ⟨hx_inj, hx_img⟩
            let f : Fin r → Fin r := fun i =>
              e ⟨x i, by rw [← hx_img]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
            have hf_inj : Function.Injective f := by
              intro i j hij
              apply hx_inj
              have h1 := congrArg e.symm hij
              simp only [f, Equiv.symm_apply_apply, Subtype.mk.injEq] at h1
              exact h1
            let σ : Equiv.Perm (Fin r) :=
              Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
            refine ⟨σ, fun i => ?_⟩
            change x i = (e.symm (f i)).1
            dsimp only [f]
            rw [Equiv.symm_apply_apply]
          choose φ hφ using hinj_perm
          have hφ_inj : ∀ (x₁ : Fin r → Fin n) (hx₁ : x₁ ∈ S_A)
              (x₂ : Fin r → Fin n) (hx₂ : x₂ ∈ S_A), φ x₁ hx₁ = φ x₂ hx₂ → x₁ = x₂ := by
            intro x₁ hx₁ x₂ hx₂ heq
            ext i
            rw [hφ x₁ hx₁ i, hφ x₂ hx₂ i, heq]
          calc S_A.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := by
                refine Finset.card_le_card_of_injOn
                  (fun x => if hx : x ∈ S_A then φ x hx else 1)
                  (fun _ _ => Finset.mem_univ _) ?_
                intro x₁ hx₁ x₂ hx₂ heq
                have hx₁' : x₁ ∈ S_A := hx₁
                have hx₂' : x₂ ∈ S_A := hx₂
                dsimp only at heq
                simp only [hx₁', hx₂', ↓reduceDIte] at heq
                exact hφ_inj x₁ hx₁' x₂ hx₂' heq
            _ = Nat.factorial r := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ = G.card * Nat.factorial r := by simp
      _ = turanNumber n s r * Nat.factorial r := by rw [hG_card]
  have hC_rep_card : C_rep.card = n ^ r - Nat.descFactorial n r := by
    let C_inj : Finset (Fin r → Fin n) := Finset.univ.filter Function.Injective
    have hpart : C_inj.card + C_rep.card = (Finset.univ : Finset (Fin r → Fin n)).card := by
      have hdisj : Disjoint C_inj C_rep := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
      have hunion : C_inj ∪ C_rep = Finset.univ := by
        ext x
        simp only [C_inj, C_rep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em (Function.Injective x))
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard_univ : (Finset.univ : Finset (Fin r → Fin n)).card = n ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcard_inj : C_inj.card = Nat.descFactorial n r := by
      have hbij : C_inj.card = Fintype.card (Fin r ↪ Fin n) := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Function.Embedding.toFun h)
          (fun f _ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩, rfl⟩)
      rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    omega
  have hle := minInsertionCoveringCodeSize_le_of_isInsertionCoveringCode hC
  calc minInsertionCoveringCodeSize n s r
      ≤ C.card := hle
    _ ≤ C_rainbow.card + C_rep.card := Finset.card_union_le C_rainbow C_rep
    _ ≤ turanNumber n s r * Nat.factorial r + (n ^ r - Nat.descFactorial n r) :=
        add_le_add hC_rainbow_card (le_of_eq hC_rep_card)

/-- **Insertion Covering Code Record (`ρ ≥ 2`)**:
for every `ρ ≥ 2` and `ε > 0`, eventually in `r` and then eventually in `n`, the
`(r + ρ, r)`-insertion covering code density over `[n]` satisfies
`minInsertionCoveringCodeSize n (r + ρ) r / n^r < (muStar ρ + ε) / (r + ρ).choose ρ`,
improving both Gao–Kuang–Pikhurko–Wang (`2^(ρ + 1)`) and Pikhurko (`muPikhurko ρ`). -/
theorem insertionCoveringDensity_lt_muStar {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ ⦃r : ℕ⦄, r₀ ≤ r →
      ∀ᶠ n : ℕ in atTop,
        (minInsertionCoveringCodeSize n (r + ρ) r : ℝ) / (n : ℝ) ^ r <
          (muStar ρ + ε) / ((r + ρ).choose ρ : ℝ) := by
  obtain ⟨r₁, hr₁⟩ := turanRatio_le_muStar hρ (ε := ε / 2) (by linarith)
  refine ⟨max r₁ 2, le_max_right r₁ 2, fun r hr => ?_⟩
  have hr_ge_r1 : r₁ ≤ r := le_trans (le_max_left r₁ 2) hr
  have hr2 : 2 ≤ r := le_trans (le_max_right r₁ 2) hr
  have h_tur := hr₁ r hr_ge_r1
  have h_desc_tendsto : Tendsto (fun n : ℕ => (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 1) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r =
          (Finset.range r).prod (fun i => 1 - (i : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop r, eventually_ge_atTop 1] with n hnr _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : (n : ℝ) ^ r = (Finset.range r).prod (fun _ => (n : ℝ)) := by
        simp [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hin : i ≤ n := le_trans (le_of_lt hir) hnr
      rw [Nat.cast_sub hin]
      field_simp [ne_of_gt hn_pos]
    rw [tendsto_congr' heq]
    have hprod : Tendsto (fun n : ℕ => (Finset.range r).prod (fun i => 1 - (i : ℝ) / (n : ℝ)))
        atTop (𝓝 ((Finset.range r).prod (fun _ => (1 : ℝ)))) := by
      refine tendsto_finsetProd (Finset.range r) fun i _ => ?_
      have hz : Tendsto (fun n : ℕ => (i : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    simpa using hprod
  have hch_pos : (0 : ℝ) < ((r + ρ).choose ρ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h_err_tendsto : Tendsto (fun n : ℕ => 1 - (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_desc_tendsto
  have h_err_ev : ∀ᶠ n : ℕ in atTop,
      1 - (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r < (ε / 2) / ((r + ρ).choose ρ : ℝ) :=
    h_err_tendsto.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h_err_ev, eventually_ge_atTop (r + ρ), eventually_ge_atTop 1] with
    n hn_err hnr _
  have hn_tur : turanRatio n (r + ρ) r ≤ (muStar ρ + ε / 2) / ((r + ρ).choose ρ : ℝ) := by
    rw [le_div_iff₀ hch_pos, mul_comm]
    exact h_tur n hnr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbound := minInsertionCoveringCodeSize_le_turanNumber (n := n) (s := r + ρ) (r := r)
    hr2 (by omega) hnr
  have hdesc_le : Nat.descFactorial n r ≤ n ^ r := Nat.descFactorial_le_pow n r
  have hbound_real : (minInsertionCoveringCodeSize n (r + ρ) r : ℝ) ≤
      (turanNumber n (r + ρ) r : ℝ) * (Nat.factorial r : ℝ) +
        ((n : ℝ) ^ r - (Nat.descFactorial n r : ℝ)) := by
    have h1 : (minInsertionCoveringCodeSize n (r + ρ) r : ℝ) ≤
        ((turanNumber n (r + ρ) r * Nat.factorial r + (n ^ r - Nat.descFactorial n r) : ℕ) : ℝ) := by
      exact_mod_cast hbound
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hdesc_le, Nat.cast_pow] at h1
  have hdiv : (minInsertionCoveringCodeSize n (r + ρ) r : ℝ) / (n : ℝ) ^ r ≤
      turanRatio n (r + ρ) r + (1 - (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r) := by
    have h1 : ((turanNumber n (r + ρ) r : ℝ) * (Nat.factorial r : ℝ) +
        ((n : ℝ) ^ r - (Nat.descFactorial n r : ℝ))) / (n : ℝ) ^ r =
        turanRatio n (r + ρ) r * ((Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r) +
          (1 - (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r) := by
      unfold turanRatio
      have hdesc : (n.choose r : ℝ) * (Nat.factorial r : ℝ) = (Nat.descFactorial n r : ℝ) := by
        exact_mod_cast
          (mul_comm (Nat.factorial r) (n.choose r) ▸ Nat.descFactorial_eq_factorial_mul_choose n r).symm
      have hch_n_pos : (0 : ℝ) < (n.choose r : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      field_simp [ne_of_gt hn_pos, ne_of_gt hch_n_pos]
      rw [← hdesc]
      ring
    have h2 : turanRatio n (r + ρ) r * ((Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r) ≤
        turanRatio n (r + ρ) r := by
      have htr_nn : 0 ≤ turanRatio n (r + ρ) r := by unfold turanRatio; positivity
      have hratio_le1 : (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r ≤ 1 := by
        rw [div_le_one (pow_pos hn_pos r)]
        exact_mod_cast hdesc_le
      exact mul_le_of_le_one_right htr_nn hratio_le1
    exact (div_le_div_of_nonneg_right hbound_real (by positivity)).trans (by linarith [h1, h2])
  have h_sum : turanRatio n (r + ρ) r + (1 - (Nat.descFactorial n r : ℝ) / (n : ℝ) ^ r) <
      (muStar ρ + ε) / ((r + ρ).choose ρ : ℝ) := by
    have heq : (muStar ρ + ε) / ((r + ρ).choose ρ : ℝ) =
        (muStar ρ + ε / 2) / ((r + ρ).choose ρ : ℝ) + (ε / 2) / ((r + ρ).choose ρ : ℝ) := by
      ring
    linarith
  exact hdiv.trans_lt h_sum

end InsertionCoveringCodes

end

end TruthMines.CalibratedTuranSystems
