import TruthMines.MultiCenterPadeDeterminantBarriers.MultiCenterHasseRowBudget

/-!
# Explicit Multi-Center Hermite–Padé Determinant Family, Adelic Balance, Gain Partition, and Unconditional Saddle-Point Obstruction

This module specifies a concrete `k`-center multivariable Hermite–Padé interpolation determinant
family over an arbitrary algebraic number field `K` (`[Field K] [NumberField K]`), proves its
placewise gain partition inequality, proves its global Product-Formula adelic determinant balance
inequality, and pairs both with the CRT Hasse–Schmidt additive row-budget theorem
(`multicenter_rowReduction_additive_row_budget`, derived from `multicenter_coprime_jet_dvd` in
`MultiCenterHasseRowBudget.lean`) to establish an unconditional `Ω(W / log W)` saddle-point
obstruction for the construction:

1. **Möbius `{0, 1, ∞}` Three-Cusp Charts, Cusp Disjointness, and Adelic Gain Partition**:
   - `moebiusThreeCusps_injective`: every nonsingular Möbius transformation
     `t ↦ (a t + b) / (c t + d)` (`a d - b c ≠ 0`, `c, d, c + d ≠ 0`) embeds `{0, 1, ∞}`
     injectively as three distinct evaluation centers `![b / d, (a + b) / (c + d), a / c]` in `K`
     (nonzero when `a, b, a + b ≠ 0`).
   - `cusp_proximity_pairwise_disjoint_nonarch`, `cusp_proximity_pairwise_disjoint_arch`,
     `threeCusp_local_gain_partition_nonarch`, and `threeCusp_local_gain_partition_arch`:
     at every non-archimedean and archimedean place, at most one of `{0, 1, ∞}` carries positive
     proximity gain, so the sum of the three cusp gains equals their pointwise maximum.
   - `separated_centers_adelic_gain_partition`: for any `z : Fin k → K` pairwise separated by `1`
     at active finite places `v ∈ S_fin` and infinite places `w`, the centerwise adelic proximity
     gains `G_j` satisfy `∀ j, 0 ≤ G_j` and `∑ j : Fin k, G_j ≤ G_tot`.

2. **Explicit Multi-Center Hermite–Padé Matrix, Unimodular Row Reduction, and Global Adelic
   Product-Formula Balance**:
   - `mcCenterAuxRow_eq_binomial_sum`: exact center-`z₀` multivariable binomial expansion of
     `pastenRowC` on `gridS m q v` into `mcCenterHasseGridRow m q z₀ p`.
   - `multiCenterSubmatrix` & `reducedMultiCenterSubmatrix`: square `(N₀ + ∑_j #(Bset j))`
     evaluation submatrix combining a shared base row block `rowA : ιA → _ → K` with `k`
     center-specialized auxiliary blocks `(Bset j)_{j : Fin k}`, satisfying
     `det_reducedMultiCenterSubmatrix_eq` and exact `< paramD m q` cancellation
     `reducedMultiCenterSubmatrix_inr` across all `k` centers simultaneously.
   - `multiCenter_finitePlace_det_le`, `multiCenter_infinitePlace_det_le`, and
     `multiCenter_adelic_determinant_balance`: proves local ultrametric/archimedean contractions
     and applies the Number Field Product Formula (`NumberField.prod_abs_eq_one`) to every
     nonsingular `multiCenterSubmatrix` (`Δ ≠ 0`) to prove the global adelic determinant balance
     `∑ j : Fin k, avgValuationGain m q (Bset j) * G_j ≤
       ([K : ℚ] * Real.log C_mc) / (paramD m q * N₁) +
         (k * Height.logHeight (pastenPsi m q v z_tilde ϖ)) / paramD m q`.

3. **Unconditional Saddle-Point Obstructions (`multiCenter_certifiedUpperBound_obstruction` and
   `multiCenter_pade_family_saddle_point_obstruction`)**:
   - Combines the proved additive row-budget bound (`multicenter_rowReduction_additive_row_budget`)
     and the proved separated-center gain partition (`separated_centers_adelic_gain_partition`) to
     prove unconditionally that for **every** `k ≥ 1` injective centers `z : Fin k → K`, `m ≥ 1`,
     `q ≥ 2`, `N₁ ≥ 1`, and row-reducing base family `rowA : ιA → Grid → K`, both the certified
     upper-bound envelope `(W / (m + 1) + c₀ * (#ιA / N₁)) / α_max` and any `G_tot` satisfying
     the reverse balance `(t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, α_j * G_j` (`W ≤ t + G_tot`)
     are bounded below by `min (1 / 6) (c₀ / 4) * (W / Real.log W)`.
-/

set_option autoImplicit false

namespace TruthMines.MultiCenterPadeDeterminantBarriers

open scoped Classical Finset BigOperators Matrix NumberField
open TruthMines.NumberFieldSubexponentialAbc

/-! ## Section 1: Möbius `{0, 1, ∞}` Three-Cusp Charts, Cusp Disjointness, and Gain Partition -/

/-- Image of `{0, 1, ∞} ⊂ ℙ¹(K)` under the Möbius transformation `t ↦ (a t + b) / (c t + d)`. -/
def moebiusThreeCusps {K : Type*} [Field K] (a b c d : K) : Fin 3 → K :=
  ![b / d, (a + b) / (c + d), a / c]

/-- Any nonsingular Möbius transformation (`a * d - b * c ≠ 0`) with finite images (`c, d, c + d ≠ 0`)
maps `{0, 1, ∞}` injectively to three distinct evaluation centers in `K` (and into `Kˣ` when
`a, b, a + b ≠ 0`). -/
theorem moebiusThreeCusps_injective {K : Type*} [Field K] {a b c d : K}
    (hdet : a * d - b * c ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hcd : c + d ≠ 0) :
    Function.Injective (moebiusThreeCusps a b c d) := by
  have h01 : b / d ≠ (a + b) / (c + d) := by
    intro hEq
    have hCross : b * (c + d) = (a + b) * d := (div_eq_div_iff hd hcd).mp hEq
    apply hdet
    linear_combination -hCross
  have h02 : b / d ≠ a / c := by
    intro hEq
    have hCross : b * c = a * d := (div_eq_div_iff hd hc).mp hEq
    apply hdet
    linear_combination -hCross
  have h12 : (a + b) / (c + d) ≠ a / c := by
    intro hEq
    have hCross : (a + b) * c = a * (c + d) := (div_eq_div_iff hcd hc).mp hEq
    apply hdet
    linear_combination -hCross
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 (by simpa [moebiusThreeCusps] using hij))
  · exact False.elim (h02 (by simpa [moebiusThreeCusps] using hij))
  · exact False.elim (h01 (by simpa [moebiusThreeCusps] using hij.symm))
  · rfl
  · exact False.elim (h12 (by simpa [moebiusThreeCusps] using hij))
  · exact False.elim (h02 (by simpa [moebiusThreeCusps] using hij.symm))
  · exact False.elim (h12 (by simpa [moebiusThreeCusps] using hij.symm))
  · rfl

/-- **Non-Archimedean `{0, 1, ∞}` Cusp Disjointness**:
For any non-archimedean absolute value `v` on `K` and any `x ∈ K`, the three strict cusp-proximity
regimes `v x < 1`, `v (1 - x) < 1`, and `1 < v x` are pairwise mutually exclusive. -/
theorem cusp_proximity_pairwise_disjoint_nonarch {K : Type*} [Field K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (x : K) :
    ¬ (v x < 1 ∧ v (1 - x) < 1) ∧
    ¬ (v x < 1 ∧ 1 < v x) ∧
    ¬ (v (1 - x) < 1 ∧ 1 < v x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, h1x⟩
    have h1 : (1 : ℝ) ≤ max (v (1 - x)) (v x) := by
      calc
        (1 : ℝ) = v 1 := (map_one v).symm
        _ = v ((1 - x) + x) := by ring_nf
        _ ≤ max (v (1 - x)) (v x) := hv (1 - x) x
    linarith [lt_of_le_of_lt h1 (max_lt h1x hx)]
  · rintro ⟨hx, hinf⟩; linarith
  · rintro ⟨h1x, hinf⟩
    have hle : v x ≤ max (v (1 - x)) (v 1) := by
      calc
        v x = v (-(1 - x) + 1) := by ring_nf
        _ ≤ max (v (-(1 - x))) (v 1) := hv (-(1 - x)) 1
        _ = max (v (1 - x)) (v 1) := by rw [map_neg_eq_map]
    rw [map_one] at hle
    linarith [max_eq_right h1x.le]

/-- **Archimedean `{0, 1, ∞}` Cusp Disjointness**:
For any absolute value `w` on `K` and any `x ∈ K`, the three archimedean cusp neighborhoods
`w x < 1 / 2`, `w (1 - x) < 1 / 2`, and `2 < w x` are pairwise mutually exclusive. -/
theorem cusp_proximity_pairwise_disjoint_arch {K : Type*} [Field K]
    (w : AbsoluteValue K ℝ) (x : K) :
    ¬ (w x < 1 / 2 ∧ w (1 - x) < 1 / 2) ∧
    ¬ (w x < 1 / 2 ∧ 2 < w x) ∧
    ¬ (w (1 - x) < 1 / 2 ∧ 2 < w x) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hx, h1x⟩
    have h1 : (1 : ℝ) ≤ w (1 - x) + w x := by
      calc
        (1 : ℝ) = w 1 := (map_one w).symm
        _ = w ((1 - x) + x) := by ring_nf
        _ ≤ w (1 - x) + w x := w.add_le (1 - x) x
    linarith
  · rintro ⟨hx, hinf⟩; linarith
  · rintro ⟨h1x, hinf⟩
    have hle : w x ≤ w (1 - x) + 1 := by
      calc
        w x = w (1 - (1 - x)) := by ring_nf
        _ ≤ w 1 + w (-(1 - x)) := by simpa [sub_eq_add_neg] using w.add_le 1 (-(1 - x))
        _ = w (1 - x) + 1 := by rw [map_one, map_neg_eq_map]; ring
    linarith

/-- **Exact Non-Archimedean `{0, 1, ∞}` Local Gain Partition**:
At any non-archimedean place `v` and `x ∈ K \ {0, 1}`, the sum of the three cusp proximity gains
`max 0 (-log (v x))`, `max 0 (-log (v (1 - x)))`, and `max 0 (-log (v x⁻¹))` equals their
maximum because at least two of the three summands vanish identically. -/
theorem threeCusp_local_gain_partition_nonarch {K : Type*} [Field K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    let g0 := max (0 : ℝ) (-Real.log (v x))
    let g1 := max (0 : ℝ) (-Real.log (v (1 - x)))
    let gInf := max (0 : ℝ) (-Real.log (v x⁻¹))
    g0 + g1 + gInf = max (max g0 g1) gInf := by
  intro g0 g1 gInf
  have hvx_pos : 0 < v x := v.pos hx0
  have hv1x_pos : 0 < v (1 - x) := v.pos (sub_ne_zero.mpr hx1.symm)
  have hDisj := cusp_proximity_pairwise_disjoint_nonarch hv x
  have hg0_zero_of_ge : 1 ≤ v x → g0 = 0 := fun h =>
    max_eq_left (by linarith [Real.log_nonneg h])
  have hg1_zero_of_ge : 1 ≤ v (1 - x) → g1 = 0 := fun h =>
    max_eq_left (by linarith [Real.log_nonneg h])
  have hgInf_zero_of_le : v x ≤ 1 → gInf = 0 := by
    intro h
    have hInvGe : 1 ≤ v x⁻¹ := by
      rw [map_inv₀]
      exact one_le_inv₀ hvx_pos |>.mpr h
    exact max_eq_left (by linarith [Real.log_nonneg hInvGe])
  have hg0_nn : 0 ≤ g0 := le_max_left 0 _
  have hg1_nn : 0 ≤ g1 := le_max_left 0 _
  have hgInf_nn : 0 ≤ gInf := le_max_left 0 _
  by_cases hlt0 : v x < 1
  · have hge1 : 1 ≤ v (1 - x) := by
      by_contra hlt1; exact hDisj.1 ⟨hlt0, lt_of_not_ge hlt1⟩
    rw [hg1_zero_of_ge hge1, hgInf_zero_of_le hlt0.le, add_zero, add_zero,
      max_eq_left hg0_nn, max_eq_left hg0_nn]
  · have hge0 : 1 ≤ v x := not_lt.mp hlt0
    rw [hg0_zero_of_ge hge0, zero_add]
    by_cases hlt1 : v (1 - x) < 1
    · have hle0 : v x ≤ 1 := by
        by_contra hgt0; exact hDisj.2.2 ⟨hlt1, lt_of_not_ge hgt0⟩
      rw [hgInf_zero_of_le hle0, add_zero, max_eq_right hg1_nn, max_eq_left hg1_nn]
    · rw [hg1_zero_of_ge (not_lt.mp hlt1), zero_add, max_self, max_eq_right hgInf_nn]

private lemma sum_le_of_at_most_one_pos {ι : Type*} (s : Finset ι)
    {g : ι → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hnn : ∀ j ∈ s, 0 ≤ g j) (hle : ∀ j ∈ s, g j ≤ B)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, 0 < g i → 0 < g j → i = j) :
    ∑ j ∈ s, g j ≤ B := by
  by_cases hEx : ∃ i ∈ s, 0 < g i
  · obtain ⟨i₀, hi₀, hpos₀⟩ := hEx
    have hEqSingle : ∑ j ∈ s, g j = g i₀ := by
      refine Finset.sum_eq_single i₀ (fun j hj hne => ?_) (fun hnot => False.elim (hnot hi₀))
      by_contra hgjNe
      have hgjPos : 0 < g j := lt_of_le_of_ne (hnn j hj) (Ne.symm hgjNe)
      exact hne (huniq j hj i₀ hi₀ hgjPos hpos₀)
    rw [hEqSingle]
    exact hle i₀ hi₀
  · have hAll0 : ∀ j ∈ s, g j = 0 := fun j hj =>
      le_antisymm (le_of_not_gt fun hp => hEx ⟨j, hj, hp⟩) (hnn j hj)
    rw [Finset.sum_eq_zero hAll0]
    exact hB

/-- **Unconditional Separated-Center Adelic Gain Partition Theorem**:
Over any number field `K`, if `z : Fin k → K` is pairwise `1`-separated at every active finite
place `v ∈ S_fin` (`∀ i ≠ j, 1 ≤ v (z i - z j)`) and at every infinite place `w`
(`∀ i ≠ j, 1 ≤ w (z i - z j)`), then any non-negative centerwise proximity gains `g_fin_c j v ≤ g_fin v`
(supported on `v (z_tilde - z j) < 1`) and `g_arch_c j w ≤ g_arch w` (supported on
`w (z_tilde - z j) < 1 / 2`) satisfy `0 ≤ G j` and
`∑ j : Fin k, G j ≤ G_tot`. -/
theorem separated_centers_adelic_gain_partition
    {K : Type*} [Field K] [NumberField K] {k : ℕ}
    (z : Fin k → K) (z_tilde : K)
    (S_fin : Finset (NumberField.FinitePlace K))
    (g_fin : NumberField.FinitePlace K → ℝ)
    (g_arch : NumberField.InfinitePlace K → ℝ)
    (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
    (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ)
    (hsep_fin : ∀ v ∈ S_fin, ∀ i j : Fin k, i ≠ j → 1 ≤ v (z i - z j))
    (hsep_arch : ∀ (w : NumberField.InfinitePlace K) (i j : Fin k), i ≠ j → 1 ≤ w (z i - z j))
    (hg_fin_nn : ∀ v ∈ S_fin, 0 ≤ g_fin v)
    (hg_arch_nn : ∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w)
    (hfc_nn : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v)
    (hfc_le : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → g_fin_c j v ≤ g_fin v)
    (hfc_supp : ∀ (j : Fin k) (v : NumberField.FinitePlace K),
      v ∈ S_fin → 0 < g_fin_c j v → v (z_tilde - z j) < 1)
    (hac_nn : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch_c j w)
    (hac_le : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), g_arch_c j w ≤ g_arch w)
    (hac_supp : ∀ (j : Fin k) (w : NumberField.InfinitePlace K),
      0 < g_arch_c j w → w (z_tilde - z j) < 1 / 2) :
    let G : Fin k → ℝ := fun j =>
      (∑ v ∈ S_fin, g_fin_c j v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w
    let G_tot : ℝ :=
      (∑ v ∈ S_fin, g_fin v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
    (∀ j : Fin k, 0 ≤ G j) ∧ (∑ j : Fin k, G j) ≤ G_tot := by
  intro G G_tot
  refine ⟨fun j => add_nonneg (Finset.sum_nonneg fun v hv => hfc_nn j v hv)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) (hac_nn j w)), ?_⟩
  dsimp only [G, G_tot]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := S_fin),
    Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (NumberField.InfinitePlace K)))]
  refine add_le_add (Finset.sum_le_sum fun v hv => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · refine sum_le_of_at_most_one_pos Finset.univ (hg_fin_nn v hv)
      (fun j _ => hfc_nn j v hv) (fun j _ => hfc_le j v hv) fun i _ j _ hi hj => ?_
    by_contra hij
    have h1 : 1 ≤ v (z i - z j) := hsep_fin v hv i j hij
    have hlt_i : v (z_tilde - z i) < 1 := hfc_supp i v hv hi
    have hlt_j : v (z_tilde - z j) < 1 := hfc_supp j v hv hj
    have htri : v (z i - z j) ≤ max (v (z_tilde - z i)) (v (z_tilde - z j)) := by
      have hEq : z i - z j = -(z_tilde - z i) + (z_tilde - z j) := by ring
      rw [hEq]
      refine (NumberField.FinitePlace.add_le v _ _).trans ?_
      rw [map_neg_eq_map]
    linarith [lt_of_le_of_lt (h1.trans htri) (max_lt hlt_i hlt_j)]
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine sum_le_of_at_most_one_pos Finset.univ (hg_arch_nn w)
      (fun j _ => hac_nn j w) (fun j _ => hac_le j w) fun i _ j _ hi hj => ?_
    by_contra hij
    have h1 : 1 ≤ w (z i - z j) := hsep_arch w i j hij
    have hlt_i : w (z_tilde - z i) < 1 / 2 := hac_supp i w hi
    have hlt_j : w (z_tilde - z j) < 1 / 2 := hac_supp j w hj
    have htri : w (z i - z j) ≤ w (z_tilde - z i) + w (z_tilde - z j) := by
      have hEq : z i - z j = -(z_tilde - z i) + (z_tilde - z j) := by ring
      calc
        w (z i - z j) = w.val (-(z_tilde - z i) + (z_tilde - z j)) := by rw [hEq]; rfl
        _ ≤ w.val (-(z_tilde - z i)) + w.val (z_tilde - z j) := w.val.add_le _ _
        _ = w (z_tilde - z i) + w (z_tilde - z j) := by rw [map_neg_eq_map]; rfl
    linarith

/-! ## Section 2: Explicit Multi-Center Hermite–Padé Matrix and Adelic Product-Formula Balance -/

/-- Center-`z₀` Hasse–Schmidt multivariable binomial row on integer-shifted grid coordinates
`s : ℤ × (Fin m → ℕ)`. At `z₀ = 1`, this coincides with `pastenRowA m q p s`. -/
def mcCenterHasseGridRow {K : Type*} [Field K] (m q : ℕ) (z₀ : K)
    (p : ℕ × (Fin m → ℕ)) (s : ℤ × (Fin m → ℕ)) : K :=
  ((shiftedX m q s).choose p.1 : K) * z₀ ^ (shiftedX m q s - p.1) *
    ∏ i : Fin m, ((s.2 i).choose (p.2 i) : K)

/-- Embedding `MCGrid k m q` into shifted integer grid coordinates `(t - shiftC m q, y)` so that
`shiftedX m q (embMCGrid m q s) = s.1.1` and `mcCenterHasseGridRow` pulls back identically to
`mcJetRow`. -/
def embMCGrid (k m q : ℕ) (s : MCGrid k m q) : ℤ × (Fin m → ℕ) :=
  ((s.1.1 : ℤ) - (shiftC m q : ℤ), fun i => (s.2 i).1)

theorem mcCenterHasseGridRow_comp_embMCGrid {K : Type*} [Field K]
    (k m q : ℕ) (z₀ : K) (p : ℕ × (Fin m → ℕ)) (s : MCGrid k m q) :
    mcCenterHasseGridRow m q z₀ p (embMCGrid k m q s) = mcJetRow k m q z₀ p s := by
  have hShift : shiftedX m q (embMCGrid k m q s) = s.1.1 := by
    dsimp only [shiftedX, embMCGrid]
    omega
  simp only [mcCenterHasseGridRow, mcJetRow, hShift]
  rfl

private lemma one_coord_binom_sum_mc {R : Type*} [CommRing R] (f_val : R)
    {y_i β_i K0 : ℕ} (hy : y_i ≤ K0) (hβ : β_i ≤ y_i) :
    (Nat.choose y_i β_i : R) * f_val ^ (y_i - β_i) =
      ∑ k ∈ (Finset.range (K0 + 1)).filter (fun k => β_i ≤ k),
        (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) := by
  have hf_add : f_val ^ (y_i - β_i) = ((f_val - 1) + 1) ^ (y_i - β_i) := by ring
  rw [hf_add, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.mul_sum]
  let S_y := (Finset.range (y_i + 1)).filter fun k => β_i ≤ k
  let S_K := (Finset.range (K0 + 1)).filter fun k => β_i ≤ k
  have hsub : S_y ⊆ S_K := fun k hk => by
    simp only [S_y, S_K, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  have htrim :
      ∑ k ∈ S_K, (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) =
        ∑ k ∈ S_y, (Nat.choose y_i k : R) * (Nat.choose k β_i : R) * (f_val - 1) ^ (k - β_i) := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot => ?_
    simp only [S_K, S_y, Finset.mem_filter, Finset.mem_range] at hk hnot
    have hgt : y_i < k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]; simp
  rw [htrim]
  refine Finset.sum_bij'
    (fun d _ => β_i + d)
    (fun k _ => k - β_i)
    (fun d hd => by
      simp only [Finset.mem_range] at hd
      simp only [S_y, Finset.mem_filter, Finset.mem_range]; omega)
    (fun k hk => by
      simp only [S_y, Finset.mem_filter, Finset.mem_range] at hk
      simp only [Finset.mem_range]; omega)
    (fun _ _ => by omega)
    (fun k hk => by simp only [S_y, Finset.mem_filter] at hk; omega)
    (fun d _ => ?_)
  have hmul_nat : y_i.choose (β_i + d) * (β_i + d).choose β_i =
      y_i.choose β_i * (y_i - β_i).choose d := by
    have h := Nat.choose_mul (n := y_i) (k := β_i + d) (s := β_i) (by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have hmul_R : (Nat.choose y_i (β_i + d) : R) * (Nat.choose (β_i + d) β_i : R) =
      (Nat.choose y_i β_i : R) * (Nat.choose (y_i - β_i) d : R) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hmul_nat
  simp only [Nat.add_sub_cancel_left]
  rw [hmul_R]; ring

private lemma prod_univ_sum_piFinset_mc {m : ℕ} {R : Type*} [CommSemiring R]
    (t : Fin m → Finset ℕ) (g : Fin m → ℕ → R) :
    (∏ i : Fin m, ∑ k ∈ t i, g i k) =
      ∑ ν ∈ Fintype.piFinset t, ∏ i : Fin m, g i (ν i) := by
  simp only [Fintype.piFinset, Finset.prod_sum]
  refine Finset.sum_bij'
    (fun f _ i => f i (Finset.mem_univ i))
    (fun ν _ i _ => ν i)
    (fun f hf => by
      simp only [Finset.mem_map, Finset.mem_pi] at hf ⊢
      exact ⟨f, fun i _ => hf i (Finset.mem_univ i), rfl⟩)
    (fun ν hν => by
      simp only [Finset.mem_map, Finset.mem_pi] at hν ⊢
      rcases hν with ⟨f, hf, rfl⟩
      exact fun i _ => hf i (Finset.mem_univ i))
    (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun f _ => by rw [Finset.prod_attach Finset.univ (fun i => g i (f i (Finset.mem_univ i)))])

/-- **Exact Center-`z₀` Multivariable Binomial Expansion of `pastenRowC`**:
Generalizes `pastenRowC_eq_binomial_sum` from `z₀ = 1` to any evaluation center `z₀ ∈ K` on
`gridS m q v`. -/
theorem mcCenterAuxRow_eq_binomial_sum {K : Type*} [Field K] {m q : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) {v : Fin m → ℤ}
    (hv : ∀ i : Fin m, 2 * |v i| ≤ (m : ℤ) * (q : ℤ))
    (z₀ z_tilde : K) (ϖ : Fin m → K) {ρ_star : K} (hρ_star : ρ_star ≠ 0)
    (ρ : Fin m → K) (β : Fin m → ℕ) {s : ℤ × (Fin m → ℕ)} (hs : s ∈ gridS m q v) :
    pastenRowC m q z_tilde ϖ ρ_star ρ β s =
      ρ_star ^ (paramK m q - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ i ^ β i) *
        ∑ p ∈ fullBinomSet m q β,
          mcCenterHasseGridRow m q z₀ p s *
            (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
            (z_tilde - z₀) ^ p.1 *
            (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β i)) := by
  by_cases hle : ∀ i : Fin m, β i ≤ s.2 i
  · obtain ⟨hy_le, _, _, hn_le⟩ := gridS_bounds hm hq hv hs
    set K0 := paramK m q
    set ns := shiftedX m q s
    let f : Fin m → K := fun i => ρ i * ϖ i / ρ_star
    have hK_split :
        K0 - ∑ i : Fin m, β i = (K0 - ∑ i : Fin m, s.2 i) + ∑ i : Fin m, (s.2 i - β i) := by
      have hsum_sub : ∑ i : Fin m, (s.2 i - β i) + ∑ i : Fin m, β i = ∑ i : Fin m, s.2 i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      omega
    have hprefac :
        (∏ i : Fin m, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i : Fin m, s.2 i) *
            (∏ i : Fin m, ρ i ^ (s.2 i - β i)) =
          ρ_star ^ (K0 - ∑ i : Fin m, β i) * (∏ i : Fin m, ϖ i ^ β i) *
            (∏ i : Fin m, f i ^ (s.2 i - β i)) := by
      rw [hK_split, pow_add, ← Finset.prod_pow_eq_pow_sum]
      have hprod_f :
          (∏ i : Fin m, ρ_star ^ (s.2 i - β i)) *
              ((∏ i : Fin m, ϖ i ^ β i) * (∏ i : Fin m, f i ^ (s.2 i - β i))) =
            (∏ i : Fin m, ϖ i ^ s.2 i) * (∏ i : Fin m, ρ i ^ (s.2 i - β i)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [f]
        have hf_cancel : ρ_star ^ (s.2 i - β i) * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i) =
            (ρ i * ϖ i) ^ (s.2 i - β i) := by
          rw [← mul_pow, mul_div_cancel₀ _ hρ_star]
        have hϖ_split : ϖ i ^ β i * ϖ i ^ (s.2 i - β i) = ϖ i ^ s.2 i := by
          rw [← pow_add, Nat.add_sub_of_le (hle i)]
        calc
          ρ_star ^ (s.2 i - β i) * (ϖ i ^ β i * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i))
            = ϖ i ^ β i * (ρ_star ^ (s.2 i - β i) * (ρ i * ϖ i / ρ_star) ^ (s.2 i - β i)) := by ring
          _ = ϖ i ^ β i * (ρ i * ϖ i) ^ (s.2 i - β i) := by rw [hf_cancel]
          _ = (ϖ i ^ β i * ϖ i ^ (s.2 i - β i)) * ρ i ^ (s.2 i - β i) := by rw [mul_pow]; ring
          _ = ϖ i ^ s.2 i * ρ i ^ (s.2 i - β i) := by rw [hϖ_split]
      calc
        (∏ i, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))
          = ρ_star ^ (K0 - ∑ i, s.2 i) * ((∏ i, ϖ i ^ s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))) := by ring
        _ = ρ_star ^ (K0 - ∑ i, s.2 i) *
              ((∏ i, ρ_star ^ (s.2 i - β i)) * ((∏ i, ϖ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)))) := by
            rw [hprod_f]
        _ = ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ_star ^ (s.2 i - β i)) *
              (∏ i, ϖ i ^ β i) * (∏ i, f i ^ (s.2 i - β i)) := by ring
    have hz_exp :
        z_tilde ^ ns =
          ∑ r ∈ Finset.range (2 * K0 + 5),
            (Nat.choose ns r : K) * z₀ ^ (ns - r) * (z_tilde - z₀) ^ r := by
      have hz1 : z_tilde ^ ns = ((z_tilde - z₀) + z₀) ^ ns := by ring
      rw [hz1, add_pow]
      have hsub : Finset.range (ns + 1) ⊆ Finset.range (2 * K0 + 5) :=
        Finset.range_mono (by omega)
      symm
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun r _ => by ring
      · intro r _ hnot
        have hgt : ns < r := by
          simp only [Finset.mem_range, not_lt] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hgt]; simp
    let t_box : Fin m → Finset ℕ := fun i => (Finset.range (K0 + 1)).filter fun k => β i ≤ k
    have hy_exp :
        (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) * (∏ i : Fin m, f i ^ (s.2 i - β i)) =
          ∑ ν ∈ (multiIndicesLe m K0).filter (fun ν => ∀ i : Fin m, β i ≤ ν i),
            (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K)) *
              (∏ i : Fin m, (Nat.choose (ν i) (β i) : K)) *
              (∏ i : Fin m, (f i - 1) ^ (ν i - β i)) := by
      rw [← Finset.prod_mul_distrib]
      have hcoord :
          (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K) * f i ^ (s.2 i - β i)) =
            ∏ i : Fin m, ∑ k ∈ t_box i,
              (Nat.choose (s.2 i) k : K) * (Nat.choose k (β i) : K) * (f i - 1) ^ (k - β i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hyi : s.2 i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hy_le
        exact one_coord_binom_sum_mc (f i) hyi (hle i)
      rw [hcoord, prod_univ_sum_piFinset_mc]
      let Nu_filt := (multiIndicesLe m K0).filter fun ν => ∀ i : Fin m, β i ≤ ν i
      have hsub_nu : Nu_filt ⊆ Fintype.piFinset t_box := fun ν hν => by
        simp only [Nu_filt, Finset.mem_filter, mem_multiIndicesLe] at hν
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range]
        intro i
        have hi : ν i ≤ K0 :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hν.1
        exact ⟨by omega, hν.2 i⟩
      have htrim_nu :
          ∑ ν ∈ Fintype.piFinset t_box,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) =
            ∑ ν ∈ Nu_filt,
              (∏ i : Fin m, (Nat.choose (s.2 i) (ν i) : K) *
                (Nat.choose (ν i) (β i) : K) * (f i - 1) ^ (ν i - β i)) := by
        symm
        refine Finset.sum_subset hsub_nu fun ν hν hnot => ?_
        simp only [Fintype.mem_piFinset, t_box, Finset.mem_filter, Finset.mem_range] at hν
        have hnot_le : ¬ ∑ i : Fin m, ν i ≤ K0 := fun hsum =>
          hnot (Finset.mem_filter.mpr ⟨mem_multiIndicesLe.mpr hsum, fun i => (hν i).2⟩)
        have hex_gt : ∃ i : Fin m, s.2 i < ν i := by
          by_contra hall_le
          have hall_le' : ∀ i : Fin m, ν i ≤ s.2 i := fun i => by
            by_contra hgt; exact hall_le ⟨i, Nat.lt_of_not_le hgt⟩
          have : ∑ i : Fin m, ν i ≤ ∑ i : Fin m, s.2 i :=
            Finset.sum_le_sum fun i _ => hall_le' i
          omega
        obtain ⟨i₀, hi₀⟩ := hex_gt
        exact Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [htrim_nu]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hprod_sums :
        z_tilde ^ ns *
            ((∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) * (∏ i : Fin m, f i ^ (s.2 i - β i))) =
          ∑ p ∈ fullBinomSet m q β,
            mcCenterHasseGridRow m q z₀ p s *
              (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
              (z_tilde - z₀) ^ p.1 *
              (∏ i : Fin m, (f i - 1) ^ (p.2 i - β i)) := by
      rw [hz_exp, hy_exp]
      dsimp only [fullBinomSet, K0]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [mcCenterHasseGridRow, ns]; ring
    calc
      pastenRowC m q z_tilde ϖ ρ_star ρ β s
        = z_tilde ^ ns * (∏ i, (Nat.choose (s.2 i) (β i) : K)) *
            ((∏ i, ϖ i ^ s.2 i) * ρ_star ^ (K0 - ∑ i, s.2 i) * (∏ i, ρ i ^ (s.2 i - β i))) := by
          dsimp only [pastenRowC, K0, ns]; ring
      _ = ρ_star ^ (K0 - ∑ i, β i) * (∏ i, ϖ i ^ β i) *
            (z_tilde ^ ns * ((∏ i, (Nat.choose (s.2 i) (β i) : K)) * (∏ i, f i ^ (s.2 i - β i)))) := by
          rw [hprefac]; ring
      _ = _ := by rw [hprod_sums]
  · have hex : ∃ i₀ : Fin m, s.2 i₀ < β i₀ := by
      by_contra hAll; apply hle; intro i
      by_contra hNot; exact hAll ⟨i, Nat.lt_of_not_le hNot⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hlhs : pastenRowC m q z_tilde ϖ ρ_star ρ β s = 0 := by
      dsimp only [pastenRowC]
      have h0 : (∏ i : Fin m, (Nat.choose (s.2 i) (β i) : K)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hi₀])
      rw [h0]; ring
    have hrhs :
        ∑ p ∈ fullBinomSet m q β,
            mcCenterHasseGridRow m q z₀ p s *
              (∏ i : Fin m, (Nat.choose (p.2 i) (β i) : K)) *
              (z_tilde - z₀) ^ p.1 *
              (∏ i : Fin m, (ρ i * ϖ i / ρ_star - 1) ^ (p.2 i - β i)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [fullBinomSet, Finset.mem_product, Finset.mem_filter] at hp
      have hlt : s.2 i₀ < p.2 i₀ := lt_of_lt_of_le hi₀ (hp.2.2 i₀)
      have hA0 : mcCenterHasseGridRow m q z₀ p s = 0 := by
        dsimp only [mcCenterHasseGridRow]
        have h0 : (∏ i : Fin m, (Nat.choose (s.2 i) (p.2 i) : K)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Nat.choose_eq_zero_of_lt hlt])
        rw [h0]; ring
      rw [hA0]; ring
    rw [hlhs, hrhs, mul_zero]

/-- Row index type of the explicit `k`-center Hermite–Padé matrix: shared base rows `ιA` together
with `k` center-specialized auxiliary blocks `(Bset j)_{j : Fin k}`. -/
abbrev MultiCenterRow (ιA : Type*) {k m : ℕ} (Bset : Fin k → Finset (Fin m → ℕ)) : Type _ :=
  ιA ⊕ ((j : Fin k) × {β // β ∈ Bset j})

/-- Explicit square `(N₀ + ∑_j #(Bset j))` multi-center Hermite–Padé evaluation submatrix over `K`. -/
def multiCenterSubmatrix {K ιA : Type*} [Field K] {k m q : ℕ}
    (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (z_tilde : K) (ϖ : Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec) :
    Matrix (MultiCenterRow ιA Bset) (MultiCenterRow ιA Bset) K :=
  Matrix.of fun r c =>
    match r with
    | Sum.inl a => rowA a (colSel c).1
    | Sum.inr jb => pastenRowC m q z_tilde ϖ (ρ_star jb.1) (ρ jb.1) jb.2.1 (colSel c).1

/-- Lower-left elimination block `X` cancelling all `< paramD m q` Taylor jets at every center
`z j` (`j : Fin k`) simultaneously via the shared base rows `rowA`. -/
noncomputable def multiCenterReductionBlock {K ιA : Type*} [Field K] {k m : ℕ} (q : ℕ)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (z : Fin k → K) (z_tilde : K) (ϖ : Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K) :
    Matrix ((j : Fin k) × {β // β ∈ Bset j}) ιA K :=
  Matrix.of fun jb a =>
    -(ρ_star jb.1 ^ (paramK m q - ∑ i : Fin m, jb.2.1 i) *
        (∏ i : Fin m, ϖ i ^ jb.2.1 i) *
        ∑ p ∈ (AIndex m q).filter (fun p => ∀ i : Fin m, jb.2.1 i ≤ p.2 i),
          X_coeff jb.1 p a *
            (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
            (z_tilde - z jb.1) ^ p.1 *
            (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i)))

/-- Row-reduced multi-center square submatrix `(fromBlocks 1 0 X 1) * multiCenterSubmatrix`. -/
noncomputable def reducedMultiCenterSubmatrix {K ιA : Type*} [Field K] [Fintype ιA]
    {k m q : ℕ} (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (z : Fin k → K) (z_tilde : K) (ϖ : Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec) :
    Matrix (MultiCenterRow ιA Bset) (MultiCenterRow ιA Bset) K :=
  Matrix.fromBlocks 1 0
      (multiCenterReductionBlock q Bset z z_tilde ϖ ρ_star ρ X_coeff) 1 *
    multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel

/-- Unimodular block row-reduction preserves the determinant of `multiCenterSubmatrix`. -/
theorem det_reducedMultiCenterSubmatrix_eq {K ιA : Type*} [Field K] [Fintype ιA]
    {k m q : ℕ} (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (z : Fin k → K) (z_tilde : K) (ϖ : Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec) :
    (reducedMultiCenterSubmatrix v_vec Bset rowA z z_tilde ϖ ρ_star ρ X_coeff colSel).det =
      (multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det := by
  dsimp only [reducedMultiCenterSubmatrix]
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul, one_mul]

lemma reducedMultiCenterSubmatrix_inl {K ιA : Type*} [Field K] [Fintype ιA]
    {k m q : ℕ} (v_vec : Fin m → ℤ) (Bset : Fin k → Finset (Fin m → ℕ))
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (z : Fin k → K) (z_tilde : K) (ϖ : Fin m → K)
    (ρ_star : Fin k → K) (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec)
    (a : ιA) (c : MultiCenterRow ιA Bset) :
    reducedMultiCenterSubmatrix v_vec Bset rowA z z_tilde ϖ ρ_star ρ X_coeff colSel
        (Sum.inl a) c =
      rowA a (colSel c).1 := by
  dsimp only [reducedMultiCenterSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hRight :
      ∑ x : (j : Fin k) × {β // β ∈ Bset j},
          Matrix.fromBlocks (1 : Matrix ιA ιA K) 0
            (multiCenterReductionBlock q Bset z z_tilde ϖ ρ_star ρ X_coeff)
            (1 : Matrix ((j : Fin k) × {β // β ∈ Bset j}) ((j : Fin k) × {β // β ∈ Bset j}) K)
            (Sum.inl a) (Sum.inr x) *
          multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel (Sum.inr x) c = 0 :=
    Finset.sum_eq_zero fun _ _ => by simp
  rw [hRight, add_zero]
  simp [Matrix.one_apply, multiCenterSubmatrix]

/-- Exact multi-center `< paramD m q` cancellation: whenever `X_coeff` expresses every
`p ∈ minimalTaylorCone m q (Bset j)` in terms of `rowA` on `gridS m q v_vec`, row-reducing
`multiCenterSubmatrix` isolates `tailBinomSet m q jb.2.1` across all `k` centers simultaneously. -/
theorem reducedMultiCenterSubmatrix_inr {K ιA : Type*} [Field K] [Fintype ιA]
    {k m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (Bset : Fin k → Finset (Fin m → ℕ))
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (z : Fin k → K) (z_tilde : K) (ϖ : Fin m → K)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec)
    (jb : (j : Fin k) × {β // β ∈ Bset j}) (c : MultiCenterRow ιA Bset) :
    reducedMultiCenterSubmatrix v_vec Bset rowA z z_tilde ϖ ρ_star ρ X_coeff colSel
        (Sum.inr jb) c =
      ρ_star jb.1 ^ (paramK m q - ∑ i : Fin m, jb.2.1 i) *
        (∏ i : Fin m, ϖ i ^ jb.2.1 i) *
        ∑ p ∈ tailBinomSet m q jb.2.1,
          mcCenterHasseGridRow m q (z jb.1) p (colSel c).1 *
            (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
            (z_tilde - z jb.1) ^ p.1 *
            (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i)) := by
  dsimp only [reducedMultiCenterSubmatrix]
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  set s := (colSel c).1
  have hs : s ∈ gridS m q v_vec := (colSel c).2
  have hRight :
      ∑ x : (j : Fin k) × {β // β ∈ Bset j},
          Matrix.fromBlocks (1 : Matrix ιA ιA K) 0
            (multiCenterReductionBlock q Bset z z_tilde ϖ ρ_star ρ X_coeff)
            (1 : Matrix ((j : Fin k) × {β // β ∈ Bset j}) ((j : Fin k) × {β // β ∈ Bset j}) K)
            (Sum.inr jb) (Sum.inr x) *
          multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel (Sum.inr x) c =
        pastenRowC m q z_tilde ϖ (ρ_star jb.1) (ρ jb.1) jb.2.1 s := by
    simp [Matrix.one_apply, multiCenterSubmatrix, s]
  let term : (ℕ × (Fin m → ℕ)) → K := fun p =>
    mcCenterHasseGridRow m q (z jb.1) p s *
      (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
      (z_tilde - z jb.1) ^ p.1 *
      (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))
  let pre : K := ρ_star jb.1 ^ (paramK m q - ∑ i : Fin m, jb.2.1 i) * (∏ i : Fin m, ϖ i ^ jb.2.1 i)
  let Low := (AIndex m q).filter fun p => ∀ i : Fin m, jb.2.1 i ≤ p.2 i
  have hLeft :
      ∑ a : ιA,
          Matrix.fromBlocks (1 : Matrix ιA ιA K) 0
            (multiCenterReductionBlock q Bset z z_tilde ϖ ρ_star ρ X_coeff)
            (1 : Matrix ((j : Fin k) × {β // β ∈ Bset j}) ((j : Fin k) × {β // β ∈ Bset j}) K)
            (Sum.inr jb) (Sum.inl a) *
          multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel (Sum.inl a) c =
        -(pre * ∑ p ∈ Low, term p) := by
    simp only [Matrix.fromBlocks_apply₂₁, multiCenterReductionBlock, Matrix.of_apply,
      multiCenterSubmatrix]
    have hPull :
        (∑ a : ιA,
            -(pre * ∑ p ∈ Low,
                X_coeff jb.1 p a *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                  (z_tilde - z jb.1) ^ p.1 *
                  (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) *
              rowA a s) =
          -(pre * ∑ p ∈ Low,
              (∑ a : ιA, X_coeff jb.1 p a * rowA a s) *
                (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                (z_tilde - z jb.1) ^ p.1 *
                (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) := by
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib]
      congr 1
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun a _ => by ring
    change ∑ a : ιA,
        -(pre * ∑ p ∈ Low,
            X_coeff jb.1 p a *
              (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
              (z_tilde - z jb.1) ^ p.1 *
              (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) *
          rowA a s = -(pre * ∑ p ∈ Low, term p)
    rw [hPull]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpCone : p ∈ minimalTaylorCone m q (Bset jb.1) := by
      have hpF := Finset.mem_filter.mp hp
      exact mem_minimalTaylorCone_iff.mpr ⟨hpF.1, jb.2.1, jb.2.2, hpF.2⟩
    rw [hSpanGrid jb.1 p hpCone s hs]
  rw [hLeft, hRight, mcCenterAuxRow_eq_binomial_sum hm hq hv (z jb.1) z_tilde ϖ (hρ_star jb.1)
    (ρ jb.1) jb.2.1 hs]
  change -(pre * ∑ p ∈ Low, term p) + pre * ∑ p ∈ fullBinomSet m q jb.2.1, term p =
    pre * ∑ p ∈ tailBinomSet m q jb.2.1, term p
  have hpart : Low = fullBinomSet m q jb.2.1 \ tailBinomSet m q jb.2.1 := by
    ext p
    dsimp only [Low]
    rw [Finset.mem_filter, Finset.mem_sdiff,
      mem_AIndex_and_le_iff_mem_full_not_tail (by omega : 1 ≤ q) jb.2.1 p]
  have hsub_tail : tailBinomSet m q jb.2.1 ⊆ fullBinomSet m q jb.2.1 :=
    Finset.filter_subset _ _
  have hsum_split :
      ∑ p ∈ fullBinomSet m q jb.2.1, term p =
        (∑ p ∈ fullBinomSet m q jb.2.1 \ tailBinomSet m q jb.2.1, term p) +
          ∑ p ∈ tailBinomSet m q jb.2.1, term p :=
    (Finset.sum_sdiff hsub_tail).symm
  rw [hpart, hsum_split]
  ring

/-- Non-archimedean determinant bound for `multiCenterSubmatrix` outside `S_fin` (unreduced
integrality bound). -/
theorem multiCenter_finitePlace_det_le_outside
    {K ιA : Type*} [Field K] [NumberField K] [Fintype ιA]
    (v : NumberField.FinitePlace K) {k m q N₁ : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (Bset : Fin k → Finset (Fin m → ℕ)) (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (hv_rowA : ∀ (a : ιA) (s : ℤ × (Fin m → ℕ)), s ∈ gridS m q v_vec → v (rowA a s) ≤ 1)
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K)
    {ρ_star : Fin k → K} (hv_ρs : ∀ j : Fin k, v (ρ_star j) ≤ 1)
    {ρ : Fin k → Fin m → K} (hv_ρ : ∀ (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec) :
    v ((multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det) ≤
      (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) := by
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => push_cast; exact (hv_na _ _).trans (max_le ih (by simp))
  set Ψ_v : ℝ := ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)
  have hΨ_nn : 0 ≤ Ψ_v := (iSup_abv_pastenPsiTilde_pos v.val hm hq hv hz0 ϖ).le
  let B_row : MultiCenterRow ιA Bset → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr _ => Ψ_v
  have hProdEq : (∏ r : MultiCenterRow ιA Bset, B_row r) = Ψ_v ^ (k * N₁) := by
    rw [Fintype.prod_sum_type]
    dsimp only [B_row]
    have hCardAux : Fintype.card ((j : Fin k) × {β // β ∈ Bset j}) = k * N₁ := by
      simp [hB_card]
    simp [hCardAux]
  rw [← hProdEq]
  refine abv_det_le_prod_of_isNonarchimedean hv_na _
    (fun r => by cases r <;> simp [B_row, hΨ_nn]) fun r c => ?_
  cases r with
  | inl a =>
      exact hv_rowA a (colSel c).1 (colSel c).2
  | inr jb =>
      dsimp only [B_row, multiCenterSubmatrix, Matrix.of_apply, pastenRowC]
      have hψ_le : v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) ≤ Ψ_v :=
        Finite.le_ciSup_of_le (colSel c) le_rfl
      have hch_le : v (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) ≤ 1 := by
        have hcast :
            (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) =
              (((∏ i : Fin m, Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : ℕ)) : K) := by
          push_cast; rfl
        rw [hcast]; exact hv_nat _
      have hρs_le : v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) ≤ 1 := by
        rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρs jb.1)
      have hρ_le : v (∏ i : Fin m, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i)) ≤ 1 := by
        rw [map_prod]
        exact Finset.prod_le_one₀ (fun i _ => apply_nonneg v _) fun i _ => by
          rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hv_ρ jb.1 i)
      change v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c) *
        (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
        ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i) *
        (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))) ≤ Ψ_v
      rw [map_mul, map_mul, map_mul]
      calc
        v (pastenPsiTilde m q v_vec z_tilde ϖ (colSel c)) *
            v (∏ i, (Nat.choose ((colSel c).1.2 i) (jb.2.1 i) : K)) *
            v (ρ_star jb.1 ^ (paramK m q - ∑ i, (colSel c).1.2 i)) *
            v (∏ i, ρ jb.1 i ^ ((colSel c).1.2 i - jb.2.1 i))
          ≤ Ψ_v * 1 * 1 * 1 := by gcongr
        _ = Ψ_v := by ring

/-- Active non-archimedean contraction bound for `multiCenterSubmatrix` via
`reducedMultiCenterSubmatrix` across all `k` centers simultaneously. -/
theorem multiCenter_finitePlace_det_le_active
    {K ιA : Type*} [Field K] [NumberField K] [Fintype ιA]
    (v : NumberField.FinitePlace K) {k m q N₁ : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (hv_rowA : ∀ (a : ιA) (s : ℤ × (Fin m → ℕ)), s ∈ gridS m q v_vec → v (rowA a s) ≤ 1)
    (z : Fin k → K) (hv_z : ∀ j : Fin k, v (z j) ≤ 1)
    {z_tilde : K} (_hz0 : z_tilde ≠ 0) (hv_zt : v z_tilde = 1)
    (ϖ : Fin m → K) (hv_ϖ : ∀ i : Fin m, v (ϖ i) = 1)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    (hv_ρs : ∀ j : Fin k, v (ρ_star j) ≤ 1)
    (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s)
    (g_v : Fin k → ℝ) (hg_nn : ∀ j : Fin k, 0 ≤ g_v j)
    (hv_prox_z : ∀ j : Fin k, v (z_tilde - z j) ≤ Real.exp (-(q : ℝ) * g_v j))
    (hv_prox_f : ∀ (j : Fin k) (i : Fin m),
      v (ρ j i * ϖ i / ρ_star j - 1) ≤ Real.exp (-g_v j))
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec) :
    v ((multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det) ≤
      (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) *
        Real.exp
          (-((paramD m q : ℝ) * (N₁ : ℝ) *
              ∑ j : Fin k, avgValuationGain m q (Bset j) * g_v j)) := by
  rw [← det_reducedMultiCenterSubmatrix_eq v_vec Bset rowA z z_tilde ϖ ρ_star ρ X_coeff colSel]
  have hv_na : IsNonarchimedean v.val := fun x y => NumberField.FinitePlace.add_le v x y
  have hv_nat : ∀ n : ℕ, v (n : K) ≤ 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => push_cast; exact (hv_na _ _).trans (max_le ih (by simp))
  set D := paramD m q
  set Ψ_v : ℝ := ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)
  have hΨ_one : 1 ≤ Ψ_v := by
    let s0 : PastenCol m q v_vec := ⟨(0, 0), Finset.mem_union_left _ (zero_mem_gridV hm hq hv)⟩
    have hv_s0 : v (pastenPsiTilde m q v_vec z_tilde ϖ s0) = 1 := by
      dsimp only [pastenPsiTilde, s0]
      simp [hv_zt]
    exact hv_s0 ▸ Finite.le_ciSup_of_le s0 le_rfl
  let B_row : MultiCenterRow ιA Bset → ℝ := fun r =>
    match r with
    | Sum.inl _ => 1
    | Sum.inr jb =>
        Ψ_v * Real.exp (-g_v jb.1 * ((D - ∑ i : Fin m, jb.2.1 i : ℕ) : ℝ))
  have hDetLe :
      v ((reducedMultiCenterSubmatrix v_vec Bset rowA z z_tilde ϖ ρ_star ρ X_coeff colSel).det) ≤
        ∏ r : MultiCenterRow ιA Bset, B_row r := by
    refine abv_det_le_prod_of_isNonarchimedean hv_na _
      (fun r => by cases r with | inl _ => positivity | inr _ => dsimp only [B_row]; positivity)
      fun r c => ?_
    cases r with
    | inl a =>
        rw [reducedMultiCenterSubmatrix_inl]
        exact hv_rowA a (colSel c).1 (colSel c).2
    | inr jb =>
        rw [reducedMultiCenterSubmatrix_inr hm hq hv Bset rowA z z_tilde ϖ hρ_star ρ X_coeff
          hSpanGrid colSel jb c]
        dsimp only [B_row]
        set θ := Real.exp (-g_v jb.1)
        have hθ_pos : 0 < θ := Real.exp_pos _
        have hθ_le1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hg_nn jb.1])
        have hTailLe :
            v (∑ p ∈ tailBinomSet m q jb.2.1,
                mcCenterHasseGridRow m q (z jb.1) p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                  (z_tilde - z jb.1) ^ p.1 *
                  (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) ≤
              θ ^ (D - ∑ i : Fin m, jb.2.1 i) := by
          have hUltra : ∀ (S : Finset (ℕ × (Fin m → ℕ))),
              (∀ p ∈ S,
                v (mcCenterHasseGridRow m q (z jb.1) p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                  (z_tilde - z jb.1) ^ p.1 *
                  (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) ≤
                θ ^ (D - ∑ i : Fin m, jb.2.1 i)) →
              v (∑ p ∈ S,
                mcCenterHasseGridRow m q (z jb.1) p (colSel c).1 *
                  (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                  (z_tilde - z jb.1) ^ p.1 *
                  (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))) ≤
                θ ^ (D - ∑ i : Fin m, jb.2.1 i) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simpa using pow_nonneg hθ_pos.le _
            | @insert p S hnot ihS =>
                intro hS
                rw [Finset.sum_insert hnot]
                exact (hv_na _ _).trans
                  (max_le (hS p (Finset.mem_insert_self p S))
                    (ihS fun p' hp' => hS p' (Finset.mem_insert_of_mem hp')))
          refine hUltra (tailBinomSet m q jb.2.1) fun p hp => ?_
          simp only [tailBinomSet, fullBinomSet, Finset.mem_filter, Finset.mem_product] at hp
          have hJet1 : v (mcCenterHasseGridRow m q (z jb.1) p (colSel c).1) ≤ 1 := by
            dsimp only [mcCenterHasseGridRow]
            rw [map_mul, map_mul, map_pow]
            have hc1 : v ((Nat.choose (shiftedX m q (colSel c).1) p.1 : K)) ≤ 1 := hv_nat _
            have hz1 : v (z jb.1) ^ (shiftedX m q (colSel c).1 - p.1) ≤ 1 :=
              pow_le_one₀ (apply_nonneg v _) (hv_z jb.1)
            have hc2 : v (∏ i : Fin m, (Nat.choose ((colSel c).1.2 i) (p.2 i) : K)) ≤ 1 := by
              rw [map_prod]
              exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg v _) fun _ _ => hv_nat _
            calc
              v ((Nat.choose (shiftedX m q (colSel c).1) p.1 : K)) *
                  v (z jb.1) ^ (shiftedX m q (colSel c).1 - p.1) *
                  v (∏ i, (Nat.choose ((colSel c).1.2 i) (p.2 i) : K))
                ≤ 1 * 1 * 1 := by gcongr
              _ = 1 := by ring
          have hCh1 : v (∏ i : Fin m, (Nat.choose (p.2 i) (jb.2.1 i) : K)) ≤ 1 := by
            rw [map_prod]
            exact Finset.prod_le_one₀ (fun _ _ => apply_nonneg v _) fun _ _ => hv_nat _
          have hz_θ : v ((z_tilde - z jb.1) ^ p.1) ≤ θ ^ (q * p.1) := by
            rw [map_pow]
            have h1 : v (z_tilde - z jb.1) ≤ θ ^ q := by
              dsimp only [θ]
              rw [← Real.exp_nat_mul]
              have hEq : (q : ℝ) * (-g_v jb.1) = -(q : ℝ) * g_v jb.1 := by ring
              rw [hEq]
              exact hv_prox_z jb.1
            rw [pow_mul]
            exact pow_le_pow_left₀ (apply_nonneg v _) h1 p.1
          have hf_θ :
              v (∏ i : Fin m, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i)) ≤
                θ ^ (∑ i : Fin m, (p.2 i - jb.2.1 i)) := by
            rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun _ _ => apply_nonneg v _) fun i _ => ?_
            rw [map_pow]
            exact pow_le_pow_left₀ (apply_nonneg v _) (hv_prox_f jb.1 i) _
          have hexp_ge : D - ∑ i : Fin m, jb.2.1 i ≤ q * p.1 + ∑ i : Fin m, (p.2 i - jb.2.1 i) := by
            have hsum_sub :
                ∑ i : Fin m, (p.2 i - jb.2.1 i) + ∑ i : Fin m, jb.2.1 i = ∑ i : Fin m, p.2 i := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hp.1.2.2 i)
            have hwt_ge := hp.2
            dsimp only [D]
            omega
          rw [map_mul, map_mul, map_mul]
          calc
            v (mcCenterHasseGridRow m q (z jb.1) p (colSel c).1) *
                v (∏ i, (Nat.choose (p.2 i) (jb.2.1 i) : K)) *
                v ((z_tilde - z jb.1) ^ p.1) *
                v (∏ i, (ρ jb.1 i * ϖ i / ρ_star jb.1 - 1) ^ (p.2 i - jb.2.1 i))
              ≤ 1 * 1 * θ ^ (q * p.1) * θ ^ (∑ i, (p.2 i - jb.2.1 i)) := by gcongr
            _ = θ ^ (q * p.1 + ∑ i, (p.2 i - jb.2.1 i)) := by rw [one_mul, one_mul, ← pow_add]
            _ ≤ θ ^ (D - ∑ i, jb.2.1 i) := pow_le_pow_of_le_one hθ_pos.le hθ_le1 hexp_ge
        have hPre1 :
            v (ρ_star jb.1 ^ (paramK m q - ∑ i : Fin m, jb.2.1 i) *
                (∏ i : Fin m, ϖ i ^ jb.2.1 i)) ≤ 1 := by
          rw [map_mul, map_pow, map_prod]
          have h1 : v (ρ_star jb.1) ^ (paramK m q - ∑ i, jb.2.1 i) ≤ 1 :=
            pow_le_one₀ (apply_nonneg v _) (hv_ρs jb.1)
          have h2 : (∏ i : Fin m, v (ϖ i ^ jb.2.1 i)) = 1 :=
            Finset.prod_eq_one fun i _ => by rw [map_pow, hv_ϖ i, one_pow]
          rw [h2, mul_one]; exact h1
        have hExpPow :
            θ ^ (D - ∑ i : Fin m, jb.2.1 i) =
              Real.exp (-g_v jb.1 * ((D - ∑ i : Fin m, jb.2.1 i : ℕ) : ℝ)) := by
          dsimp only [θ]
          rw [← Real.exp_nat_mul]
          congr 1; ring
        rw [map_mul]
        calc
          v (ρ_star jb.1 ^ (paramK m q - ∑ i, jb.2.1 i) * (∏ i, ϖ i ^ jb.2.1 i)) *
              v (∑ p ∈ tailBinomSet m q jb.2.1, _)
            ≤ 1 * θ ^ (D - ∑ i, jb.2.1 i) := by gcongr
          _ = Real.exp (-g_v jb.1 * ((D - ∑ i, jb.2.1 i : ℕ) : ℝ)) := by rw [one_mul, hExpPow]
          _ ≤ Ψ_v * Real.exp (-g_v jb.1 * ((D - ∑ i, jb.2.1 i : ℕ) : ℝ)) :=
              le_mul_of_one_le_left (Real.exp_pos _).le hΨ_one
  refine hDetLe.trans (le_of_eq ?_)
  rw [Fintype.prod_sum_type]
  dsimp only [B_row]
  rw [Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
  have hCardAux : Fintype.card ((j : Fin k) × {β // β ∈ Bset j}) = k * N₁ := by
    simp [hB_card]
  have hΨProd : (∏ _jb : (j : Fin k) × {β // β ∈ Bset j}, Ψ_v) = Ψ_v ^ (k * N₁) := by
    simp [hCardAux]
  rw [hΨProd]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [Fintype.sum_sigma]
  have hSumEq :
      (∑ j : Fin k, ∑ β : {β // β ∈ Bset j},
          -g_v j * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) =
        -((D : ℝ) * (N₁ : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_v j) := by
    by_cases hN₁0 : N₁ = 0
    · subst hN₁0
      have hEmpty : ∀ j : Fin k, Bset j = ∅ := fun j =>
        Finset.card_eq_zero.mp (hB_card j)
      have hLhs0 :
          (∑ j : Fin k, ∑ β : {β // β ∈ Bset j},
              -g_v j * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        change (∑ β ∈ (Bset j).attach, -g_v j * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) = 0
        rw [hEmpty j, Finset.attach_empty, Finset.sum_empty]
      rw [hLhs0, Nat.cast_zero, mul_zero, zero_mul, neg_zero]
    · have hDr_ne : (D : ℝ) ≠ 0 := by
        have hDpos : 0 < D := by dsimp only [D, paramD]; exact Nat.mul_pos (by omega) (by omega)
        exact_mod_cast hDpos.ne'
      have hN₁_ne : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁0
      rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ β ∈ (Bset j).attach, -g_v j * ((D - ∑ i : Fin m, β.1 i : ℕ) : ℝ)) = _
      rw [Finset.sum_attach (Bset j) (fun β => -g_v j * ((D - ∑ i : Fin m, β i : ℕ) : ℝ)),
        ← Finset.mul_sum]
      have hCastDiff :
          (∑ β ∈ Bset j, ((D - ∑ i : Fin m, β i : ℕ) : ℝ)) =
            ∑ β ∈ Bset j, ((D : ℝ) - ∑ i : Fin m, (β i : ℝ)) := by
        refine Finset.sum_congr rfl fun β hβ => ?_
        have hlt := hB_lt j β hβ
        rw [Nat.cast_sub hlt.le, Nat.cast_sum]
      rw [hCastDiff]
      dsimp only [avgValuationGain]
      rw [hB_card j]
      have hDr_ne' : (paramD m q : ℝ) ≠ 0 := hDr_ne
      field_simp [hDr_ne', hN₁_ne]
      ring
  exact hSumEq

/-- **Global Product-Formula Adelic Determinant Balance for `multiCenterSubmatrix`**:
Over any number field `K`, if `Δ = (multiCenterSubmatrix ...).det ≠ 0` and at each infinite place
`w` we have `w Δ ≤ C_arch ^ w.mult * Ψ_w ^ (w.mult * (k * N₁)) * exp (- D * N₁ * w.mult * ∑_j α_j * g_arch_c j w)`
(`0 < C_arch`), while active finite places `v ∈ S_fin` satisfy the hypotheses of
`multiCenter_finitePlace_det_le_active` and inactive finite places `v ∉ S_fin` satisfy
`multiCenter_finitePlace_det_le_outside`, then the Number Field Product Formula forces
`∑ j : Fin k, avgValuationGain m q (Bset j) * G j ≤
  ((Module.finrank ℚ K : ℝ) * Real.log C_arch) / ((paramD m q : ℝ) * (N₁ : ℝ)) +
    ((k : ℝ) * Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)) / (paramD m q : ℝ)`. -/
theorem multiCenter_adelic_determinant_balance
    {K ιA : Type*} [Field K] [NumberField K] [Fintype ιA]
    {k m q N₁ : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {v_vec : Fin m → ℤ} (hv : ∀ i : Fin m, 2 * |v_vec i| ≤ (m : ℤ) * (q : ℤ))
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    (rowA : ιA → (ℤ × (Fin m → ℕ)) → K)
    (hv_rowA : ∀ (v : NumberField.FinitePlace K) (a : ιA) (s : ℤ × (Fin m → ℕ)),
      s ∈ gridS m q v_vec → v (rowA a s) ≤ 1)
    (z : Fin k → K)
    {z_tilde : K} (hz0 : z_tilde ≠ 0) (ϖ : Fin m → K)
    {ρ_star : Fin k → K} (hρ_star : ∀ j : Fin k, ρ_star j ≠ 0)
    (hv_ρs_all : ∀ (v : NumberField.FinitePlace K) (j : Fin k), v (ρ_star j) ≤ 1)
    (ρ : Fin k → Fin m → K)
    (X_coeff : Fin k → (ℕ × (Fin m → ℕ)) → ιA → K)
    (hSpanGrid : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∀ s ∈ gridS m q v_vec,
        ∑ a : ιA, X_coeff j p a * rowA a s = mcCenterHasseGridRow m q (z j) p s)
    (S_fin : Finset (NumberField.FinitePlace K))
    (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
    (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ)
    (hfc_nn : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v)
    (hv_outside : ∀ v : NumberField.FinitePlace K, v ∉ S_fin →
      ∀ (j : Fin k) (i : Fin m), v (ρ j i) ≤ 1)
    (hv_active : ∀ v ∈ S_fin,
      (∀ j : Fin k, v (z j) ≤ 1) ∧
      v z_tilde = 1 ∧
      (∀ i : Fin m, v (ϖ i) = 1) ∧
      (∀ j : Fin k, v (z_tilde - z j) ≤ Real.exp (-(q : ℝ) * g_fin_c j v)) ∧
      (∀ (j : Fin k) (i : Fin m),
        v (ρ j i * ϖ i / ρ_star j - 1) ≤ Real.exp (-g_fin_c j v)))
    {C_arch : ℝ} (hC_pos : 0 < C_arch)
    (colSel : MultiCenterRow ιA Bset → PastenCol m q v_vec)
    (hArchBound : ∀ w : NumberField.InfinitePlace K,
      w ((multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det) ≤
        C_arch *
          (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) *
          Real.exp
            (-((paramD m q : ℝ) * (N₁ : ℝ) *
                ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)))
    (hDetNe : (multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det ≠ 0) :
    let G : Fin k → ℝ := fun j =>
      (∑ v ∈ S_fin, g_fin_c j v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w
    (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤
      ((Module.finrank ℚ K : ℝ) * Real.log C_arch) / ((paramD m q : ℝ) * (N₁ : ℝ)) +
        ((k : ℝ) * Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)) / (paramD m q : ℝ) := by
  intro G
  set Δ := (multiCenterSubmatrix v_vec Bset rowA z_tilde ϖ ρ_star ρ colSel).det
  set D := paramD m q
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by dsimp only [D, paramD]; exact Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hN₁)
  have hψT_ne : pastenPsiTilde m q v_vec z_tilde ϖ ≠ 0 :=
    pastenPsiTilde_ne_zero hm hq hv hz0 ϖ
  -- 1. Finite-place product bound
  have hBaseSupp :
      (fun v : NumberField.FinitePlace K =>
        ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)).HasFiniteMulSupport := by
    obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hψT_ne
    have : Nonempty (PastenCol m q v_vec) := ⟨s₀⟩
    have hUnionFin :
        (⋃ (s : PastenCol m q v_vec) (hs : pastenPsiTilde m q v_vec z_tilde ϖ s ≠ 0),
          Function.mulSupport (fun v : NumberField.FinitePlace K =>
            v (pastenPsiTilde m q v_vec z_tilde ϖ s))).Finite :=
      Set.finite_iUnion fun s => Set.finite_iUnion fun hs =>
        NumberField.FinitePlace.hasFiniteMulSupport hs
    refine hUnionFin.subset fun v hv_m => ?_
    rw [Function.mem_mulSupport] at hv_m
    by_contra hv_not
    apply hv_m
    have hAllEq : ∀ (s : PastenCol m q v_vec),
        pastenPsiTilde m q v_vec z_tilde ϖ s ≠ 0 →
          v (pastenPsiTilde m q v_vec z_tilde ϖ s) = 1 := by
      intro s hs
      by_contra hne1
      exact hv_not (Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hne1⟩⟩)
    apply le_antisymm
    · refine ciSup_le fun s => ?_
      by_cases hs : pastenPsiTilde m q v_vec z_tilde ϖ s = 0
      · rw [hs, map_zero]; exact zero_le_one
      · rw [hAllEq s hs]
    · exact Finite.le_ciSup_of_le s₀ (hAllEq s₀ hs₀).ge
  have hΔ_supp : (fun v : NumberField.FinitePlace K => v Δ).HasFiniteMulSupport :=
    NumberField.FinitePlace.hasFiniteMulSupport hDetNe
  let F_supp : Finset (NumberField.FinitePlace K) :=
    S_fin ∪ hΔ_supp.toFinset ∪ hBaseSupp.toFinset
  have hFinProdLe :
      (∏ᶠ v : NumberField.FinitePlace K, v Δ) ≤
        (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) *
          Real.exp
            (-((D : ℝ) * (N₁ : ℝ) *
                ∑ v ∈ S_fin, ∑ j : Fin k, avgValuationGain m q (Bset j) * g_fin_c j v)) := by
    have hlhs_eq : (∏ᶠ v : NumberField.FinitePlace K, v Δ) = ∏ v ∈ F_supp, v Δ :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv_m => by
        change v ∈ F_supp
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (hΔ_supp.mem_toFinset.mpr hv_m))))
    have hrhs_pow :
        (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) =
          ∏ v ∈ F_supp,
            (⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) := by
      rw [finprod_pow hBaseSupp]
      refine finprod_eq_prod_of_mulSupport_subset _ fun v hv_m => ?_
      change v ∈ F_supp
      have hv_base : v ∈ Function.mulSupport (fun v : NumberField.FinitePlace K =>
          ⨆ s : PastenCol m q v_vec, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) := by
        rw [Function.mem_mulSupport] at hv_m ⊢
        intro h1; apply hv_m; rw [h1, one_pow]
      exact Finset.mem_union.mpr (Or.inr (hBaseSupp.mem_toFinset.mpr hv_base))
    rw [hlhs_eq, hrhs_pow]
    have hS_sub : S_fin ⊆ F_supp :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hExpProd :
        Real.exp
            (-((D : ℝ) * (N₁ : ℝ) *
                ∑ v ∈ S_fin, ∑ j : Fin k, avgValuationGain m q (Bset j) * g_fin_c j v)) =
          ∏ v ∈ F_supp,
            if v ∈ S_fin then
              Real.exp (-((D : ℝ) * (N₁ : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_fin_c j v))
            else 1 := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub,
        ← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [hExpProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ => apply_nonneg v _) fun v _ => ?_
    by_cases hvS : v ∈ S_fin
    · simp only [hvS, ↓reduceIte]
      rcases hv_active v hvS with ⟨hv_z, hv_zt, hv_ϖ, hv_pz, hv_pf⟩
      exact multiCenter_finitePlace_det_le_active v hm hq hv Bset hB_card hB_lt rowA (hv_rowA v)
        z hv_z hz0 hv_zt ϖ hv_ϖ hρ_star (hv_ρs_all v) ρ X_coeff hSpanGrid
        (fun j => g_fin_c j v) (fun j => hfc_nn j v hvS) hv_pz hv_pf colSel
    · simp only [hvS, ↓reduceIte, mul_one]
      exact multiCenter_finitePlace_det_le_outside v hm hq hv Bset hB_card rowA (hv_rowA v)
        hz0 ϖ (hv_ρs_all v) (hv_outside v hvS) colSel
  -- 2. Infinite-place product bound
  have hArchProdLe :
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult) ≤
        C_arch ^ (Module.finrank ℚ K) *
          (∏ w : NumberField.InfinitePlace K,
            (⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
          Real.exp
            (-((D : ℝ) * (N₁ : ℝ) *
                ∑ w : NumberField.InfinitePlace K,
                  (w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)) := by
    have hpt : ∀ w : NumberField.InfinitePlace K,
        w Δ ^ w.mult ≤
          C_arch ^ w.mult *
            ((⨆ s : PastenCol m q v_vec, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
            Real.exp
              (-((D : ℝ) * (N₁ : ℝ) *
                  ((w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w))) := by
      intro w
      have hpow := pow_le_pow_left₀ (apply_nonneg w Δ) (hArchBound w) w.mult
      refine hpow.trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (k * N₁) w.mult, pow_mul, ← Real.exp_nat_mul]
      congr 2; ring
    calc
      (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace K,
            (C_arch ^ w.mult *
              ((⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
              Real.exp (-((D : ℝ) * (N₁ : ℝ) *
                ((w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)))) :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => hpt w
      _ = C_arch ^ (Module.finrank ℚ K) *
            (∏ w : NumberField.InfinitePlace K,
              (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
            Real.exp (-((D : ℝ) * (N₁ : ℝ) *
              ∑ w : NumberField.InfinitePlace K,
                (w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            NumberField.InfinitePlace.sum_mult_eq, Finset.prod_pow, ← Real.exp_sum,
            Finset.sum_neg_distrib, ← Finset.mul_sum]
  -- 3. Combine via Product Formula NumberField.prod_abs_eq_one hDetNe
  have hPF : (∏ w : NumberField.InfinitePlace K, w Δ ^ w.mult) *
      (∏ᶠ v : NumberField.FinitePlace K, v Δ) = 1 :=
    NumberField.prod_abs_eq_one hDetNe
  have h1_le :
      (1 : ℝ) ≤
        C_arch ^ (Module.finrank ℚ K) *
          (Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ)) ^ (k * N₁) *
          Real.exp (-((D : ℝ) * (N₁ : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * G j)) := by
    have hArchRhsNn :
        0 ≤ C_arch ^ (Module.finrank ℚ K) *
          (∏ w : NumberField.InfinitePlace K,
            (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
          Real.exp (-((D : ℝ) * (N₁ : ℝ) *
            ∑ w : NumberField.InfinitePlace K,
              (w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)) :=
      mul_nonneg
        (mul_nonneg (pow_nonneg hC_pos.le _)
          (pow_nonneg (Finset.prod_nonneg fun w _ =>
            pow_nonneg (iSup_abv_pastenPsiTilde_pos w.val hm hq hv hz0 ϖ).le _) _))
        (Real.exp_pos _).le
    have hMul := mul_le_mul hArchProdLe hFinProdLe
      (finprod_nonneg fun v => apply_nonneg v _) hArchRhsNn
    rw [hPF] at hMul
    have hHEq :
        (∏ w : NumberField.InfinitePlace K,
            (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
          (∏ᶠ v : NumberField.FinitePlace K,
            ⨆ s, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁) =
        (Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ)) ^ (k * N₁) := by
      rw [← mul_pow, ← NumberField.mulHeight_eq hψT_ne,
        mulHeight_pastenPsiTilde_eq hm hq hv hz0 ϖ]
    have hGRew :
        (∑ w : NumberField.InfinitePlace K,
            (w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w) +
          (∑ v ∈ S_fin, ∑ j : Fin k, avgValuationGain m q (Bset j) * g_fin_c j v) =
        ∑ j : Fin k, avgValuationGain m q (Bset j) * G j := by
      dsimp only [G]
      simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (NumberField.InfinitePlace K))),
        Finset.sum_comm (s := S_fin)]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun w _ => by ring
    refine hMul.trans_eq ?_
    calc
      _ = C_arch ^ (Module.finrank ℚ K) *
            ((∏ w : NumberField.InfinitePlace K,
                (⨆ s, w (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ w.mult) ^ (k * N₁) *
              (∏ᶠ v : NumberField.FinitePlace K,
                ⨆ s, v (pastenPsiTilde m q v_vec z_tilde ϖ s)) ^ (k * N₁)) *
            (Real.exp (-((D : ℝ) * (N₁ : ℝ) *
                ∑ w : NumberField.InfinitePlace K,
                  (w.mult : ℝ) * ∑ j : Fin k, avgValuationGain m q (Bset j) * g_arch_c j w)) *
              Real.exp (-((D : ℝ) * (N₁ : ℝ) *
                ∑ v ∈ S_fin, ∑ j : Fin k, avgValuationGain m q (Bset j) * g_fin_c j v))) := by
          ring
      _ = _ := by
          rw [hHEq, ← Real.exp_add]
          congr 2
          rw [← hGRew]; ring
  -- 4. Take Real.log and divide by D * N₁
  have hH_pos : 0 < Height.mulHeight (pastenPsi m q v_vec z_tilde ϖ) :=
    Height.mulHeight_pos _
  have hLog := Real.log_nonneg h1_le
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hC_pos _).ne' (pow_pos hH_pos _).ne',
    Real.log_pow, Real.log_pow, Real.log_exp, ← Height.logHeight_eq_log_mulHeight] at hLog
  have hDN_pos : 0 < (D : ℝ) * (N₁ : ℝ) := mul_pos hD_pos hN₁_pos
  have hMain :
      (D : ℝ) * (N₁ : ℝ) * (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤
        (Module.finrank ℚ K : ℝ) * Real.log C_arch +
          ((k * N₁ : ℕ) : ℝ) * Height.logHeight (pastenPsi m q v_vec z_tilde ϖ) := by
    linarith
  have hDiv :
      (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤
        ((Module.finrank ℚ K : ℝ) * Real.log C_arch +
          ((k * N₁ : ℕ) : ℝ) * Height.logHeight (pastenPsi m q v_vec z_tilde ϖ)) /
        ((D : ℝ) * (N₁ : ℝ)) := by
    rw [le_div_iff₀ hDN_pos]
    linarith
  refine hDiv.trans_eq ?_
  rw [add_div]
  congr 1
  push_cast
  field_simp [hD_pos.ne', hN₁_pos.ne']

/-! ## Section 3: Unconditional Multi-Center Hermite–Padé Saddle-Point Obstructions -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg] at hquarter
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_right hquarter he1_pos.le
  rw [inv_mul_cancel₀ he1_pos.ne'] at hmul
  linarith

private lemma saddle_point_core_bound
    {c₀ W α_max : ℝ} {m : ℕ} (hc₀ : 0 < c₀) (hW : 16 ≤ W) (hm : 1 ≤ m)
    (hα_pos : 0 < α_max) (_hα_le1 : α_max ≤ 1) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
      (W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3))) / α_max := by
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  rw [le_div_iff₀ hα_pos]
  by_cases hcase : α_max * ((m : ℝ) + 1) ≤ 6 * Real.log W
  · have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hTermNn : 0 ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
      mul_nonneg hc₀.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
    have h1 : (1 / 6 : ℝ) * (W / Real.log W) * α_max ≤ W / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hm1_pos]
      have hMul : ((1 / 6 : ℝ) * (W / Real.log W) * α_max) * ((m : ℝ) + 1) =
          (W / Real.log W) * ((α_max * ((m : ℝ) + 1)) / 6) := by ring
      rw [hMul]
      have hFracLe : (α_max * ((m : ℝ) + 1)) / 6 ≤ Real.log W := by linarith
      calc
        (W / Real.log W) * ((α_max * ((m : ℝ) + 1)) / 6)
          ≤ (W / Real.log W) * Real.log W :=
            mul_le_mul_of_nonneg_left hFracLe (div_nonneg (by linarith) hlogW_pos.le)
        _ = W := div_mul_cancel₀ W hlogW_pos.ne'
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) * α_max
        ≤ (1 / 6 : ℝ) * (W / Real.log W) * α_max :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (by linarith) hlogW_pos.le))
            hα_pos.le
      _ ≤ W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) := by
          linarith
  · have hgt : 6 * Real.log W < α_max * ((m : ℝ) + 1) := lt_of_not_ge hcase
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hexp_gt : W ≤ Real.exp (α_max * (m : ℝ) / 3) := by
      rw [← Real.exp_log (by linarith : (0 : ℝ) < W)]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hlogW_ge1 : (1 : ℝ) ≤ Real.log W :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (le_trans exp_one_le_four (by linarith))
    have hDivLe : W / Real.log W ≤ W := div_le_self (by linarith) hlogW_ge1
    have hPos1 : 0 ≤ W / ((m : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
    calc
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) * α_max
        ≤ (c₀ / 4) * (W / Real.log W) * α_max :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (by linarith) hlogW_pos.le))
            hα_pos.le
      _ ≤ (c₀ / 4) * W * α_max :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDivLe (by positivity)) hα_pos.le
      _ = c₀ * ((α_max / 4) * W) := by ring
      _ ≤ c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_gt (by linarith)) hc₀.le
      _ ≤ W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3)) := by
          linarith

/-- **Unconditional Certified-Envelope Obstruction for the Multi-Center Hermite–Padé Family**:
For **every** `k ≥ 1`, `m ≥ 1`, `q ≥ 2`, `N₁ ≥ 1`, injective centers `z : Fin k → K`, per-center
shift families `Bset : Fin k → Finset (Fin m → ℕ)` (`#(Bset j) = N₁`, `∑ β_i < paramD m q`), and
shared base row family `rowA : ιA → Grid → K` spanning all multi-center Hasse–Schmidt Taylor-cone
jets along `emb : MCGrid k m q → Grid`, `multicenter_coprime_jet_dvd` forces the certified height
envelope `(W / (m + 1) + c₀ * (#ιA / N₁)) / α_max` to be at least
`min (1 / 6) (c₀ / 4) * (W / Real.log W)` for all `W ≥ 16` and `c₀ > 0`. -/
theorem multiCenter_certifiedUpperBound_obstruction {K : Type*} [Field K]
    {c₀ W : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {z : Fin k → K} (hz : Function.Injective z)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s) :
    ∃ j_max : Fin k,
      min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
        (W / ((m : ℝ) + 1) + c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ))) /
          avgValuationGain m q (Bset j_max) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, _⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  refine ⟨j_max, ?_⟩
  have hBne : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hα_pos, hα_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBne (hB_lt j_max)
  have hRowAdd :=
    multicenter_rowReduction_additive_row_budget hm hq hN₁ hz Bset hB_card hB_lt emb rowA hSpan
  have hSingleLe :
      (avgValuationGain m q (Bset j_max) / 4) *
          Real.exp (avgValuationGain m q (Bset j_max) * (m : ℝ) / 3) ≤
        (Fintype.card ιA : ℝ) / (N₁ : ℝ) := by
    refine le_trans ?_ hRowAdd
    exact Finset.single_le_sum
      (f := fun j : Fin k =>
        (avgValuationGain m q (Bset j) / 4) *
          Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3))
      (fun j _ => by
        have hNeJ : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
        have hPosJ := (avgValuationGain_bounds (by omega : 1 ≤ q) hNeJ (hB_lt j)).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
  refine (saddle_point_core_bound hc₀ hW hm hα_pos hα_le1).trans ?_
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSingleLe hc₀.le)) hα_pos.le

/-- **Unconditional Saddle-Point Obstruction for the Specified Multi-Center Hermite–Padé Family**:
Over any number field `K`, for injective `1`-separated centers `z : Fin k → K` (`1 ≤ k`) and any
base row family `rowA : ιA → Grid → K` spanning all multi-center Hasse–Schmidt Taylor-cone jets
along `emb : MCGrid k m q → Grid` (`1 ≤ m`, `2 ≤ q`, `#(Bset j) = N₁ ≥ 1`), **both** the adelic
gain partition inequality and the additive exponential row-budget inequality hold unconditionally
(via `separated_centers_adelic_gain_partition` and `multicenter_rowReduction_additive_row_budget`),
forcing `min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_tot` whenever
`(t + G_tot) / (m + 1) + c₀ * (#ιA / N₁) ≤ ∑ j, avgValuationGain m q (Bset j) * G j` and
`W ≤ t + G_tot` (`16 ≤ W`, `0 < c₀`). -/
theorem multiCenter_pade_family_saddle_point_obstruction
    {K : Type*} [Field K] [NumberField K]
    {c₀ W t : ℝ} (hc₀ : 0 < c₀) (hW : 16 ≤ W)
    {k m q N₁ : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hq : 2 ≤ q) (hN₁ : 1 ≤ N₁)
    {z : Fin k → K} (hz : Function.Injective z) (z_tilde : K)
    (Bset : Fin k → Finset (Fin m → ℕ))
    (hB_card : ∀ j : Fin k, (Bset j).card = N₁)
    (hB_lt : ∀ (j : Fin k) (β : Fin m → ℕ), β ∈ Bset j → ∑ i : Fin m, β i < paramD m q)
    {Grid ιA : Type*} [Fintype ιA]
    (emb : MCGrid k m q → Grid) (rowA : ιA → Grid → K)
    (hSpan : ∀ (j : Fin k) (p : ℕ × (Fin m → ℕ)),
      p ∈ minimalTaylorCone m q (Bset j) →
      ∃ c : ιA → K, ∀ s : MCGrid k m q,
        ∑ a : ιA, c a * rowA a (emb s) = mcJetRow k m q (z j) p s)
    (S_fin : Finset (NumberField.FinitePlace K))
    (g_fin : NumberField.FinitePlace K → ℝ)
    (g_arch : NumberField.InfinitePlace K → ℝ)
    (g_fin_c : Fin k → NumberField.FinitePlace K → ℝ)
    (g_arch_c : Fin k → NumberField.InfinitePlace K → ℝ)
    (hsep_fin : ∀ v ∈ S_fin, ∀ i j : Fin k, i ≠ j → 1 ≤ v (z i - z j))
    (hsep_arch : ∀ (w : NumberField.InfinitePlace K) (i j : Fin k), i ≠ j → 1 ≤ w (z i - z j))
    (hg_fin_nn : ∀ v ∈ S_fin, 0 ≤ g_fin v)
    (hg_arch_nn : ∀ w : NumberField.InfinitePlace K, 0 ≤ g_arch w)
    (hfc_nn : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → 0 ≤ g_fin_c j v)
    (hfc_le : ∀ (j : Fin k) (v : NumberField.FinitePlace K), v ∈ S_fin → g_fin_c j v ≤ g_fin v)
    (hfc_supp : ∀ (j : Fin k) (v : NumberField.FinitePlace K),
      v ∈ S_fin → 0 < g_fin_c j v → v (z_tilde - z j) < 1)
    (hac_nn : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), 0 ≤ g_arch_c j w)
    (hac_le : ∀ (j : Fin k) (w : NumberField.InfinitePlace K), g_arch_c j w ≤ g_arch w)
    (hac_supp : ∀ (j : Fin k) (w : NumberField.InfinitePlace K),
      0 < g_arch_c j w → w (z_tilde - z j) < 1 / 2)
    (hW_tot : W ≤ t + ((∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w))
    (hContra :
      (t + ((∑ v ∈ S_fin, g_fin v) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w)) / ((m : ℝ) + 1) +
        c₀ * ((Fintype.card ιA : ℝ) / (N₁ : ℝ)) ≤
      ∑ j : Fin k,
        avgValuationGain m q (Bset j) *
          ((∑ v ∈ S_fin, g_fin_c j v) +
            ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w)) :
    min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤
      (∑ v ∈ S_fin, g_fin v) +
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w := by
  set G : Fin k → ℝ := fun j =>
    (∑ v ∈ S_fin, g_fin_c j v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch_c j w
  set G_tot : ℝ :=
    (∑ v ∈ S_fin, g_fin v) +
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g_arch w
  -- 1. Proved gain partition inequality
  obtain ⟨hG_nn, hG_sum⟩ :=
    separated_centers_adelic_gain_partition z z_tilde S_fin g_fin g_arch g_fin_c g_arch_c
      hsep_fin hsep_arch hg_fin_nn hg_arch_nn hfc_nn hfc_le hfc_supp hac_nn hac_le hac_supp
  -- 2. Proved additive CRT Hasse-Schmidt row-budget inequality
  have hRowAdd :=
    multicenter_rowReduction_additive_row_budget hm hq hN₁ hz Bset hB_card hB_lt emb rowA hSpan
  -- 3. Maximize α_j across Fin k and apply saddle_point_core_bound
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ
    (fun j => avgValuationGain m q (Bset j)) hne
  set α_max := avgValuationGain m q (Bset j_max)
  have hBneMax : (Bset j_max).Nonempty := Finset.card_pos.mp (by rw [hB_card j_max]; omega)
  obtain ⟨hαm_pos, hαm_le1⟩ := avgValuationGain_bounds (by omega : 1 ≤ q) hBneMax (hB_lt j_max)
  have hGainLe : (∑ j : Fin k, avgValuationGain m q (Bset j) * G j) ≤ α_max * G_tot := by
    calc
      ∑ j : Fin k, avgValuationGain m q (Bset j) * G j
        ≤ ∑ j : Fin k, α_max * G j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hj_max j hj) (hG_nn j)
      _ = α_max * ∑ j : Fin k, G j := (Finset.mul_sum _ _ _).symm
      _ ≤ α_max * G_tot := mul_le_mul_of_nonneg_left hG_sum hαm_pos.le
  have hSingleRow :
      (α_max / 4) * Real.exp (α_max * (m : ℝ) / 3) ≤ (Fintype.card ιA : ℝ) / (N₁ : ℝ) := by
    refine le_trans ?_ hRowAdd
    exact Finset.single_le_sum
      (f := fun j : Fin k =>
        (avgValuationGain m q (Bset j) / 4) *
          Real.exp (avgValuationGain m q (Bset j) * (m : ℝ) / 3))
      (fun j _ => by
        have hNeJ : (Bset j).Nonempty := Finset.card_pos.mp (by rw [hB_card j]; omega)
        have hPosJ := (avgValuationGain_bounds (by omega : 1 ≤ q) hNeJ (hB_lt j)).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le)
      (Finset.mem_univ j_max)
  have hEnvLeGtot :
      (W / ((m : ℝ) + 1) + c₀ * ((α_max / 4) * Real.exp (α_max * (m : ℝ) / 3))) / α_max ≤
        G_tot := by
    rw [div_le_iff₀ hαm_pos, mul_comm G_tot α_max]
    have hWdiv : W / ((m : ℝ) + 1) ≤ (t + G_tot) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right hW_tot (by positivity)
    have hCostLe := mul_le_mul_of_nonneg_left hSingleRow hc₀.le
    linarith [hContra, hGainLe]
  exact (saddle_point_core_bound hc₀ hW hm hαm_pos hαm_le1).trans hEnvLeGtot

end TruthMines.MultiCenterPadeDeterminantBarriers
