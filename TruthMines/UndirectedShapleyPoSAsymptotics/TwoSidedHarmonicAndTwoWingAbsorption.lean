/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.UndirectedShapleyPoSAsymptotics.SharedPaySteinerAbsorptionAndSpineFree

/-!
# Static Two-Sided Harmonic Tour Neighborhoods and Simultaneous Two-Wing Shared-Pay Steiner-Branch Absorption

Establishes the two-sided harmonic neighborhood overlap-to-containment geometry and simultaneous
left-plus-right internal Steiner-branch shared-pay absorption for general undirected multicast
Shapley network design games:

1. **Static Left & Two-Sided Harmonic Tour Neighborhoods
   (`leftHarmonicStart`, `leftHarmonicStart_trichotomy`,
   `rightHarmonicInterval_overlap_imp_twoSided_subset`,
   `small_twoSidedWings_rightHarmonicInterval_card_le_25`)**:
   Complements `rightHarmonicEnd` with the minimal valid left endpoint
   `leftHarmonicStart Ref cls α j ≤ j`, proves the left-boundary Case-1 / Case-2 saturation
   trichotomy whenever `0 < leftHarmonicStart Ref cls α j`, and proves the general-graph static
   core of Freeman–Haney–Panigrahi (2016, Lemma 12): whenever `j₁ ≤ j₂ ≤ rightHarmonicEnd m Ref cls α j₁`
   (`j₁ ≤ m`),
   `leftHarmonicStart Ref cls α j₂ ≤ j₁ ≤ j₂ ≤ rightHarmonicEnd m Ref cls α j₁ ≤ rightHarmonicEnd m Ref cls α j₂`,
   so the entire right ball `[j₁, rightHarmonicEnd α j₁]` of `j₁` is contained inside the
   two-sided ball `[leftHarmonicStart α j₂, rightHarmonicEnd α j₂]` of `j₂` (and whenever the
   combined wing span `(j - leftHarmonicStart α j) + (rightHarmonicEnd α j - j) < 25`, the right
   ball contains at most `25` indices outright).

2. **Simultaneous Two-Wing (`Left + Right`) Internal Steiner-Branch Shared-Pay Absorption
   (`twoWingSteinerAbsorbProfile`, `eoptConfined_twoWingSteinerAbsorbProfile`,
   `twoWingSteinerAbsorb_edgeLoad_eq_zero`,
   `rosenthalPotential_twoWingSteinerSharedPayAbsorb_sub_le`,
   `scheduled_twoWing_steinerBranch_sharedPay_abandon_or_absorb`)**:
   Simultaneously reroutes `K_L` left-wing internal Steiner-branch visitor groups `D_L` (walking
   forward along `Q_step (j₀ - 1 - h)` to `j₀`) and `K_R` right-wing internal Steiner-branch
   visitor groups `D_R` (walking backward along `(Q_step (j₀ + h)).reverse` to `j₀`) onto
   `(W_pre, W_mid, P_suf)` inside `supp(σ_fr) ∪ E_base` on any tour of length `m` (including
   tripled tours `m = 3 * n` where every middle-copy terminal `j₀ ∈ [n, 2 * n)` has a full tour
   copy on both sides). Whenever `25 ≤ K_L + K_R < n`—even if either wing individually has fewer
   than `25` terminals—freezing `a (j₀ % n)` guarantees either solo abandonment of `W_mid` back to
   load `0` inside `E_base` or simultaneous two-wing absorption emptying every absorbed Steiner
   super-edge on **both** wings to load `0` with strict potential drop
   `Φ(τ_abs) - Φ(σ_act) < -(3 / 8) · (M_L + M_R) · walkEdgeCost W_mid`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph Classical

namespace ShapleyNetworkGame

/-! ## 1. Static Left & Two-Sided Harmonic Tour Neighborhoods -/

section StaticTwoSidedHarmonicNeighborhoods

/-- Minimal left endpoint `l ∈ [0, j]` of a valid class-`α` harmonic range ending at `j`. -/
noncomputable def leftHarmonicStart
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) : ℕ :=
  ((Icc 0 j).filter fun l ↦ IsValidHarmonicRange Ref cls α l j).min'
    ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le j, le_rfl⟩,
      isValidHarmonicRange_self Ref cls α j⟩⟩

/-- The static two-sided harmonic index ball `[leftHarmonicStart α j, rightHarmonicEnd m α j]`. -/
noncomputable def twoSidedHarmonicIndexBall
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) : Finset ℕ :=
  Icc (leftHarmonicStart Ref cls α j) (rightHarmonicEnd m Ref cls α j)

lemma leftHarmonicStart_le_and_valid
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α j : ℕ) :
    leftHarmonicStart Ref cls α j ≤ j ∧
      IsValidHarmonicRange Ref cls α (leftHarmonicStart Ref cls α j) j := by
  let S := (Icc 0 j).filter fun l ↦ IsValidHarmonicRange Ref cls α l j
  have hne : S.Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le j, le_rfl⟩,
      isValidHarmonicRange_self Ref cls α j⟩⟩
  have hmem : S.min' hne ∈ S := min'_mem S hne
  rcases mem_filter.mp hmem with ⟨hicc, hval⟩
  exact ⟨(mem_Icc.mp hicc).2, hval⟩

lemma leftHarmonicStart_le_of_valid
    (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {l j : ℕ}
    (hval : IsValidHarmonicRange Ref cls α l j) :
    leftHarmonicStart Ref cls α j ≤ l := by
  let S := (Icc 0 j).filter fun x ↦ IsValidHarmonicRange Ref cls α x j
  have hne : S.Nonempty :=
    ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le j, le_rfl⟩,
      isValidHarmonicRange_self Ref cls α j⟩⟩
  have hmem : l ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le l, hval.1⟩, hval⟩
  exact min'_le S l hmem

/-- **Left Harmonic Boundary Trichotomy**:
Whenever `0 < leftHarmonicStart Ref cls α j` (`α ≥ 2`), the immediately preceding connector
`s := leftHarmonicStart Ref cls α j - 1` belongs to `Ref`, and **either**
- Case 1 (Heavy Left Boundary): `α ≤ cls s + 1`, **or**
- Case 2 (Left Harmonic Saturation):
  `(256 : ℝ) ^ α / 64 ≤ ∑ β ∈ range (α - 1), 256^(β + 1) * H²_{n_{[l, j), β}}`. -/
theorem leftHarmonicStart_trichotomy
    (Ref : Finset ℕ) (cls : ℕ → ℕ) {α j : ℕ}
    (hα : 2 ≤ α) (hpos : 0 < leftHarmonicStart Ref cls α j) :
    let l := leftHarmonicStart Ref cls α j
    (l - 1) ∈ Ref ∧
      (α ≤ cls (l - 1) + 1 ∨
        (256 : ℝ) ^ α / 64 ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico l j) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
  set l := leftHarmonicStart Ref cls α j
  obtain ⟨hlj, hval⟩ := leftHarmonicStart_le_and_valid Ref cls α j
  have hl1_lt : l - 1 < l := by omega
  have hnot_val : ¬ IsValidHarmonicRange Ref cls α (l - 1) j := by
    intro hv
    have hle := leftHarmonicStart_le_of_valid Ref cls α hv
    change l ≤ l - 1 at hle
    omega
  have hico_eq : Ico (l - 1) j = insert (l - 1) (Ico l j) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have hmem_ref : (l - 1) ∈ Ref := by
    by_contra hnot_ref
    have hinter_eq : (Ico (l - 1) j) ∩ Ref = (Ico l j) ∩ Ref := by
      ext x
      simp only [hico_eq, mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, href⟩
        · exact False.elim (hnot_ref href)
        · exact ⟨hx, href⟩
      · rintro ⟨hx, href⟩
        exact ⟨Or.inr hx, href⟩
    apply hnot_val
    refine ⟨by omega, ?_, ?_⟩
    · rw [hinter_eq]; exact hval.2.1
    · rw [hinter_eq]; exact hval.2.2
  refine ⟨hmem_ref, ?_⟩
  by_cases hheavy : α ≤ cls (l - 1) + 1
  · exact Or.inl hheavy
  · refine Or.inr ?_
    have hcls_lt : cls (l - 1) + 2 ≤ α := by omega
    have hcls_all : ∀ s ∈ (Ico (l - 1) j) ∩ Ref, cls s + 2 ≤ α := by
      intro s hs
      rcases mem_inter.mp hs with ⟨hico, href⟩
      rw [hico_eq, mem_insert] at hico
      rcases hico with rfl | hico'
      · exact hcls_lt
      · exact hval.2.1 s (mem_inter.mpr ⟨hico', href⟩)
    have hbud_gt : (256 : ℝ) ^ α / 16 < harmonicIntervalBudget Ref cls α ((Ico (l - 1) j) ∩ Ref) := by
      by_contra hle
      push Not at hle
      exact hnot_val ⟨by omega, hcls_all, hle⟩
    let β₀ := cls (l - 1)
    have hβ₀_mem : β₀ ∈ range (α - 1) := mem_range.mpr (by omega)
    have hnot_in_ico : (l - 1) ∉ (Ico l j) ∩ Ref := by
      intro hm
      have hlt := (mem_Ico.mp (mem_inter.mp hm).1).1
      omega
    have hinter_ins : (Ico (l - 1) j) ∩ Ref = insert (l - 1) ((Ico l j) ∩ Ref) := by
      ext x
      simp only [hico_eq, mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hx, href⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, href⟩
      · rintro (rfl | ⟨hx, href⟩)
        · exact ⟨Or.inl rfl, hmem_ref⟩
        · exact ⟨Or.inr hx, href⟩
    have hbud_step :
        harmonicIntervalBudget Ref cls α ((Ico (l - 1) j) ∩ Ref) ≤
          harmonicIntervalBudget Ref cls α ((Ico l j) ∩ Ref) + 3 * (256 : ℝ) ^ (β₀ + 1) := by
      unfold harmonicIntervalBudget
      rw [hinter_ins]
      have hterm_diff :
          (∑ β ∈ range (α - 1),
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum (((insert (l - 1) ((Ico l j) ∩ Ref)).filter
                  fun s ↦ cls s = β).card)) ^ 2) ≤
            (∑ β ∈ range (α - 1),
              (256 : ℝ) ^ (β + 1) *
                (harmonicSum ((((Ico l j) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) +
              (3 / 2 : ℝ) * (256 : ℝ) ^ (β₀ + 1) := by
        have hadd_ind :
            (3 / 2 : ℝ) * (256 : ℝ) ^ (β₀ + 1) =
              ∑ β ∈ range (α - 1),
                if β = β₀ then (3 / 2 : ℝ) * (256 : ℝ) ^ (β + 1) else 0 := by
          rw [sum_ite_eq' (range (α - 1)) β₀]
          simp [hβ₀_mem]
        rw [hadd_ind, ← sum_add_distrib]
        refine sum_le_sum fun β _ ↦ ?_
        rw [filter_insert]
        by_cases hβ : cls (l - 1) = β
        · have hβ' : β = β₀ := hβ.symm
          simp only [hβ, ↓reduceIte, hβ']
          have hnot_f : (l - 1) ∉ ((Ico l j) ∩ Ref).filter (fun s ↦ cls s = β₀) :=
            fun hf ↦ hnot_in_ico (mem_of_mem_filter _ hf)
          rw [card_insert_of_notMem hnot_f]
          have hsq := harmonicSum_sq_succ_sub_le
            ((((Ico l j) ∩ Ref).filter fun s ↦ cls s = β₀).card)
          have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ (β₀ + 1) := by positivity
          nlinarith
        · have hβ' : β ≠ β₀ := fun heq ↦ hβ heq.symm
          simp only [hβ, hβ', ↓reduceIte, add_zero]
          exact le_rfl
      linarith
    have hβ₀_pow : (256 : ℝ) ^ (β₀ + 1) ≤ (256 : ℝ) ^ (α - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hα_pow : (256 : ℝ) ^ α = 256 * (256 : ℝ) ^ (α - 1) := by
      have h1 : α = (α - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      ring
    have h3_le : 3 * (256 : ℝ) ^ (β₀ + 1) ≤ (3 / 256 : ℝ) * (256 : ℝ) ^ α := by
      rw [hα_pow]; linarith
    have hbud_ge : (13 / 256 : ℝ) * (256 : ℝ) ^ α ≤ harmonicIntervalBudget Ref cls α ((Ico l j) ∩ Ref) := by
      linarith
    unfold harmonicIntervalBudget at hbud_ge
    have hpow_nn : (0 : ℝ) ≤ (256 : ℝ) ^ α := by positivity
    linarith

/-- **Overlap-to-Containment Theorem for Two-Sided Harmonic Balls (Static Core of FHP Lemma 12)**:
Whenever `j₁ ≤ j₂ ≤ rightHarmonicEnd m Ref cls α j₁` (`j₁ ≤ m`),
`leftHarmonicStart Ref cls α j₂ ≤ j₁` AND
`rightHarmonicEnd m Ref cls α j₁ ≤ rightHarmonicEnd m Ref cls α j₂`.
In particular, the entire right harmonic index interval `Icc j₁ (rightHarmonicEnd m Ref cls α j₁)`
of `j₁` is contained inside `twoSidedHarmonicIndexBall m Ref cls α j₂`! -/
theorem rightHarmonicInterval_overlap_imp_twoSided_subset
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j₁ j₂ : ℕ}
    (hj₁m : j₁ ≤ m) (hj₁₂ : j₁ ≤ j₂)
    (hover : j₂ ≤ rightHarmonicEnd m Ref cls α j₁) :
    leftHarmonicStart Ref cls α j₂ ≤ j₁ ∧
      rightHarmonicEnd m Ref cls α j₁ ≤ rightHarmonicEnd m Ref cls α j₂ ∧
      Icc j₁ (rightHarmonicEnd m Ref cls α j₁) ⊆ twoSidedHarmonicIndexBall m Ref cls α j₂ := by
  set r₁ := rightHarmonicEnd m Ref cls α j₁
  obtain ⟨_, hr₁m, hval₁⟩ := rightHarmonicEnd_mem_and_valid m Ref cls α hj₁m
  have hj₂m : j₂ ≤ m := le_trans hover hr₁m
  have hval_left : IsValidHarmonicRange Ref cls α j₁ j₂ :=
    isValidHarmonicRange_sub Ref cls α le_rfl hj₁₂ hover hval₁
  have hval_right : IsValidHarmonicRange Ref cls α j₂ r₁ :=
    isValidHarmonicRange_sub Ref cls α hj₁₂ hover le_rfl hval₁
  have hl_le : leftHarmonicStart Ref cls α j₂ ≤ j₁ :=
    leftHarmonicStart_le_of_valid Ref cls α hval_left
  have hr_le : r₁ ≤ rightHarmonicEnd m Ref cls α j₂ :=
    le_rightHarmonicEnd_of_valid m Ref cls α hj₂m hr₁m hval_right
  refine ⟨hl_le, hr_le, ?_⟩
  intro x hx
  rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
  exact mem_Icc.mpr ⟨le_trans hl_le hx1, le_trans hx2 hr_le⟩

/-- Whenever the combined left-plus-right wing span
`(j - leftHarmonicStart Ref cls α j) + (rightHarmonicEnd m Ref cls α j - j)` is strictly less
than `25` (`j ≤ m`), the right harmonic index interval `Icc j (rightHarmonicEnd m Ref cls α j)`
contains at most `25` indices outright (bounding distinct witnesses in `[j, r(j)]` by `25`
without needing any absorption step). -/
lemma small_twoSidedWings_rightHarmonicInterval_card_le_25
    (m : ℕ) (Ref : Finset ℕ) (cls : ℕ → ℕ) (α : ℕ) {j : ℕ}
    (hjm : j ≤ m)
    (hsmall :
      (j - leftHarmonicStart Ref cls α j) + (rightHarmonicEnd m Ref cls α j - j) < 25) :
    (Icc j (rightHarmonicEnd m Ref cls α j)).card ≤ 25 := by
  have hj_le_r : j ≤ rightHarmonicEnd m Ref cls α j :=
    (rightHarmonicEnd_mem_and_valid m Ref cls α hjm).1
  rw [Nat.card_Icc]
  omega

end StaticTwoSidedHarmonicNeighborhoods

/-! ## 2. Simultaneous Two-Wing (`Left + Right`) Internal Steiner-Branch Shared-Pay Absorption -/

section TwoWingSharedPaySteinerAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Combined anchor player sequence for simultaneous two-wing absorption:
indices `t < K_L` address left-wing anchors `q_L t`, and indices `K_L ≤ t < K_L + K_R` address
right-wing anchors `q_R (t - K_L)`. -/
def twoWingAnchor (q_L q_R : ℕ → Player) (K_L t : ℕ) : Player :=
  if t < K_L then q_L t else q_R (t - K_L)

private def castBothWalk_tw {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (W : G.graph.Walk x₁ y₁) : G.graph.Walk x₂ y₂ :=
  hx ▸ hy ▸ W

private lemma castBothWalk_edges_tw {x₁ x₂ y₁ y₂ : V} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (W : G.graph.Walk x₁ y₁) :
    (G.castBothWalk_tw hx hy W).edges = W.edges := by
  subst hx; subst hy; rfl

/-- Connector walk from `G.src (twoWingAnchor q_L q_R K_L t)` to `G.src i`, traversing
`backChainWalk Q_L (t + 1)` on the left wing (`t < K_L`) and `backChainWalk Q_R (t - K_L + 1)` on
the right wing (`K_L ≤ t`). -/
def twoWingBackWalk
    {i : Player} {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (t : ℕ) :
    G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (G.src i) :=
  if ht : t < K_L then
    G.castBothWalk_tw
      (by
        change G.src (q_L t) = G.src (twoWingAnchor q_L q_R K_L t)
        unfold twoWingAnchor; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)])
      rfl
      (backChainWalk Q_L (t + 1))
  else
    G.castBothWalk_tw
      (by
        change G.src (q_R (t - K_L)) = G.src (twoWingAnchor q_L q_R K_L t)
        unfold twoWingAnchor; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht h)])
      rfl
      (backChainWalk Q_R (t - K_L + 1))

lemma mem_edges_twoWingBackWalk
    {i : Player} {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (t : ℕ) {e : Sym2 V}
    (he : e ∈ (G.twoWingBackWalk K_L Q_L Q_R t).edges) :
    (t < K_L ∧ ∃ h ≤ t, e ∈ (Q_L h).edges) ∨
      (K_L ≤ t ∧ ∃ h ≤ t - K_L, e ∈ (Q_R h).edges) := by
  unfold twoWingBackWalk at he
  by_cases ht : t < K_L
  · rw [dite_eq_left_of_eq_true (eq_true ht)] at he; erw [G.castBothWalk_edges_tw] at he
    obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_L (t + 1) he
    exact Or.inl ⟨ht, h, Nat.lt_succ_iff.mp hlt, hm⟩
  · rw [dite_eq_right_of_eq_false (eq_false ht)] at he; erw [G.castBothWalk_edges_tw] at he
    obtain ⟨h, hlt, hm⟩ := mem_edges_backChainWalk Q_R (t - K_L + 1) he
    exact Or.inr ⟨Nat.le_of_not_lt ht, h, Nat.lt_succ_iff.mp hlt, hm⟩

/-- Loop-erased strategy for `p ∈ D t` (`t < K_L + K_R`) in simultaneous two-wing internal
Steiner-branch absorption. -/
def twoWingSteinerAbsorbPath
    {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (P_in_p : G.graph.Walk (G.src p) (w_br t)) :
    G.graph.Path (G.src p) (G.dst p) :=
  ((P_in_p.append (P_br_pre t).reverse).append
    ((G.twoWingBackWalk K_L Q_L Q_R t).append
      (W_pre.append (W_mid.append (G.castDstWalk hpdst.symm P_suf))))).toPath

lemma mem_pathEdgeFinset_twoWingSteinerAbsorbPath
    {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    {q_L q_R : ℕ → Player} (K_L : ℕ)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (t : ℕ) {p : Player}
    (hpdst : G.dst p = G.dst i)
    (P_in_p : G.graph.Walk (G.src p) (w_br t))
    {e : Sym2 V}
    (he : e ∈ G.pathEdgeFinset
      (G.twoWingSteinerAbsorbPath W_pre W_mid P_suf K_L Q_L Q_R w_br P_br_pre t hpdst P_in_p)) :
    e ∈ P_in_p.edges.toFinset ∨
      e ∈ (P_br_pre t).edges.toFinset ∨
      e ∈ (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∨
      e ∈ W_pre.edges.toFinset ∨
      e ∈ W_mid.edges.toFinset ∨
      e ∈ P_suf.edges.toFinset := by
  have hm := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset _ e).mp he)
  rw [Walk.edges_append, Walk.edges_append, Walk.edges_reverse, Walk.edges_append,
    Walk.edges_append, Walk.edges_append, G.castDstWalk_edges] at hm
  simp only [List.mem_append, List.mem_reverse] at hm
  rcases hm with (h1 | h2) | (h3 | (h4 | (h5 | h6)))
  · exact Or.inl (List.mem_toFinset.mpr h1)
  · exact Or.inr (Or.inl (List.mem_toFinset.mpr h2))
  · exact Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_toFinset.mpr h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_toFinset.mpr h6)))))

/-- Simultaneous two-wing internal Steiner-branch absorption profile rerouting all players in
`⋃_{t < K_L + K_R} D t` onto `(W_pre, W_mid, P_suf)` via their wing connector chains `Q_L` and
`Q_R`, leaving all other players unchanged. -/
noncomputable def twoWingSteinerAbsorbProfile
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)) : G.Profile :=
  fun p ↦
    if hex : ∃ t < K_L + K_R, p ∈ D t then
      let t := Nat.find hex
      have ht : t < K_L + K_R := (Nat.find_spec hex).1
      have hp : p ∈ D t := (Nat.find_spec hex).2
      G.twoWingSteinerAbsorbPath W_pre W_mid P_suf K_L Q_L Q_R w_br P_br_pre t
        (hdst t ht p hp) (P_in t ht p hp)
    else
      σ p

/-- `twoWingSteinerAbsorbProfile` uses only edges already active in `σ` or in `E_opt` (adding
**zero** new external edges). -/
lemma eoptConfined_twoWingSteinerAbsorbProfile
    (E_opt : Set (Sym2 V)) (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hQL_safe : ∀ h < K_L, ∀ e ∈ (Q_L h).edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt)
    (hQR_safe : ∀ h < K_R, ∀ e ∈ (Q_R h).edges,
      (∃ q' : Player, e ∈ G.pathEdgeFinset (σ q')) ∨ e ∈ E_opt) :
    G.EoptConfined E_opt σ
      (G.twoWingSteinerAbsorbProfile σ W_pre W_mid P_suf K_L K_R q_L q_R Q_L Q_R w_br P_br_pre
        D hdst P_in) := by
  intro p e he
  unfold twoWingSteinerAbsorbProfile at he
  by_cases hex : ∃ t < K_L + K_R, p ∈ D t
  · simp only [hex, ↓reduceDIte] at he
    let t := Nat.find hex
    have ht : t < K_L + K_R := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_twoWingSteinerAbsorbPath W_pre W_mid P_suf K_L Q_L Q_R w_br
        P_br_pre t (hdst t ht p hp) (P_in t ht p hp) he with
      hIn | (hBr | (hBack | (hPre | (hMid | hSuf))))
    · exact Or.inl ⟨p, hin_sub t ht p hp hIn⟩
    · exact Or.inl ⟨twoWingAnchor q_L q_R K_L t, hbr_pre_sub t ht hBr⟩
    · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp hBack) with
        ⟨htL, h, hh, hm⟩ | ⟨htR, h, hh, hm⟩
      · exact hQL_safe h (lt_of_le_of_lt hh htL) e hm
      · exact hQR_safe h (by omega) e hm
    · exact Or.inl ⟨i, hWpre_i hPre⟩
    · exact Or.inl ⟨i, hWmid_i hMid⟩
    · exact Or.inl ⟨i, hPsuf_i hSuf⟩
  · simp only [hex, ↓reduceDIte] at he
    exact Or.inl ⟨p, he⟩

/-- **Complete Two-Wing `load → 0` Steiner-Branch Deletion Theorem**:
Every edge `e` whose users in `σ` all belong to `⋃_{t < K_L + K_R} D t` and that avoids `P_in`,
`P_br_pre`, `Q_L`, `Q_R`, and `(W_pre, W_mid, P_suf)` drops immediately to load `0` in
`twoWingSteinerAbsorbProfile`. -/
theorem twoWingSteinerAbsorb_edgeLoad_eq_zero
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    {e : Sym2 V}
    (hexcl : ∀ p : Player, e ∈ G.pathEdgeFinset (σ p) → ∃ t < K_L + K_R, p ∈ D t)
    (hnot_in : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      e ∉ (P_in t ht p hp).edges.toFinset)
    (hnot_br_pre : ∀ t < K_L + K_R, e ∉ (P_br_pre t).edges.toFinset)
    (hnot_QL : ∀ h < K_L, e ∉ (Q_L h).edges.toFinset)
    (hnot_QR : ∀ h < K_R, e ∉ (Q_R h).edges.toFinset)
    (hnot_pre : e ∉ W_pre.edges.toFinset)
    (hnot_mid : e ∉ W_mid.edges.toFinset)
    (hnot_suf : e ∉ P_suf.edges.toFinset) :
    G.edgeLoad
      (G.twoWingSteinerAbsorbProfile σ W_pre W_mid P_suf K_L K_R q_L q_R Q_L Q_R w_br P_br_pre
        D hdst P_in) e = 0 := by
  unfold ShapleyNetworkGame.edgeLoad
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hep
  unfold twoWingSteinerAbsorbProfile at hep
  by_cases hex : ∃ t < K_L + K_R, p ∈ D t
  · simp only [hex, ↓reduceDIte] at hep
    let t := Nat.find hex
    have ht : t < K_L + K_R := (Nat.find_spec hex).1
    have hp : p ∈ D t := (Nat.find_spec hex).2
    rcases G.mem_pathEdgeFinset_twoWingSteinerAbsorbPath W_pre W_mid P_suf K_L Q_L Q_R w_br
        P_br_pre t (hdst t ht p hp) (P_in t ht p hp) hep with
      hIn | (hBr | (hBack | (hPre | (hMid | hSuf))))
    · exact hnot_in t ht p hp hIn
    · exact hnot_br_pre t ht hBr
    · rcases G.mem_edges_twoWingBackWalk K_L Q_L Q_R t (List.mem_toFinset.mp hBack) with
        ⟨htL, h, hh, hm⟩ | ⟨htR, h, hh, hm⟩
      · exact hnot_QL h (lt_of_le_of_lt hh htL) (List.mem_toFinset.mpr hm)
      · exact hnot_QR h (by omega) (List.mem_toFinset.mpr hm)
    · exact hnot_pre hPre
    · exact hnot_mid hMid
    · exact hnot_suf hSuf
  · simp only [hex, ↓reduceDIte] at hep
    exact hex (hexcl p hep)

private lemma walk_toFinset_subset_edgeFinset_tw
    {u v : V} (w : G.graph.Walk u v) :
    w.edges.toFinset ⊆ G.graph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset]
  exact Walk.edges_subset_edgeSet w (List.mem_toFinset.mp he)

private lemma harmonicSum_add_le_tw (b : ℕ) :
    ∀ s : ℕ, harmonicSum (b + s) ≤ harmonicSum b + harmonicSum s
  | 0 => by
      have h0 : harmonicSum 0 = 0 := rfl
      simp [h0]
  | s + 1 => by
      have ih := harmonicSum_add_le_tw b s
      have hlhs :
          harmonicSum (b + (s + 1)) = harmonicSum (b + s) + 1 / ((b + s + 1 : ℕ) : ℝ) := by
        rw [← Nat.add_assoc]; rfl
      have hrhs :
          harmonicSum (s + 1) = harmonicSum s + 1 / ((s + 1 : ℕ) : ℝ) := rfl
      have hinv : 1 / ((b + s + 1 : ℕ) : ℝ) ≤ 1 / ((s + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : s + 1 ≤ b + s + 1))
      linarith

private lemma harmonicSum_sub_ge_div_tw {b : ℕ} :
    ∀ {r L : ℕ}, b + r ≤ L → (r : ℝ) / (L : ℝ) ≤ harmonicSum L - harmonicSum b
  | 0, L, hbr => by
      simp only [Nat.add_zero] at hbr
      have hm : harmonicSum b ≤ harmonicSum L := harmonicSum_mono hbr
      simp only [Nat.cast_zero, zero_div]
      linarith
  | r + 1, L, hbr => by
      have ih := harmonicSum_sub_ge_div_tw (r := r) (L := b + r) le_rfl
      have hbr_le_L : ((b + r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : b + r ≤ L)
      have h1 : (r : ℝ) / (L : ℝ) ≤ harmonicSum (b + r) - harmonicSum b := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · have hbr_pos : (0 : ℝ) < ((b + r : ℕ) : ℝ) := by
            have : 0 < b + r := by omega
            positivity
          exact (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hbr_pos hbr_le_L).trans ih
      have hstep :
          harmonicSum (b + (r + 1)) - harmonicSum (b + r) = 1 / ((b + r + 1 : ℕ) : ℝ) := by
        have heq : harmonicSum (b + (r + 1)) = harmonicSum (b + r) + 1 / ((b + r + 1 : ℕ) : ℝ) := by
          rw [← Nat.add_assoc]; rfl
        linarith
      have hinv : 1 / (L : ℝ) ≤ 1 / ((b + r + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hbr)
      have hmono : harmonicSum (b + (r + 1)) ≤ harmonicSum L := harmonicSum_mono hbr
      have hadd_div : ((r + 1 : ℕ) : ℝ) / (L : ℝ) = (r : ℝ) / (L : ℝ) + 1 / (L : ℝ) := by
        push_cast; rw [add_div]
      linarith

private lemma harmonicSum_mid_ineq_tw {L' b r s M L : ℕ}
    (hL' : L' ≤ b + s) (hb : 1 ≤ b) (hsM : s ≤ M) (hbr : b + r ≤ L) :
    harmonicSum L' - harmonicSum L ≤
      (harmonicSum (M + 1) - 1) - (r : ℝ) / (L : ℝ) := by
  have h1 : harmonicSum L' - harmonicSum b ≤ harmonicSum (M + 1) - 1 :=
    ((sub_le_sub_right (harmonicSum_mono hL') _).trans
      (harmonicSum_add_sub_le_succ_sub_one_of_pos hb s)).trans
      (sub_le_sub_right (harmonicSum_mono (Nat.add_le_add_right hsM 1)) 1)
  have h2 := harmonicSum_sub_ge_div_tw hbr
  linarith

private lemma harmonicSum_wingChain_le_tw
    {i : Player} {q_W : ℕ → Player} (K_W : ℕ)
    (Q_W : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_W (h + 1)) (G.tourChainVertex i q_W h))
    (D_W : ℕ → Finset Player)
    (hDW_disj : ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_W → u₂ < K_W → u₁ ≠ u₂ → Disjoint (D_W u₁) (D_W u₂))
    (e : Sym2 V) :
    let S_W : Finset Player :=
      (range K_W).biUnion fun u ↦
        if e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset then D_W u else ∅
    harmonicSum S_W.card ≤
      ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
  intro S_W
  have hQW_nn :
      0 ≤ ∑ h ∈ range K_W,
        harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
    apply sum_nonneg; intro h _
    apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
  by_cases hs0 : S_W.card = 0
  · rw [hs0, show harmonicSum 0 = 0 from rfl]; exact hQW_nn
  · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hs0)
    have hex_h : ∃ h < K_W, e ∈ (Q_W h).edges.toFinset := by
      rcases mem_biUnion.mp hp₀ with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · obtain ⟨h, hlt, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        exact ⟨h, by omega, List.mem_toFinset.mpr hm⟩
      · simp [heC] at hpu
    let h₀ := Nat.find hex_h
    have hh₀_lt : h₀ < K_W := (Nat.find_spec hex_h).1
    have hh₀_mem : e ∈ (Q_W h₀).edges.toFinset := (Nat.find_spec hex_h).2
    have hSW_sub : S_W ⊆ (Ico h₀ K_W).biUnion D_W := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨u, hu_r, hpu⟩
      have hu : u < K_W := mem_range.mp hu_r
      by_cases heC : e ∈ (backChainWalk Q_W (u + 1)).edges.toFinset
      · simp only [heC, ↓reduceIte] at hpu
        obtain ⟨h, hlt, hm⟩ :=
          mem_edges_backChainWalk Q_W (u + 1) (List.mem_toFinset.mp heC)
        have hh_ge : h₀ ≤ h :=
          Nat.find_min' hex_h ⟨by omega, List.mem_toFinset.mpr hm⟩
        exact mem_biUnion.mpr ⟨u, mem_Ico.mpr ⟨by omega, hu⟩, hpu⟩
      · simp [heC] at hpu
    have hpw_ico : (↑(Ico h₀ K_W) : Set ℕ).PairwiseDisjoint D_W := by
      intro u₁ hu₁ u₂ hu₂ hne
      exact hDW_disj (mem_Ico.mp (mem_coe.mp hu₁)).2 (mem_Ico.mp (mem_coe.mp hu₂)).2 hne
    have hs_le_ico : S_W.card ≤ ∑ u ∈ Ico h₀ K_W, (D_W u).card :=
      (card_le_card hSW_sub).trans_eq (card_biUnion hpw_ico)
    have hterm_le :
        harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) ≤
          ∑ h ∈ range K_W,
            harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
              (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0) := by
      have hval_h₀ :
          harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) =
            harmonicSum (∑ u ∈ Ico h₀ K_W, (D_W u).card) *
              (if e ∈ (Q_W h₀).edges.toFinset then (1 : ℝ) else 0) := by
        simp [hh₀_mem]
      rw [hval_h₀]
      exact single_le_sum
        (f := fun h ↦ harmonicSum (∑ u ∈ Ico h K_W, (D_W u).card) *
          (if e ∈ (Q_W h).edges.toFinset then (1 : ℝ) else 0))
        (fun h _ ↦ by apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity)
        (mem_range.mpr hh₀_lt)
    exact (harmonicSum_mono hs_le_ico).trans hterm_le

/-- **Simultaneous Two-Wing Shared-Pay Internal Steiner-Branch Absorption Potential Theorem**:
Generalizes `rosenthalPotential_steinerBranchSharedPayAbsorb_sub_le` to simultaneous absorption of
`K_L` left-wing internal Steiner-branch visitor groups (`Q_L`) and `K_R` right-wing internal
Steiner-branch visitor groups (`Q_R`), charging prefix reversals against Shapley shared payments
`2 * |D t| * (∑ e ∈ P_br_pre t, cost e / edgeLoad σ e)` and splitting tour-connector harmonic
budgets additively across the two wings! -/
theorem rosenthalPotential_twoWingSteinerSharedPayAbsorb_sub_le
    (σ : G.Profile) {i : Player} {w v_head : V}
    (W_pre : G.graph.Walk (G.src i) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst i))
    (K_L K_R : ℕ) (q_L q_R : ℕ → Player)
    (Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h))
    (Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h))
    (w_br : ℕ → V)
    (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (twoWingAnchor q_L q_R K_L t)) (w_br t))
    (E_br_suf : ℕ → Finset (Sym2 V))
    (D : ℕ → Finset Player)
    (hdst : ∀ t < K_L + K_R, ∀ p ∈ D t, G.dst p = G.dst i)
    (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t))
    (hD_disj : ∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂))
    (hi_not_D : ∀ t < K_L + K_R, i ∉ D t)
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ i))
    (hbr_pre_sub : ∀ t < K_L + K_R,
      (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)))
    (hqt_decomp : ∀ t < K_L + K_R,
      G.pathEdgeFinset (σ (twoWingAnchor q_L q_R K_L t)) ⊆
        (P_br_pre t).edges.toFinset ∪ E_br_suf t)
    (hin_sub : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ p))
    (hsuf_sub : ∀ (t : ℕ) (_ : t < K_L + K_R) (p : Player) (_ : p ∈ D t),
      E_br_suf t ⊆ G.pathEdgeFinset (σ p))
    (hin_disj : ∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
      Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) :
    let K := K_L + K_R
    let M := ∑ t ∈ range K, (D t).card
    G.rosenthalPotential
        (G.twoWingSteinerAbsorbProfile σ W_pre W_mid P_suf K_L K_R q_L q_R Q_L Q_R w_br P_br_pre
          D hdst P_in) -
        G.rosenthalPotential σ ≤
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
              G.playerCost σ (twoWingAnchor q_L q_R K_L t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) +
        harmonicSum M * G.walkEdgeCost W_pre +
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
  let K : ℕ := K_L + K_R
  let M : ℕ := ∑ t ∈ range K, (D t).card
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  let σ' := G.twoWingSteinerAbsorbProfile σ W_pre W_mid P_suf K_L K_R q_L q_R Q_L Q_R w_br
    P_br_pre D hdst P_in
  let S_all : Finset Player := (range K).biUnion D
  have hpw_disj : (↑(range K) : Set ℕ).PairwiseDisjoint D := by
    intro t₁ ht₁ t₂ ht₂ hne
    exact hD_disj (mem_range.mp (mem_coe.mp ht₁)) (mem_range.mp (mem_coe.mp ht₂)) hne
  have hS_all_card : S_all.card = M := card_biUnion hpw_disj
  have hi_not_S : i ∉ S_all := by
    intro hiS
    rcases mem_biUnion.mp hiS with ⟨t, ht, hiD⟩
    exact hi_not_D t (mem_range.mp ht) hiD
  let isInEdge : Sym2 V → Player → Prop := fun e p ↦
    ∃ (t : ℕ) (ht : t < K) (hp : p ∈ D t), e ∈ (P_in t ht p hp).edges.toFinset
  let B_out : Sym2 V → Finset Player := fun e ↦
    (univ \ S_all).filter fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)
  let B_in : Sym2 V → Finset Player := fun e ↦ S_all.filter (isInEdge e)
  let B_stay : Sym2 V → Finset Player := fun e ↦ B_out e ∪ B_in e
  let R_tail : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ E_br_suf t then D t else ∅
  let S_rev : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅
  let S_QL : Sym2 V → Finset Player := fun e ↦
    (range K_L).biUnion fun t ↦
      if e ∈ (backChainWalk Q_L (t + 1)).edges.toFinset then D t else ∅
  let S_QR : Sym2 V → Finset Player := fun e ↦
    (range K_R).biUnion fun u ↦
      if e ∈ (backChainWalk Q_R (u + 1)).edges.toFinset then D (K_L + u) else ∅
  let B_new_edges : ℕ → Finset (Sym2 V) := fun t ↦
    (P_br_pre t).edges.toFinset ∪ (G.twoWingBackWalk K_L Q_L Q_R t).edges.toFinset ∪
      W_pre.edges.toFinset ∪ W_mid.edges.toFinset ∪ P_suf.edges.toFinset
  let S_new : Sym2 V → Finset Player := fun e ↦
    (range K).biUnion fun t ↦ if e ∈ B_new_edges t then D t else ∅
  let b : Sym2 V → ℕ := fun e ↦ (B_stay e).card
  let r : Sym2 V → ℕ := fun e ↦ (R_tail e).card
  let s : Sym2 V → ℕ := fun e ↦ (S_new e).card
  let s_rev : Sym2 V → ℕ := fun e ↦ (S_rev e).card
  have hR_sub_S : ∀ e : Sym2 V, R_tail e ⊆ S_all := by
    intro e p hp
    rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
    by_cases heq : e ∈ E_br_suf t
    · simp only [heq, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
    · simp [heq] at hpt
  have hr_le_M : ∀ e : Sym2 V, r e ≤ M := fun e ↦
    (card_le_card (hR_sub_S e)).trans_eq hS_all_card
  have hs_le_M : ∀ e : Sym2 V, s e ≤ M := by
    intro e
    have hsub : S_new e ⊆ S_all := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨t, ht, hpt⟩
      by_cases hec : e ∈ B_new_edges t
      · simp only [hec, ↓reduceIte] at hpt; exact mem_biUnion.mpr ⟨t, ht, hpt⟩
      · simp [hec] at hpt
    exact (card_le_card hsub).trans_eq hS_all_card
  have hr_eq_sum :
      ∀ e : Sym2 V,
        r e = ∑ t ∈ range K, if e ∈ E_br_suf t then (D t).card else 0 := by
    intro e
    dsimp only [r, R_tail]
    have hpw_r :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ E_br_suf t then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_r]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : e ∈ E_br_suf t <;> simp [hmem]
  have hs_rev_eq_sum :
      ∀ e : Sym2 V,
        s_rev e = ∑ t ∈ range K, if e ∈ (P_br_pre t).edges.toFinset then (D t).card else 0 := by
    intro e
    dsimp only [s_rev, S_rev]
    have hpw_rev :
        (↑(range K) : Set ℕ).PairwiseDisjoint
          (fun t ↦ if e ∈ (P_br_pre t).edges.toFinset then D t else ∅) := by
      intro t₁ ht₁ t₂ ht₂ hne
      refine (hpw_disj ht₁ ht₂ hne).mono ?_ ?_
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
      · dsimp only; split_ifs <;> [exact subset_rfl; exact empty_subset _]
    rw [card_biUnion hpw_rev]
    refine sum_congr rfl fun t _ ↦ ?_
    by_cases hmem : e ∈ (P_br_pre t).edges.toFinset <;> simp [hmem]
  have hbr_le_load : ∀ e : Sym2 V, b e + r e ≤ G.edgeLoad σ e := by
    intro e
    have hdisj_br : Disjoint (B_stay e) (R_tail e) := by
      rw [disjoint_union_left]
      refine ⟨disjoint_sdiff_self_left.mono (filter_subset _ _) (hR_sub_S e), ?_⟩
      rw [Finset.disjoint_left]
      intro p hp_bi hp_rt
      rcases (mem_filter.mp hp_bi).2 with ⟨t₁, ht₁, hp₁, he_in⟩
      rcases mem_biUnion.mp hp_rt with ⟨t₂, ht₂_r, hp_ite⟩
      have ht₂ : t₂ < K := mem_range.mp ht₂_r
      by_cases he_br : e ∈ E_br_suf t₂
      · simp only [he_br, ↓reduceIte] at hp_ite
        have hteq : t₁ = t₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hD_disj ht₁ ht₂ hne) hp₁ hp_ite
        subst hteq
        exact Finset.disjoint_left.mp (hin_disj t₁ ht₁ p hp₁) he_in he_br
      · simp [he_br] at hp_ite
    have hsub_load :
        B_stay e ∪ R_tail e ⊆ univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ p)) := by
      intro p hp
      rw [mem_filter]
      refine ⟨mem_univ p, ?_⟩
      rcases mem_union.mp hp with hp_bs | hp_rt
      · rcases mem_union.mp hp_bs with hp_out | hp_bi
        · exact (mem_filter.mp hp_out).2
        · rcases (mem_filter.mp hp_bi).2 with ⟨t, ht, hp_D, he_in⟩
          exact hin_sub t ht p hp_D he_in
      · rcases mem_biUnion.mp hp_rt with ⟨t, ht_r, hp_ite⟩
        have ht : t < K := mem_range.mp ht_r
        by_cases he_br : e ∈ E_br_suf t
        · simp only [he_br, ↓reduceIte] at hp_ite
          exact hsuf_sub t ht p hp_ite he_br
        · simp [he_br] at hp_ite
    dsimp only [b, r]
    unfold ShapleyNetworkGame.edgeLoad
    rw [← card_union_of_disjoint hdisj_br]
    exact card_le_card hsub_load
  have hload_σ'_le : ∀ e : Sym2 V, G.edgeLoad σ' e ≤ b e + s e := by
    intro e
    have hsub' :
        univ.filter (fun p : Player ↦ e ∈ G.pathEdgeFinset (σ' p)) ⊆
          B_stay e ∪ S_new e := by
      intro p hp
      have hep : e ∈ G.pathEdgeFinset (σ' p) := (mem_filter.mp hp).2
      dsimp only [σ', twoWingSteinerAbsorbProfile] at hep
      by_cases hex : ∃ t < K_L + K_R, p ∈ D t
      · simp only [hex, ↓reduceDIte] at hep
        let t := Nat.find hex
        have ht : t < K := (Nat.find_spec hex).1
        have hp_D : p ∈ D t := (Nat.find_spec hex).2
        have hpS : p ∈ S_all := mem_biUnion.mpr ⟨t, mem_range.mpr ht, hp_D⟩
        rcases G.mem_pathEdgeFinset_twoWingSteinerAbsorbPath W_pre W_mid P_suf K_L Q_L Q_R w_br
            P_br_pre t (hdst t ht p hp_D) (P_in t ht p hp_D) hep with
          hIn | (hBr | (hBack | (hPre | (hMid | hSuf))))
        · exact mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hpS, t, ht, hp_D, hIn⟩))
        · have hmemB : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hBr)))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr ht, by simp [hmemB, hp_D]⟩)
        · have hmemB : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hBack)))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr ht, by simp [hmemB, hp_D]⟩)
        · have hmemB : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_left _ (mem_union_right _ hPre))
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr ht, by simp [hmemB, hp_D]⟩)
        · have hmemB : e ∈ B_new_edges t :=
            mem_union_left _ (mem_union_right _ hMid)
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr ht, by simp [hmemB, hp_D]⟩)
        · have hmemB : e ∈ B_new_edges t := mem_union_right _ hSuf
          exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_range.mpr ht, by simp [hmemB, hp_D]⟩)
      · simp only [hex, ↓reduceDIte] at hep
        have hnotS : p ∉ S_all := by
          intro hpS
          rcases mem_biUnion.mp hpS with ⟨t, ht_r, hp_D⟩
          exact hex ⟨t, mem_range.mp ht_r, hp_D⟩
        exact mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ p, hnotS⟩, hep⟩))
    unfold ShapleyNetworkGame.edgeLoad
    exact (card_le_card hsub').trans (card_union_le _ _)
  have hH_succ_ge_one : 0 ≤ harmonicSum (M + 1) - 1 := by
    have h1 := harmonicSum_pos_of_pos (Nat.succ_pos M)
    linarith
  have hDR_disj :
      ∀ ⦃u₁ u₂ : ℕ⦄, u₁ < K_R → u₂ < K_R → u₁ ≠ u₂ →
        Disjoint (D (K_L + u₁)) (D (K_L + u₂)) := by
    intro u₁ u₂ hu₁ hu₂ hne
    exact hD_disj (by omega) (by omega) (by omega)
  have hedge_bound :
      ∀ e ∈ G.graph.edgeFinset,
        harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e) ≤
          (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) + (s_rev e : ℝ) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ)) +
            (harmonicSum (M + 1) - 1) *
              (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) +
            harmonicSum M *
              (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) +
            (∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
            (∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)) := by
    intro e _
    have hMid_nn :
        0 ≤ (harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg hH_succ_ge_one; split_ifs <;> positivity
    have hPre_nn :
        0 ≤ harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0) := by
      apply mul_nonneg (harmonicSum_nonneg M); split_ifs <;> positivity
    have hQL_nn :
        0 ≤ ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
            (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hQR_nn :
        0 ≤ ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
            (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0) := by
      apply sum_nonneg; intro h _
      apply mul_nonneg (harmonicSum_nonneg _); split_ifs <;> positivity
    have hs_rev_div_nn : 0 ≤ (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hps : e ∈ P_suf.edges.toFinset
    · have hpos : 0 < G.edgeLoad σ e := G.edgeLoad_pos_of_mem (hPsuf_i hps)
      have hL'_le : G.edgeLoad σ' e ≤ b e + M :=
        (hload_σ'_le e).trans (Nat.add_le_add_left (hs_le_M e) _)
      have h1 := harmonicSum_concavity_ineq hL'_le (hbr_le_load e) hpos
      have hdiv_add :
          ((M : ℝ) + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
            ((M : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) +
              (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
      simp only [hps, ↓reduceIte]
      linarith
    · by_cases hwm : e ∈ W_mid.edges.toFinset
      · have hi_out : i ∈ B_out e :=
          mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ i, hi_not_S⟩, hWmid_i hwm⟩
        have hb_pos : 1 ≤ b e := card_pos.mpr ⟨i, mem_union_left _ hi_out⟩
        have h1 := harmonicSum_mid_ineq_tw
          (hload_σ'_le e) hb_pos (hs_le_M e) (hbr_le_load e)
        have hdiv_add :
            (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
              (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) -
                (r e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
        simp only [hps, hwm, ↓reduceIte, mul_one]
        linarith
      · by_cases hwp : e ∈ W_pre.edges.toFinset
        · have h1 : harmonicSum (G.edgeLoad σ' e) ≤ harmonicSum (b e + s e) :=
            harmonicSum_mono (hload_σ'_le e)
          have h2 := harmonicSum_add_le_tw (b e) (s e)
          have h3 := harmonicSum_sub_ge_div_tw (hbr_le_load e)
          have h4 : harmonicSum (s e) ≤ harmonicSum M := harmonicSum_mono (hs_le_M e)
          have hdiv_add :
              (0 + (s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) =
                (s_rev e : ℝ) / (G.edgeLoad σ e : ℝ) -
                  (r e : ℝ) / (G.edgeLoad σ e : ℝ) := by ring
          simp only [hps, hwm, hwp, ↓reduceIte, mul_one, mul_zero]
          linarith
        · have hs_sub_union : S_new e ⊆ (S_rev e ∪ S_QL e) ∪ S_QR e := by
            intro p hp
            rcases mem_biUnion.mp hp with ⟨t, ht_r, hpt⟩
            have ht : t < K := mem_range.mp ht_r
            by_cases hec : e ∈ B_new_edges t
            · simp only [hec, ↓reduceIte] at hpt
              dsimp only [B_new_edges] at hec
              rcases mem_union.mp hec with he1234 | heSuf
              · rcases mem_union.mp he1234 with he123 | heMid
                · rcases mem_union.mp he123 with he12 | hePre
                  · rcases mem_union.mp he12 with heBr | heBack
                    · exact mem_union_left _ (mem_union_left _
                        (mem_biUnion.mpr ⟨t, ht_r, by simp [heBr, hpt]⟩))
                    · have hm := List.mem_toFinset.mp heBack
                      unfold twoWingBackWalk at hm
                      by_cases htL : t < K_L
                      · rw [dite_eq_left_of_eq_true (eq_true htL)] at hm; erw [G.castBothWalk_edges_tw] at hm
                        exact mem_union_left _ (mem_union_right _
                          (mem_biUnion.mpr ⟨t, mem_range.mpr htL, by
                            split_ifs with hif
                            · exact hpt
                            · exact absurd (List.mem_toFinset.mpr hm) hif⟩))
                      · rw [dite_eq_right_of_eq_false (eq_false htL)] at hm; erw [G.castBothWalk_edges_tw] at hm
                        let u := t - K_L
                        have hu_lt : u < K_R := by omega
                        have htu : K_L + u = t := by omega
                        have hpu : p ∈ D (K_L + u) := by rwa [htu]
                        have hmu : e ∈ (backChainWalk Q_R (u + 1)).edges := hm
                        exact mem_union_right _
                          (mem_biUnion.mpr ⟨u, mem_range.mpr hu_lt, by
                            split_ifs with hif
                            · exact hpu
                            · exact absurd (List.mem_toFinset.mpr hmu) hif⟩)
                  · exact absurd hePre hwp
                · exact absurd heMid hwm
              · exact absurd heSuf hps
            · simp [hec] at hpt
          have hload_split :
              G.edgeLoad σ' e ≤ ((b e + s_rev e) + (S_QL e).card) + (S_QR e).card := by
            have hc1 : s e ≤ (S_rev e ∪ S_QL e).card + (S_QR e).card :=
              (card_le_card hs_sub_union).trans (card_union_le _ _)
            have hc2 : (S_rev e ∪ S_QL e).card ≤ s_rev e + (S_QL e).card :=
              card_union_le _ _
            have hl := hload_σ'_le e
            omega
          have hStep1 :
              harmonicSum (G.edgeLoad σ' e) ≤
                harmonicSum (b e + s_rev e) + harmonicSum (S_QL e).card +
                  harmonicSum (S_QR e).card := by
            have ha1 := (harmonicSum_mono hload_split).trans
              (harmonicSum_add_le_tw ((b e + s_rev e) + (S_QL e).card) (S_QR e).card)
            have ha2 := harmonicSum_add_le_tw (b e + s_rev e) (S_QL e).card
            linarith
          have hStep2 :
              harmonicSum (b e + s_rev e) - harmonicSum (G.edgeLoad σ e) ≤
                ((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ) := by
            by_cases hsrev0 : s_rev e = 0
            · rw [hsrev0, Nat.add_zero, Nat.cast_zero, zero_sub, neg_div]
              have h3 := harmonicSum_sub_ge_div_tw (hbr_le_load e)
              linarith
            · obtain ⟨p₀, hp₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hsrev0)
              rcases mem_biUnion.mp hp₀ with ⟨t₀, ht₀_r, hpt₀⟩
              have ht₀ : t₀ < K := mem_range.mp ht₀_r
              have he_br₀ : e ∈ (P_br_pre t₀).edges.toFinset := by
                by_contra hnot_br
                simp [hnot_br] at hpt₀
              have hL_pos : 0 < G.edgeLoad σ e :=
                G.edgeLoad_pos_of_mem (hbr_pre_sub t₀ ht₀ he_br₀)
              exact harmonicSum_concavity_ineq le_rfl (hbr_le_load e) hL_pos
          have hSQL_le := G.harmonicSum_wingChain_le_tw K_L Q_L D
            (fun u₁ u₂ hu₁ hu₂ hne ↦ hD_disj (by omega) (by omega) hne) e
          have hSQR_le := G.harmonicSum_wingChain_le_tw K_R Q_R (fun u ↦ D (K_L + u))
            hDR_disj e
          change harmonicSum (S_QL e).card ≤ _ at hSQL_le
          change harmonicSum (S_QR e).card ≤ _ at hSQR_le
          simp only [hps, hwm, hwp, ↓reduceIte, zero_add, mul_zero]
          linarith
  have hpot_diff :
      G.rosenthalPotential σ' - G.rosenthalPotential σ =
        ∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e)) := by
    unfold ShapleyNetworkGame.rosenthalPotential
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro e _; ring
  have hwalk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        G.walkEdgeCost W =
          ∑ e ∈ G.graph.edgeFinset, if e ∈ W.edges.toFinset then G.cost e else 0 := by
    intro x y W
    unfold ShapleyNetworkGame.walkEdgeCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_tw W)]
  have hpay_walk_eq :
      ∀ {x y : V} (W : G.graph.Walk x y),
        (∑ e ∈ W.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ W.edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro x y W
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_tw W)]
  have hplayer_eq :
      ∀ p : Player,
        G.playerCost σ p =
          ∑ e ∈ G.graph.edgeFinset,
            if e ∈ G.pathEdgeFinset (σ p) then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro p
    unfold ShapleyNetworkGame.playerCost
    rw [← sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ p))]
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hqt_point :
      ∀ t ∈ range K, ∀ e ∈ G.graph.edgeFinset,
        (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
            (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0) ≤
          if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0 := by
    intro t ht e _
    have ht_lt : t < K := mem_range.mp ht
    have hdiv_nn : 0 ≤ G.cost e / (G.edgeLoad σ e : ℝ) :=
      div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)
    by_cases heq : e ∈ G.pathEdgeFinset (σ (q t))
    · by_cases heBr : e ∈ (P_br_pre t).edges.toFinset
      · simp only [heq, heBr, ↓reduceIte, sub_self]
        split_ifs <;> linarith
      · have heSuf : e ∈ E_br_suf t :=
          (mem_union.mp (hqt_decomp t ht_lt heq)).resolve_left heBr
        simp [heq, heBr, heSuf]
    · simp only [heq, ↓reduceIte, zero_sub]
      split_ifs <;> linarith
  have hsrev_minus_r_le :
      ∀ e ∈ G.graph.edgeFinset,
        G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) ≤
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((2 : ℝ) *
                  (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                 else 0)) := by
    intro e he
    have hr_cast :
        (r e : ℝ) = ∑ t ∈ range K, if e ∈ E_br_suf t then ((D t).card : ℝ) else 0 := by
      rw [hr_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have hsrev_cast :
        (s_rev e : ℝ) =
          ∑ t ∈ range K, if e ∈ (P_br_pre t).edges.toFinset then ((D t).card : ℝ) else 0 := by
      rw [hs_rev_eq_sum e, Nat.cast_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    have h1 :
        G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) =
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ) else 0) -
                (if e ∈ E_br_suf t then G.cost e / (G.edgeLoad σ e : ℝ) else 0)) := by
      rw [hsrev_cast, hr_cast, ← sum_sub_distrib, div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> ring
    rw [h1]
    refine sum_le_sum fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hqt_point t ht e he]) (Nat.cast_nonneg _)
  have hsum_le :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum (G.edgeLoad σ' e) - harmonicSum (G.edgeLoad σ e))) ≤
        ∑ e ∈ G.graph.edgeFinset,
          (G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                ((2 : ℝ) *
                    (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                     else 0) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0))) +
            G.cost e *
              ((harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) := by
    refine sum_le_sum fun e he ↦ ?_
    have hb1 := mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
    have hb2 := hsrev_minus_r_le e he
    have hsplit_div :
        G.cost e *
            (((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) + (s_rev e : ℝ) - (r e : ℝ)) /
              (G.edgeLoad σ e : ℝ)) =
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            G.cost e * (((s_rev e : ℝ) - (r e : ℝ)) / (G.edgeLoad σ e : ℝ)) := by ring
    linarith
  have hpart_ps :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
            (G.edgeLoad σ e : ℝ))) =
        ∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) := by
    rw [← sum_mul, ← hM_cast, hpay_walk_eq P_suf, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_qt :
      (∑ e ∈ G.graph.edgeFinset,
          ∑ t ∈ range K,
            ((D t).card : ℝ) *
              ((2 : ℝ) *
                  (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0) -
                (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                 else 0))) =
        (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
          (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) := by
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hpay_walk_eq (P_br_pre t), hplayer_eq (q t), mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ by ring
  have hpart_mid :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            ((harmonicSum (M + 1) - 1) * (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0))) =
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid := by
    rw [hwalk_eq W_mid, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_pre :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e * (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0))) =
        harmonicSum M * G.walkEdgeCost W_pre := by
    rw [hwalk_eq W_pre, mul_sum]
    apply sum_congr rfl; intro e _; split_ifs <;> ring
  have hpart_QL :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h) := by
    have h1 :
        ∀ e ∈ G.graph.edgeFinset,
          G.cost e *
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) =
            ∑ h ∈ range K_L,
              harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                (if e ∈ (Q_L h).edges.toFinset then G.cost e else 0) := by
      intro e _; rw [mul_sum]
      refine sum_congr rfl fun h _ ↦ ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← mul_sum, ← hwalk_eq (Q_L h)]
  have hpart_QR :
      (∑ e ∈ G.graph.edgeFinset,
          G.cost e *
            (∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0))) =
        ∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h) := by
    have h1 :
        ∀ e ∈ G.graph.edgeFinset,
          G.cost e *
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)) =
            ∑ h ∈ range K_R,
              harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                (if e ∈ (Q_R h).edges.toFinset then G.cost e else 0) := by
      intro e _; rw [mul_sum]
      refine sum_congr rfl fun h _ ↦ ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← mul_sum, ← hwalk_eq (Q_R h)]
  rw [hpot_diff]
  have hrhs_split :
      (∑ e ∈ G.graph.edgeFinset,
          (G.cost e * ((if e ∈ P_suf.edges.toFinset then (M : ℝ) else 0) /
              (G.edgeLoad σ e : ℝ)) +
            (∑ t ∈ range K,
              ((D t).card : ℝ) *
                ((2 : ℝ) *
                    (if e ∈ (P_br_pre t).edges.toFinset then G.cost e / (G.edgeLoad σ e : ℝ)
                     else 0) -
                  (if e ∈ G.pathEdgeFinset (σ (q t)) then G.cost e / (G.edgeLoad σ e : ℝ)
                   else 0))) +
            G.cost e *
              ((harmonicSum (M + 1) - 1) *
                (if e ∈ W_mid.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (harmonicSum M * (if e ∈ W_pre.edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K_L,
                harmonicSum (∑ t ∈ Ico h K_L, (D t).card) *
                  (if e ∈ (Q_L h).edges.toFinset then (1 : ℝ) else 0)) +
            G.cost e *
              (∑ h ∈ range K_R,
                harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) *
                  (if e ∈ (Q_R h).edges.toFinset then (1 : ℝ) else 0)))) =
        (∑ t ∈ range K,
            ((D t).card : ℝ) *
              (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) +
          ((∑ t ∈ range K,
              (2 * ((D t).card : ℝ)) *
                (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
            (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t))) +
          (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid +
          harmonicSum M * G.walkEdgeCost W_pre +
          (∑ h ∈ range K_L,
            harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
          (∑ h ∈ range K_R,
            harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) := by
    simp only [sum_add_distrib]
    rw [hpart_ps, hpart_qt, hpart_mid, hpart_pre, hpart_QL, hpart_QR]
  have hcomb :
      (∑ t ∈ range K,
          ((D t).card : ℝ) *
            (∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ))) -
        (∑ t ∈ range K, ((D t).card : ℝ) * G.playerCost σ (q t)) =
      ∑ t ∈ range K,
        ((D t).card : ℝ) *
          ((∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ e : ℝ)) -
            G.playerCost σ (q t)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro t _; ring
  linarith

end TwoWingSharedPaySteinerAbsorption

/-! ## 3. Scheduled Simultaneous Two-Wing (`Left + Right`) Abandon-or-Absorb Theorem -/

section ScheduledTwoWingSteinerAbsorption

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-- Arbitrary-tour-length generalization of `isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le`
(applicable to `m = 2 * n`, `m = 3 * n`, or any tour length `m : ℕ` with `j_R ≤ m` and
`j_R - j_L < Fintype.card Player`). -/
theorem isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le
    {r : V} (hmulticast : ∀ i : Player, G.dst i = r)
    (hcard : 0 < Fintype.card Player)
    {E_base : Set (Sym2 V)} {i_freeze : Player} {σ : G.Profile}
    (hmin : G.IsBaseFrozenLocalMin E_base i_freeze σ)
    (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j_L j_R : ℕ} (hj_R : j_R ≤ m)
    (hspan : j_R - j_L < Fintype.card Player)
    (hne_freeze : ∀ t ≤ j_R - j_L, a ((j_L + t) % Fintype.card Player) ≠ i_freeze)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R) :
    let n := Fintype.card Player
    |G.playerCost σ (a (j_L % n)) - G.playerCost σ (a (j_R % n))| ≤
      (256 : ℝ) ^ α / 32 := by
  let n := Fintype.card Player
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  have hj_LR : j_L ≤ j_R := hval.1
  let k := j_R - j_L
  have hj_R_eq : j_L + k = j_R := Nat.add_sub_of_le hj_LR
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  have hinj_seg : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k →
      a ((j_L + x) % n) = a ((j_L + y) % n) → x = y := by
    intro x y hx hy heq
    have hmod_eq : (j_L + x) % Fintype.card Player = (j_L + y) % Fintype.card Player :=
      hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hxk : x < Fintype.card Player := lt_of_le_of_lt hx hspan
    have hyk : y < Fintype.card Player := lt_of_le_of_lt hy hspan
    have hdx := (Nat.div_add_mod (j_L + x) (Fintype.card Player)).symm
    have hdy := (Nat.div_add_mod (j_L + y) (Fintype.card Player)).symm
    rw [hmod_eq] at hdx
    rcases lt_trichotomy ((j_L + x) / Fintype.card Player) ((j_L + y) / Fintype.card Player) with
      hlt | heq_q | hgt
    · have hm := Nat.mul_le_mul_left (Fintype.card Player) (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hm; omega
    · rw [heq_q] at hdx; omega
    · have hm := Nat.mul_le_mul_left (Fintype.card Player) (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hm; omega
  have hone_dir :
      ∀ (b : ℕ → Player)
        (Qb : ∀ h : ℕ, G.graph.Walk (G.src (b h)) (G.src (b (h + 1))))
        (idx : ℕ → ℕ),
        (∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b x = b y → x = y) →
        (∀ t ≤ k, b t ≠ i_freeze) →
        (∀ h < k, ∀ e ∈ (Qb h).edges, e ∈ E_base) →
        (∀ h < k, G.walkEdgeCost (Qb h) ≤ c_step (idx h)) →
        (∀ h < k, idx h ∈ Ico j_L j_R) →
        (∀ ⦃h₁ h₂ : ℕ⦄, h₁ < k → h₂ < k → idx h₁ = idx h₂ → h₁ = h₂) →
        G.playerCost σ (b 0) - G.playerCost σ (b k) ≤ (256 : ℝ) ^ α / 32 := by
    intro b Qb idx hb_inj hb_ne hQb_base hQb_cost hidx_mem hidx_inj
    let Qdst_b : ∀ h : ℕ, G.graph.Walk (G.dst (b h)) (G.dst (b (h + 1))) :=
      G.commonSinkWalk b (fun h ↦ (hmulticast (b h)).trans (hmulticast (b (h + 1))).symm)
    have hhom :=
      G.isBaseFrozenLocalMin_homogenization_bound hmin b Qb Qdst_b k hb_inj hb_ne
        (fun h hh ↦ ⟨hQb_base h hh, by simp [Qdst_b, G.commonSinkWalk_edges_empty]⟩)
    let F_act := (range k).filter fun h ↦ idx h ∈ Ref
    have hsum_filt :
        (∑ h ∈ range k,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
              (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) ≤
          ∑ h ∈ F_act,
            (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h) := by
      have hsplit :
          (∑ h ∈ range k,
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) *
                (G.walkEdgeCost (Qb h) + G.walkEdgeCost (Qdst_b h))) =
            ∑ h ∈ range k,
              if idx h ∈ Ref then
                (harmonicSum (h + 1) / ((h : ℝ) + 1)) * G.walkEdgeCost (Qb h)
              else 0 := by
        refine sum_congr rfl fun h hh ↦ ?_
        have hlt_k : h < k := mem_range.mp hh
        rw [show G.walkEdgeCost (Qdst_b h) = 0 from G.walkEdgeCost_commonSinkWalk b _ h, add_zero]
        by_cases href : idx h ∈ Ref
        · simp [href]
        · simp only [href, ↓reduceIte]
          have hidx_lt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt_k)).2 hj_R
          have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
            href (mem_filter.mpr ⟨mem_range.mpr hidx_lt_m, hp⟩)
          have hc0 : c_step (idx h) = 0 :=
            le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hidx_lt_m)
          have hwe0 : G.walkEdgeCost (Qb h) = 0 :=
            le_antisymm ((hQb_cost h hlt_k).trans_eq hc0) (G.walkEdgeCost_nonneg _)
          rw [hwe0, mul_zero]
      rw [hsplit, ← sum_filter]
      refine sum_le_sum fun h hh ↦ ?_
      have hlt_k : h < k := mem_range.mp (mem_of_mem_filter _ hh)
      exact mul_le_mul_of_nonneg_left (hQb_cost h hlt_k)
        (div_nonneg (harmonicSum_nonneg _) (by positivity))
    have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
      intro h hh
      rcases mem_filter.mp hh with ⟨hrk, href⟩
      have hico := hidx_mem h (mem_range.mp hrk)
      have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
      exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to hmaps
      (fun h ↦ (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))] at hsum_filt
    have hfib_le :
        (∑ β ∈ range (α - 1),
            ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
              (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
          ∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      refine sum_le_sum fun β _ ↦ ?_
      let F_β := F_act.filter fun x ↦ cls (idx x) = β
      have h1 :
          (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h)) ≤
            ∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * (256 : ℝ) ^ (β + 1) := by
        refine sum_le_sum fun h hh ↦ ?_
        rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨_, href⟩
        rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
        have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
        have hlt_256 := (dyadicClass256_spec hone_c).2
        change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
        rw [hcls_eq] at hlt_256
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256)
          (div_nonneg (harmonicSum_nonneg _) (by positivity))
      rw [← sum_mul] at h1
      have hrearr := weighted_harmonic_rearrangement_le F_β
      have hcard_le :
          F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
        have himg_sub :
            F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
          intro s hs
          obtain ⟨h, hh, rfl⟩ := mem_image.mp hs
          rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
          rcases mem_filter.mp hFact with ⟨hrk, href⟩
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem h (mem_range.mp hrk), href⟩, hcls_eq⟩
        have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          have hk₁ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₁))
          have hk₂ := mem_range.mp (mem_of_mem_filter _ (mem_of_mem_filter _ hh₂))
          exact hidx_inj hk₁ hk₂ heq
        rw [← card_image_of_injOn hinj_on]
        exact card_le_card himg_sub
      have hH_le :
          (harmonicSum F_β.card) ^ 2 ≤
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
        have hm := harmonicSum_mono hcard_le
        have hnn := harmonicSum_nonneg F_β.card
        nlinarith
      calc (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1)) * c_step (idx h))
          ≤ (∑ h ∈ F_β, (harmonicSum (h + 1) / ((h : ℝ) + 1))) * (256 : ℝ) ^ (β + 1) := h1
        _ ≤ (harmonicSum F_β.card) ^ 2 * (256 : ℝ) ^ (β + 1) :=
            mul_le_mul_of_nonneg_right hrearr (by positivity)
        _ = (256 : ℝ) ^ (β + 1) * (harmonicSum F_β.card) ^ 2 := mul_comm _ _
        _ ≤ (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · let b_rev : ℕ → Player := fun t ↦ a ((j_L + (k - min t k)) % n)
    let idx_rev : ℕ → ℕ := fun h ↦ j_L + (k - 1 - h)
    let Qb_rev : ∀ h : ℕ, G.graph.Walk (G.src (b_rev h)) (G.src (b_rev (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + (k - min h k) = idx_rev h + 1 := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]; omega
        have h2 : j_L + (k - min (h + 1) k) = idx_rev h := by
          dsimp only [idx_rev]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_rev h)))).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_rev]; rw [h1, h2]) Walk.nil
    have hbrev_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_rev x = b_rev y → x = y := by
      intro x y hx hy heq
      dsimp only [b_rev] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      have hsub_eq := hinj_seg (Nat.sub_le k x) (Nat.sub_le k y) heq
      omega
    have hbrev_ne : ∀ t ≤ k, b_rev t ≠ i_freeze := by
      intro t ht
      dsimp only [b_rev]
      rw [Nat.min_eq_left ht]
      exact hne_freeze (k - t) (Nat.sub_le k t)
    have hQb_rev_base : ∀ h < k, ∀ e ∈ (Qb_rev h).edges, e ∈ E_base := by
      intro h hh e he
      dsimp only [Qb_rev] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, List.mem_reverse] at he
      exact hQ_base (idx_rev h) (by dsimp only [idx_rev]; omega) e he
    have hQb_rev_cost : ∀ h < k, G.walkEdgeCost (Qb_rev h) ≤ c_step (idx_rev h) := by
      intro h hh
      have hedg : (Qb_rev h).edges.toFinset = (Q_step (idx_rev h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_rev, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse]
      have heq_ec : G.walkEdgeCost (Qb_rev h) = G.walkEdgeCost (Q_step (idx_rev h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_rev h) (by dsimp only [idx_rev]; omega)
    have hrev := hone_dir b_rev Qb_rev idx_rev hbrev_inj hbrev_ne hQb_rev_base hQb_rev_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_rev]; omega, by dsimp only [idx_rev]; omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by dsimp only [idx_rev] at heq; omega)
    have hb0 : b_rev 0 = a (j_R % n) := by
      dsimp only [b_rev]; rw [Nat.zero_min, Nat.sub_zero, hj_R_eq]
    have hbk : b_rev k = a (j_L % n) := by
      dsimp only [b_rev]; rw [Nat.min_self, Nat.sub_self, Nat.add_zero]
    rw [hb0, hbk] at hrev
    linarith
  · let b_fwd : ℕ → Player := fun t ↦ a ((j_L + min t k) % n)
    let idx_fwd : ℕ → ℕ := fun h ↦ j_L + h
    let Qb_fwd : ∀ h : ℕ, G.graph.Walk (G.src (b_fwd h)) (G.src (b_fwd (h + 1))) := fun h ↦
      if hh : h < k then
        have h1 : j_L + min h k = idx_fwd h := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.le_of_lt hh)]
        have h2 : j_L + min (h + 1) k = idx_fwd h + 1 := by
          dsimp only [idx_fwd]; rw [Nat.min_eq_left (Nat.succ_le_of_lt hh)]; omega
        G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h2.symm)
          ((G.castDstWalk (congrArg (fun x ↦ G.src (a (x % n))) h1.symm)
            (Q_step (idx_fwd h)).reverse)).reverse
      else
        have h1 : min h k = k := Nat.min_eq_right (Nat.le_of_not_lt hh)
        have h2 : min (h + 1) k = k := Nat.min_eq_right (by omega)
        G.castDstWalk (by dsimp only [b_fwd]; rw [h1, h2]) Walk.nil
    have hbfwd_inj : ∀ ⦃x y : ℕ⦄, x ≤ k → y ≤ k → b_fwd x = b_fwd y → x = y := by
      intro x y hx hy heq
      dsimp only [b_fwd] at heq
      rw [Nat.min_eq_left hx, Nat.min_eq_left hy] at heq
      exact hinj_seg hx hy heq
    have hbfwd_ne : ∀ t ≤ k, b_fwd t ≠ i_freeze := by
      intro t ht
      dsimp only [b_fwd]
      rw [Nat.min_eq_left ht]
      exact hne_freeze t ht
    have hQb_fwd_base : ∀ h < k, ∀ e ∈ (Qb_fwd h).edges, e ∈ E_base := by
      intro h hh e he
      dsimp only [Qb_fwd] at he
      rw [dite_eq_left_of_eq_true (eq_true hh), G.castDstWalk_edges, Walk.edges_reverse,
        G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse, List.mem_reverse] at he
      exact hQ_base (idx_fwd h) (by dsimp only [idx_fwd]; omega) e he
    have hQb_fwd_cost : ∀ h < k, G.walkEdgeCost (Qb_fwd h) ≤ c_step (idx_fwd h) := by
      intro h hh
      have hedg : (Qb_fwd h).edges.toFinset = (Q_step (idx_fwd h)).edges.toFinset := by
        ext e
        simp only [List.mem_toFinset, Qb_fwd, dite_eq_left_of_eq_true (eq_true hh),
          G.castDstWalk_edges, Walk.edges_reverse, List.mem_reverse]
      have heq_ec : G.walkEdgeCost (Qb_fwd h) = G.walkEdgeCost (Q_step (idx_fwd h)) := by
        unfold walkEdgeCost; rw [hedg]
      rw [heq_ec]
      exact hQ_cost (idx_fwd h) (by dsimp only [idx_fwd]; omega)
    have hfwd := hone_dir b_fwd Qb_fwd idx_fwd hbfwd_inj hbfwd_ne hQb_fwd_base hQb_fwd_cost
      (fun h hh ↦ mem_Ico.mpr ⟨by dsimp only [idx_fwd]; omega, by dsimp only [idx_fwd]; omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by dsimp only [idx_fwd] at heq; omega)
    have hb0 : b_fwd 0 = a (j_L % n) := by
      dsimp only [b_fwd]; rw [Nat.zero_min, Nat.add_zero]
    have hbk : b_fwd k = a (j_R % n) := by
      dsimp only [b_fwd]; rw [Nat.min_self, hj_R_eq]
    rw [hb0, hbk] at hfwd
    exact hfwd

omit [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player] in
private lemma indexedWing_connector_cost_le_tw
    (m : ℕ) (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    {α j_L j_R K_W : ℕ} (hj_R : j_R ≤ m)
    (hval : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j_L j_R)
    (idx : ℕ → ℕ)
    (hidx_mem : ∀ h < K_W, idx h ∈ Ico j_L j_R)
    (hidx_inj : ∀ ⦃h₁ h₂ : ℕ⦄, h₁ < K_W → h₂ < K_W → idx h₁ = idx h₂ → h₁ = h₂)
    (D_W : ℕ → Finset Player)
    (hDW_pos : ∀ t < K_W, 1 ≤ (D_W t).card)
    (w_conn : ℕ → ℝ)
    (hw_nn : ∀ h < K_W, 0 ≤ w_conn h)
    (hw_le : ∀ h < K_W, w_conn h ≤ c_step (idx h)) :
    (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
      ((∑ t ∈ range K_W, (D_W t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let M_W : ℕ := ∑ t ∈ range K_W, (D_W t).card
  let F_act := (range K_W).filter fun h ↦ idx h ∈ Ref
  have hconn_filt :
      (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) ≤
        ∑ h ∈ F_act, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h) := by
    have hsplit :
        (∑ h ∈ range K_W, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h) =
          ∑ h ∈ range K_W,
            if idx h ∈ Ref then harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * w_conn h
            else 0 := by
      refine sum_congr rfl fun h hh ↦ ?_
      have hlt : h < K_W := mem_range.mp hh
      by_cases href : idx h ∈ Ref
      · simp [href]
      · simp only [href, ↓reduceIte]
        have hlt_m : idx h < m := lt_of_lt_of_le (mem_Ico.mp (hidx_mem h hlt)).2 hj_R
        have hnot_pos : ¬ (0 < c_step (idx h)) := fun hp ↦
          href (mem_filter.mpr ⟨mem_range.mpr hlt_m, hp⟩)
        have hc0 : c_step (idx h) = 0 :=
          le_antisymm (le_of_not_gt hnot_pos) (hc_nn (idx h) hlt_m)
        have hw0 : w_conn h = 0 :=
          le_antisymm ((hw_le h hlt).trans_eq hc0) (hw_nn h hlt)
        rw [hw0, mul_zero]
    rw [hsplit, ← sum_filter]
    refine sum_le_sum fun h hh ↦ ?_
    have hlt : h < K_W := mem_range.mp (mem_of_mem_filter _ hh)
    exact mul_le_mul_of_nonneg_left (hw_le h hlt) (harmonicSum_nonneg _)
  have hmaps : ∀ h ∈ F_act, cls (idx h) ∈ range (α - 1) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hrK, href⟩
    have hico := hidx_mem h (mem_range.mp hrK)
    have hcls2 : cls (idx h) + 2 ≤ α := hval.2.1 (idx h) (mem_inter.mpr ⟨hico, href⟩)
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps
    (fun h ↦ harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h))] at hconn_filt
  have hconn_fib :
      (∑ β ∈ range (α - 1),
          ∑ h ∈ F_act.filter (fun x ↦ cls (idx x) = β),
            harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
        (M_W : ℝ) *
          (∑ β ∈ range (α - 1),
            (256 : ℝ) ^ (β + 1) *
              (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) := by
    rw [mul_sum]
    refine sum_le_sum fun β _ ↦ ?_
    let F_β := F_act.filter fun x ↦ cls (idx x) = β
    have h1 :
        (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card) * c_step (idx h)) ≤
          (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) * (256 : ℝ) ^ (β + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun h hh ↦ ?_
      rcases mem_filter.mp hh with ⟨hFact, hcls_eq⟩
      rcases mem_filter.mp hFact with ⟨_, href⟩
      rcases mem_filter.mp href with ⟨hrm, hpos_c⟩
      have hone_c : 1 ≤ c_step (idx h) := hc_one (idx h) (mem_range.mp hrm) hpos_c
      have hlt_256 := (dyadicClass256_spec hone_c).2
      change c_step (idx h) < (256 : ℝ) ^ (cls (idx h) + 1) at hlt_256
      rw [hcls_eq] at hlt_256
      exact mul_le_mul_of_nonneg_left (le_of_lt hlt_256) (harmonicSum_nonneg _)
    have hFβ_sub : F_β ⊆ range K_W := (filter_subset _ _).trans (filter_subset _ _)
    have h2 := sum_harmonicSum_descendant_tail_le_mul_sq K_W D_W hDW_pos F_β hFβ_sub
    change (∑ h ∈ F_β, harmonicSum (∑ t ∈ Ico h K_W, (D_W t).card)) ≤
      (M_W : ℝ) * (harmonicSum F_β.card) ^ 2 at h2
    have hcard_le :
        F_β.card ≤ (((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card := by
      have himg_sub :
          F_β.image idx ⊆ ((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β := by
        intro s hs
        rcases mem_image.mp hs with ⟨x, hx, rfl⟩
        rcases mem_filter.mp hx with ⟨hFact, hcls_eq⟩
        rcases mem_filter.mp hFact with ⟨hrK, href⟩
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hidx_mem x (mem_range.mp hrK), href⟩, hcls_eq⟩
      have hinj_on : Set.InjOn idx (↑F_β : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ heq
        exact hidx_inj (mem_range.mp (hFβ_sub hx₁)) (mem_range.mp (hFβ_sub hx₂)) heq
      rw [← card_image_of_injOn hinj_on]
      exact card_le_card himg_sub
    have hH_sq_le :
        (harmonicSum F_β.card) ^ 2 ≤
          (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (harmonicSum_nonneg F_β.card) (harmonicSum_mono hcard_le)
    have hpow_β : (0 : ℝ) ≤ (256 : ℝ) ^ (β + 1) := pow_nonneg (by norm_num) _
    have hMW_nn : (0 : ℝ) ≤ (M_W : ℝ) := Nat.cast_nonneg M_W
    have hle_prod := mul_le_mul_of_nonneg_right
      (h2.trans (mul_le_mul_of_nonneg_left hH_sq_le hMW_nn)) hpow_β
    exact h1.trans (by linarith)
  have hbud_half :
      (∑ β ∈ range (α - 1),
          (256 : ℝ) ^ (β + 1) *
            (harmonicSum ((((Ico j_L j_R) ∩ Ref).filter fun s ↦ cls s = β).card)) ^ 2) ≤
        (256 : ℝ) ^ α / 32 := by
    have hb := hval.2.2; unfold harmonicIntervalBudget at hb; linarith
  exact hconn_filt.trans
    (hconn_fib.trans (mul_le_mul_of_nonneg_left hbud_half (Nat.cast_nonneg M_W)))

private lemma solo_abandon_or_neighbor_payment_ge_tw
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V)) {σ_fr : G.Profile} {i q_nb : Player}
    (hq_ne : q_nb ≠ i)
    (hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base)
    {w v_head : V} (W_mid : G.graph.Walk w v_head)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (W_nb : G.graph.Walk (G.src i) (G.src q_nb))
    (hWnb_base : ∀ e ∈ W_nb.edges, e ∈ E_base) :
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr) ∨
    G.playerCost σ_fr i - G.playerCost σ_fr q_nb ≤ G.walkEdgeCost W_nb := by
  let p_ab : G.graph.Path (G.src i) (G.dst i) :=
    (W_nb.append
      (G.castDstWalk ((hmulticast q_nb).trans (hmulticast i).symm) (σ_fr q_nb).1)).toPath
  let τ_ab : G.Profile := Function.update σ_fr i p_ab
  have hτ_ab_base : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base := by
    intro p e he
    by_cases hpi : p = i
    · subst hpi
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact hWnb_base e hQ
      · exact hother_base q_nb hq_ne e ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    · dsimp only [τ_ab] at he
      rw [Function.update_of_ne hpi] at he
      exact hother_base p hpi e he
  have hτ_ab_zero : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0 := by
    intro e he
    unfold ShapleyNetworkGame.edgeLoad
    rw [card_eq_zero, filter_eq_empty_iff]
    intro p _ hep
    exact hWmid_not_base e he (hτ_ab_base p e hep)
  by_cases habandon : G.rosenthalPotential τ_ab < G.rosenthalPotential σ_fr
  · exact Or.inl ⟨τ_ab, hτ_ab_base, hτ_ab_zero, habandon⟩
  · refine Or.inr ?_
    have hpot_ge : G.rosenthalPotential σ_fr ≤ G.rosenthalPotential τ_ab :=
      le_of_not_gt habandon
    have hpc_le_ab : G.playerCost σ_fr i ≤ G.playerCost τ_ab i := by
      have hex := G.rosenthalPotential_update_sub σ_fr i p_ab
      change G.rosenthalPotential τ_ab - G.rosenthalPotential σ_fr =
        G.playerCost τ_ab i - G.playerCost σ_fr i at hex
      linarith
    have hsub_ab :
        G.pathEdgeFinset (τ_ab i) ⊆
          W_nb.edges.toFinset ∪ G.pathEdgeFinset (σ_fr q_nb) := by
      intro e he
      dsimp only [τ_ab] at he
      rw [Function.update_self] at he
      have hsub := Walk.edges_toPath_subset_edges _ ((G.mem_pathEdgeFinset p_ab e).mp he)
      rw [Walk.edges_append, G.castDstWalk_edges, List.mem_append] at hsub
      rcases hsub with hQ | hq
      · exact mem_union_left _ (List.mem_toFinset.mpr hQ)
      · exact mem_union_right _ ((G.mem_pathEdgeFinset (σ_fr q_nb) e).mpr hq)
    have hpoint_ab :
        ∀ e ∈ G.pathEdgeFinset (τ_ab i),
          G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤
            (if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
              (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then
                G.cost e / (G.edgeLoad σ_fr e : ℝ) else 0) := by
      intro e he
      have hl_ab_pos : 0 < G.edgeLoad τ_ab e := G.edgeLoad_pos_of_mem he
      by_cases heq₀ : e ∈ G.pathEdgeFinset (σ_fr q_nb)
      · have hl_ge : G.edgeLoad σ_fr e ≤ G.edgeLoad τ_ab e := by
          apply card_le_card
          intro p hp
          rw [mem_filter] at hp ⊢
          refine ⟨mem_univ p, ?_⟩
          by_cases hpi : p = i
          · rwa [hpi]
          · dsimp only [τ_ab]; rw [Function.update_of_ne hpi]; exact hp.2
        have hl_σ_pos : (0 : ℝ) < (G.edgeLoad σ_fr e : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr ⟨q_nb, mem_filter.mpr ⟨mem_univ q_nb, heq₀⟩⟩)
        have hdiv_le :
            G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e / (G.edgeLoad σ_fr e : ℝ) :=
          div_le_div_of_nonneg_left (G.cost_nonneg e) hl_σ_pos (by exact_mod_cast hl_ge)
        have hQ_nn : 0 ≤ (if e ∈ W_nb.edges.toFinset then G.cost e else 0) := by
          split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
        simp only [heq₀, ↓reduceIte]
        linarith
      · have heQ : e ∈ W_nb.edges.toFinset :=
          (mem_union.mp (hsub_ab he)).resolve_right heq₀
        have hdiv1 : G.cost e / (G.edgeLoad τ_ab e : ℝ) ≤ G.cost e := by
          have h1r : (1 : ℝ) ≤ (G.edgeLoad τ_ab e : ℝ) := by exact_mod_cast hl_ab_pos
          calc G.cost e / (G.edgeLoad τ_ab e : ℝ)
              ≤ G.cost e / 1 :=
                div_le_div_of_nonneg_left (G.cost_nonneg e) zero_lt_one h1r
            _ = G.cost e := div_one _
        simp only [heQ, heq₀, ↓reduceIte, add_zero]
        exact hdiv1
    have hpc_ab_upper :
        G.playerCost τ_ab i ≤ G.walkEdgeCost W_nb + G.playerCost σ_fr q_nb := by
      unfold ShapleyNetworkGame.playerCost
      calc (∑ e ∈ G.pathEdgeFinset (τ_ab i), G.cost e / (G.edgeLoad τ_ab e : ℝ))
          ≤ ∑ e ∈ G.pathEdgeFinset (τ_ab i),
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum hpoint_ab
        _ ≤ ∑ e ∈ G.graph.edgeFinset,
              ((if e ∈ W_nb.edges.toFinset then G.cost e else 0) +
                (if e ∈ G.pathEdgeFinset (σ_fr q_nb) then G.cost e / (G.edgeLoad σ_fr e : ℝ)
                 else 0)) :=
            sum_le_sum_of_subset_of_nonneg (G.pathEdgeFinset_subset_edgeFinset _)
              (fun e _ _ ↦ by
                apply add_nonneg
                · split_ifs <;> [exact G.cost_nonneg e; exact le_rfl]
                · split_ifs <;> [exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _); exact le_rfl])
        _ = G.walkEdgeCost W_nb +
              ∑ e ∈ G.pathEdgeFinset (σ_fr q_nb), G.cost e / (G.edgeLoad σ_fr e : ℝ) := by
            rw [sum_add_distrib]
            congr 1
            · unfold ShapleyNetworkGame.walkEdgeCost
              rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.walk_toFinset_subset_edgeFinset_tw W_nb)]
            · rw [← sum_filter, filter_mem_eq_inter,
                inter_eq_right.mpr (G.pathEdgeFinset_subset_edgeFinset (σ_fr q_nb))]
    linarith

/-- **Scheduled Simultaneous Two-Wing (`Left + Right`) Shared-Pay Internal Steiner-Branch
Abandon-or-Absorb Theorem**:
On any tour of length `m` (such as the tripled tour `m = 3 * n` with `j₀ ∈ [n, 2 * n)`), given
valid left and right class-`α` harmonic ranges `[j₀ - K_L, j₀]` and `[j₀, j₀ + K_R]` with
`25 ≤ K_L + K_R < Fintype.card Player` (allowing either wing individually to have `< 25` or even
`0` terminals!), freezing the sole user `i = a (j₀ % n)` of `W_mid` (`256^α ≤ walkEdgeCost W_mid`)
guarantees **either**:
1. solo abandonment of `W_mid` back to load `0` inside `E_base`, **or**
2. simultaneous two-wing absorption of all `K_L + K_R` internal Steiner-branch visitor groups
   `D_0, …, D_{K_L + K_R - 1}` under the `(1 / 32)` Shapley shared-payment bound, deleting every
   `⋃_{t < K_L + K_R} D t`-exclusive Steiner super-edge across **both** wings to exact load `0`
   and achieving strict potential drop
   `Φ(τ_abs) - Φ(σ_act) < -(3 / 8) * (∑_{t < K_L + K_R} |D t|) * walkEdgeCost W_mid`. -/
theorem scheduled_twoWing_steinerBranch_sharedPay_abandon_or_absorb
    {r : V} (hmulticast : ∀ p : Player, G.dst p = r)
    (E_base : Set (Sym2 V))
    (m : ℕ) (a : ℕ → Player)
    (hinj : ∀ ⦃x y : ℕ⦄, x < Fintype.card Player → y < Fintype.card Player →
      a x = a y → x = y)
    (Q_step : ∀ s : ℕ,
      G.graph.Walk (G.src (a (s % Fintype.card Player)))
        (G.src (a ((s + 1) % Fintype.card Player))))
    (hQ_base : ∀ s < m, ∀ e ∈ (Q_step s).edges, e ∈ E_base)
    (c_step : ℕ → ℝ)
    (hc_nn : ∀ s < m, 0 ≤ c_step s)
    (hc_one : ∀ s < m, 0 < c_step s → 1 ≤ c_step s)
    (hQ_cost : ∀ s < m, G.walkEdgeCost (Q_step s) ≤ c_step s)
    {α j₀ K_L K_R : ℕ} (hα : 2 ≤ α)
    (hKL_le : K_L ≤ j₀) (hjKR_le : j₀ + K_R ≤ m)
    (hK25 : 25 ≤ K_L + K_R) (hK_lt : K_L + K_R < Fintype.card Player)
    (hval_L : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α (j₀ - K_L) j₀)
    (hval_R : IsValidHarmonicRange
      ((range m).filter fun s ↦ 0 < c_step s)
      (fun s ↦ dyadicClass256 (c_step s)) α j₀ (j₀ + K_R))
    (σ_act : G.Profile)
    (hact_base : ∀ p : Player, p ≠ a (j₀ % Fintype.card Player) →
      ∀ e ∈ G.pathEdgeFinset (σ_act p), e ∈ E_base)
    {w v_head : V}
    (W_pre : G.graph.Walk (G.src (a (j₀ % Fintype.card Player))) w)
    (W_mid : G.graph.Walk w v_head)
    (P_suf : G.graph.Walk v_head (G.dst (a (j₀ % Fintype.card Player))))
    (hWpre_i : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hWmid_i : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hPsuf_i : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_act (a (j₀ % Fintype.card Player))))
    (hdisj_mid_suf : Disjoint W_mid.edges.toFinset P_suf.edges.toFinset)
    (hWmid_not_base : ∀ e ∈ W_mid.edges.toFinset, e ∉ E_base)
    (hmid_cls : (256 : ℝ) ^ α ≤ G.walkEdgeCost W_mid)
    (hpre_le : G.walkEdgeCost W_pre ≤ 2 * G.walkEdgeCost W_mid) :
    let n := Fintype.card Player
    let q_L : ℕ → Player := fun t ↦ a ((j₀ - 1 - t) % n)
    let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
    let q : ℕ → Player := twoWingAnchor q_L q_R K_L
    (∃ τ_ab : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
      (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
      G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
    (∃ σ_fr : G.Profile,
      G.BaseConfinedExcept E_base (a (j₀ % n)) σ_act σ_fr ∧
      G.IsBaseFrozenLocalMin E_base (a (j₀ % n)) σ_fr ∧
      G.rosenthalPotential σ_fr ≤ G.rosenthalPotential σ_act ∧
      ∀ (w_br : ℕ → V)
        (P_br_pre : ∀ t : ℕ, G.graph.Walk (G.src (q t)) (w_br t))
        (E_br_suf : ℕ → Finset (Sym2 V))
        (D : ℕ → Finset Player)
        (P_in : ∀ t < K_L + K_R, ∀ p ∈ D t, G.graph.Walk (G.src p) (w_br t)),
        (∀ t < K_L + K_R, 1 ≤ (D t).card) →
        (∀ ⦃t₁ t₂ : ℕ⦄, t₁ < K_L + K_R → t₂ < K_L + K_R → t₁ ≠ t₂ → Disjoint (D t₁) (D t₂)) →
        (∀ t < K_L + K_R, a (j₀ % n) ∉ D t) →
        (∀ t < K_L + K_R, (P_br_pre t).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr (q t))) →
        (∀ t < K_L + K_R,
          (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            (1 / 32 : ℝ) * G.walkEdgeCost W_mid) →
        (∀ t < K_L + K_R,
          G.pathEdgeFinset (σ_fr (q t)) ⊆ (P_br_pre t).edges.toFinset ∪ E_br_suf t) →
        (∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
          (P_in t ht p hp).edges.toFinset ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (_ : t < K_L + K_R) (p : Player) (_ : p ∈ D t),
          E_br_suf t ⊆ G.pathEdgeFinset (σ_fr p)) →
        (∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
          Disjoint (P_in t ht p hp).edges.toFinset (E_br_suf t)) →
        ∃ τ_abs : G.Profile,
          (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
            e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act (a (j₀ % n)))) ∧
          (∀ e : Sym2 V,
            (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K_L + K_R, p ∈ D t) →
            (∀ (t : ℕ) (ht : t < K_L + K_R) (p : Player) (hp : p ∈ D t),
              e ∉ (P_in t ht p hp).edges.toFinset) →
            (∀ t < K_L + K_R, e ∉ (P_br_pre t).edges.toFinset) →
            (∀ h < K_L, e ∉ (Q_step (j₀ - 1 - h)).edges.toFinset) →
            (∀ h < K_R, e ∉ (Q_step (j₀ + h)).edges.toFinset) →
            e ∉ W_pre.edges.toFinset →
            e ∉ W_mid.edges.toFinset →
            e ∉ P_suf.edges.toFinset →
            G.edgeLoad τ_abs e = 0) ∧
          G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
            -(3 / 8 : ℝ) * ((∑ t ∈ range (K_L + K_R), (D t).card : ℕ) : ℝ) *
              G.walkEdgeCost W_mid) := by
  let n : ℕ := Fintype.card Player
  let Ref := (range m).filter fun s ↦ 0 < c_step s
  let cls : ℕ → ℕ := fun s ↦ dyadicClass256 (c_step s)
  let i : Player := a (j₀ % n)
  let q_L : ℕ → Player := fun t ↦ a ((j₀ - 1 - t) % n)
  let q_R : ℕ → Player := fun u ↦ a (((j₀ + u) + 1) % n)
  let q : ℕ → Player := twoWingAnchor q_L q_R K_L
  have hcard : 0 < Fintype.card Player := by omega
  have hmod_ne_of_lt :
      ∀ {x y : ℕ}, x < y → y - x < Fintype.card Player →
        a (x % Fintype.card Player) ≠ a (y % Fintype.card Player) := by
    intro x y hxy hdiff heq
    have hmod := hinj (Nat.mod_lt _ hcard) (Nat.mod_lt _ hcard) heq
    have hd1 := Nat.div_add_mod y (Fintype.card Player)
    have hd2 := Nat.div_add_mod x (Fintype.card Player)
    rw [← hmod] at hd1
    have hle_div : x / Fintype.card Player ≤ y / Fintype.card Player :=
      Nat.div_le_div_right (Nat.le_of_lt hxy)
    rcases eq_or_lt_of_le hle_div with hdiv_eq | hdiv_lt
    · rw [← hdiv_eq] at hd1; omega
    · have hmul :
          Fintype.card Player * (x / Fintype.card Player + 1) ≤
            Fintype.card Player * (y / Fintype.card Player) :=
        Nat.mul_le_mul_left _ hdiv_lt
      have hexp :
          Fintype.card Player * (x / Fintype.card Player + 1) =
            Fintype.card Player * (x / Fintype.card Player) + Fintype.card Player := by ring
      omega
  have hqL_ne_i : ∀ t < K_L, q_L t ≠ i := by
    intro t ht
    exact hmod_ne_of_lt (by omega) (by omega)
  have hqR_ne_i : ∀ u < K_R, q_R u ≠ i := by
    intro u hu
    exact Ne.symm (hmod_ne_of_lt (by omega) (by omega))
  obtain ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, hsole_fr⟩ :=
    G.exists_isBaseFrozenLocalMin_preserving_soleUser E_base i σ_act hact_base
  have hother_base : ∀ p : Player, p ≠ i → ∀ e ∈ G.pathEdgeFinset (σ_fr p), e ∈ E_base :=
    hbc_fr.2
  have hload1_fr : ∀ e ∈ W_mid.edges.toFinset, G.edgeLoad σ_fr e = 1 :=
    fun e he ↦ hsole_fr e (hWmid_i he) (hWmid_not_base e he)
  have hWpre_fr : W_pre.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWpre_i
  have hWmid_fr : W_mid.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hWmid_i
  have hPsuf_fr : P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) := by
    rw [hbc_fr.1]; exact hPsuf_i
  have hstep_le_pow :
      ∀ {s : ℕ} (hsm : s < m) (hcls_s : ( s ∈ Ref → cls s + 2 ≤ α )),
        G.walkEdgeCost (Q_step s) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro s hsm hcls_s
    have h1 := hQ_cost s hsm
    by_cases hpos_s : 0 < c_step s
    · have href_s : s ∈ Ref := mem_filter.mpr ⟨mem_range.mpr hsm, hpos_s⟩
      have hcls2 := hcls_s href_s
      have hone_s : 1 ≤ c_step s := hc_one s hsm hpos_s
      have hlt_pow : c_step s < (256 : ℝ) ^ (cls s + 1) := (dyadicClass256_spec hone_s).2
      have hpow_le : (256 : ℝ) ^ (cls s + 1) ≤ (256 : ℝ) ^ (α - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_eq : (256 : ℝ) ^ (α - 1) = (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
        have hα1 : α = (α - 1) + 1 := by omega
        conv_rhs => rw [hα1, pow_succ]
        ring
      linarith
    · have hc0 : c_step s ≤ 0 := le_of_not_gt hpos_s
      have hpow_nn : (0 : ℝ) ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by positivity
      linarith
  -- Check left-neighbor solo abandonment (when `0 < K_L`) and right-neighbor solo abandonment (`0 < K_R`)!
  have hleft_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ t < K_L,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_L t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKL_pos : 0 < K_L
    · have hj0_pos : 1 ≤ j₀ := by omega
      have hidx_eq : ((j₀ - 1) + 1) = j₀ := by omega
      let W_nbL : G.graph.Walk (G.src i) (G.src (q_L 0)) :=
        (G.castDstWalk (congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) hidx_eq)
          (Q_step (j₀ - 1))).reverse
      have hWnbL_edges : W_nbL.edges.toFinset = (Q_step (j₀ - 1)).edges.toFinset := by
        ext e; simp [W_nbL, G.castDstWalk_edges, Walk.edges_reverse]
      have hWnbL_base : ∀ e ∈ W_nbL.edges, e ∈ E_base := by
        intro e he
        have hm := List.mem_toFinset.mp (hWnbL_edges ▸ List.mem_toFinset.mpr he)
        exact hQ_base (j₀ - 1) (by omega) e hm
      rcases G.solo_abandon_or_neighbor_payment_ge_tw hmulticast E_base (hqL_ne_i 0 hKL_pos)
          hother_base W_mid hWmid_not_base W_nbL hWnbL_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeL
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun t ht ↦ ?_
        have hWnbL_ec : G.walkEdgeCost W_nbL = G.walkEdgeCost (Q_step (j₀ - 1)) := by
          unfold walkEdgeCost; rw [hWnbL_edges]
        have hcostL : G.walkEdgeCost W_nbL ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          rw [hWnbL_ec]
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_L.2.1 (j₀ - 1) (mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, href⟩)
        have hval_subL : IsValidHarmonicRange Ref cls α (j₀ - 1 - t) (j₀ - 1) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (by omega) (by omega) hval_L
        have hne_frL :
            ∀ x ≤ (j₀ - 1) - (j₀ - 1 - t),
              a (((j₀ - 1 - t) + x) % Fintype.card Player) ≠ i := by
          intro x hx
          exact hmod_ne_of_lt (by omega) (by omega)
        have habsL :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ - 1 - t) (j_R := j₀ - 1) (by omega) (by omega) hne_frL hval_subL
        change |G.playerCost σ_fr (q_L t) - G.playerCost σ_fr (q_L 0)| ≤
          (256 : ℝ) ^ α / 32 at habsL
        linarith [(abs_le.mp habsL).1]
    · exact Or.inr fun t ht ↦ False.elim (by omega)
  rcases hleft_or_hom with hab_L | hhom_L
  · exact Or.inl hab_L
  have hright_or_hom :
      (∃ τ_ab : G.Profile,
        (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_ab p), e ∈ E_base) ∧
        (∀ e ∈ W_mid.edges.toFinset, G.edgeLoad τ_ab e = 0) ∧
        G.rosenthalPotential τ_ab < G.rosenthalPotential σ_act) ∨
      (∀ u < K_R,
        G.playerCost σ_fr i - G.playerCost σ_fr (q_R u) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    by_cases hKR_pos : 0 < K_R
    · let W_nbR : G.graph.Walk (G.src i) (G.src (q_R 0)) := Q_step j₀
      have hWnbR_base : ∀ e ∈ W_nbR.edges, e ∈ E_base :=
        fun e he ↦ hQ_base j₀ (by omega) e he
      rcases G.solo_abandon_or_neighbor_payment_ge_tw hmulticast E_base (hqR_ne_i 0 hKR_pos)
          hother_base W_mid hWmid_not_base W_nbR hWnbR_base with
        ⟨τ_ab, h1, h2, hlt⟩ | hgeR
      · exact Or.inl ⟨τ_ab, h1, h2, lt_of_lt_of_le hlt hpot_fr_le⟩
      · refine Or.inr fun u hu ↦ ?_
        have hcostR : G.walkEdgeCost W_nbR ≤ (1 / 256 : ℝ) * (256 : ℝ) ^ α := by
          refine hstep_le_pow (by omega) fun href ↦ ?_
          exact hval_R.2.1 j₀ (mem_inter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, href⟩)
        have hval_subR : IsValidHarmonicRange Ref cls α (j₀ + 1) ((j₀ + 1) + u) :=
          isValidHarmonicRange_sub Ref cls α (by omega) (Nat.le_add_right _ u) (by omega) hval_R
        have hne_frR :
            ∀ x ≤ ((j₀ + 1) + u) - (j₀ + 1),
              a (((j₀ + 1) + x) % Fintype.card Player) ≠ i := by
          intro x hx
          exact Ne.symm (hmod_ne_of_lt (by omega) (by omega))
        have habsR :=
          G.isBaseFrozenLocalMin_harmonicRange_playerCost_abs_sub_le_of_le hmulticast hcard
            hmin_fr m a hinj Q_step hQ_base c_step hc_nn hc_one hQ_cost
            (j_L := j₀ + 1) (j_R := (j₀ + 1) + u) (by omega) (by omega) hne_frR hval_subR
        have hqR_eq : a (((j₀ + 1) + u) % Fintype.card Player) = q_R u := by
          dsimp only [q_R]; congr 2; omega
        change |G.playerCost σ_fr (q_R 0) -
          G.playerCost σ_fr (a (((j₀ + 1) + u) % Fintype.card Player))| ≤
            (256 : ℝ) ^ α / 32 at habsR
        rw [hqR_eq] at habsR
        linarith [(abs_le.mp habsR).2]
    · exact Or.inr fun u hu ↦ False.elim (by omega)
  rcases hright_or_hom with hab_R | hhom_R
  · exact Or.inl hab_R
  -- Neither wing solo-abandoned, so ALL `K = K_L + K_R ≥ 25` anchors satisfy payment bound!
  refine Or.inr ⟨σ_fr, hbc_fr, hmin_fr, hpot_fr_le, ?_⟩
  let Q_L : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_L (h + 1)) (G.tourChainVertex i q_L h)
    | 0 =>
      if hj : 1 ≤ j₀ then
        G.castBothWalk_tw rfl
          (show G.src (a (((j₀ - 1) + 1) % Fintype.card Player)) = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) (by omega : (j₀ - 1) + 1 = j₀))
          (Q_step (j₀ - 1))
      else
        G.castBothWalk_tw rfl
          (show G.tourChainVertex i q_L 1 = G.tourChainVertex i q_L 0 from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player))) (by omega : j₀ - 1 - 0 = j₀))
          Walk.nil
    | h' + 1 =>
      if hj : h' + 1 < j₀ then
        G.castBothWalk_tw rfl
          (show G.src (a (((j₀ - 1 - (h' + 1)) + 1) % Fintype.card Player)) =
              G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player)))
              (by omega : (j₀ - 1 - (h' + 1)) + 1 = j₀ - 1 - h'))
          (Q_step (j₀ - 1 - (h' + 1)))
      else
        G.castBothWalk_tw rfl
          (show G.tourChainVertex i q_L (h' + 2) = G.tourChainVertex i q_L (h' + 1) from
            congrArg (fun x ↦ G.src (a (x % Fintype.card Player)))
              (by omega : j₀ - 1 - (h' + 1) = j₀ - 1 - h'))
          Walk.nil
  let Q_R : ∀ h : ℕ, G.graph.Walk (G.tourChainVertex i q_R (h + 1)) (G.tourChainVertex i q_R h)
    | 0 => (Q_step j₀).reverse
    | h' + 1 => (Q_step (j₀ + (h' + 1))).reverse
  have hQL_edges :
      ∀ h < K_L, (Q_L h).edges.toFinset = (Q_step (j₀ - 1 - h)).edges.toFinset := by
    intro h hh
    cases h with
    | zero =>
      have hj : 1 ≤ j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj), Nat.sub_zero]; erw [G.castBothWalk_edges_tw]; rfl
    | succ h' =>
      have hj : h' + 1 < j₀ := by omega
      dsimp only [Q_L]
      rw [dite_eq_left_of_eq_true (eq_true hj)]; erw [G.castBothWalk_edges_tw]; rfl
  have hQR_edges :
      ∀ h < K_R, (Q_R h).edges.toFinset = (Q_step (j₀ + h)).edges.toFinset := by
    intro h _
    have hrev_fs : ∀ {x y : V} (P : G.graph.Walk x y),
        P.reverse.edges.toFinset = P.edges.toFinset := by
      intro x y P; ext e; simp [Walk.edges_reverse]
    cases h with
    | zero => exact hrev_fs (Q_step j₀)
    | succ h' => exact hrev_fs (Q_step (j₀ + (h' + 1)))
  have hQL_cost :
      ∀ h < K_L, G.walkEdgeCost (Q_L h) = G.walkEdgeCost (Q_step (j₀ - 1 - h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQL_edges h hh]
  have hQR_cost :
      ∀ h < K_R, G.walkEdgeCost (Q_R h) = G.walkEdgeCost (Q_step (j₀ + h)) := by
    intro h hh; unfold walkEdgeCost; rw [hQR_edges h hh]
  have hQL_safe :
      ∀ h < K_L, ∀ e ∈ (Q_L h).edges,
        (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
    intro h hh e he
    have hmem : e ∈ (Q_step (j₀ - 1 - h)).edges :=
      List.mem_toFinset.mp ((hQL_edges h hh) ▸ List.mem_toFinset.mpr he)
    exact Or.inr (hQ_base (j₀ - 1 - h) (by omega) e hmem)
  have hQR_safe :
      ∀ h < K_R, ∀ e ∈ (Q_R h).edges,
        (∃ q' : Player, e ∈ G.pathEdgeFinset (σ_fr q')) ∨ e ∈ E_base := by
    intro h hh e he
    have hmem : e ∈ (Q_step (j₀ + h)).edges :=
      List.mem_toFinset.mp ((hQR_edges h hh) ▸ List.mem_toFinset.mpr he)
    exact Or.inr (hQ_base (j₀ + h) (by omega) e hmem)
  have hhom_q :
      ∀ t ∈ range (K_L + K_R),
        G.playerCost σ_fr i - G.playerCost σ_fr (q t) ≤ (9 / 256 : ℝ) * (256 : ℝ) ^ α := by
    intro t ht
    have ht_lt : t < K_L + K_R := mem_range.mp ht
    dsimp only [q, twoWingAnchor]
    by_cases htL : t < K_L
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htL)]
      exact hhom_L t htL
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htL h)]
      exact hhom_R (t - K_L) (by omega)
  intro w_br P_br_pre E_br_suf D P_in hD_pos hD_disj hi_not_D hbr_pre_sub hbr_pre_pay
    hqt_decomp hin_sub hsuf_sub hin_disj
  let K : ℕ := K_L + K_R
  let M : ℕ := ∑ t ∈ range K, (D t).card
  have hdst_all : ∀ t < K, ∀ p ∈ D t, G.dst p = G.dst i :=
    fun _ _ p _ ↦ (hmulticast p).trans (hmulticast i).symm
  let τ_abs := G.twoWingSteinerAbsorbProfile σ_fr W_pre W_mid P_suf K_L K_R q_L q_R Q_L Q_R
    w_br P_br_pre D hdst_all P_in
  have hconf := G.eoptConfined_twoWingSteinerAbsorbProfile E_base σ_fr W_pre W_mid P_suf
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre D hdst_all P_in
    hWpre_fr hWmid_fr hPsuf_fr hbr_pre_sub hin_sub hQL_safe hQR_safe
  have hτ_abs_supp :
      ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (τ_abs p),
        e ∈ E_base ∨ e ∈ G.pathEdgeFinset (σ_act i) := by
    intro p e he
    rcases hconf p e he with ⟨q', hq'⟩ | he_base
    · by_cases hqi : q' = i
      · subst hqi; rw [hbc_fr.1] at hq'; exact Or.inr hq'
      · exact Or.inl (hother_base q' hqi e hq')
    · exact Or.inl he_base
  have hτ_abs_zero :
      ∀ e : Sym2 V,
        (∀ p : Player, e ∈ G.pathEdgeFinset (σ_fr p) → ∃ t < K, p ∈ D t) →
        (∀ (t : ℕ) (ht : t < K) (p : Player) (hp : p ∈ D t),
          e ∉ (P_in t ht p hp).edges.toFinset) →
        (∀ t < K, e ∉ (P_br_pre t).edges.toFinset) →
        (∀ h < K_L, e ∉ (Q_step (j₀ - 1 - h)).edges.toFinset) →
        (∀ h < K_R, e ∉ (Q_step (j₀ + h)).edges.toFinset) →
        e ∉ W_pre.edges.toFinset →
        e ∉ W_mid.edges.toFinset →
        e ∉ P_suf.edges.toFinset →
        G.edgeLoad τ_abs e = 0 := by
    intro e hexcl hnin hnbr hnQL hnQR hnpre hnmid hnsuf
    exact G.twoWingSteinerAbsorb_edgeLoad_eq_zero σ_fr W_pre W_mid P_suf K_L K_R q_L q_R
      Q_L Q_R w_br P_br_pre D hdst_all P_in hexcl hnin hnbr
      (fun h hh ↦ by rw [hQL_edges h hh]; exact hnQL h hh)
      (fun h hh ↦ by rw [hQR_edges h hh]; exact hnQR h hh)
      hnpre hnmid hnsuf
  have habs := G.rosenthalPotential_twoWingSteinerSharedPayAbsorb_sub_le σ_fr W_pre W_mid P_suf
    K_L K_R q_L q_R Q_L Q_R w_br P_br_pre E_br_suf D hdst_all P_in hD_disj hi_not_D
    hWmid_fr hPsuf_fr hbr_pre_sub hqt_decomp hin_sub hsuf_sub hin_disj
  let S_pay : ℝ := ∑ e ∈ P_suf.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)
  have hpc_i_ge : G.walkEdgeCost W_mid + S_pay ≤ G.playerCost σ_fr i := by
    unfold ShapleyNetworkGame.playerCost
    have hun_sub :
        W_mid.edges.toFinset ∪ P_suf.edges.toFinset ⊆ G.pathEdgeFinset (σ_fr i) :=
      union_subset hWmid_fr hPsuf_fr
    have hle_u := sum_le_sum_of_subset_of_nonneg hun_sub
      (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg (G.edgeLoad σ_fr e)))
    rw [sum_union hdisj_mid_suf] at hle_u
    have hmid_eq :
        (∑ e ∈ W_mid.edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) =
          G.walkEdgeCost W_mid := by
      unfold ShapleyNetworkGame.walkEdgeCost
      refine sum_congr rfl fun e he ↦ ?_
      rw [hload1_fr e he, Nat.cast_one, div_one]
    rw [hmid_eq] at hle_u
    exact hle_u
  have hM_ge_K : K ≤ M := by
    calc K = ∑ _t ∈ range K, 1 := by rw [sum_const, card_range, smul_eq_mul, mul_one]
      _ ≤ ∑ t ∈ range K, (D t).card := sum_le_sum fun t ht ↦ hD_pos t (mem_range.mp ht)
  have hM_ge_25 : 25 ≤ M := le_trans hK25 hM_ge_K
  have hM_cast : (M : ℝ) = ∑ t ∈ range K, ((D t).card : ℝ) :=
    Nat.cast_sum (range K) (fun t ↦ (D t).card)
  have hM_split_cast :
      (M : ℝ) =
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) +
          ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) := by
    have hnat : M = (∑ t ∈ range K_L, (D t).card) + ∑ u ∈ range K_R, (D (K_L + u)).card :=
      sum_range_add (fun t ↦ (D t).card) K_L K_R
    exact_mod_cast hnat
  have hterm1 :
      (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) ≤
        (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
    have hpt :
        ∀ t ∈ range K,
          ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t)) ≤
            ((D t).card : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
      intro t ht
      have hh := hhom_q t ht
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    calc (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t)))
        ≤ ∑ t ∈ range K,
            ((D t).card : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) :=
          sum_le_sum hpt
      _ = (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_br :
      (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) ≤
        (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
    have hpt :
        ∀ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)) ≤
            ((D t).card : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
      intro t ht
      have hle := hbr_pre_pay t (mem_range.mp ht)
      have hDt_nn : (0 : ℝ) ≤ ((D t).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc (∑ t ∈ range K,
            (2 * ((D t).card : ℝ)) *
              (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ)))
        ≤ ∑ t ∈ range K, ((D t).card : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) :=
          sum_le_sum hpt
      _ = (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) := by
          rw [← sum_mul, ← hM_cast]
  have hterm_QL :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) ≤
        ((∑ t ∈ range K_L, (D t).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
    exact indexedWing_connector_cost_le_tw m c_step hc_nn hc_one (by omega) hval_L
      (fun h ↦ j₀ - 1 - h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ hh₁ hh₂ heq ↦ by omega)
      D (fun t ht ↦ hD_pos t (by omega))
      (fun h ↦ G.walkEdgeCost (Q_L h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQL_cost h hh]; exact hQ_cost (j₀ - 1 - h) (by omega))
  have hterm_QR :
      (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        ((∑ u ∈ range K_R, (D (K_L + u)).card : ℕ) : ℝ) * ((256 : ℝ) ^ α / 32) := by
    exact indexedWing_connector_cost_le_tw m c_step hc_nn hc_one hjKR_le hval_R
      (fun h ↦ j₀ + h)
      (fun h hh ↦ mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun h₁ h₂ _ _ heq ↦ by omega)
      (fun u ↦ D (K_L + u)) (fun u hu ↦ hD_pos (K_L + u) (by omega))
      (fun h ↦ G.walkEdgeCost (Q_R h))
      (fun h _ ↦ G.walkEdgeCost_nonneg _)
      (fun h hh ↦ by rw [hQR_cost h hh]; exact hQ_cost (j₀ + h) (by omega))
  have hterm_Q_both :
      (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) ≤
        (M : ℝ) * ((256 : ℝ) ^ α / 32) := by
    rw [hM_split_cast, add_mul]
    exact add_le_add hterm_QL hterm_QR
  have hterm_bridge :
      harmonicSum M * G.walkEdgeCost W_pre +
          (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid <
        (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by
    have hpre_mul :
        harmonicSum M * G.walkEdgeCost W_pre ≤
          (2 * harmonicSum M) * G.walkEdgeCost W_mid := by
      have hHM_nn : 0 ≤ harmonicSum M := harmonicSum_nonneg M
      calc harmonicSum M * G.walkEdgeCost W_pre
          ≤ harmonicSum M * (2 * G.walkEdgeCost W_mid) :=
            mul_le_mul_of_nonneg_left hpre_le hHM_nn
        _ = (2 * harmonicSum M) * G.walkEdgeCost W_mid := by ring
    have hamort := arbitrary_k_ge_25_bridge_amortization hM_ge_25
    have hWmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hstrict := mul_lt_mul_of_pos_right hamort hWmid_pos
    calc harmonicSum M * G.walkEdgeCost W_pre +
            (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid
        ≤ (2 * harmonicSum M + (harmonicSum (M + 1) - 1)) * G.walkEdgeCost W_mid := by
            linarith
      _ < ((M : ℝ) * (21 / 50 : ℝ)) * G.walkEdgeCost W_mid := hstrict
      _ = (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) := by ring
  have hdrop_act :
      G.rosenthalPotential τ_abs - G.rosenthalPotential σ_act <
        -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid := by
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := by
      have : 0 < M := by omega
      exact_mod_cast this
    have hpow_le_mid :
        (M : ℝ) * (256 : ℝ) ^ α ≤ (M : ℝ) * G.walkEdgeCost W_mid :=
      mul_le_mul_of_nonneg_left hmid_cls (le_of_lt hM_pos_r)
    have hWmid_pos : 0 < G.walkEdgeCost W_mid :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (256 : ℝ) ^ α) hmid_cls
    have hMW_pos : 0 < (M : ℝ) * G.walkEdgeCost W_mid := mul_pos hM_pos_r hWmid_pos
    have hcoef :
        (M : ℝ) * (-G.walkEdgeCost W_mid + (9 / 256 : ℝ) * (256 : ℝ) ^ α) +
          (M : ℝ) * ((1 / 16 : ℝ) * G.walkEdgeCost W_mid) +
          (M : ℝ) * ((256 : ℝ) ^ α / 32) +
          (M : ℝ) * ((21 / 50 : ℝ) * G.walkEdgeCost W_mid) =
        -(414 / 800 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) +
          (17 / 256 : ℝ) * ((M : ℝ) * (256 : ℝ) ^ α) := by ring
    have hrhs_eq :
        -(3 / 8 : ℝ) * (M : ℝ) * G.walkEdgeCost W_mid =
          -(3 / 8 : ℝ) * ((M : ℝ) * G.walkEdgeCost W_mid) := by ring
    change G.rosenthalPotential τ_abs - G.rosenthalPotential σ_fr ≤
      (∑ t ∈ range K, ((D t).card : ℝ) * (S_pay - G.playerCost σ_fr (q t))) +
        (∑ t ∈ range K,
          (2 * ((D t).card : ℝ)) *
            (∑ e ∈ (P_br_pre t).edges.toFinset, G.cost e / (G.edgeLoad σ_fr e : ℝ))) +
        (∑ h ∈ range K_L,
          harmonicSum (∑ t ∈ Ico h K_L, (D t).card) * G.walkEdgeCost (Q_L h)) +
        (∑ h ∈ range K_R,
          harmonicSum (∑ u ∈ Ico h K_R, (D (K_L + u)).card) * G.walkEdgeCost (Q_R h)) +
        harmonicSum M * G.walkEdgeCost W_pre +
        (harmonicSum (M + 1) - 1) * G.walkEdgeCost W_mid at habs
    linarith
  exact ⟨τ_abs, hτ_abs_supp, hτ_abs_zero, hdrop_act⟩

end ScheduledTwoWingSteinerAbsorption

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
