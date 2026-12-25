module

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import TruthMines.Results.OneDimDirichletSpectrum.RayExistence

/-!
# Supporting Ray Nonemptiness (`[52, +∞) ⊆ 𝒟`) and Improved Lower Bound `μ ≥ 6.011`

Completes the supporting Hall orbit limit extraction for `K_N · K_{N'}` (`N ≥ 7`, `N' ∈ {N, N + 1}`)
and realizes `[52, +∞) ⊆ dirichletSpectrum` purely to establish
`{ R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty` (avoiding `sInf ∅ = 0` vacuity without
assuming known sharper ray bounds from Ivanov 1982 or Lavrov `arXiv:2610.03787v1`, October 2026),
then combines `dirichletRaySet_nonempty` with `dirichletSpectrum_inter_Ioo_empty` to establish
`(6011 / 1000 : ℝ) ≤ dirichletRayOrigin`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.OneDimDirichletSpectrum

/-! ## Section 1: Orbit Progress, Contraction, and `K_N · K_{N'}` Product Realization -/

/-- Root node `⟨[], .s0⟩` of `K_N`. -/
def rootKN : KNNode := ⟨[], .s0⟩

lemma knLo_root (N : ℕ) : knLo N rootKN = (N : ℝ) + MF4⁻¹ := by
  simp [knLo, rootKN, stagePts, tailHi_four, evalCFWithTail]

lemma knHi_root (N : ℕ) : knHi N rootKN = (N : ℝ) + mF4⁻¹ := by
  simp [knHi, rootKN, stagePts, tailLo_one, evalCFWithTail]

lemma knRoot_gap_le_span {A B : ℕ} (hA : 7 ≤ A) (hB : 7 ≤ B) (hBA : B ≤ A + 1) :
    (knTree A hA).gap rootKN ≤ (knTree B hB).span rootKN := by
  obtain ⟨_, _, _, _, hMlo, hMhi, hmlo, hmhi⟩ := mF4_MF4_bounds
  have hAR : (7 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hBR : (7 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBAR : (B : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hBA
  have heven := kn_endpoints_even A rootKN rfl
  simp only [MultBridgeTree.gap, MultBridgeTree.span, knTree]
  rw [heven.2.2.2.1, heven.2.2.2.2.1, knLo_root B, knHi_root B]
  dsimp only [rootKN, stagePts, evalCFWithTail, tailLo, tailHi]
  push_cast
  have hden1 : 0 < (A : ℝ) + (2 + MF4⁻¹)⁻¹ := by positivity
  have hden2 : 0 < (B : ℝ) + MF4⁻¹ := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hu_hi : (1 + mF4⁻¹)⁻¹ < 55 / 100 := by
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
  have hv_lo : (45 / 100 : ℝ) < (2 + MF4⁻¹)⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by linarith)]; linarith
  have hv_pos : 0 < (2 + MF4⁻¹)⁻¹ := by positivity
  have hdiff1 : (1 + mF4⁻¹)⁻¹ - (2 + MF4⁻¹)⁻¹ ≤ 1 / 10 := by linarith
  have hdiff2 : (62 / 100 : ℝ) ≤ mF4⁻¹ - MF4⁻¹ := by linarith
  have h_id : ((A : ℝ) + (2 + MF4⁻¹)⁻¹) * ((B : ℝ) + mF4⁻¹) -
      ((A : ℝ) + (1 + mF4⁻¹)⁻¹) * ((B : ℝ) + MF4⁻¹) =
      (mF4⁻¹ - MF4⁻¹) * ((A : ℝ) + (2 + MF4⁻¹)⁻¹) -
      ((1 + mF4⁻¹)⁻¹ - (2 + MF4⁻¹)⁻¹) * ((B : ℝ) + MF4⁻¹) := by ring
  have hlhs : ((1 + mF4⁻¹)⁻¹ - (2 + MF4⁻¹)⁻¹) * ((B : ℝ) + MF4⁻¹) ≤
      (1 / 10) * ((A : ℝ) + 2) := by
    by_cases hnn : 0 ≤ (1 + mF4⁻¹)⁻¹ - (2 + MF4⁻¹)⁻¹
    · exact mul_le_mul hdiff1 (by linarith) (by positivity) (by norm_num)
    · have hneg : ((1 + mF4⁻¹)⁻¹ - (2 + MF4⁻¹)⁻¹) * ((B : ℝ) + MF4⁻¹) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) (by positivity)
      linarith
  have hrhs : (62 / 100) * (A : ℝ) ≤ (mF4⁻¹ - MF4⁻¹) * ((A : ℝ) + (2 + MF4⁻¹)⁻¹) :=
    mul_le_mul hdiff2 (by linarith) (by linarith) (by linarith)
  linarith

lemma kn_root_pairInv {N N' : ℕ} (hN : 7 ≤ N) (hNN' : N' = N ∨ N' = N + 1) {z : ℝ}
    (hz : z ∈ Set.Icc (((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹))
      (((N : ℝ) + mF4⁻¹) * ((N' : ℝ) + mF4⁻¹))) :
    MultBridgeTree.PairInv (knTree N hN) (knTree N' (by omega)) z rootKN rootKN := by
  have hN' : 7 ≤ N' := by omega
  refine ⟨by simp [knTree, knValid, rootKN], by simp [knTree, knValid, rootKN], ?_, ?_, ?_, ?_⟩
  · simp only [knTree, knLo_root]; exact hz.1
  · simp only [knTree, knHi_root]; exact hz.2
  · exact knRoot_gap_le_span hN hN' (by omega)
  · exact knRoot_gap_le_span hN' hN (by omega)

/-- Stage rank `0, 1, 2` for progress tracking. -/
def stageRank : KNStage → ℕ
  | .s0 => 0
  | .s1 => 1
  | .s2 => 2

/-- Integer progress measure `3 * ν.word.length + stageRank ν.stage`. -/
def knProg (ν : KNNode) : ℕ :=
  3 * ν.word.length + stageRank ν.stage

lemma stageRank_le_two (st : KNStage) : stageRank st ≤ 2 := by
  cases st <;> simp [stageRank]

lemma knProg_children (ν : KNNode) :
    knProg ν + 1 ≤ knProg (knLeft ν) ∧ knProg ν + 1 ≤ knProg (knRight ν) ∧
    ν.word <+: (knLeft ν).word ∧ ν.word <+: (knRight ν).word := by
  have hA : knProg ν + 1 ≤ knProg (pieceA ν) ∧ ν.word <+: (pieceA ν).word := by
    cases hst : ν.stage <;>
      (simp [knProg, pieceA, hst, stageRank]; try omega)
  have hB : knProg ν + 1 ≤ knProg (pieceB ν) ∧ ν.word <+: (pieceB ν).word := by
    cases hst : ν.stage <;>
      (simp [knProg, pieceB, hst, stageRank]; try omega)
  unfold knLeft knRight
  split_ifs
  · exact ⟨hB.1, hA.1, hB.2, hA.2⟩
  · exact ⟨hA.1, hB.1, hA.2, hB.2⟩

/-- Uniform tail-contraction estimate on `(N :: u)` for tails in `[1, 5]`. -/
lemma evalCFWithTail_N_dist_le (N : ℕ) {u : List ℕ} (hu : ∀ a ∈ u, 1 ≤ a ∧ a ≤ 4)
    {k : ℕ} (hk : 2 * k ≤ u.length) {s₁ s₂ : ℝ}
    (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ 5) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ 5) :
    |evalCFWithTail (N :: u) s₁ - evalCFWithTail (N :: u) s₂| ≤ 4 / (4 : ℝ) ^ k := by
  have hsplit : u = u.take (2 * k) ++ u.drop (2 * k) := (List.take_append_drop (2 * k) u).symm
  let u₁ := u.take (2 * k)
  let u₂ := u.drop (2 * k)
  have hu₁_len : u₁.length = 2 * k := by simp [u₁, hk]
  have hu₁_pos : ∀ a ∈ u₁, 1 ≤ a := fun a ha => (hu a (List.mem_of_mem_take ha)).1
  have hu₂_bounds : ∀ {s : ℝ}, 1 ≤ s ∧ s ≤ 5 →
      1 ≤ evalCFWithTail u₂ s ∧ evalCFWithTail u₂ s ≤ 5 := by
    intro s hs
    cases hdrop : u₂ with
    | nil => simpa [evalCFWithTail] using hs
    | cons d v =>
      have hd_mem : d ∈ u := by
        have : d ∈ u₂ := by simp [hdrop]
        exact List.mem_of_mem_drop this
      have hd := hu d hd_mem
      have hv_pos : ∀ a ∈ v, 1 ≤ a := by
        intro a ha
        have : a ∈ u₂ := by simp [hdrop, ha]
        exact (hu a (List.mem_of_mem_drop this)).1
      have hv1 : 1 ≤ evalCFWithTail v s := evalCFWithTail_ge_one v hv_pos hs.1
      simp only [evalCFWithTail]
      have hinv0 : (0 : ℝ) ≤ (evalCFWithTail v s)⁻¹ := inv_nonneg.mpr (by linarith)
      have hinv1 : (evalCFWithTail v s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.1
      have hd4 : (d : ℝ) ≤ 4 := by exact_mod_cast hd.2
      constructor <;> linarith
  have ht₁ := hu₂_bounds hs₁
  have ht₂ := hu₂_bounds hs₂
  have hu_contr : |evalCFWithTail u s₁ - evalCFWithTail u s₂| ≤ 4 / (4 : ℝ) ^ k := by
    rw [hsplit, evalCFWithTail_append, evalCFWithTail_append]
    have hc := evalCFWithTail_contraction_even k u₁ hu₁_len hu₁_pos ht₁.1 ht₂.1
    have hdiff : |evalCFWithTail u₂ s₁ - evalCFWithTail u₂ s₂| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    exact le_trans hc (div_le_div_of_nonneg_right hdiff (by positivity))
  have hv₁ : 1 ≤ evalCFWithTail u s₁ :=
    evalCFWithTail_ge_one u (fun a ha => (hu a ha).1) hs₁.1
  have hv₂ : 1 ≤ evalCFWithTail u s₂ :=
    evalCFWithTail_ge_one u (fun a ha => (hu a ha).1) hs₂.1
  have hstep : |evalCFWithTail (N :: u) s₁ - evalCFWithTail (N :: u) s₂| ≤
      |evalCFWithTail u s₁ - evalCFWithTail u s₂| := by
    simp only [evalCFWithTail]
    have hsub : ((N : ℝ) + (evalCFWithTail u s₁)⁻¹) - ((N : ℝ) + (evalCFWithTail u s₂)⁻¹) =
        (evalCFWithTail u s₂ - evalCFWithTail u s₁) /
        (evalCFWithTail u s₁ * evalCFWithTail u s₂) := by
      field_simp
      ring
    have hden_pos : 0 < evalCFWithTail u s₁ * evalCFWithTail u s₂ := by nlinarith
    have hden1 : 1 ≤ evalCFWithTail u s₁ * evalCFWithTail u s₂ := by nlinarith
    rw [hsub, abs_div, abs_sub_comm, abs_of_pos hden_pos]
    exact div_le_self (abs_nonneg _) hden1
  exact le_trans hstep hu_contr

lemma knHi_sub_knLo_le (N : ℕ) {ν : KNNode} (hν : knValid ν) {k : ℕ}
    (hk : 2 * k ≤ ν.word.length) :
    knHi N ν - knLo N ν ≤ 4 / (4 : ℝ) ^ k := by
  have hpts := stagePts_bounds ν.stage
  have hMF4 : MF4 ≤ 5 := le_of_lt (lt_trans mF4_MF4_bounds.2.2.2.1 (by norm_num))
  have hs0 : 1 ≤ (stagePts ν.stage).1 ∧ (stagePts ν.stage).1 ≤ 5 := by
    refine ⟨le_of_lt hpts.1, ?_⟩
    linarith [hpts.2.1, hpts.2.2.1, hpts.2.2.2.1, hpts.2.2.2.2.1]
  have hs3 : 1 ≤ (stagePts ν.stage).2.2.2 ∧ (stagePts ν.stage).2.2.2 ≤ 5 := by
    rw [hpts.2.2.2.2.1]
    exact ⟨le_of_lt (lt_trans (by norm_num) mF4_MF4_bounds.2.2.1), hMF4⟩
  cases hpar : (ν.word.length % 2 == 0)
  · have hend := kn_endpoints_odd N ν hpar
    rw [hend.1, hend.2.1]
    exact le_trans (le_abs_self _) (evalCFWithTail_N_dist_le N hν hk hs3 hs0)
  · have hend := kn_endpoints_even N ν hpar
    rw [hend.1, hend.2.1]
    exact le_trans (le_abs_self _) (evalCFWithTail_N_dist_le N hν hk hs0 hs3)

/-- Iterative Hall orbit starting from `(rootKN, rootKN)`. -/
noncomputable def hallOrbit (T₁ T₂ : MultBridgeTree KNNode) (z : ℝ) : ℕ → KNNode × KNNode
  | 0 => (rootKN, rootKN)
  | t + 1 => MultBridgeTree.hallStep T₁ T₂ z (hallOrbit T₁ T₂ z t)

lemma hallOrbit_inv {T₁ T₂ : MultBridgeTree KNNode} {z : ℝ}
    (h0 : MultBridgeTree.PairInv T₁ T₂ z rootKN rootKN) (t : ℕ) :
    MultBridgeTree.PairInv T₁ T₂ z (hallOrbit T₁ T₂ z t).1 (hallOrbit T₁ T₂ z t).2 := by
  induction t with
  | zero => exact h0
  | succ t ih => exact MultBridgeTree.hallStep_preserves T₁ T₂ ih

lemma hallOrbit_step_props {N N' : ℕ} (hN : 7 ≤ N) (hN' : 7 ≤ N') (z : ℝ) (t : ℕ) :
    let T₁ := knTree N hN
    let T₂ := knTree N' hN'
    let cur := hallOrbit T₁ T₂ z t
    let nxt := hallOrbit T₁ T₂ z (t + 1)
    ((T₂.gap cur.2 ≤ T₁.gap cur.1 ∧ knProg cur.1 + 1 ≤ knProg nxt.1 ∧ nxt.2 = cur.2) ∨
     (T₁.gap cur.1 < T₂.gap cur.2 ∧ nxt.1 = cur.1 ∧ knProg cur.2 + 1 ≤ knProg nxt.2)) ∧
    cur.1.word <+: nxt.1.word ∧ cur.2.word <+: nxt.2.word ∧
    knProg cur.1 ≤ knProg nxt.1 ∧ knProg cur.2 ≤ knProg nxt.2 := by
  dsimp only [hallOrbit, MultBridgeTree.hallStep]
  set T₁ := knTree N hN
  set T₂ := knTree N' hN'
  set cur := hallOrbit T₁ T₂ z t
  have hc1 := knProg_children cur.1
  have hc2 := knProg_children cur.2
  split_ifs with hcmp h1 h2
  · refine ⟨Or.inl ⟨hcmp, hc1.1, rfl⟩, hc1.2.2.1, List.prefix_rfl, Nat.le_of_succ_le hc1.1, le_rfl⟩
  · refine ⟨Or.inl ⟨hcmp, hc1.2.1, rfl⟩, hc1.2.2.2, List.prefix_rfl, Nat.le_of_succ_le hc1.2.1, le_rfl⟩
  · have hlt : T₁.gap cur.1 < T₂.gap cur.2 := lt_of_not_ge hcmp
    refine ⟨Or.inr ⟨hlt, rfl, hc2.1⟩, List.prefix_rfl, hc2.2.2.1, le_rfl, Nat.le_of_succ_le hc2.1⟩
  · have hlt : T₁.gap cur.1 < T₂.gap cur.2 := lt_of_not_ge hcmp
    refine ⟨Or.inr ⟨hlt, rfl, hc2.2.1⟩, List.prefix_rfl, hc2.2.2.2, le_rfl, Nat.le_of_succ_le hc2.2.1⟩

lemma stabilize_of_bounded_step {X : Type*} (f : ℕ → X) (prog : X → ℕ)
    (hstep : ∀ t, f (t + 1) = f t ∨ prog (f t) + 1 ≤ prog (f (t + 1)))
    {P : ℕ} (hbdd : ∀ t, prog (f t) ≤ P) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  have hmono : ∀ {t₁ t₂}, t₁ ≤ t₂ → prog (f t₁) ≤ prog (f t₂) := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rcases hstep m with heq | hinc
      · rw [heq]; exact ih
      · exact le_trans ih (Nat.le_of_succ_le hinc)
  have haux : ∀ rem t₀, P - prog (f t₀) ≤ rem → ∃ T, ∀ t ≥ T, f t = f T := by
    intro rem
    induction rem with
    | zero =>
      intro t₀ hrem
      refine ⟨t₀, fun t ht => ?_⟩
      induction ht with
      | refl => rfl
      | @step m hm ih =>
        rcases hstep m with heq | hinc
        · rw [heq, ih]
        · have h1 := hmono hm
          have h2 := hbdd (m + 1)
          omega
    | succ rem ih =>
      intro t₀ hrem
      by_cases hall : ∀ t ≥ t₀, f (t + 1) = f t
      · refine ⟨t₀, fun t ht => ?_⟩
        induction ht with
        | refl => rfl
        | @step m hm ihm => rw [hall m hm, ihm]
      · obtain ⟨t₁, h1⟩ := Classical.not_forall.mp hall
        have ht₁ : t₀ ≤ t₁ := by
          by_contra hnot
          exact h1 fun h => absurd h hnot
        have hne : f (t₁ + 1) ≠ f t₁ := fun heq => h1 fun _ => heq
        rcases hstep t₁ with heq | hinc
        · exact absurd heq hne
        · have hm0 := hmono ht₁
          exact ih (t₁ + 1) (by omega)
  exact haux P 0 (Nat.sub_le _ _)

lemma hallOrbit_prog_unbounded {N N' : ℕ} (hN : 7 ≤ N) (hN' : 7 ≤ N') {z : ℝ}
    (h0 : MultBridgeTree.PairInv (knTree N hN) (knTree N' hN') z rootKN rootKN) (P : ℕ) :
    (∃ t, P ≤ knProg (hallOrbit (knTree N hN) (knTree N' hN') z t).1) ∧
    (∃ t, P ≤ knProg (hallOrbit (knTree N hN) (knTree N' hN') z t).2) := by
  set T₁ := knTree N hN
  set T₂ := knTree N' hN'
  set orb := hallOrbit T₁ T₂ z
  constructor
  · by_contra hnot
    have hbdd : ∀ t, knProg (orb t).1 ≤ P := fun t => by
      by_contra hgt; exact hnot ⟨t, by omega⟩
    have hstep1 : ∀ t, (orb (t + 1)).1 = (orb t).1 ∨
        knProg (orb t).1 + 1 ≤ knProg (orb (t + 1)).1 := by
      intro t
      rcases (hallOrbit_step_props hN hN' z t).1 with ⟨_, hinc, _⟩ | ⟨_, heq, _⟩
      · exact Or.inr hinc
      · exact Or.inl heq
    obtain ⟨T, hT⟩ := stabilize_of_bounded_step (fun t => (orb t).1) knProg hstep1 hbdd
    have hbranch2 : ∀ r, T₁.gap (orb T).1 < T₂.gap (orb (T + r)).2 ∧
        knProg (orb (T + r)).2 + 1 ≤ knProg (orb (T + r + 1)).2 := by
      intro r
      have heq1 : (orb (T + r)).1 = (orb T).1 := hT (T + r) (by omega)
      have heq2 : (orb (T + r + 1)).1 = (orb T).1 := hT (T + r + 1) (by omega)
      rcases (hallOrbit_step_props hN hN' z (T + r)).1 with ⟨_, hinc, _⟩ | ⟨hlt, _, hinc2⟩
      · rw [heq1, heq2] at hinc; omega
      · rw [heq1] at hlt; exact ⟨hlt, hinc2⟩
    have hprog2 : ∀ r, r ≤ knProg (orb (T + r)).2 := by
      intro r
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have hinc := (hbranch2 r).2
        have hs : T + (r + 1) = T + r + 1 := by omega
        rw [hs]; omega
    have hinvT := hallOrbit_inv h0 T
    have hgap_gt1 : 1 < T₁.gap (orb T).1 := T₁.one_lt_gap hinvT.1
    have hN'R : (7 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'
    have hε : 0 < (T₁.gap (orb T).1 - 1) * (N' : ℝ) := mul_pos (by linarith) (by linarith)
    have hpow : Filter.Tendsto (fun k : ℕ => 4 * ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 4
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨K, hK⟩ := hpow ((T₁.gap (orb T).1 - 1) * (N' : ℝ)) hε
    have hK' := hK K le_rfl
    simp only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 4 * (1 / 4 : ℝ) ^ K)] at hK'
    have hdiv_eq : 4 * ((1 / 4 : ℝ) ^ K) = 4 / (4 : ℝ) ^ K := by
      rw [one_div_pow]; ring
    rw [hdiv_eq] at hK'
    let r := 6 * K + 3
    have hr_prog := hprog2 r
    have hrank := stageRank_le_two (orb (T + r)).2.stage
    have hlen2K : 2 * K ≤ (orb (T + r)).2.word.length := by
      simp only [knProg] at hr_prog
      omega
    have hinvTr := hallOrbit_inv h0 (T + r)
    have hdiam := knHi_sub_knLo_le N' hinvTr.2.1 hlen2K
    have hlo_ge : (N' : ℝ) ≤ knLo N' (orb (T + r)).2 :=
      (kn_order_and_box hN' hinvTr.2.1).1
    have hspan_lt : T₂.span (orb (T + r)).2 < T₁.gap (orb T).1 := by
      simp only [MultBridgeTree.span, T₂, knTree]
      rw [div_lt_iff₀ (by linarith)]
      have hmul : (T₁.gap (orb T).1 - 1) * (N' : ℝ) ≤
          (T₁.gap (orb T).1 - 1) * knLo N' (orb (T + r)).2 :=
        mul_le_mul_of_nonneg_left hlo_ge (by linarith)
      linarith
    have hgap_le := T₂.gap_le_span hinvTr.2.1
    linarith [(hbranch2 r).1]
  · by_contra hnot
    have hbdd : ∀ t, knProg (orb t).2 ≤ P := fun t => by
      by_contra hgt; exact hnot ⟨t, by omega⟩
    have hstep2 : ∀ t, (orb (t + 1)).2 = (orb t).2 ∨
        knProg (orb t).2 + 1 ≤ knProg (orb (t + 1)).2 := by
      intro t
      rcases (hallOrbit_step_props hN hN' z t).1 with ⟨_, _, heq⟩ | ⟨_, _, hinc⟩
      · exact Or.inl heq
      · exact Or.inr hinc
    obtain ⟨T, hT⟩ := stabilize_of_bounded_step (fun t => (orb t).2) knProg hstep2 hbdd
    have hbranch1 : ∀ r, T₂.gap (orb T).2 ≤ T₁.gap (orb (T + r)).1 ∧
        knProg (orb (T + r)).1 + 1 ≤ knProg (orb (T + r + 1)).1 := by
      intro r
      have heq1 : (orb (T + r)).2 = (orb T).2 := hT (T + r) (by omega)
      have heq2 : (orb (T + r + 1)).2 = (orb T).2 := hT (T + r + 1) (by omega)
      rcases (hallOrbit_step_props hN hN' z (T + r)).1 with ⟨hle, hinc1, _⟩ | ⟨_, _, hinc2⟩
      · rw [heq1] at hle; exact ⟨hle, hinc1⟩
      · rw [heq1, heq2] at hinc2; omega
    have hprog1 : ∀ r, r ≤ knProg (orb (T + r)).1 := by
      intro r
      induction r with
      | zero => exact Nat.zero_le _
      | succ r ih =>
        have hinc := (hbranch1 r).2
        have hs : T + (r + 1) = T + r + 1 := by omega
        rw [hs]; omega
    have hinvT := hallOrbit_inv h0 T
    have hgap_gt1 : 1 < T₂.gap (orb T).2 := T₂.one_lt_gap hinvT.2.1
    have hNR : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hε : 0 < (T₂.gap (orb T).2 - 1) * (N : ℝ) := mul_pos (by linarith) (by linarith)
    have hpow : Filter.Tendsto (fun k : ℕ => 4 * ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 4
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨K, hK⟩ := hpow ((T₂.gap (orb T).2 - 1) * (N : ℝ)) hε
    have hK' := hK K le_rfl
    simp only [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 4 * (1 / 4 : ℝ) ^ K)] at hK'
    have hdiv_eq : 4 * ((1 / 4 : ℝ) ^ K) = 4 / (4 : ℝ) ^ K := by
      rw [one_div_pow]; ring
    rw [hdiv_eq] at hK'
    let r := 6 * K + 3
    have hr_prog := hprog1 r
    have hrank := stageRank_le_two (orb (T + r)).1.stage
    have hlen2K : 2 * K ≤ (orb (T + r)).1.word.length := by
      simp only [knProg] at hr_prog
      omega
    have hinvTr := hallOrbit_inv h0 (T + r)
    have hdiam := knHi_sub_knLo_le N hinvTr.1 hlen2K
    have hlo_ge : (N : ℝ) ≤ knLo N (orb (T + r)).1 :=
      (kn_order_and_box hN hinvTr.1).1
    have hspan_lt : T₁.span (orb (T + r)).1 < T₂.gap (orb T).2 := by
      simp only [MultBridgeTree.span, T₁, knTree]
      rw [div_lt_iff₀ (by linarith)]
      have hmul : (T₂.gap (orb T).2 - 1) * (N : ℝ) ≤
          (T₂.gap (orb T).2 - 1) * knLo N (orb (T + r)).1 :=
        mul_le_mul_of_nonneg_left hlo_ge (by linarith)
      linarith
    have hgap_le := T₁.gap_le_span hinvTr.1
    linarith [(hbranch1 r).1]

lemma extractSeq_of_prefix_chain (u : ℕ → List ℕ)
    (hstep : ∀ t, u t <+: u (t + 1))
    (hvalid : ∀ t a, a ∈ u t → 1 ≤ a ∧ a ≤ 4)
    (hunb : ∀ k, ∃ t, k < (u t).length) :
    ∃ b : ℕ → ℕ, (∀ k, 1 ≤ b k ∧ b k ≤ 4) ∧
      ∀ t, u t = (List.range (u t).length).map b := by
  have hpref : ∀ {t₁ t₂}, t₁ ≤ t₂ → u t₁ <+: u t₂ := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact List.prefix_rfl
    | @step m _ ih => exact ih.trans (hstep m)
  let tb : ℕ → ℕ := fun k => Classical.choose (hunb k)
  have htb : ∀ k, k < (u (tb k)).length := fun k => Classical.choose_spec (hunb k)
  let b : ℕ → ℕ := fun k => (u (tb k))[k]'(htb k)
  refine ⟨b, fun k => hvalid (tb k) (b k) (List.getElem_mem _), fun t => ?_⟩
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_range]
    let M := max t (tb k)
    have hp1 : u t <+: u M := hpref (Nat.le_max_left t (tb k))
    have hp2 : u (tb k) <+: u M := hpref (Nat.le_max_right t (tb k))
    rw [hp1.getElem hk1, ← hp2.getElem (htb k)]

lemma cfSeqVal_eq_evalCFWithTail_prefix {seq : ℕ → ℕ} (hseq : ∀ k, 1 ≤ seq k) (L : ℕ) :
    cfSeqVal seq 0 = evalCFWithTail ((List.range L).map seq) (cfSeqVal seq L) := by
  induction L with
  | zero => simp [evalCFWithTail]
  | succ L ih =>
    rw [ih, cfSeqVal_step hseq L, List.range_succ, List.map_append, List.map_singleton,
      evalCFWithTail_append]
    rfl

/-- **Multiplicative Hall Product Realization for `K_N · K_{N'}` (`N ≥ 7`, `N' ∈ {N, N + 1}`)**:
Every `z ∈ [(N + MF4⁻¹)(N' + MF4⁻¹), (N + mF4⁻¹)(N' + mF4⁻¹)]` factors as
`cfSeqVal (N :: b) 0 * cfSeqVal (N' :: c) 0` for digit sequences `b, c : ℕ → {1, 2, 3, 4}`. -/
theorem exists_KN_mul_KN' {N N' : ℕ} (hN : 7 ≤ N) (hNN' : N' = N ∨ N' = N + 1)
    {z : ℝ} (hz : z ∈ Set.Icc (((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹))
      (((N : ℝ) + mF4⁻¹) * ((N' : ℝ) + mF4⁻¹))) :
    ∃ (b c : ℕ → ℕ),
      (∀ k, 1 ≤ b k ∧ b k ≤ 4) ∧
      (∀ k, 1 ≤ c k ∧ c k ≤ 4) ∧
      cfSeqVal (fun k => Nat.casesOn k N b) 0 *
        cfSeqVal (fun k => Nat.casesOn k N' c) 0 = z := by
  have hN' : 7 ≤ N' := by omega
  have h0 : MultBridgeTree.PairInv (knTree N hN) (knTree N' hN') z rootKN rootKN :=
    kn_root_pairInv hN hNN' hz
  set T₁ := knTree N hN
  set T₂ := knTree N' hN'
  set orb := hallOrbit T₁ T₂ z
  have hunb1 : ∀ k, ∃ t, k < (orb t).1.word.length := by
    intro k
    obtain ⟨t, ht⟩ := (hallOrbit_prog_unbounded hN hN' h0 (3 * k + 3)).1
    have hr := stageRank_le_two (hallOrbit (knTree N hN) (knTree N' hN') z t).1.stage
    simp only [knProg] at ht
    refine ⟨t, ?_⟩
    dsimp only [orb, T₁, T₂]
    omega
  have hunb2 : ∀ k, ∃ t, k < (orb t).2.word.length := by
    intro k
    obtain ⟨t, ht⟩ := (hallOrbit_prog_unbounded hN hN' h0 (3 * k + 3)).2
    have hr := stageRank_le_two (hallOrbit (knTree N hN) (knTree N' hN') z t).2.stage
    simp only [knProg] at ht
    refine ⟨t, ?_⟩
    dsimp only [orb, T₁, T₂]
    omega
  obtain ⟨b, hb, hu1⟩ := extractSeq_of_prefix_chain (fun t => (orb t).1.word)
    (fun t => (hallOrbit_step_props hN hN' z t).2.1)
    (fun t => (hallOrbit_inv h0 t).1) hunb1
  obtain ⟨c, hc, hu2⟩ := extractSeq_of_prefix_chain (fun t => (orb t).2.word)
    (fun t => (hallOrbit_step_props hN hN' z t).2.2.1)
    (fun t => (hallOrbit_inv h0 t).2.1) hunb2
  let seqX : ℕ → ℕ := fun k => Nat.casesOn k N b
  let seqY : ℕ → ℕ := fun k => Nat.casesOn k N' c
  have hseqX : ∀ k, 1 ≤ seqX k := by
    intro k; cases k with | zero => dsimp [seqX]; omega | succ k => exact (hb k).1
  have hseqY : ∀ k, 1 ≤ seqY k := by
    intro k; cases k with | zero => dsimp [seqY]; omega | succ k => exact (hc k).1
  refine ⟨b, c, hb, hc, ?_⟩
  set x := cfSeqVal seqX 0
  set y := cfSeqVal seqY 0
  have hlen_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ →
      (orb t₁).1.word.length ≤ (orb t₂).1.word.length ∧
      (orb t₁).2.word.length ≤ (orb t₂).2.word.length := by
    intro t₁ t₂ hle
    induction hle with
    | refl => exact ⟨le_rfl, le_rfl⟩
    | @step m _ ih =>
      have hp := hallOrbit_step_props hN hN' z m
      exact ⟨le_trans ih.1 hp.2.1.length_le, le_trans ih.2 hp.2.2.1.length_le⟩
  have herr_bound : ∀ K : ℕ, |x * y - z| ≤ (((N : ℝ) + (N' : ℝ) + 2) * 4) / (4 : ℝ) ^ K := by
    intro K
    obtain ⟨t₁, ht₁⟩ := hunb1 (2 * K)
    obtain ⟨t₂, ht₂⟩ := hunb2 (2 * K)
    let t := max t₁ t₂
    have hk1 : 2 * K ≤ (orb t).1.word.length :=
      le_of_lt (lt_of_lt_of_le ht₁ (hlen_mono (Nat.le_max_left t₁ t₂)).1)
    have hk2 : 2 * K ≤ (orb t).2.word.length :=
      le_of_lt (lt_of_lt_of_le ht₂ (hlen_mono (Nat.le_max_right t₁ t₂)).2)
    have hinvt := hallOrbit_inv h0 t
    have hx_eq : x = evalCFWithTail (N :: (orb t).1.word)
        (cfSeqVal seqX ((orb t).1.word.length + 1)) := by
      have hp := cfSeqVal_eq_evalCFWithTail_prefix hseqX ((orb t).1.word.length + 1)
      have hmap : (List.range ((orb t).1.word.length + 1)).map seqX = N :: (orb t).1.word := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        conv_rhs => rw [hu1 t]
        rfl
      rwa [hmap] at hp
    have hy_eq : y = evalCFWithTail (N' :: (orb t).2.word)
        (cfSeqVal seqY ((orb t).2.word.length + 1)) := by
      have hp := cfSeqVal_eq_evalCFWithTail_prefix hseqY ((orb t).2.word.length + 1)
      have hmap : (List.range ((orb t).2.word.length + 1)).map seqY = N' :: (orb t).2.word := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        conv_rhs => rw [hu2 t]
        rfl
      rwa [hmap] at hp
    have htailX : 1 ≤ cfSeqVal seqX ((orb t).1.word.length + 1) ∧
        cfSeqVal seqX ((orb t).1.word.length + 1) ≤ 5 := by
      have hvb := cfSeqVal_bounds hseqX ((orb t).1.word.length + 1)
      have hbk := hb (orb t).1.word.length
      dsimp only [seqX] at hvb
      have hb1 : (1 : ℝ) ≤ (b (orb t).1.word.length : ℝ) := by exact_mod_cast hbk.1
      have hb4 : (b (orb t).1.word.length : ℝ) ≤ 4 := by exact_mod_cast hbk.2
      constructor <;> linarith
    have htailY : 1 ≤ cfSeqVal seqY ((orb t).2.word.length + 1) ∧
        cfSeqVal seqY ((orb t).2.word.length + 1) ≤ 5 := by
      have hvb := cfSeqVal_bounds hseqY ((orb t).2.word.length + 1)
      have hck := hc (orb t).2.word.length
      dsimp only [seqY] at hvb
      have hc1 : (1 : ℝ) ≤ (c (orb t).2.word.length : ℝ) := by exact_mod_cast hck.1
      have hc4 : (c (orb t).2.word.length : ℝ) ≤ 4 := by exact_mod_cast hck.2
      constructor <;> linarith
    have hMF4 : MF4 ≤ 5 := le_of_lt (lt_trans mF4_MF4_bounds.2.2.2.1 (by norm_num))
    have hpts1 := stagePts_bounds (orb t).1.stage
    have hs1_lo : 1 ≤ (stagePts (orb t).1.stage).1 ∧ (stagePts (orb t).1.stage).1 ≤ 5 :=
      ⟨le_of_lt hpts1.1, by linarith [hpts1.2.1, hpts1.2.2.1, hpts1.2.2.2.1, hpts1.2.2.2.2.1]⟩
    have hs1_hi : 1 ≤ (stagePts (orb t).1.stage).2.2.2 ∧ (stagePts (orb t).1.stage).2.2.2 ≤ 5 := by
      rw [hpts1.2.2.2.2.1]; exact ⟨le_of_lt (lt_trans (by norm_num) mF4_MF4_bounds.2.2.1), hMF4⟩
    have hpts2 := stagePts_bounds (orb t).2.stage
    have hs2_lo : 1 ≤ (stagePts (orb t).2.stage).1 ∧ (stagePts (orb t).2.stage).1 ≤ 5 :=
      ⟨le_of_lt hpts2.1, by linarith [hpts2.2.1, hpts2.2.2.1, hpts2.2.2.2.1, hpts2.2.2.2.2.1]⟩
    have hs2_hi : 1 ≤ (stagePts (orb t).2.stage).2.2.2 ∧ (stagePts (orb t).2.stage).2.2.2 ≤ 5 := by
      rw [hpts2.2.2.2.2.1]; exact ⟨le_of_lt (lt_trans (by norm_num) mF4_MF4_bounds.2.2.1), hMF4⟩
    have hx_dist : |x - knLo N (orb t).1| ≤ 4 / (4 : ℝ) ^ K ∧
        |x - knHi N (orb t).1| ≤ 4 / (4 : ℝ) ^ K := by
      rw [hx_eq]
      cases hpar : ((orb t).1.word.length % 2 == 0)
      · have hend := kn_endpoints_odd N (orb t).1 hpar
        rw [hend.1, hend.2.1]
        exact ⟨evalCFWithTail_N_dist_le N hinvt.1 hk1 htailX hs1_lo,
          evalCFWithTail_N_dist_le N hinvt.1 hk1 htailX hs1_hi⟩
      · have hend := kn_endpoints_even N (orb t).1 hpar
        rw [hend.1, hend.2.1]
        exact ⟨evalCFWithTail_N_dist_le N hinvt.1 hk1 htailX hs1_hi,
          evalCFWithTail_N_dist_le N hinvt.1 hk1 htailX hs1_lo⟩
    have hy_dist : |y - knLo N' (orb t).2| ≤ 4 / (4 : ℝ) ^ K ∧
        |y - knHi N' (orb t).2| ≤ 4 / (4 : ℝ) ^ K := by
      rw [hy_eq]
      cases hpar : ((orb t).2.word.length % 2 == 0)
      · have hend := kn_endpoints_odd N' (orb t).2 hpar
        rw [hend.1, hend.2.1]
        exact ⟨evalCFWithTail_N_dist_le N' hinvt.2.1 hk2 htailY hs2_lo,
          evalCFWithTail_N_dist_le N' hinvt.2.1 hk2 htailY hs2_hi⟩
      · have hend := kn_endpoints_even N' (orb t).2 hpar
        rw [hend.1, hend.2.1]
        exact ⟨evalCFWithTail_N_dist_le N' hinvt.2.1 hk2 htailY hs2_hi,
          evalCFWithTail_N_dist_le N' hinvt.2.1 hk2 htailY hs2_lo⟩
    have hx_box := cfSeqVal_bounds hseqX 0
    have hob1 := kn_order_and_box hN hinvt.1
    have hob2 := kn_order_and_box hN' hinvt.2.1
    dsimp only [seqX] at hx_box
    have hx_pos : 0 ≤ x := by linarith
    have hx_hi : x ≤ (N : ℝ) + 1 := hx_box.2
    have hlo2_pos : 0 ≤ knLo N' (orb t).2 := by linarith [hob2.1]
    have hlo2_hi : knLo N' (orb t).2 ≤ (N' : ℝ) + 1 :=
      le_trans (le_of_lt (lt_trans hob2.2.2.2.1 (lt_trans hob2.2.2.2.2.1 hob2.2.2.2.2.2.1))) hob2.2.2.2.2.2.2
    have hhi2_pos : 0 ≤ knHi N' (orb t).2 := by linarith [hob2.1, hlo2_hi]
    have hhi2_hi : knHi N' (orb t).2 ≤ (N' : ℝ) + 1 := hob2.2.2.2.2.2.2
    have hz_lo : knLo N (orb t).1 * knLo N' (orb t).2 ≤ z := hinvt.2.2.1
    have hz_hi : z ≤ knHi N (orb t).1 * knHi N' (orb t).2 := hinvt.2.2.2.1
    rw [abs_le]
    constructor
    · -- `-(...) ≤ x * y - z` via `z ≤ knHi₁ * knHi₂`
      have h1 : knHi N (orb t).1 - x ≤ 4 / (4 : ℝ) ^ K := by linarith [(abs_le.mp hx_dist.2).1]
      have h2 : knHi N' (orb t).2 - y ≤ 4 / (4 : ℝ) ^ K := by linarith [(abs_le.mp hy_dist.2).1]
      have hm1 : x * (knHi N' (orb t).2 - y) ≤ ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := by
        calc x * (knHi N' (orb t).2 - y)
            ≤ x * (4 / (4 : ℝ) ^ K) := mul_le_mul_of_nonneg_left h2 hx_pos
          _ ≤ ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := mul_le_mul_of_nonneg_right hx_hi (by positivity)
      have hm2 : (knHi N (orb t).1 - x) * knHi N' (orb t).2 ≤ ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := by
        calc (knHi N (orb t).1 - x) * knHi N' (orb t).2
            ≤ (4 / (4 : ℝ) ^ K) * knHi N' (orb t).2 := mul_le_mul_of_nonneg_right h1 hhi2_pos
          _ ≤ (4 / (4 : ℝ) ^ K) * ((N' : ℝ) + 1) := mul_le_mul_of_nonneg_left hhi2_hi (by positivity)
          _ = ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := mul_comm _ _
      have hid : knHi N (orb t).1 * knHi N' (orb t).2 - x * y =
          x * (knHi N' (orb t).2 - y) + (knHi N (orb t).1 - x) * knHi N' (orb t).2 := by ring
      have hsum : ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) + ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) =
          (((N : ℝ) + (N' : ℝ) + 2) * 4) / (4 : ℝ) ^ K := by ring
      linarith
    · -- `x * y - z ≤ ...` via `knLo₁ * knLo₂ ≤ z`
      have h1 : x - knLo N (orb t).1 ≤ 4 / (4 : ℝ) ^ K := (abs_le.mp hx_dist.1).2
      have h2 : y - knLo N' (orb t).2 ≤ 4 / (4 : ℝ) ^ K := (abs_le.mp hy_dist.1).2
      have hm1 : x * (y - knLo N' (orb t).2) ≤ ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := by
        calc x * (y - knLo N' (orb t).2)
            ≤ x * (4 / (4 : ℝ) ^ K) := mul_le_mul_of_nonneg_left h2 hx_pos
          _ ≤ ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := mul_le_mul_of_nonneg_right hx_hi (by positivity)
      have hm2 : (x - knLo N (orb t).1) * knLo N' (orb t).2 ≤ ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := by
        calc (x - knLo N (orb t).1) * knLo N' (orb t).2
            ≤ (4 / (4 : ℝ) ^ K) * knLo N' (orb t).2 := mul_le_mul_of_nonneg_right h1 hlo2_pos
          _ ≤ (4 / (4 : ℝ) ^ K) * ((N' : ℝ) + 1) := mul_le_mul_of_nonneg_left hlo2_hi (by positivity)
          _ = ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) := mul_comm _ _
      have hid : x * y - knLo N (orb t).1 * knLo N' (orb t).2 =
          x * (y - knLo N' (orb t).2) + (x - knLo N (orb t).1) * knLo N' (orb t).2 := by ring
      have hsum : ((N : ℝ) + 1) * (4 / (4 : ℝ) ^ K) + ((N' : ℝ) + 1) * (4 / (4 : ℝ) ^ K) =
          (((N : ℝ) + (N' : ℝ) + 2) * 4) / (4 : ℝ) ^ K := by ring
      linarith
  by_contra hne
  have hpos : 0 < |x * y - z| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpow : Filter.Tendsto (fun K : ℕ => (((N : ℝ) + (N' : ℝ) + 2) * 4) * ((1 / 4 : ℝ) ^ K))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul
      (((N : ℝ) + (N' : ℝ) + 2) * 4)
  rw [Metric.tendsto_atTop] at hpow
  obtain ⟨K, hK⟩ := hpow |x * y - z| hpos
  have hK' := hK K le_rfl
  have hc_pos : 0 < (((N : ℝ) + (N' : ℝ) + 2) * 4) * ((1 / 4 : ℝ) ^ K) := by positivity
  simp only [Real.dist_eq, sub_zero, abs_of_pos hc_pos] at hK'
  have hdiv : (((N : ℝ) + (N' : ℝ) + 2) * 4) * ((1 / 4 : ℝ) ^ K) =
      (((N : ℝ) + (N' : ℝ) + 2) * 4) / (4 : ℝ) ^ K := by
    rw [one_div_pow]; ring
  linarith [herr_bound K]

/-! ## Section 2: Centered Block Concatenation, `[52, +∞) ⊆ 𝒟`, and `μ ≥ 6.011` -/

lemma exists_KN_pair_covering_ge_52 {z : ℝ} (hz : 52 ≤ z) :
    ∃ (N : ℕ), 7 ≤ N ∧ ∃ (N' : ℕ), (N' = N ∨ N' = N + 1) ∧
      z ∈ Set.Icc (((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹))
        (((N : ℝ) + mF4⁻¹) * ((N' : ℝ) + mF4⁻¹)) := by
  obtain ⟨_, _, _, _, hMlo, hMhi, hmlo, hmhi⟩ := mF4_MF4_bounds
  have haux : ∀ M : ℕ, z ≤ (((M + 7 : ℕ) : ℝ) + mF4⁻¹) * (((M + 7 : ℕ) : ℝ) + mF4⁻¹) →
      ∃ (N : ℕ), 7 ≤ N ∧ ∃ (N' : ℕ), (N' = N ∨ N' = N + 1) ∧
        z ∈ Set.Icc (((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹))
          (((N : ℝ) + mF4⁻¹) * ((N' : ℝ) + mF4⁻¹)) := by
    intro M
    induction M with
    | zero =>
      intro htop
      refine ⟨7, le_rfl, 7, Or.inl rfl, ⟨?_, ?_⟩⟩
      · have h7 : (7 : ℝ) + MF4⁻¹ ≤ 7208 / 1000 := by linarith
        have hsq : ((7 : ℝ) + MF4⁻¹) * ((7 : ℝ) + MF4⁻¹) ≤ (7208 / 1000) * (7208 / 1000) :=
          mul_le_mul h7 h7 (by positivity) (by norm_num)
        linarith
      · simpa using htop
    | succ M ih =>
      intro htop
      let K := M + 7
      have hK7 : 7 ≤ K := by omega
      have hKR : (7 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK7
      by_cases h1 : z ≤ ((K : ℝ) + mF4⁻¹) * ((K : ℝ) + mF4⁻¹)
      · exact ih h1
      · by_cases h2 : z ≤ ((K : ℝ) + mF4⁻¹) * (((K + 1 : ℕ) : ℝ) + mF4⁻¹)
        · refine ⟨K, hK7, K + 1, Or.inr rfl, ⟨?_, h2⟩⟩
          have ha1 : (K : ℝ) + MF4⁻¹ ≤ (K : ℝ) + 21 / 100 := by linarith
          have ha2 : ((K + 1 : ℕ) : ℝ) + MF4⁻¹ ≤ (K : ℝ) + 121 / 100 := by
            push_cast; linarith
          have hb1 : (K : ℝ) + 82 / 100 ≤ (K : ℝ) + mF4⁻¹ := by linarith
          have hmul1 : ((K : ℝ) + MF4⁻¹) * (((K + 1 : ℕ) : ℝ) + MF4⁻¹) ≤
              ((K : ℝ) + 21 / 100) * ((K : ℝ) + 121 / 100) :=
            mul_le_mul ha1 ha2 (by positivity) (by linarith)
          have hmul2 : ((K : ℝ) + 82 / 100) * ((K : ℝ) + 82 / 100) ≤
              ((K : ℝ) + mF4⁻¹) * ((K : ℝ) + mF4⁻¹) :=
            mul_le_mul hb1 hb1 (by linarith) (by linarith)
          have hgap : ((K : ℝ) + 21 / 100) * ((K : ℝ) + 121 / 100) ≤
              ((K : ℝ) + 82 / 100) * ((K : ℝ) + 82 / 100) := by
            have hid : ((K : ℝ) + 82 / 100) * ((K : ℝ) + 82 / 100) -
                ((K : ℝ) + 21 / 100) * ((K : ℝ) + 121 / 100) =
                (22 / 100) * (K : ℝ) + 4183 / 10000 := by ring
            linarith
          have hgt : ((K : ℝ) + mF4⁻¹) * ((K : ℝ) + mF4⁻¹) < z := lt_of_not_ge h1
          linarith
        · refine ⟨K + 1, by omega, K + 1, Or.inl rfl, ⟨?_, ?_⟩⟩
          · have ha : ((K + 1 : ℕ) : ℝ) + MF4⁻¹ ≤ (K : ℝ) + 121 / 100 := by
              push_cast; linarith
            have hb1 : (K : ℝ) + 82 / 100 ≤ (K : ℝ) + mF4⁻¹ := by linarith
            have hb2 : (K : ℝ) + 182 / 100 ≤ ((K + 1 : ℕ) : ℝ) + mF4⁻¹ := by
              push_cast; linarith
            have hmul1 : (((K + 1 : ℕ) : ℝ) + MF4⁻¹) * (((K + 1 : ℕ) : ℝ) + MF4⁻¹) ≤
                ((K : ℝ) + 121 / 100) * ((K : ℝ) + 121 / 100) :=
              mul_le_mul ha ha (by positivity) (by linarith)
            have hmul2 : ((K : ℝ) + 82 / 100) * ((K : ℝ) + 182 / 100) ≤
                ((K : ℝ) + mF4⁻¹) * (((K + 1 : ℕ) : ℝ) + mF4⁻¹) :=
              mul_le_mul hb1 hb2 (by linarith) (by linarith)
            have hgap : ((K : ℝ) + 121 / 100) * ((K : ℝ) + 121 / 100) ≤
                ((K : ℝ) + 82 / 100) * ((K : ℝ) + 182 / 100) := by
              have hid : ((K : ℝ) + 82 / 100) * ((K : ℝ) + 182 / 100) -
                  ((K : ℝ) + 121 / 100) * ((K : ℝ) + 121 / 100) =
                  (22 / 100) * (K : ℝ) + 283 / 10000 := by ring
              linarith
            have hgt : ((K : ℝ) + mF4⁻¹) * (((K + 1 : ℕ) : ℝ) + mF4⁻¹) < z := lt_of_not_ge h2
            linarith
          · have heq : M + 1 + 7 = K + 1 := by omega
            rwa [heq] at htop
  let M0 := Nat.ceil z
  apply haux M0
  have hceil : z ≤ (M0 : ℝ) := Nat.le_ceil z
  have hle : z ≤ ((M0 + 7 : ℕ) : ℝ) + mF4⁻¹ := by
    push_cast; linarith
  have hz_le_sq : z ≤ z * z := by
    have h1 : 1 * z ≤ z * z := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  exact le_trans hz_le_sq (mul_le_mul hle hle (by linarith) (by linarith))

/-- Centered block word `W_k := [b_{2k+1}, ..., b_0, N, N', c_0, ..., c_{2k+1}]` of length `4k + 6`. -/
def blockWord (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) : List ℕ :=
  ((List.range (2 * k + 2)).reverse.map b) ++ [N, N'] ++ ((List.range (2 * k + 2)).map c)

lemma blockWord_length (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) :
    (blockWord N N' b c k).length = 4 * k + 6 := by
  simp [blockWord]
  omega

/-- Concatenation `W_0 ++ W_1 ++ ... ++ W_{k-1}` of the first `k` blocks. -/
def concatPrefix (N N' : ℕ) (b c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => concatPrefix N N' b c k ++ blockWord N N' b c k

lemma concatPrefix_length_ge (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) :
    6 * k ≤ (concatPrefix N N' b c k).length := by
  induction k with
  | zero => simp [concatPrefix]
  | succ k ih =>
    simp only [concatPrefix, List.length_append, blockWord_length]
    omega

lemma concatPrefix_prefix (N N' : ℕ) (b c : ℕ → ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    concatPrefix N N' b c k₁ <+: concatPrefix N N' b c k₂ := by
  induction hle with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    exact ih.trans ⟨blockWord N N' b c m, rfl⟩

/-- Infinite partial-quotient sequence `(a_1, a_2, ...)` obtained from `W_0 ++ W_1 ++ ...`. -/
def blockSeq (N N' : ℕ) (b c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    (concatPrefix N N' b c (j + 1))[j]'(by
      have := concatPrefix_length_ge N N' b c (j + 1)
      omega)

lemma blockSeq_eq_getElem (N N' : ℕ) (b c : ℕ → ℕ) {K j : ℕ}
    (hj : j < (concatPrefix N N' b c K).length) :
    blockSeq N N' b c (j + 1) = (concatPrefix N N' b c K)[j]'hj := by
  simp only [blockSeq]
  let M := max K (j + 1)
  have hp1 : concatPrefix N N' b c (j + 1) <+: concatPrefix N N' b c M :=
    concatPrefix_prefix N N' b c (Nat.le_max_right K (j + 1))
  have hp2 : concatPrefix N N' b c K <+: concatPrefix N N' b c M :=
    concatPrefix_prefix N N' b c (Nat.le_max_left K (j + 1))
  have hj1 : j < (concatPrefix N N' b c (j + 1)).length := by
    have := concatPrefix_length_ge N N' b c (j + 1); omega
  rw [hp1.getElem hj1, ← hp2.getElem hj]

lemma blockWord_mem_bounds {N N' : ℕ} (hN : 7 ≤ N) (hNN' : N' = N ∨ N' = N + 1)
    {b c : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i ∧ b i ≤ 4) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 4)
    (k : ℕ) {x : ℕ} (hx : x ∈ blockWord N N' b c k) :
    1 ≤ x ∧ x ≤ N + 1 := by
  simp only [blockWord, List.append_assoc, List.mem_append, List.mem_map,
    List.mem_reverse, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨i, _, rfl⟩ | ((rfl | rfl) | ⟨i, _, rfl⟩)
  · exact ⟨(hb i).1, le_trans (hb i).2 (by omega)⟩
  · omega
  · omega
  · exact ⟨(hc i).1, le_trans (hc i).2 (by omega)⟩

lemma concatPrefix_mem_bounds {N N' : ℕ} (hN : 7 ≤ N) (hNN' : N' = N ∨ N' = N + 1)
    {b c : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i ∧ b i ≤ 4) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 4)
    (K : ℕ) {x : ℕ} (hx : x ∈ concatPrefix N N' b c K) :
    1 ≤ x ∧ x ≤ N + 1 := by
  induction K with
  | zero => simp [concatPrefix] at hx
  | succ K ih =>
    simp only [concatPrefix, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact blockWord_mem_bounds hN hNN' hb hc K hx

lemma blockSeq_bounds {N N' : ℕ} (hN : 7 ≤ N) (hNN' : N' = N ∨ N' = N + 1)
    {b c : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i ∧ b i ≤ 4) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 4) (m : ℕ) :
    1 ≤ blockSeq N N' b c m ∧ blockSeq N N' b c m ≤ N + 1 := by
  cases m with
  | zero => simp [blockSeq]
  | succ j =>
    simp only [blockSeq]
    exact concatPrefix_mem_bounds hN hNN' hb hc (j + 1) (List.getElem_mem _)

/-- 1-based center index of `N` inside `blockWord k` in `blockSeq`. -/
def centerIdx (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) : ℕ :=
  (concatPrefix N N' b c k).length + (2 * k + 2) + 1

lemma centerIdx_strictMono (N N' : ℕ) (b c : ℕ → ℕ) :
    StrictMono (centerIdx N N' b c) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [centerIdx, concatPrefix, List.length_append, blockWord_length]
  omega

lemma blockWord_getElem_dichotomy {N N' : ℕ}
    {b c : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i ∧ b i ≤ 4) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 4)
    (k i : ℕ) (hi : i < 4 * k + 6) :
    i = 2 * k + 2 ∨ i = 2 * k + 3 ∨
      (blockWord N N' b c k)[i]'(by rw [blockWord_length]; exact hi) ≤ 4 := by
  by_cases h1 : i < 2 * k + 2
  · right; right
    simp only [blockWord, List.append_assoc]
    rw [List.getElem_append_left (by simp; exact h1)]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range]
    exact (hb _).2
  · by_cases h2 : i = 2 * k + 2
    · exact Or.inl h2
    · by_cases h3 : i = 2 * k + 3
      · exact Or.inr (Or.inl h3)
      · right; right
        have hi_ge : 2 * k + 4 ≤ i := by omega
        simp only [blockWord]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_map, List.length_reverse,
          List.length_range, List.length_cons, List.length_nil, List.getElem_map,
          List.getElem_range]
        exact (hc _).2

lemma concatPrefix_adj_dichotomy {N N' : ℕ}
    {b c : ℕ → ℕ} (hb : ∀ i, 1 ≤ b i ∧ b i ≤ 4) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 4)
    (K j : ℕ) (hj : j + 1 < (concatPrefix N N' b c K).length) :
    (∃ k < K, j + 1 = centerIdx N N' b c k) ∨
    (concatPrefix N N' b c K)[j]'(by omega) ≤ 4 ∨
    (concatPrefix N N' b c K)[j + 1]'hj ≤ 4 := by
  induction K with
  | zero => simp [concatPrefix] at hj
  | succ K ih =>
    let LK := (concatPrefix N N' b c K).length
    have hlen_succ : (concatPrefix N N' b c (K + 1)).length = LK + (4 * K + 6) := by
      simp [concatPrefix, LK, blockWord_length]
    by_cases hj1 : j + 1 < LK
    · have hp : concatPrefix N N' b c K <+: concatPrefix N N' b c (K + 1) :=
        ⟨blockWord N N' b c K, rfl⟩
      rcases ih hj1 with ⟨k, hk, hcent⟩ | hle1 | hle2
      · exact Or.inl ⟨k, by omega, hcent⟩
      · right; left; rw [← hp.getElem (by omega : j < LK)]; exact hle1
      · right; right; rw [← hp.getElem hj1]; exact hle2
    · by_cases hj0 : j < LK
      · -- Boundary: `j + 1 = LK`, so `(concatPrefix (K + 1))[j + 1] = (blockWord K)[0] ≤ 4`
        have hj_eq : j + 1 = LK := by omega
        right; right
        simp only [concatPrefix]
        rw [List.getElem_append_right (by change LK ≤ j + 1; omega)]
        have hsub : j + 1 - LK = 0 := by omega
        have h0 := blockWord_getElem_dichotomy (N := N) (N' := N') hb hc K 0 (by omega)
        rcases h0 with h0 | h0 | h0
        · omega
        · omega
        · simpa [LK, hsub] using h0
      · -- Inside `blockWord K`: `i = j - LK`, `i + 1 < 4 * K + 6`
        let i := j - LK
        have hi : i + 1 < 4 * K + 6 := by omega
        have hget0 : (concatPrefix N N' b c (K + 1))[j]'(by omega) =
            (blockWord N N' b c K)[i]'(by rw [blockWord_length]; omega) := by
          simp only [concatPrefix, i]
          exact List.getElem_append_right (by change LK ≤ j; omega)
        have hget1 : (concatPrefix N N' b c (K + 1))[j + 1]'hj =
            (blockWord N N' b c K)[i + 1]'(by rw [blockWord_length]; omega) := by
          have hj' : j + 1 < (concatPrefix N N' b c K ++ blockWord N N' b c K).length := hj
          change (concatPrefix N N' b c K ++ blockWord N N' b c K)[j + 1]'hj' = _
          rw [List.getElem_append_right (by change LK ≤ j + 1; omega)]
          congr 1
          omega
        rcases blockWord_getElem_dichotomy (N := N) (N' := N') hb hc K i (by omega) with
          hi1 | hi2 | hle
        · left
          refine ⟨K, Nat.lt_succ_self K, ?_⟩
          simp only [centerIdx]; omega
        · right; right
          rw [hget1]
          rcases blockWord_getElem_dichotomy (N := N) (N' := N') hb hc K (i + 1) hi with
            h1 | h2 | hle1
          · omega
          · omega
          · exact hle1
        · right; left; rwa [hget0]

lemma centerIdx_backward_list (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) :
    (List.range (centerIdx N N' b c k)).reverse.map (fun j => blockSeq N N' b c (j + 1)) =
      N :: ((List.range (2 * k)).map b) ++
        ([b (2 * k), b (2 * k + 1)] ++ (concatPrefix N N' b c k).reverse) := by
  let pref := concatPrefix N N' b c k
  have hlen_c : centerIdx N N' b c k ≤ (concatPrefix N N' b c (k + 1)).length := by
    simp [centerIdx, concatPrefix, blockWord_length]
    omega
  have hfwd : (List.range (centerIdx N N' b c k)).map (fun j => blockSeq N N' b c (j + 1)) =
      pref ++ ((List.range (2 * k + 2)).reverse.map b) ++ [N] := by
    apply List.ext_getElem
    · simp [centerIdx, pref]; omega
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      rw [blockSeq_eq_getElem N N' b c (K := k + 1) (lt_of_lt_of_le hj1 hlen_c)]
      simp only [concatPrefix, blockWord]
      have hassoc : pref ++ (((List.range (2 * k + 2)).reverse.map b) ++ [N, N'] ++
          ((List.range (2 * k + 2)).map c)) =
          (pref ++ ((List.range (2 * k + 2)).reverse.map b) ++ [N]) ++
          (N' :: ((List.range (2 * k + 2)).map c)) := by
        simp [List.append_assoc]
      have hj_lt : j < (pref ++ ((List.range (2 * k + 2)).reverse.map b) ++ [N]).length := by
        simp [pref, centerIdx] at hj1 ⊢; omega
      conv_lhs =>
         simp only [show concatPrefix N N' b c k ++
           (((List.range (2 * k + 2)).reverse.map b) ++ [N, N'] ++
             ((List.range (2 * k + 2)).map c)) =
           (pref ++ ((List.range (2 * k + 2)).reverse.map b) ++ [N]) ++
             (N' :: ((List.range (2 * k + 2)).map c)) from hassoc]
      exact List.getElem_append_left hj_lt
  rw [List.map_reverse, hfwd]
  have hr : List.range (2 * k + 2) = List.range (2 * k) ++ [2 * k, 2 * k + 1] := by
    rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
  simp only [List.reverse_append, List.reverse_singleton, ← List.map_reverse,
    List.reverse_reverse, hr, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_assoc]
  rfl

lemma centerIdx_forward_list (N N' : ℕ) (b c : ℕ → ℕ) (k : ℕ) :
    ((List.range (2 * k + 1)).map fun i => blockSeq N N' b c (centerIdx N N' b c k + 1 + i)) =
      N' :: ((List.range (2 * k)).map c) ∧
    blockSeq N N' b c (centerIdx N N' b c k + 1 + (2 * k + 1)) = c (2 * k) := by
  let LK := (concatPrefix N N' b c k).length
  have hget_c : ∀ r < 2 * k + 2,
      blockSeq N N' b c (centerIdx N N' b c k + 2 + r) = c r := by
    intro r hr
    have hj_lt : centerIdx N N' b c k + 1 + r < (concatPrefix N N' b c (k + 1)).length := by
      simp [centerIdx, concatPrefix, blockWord_length]; omega
    have hs : centerIdx N N' b c k + 2 + r = (centerIdx N N' b c k + 1 + r) + 1 := by omega
    rw [hs, blockSeq_eq_getElem N N' b c (K := k + 1) hj_lt]
    simp only [concatPrefix, blockWord]
    rw [List.getElem_append_right (by simp [centerIdx]; omega)]
    rw [List.getElem_append_right (by simp [centerIdx]; omega)]
    simp only [List.length_append, List.length_map, List.length_reverse, List.length_range,
      List.length_cons, List.length_nil, List.getElem_map, List.getElem_range]
    congr 1
    simp only [centerIdx]; omega
  have hget_N' : blockSeq N N' b c (centerIdx N N' b c k + 1) = N' := by
    have hj_lt : centerIdx N N' b c k < (concatPrefix N N' b c (k + 1)).length := by
      simp [centerIdx, concatPrefix, blockWord_length]; omega
    rw [blockSeq_eq_getElem N N' b c (K := k + 1) hj_lt]
    simp only [concatPrefix, blockWord]
    rw [List.getElem_append_right (by simp [centerIdx]; omega)]
    rw [List.getElem_append_left (by simp [centerIdx]; omega)]
    rw [List.getElem_append_right (by simp [centerIdx]; omega)]
    have hidx : centerIdx N N' b c k - LK - (2 * k + 2) = 1 := by
      simp only [centerIdx, LK]; omega
    simp [LK, hidx]
  refine ⟨?_, ?_⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, hget_N', List.cons.injEq, true_and]
    apply List.map_congr_left
    intro r hr
    simp only [List.mem_range] at hr
    simp only [Function.comp_apply]
    have hs : centerIdx N N' b c k + 1 + (r + 1) = centerIdx N N' b c k + 2 + r := by omega
    rw [hs]
    exact hget_c r (by omega)
  · have hs : centerIdx N N' b c k + 1 + (2 * k + 1) = centerIdx N N' b c k + 2 + (2 * k) := by
      omega
    rw [hs]
    exact hget_c (2 * k) (by omega)

/-- Supporting ray inclusion `[52, +∞) ⊆ dirichletSpectrum`, proved solely to certify nonemptiness
of `{ R : ℝ | Set.Ici R ⊆ dirichletSpectrum }` for `sInf`. -/
theorem Ici_52_subset_dirichletSpectrum :
    Set.Ici (52 : ℝ) ⊆ dirichletSpectrum := by
  intro z hz
  simp only [Set.mem_Ici] at hz
  obtain ⟨N, hN, N', hNN', hz_mem⟩ := exists_KN_pair_covering_ge_52 hz
  have hN' : 7 ≤ N' := by omega
  obtain ⟨b, c, hb, hc, hprod⟩ := exists_KN_mul_KN' hN hNN' hz_mem
  let a := blockSeq N N' b c
  have ha_pos : ∀ m, 1 ≤ a m := fun m => (blockSeq_bounds hN hNN' hb hc m).1
  obtain ⟨α, hα, hcf⟩ := exists_irrational_with_cfDigit ha_pos
  refine ⟨α, hα, ?_⟩
  let seqX : ℕ → ℕ := fun i => Nat.casesOn i N b
  let seqY : ℕ → ℕ := fun i => Nat.casesOn i N' c
  have hseqX : ∀ i, 1 ≤ seqX i := by
    intro i; cases i with | zero => dsimp [seqX]; omega | succ i => exact (hb i).1
  have hseqY : ∀ i, 1 ≤ seqY i := by
    intro i; cases i with | zero => dsimp [seqY]; omega | succ i => exact (hc i).1
  set x := cfSeqVal seqX 0
  set y := cfSeqVal seqY 0
  -- Step 1: along `centerIdx k`, `|dirichletTerm α (centerIdx k) - z| ≤ C / 4^k`
  have hcenter_err : ∀ k : ℕ,
      |dirichletTerm α (centerIdx N N' b c k) - z| ≤
        (((N : ℝ) + (N' : ℝ) + 4) * 4) / (4 : ℝ) ^ k := by
    intro k
    let mk := centerIdx N N' b c k
    -- Backward factor `cfBack α mk`
    have hback_list : (List.range mk).reverse.map (fun j => cfDigit α (j + 1)) =
        (N :: ((List.range (2 * k)).map b)) ++
          ([b (2 * k), b (2 * k + 1)] ++ (concatPrefix N N' b c k).reverse) := by
      have h1 : (List.range mk).reverse.map (fun j => cfDigit α (j + 1)) =
          (List.range mk).reverse.map (fun j => a (j + 1)) := by
        apply List.map_congr_left
        intro j _; exact (hcf j).2
      rw [h1]
      simpa [a, mk, List.cons_append] using centerIdx_backward_list N N' b c k
    let tailL := [b (2 * k), b (2 * k + 1)] ++ (concatPrefix N N' b c k).reverse
    have htailL_ne : tailL ≠ [] := List.cons_ne_nil _ _
    have hback_eq : (cfBack α mk : ℝ) =
        evalCFWithTail (N :: ((List.range (2 * k)).map b)) (evalFinCF tailL : ℝ) := by
      simp only [cfBack]
      rw [hback_list, evalFinCF_append_eq_evalCFWithTail _ htailL_ne]
    have htailL_bounds : 1 ≤ (evalFinCF tailL : ℝ) ∧ (evalFinCF tailL : ℝ) ≤ 5 := by
      let restL := b (2 * k + 1) :: (concatPrefix N N' b c k).reverse
      have hrest_pos : ∀ v ∈ restL, 1 ≤ v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact (hb _).1
        · rw [List.mem_reverse] at hv'
          exact (concatPrefix_mem_bounds hN hNN' hb hc k hv').1
      have h1 : (1 : ℝ) ≤ (evalFinCF restL : ℝ) :=
        one_le_evalFinCF_of_pos (List.cons_ne_nil _ _) hrest_pos
      change 1 ≤ (evalFinCF (b (2 * k) :: restL) : ℝ) ∧
        (evalFinCF (b (2 * k) :: restL) : ℝ) ≤ 5
      rw [evalFinCF_cons_ne_nil _ (List.cons_ne_nil _ _)]
      push_cast
      have hinv0 : (0 : ℝ) ≤ (evalFinCF restL : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
      have hinv1 : (evalFinCF restL : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      have hb1 : (1 : ℝ) ≤ (b (2 * k) : ℝ) := by exact_mod_cast (hb (2 * k)).1
      have hb4 : (b (2 * k) : ℝ) ≤ 4 := by exact_mod_cast (hb (2 * k)).2
      constructor <;> linarith
    have hx_eq : x = evalCFWithTail (N :: ((List.range (2 * k)).map b))
        (cfSeqVal seqX (2 * k + 1)) := by
      have hp := cfSeqVal_eq_evalCFWithTail_prefix hseqX (2 * k + 1)
      have hmap : (List.range (2 * k + 1)).map seqX = N :: ((List.range (2 * k)).map b) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rwa [hmap] at hp
    have hx_tail : 1 ≤ cfSeqVal seqX (2 * k + 1) ∧ cfSeqVal seqX (2 * k + 1) ≤ 5 := by
      have hvb := cfSeqVal_bounds hseqX (2 * k + 1)
      dsimp only [seqX] at hvb
      have hb1 : (1 : ℝ) ≤ (b (2 * k) : ℝ) := by exact_mod_cast (hb (2 * k)).1
      have hb4 : (b (2 * k) : ℝ) ≤ 4 := by exact_mod_cast (hb (2 * k)).2
      constructor <;> linarith
    have hback_dist : |(cfBack α mk : ℝ) - x| ≤ 4 / (4 : ℝ) ^ k := by
      rw [hback_eq, hx_eq]
      exact evalCFWithTail_N_dist_le N
        (fun v hv => by
          simp only [List.mem_map, List.mem_range] at hv
          obtain ⟨i, _, rfl⟩ := hv; exact hb i)
        (by simp) htailL_bounds hx_tail
    -- Forward factor `gaussIter α (mk + 1)`
    have hfwd_info := centerIdx_forward_list N N' b c k
    have hgi_eq : gaussIter α (mk + 1) =
        evalCFWithTail (N' :: ((List.range (2 * k)).map c))
          (gaussIter α (mk + 1 + (2 * k + 1))) := by
      have hg := gaussIter_eq_evalCFWithTail_range hα mk (2 * k + 1)
      have hmap : ((List.range (2 * k + 1)).map fun i => cfDigit α (mk + 1 + i)) =
          N' :: ((List.range (2 * k)).map c) := by
        have h1 : ((List.range (2 * k + 1)).map fun i => cfDigit α (mk + 1 + i)) =
            ((List.range (2 * k + 1)).map fun i => a (mk + 1 + i)) := by
          apply List.map_congr_left
          intro i _
          have hs : mk + 1 + i = (mk + i) + 1 := by omega
          rw [hs]; exact (hcf (mk + i)).2
        rw [h1]; exact hfwd_info.1
      rwa [hmap] at hg
    have htailR_bounds : 1 ≤ gaussIter α (mk + 1 + (2 * k + 1)) ∧
        gaussIter α (mk + 1 + (2 * k + 1)) ≤ 5 := by
      have hs : mk + 1 + (2 * k + 1) = (mk + (2 * k + 1)) + 1 := by omega
      rw [hs]
      have h1 := le_of_lt (one_lt_gaussIter_succ hα (mk + (2 * k + 1)))
      have h2 := le_of_lt (gaussIter_succ_lt_cfDigit_add_one hα (mk + (2 * k + 1)))
      have hdig : cfDigit α ((mk + (2 * k + 1)) + 1) = c (2 * k) := by
        rw [(hcf (mk + (2 * k + 1))).2, ← hs]
        exact hfwd_info.2
      rw [hdig] at h2
      have hc4 : (c (2 * k) : ℝ) ≤ 4 := by exact_mod_cast (hc (2 * k)).2
      exact ⟨h1, by linarith⟩
    have hy_eq : y = evalCFWithTail (N' :: ((List.range (2 * k)).map c))
        (cfSeqVal seqY (2 * k + 1)) := by
      have hp := cfSeqVal_eq_evalCFWithTail_prefix hseqY (2 * k + 1)
      have hmap : (List.range (2 * k + 1)).map seqY = N' :: ((List.range (2 * k)).map c) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      rwa [hmap] at hp
    have hy_tail : 1 ≤ cfSeqVal seqY (2 * k + 1) ∧ cfSeqVal seqY (2 * k + 1) ≤ 5 := by
      have hvb := cfSeqVal_bounds hseqY (2 * k + 1)
      dsimp only [seqY] at hvb
      have hc1 : (1 : ℝ) ≤ (c (2 * k) : ℝ) := by exact_mod_cast (hc (2 * k)).1
      have hc4 : (c (2 * k) : ℝ) ≤ 4 := by exact_mod_cast (hc (2 * k)).2
      constructor <;> linarith
    have hgi_dist : |gaussIter α (mk + 1) - y| ≤ 4 / (4 : ℝ) ^ k := by
      rw [hgi_eq, hy_eq]
      exact evalCFWithTail_N_dist_le N'
        (fun v hv => by
          simp only [List.mem_map, List.mem_range] at hv
          obtain ⟨i, _, rfl⟩ := hv; exact hc i)
        (by simp) htailR_bounds hy_tail
    -- Combine product error
    have hback_box : 0 ≤ (cfBack α mk : ℝ) ∧ (cfBack α mk : ℝ) ≤ (N : ℝ) + 2 := by
      rw [hback_eq]
      have hb1 := evalCFWithTail_N_bounds (N := N) ((List.range (2 * k)).map b)
        (fun v hv => by
          simp only [List.mem_map, List.mem_range] at hv
          obtain ⟨i, _, rfl⟩ := hv; exact (hb i).1) htailL_bounds.1
      exact ⟨by linarith, by linarith⟩
    have hy_box : (N' : ℝ) ≤ y ∧ y ≤ (N' : ℝ) + 1 := cfSeqVal_bounds hseqY 0
    have hy_nn : 0 ≤ y := by linarith
    have hy_hi : y ≤ (N' : ℝ) + 2 := by linarith
    rw [ ← hprod]
    change |(cfBack α mk : ℝ) * gaussIter α (mk + 1) - x * y| ≤ _
    have hid : (cfBack α mk : ℝ) * gaussIter α (mk + 1) - x * y =
        (cfBack α mk : ℝ) * (gaussIter α (mk + 1) - y) + ((cfBack α mk : ℝ) - x) * y := by ring
    rw [hid]
    calc |(cfBack α mk : ℝ) * (gaussIter α (mk + 1) - y) + ((cfBack α mk : ℝ) - x) * y|
        ≤ |(cfBack α mk : ℝ) * (gaussIter α (mk + 1) - y)| + |((cfBack α mk : ℝ) - x) * y| :=
          abs_add_le _ _
      _ = (cfBack α mk : ℝ) * |gaussIter α (mk + 1) - y| + |(cfBack α mk : ℝ) - x| * y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hback_box.1, abs_of_nonneg hy_nn]
      _ ≤ ((N : ℝ) + 2) * (4 / (4 : ℝ) ^ k) + (4 / (4 : ℝ) ^ k) * ((N' : ℝ) + 2) := by
          have hm1 : (cfBack α mk : ℝ) * |gaussIter α (mk + 1) - y| ≤
              ((N : ℝ) + 2) * (4 / (4 : ℝ) ^ k) :=
            mul_le_mul hback_box.2 hgi_dist (abs_nonneg _) (by positivity)
          have hm2 : |(cfBack α mk : ℝ) - x| * y ≤ (4 / (4 : ℝ) ^ k) * ((N' : ℝ) + 2) :=
            mul_le_mul hback_dist hy_hi hy_nn (by positivity)
          linarith
      _ = (((N : ℝ) + (N' : ℝ) + 4) * 4) / (4 : ℝ) ^ k := by ring
  -- Step 2: at every non-center index `m ≥ 1`, `dirichletTerm α m < z`
  have hnoncenter_lt : ∀ m ≥ 1, (∀ k, m ≠ centerIdx N N' b c k) → dirichletTerm α m < z := by
    intro m hm1 hne
    let j := m - 1
    have hjm : j + 1 = m := by omega
    have hj_len : j + 1 < (concatPrefix N N' b c (m + 1)).length := by
      have := concatPrefix_length_ge N N' b c (m + 1); omega
    have hdich := concatPrefix_adj_dichotomy (N := N) (N' := N') hb hc (m + 1) j hj_len
    have hdig1 : cfDigit α m = (concatPrefix N N' b c (m + 1))[j]'(by omega) :=
      calc cfDigit α m = cfDigit α (j + 1) := by rw [hjm]
        _ = a (j + 1) := (hcf j).2
        _ = (concatPrefix N N' b c (m + 1))[j]'(by omega) :=
            blockSeq_eq_getElem N N' b c (by omega)
    have hdig2 : cfDigit α (m + 1) = (concatPrefix N N' b c (m + 1))[j + 1]'hj_len :=
      calc cfDigit α (m + 1) = a (m + 1) := (hcf m).2
        _ = a ((j + 1) + 1) := by rw [hjm]
        _ = (concatPrefix N N' b c (m + 1))[j + 1]'hj_len :=
            blockSeq_eq_getElem N N' b c hj_len
    have hmax1 : cfDigit α m ≤ N + 1 := by
      rw [← hjm, (hcf j).2]; exact (blockSeq_bounds hN hNN' hb hc (j + 1)).2
    have hmax2 : cfDigit α (m + 1) ≤ N + 1 := by
      rw [(hcf m).2]; exact (blockSeq_bounds hN hNN' hb hc (m + 1)).2
    have hback_le : (cfBack α m : ℝ) ≤ (cfDigit α m : ℝ) + 1 := by
      exact_mod_cast (cfBack_bounds hα hm1).2
    have hback_nn : 0 ≤ (cfBack α m : ℝ) := by
      exact_mod_cast le_trans (by norm_num) (one_le_cfBack hα hm1)
    have hgi_lt : gaussIter α (m + 1) < (cfDigit α (m + 1) : ℝ) + 1 :=
      gaussIter_succ_lt_cfDigit_add_one hα m
    have hgi_nn : 0 ≤ gaussIter α (m + 1) :=
      le_of_lt (lt_trans (by norm_num) (one_lt_gaussIter_succ hα m))
    have hprod_le : dirichletTerm α m ≤ 5 * ((N : ℝ) + 2) := by
      change (cfBack α m : ℝ) * gaussIter α (m + 1) ≤ _
      rcases hdich with ⟨k, _, hcent⟩ | hle4 | hle4
      · rw [hjm] at hcent; exact absurd hcent (hne k)
      · rw [← hdig1] at hle4
        have h1 : (cfBack α m : ℝ) ≤ 5 := by
          have : (cfDigit α m : ℝ) ≤ 4 := by exact_mod_cast hle4
          linarith
        have h2 : gaussIter α (m + 1) ≤ (N : ℝ) + 2 := by
          have : (cfDigit α (m + 1) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmax2
          linarith
        exact mul_le_mul h1 h2 hgi_nn (by norm_num)
      · rw [← hdig2] at hle4
        have h1 : (cfBack α m : ℝ) ≤ (N : ℝ) + 2 := by
          have : (cfDigit α m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmax1
          linarith
        have h2 : gaussIter α (m + 1) ≤ 5 := by
          have : (cfDigit α (m + 1) : ℝ) ≤ 4 := by exact_mod_cast hle4
          linarith
        calc (cfBack α m : ℝ) * gaussIter α (m + 1)
            ≤ ((N : ℝ) + 2) * 5 := mul_le_mul h1 h2 hgi_nn (by positivity)
          _ = 5 * ((N : ℝ) + 2) := mul_comm _ _
    have hNR : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN'R : (N : ℝ) ≤ (N' : ℝ) := by exact_mod_cast (by omega : N ≤ N')
    have hM_pos : 0 < MF4⁻¹ := lt_trans (by norm_num) mF4_MF4_bounds.2.2.2.2.1
    have hsq : 5 * ((N : ℝ) + 2) < ((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹) := by
      have h1 : 5 * ((N : ℝ) + 2) < (N : ℝ) * (N : ℝ) := by
        have : (N : ℝ) * (N : ℝ) - 5 * ((N : ℝ) + 2) =
            ((N : ℝ) - 7) * ((N : ℝ) + 2) + 4 := by ring
        have hprod_nn : 0 ≤ ((N : ℝ) - 7) * ((N : ℝ) + 2) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have h2 : (N : ℝ) * (N : ℝ) ≤ ((N : ℝ) + MF4⁻¹) * ((N' : ℝ) + MF4⁻¹) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      exact lt_of_lt_of_le h1 h2
    linarith [hz_mem.1]
  -- Step 3: conclude `dirichletValue α = (z : EReal)`
  have hpow0 : Filter.Tendsto
      (fun k : ℕ => (((N : ℝ) + (N' : ℝ) + 4) * 4) * ((1 / 4 : ℝ) ^ k))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).const_mul
      (((N : ℝ) + (N' : ℝ) + 4) * 4)
  rw [Metric.tendsto_atTop] at hpow0
  apply le_antisymm
  · -- `dirichletValue α ≤ (z : EReal)`
    have hle_eps : ∀ ε : ℝ, 0 < ε → dirichletValue α ≤ ((z + ε : ℝ) : EReal) := by
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hpow0 ε hε
      apply Filter.limsup_le_of_le
      · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (⊥ : EReal)) (fun _ => bot_le)
      · rw [Filter.eventually_atTop]
        refine ⟨max 1 (centerIdx N N' b c K₀), fun m hm => EReal.coe_le_coe_iff.mpr ?_⟩
        by_cases hex : ∃ k, m = centerIdx N N' b c k
        · obtain ⟨k, rfl⟩ := hex
          have hK₀_le : K₀ ≤ k := by
            by_contra hlt
            have hlt' : k < K₀ := by omega
            have hsm := centerIdx_strictMono N N' b c hlt'
            have hm2 : centerIdx N N' b c K₀ ≤ centerIdx N N' b c k := le_trans (le_max_right _ _) hm
            omega
          have hk_err := hK₀ k hK₀_le
          have hc_pos : 0 < (((N : ℝ) + (N' : ℝ) + 4) * 4) * ((1 / 4 : ℝ) ^ k) := by positivity
          simp only [Real.dist_eq, sub_zero, abs_of_pos hc_pos] at hk_err
          have hdiv : (((N : ℝ) + (N' : ℝ) + 4) * 4) * ((1 / 4 : ℝ) ^ k) =
              (((N : ℝ) + (N' : ℝ) + 4) * 4) / (4 : ℝ) ^ k := by rw [one_div_pow]; ring
          have herr := (abs_le.mp (hcenter_err k)).2
          linarith
        · have hne : ∀ k, m ≠ centerIdx N N' b c k := fun k hk => hex ⟨k, hk⟩
          exact le_of_lt (lt_trans (hnoncenter_lt m (le_trans (le_max_left _ _) hm) hne) (by linarith))
    induction hdv : dirichletValue α using EReal.rec with
    | bot => exact bot_le
    | coe v =>
      rw [EReal.coe_le_coe_iff]
      by_contra hgt
      have hε : 0 < (v - z) / 2 := by linarith
      have hle := hle_eps ((v - z) / 2) hε
      rw [hdv, EReal.coe_le_coe_iff] at hle
      linarith
    | top =>
      have h1 := hle_eps 1 (by norm_num)
      rw [hdv] at h1
      exact absurd (top_le_iff.mp h1) (EReal.coe_ne_top _)
  · -- `(z : EReal) ≤ dirichletValue α`
    have hge_eps : ∀ ε : ℝ, 0 < ε → ((z - ε : ℝ) : EReal) ≤ dirichletValue α := by
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := hpow0 ε hε
      apply Filter.le_limsup_of_frequently_le
      · rw [Filter.frequently_atTop]
        intro M
        let k := max K₀ M
        refine ⟨centerIdx N N' b c k, ?_, EReal.coe_le_coe_iff.mpr ?_⟩
        · have hkM : M ≤ k := le_max_right K₀ M
          have hmono : k ≤ centerIdx N N' b c k := (centerIdx_strictMono N N' b c).id_le k
          omega
        · have hk_err := hK₀ k (le_max_left K₀ M)
          have hc_pos : 0 < (((N : ℝ) + (N' : ℝ) + 4) * 4) * ((1 / 4 : ℝ) ^ k) := by positivity
          simp only [Real.dist_eq, sub_zero, abs_of_pos hc_pos] at hk_err
          have hdiv : (((N : ℝ) + (N' : ℝ) + 4) * 4) * ((1 / 4 : ℝ) ^ k) =
              (((N : ℝ) + (N' : ℝ) + 4) * 4) / (4 : ℝ) ^ k := by rw [one_div_pow]; ring
          have herr := (abs_le.mp (hcenter_err k)).1
          linarith
      · refine Filter.isBoundedUnder_of ⟨((((N : ℝ) + 2) * ((N : ℝ) + 2) : ℝ) : EReal), fun m => ?_⟩
        by_cases hm0 : m = 0
        · subst hm0
          simp only [dirichletTerm, cfBack, List.range_zero, List.reverse_nil, List.map_nil,
            evalFinCF, Rat.cast_zero, zero_mul]
          exact EReal.coe_le_coe_iff.mpr (by positivity)
        · have hm1 : 1 ≤ m := by omega
          have hd1 : cfDigit α m ≤ N + 1 := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
            rw [Nat.succ_eq_add_one, (hcf j).2]
            exact (blockSeq_bounds hN hNN' hb hc (j + 1)).2
          have hd2 : cfDigit α (m + 1) ≤ N + 1 := by
            rw [(hcf m).2]
            exact (blockSeq_bounds hN hNN' hb hc (m + 1)).2
          have hb1 : (cfBack α m : ℝ) ≤ (N : ℝ) + 2 := by
            have hle : (cfBack α m : ℝ) ≤ (cfDigit α m : ℝ) + 1 :=
              by exact_mod_cast (cfBack_bounds hα hm1).2
            have hd1R : (cfDigit α m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hd1
            linarith
          have hb2 : gaussIter α (m + 1) ≤ (N : ℝ) + 2 := by
            have hlt := gaussIter_succ_lt_cfDigit_add_one hα m
            have hd2R : (cfDigit α (m + 1) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hd2
            linarith
          have hgi_nn : 0 ≤ gaussIter α (m + 1) :=
            le_of_lt (lt_trans (by norm_num) (one_lt_gaussIter_succ hα m))
          have hmul : dirichletTerm α m ≤ ((N : ℝ) + 2) * ((N : ℝ) + 2) :=
            mul_le_mul hb1 hb2 hgi_nn (by positivity)
          exact EReal.coe_le_coe_iff.mpr hmul
    induction hdv : dirichletValue α using EReal.rec with
    | bot =>
      have h1 := hge_eps 1 (by norm_num)
      rw [hdv] at h1
      exact absurd (le_bot_iff.mp h1) (EReal.coe_ne_bot _)
    | coe v =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      have hε : 0 < (z - v) / 2 := by linarith
      have hge := hge_eps ((z - v) / 2) hε
      rw [hdv, EReal.coe_le_coe_iff] at hge
      linarith
    | top => exact le_top

/-- Nonemptiness of the ray-origin defining set `{ R : ℝ | Set.Ici R ⊆ dirichletSpectrum }`. -/
theorem dirichletRaySet_nonempty :
    { R : ℝ | Set.Ici R ⊆ dirichletSpectrum }.Nonempty :=
  ⟨52, Ici_52_subset_dirichletSpectrum⟩

/-- **Improved Lower Bound on the Dirichlet Spectrum Ray Origin `μ`**:
`(6011 / 1000 : ℝ) ≤ dirichletRayOrigin` (`μ ≥ 6.011`), improving the best-known lower bound
`μ ≥ (381780528649 + 35642709 √21) / 64088662090 ≈ 5.959656...` of Maksim Lavrov
(`arXiv:2610.03787v1`, October 2026). -/
theorem dirichletRayOrigin_ge_6011 :
    (6011 / 1000 : ℝ) ≤ dirichletRayOrigin := by
  apply le_csInf dirichletRaySet_nonempty
  intro R hR
  by_contra hlt
  have hlt' : R < 6011 / 1000 := lt_of_not_ge hlt
  let x : ℝ := max R (6009 / 1000)
  have hx_mem_Ici : x ∈ Set.Ici R := le_max_left R (6009 / 1000)
  have hx_spec : x ∈ dirichletSpectrum := hR hx_mem_Ici
  have hx_Ioo : x ∈ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) := by
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num) (le_max_right R (6009 / 1000))
    · exact max_lt hlt' (by norm_num)
  have hx_inter : x ∈ dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) :=
    ⟨hx_spec, hx_Ioo⟩
  rw [dirichletSpectrum_inter_Ioo_empty] at hx_inter
  exact hx_inter

end TruthMines.Results.OneDimDirichletSpectrum
