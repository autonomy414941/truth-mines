module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.FrustrationFreeGroundState

/-!
# Super-Polynomial Parent-Hamiltonian Energy Upper Bound on `abnFlipState`

This module analyzes the exact computational-basis action of the single-block GHZ fanout tree
circuit (`blockBellCircuitVec`) for both noiseless (`P = .bI`) and arbitrary rotated-Bell error
configurations `P : Fin D × Fin (2^k) → ABNBellLabel`, and combines it with the space-time tree
pebbling cut sign `treeCutSign` (`TreePebblingBarrier.lean`), final-layer Choi invariance
(`FrustrationFreeGroundState.lean`), and bulk Bell tail bounds (`BulkBellDistribution.lean`) to
prove the super-polynomial parent-Hamiltonian energy bound on `abnFlipState`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

private theorem ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-! ## 1. Computational-Basis Kets and `bellPauliStringOp` Action -/

/-- Computational-basis ket `|x⟩` on `ABNOut m`. -/
def outKet {m : ℕ} (x : ABNOut m) : ABNOut m → ℂ :=
  fun y => if y = x then 1 else 0

theorem zeroOutKet_eq_outKet (m : ℕ) : zeroOutKet m = outKet (0 : ABNOut m) := rfl

theorem mulVec_outKet {m : ℕ} (M : Matrix (ABNOut m) (ABNOut m) ℂ) (x : ABNOut m) :
    M *ᵥ outKet x = fun y => M y x := by
  funext y
  simp only [Matrix.mulVec, dotProduct, outKet, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
  · intro z _ hz; exact ite_false_of hz _ _
  · intro h; exact absurd (Finset.mem_univ x) h

/-- Bit-flip component (`X` exponent in `Fin 2`) of an `ABN24` Bell label. -/
def ABNBellLabel.xBit : ABNBellLabel → Fin 2
  | .bI  => 0
  | .bX  => 1
  | .bXZ => 1
  | .bZ  => 0

/-- Phase entry (`±1`) of `p.pauliMat` acting on input computational-basis bit `b : Fin 2`. -/
def ABNBellLabel.zSign (p : ABNBellLabel) (b : Fin 2) : ℂ :=
  p.pauliMat (b + p.xBit) b

theorem ABNBellLabel.pauliMat_apply_eq (p : ABNBellLabel) (a b : Fin 2) :
    p.pauliMat a b = if a = b + p.xBit then p.zSign b else 0 := by
  cases p <;> fin_cases a <;> fin_cases b <;> rfl

theorem bellPauliStringOp_mulVec_outKet {m : ℕ} (Q : Fin m → ABNBellLabel) (x : ABNOut m) :
    bellPauliStringOp Q *ᵥ outKet x =
      (∏ u : Fin m, (Q u).zSign (x u)) • outKet (x + fun u => (Q u).xBit) := by
  rw [mulVec_outKet]
  funext y
  unfold bellPauliStringOp outKet
  rw [Matrix.of_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hy : y = x + fun u => (Q u).xBit
  · rw [ite_true_of hy]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [ABNBellLabel.pauliMat_apply_eq]
    have hu : y u = x u + (Q u).xBit := congrFun hy u
    exact ite_true_of hu _ _
  · rw [ite_false_of hy]
    have hex : ∃ u : Fin m, y u ≠ x u + (Q u).xBit := by
      by_contra hnone
      apply hy; funext u
      by_contra hne; exact hnone ⟨u, hne⟩
    rcases hex with ⟨u₀, hu₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
    rw [ABNBellLabel.pauliMat_apply_eq]
    exact ite_false_of hu₀ _ _

theorem bellPauliStringOp_bI (m : ℕ) :
    bellPauliStringOp (fun _ : Fin m => ABNBellLabel.bI) = 1 := by
  ext x y
  unfold bellPauliStringOp
  rw [Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_true_of rfl]
    refine Finset.prod_eq_one fun u _ => ?_
    rcases fin2_eq_zero_or_one (x u) with h | h <;> rw [h] <;> rfl
  · rw [ite_false_of hxy]
    have hex : ∃ u : Fin m, x u ≠ y u := by
      by_contra hnone; apply hxy; funext u; by_contra hne; exact hnone ⟨u, hne⟩
    rcases hex with ⟨u₀, hu₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
    rw [ABNBellLabel.pauliMat_apply_eq]
    have hne' : x u₀ ≠ y u₀ + ABNBellLabel.bI.xBit := by simpa [ABNBellLabel.xBit] using hu₀
    exact ite_false_of hne' _ _

theorem dp0_cnotTreeSuffixX_bellXFlip_le {k : ℕ} (r : ℕ)
    (Q : Fin (2 ^ k) → ABNBellLabel) :
    dp0 (cnotTreeSuffixX k r (fun u => (Q u).xBit)) ≤
      (Finset.univ.filter fun u : Fin (2 ^ k) => Q u ≠ .bI).card := by
  let S0 := Finset.univ.filter fun u : Fin (2 ^ k) => Q u ≠ .bI
  let flipOn : Finset (Fin (2 ^ k)) → TreeBits k :=
    fun S u => if u ∈ S then (Q u).xBit else 0
  have hfull : (fun u : Fin (2 ^ k) => (Q u).xBit) = flipOn S0 := by
    funext u
    dsimp [flipOn, S0]
    by_cases hQ : Q u = .bI
    · have hnot : u ∉ Finset.univ.filter (fun v : Fin (2 ^ k) => Q v ≠ .bI) := by simp [hQ]
      rw [ite_false_of hnot, hQ]; rfl
    · have hmem : u ∈ Finset.univ.filter (fun v : Fin (2 ^ k) => Q v ≠ .bI) := by simp [hQ]
      rw [ite_true_of hmem]
  rw [hfull]
  have hrec : ∀ S : Finset (Fin (2 ^ k)),
      dp0 (cnotTreeSuffixX k r (flipOn S)) ≤ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        have h0 : flipOn ∅ = 0 := by funext u; simp [flipOn]
        rw [h0, cnotTreeSuffixX_zero, dp0_zero, Finset.card_empty]
    | @insert w s hw ih =>
        have hsplit : flipOn (insert w s) =
            (if (Q w).xBit = 1 then singleBit k w else 0) + flipOn s := by
          funext u
          change (if u ∈ insert w s then (Q u).xBit else 0) =
            (if (Q w).xBit = 1 then singleBit k w else 0) u +
              (if u ∈ s then (Q u).xBit else 0)
          by_cases huw : u = w
          · subst huw
            simp only [Finset.mem_insert_self, hw, ↓reduceIte, add_zero]
            by_cases hbit : (Q u).xBit = 1
            · simp [hbit, singleBit]
            · have hz : (Q u).xBit = 0 := by
                rcases fin2_eq_zero_or_one (Q u).xBit with h0 | h1
                · exact h0
                · exact absurd h1 hbit
              simp [hz]
          · have hmem_iff : (u ∈ insert w s) ↔ (u ∈ s) := by simp [huw]
            by_cases hbit : (Q w).xBit = 1
            · simp [hbit, singleBit, huw]
            · simp [hbit, huw]
        rw [hsplit, cnotTreeSuffixX_add, Finset.card_insert_of_notMem hw]
        have hhead : dp0 (cnotTreeSuffixX k r
            (if (Q w).xBit = 1 then singleBit k w else 0)) ≤ 1 := by
          split_ifs
          · exact dp0_cnotTreeSuffixX_singleBit_le_one k r w
          · rw [cnotTreeSuffixX_zero, dp0_zero]; omega
        have hadd := dp0_add_le
          (cnotTreeSuffixX k r (if (Q w).xBit = 1 then singleBit k w else 0))
          (cnotTreeSuffixX k r (flipOn s))
        omega
  exact hrec S0

/-! ## 2. Exact Action of `topStrideGates`, `blockCnotLevelGates`, and `blockLayerUnitary` -/

/-- The active `j = 0` root-pair gate `(0, 2^(k-1))` of `topStrideGates k hk U0`. -/
def topRootGate (k : ℕ) (hk : 1 ≤ k)
    (U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ABNTwoQubitGate (2 ^ k) where
  j₁ := ⟨0, by positivity⟩
  j₂ := ⟨2 ^ (k - 1), by
    have h1 := two_pow_pred_double hk
    have h2 : 0 < 2 ^ (k - 1) := by positivity
    omega⟩
  hne := by
    intro h
    have h1 : (0 : ℕ) = 2 ^ (k - 1) := congrArg Fin.val h
    have h2 : 0 < 2 ^ (k - 1) := by positivity
    omega
  U := U0

theorem prod_map_abnGateUnitary_topStrideGates (k : ℕ) (hk : 1 ≤ k)
    (U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((topStrideGates k hk U0).map abnGateUnitary).prod =
      abnGateUnitary (topRootGate k hk U0) := by
  unfold topStrideGates
  let m := 2 ^ (k - 1)
  have hm : 0 < m := by positivity
  let mkG : Fin m → ABNTwoQubitGate (2 ^ k) := fun j =>
    let hdbl := two_pow_pred_double hk
    { j₁ := ⟨j.1, by have := j.2; omega⟩
      j₂ := ⟨2 ^ (k - 1) + j.1, by have := j.2; omega⟩
      hne := by
        intro h
        have h1 : j.1 = 2 ^ (k - 1) + j.1 := congrArg Fin.val h
        omega
      U := if j.1 = 0 then U0 else gateId2 }
  have htail_one : ∀ L : List (Fin m), (∀ j ∈ L, j.1 ≠ 0) →
      ((L.map mkG).map abnGateUnitary).prod = 1 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons j js ih =>
        intro hL
        rw [List.map_cons, List.map_cons, List.prod_cons]
        have hj0 : j.1 ≠ 0 := hL j List.mem_cons_self
        have hU1 : (mkG j).U = 1 := by dsimp [mkG, gateId2]; exact ite_false_of hj0 _ _
        rw [abnGateUnitary_eq_one_of_U_eq_one hU1,
          ih (fun x hx => hL x (List.mem_cons_of_mem j hx)), one_mul]
  have hlen : 0 < (List.finRange m).length := by simp [hm]
  cases hfr : List.finRange m with
  | nil => rw [hfr] at hlen; simp at hlen
  | cons a rest =>
      have hnd : (a :: rest).Nodup := hfr ▸ List.nodup_finRange m
      have ha_eq : a = ⟨0, hm⟩ := by
        have hget : (List.finRange m)[0]'hlen = ⟨0, hm⟩ := by simp
        simpa [hfr] using hget
      have hrest_ne : ∀ j ∈ rest, j.1 ≠ 0 := by
        intro j hj hval
        have hjeq : j = a := by rw [ha_eq]; exact Fin.ext hval
        subst hjeq
        exact (List.nodup_cons.mp hnd).1 hj
      change (((a :: rest).map mkG).map abnGateUnitary).prod = _
      rw [List.map_cons, List.map_cons, List.prod_cons, htail_one rest hrest_ne, mul_one, ha_eq]
      rfl

theorem abnGateUnitary_topRootGate_gateId2 (k : ℕ) (hk : 1 ≤ k) :
    abnGateUnitary (topRootGate k hk gateId2) = 1 :=
  abnGateUnitary_eq_one_of_U_eq_one rfl

theorem abnGateUnitary_topRootGate_gateHadLeft_mulVec_outKet (k : ℕ) (hk : 1 ≤ k)
    (x : TreeBits k) :
    abnGateUnitary (topRootGate k hk gateHadLeft) *ᵥ outKet x =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (if x ⟨0, by positivity⟩ = 1 then -1 else 1)) • outKet x +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • outKet (x + singleBit k ⟨0, by positivity⟩) := by
  rw [mulVec_outKet]
  funext y
  let w0 : Fin (2 ^ k) := ⟨0, by positivity⟩
  let g := topRootGate k hk gateHadLeft
  have hj1 : g.j₁ = w0 := rfl
  have hj2_ne : g.j₂ ≠ w0 := g.hne.symm
  unfold abnGateUnitary outKet
  rw [Matrix.of_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hyx : y = x
  · subst hyx
    have hne_flip : y ≠ y + singleBit k w0 := by
      intro h
      have h0 := congrFun h w0
      change y w0 = y w0 + singleBit k w0 w0 at h0
      have hs : singleBit k w0 w0 = 1 := by simp [singleBit]
      rw [hs] at h0
      rcases fin2_eq_zero_or_one (y w0) with hb | hb <;> rw [hb] at h0 <;> revert h0 <;> decide
    rw [ite_true_of (fun _ _ _ => rfl), ite_true_of rfl, ite_false_of hne_flip, add_zero]
    change gateHadLeft (y w0, y g.j₂) (y w0, y g.j₂) = _
    unfold gateHadLeft
    rw [Matrix.of_apply, ite_true_of rfl]
    by_cases h1 : y w0 = 1
    · rw [ite_true_of ⟨h1, h1⟩, ite_true_of h1]
    · rw [ite_false_of (fun hc : y w0 = 1 ∧ y w0 = 1 => h1 hc.1), ite_false_of h1, mul_one]
  · by_cases hyf : y = x + singleBit k w0
    · rw [ite_false_of hyx, zero_add, ite_true_of hyf]
      have hout : ∀ w : Fin (2 ^ k), w ≠ g.j₁ → w ≠ g.j₂ → y w = x w := by
        intro w hw1 _
        rw [hyf]
        change x w + singleBit k w0 w = x w
        have hne0 : w ≠ w0 := hw1
        simp [singleBit, hne0]
      have hy_j2 : y g.j₂ = x g.j₂ := by
        rw [hyf]
        change x g.j₂ + singleBit k w0 g.j₂ = x g.j₂
        simp [singleBit, hj2_ne]
      have hy_w0 : y w0 = x w0 + 1 := by
        rw [hyf]
        change x w0 + singleBit k w0 w0 = x w0 + 1
        simp [singleBit]
      rw [ite_true_of hout]
      change gateHadLeft (y w0, y g.j₂) (x w0, x g.j₂) = _
      unfold gateHadLeft
      rw [Matrix.of_apply, hy_j2, ite_true_of rfl, hy_w0]
      have hnot11 : ¬ (x w0 + 1 = 1 ∧ x w0 = 1) := by
        rcases fin2_eq_zero_or_one (x w0) with hb | hb <;> rw [hb] <;> decide
      rw [ite_false_of hnot11, mul_one]
    · rw [ite_false_of hyx, ite_false_of hyf, add_zero]
      have hex : ∃ w : Fin (2 ^ k), w ≠ w0 ∧ y w ≠ x w := by
        by_contra hnone
        have hall : ∀ w : Fin (2 ^ k), w ≠ w0 → y w = x w := by
          intro w hw; by_contra hne; exact hnone ⟨w, hw, hne⟩
        by_cases h0 : y w0 = x w0
        · apply hyx; funext w
          by_cases hw : w = w0
          · subst hw; exact h0
          · exact hall w hw
        · apply hyf; funext w
          by_cases hw : w = w0
          · subst hw
            change y w0 = x w0 + singleBit k w0 w0
            simp only [singleBit, ↓reduceIte]
            rcases fin2_eq_zero_or_one (y w0) with hy0 | hy1 <;>
              rcases fin2_eq_zero_or_one (x w0) with hx0 | hx1
            · exact absurd (hy0.trans hx0.symm) h0
            · rw [hy0, hx1]; decide
            · rw [hy1, hx0]; decide
            · exact absurd (hy1.trans hx1.symm) h0
          · change y w = x w + singleBit k w0 w
            simp [singleBit, hw, hall w hw]
      rcases hex with ⟨w₁, hw1_ne0, hw1_ney⟩
      by_cases hw1_j2 : w₁ = g.j₂
      · subst hw1_j2
        split_ifs with hc
        · change gateHadLeft (y w0, y g.j₂) (x w0, x g.j₂) = 0
          unfold gateHadLeft
          rw [Matrix.of_apply, ite_false_of hw1_ney]
        · rfl
      · have hnot_c : ¬ (∀ w : Fin (2 ^ k), w ≠ g.j₁ → w ≠ g.j₂ → y w = x w) :=
          fun hc => hw1_ney (hc w₁ hw1_ne0 hw1_j2)
        exact ite_false_of hnot_c _ _

theorem abnGateUnitary_topRootGate_gateCNOT_mulVec_outKet (k' : ℕ)
    (x : TreeBits (k' + 1)) :
    abnGateUnitary (topRootGate (k' + 1) (Nat.succ_pos k') gateCNOT) *ᵥ outKet x =
      outKet (cnotTopX x) := by
  rw [mulVec_outKet]
  funext y
  let g := topRootGate (k' + 1) (Nat.succ_pos k') gateCNOT
  have hj1_val : g.j₁.1 = 0 := rfl
  have hj2_val : g.j₂.1 = 2 ^ k' := rfl
  have htop_j1 : cnotTopX x g.j₁ = x g.j₁ := by
    unfold cnotTopX joinHalves leftHalf
    have hlt : g.j₁.1 < 2 ^ k' := by rw [hj1_val]; positivity
    simp [hlt]
  have htop_j2 : cnotTopX x g.j₂ = x g.j₁ + x g.j₂ := by
    have h2pos : 0 < 2 ^ k' := by positivity
    unfold cnotTopX joinHalves
    have hnlt : ¬ (g.j₂.1 < 2 ^ k') := by rw [hj2_val]; omega
    simp only [hnlt, ↓reduceDIte, Pi.add_apply]
    have hsub0 : g.j₂.1 - 2 ^ k' = 0 := by rw [hj2_val]; omega
    have hfin0 : (⟨g.j₂.1 - 2 ^ k', by
        have := lt_two_pow_succ_double g.j₂.2; omega⟩ : Fin (2 ^ k')) = ⟨0, h2pos⟩ :=
      Fin.ext hsub0
    rw [hfin0]
    have hr : rightHalf x ⟨0, h2pos⟩ = x g.j₂ := rfl
    have hl : leftHalf x ⟨0, h2pos⟩ = x g.j₁ := rfl
    have hs : singleBit k' ⟨0, h2pos⟩ ⟨0, h2pos⟩ = 1 := by simp [singleBit]
    rw [hr, hl]
    by_cases h1 : x g.j₁ = 1
    · rw [ite_true_of h1, hs, h1, add_comm]
    · rw [ite_false_of h1]
      have hz0 : (0 : TreeBits k') ⟨0, h2pos⟩ = 0 := rfl
      have hx0 : x g.j₁ = 0 := by
        rcases fin2_eq_zero_or_one (x g.j₁) with hb | hb
        · exact hb
        · exact absurd hb h1
      rw [hz0, hx0, add_zero, zero_add]
  have htop_other : ∀ w : Fin (2 ^ (k' + 1)), w ≠ g.j₁ → w ≠ g.j₂ → cnotTopX x w = x w := by
    intro w _ hw2
    have h2pos : 0 < 2 ^ k' := by positivity
    unfold cnotTopX joinHalves
    by_cases hw_lt : w.1 < 2 ^ k'
    · simp [hw_lt, leftHalf]
    · simp only [hw_lt, ↓reduceDIte, Pi.add_apply]
      let u : Fin (2 ^ k') := ⟨w.1 - 2 ^ k', by have := lt_two_pow_succ_double w.2; omega⟩
      have hne0 : u ≠ ⟨0, h2pos⟩ := by
        intro h
        have hv : w.1 - 2 ^ k' = 0 := congrArg Fin.val h
        apply hw2; ext; rw [hj2_val]; omega
      have hr : rightHalf x u = x w := by
        unfold rightHalf; congr 1; ext; dsimp [u]; omega
      have hzero_bit : (if leftHalf x ⟨0, h2pos⟩ = 1 then singleBit k' ⟨0, h2pos⟩ else 0) u = 0 := by
        by_cases hc : leftHalf x ⟨0, h2pos⟩ = 1
        · rw [ite_true_of hc]; unfold singleBit; exact ite_false_of hne0 _ _
        · rw [ite_false_of hc]; rfl
      change rightHalf x u +
        (if leftHalf x ⟨0, h2pos⟩ = 1 then singleBit k' ⟨0, h2pos⟩ else 0) u = x w
      rw [hr, hzero_bit, add_zero]
  unfold abnGateUnitary outKet
  rw [Matrix.of_apply]
  by_cases hy : y = cnotTopX x
  · subst hy
    rw [ite_true_of htop_other, ite_true_of rfl]
    change gateCNOT (cnotTopX x g.j₁, cnotTopX x g.j₂) (x g.j₁, x g.j₂) = 1
    unfold gateCNOT
    rw [Matrix.of_apply, htop_j1, htop_j2, ite_true_of ⟨rfl, rfl⟩]
  · rw [ite_false_of hy]
    split_ifs with hc
    · change gateCNOT (y g.j₁, y g.j₂) (x g.j₁, x g.j₂) = 0
      unfold gateCNOT
      rw [Matrix.of_apply]
      have hnot : ¬ (y g.j₁ = x g.j₁ ∧ y g.j₂ = x g.j₁ + x g.j₂) := by
        rintro ⟨h1, h2⟩
        apply hy; funext w
        by_cases a : w = g.j₁
        · subst a; exact h1.trans htop_j1.symm
        · by_cases b : w = g.j₂
          · subst b; exact h2.trans htop_j2.symm
          · exact (hc w a b).trans (htop_other w a b).symm
      exact ite_false_of hnot _ _
    · rfl

/-- Embed a left-half state vector `vL` paired with computational basisket `|xR⟩` on the right half. -/
private def embedLeft {k : ℕ} (vL : TreeBits k → ℂ) (xR : TreeBits k) : TreeBits (k + 1) → ℂ :=
  fun y => if rightHalf y = xR then vL (leftHalf y) else 0

/-- Embed a right-half state vector `vR` paired with computational basis ket `|xL⟩` on the left half. -/
private def embedRight {k : ℕ} (xL : TreeBits k) (vR : TreeBits k → ℂ) : TreeBits (k + 1) → ℂ :=
  fun y => if leftHalf y = xL then vR (rightHalf y) else 0

private theorem embedLeft_outKet {k : ℕ} (xL xR : TreeBits k) :
    embedLeft (outKet xL) xR = outKet (joinHalves xL xR) := by
  funext y
  unfold embedLeft outKet
  by_cases hR : rightHalf y = xR
  · rw [ite_true_of hR]
    by_cases hL : leftHalf y = xL
    · have hy : y = joinHalves xL xR :=
        ext_halves (by rw [hL, leftHalf_joinHalves]) (by rw [hR, rightHalf_joinHalves])
      rw [ite_true_of hL, ite_true_of hy]
    · have hy : y ≠ joinHalves xL xR := fun h => hL (by rw [h, leftHalf_joinHalves])
      rw [ite_false_of hL, ite_false_of hy]
  · rw [ite_false_of hR]
    have hy : y ≠ joinHalves xL xR := fun h => hR (by rw [h, rightHalf_joinHalves])
    exact (ite_false_of hy _ _).symm

private theorem embedRight_outKet {k : ℕ} (xL xR : TreeBits k) :
    embedRight xL (outKet xR) = outKet (joinHalves xL xR) := by
  funext y
  unfold embedRight outKet
  by_cases hL : leftHalf y = xL
  · rw [ite_true_of hL]
    by_cases hR : rightHalf y = xR
    · have hy : y = joinHalves xL xR :=
        ext_halves (by rw [hL, leftHalf_joinHalves]) (by rw [hR, rightHalf_joinHalves])
      rw [ite_true_of hR, ite_true_of hy]
    · have hy : y ≠ joinHalves xL xR := fun h => hR (by rw [h, rightHalf_joinHalves])
      rw [ite_false_of hR, ite_false_of hy]
  · rw [ite_false_of hL]
    have hy : y ≠ joinHalves xL xR := fun h => hL (by rw [h, leftHalf_joinHalves])
    exact (ite_false_of hy _ _).symm

private theorem abnGateUnitary_liftLeftHalf_mulVec {k : ℕ} (g : ABNTwoQubitGate (2 ^ k))
    (vL : TreeBits k → ℂ) (xR : TreeBits k) :
    abnGateUnitary (liftLeftHalf k g) *ᵥ embedLeft vL xR =
      embedLeft (abnGateUnitary g *ᵥ vL) xR := by
  funext y
  simp only [Matrix.mulVec, dotProduct, embedLeft]
  let e : (TreeBits k × TreeBits k) ≃ TreeBits (k + 1) :=
    { toFun := fun p => joinHalves p.1 p.2
      invFun := fun z => (leftHalf z, rightHalf z)
      left_inv := fun ⟨a, b⟩ => Prod.ext (leftHalf_joinHalves a b) (rightHalf_joinHalves a b)
      right_inv := joinHalves_halves }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hswap : (∑ zL : TreeBits k, ∑ zR : TreeBits k,
      abnGateUnitary (liftLeftHalf k g) y (e (zL, zR)) *
        (if rightHalf (e (zL, zR)) = xR then vL (leftHalf (e (zL, zR))) else 0)) =
      ∑ zR : TreeBits k, ∑ zL : TreeBits k,
        abnGateUnitary (liftLeftHalf k g) y (joinHalves zL zR) *
          (if zR = xR then vL zL else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zR _ => Finset.sum_congr rfl fun zL _ => ?_
    have he : e (zL, zR) = joinHalves zL zR := rfl
    have hL : leftHalf (e (zL, zR)) = zL := leftHalf_joinHalves zL zR
    have hR : rightHalf (e (zL, zR)) = zR := rightHalf_joinHalves zL zR
    have hite : (if rightHalf (e (zL, zR)) = xR then vL (leftHalf (e (zL, zR))) else 0) =
        (if zR = xR then vL zL else 0) := by
      by_cases hzR : zR = xR
      · rw [ite_true_of (hR.trans hzR), ite_true_of hzR, hL]
      · rw [ite_false_of (fun h => hzR (hR.symm.trans h)), ite_false_of hzR]
    rw [hite, he]
  rw [hswap, Finset.sum_eq_single xR]
  · by_cases hR : rightHalf y = xR
    · rw [ite_true_of hR]
      refine Finset.sum_congr rfl fun zL _ => ?_
      rw [ite_true_of rfl]
      congr 1
      unfold abnGateUnitary
      rw [Matrix.of_apply, Matrix.of_apply]
      have hiff : (∀ w : Fin (2 ^ (k + 1)),
          w ≠ (liftLeftHalf k g).j₁ → w ≠ (liftLeftHalf k g).j₂ → y w = joinHalves zL xR w) ↔
          (∀ u : Fin (2 ^ k), u ≠ g.j₁ → u ≠ g.j₂ → leftHalf y u = zL u) := by
        constructor
        · intro hc u hu1 hu2
          have h := hc ⟨u.1, by rw [Nat.pow_succ]; have := u.2; omega⟩
            (fun heq => hu1 (Fin.ext (by simpa [liftLeftHalf] using congrArg Fin.val heq)))
            (fun heq => hu2 (Fin.ext (by simpa [liftLeftHalf] using congrArg Fin.val heq)))
          simpa [joinHalves, u.2, leftHalf] using h
        · intro hc w hw1 hw2
          unfold joinHalves
          by_cases hw : w.1 < 2 ^ k
          · simp only [hw, ↓reduceDIte]
            exact hc ⟨w.1, hw⟩
              (fun heq => hw1 (Fin.ext (by simpa [liftLeftHalf] using congrArg Fin.val heq)))
              (fun heq => hw2 (Fin.ext (by simpa [liftLeftHalf] using congrArg Fin.val heq)))
          · simp only [hw, ↓reduceDIte]
            have hr := congrFun hR ⟨w.1 - 2 ^ k, by have := lt_two_pow_succ_double w.2; omega⟩
            dsimp [rightHalf] at hr
            have hidx : 2 ^ k + (w.1 - 2 ^ k) = w.1 := by omega
            simpa [hidx] using hr
      by_cases hc : ∀ u : Fin (2 ^ k), u ≠ g.j₁ → u ≠ g.j₂ → leftHalf y u = zL u
      · rw [ite_true_of (hiff.mpr hc), ite_true_of hc]
        have hy1 : y (liftLeftHalf k g).j₁ = leftHalf y g.j₁ := rfl
        have hy2 : y (liftLeftHalf k g).j₂ = leftHalf y g.j₂ := rfl
        have hz1 : joinHalves zL xR (liftLeftHalf k g).j₁ = zL g.j₁ := by
          unfold joinHalves; dsimp [liftLeftHalf]; simp [g.j₁.2]
        have hz2 : joinHalves zL xR (liftLeftHalf k g).j₂ = zL g.j₂ := by
          unfold joinHalves; dsimp [liftLeftHalf]; simp [g.j₂.2]
        rw [hy1, hy2, hz1, hz2]; rfl
      · rw [ite_false_of (fun h => hc (hiff.mp h)), ite_false_of hc]
    · rw [ite_false_of hR]
      refine Finset.sum_eq_zero fun zL _ => ?_
      have hex : ∃ u : Fin (2 ^ k), rightHalf y u ≠ xR u := by
        by_contra hnone; apply hR; funext u; by_contra hne; exact hnone ⟨u, hne⟩
      rcases hex with ⟨u₀, hu₀⟩
      unfold abnGateUnitary
      rw [Matrix.of_apply]
      have hnot_c : ¬ (∀ w : Fin (2 ^ (k + 1)),
          w ≠ (liftLeftHalf k g).j₁ → w ≠ (liftLeftHalf k g).j₂ → y w = joinHalves zL xR w) := by
        intro hc
        let w₀ : Fin (2 ^ (k + 1)) := ⟨2 ^ k + u₀.1, by rw [Nat.pow_succ]; have := u₀.2; omega⟩
        have hw1 : w₀ ≠ (liftLeftHalf k g).j₁ := by
          intro h; have hv := congrArg Fin.val h; dsimp [w₀, liftLeftHalf] at hv
          have := g.j₁.2; omega
        have hw2 : w₀ ≠ (liftLeftHalf k g).j₂ := by
          intro h; have hv := congrArg Fin.val h; dsimp [w₀, liftLeftHalf] at hv
          have := g.j₂.2; omega
        have h := hc w₀ hw1 hw2
        unfold joinHalves at h
        have hnlt : ¬ (w₀.1 < 2 ^ k) := by dsimp [w₀]; omega
        simp only [hnlt, ↓reduceDIte] at h
        apply hu₀
        simpa [rightHalf, w₀] using h
      rw [ite_false_of hnot_c, zero_mul]
  · intro zR _ hzR
    refine Finset.sum_eq_zero fun zL _ => ?_
    rw [ite_false_of hzR, mul_zero]
  · intro h; exact absurd (Finset.mem_univ xR) h

private theorem abnGateUnitary_liftRightHalf_mulVec {k : ℕ} (g : ABNTwoQubitGate (2 ^ k))
    (xL : TreeBits k) (vR : TreeBits k → ℂ) :
    abnGateUnitary (liftRightHalf k g) *ᵥ embedRight xL vR =
      embedRight xL (abnGateUnitary g *ᵥ vR) := by
  funext y
  simp only [Matrix.mulVec, dotProduct, embedRight]
  let e : (TreeBits k × TreeBits k) ≃ TreeBits (k + 1) :=
    { toFun := fun p => joinHalves p.1 p.2
      invFun := fun z => (leftHalf z, rightHalf z)
      left_inv := fun ⟨a, b⟩ => Prod.ext (leftHalf_joinHalves a b) (rightHalf_joinHalves a b)
      right_inv := joinHalves_halves }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hclean : (∑ zL : TreeBits k, ∑ zR : TreeBits k,
      abnGateUnitary (liftRightHalf k g) y (e (zL, zR)) *
        (if leftHalf (e (zL, zR)) = xL then vR (rightHalf (e (zL, zR))) else 0)) =
      ∑ zL : TreeBits k, ∑ zR : TreeBits k,
        abnGateUnitary (liftRightHalf k g) y (joinHalves zL zR) *
          (if zL = xL then vR zR else 0) := by
    refine Finset.sum_congr rfl fun zL _ => Finset.sum_congr rfl fun zR _ => ?_
    have he : e (zL, zR) = joinHalves zL zR := rfl
    have hL : leftHalf (e (zL, zR)) = zL := leftHalf_joinHalves zL zR
    have hR : rightHalf (e (zL, zR)) = zR := rightHalf_joinHalves zL zR
    have hite : (if leftHalf (e (zL, zR)) = xL then vR (rightHalf (e (zL, zR))) else 0) =
        (if zL = xL then vR zR else 0) := by
      by_cases hzL : zL = xL
      · rw [ite_true_of (hL.trans hzL), ite_true_of hzL, hR]
      · rw [ite_false_of (fun h => hzL (hL.symm.trans h)), ite_false_of hzL]
    rw [hite, he]
  rw [hclean, Finset.sum_eq_single xL]
  · by_cases hL : leftHalf y = xL
    · rw [ite_true_of hL]
      refine Finset.sum_congr rfl fun zR _ => ?_
      rw [ite_true_of rfl]
      congr 1
      unfold abnGateUnitary
      rw [Matrix.of_apply, Matrix.of_apply]
      have hiff : (∀ w : Fin (2 ^ (k + 1)),
          w ≠ (liftRightHalf k g).j₁ → w ≠ (liftRightHalf k g).j₂ → y w = joinHalves xL zR w) ↔
          (∀ u : Fin (2 ^ k), u ≠ g.j₁ → u ≠ g.j₂ → rightHalf y u = zR u) := by
        constructor
        · intro hc u hu1 hu2
          let w : Fin (2 ^ (k + 1)) := ⟨2 ^ k + u.1, by rw [Nat.pow_succ]; have := u.2; omega⟩
          have hw1 : w ≠ (liftRightHalf k g).j₁ := by
            intro h; have hv := congrArg Fin.val h; dsimp [w, liftRightHalf] at hv
            exact hu1 (Fin.ext (by omega))
          have hw2 : w ≠ (liftRightHalf k g).j₂ := by
            intro h; have hv := congrArg Fin.val h; dsimp [w, liftRightHalf] at hv
            exact hu2 (Fin.ext (by omega))
          have h := hc w hw1 hw2
          unfold joinHalves at h
          have hnlt : ¬ (w.1 < 2 ^ k) := by dsimp [w]; omega
          simp only [hnlt, ↓reduceDIte] at h
          simpa [rightHalf, w] using h
        · intro hc w hw1 hw2
          unfold joinHalves
          by_cases hw : w.1 < 2 ^ k
          · simp only [hw, ↓reduceDIte]
            exact congrFun hL ⟨w.1, hw⟩
          · simp only [hw, ↓reduceDIte]
            let u : Fin (2 ^ k) := ⟨w.1 - 2 ^ k, by have := lt_two_pow_succ_double w.2; omega⟩
            have hu1 : u ≠ g.j₁ := by
              intro h; apply hw1; ext; dsimp [liftRightHalf]
              have hv : w.1 - 2 ^ k = g.j₁.1 := congrArg Fin.val h; omega
            have hu2 : u ≠ g.j₂ := by
              intro h; apply hw2; ext; dsimp [liftRightHalf]
              have hv : w.1 - 2 ^ k = g.j₂.1 := congrArg Fin.val h; omega
            have hr := hc u hu1 hu2
            dsimp [rightHalf, u] at hr
            have hidx : 2 ^ k + (w.1 - 2 ^ k) = w.1 := by omega
            simpa [hidx] using hr
      by_cases hc : ∀ u : Fin (2 ^ k), u ≠ g.j₁ → u ≠ g.j₂ → rightHalf y u = zR u
      · rw [ite_true_of (hiff.mpr hc), ite_true_of hc]
        have hy1 : y (liftRightHalf k g).j₁ = rightHalf y g.j₁ := rfl
        have hy2 : y (liftRightHalf k g).j₂ = rightHalf y g.j₂ := rfl
        have hz1 : joinHalves xL zR (liftRightHalf k g).j₁ = zR g.j₁ := by
          unfold joinHalves; dsimp [liftRightHalf]
          have hnlt : ¬ (2 ^ k + g.j₁.1 < 2 ^ k) := by omega
          simp [hnlt]
        have hz2 : joinHalves xL zR (liftRightHalf k g).j₂ = zR g.j₂ := by
          unfold joinHalves; dsimp [liftRightHalf]
          have hnlt : ¬ (2 ^ k + g.j₂.1 < 2 ^ k) := by omega
          simp [hnlt]
        rw [hy1, hy2, hz1, hz2]; rfl
      · rw [ite_false_of (fun h => hc (hiff.mp h)), ite_false_of hc]
    · rw [ite_false_of hL]
      refine Finset.sum_eq_zero fun zR _ => ?_
      have hex : ∃ u : Fin (2 ^ k), leftHalf y u ≠ xL u := by
        by_contra hnone; apply hL; funext u; by_contra hne; exact hnone ⟨u, hne⟩
      rcases hex with ⟨u₀, hu₀⟩
      unfold abnGateUnitary
      rw [Matrix.of_apply]
      have hnot_c : ¬ (∀ w : Fin (2 ^ (k + 1)),
          w ≠ (liftRightHalf k g).j₁ → w ≠ (liftRightHalf k g).j₂ → y w = joinHalves xL zR w) := by
        intro hc
        let w₀ : Fin (2 ^ (k + 1)) := ⟨u₀.1, by rw [Nat.pow_succ]; have := u₀.2; omega⟩
        have hw1 : w₀ ≠ (liftRightHalf k g).j₁ := by
          intro h; have hv := congrArg Fin.val h; dsimp [w₀, liftRightHalf] at hv
          have := u₀.2; omega
        have hw2 : w₀ ≠ (liftRightHalf k g).j₂ := by
          intro h; have hv := congrArg Fin.val h; dsimp [w₀, liftRightHalf] at hv
          have := u₀.2; omega
        have h := hc w₀ hw1 hw2
        unfold joinHalves at h
        have hlt_w0 : w₀.1 < 2 ^ k := u₀.2
        simp only [hlt_w0, ↓reduceDIte] at h
        exact hu₀ h
      rw [ite_false_of hnot_c, zero_mul]
  · intro zL _ hzL
    refine Finset.sum_eq_zero fun zR _ => ?_
    rw [ite_false_of hzL, mul_zero]
  · intro h; exact absurd (Finset.mem_univ xL) h

private theorem prod_liftLeftHalf_mulVec {k : ℕ} (L : List (ABNTwoQubitGate (2 ^ k)))
    (vL : TreeBits k → ℂ) (xR : TreeBits k) :
    ((L.map (liftLeftHalf k)).map abnGateUnitary).prod *ᵥ embedLeft vL xR =
      embedLeft ((L.map abnGateUnitary).prod *ᵥ vL) xR := by
  induction L with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [ih, abnGateUnitary_liftLeftHalf_mulVec]

private theorem prod_liftRightHalf_mulVec {k : ℕ} (L : List (ABNTwoQubitGate (2 ^ k)))
    (xL : TreeBits k) (vR : TreeBits k → ℂ) :
    ((L.map (liftRightHalf k)).map abnGateUnitary).prod *ᵥ embedRight xL vR =
      embedRight xL ((L.map abnGateUnitary).prod *ᵥ vR) := by
  induction L with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [ih, abnGateUnitary_liftRightHalf_mulVec]

theorem prod_blockCnotLevelGates_mulVec_outKet :
    ∀ (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (x : TreeBits k),
      ((blockCnotLevelGates k hk s).map abnGateUnitary).prod *ᵥ outKet x =
        outKet (cnotTreeLayerX k s x)
  | 0, hk, _, _ => absurd hk (by omega)
  | k' + 1, hk, 0, x => by
      unfold blockCnotLevelGates cnotTreeLayerX
      rw [prod_map_abnGateUnitary_topStrideGates,
        abnGateUnitary_topRootGate_gateCNOT_mulVec_outKet]
  | 1, hk, s + 1, x => by
      unfold blockCnotLevelGates
      rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2,
        Matrix.one_mulVec]
      have hx : cnotTreeLayerX 1 (s + 1) x = x := by
        change joinHalves (cnotTreeLayerX 0 s (leftHalf x))
          (cnotTreeLayerX 0 s (rightHalf x)) = x
        unfold cnotTreeLayerX
        exact joinHalves_halves x
      rw [hx]
  | k' + 2, _, s + 1, x => by
      unfold blockCnotLevelGates
      rw [List.map_append, List.prod_append, ← Matrix.mulVec_mulVec]
      conv_lhs =>
        arg 2; arg 2
        rw [← joinHalves_halves x, ← embedRight_outKet]
      rw [prod_liftRightHalf_mulVec,
        prod_blockCnotLevelGates_mulVec_outKet (k' + 1) (Nat.succ_pos k') s (rightHalf x),
        embedRight_outKet, ← embedLeft_outKet, prod_liftLeftHalf_mulVec,
        prod_blockCnotLevelGates_mulVec_outKet (k' + 1) (Nat.succ_pos k') s (leftHalf x),
        embedLeft_outKet]
      rfl

theorem blockLayerUnitary_succ_mulVec_outKet (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (x : TreeBits k) :
    ∃ y : TreeBits k,
      blockLayerUnitary k hk (s + 1) *ᵥ outKet x = outKet y ∧
      cnotTreeSuffixX k (s + 1) y = cnotTreeSuffixX k s x := by
  unfold blockLayerUnitary blockLayerGates
  by_cases hs : s < k
  · simp only [hs, ↓reduceIte]
    refine ⟨cnotTreeLayerX k s x, prod_blockCnotLevelGates_mulVec_outKet k hk s x, ?_⟩
    exact (cnotTreeSuffixX_of_lt hs x).symm
  · simp only [hs, ↓reduceIte]
    refine ⟨x, ?_, ?_⟩
    · rw [prod_map_abnGateUnitary_topStrideGates, abnGateUnitary_topRootGate_gateId2,
        Matrix.one_mulVec]
    · rw [cnotTreeSuffixX_of_not_lt (by omega), cnotTreeSuffixX_of_not_lt hs]

/-! ## 3. Exact Noiseless Output `|GHZ_+⟩` and General Bell-Fault Support Bound -/

/-- Exact noiseless output (`P = fun _ => .bI`, `k + 1 ≤ D`): `blockBellCircuitVec` outputs the
`2^k`-qubit `|GHZ_+⟩` state `((√2)⁻¹) • (|0^{2^k}⟩ + |1^{2^k}⟩)`. -/
theorem blockBellCircuitVec_bI {D k : ℕ} (hk : 1 ≤ k) (hkD : k + 1 ≤ D) :
    blockBellCircuitVec k hk D (fun _ => ABNBellLabel.bI) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (outKet 0 + outKet (onesBits k)) := by
  let P0 : Fin D × Fin (2 ^ k) → ABNBellLabel := fun _ => .bI
  have hprefix : ∀ (t : ℕ) (ht : t ≤ D), 1 ≤ t →
      ∃ v : TreeBits k,
        blockPrefixVec D k hk P0 t ht =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (outKet 0 + outKet v) ∧
        cnotTreeSuffixX k (t - 1) v = onesBits k := by
    intro t
    induction t with
    | zero => intro _ h1; omega
    | succ s ih =>
        intro ht _
        by_cases hs0 : s = 0
        · subst hs0
          refine ⟨singleBit k ⟨0, by positivity⟩, ?_, cnotTreeSuffixX_root k⟩
          change blockLayerUnitary k hk 0 *ᵥ
            (bellPauliStringOp (fun u : Fin (2 ^ k) => P0 (⟨0, ht⟩, u)) *ᵥ
              zeroOutKet (2 ^ k)) = _
          have hP : (fun u : Fin (2 ^ k) => P0 (⟨0, ht⟩, u)) = fun _ => .bI := rfl
          rw [hP, bellPauliStringOp_bI, Matrix.one_mulVec, zeroOutKet_eq_outKet]
          unfold blockLayerUnitary blockLayerGates
          rw [prod_map_abnGateUnitary_topStrideGates,
            abnGateUnitary_topRootGate_gateHadLeft_mulVec_outKet]
          have h0 : (0 : TreeBits k) ⟨0, by positivity⟩ = 0 := rfl
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          rw [h0, ite_false_of h01, mul_one, zero_add, smul_add]
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 1 := Nat.exists_eq_succ_of_ne_zero hs0
          obtain ⟨v_prev, hv_eq, hv_suf⟩ := ih (Nat.le_of_succ_le ht) (by omega)
          obtain ⟨u_next, hu_ket, _⟩ := blockLayerUnitary_succ_mulVec_outKet k hk m 0
          obtain ⟨v_next, hv_ket, hv_suf'⟩ :=
            blockLayerUnitary_succ_mulVec_outKet k hk m v_prev
          have hu_zero : u_next = 0 := by
            unfold blockLayerUnitary blockLayerGates at hu_ket
            dsimp only at hu_ket
            by_cases hlt : m < k
            · rw [ite_true_of hlt, prod_blockCnotLevelGates_mulVec_outKet,
                cnotTreeLayerX_zero] at hu_ket
              have hval := congrFun hu_ket 0
              unfold outKet at hval
              by_contra hne
              rw [ite_true_of rfl, ite_false_of (Ne.symm hne)] at hval
              exact one_ne_zero hval
            · rw [ite_false_of hlt, prod_map_abnGateUnitary_topStrideGates,
                abnGateUnitary_topRootGate_gateId2, Matrix.one_mulVec] at hu_ket
              have hval := congrFun hu_ket 0
              unfold outKet at hval
              by_contra hne
              rw [ite_true_of rfl, ite_false_of (Ne.symm hne)] at hval
              exact one_ne_zero hval
          refine ⟨v_next, ?_, ?_⟩
          · change blockLayerUnitary k hk (m + 1) *ᵥ
              (bellPauliStringOp (fun u : Fin (2 ^ k) => P0 (⟨m + 1, ht⟩, u)) *ᵥ
                blockPrefixVec D k hk P0 (m + 1) (Nat.le_of_succ_le ht)) = _
            have hP : (fun u : Fin (2 ^ k) => P0 (⟨m + 1, ht⟩, u)) = fun _ => .bI := rfl
            rw [hP, bellPauliStringOp_bI, Matrix.one_mulVec, hv_eq, Matrix.mulVec_smul,
              Matrix.mulVec_add, hu_ket, hv_ket, hu_zero]
          · simp only [Nat.add_sub_cancel] at hv_suf ⊢
            exact hv_suf'.trans hv_suf
  obtain ⟨v, hv_eq, hv_suf⟩ := hprefix D (le_refl D) (by omega)
  have hv_ones : v = onesBits k := by
    rw [cnotTreeSuffixX_of_not_lt (by omega)] at hv_suf
    exact hv_suf
  rw [hv_ones] at hv_eq
  have hfin : blockPrefixVec D k hk P0 D (le_refl D) = blockBellCircuitVec k hk D P0 := by
    rw [blockPrefixVec_eq_blockBellCircuitVec]
  exact hfin.symm.trans hv_eq

/-- **General Bell-Fault Support Bound (`k + 1 ≤ D`):**
For every bulk Bell assignment `P : Fin D × Fin (2^k) → ABNBellLabel`, every computational-basis
string `y` in the support of `blockBellCircuitVec k hk D P` satisfies
`dp0 y ≤ |{loc : P loc ≠ .bI}| + 1`. -/
theorem dp0_le_bellWeight_add_one_of_blockBellCircuitVec_ne_zero
    {D k : ℕ} (hk : 1 ≤ k) (hkD : k + 1 ≤ D)
    (P : Fin D × Fin (2 ^ k) → ABNBellLabel) (y : TreeBits k)
    (hy : blockBellCircuitVec k hk D P y ≠ 0) :
    dp0 y ≤ (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => P loc ≠ .bI).card + 1 := by
  have hprefix : ∀ (t : ℕ) (ht : t ≤ D), 1 ≤ t →
      ∃ (γ₀ γ₁ : ℂ) (u v : TreeBits k),
        blockPrefixVec D k hk P t ht = γ₀ • outKet u + γ₁ • outKet v ∧
        cnotTreeSuffixX k (t - 1) v = cnotTreeSuffixX k (t - 1) u + onesBits k ∧
        dp0 (cnotTreeSuffixX k (t - 1) u) ≤
          (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => loc.1.1 < t ∧ P loc ≠ .bI).card := by
    intro t
    induction t with
    | zero => intro _ h1; omega
    | succ s ih =>
        intro ht _
        by_cases hs0 : s = 0
        · subst hs0
          let Q0 : Fin (2 ^ k) → ABNBellLabel := fun u => P (⟨0, ht⟩, u)
          let x0 : TreeBits k := fun u => (Q0 u).xBit
          let ph0 : ℂ := ∏ u : Fin (2 ^ k), (Q0 u).zSign 0
          let cL : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (if x0 ⟨0, by positivity⟩ = 1 then -1 else 1)
          let cR : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          refine ⟨ph0 * cL, ph0 * cR, x0, x0 + singleBit k ⟨0, by positivity⟩, ?_, ?_, ?_⟩
          · change blockLayerUnitary k hk 0 *ᵥ
              (bellPauliStringOp Q0 *ᵥ zeroOutKet (2 ^ k)) = _
            rw [zeroOutKet_eq_outKet, bellPauliStringOp_mulVec_outKet]
            have h0add : (0 : TreeBits k) + x0 = x0 := zero_add x0
            change blockLayerUnitary k hk 0 *ᵥ (ph0 • outKet ((0 : TreeBits k) + x0)) = _
            rw [h0add, Matrix.mulVec_smul]
            unfold blockLayerUnitary blockLayerGates
            rw [prod_map_abnGateUnitary_topStrideGates,
              abnGateUnitary_topRootGate_gateHadLeft_mulVec_outKet, smul_add, smul_smul, smul_smul]
          · simp only [Nat.sub_self, cnotTreeSuffixX_add, cnotTreeSuffixX_root]
          · simp only [Nat.sub_self]
            have hcard : (Finset.univ.filter fun u : Fin (2 ^ k) => Q0 u ≠ .bI).card =
                (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                  loc.1.1 < 1 ∧ P loc ≠ .bI).card := by
              refine Finset.card_bij (fun u _ => (⟨0, ht⟩, u)) ?_ ?_ ?_
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                exact ⟨Nat.zero_lt_one, hu⟩
              · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).2
              · rintro ⟨ℓ, u⟩ hloc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hloc
                have hlt1 : ℓ.1 < 1 := hloc.1
                have hℓ0 : ℓ = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
                subst hℓ0
                exact ⟨u, by simp [Q0, hloc.2], rfl⟩
            rw [← hcard]
            exact dp0_cnotTreeSuffixX_bellXFlip_le 0 Q0
        · obtain ⟨γ₀, γ₁, u_prev, v_prev, hvec, hrel, hdp_prev⟩ :=
            ih (Nat.le_of_succ_le ht) (by omega)
          let Qs : Fin (2 ^ k) → ABNBellLabel := fun u => P (⟨s, ht⟩, u)
          let es : TreeBits k := fun u => (Qs u).xBit
          let η₀ : ℂ := ∏ w : Fin (2 ^ k), (Qs w).zSign (u_prev w)
          let η₁ : ℂ := ∏ w : Fin (2 ^ k), (Qs w).zSign (v_prev w)
          obtain ⟨u_next, hu_ket, hu_suf⟩ :=
            blockLayerUnitary_succ_mulVec_outKet k hk (s - 1) (u_prev + es)
          obtain ⟨v_next, hv_ket, hv_suf⟩ :=
            blockLayerUnitary_succ_mulVec_outKet k hk (s - 1) (v_prev + es)
          have hs_eq : s - 1 + 1 = s := by omega
          rw [hs_eq] at hu_ket hu_suf hv_ket hv_suf
          refine ⟨γ₀ * η₀, γ₁ * η₁, u_next, v_next, ?_, ?_, ?_⟩
          · unfold blockPrefixVec
            rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
            change blockLayerUnitary k hk s *ᵥ
              (γ₀ • (bellPauliStringOp Qs *ᵥ outKet u_prev) +
               γ₁ • (bellPauliStringOp Qs *ᵥ outKet v_prev)) = _
            rw [bellPauliStringOp_mulVec_outKet, bellPauliStringOp_mulVec_outKet,
              smul_smul, smul_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hu_ket, hv_ket]
          · simp only [Nat.add_sub_cancel]
            rw [hv_suf, hu_suf, cnotTreeSuffixX_add, cnotTreeSuffixX_add, hrel]
            funext i
            change (cnotTreeSuffixX k (s - 1) u_prev i + onesBits k i) +
                cnotTreeSuffixX k (s - 1) es i =
              (cnotTreeSuffixX k (s - 1) u_prev i + cnotTreeSuffixX k (s - 1) es i) +
                onesBits k i
            abel
          · simp only [Nat.add_sub_cancel]
            rw [hu_suf, cnotTreeSuffixX_add]
            have hadd := dp0_add_le (cnotTreeSuffixX k (s - 1) u_prev)
              (cnotTreeSuffixX k (s - 1) es)
            have hes := dp0_cnotTreeSuffixX_bellXFlip_le (s - 1) Qs
            have hcard_split :
                (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                  loc.1.1 < s ∧ P loc ≠ .bI).card +
                (Finset.univ.filter fun u : Fin (2 ^ k) => Qs u ≠ .bI).card =
                (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                  loc.1.1 < s + 1 ∧ P loc ≠ .bI).card := by
              let A := Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                loc.1.1 < s ∧ P loc ≠ .bI
              let B := Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                loc.1.1 = s ∧ P loc ≠ .bI
              have hdisj : Disjoint A B := by
                rw [Finset.disjoint_left]
                intro loc h1 h2
                simp only [A, B, Finset.mem_filter] at h1 h2
                omega
              have hunion : A ∪ B = (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
                  loc.1.1 < s + 1 ∧ P loc ≠ .bI) := by
                ext loc
                simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
                · rintro ⟨h1, h2⟩
                  by_cases hlt_s : loc.1.1 < s
                  · exact Or.inl ⟨hlt_s, h2⟩
                  · exact Or.inr ⟨by omega, h2⟩
              have hB : (Finset.univ.filter fun u : Fin (2 ^ k) => Qs u ≠ .bI).card = B.card := by
                refine Finset.card_bij (fun u _ => (⟨s, ht⟩, u)) ?_ ?_ ?_
                · intro u hu
                  simp only [B, Qs, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                  exact hu
                · intro u₁ _ u₂ _ h; exact (Prod.mk.inj h).2
                · rintro ⟨ℓ, u⟩ hloc
                  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hloc
                  have hℓ : ℓ = ⟨s, ht⟩ := Fin.ext hloc.1
                  subst hℓ
                  exact ⟨u, by simp [Qs, hloc.2], rfl⟩
              rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
            have hes' : dp0 (cnotTreeSuffixX k (s - 1) es) ≤
                (Finset.univ.filter fun u : Fin (2 ^ k) => Qs u ≠ .bI).card := hes
            omega
  obtain ⟨γ₀, γ₁, u, v, hvec, hrel, hdp⟩ := hprefix D (le_refl D) (by omega)
  rw [cnotTreeSuffixX_of_not_lt (by omega), cnotTreeSuffixX_of_not_lt (by omega)] at hrel
  rw [cnotTreeSuffixX_of_not_lt (by omega)] at hdp
  have hfin : blockPrefixVec D k hk P D (le_refl D) = blockBellCircuitVec k hk D P := by
    rw [blockPrefixVec_eq_blockBellCircuitVec]
  rw [hfin] at hvec
  have hfilt_eq : (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) =>
      loc.1.1 < D ∧ P loc ≠ .bI) =
      (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => P loc ≠ .bI) := by
    ext loc; simp
  rw [hfilt_eq] at hdp
  have hy_mem : y = u ∨ y = v := by
    by_contra hnot
    rw [not_or] at hnot
    apply hy
    rw [hvec]
    simp only [Pi.add_apply, Pi.smul_apply, outKet, ite_false_of hnot.1, ite_false_of hnot.2,
      smul_zero, add_zero]
  rcases hy_mem with rfl | rfl
  · omega
  · rw [hrel]
    have h1 := dp0_add_le u (onesBits k)
    rw [dp0_ones] at h1
    omega

/-! ## 4. Final-Layer Energy Upper Bound on `blockFlipState` and `abnFlipState` -/

theorem mulVec_outDiag_mul_outFn {m D : ℕ} {M : ABNMat m D} (hM : IsOutDiag M)
    (τ : ABNOut m → ℂ) (ψ : ABNVec m D) (x : ABNSystem m D) :
    (M *ᵥ (fun z => τ z.2 * ψ z)) x = τ x.2 * (M *ᵥ ψ) x := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : x.2 = z.2
  · rw [h]; ring
  · rw [hM x z h]; ring

private theorem fin2_eq_add_one_of_ne {a b : Fin 2} (h : a ≠ b) : a = b + 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | decide

theorem isTwoBitStep_setOnPair {k : ℕ} {j₁ j₂ : Fin (2 ^ k)} (hne : j₁ ≠ j₂)
    (y : TreeBits k) (ab : Fin 2 × Fin 2) :
    IsTwoBitStep y (setOnPair j₁ j₂ y ab) := by
  by_cases h1 : ab.1 = y j₁
  · by_cases h2 : ab.2 = y j₂
    · refine ⟨j₁, j₂, Or.inl ?_⟩
      funext w; unfold setOnPair
      by_cases a : w = j₁
      · subst a; rw [ite_true_of rfl, h1]
      · by_cases b : w = j₂
        · subst b; rw [ite_false_of a, ite_true_of rfl, h2]
        · rw [ite_false_of a, ite_false_of b]
    · refine ⟨j₂, j₁, Or.inr (Or.inl ?_)⟩
      have hab2 : ab.2 = y j₂ + 1 := fin2_eq_add_one_of_ne h2
      funext w
      change (if w = j₁ then ab.1 else if w = j₂ then ab.2 else y w) =
        y w + singleBit k j₂ w
      unfold singleBit
      by_cases a : w = j₁
      · subst a; rw [ite_true_of rfl, ite_false_of hne, h1, add_zero]
      · by_cases b : w = j₂
        · subst b; rw [ite_false_of a, ite_true_of rfl, ite_true_of rfl, hab2]
        · rw [ite_false_of a, ite_false_of b, ite_false_of b, add_zero]
  · by_cases h2 : ab.2 = y j₂
    · refine ⟨j₁, j₂, Or.inr (Or.inl ?_)⟩
      have hab1 : ab.1 = y j₁ + 1 := fin2_eq_add_one_of_ne h1
      funext w
      change (if w = j₁ then ab.1 else if w = j₂ then ab.2 else y w) =
        y w + singleBit k j₁ w
      unfold singleBit
      by_cases a : w = j₁
      · subst a; rw [ite_true_of rfl, ite_true_of rfl, hab1]
      · by_cases b : w = j₂
        · subst b; rw [ite_false_of a, ite_true_of rfl, ite_false_of a, h2, add_zero]
        · rw [ite_false_of a, ite_false_of b, ite_false_of a, add_zero]
    · refine ⟨j₁, j₂, Or.inr (Or.inr ?_)⟩
      have hab1 : ab.1 = y j₁ + 1 := fin2_eq_add_one_of_ne h1
      have hab2 : ab.2 = y j₂ + 1 := fin2_eq_add_one_of_ne h2
      funext w
      change (if w = j₁ then ab.1 else if w = j₂ then ab.2 else y w) =
        y w + singleBit k j₁ w + singleBit k j₂ w
      unfold singleBit
      by_cases a : w = j₁
      · subst a; rw [ite_true_of rfl, ite_true_of rfl, ite_false_of hne, hab1, add_zero]
      · by_cases b : w = j₂
        · subst b; rw [ite_false_of a, ite_true_of rfl, ite_false_of a, ite_true_of rfl, add_zero, hab2]
        · rw [ite_false_of a, ite_false_of b, ite_false_of a, ite_false_of b, add_zero, add_zero]

theorem abnFinalChoiProj_mulVec_of_U_eq_one {m D : ℕ} (ℓ : Fin D) (g₀ : ABNTwoQubitGate m)
    (hU1 : g₀.U = 1) (Φ : ABNVec m D) (x : ABNSystem m D) :
    (abnFinalChoiProj ℓ g₀ *ᵥ Φ) x =
      if x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂ then
        (4⁻¹ : ℂ) * ∑ ab : Fin 2 × Fin 2, Φ (setFinalChoi ℓ g₀ x ab)
      else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  have hne12_b : (ℓ, g₀.j₂, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := by
    intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  by_cases hmx : x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂
  · rw [ite_true_of hmx]
    let S : Finset (ABNSystem m D) := Finset.univ.image (setFinalChoi ℓ g₀ x)
    have hsub : (∑ z : ABNSystem m D, abnFinalChoiProj ℓ g₀ x z * Φ z) =
        ∑ z ∈ S, abnFinalChoiProj ℓ g₀ x z * Φ z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz => ?_
      unfold abnFinalChoiProj
      rw [hU1, Matrix.of_apply]
      by_cases hc : (∀ w : Fin m, w ≠ g₀.j₁ → w ≠ g₀.j₂ → x.2 w = z.2 w) ∧
          (∀ (l : Fin D) (w : Fin m) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
            x.1 (l, w, h) = z.1 (l, w, h))
      · rw [ite_true_of hc]
        by_cases hmz : z.1 (ℓ, g₀.j₁, 1) = z.2 g₀.j₁ ∧ z.1 (ℓ, g₀.j₂, 1) = z.2 g₀.j₂
        · exfalso; apply hz
          rw [Finset.mem_image]
          refine ⟨(z.2 g₀.j₁, z.2 g₀.j₂), Finset.mem_univ _, Prod.ext ?_ ?_⟩
          · funext t; unfold setFinalChoi; dsimp only
            by_cases h1 : t = (ℓ, g₀.j₁, 1)
            · subst h1; rw [ite_true_of rfl]; exact hmz.1.symm
            · by_cases h2 : t = (ℓ, g₀.j₂, 1)
              · subst h2; rw [ite_false_of h1, ite_true_of rfl]; exact hmz.2.symm
              · rw [ite_false_of h1, ite_false_of h2]; exact hc.2 t.1 t.2.1 t.2.2 h1 h2
          · funext w; unfold setFinalChoi setOnPair; dsimp only
            by_cases h1 : w = g₀.j₁
            · subst h1; rw [ite_true_of rfl]
            · by_cases h2 : w = g₀.j₂
              · subst h2; rw [ite_false_of h1, ite_true_of rfl]
              · rw [ite_false_of h1, ite_false_of h2]; exact hc.1 w h1 h2
        · have hne_z : (z.2 g₀.j₁, z.2 g₀.j₂) ≠ (z.1 (ℓ, g₀.j₁, 1), z.1 (ℓ, g₀.j₂, 1)) :=
            fun hp => hmz ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
          rw [Matrix.one_apply_ne hne_z]; simp
      · rw [ite_false_of hc]; ring
    rw [hsub]
    have hinj : ∀ ab₁ ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        ∀ ab₂ ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
        setFinalChoi ℓ g₀ x ab₁ = setFinalChoi ℓ g₀ x ab₂ → ab₁ = ab₂ := by
      intro ab₁ _ ab₂ _ heq
      have h1 := congrFun (congrArg Prod.snd heq) g₀.j₁
      have h2 := congrFun (congrArg Prod.snd heq) g₀.j₂
      dsimp [setFinalChoi, setOnPair] at h1 h2
      rw [ite_true_of rfl, ite_true_of rfl] at h1
      rw [ite_false_of (Ne.symm g₀.hne), ite_true_of rfl,
          ite_false_of (Ne.symm g₀.hne), ite_true_of rfl] at h2
      exact Prod.ext h1 h2
    rw [Finset.sum_image hinj]
    have hpt : ∀ ab : Fin 2 × Fin 2,
        abnFinalChoiProj ℓ g₀ x (setFinalChoi ℓ g₀ x ab) * Φ (setFinalChoi ℓ g₀ x ab) =
        (4⁻¹ : ℂ) * Φ (setFinalChoi ℓ g₀ x ab) := by
      intro ab
      congr 1
      unfold abnFinalChoiProj
      rw [hU1, Matrix.of_apply]
      have hc : (∀ w : Fin m, w ≠ g₀.j₁ → w ≠ g₀.j₂ → x.2 w = (setFinalChoi ℓ g₀ x ab).2 w) ∧
          (∀ (l : Fin D) (w : Fin m) (h : Fin 2),
            (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
            x.1 (l, w, h) = (setFinalChoi ℓ g₀ x ab).1 (l, w, h)) := by
        refine ⟨fun w a b => by
                  unfold setFinalChoi setOnPair; dsimp only
                  rw [ite_false_of a, ite_false_of b],
                fun l w hb a b => by
                  unfold setFinalChoi; dsimp only
                  rw [ite_false_of a, ite_false_of b]⟩
      rw [ite_true_of hc]
      have hm1 : (x.2 g₀.j₁, x.2 g₀.j₂) = (x.1 (ℓ, g₀.j₁, 1), x.1 (ℓ, g₀.j₂, 1)) :=
        Prod.ext hmx.1.symm hmx.2.symm
      have hm2 : ((setFinalChoi ℓ g₀ x ab).2 g₀.j₁, (setFinalChoi ℓ g₀ x ab).2 g₀.j₂) =
          ((setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₁, 1), (setFinalChoi ℓ g₀ x ab).1 (ℓ, g₀.j₂, 1)) := by
        unfold setFinalChoi setOnPair; dsimp only
        rw [ite_true_of rfl, ite_false_of (Ne.symm g₀.hne), ite_true_of rfl,
            ite_true_of rfl, ite_false_of hne12_b, ite_true_of rfl]
      rw [hm1, hm2, Matrix.one_apply_eq, Matrix.one_apply_eq, star_one]
      ring
    rw [Finset.sum_congr rfl fun ab _ => hpt ab, ← Finset.mul_sum]
  · rw [ite_false_of hmx]
    refine Finset.sum_eq_zero fun z _ => ?_
    unfold abnFinalChoiProj
    rw [hU1, Matrix.of_apply]
    by_cases hc : (∀ w : Fin m, w ≠ g₀.j₁ → w ≠ g₀.j₂ → x.2 w = z.2 w) ∧
        (∀ (l : Fin D) (w : Fin m) (h : Fin 2),
          (l, w, h) ≠ (ℓ, g₀.j₁, 1) → (l, w, h) ≠ (ℓ, g₀.j₂, 1) →
          x.1 (l, w, h) = z.1 (l, w, h))
    · rw [ite_true_of hc]
      have hne_x : (x.2 g₀.j₁, x.2 g₀.j₂) ≠ (x.1 (ℓ, g₀.j₁, 1), x.1 (ℓ, g₀.j₂, 1)) :=
        fun hp => hmx ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩
      rw [Matrix.one_apply_ne hne_x]; ring
    · rw [ite_false_of hc]; ring

private theorem norm_sum_four_sq_le (f : Fin 2 × Fin 2 → ℂ) :
    ‖∑ ab : Fin 2 × Fin 2, f ab‖ ^ 2 ≤ 4 * ∑ ab : Fin 2 × Fin 2, ‖f ab‖ ^ 2 := by
  have htri : ‖∑ ab : Fin 2 × Fin 2, f ab‖ ^ 2 ≤ (∑ ab : Fin 2 × Fin 2, ‖f ab‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2
  refine htri.trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  nlinarith [sq_nonneg (‖f (0, 0)‖ - ‖f (0, 1)‖),
             sq_nonneg (‖f (0, 0)‖ - ‖f (1, 0)‖),
             sq_nonneg (‖f (0, 0)‖ - ‖f (1, 1)‖),
             sq_nonneg (‖f (0, 1)‖ - ‖f (1, 0)‖),
             sq_nonneg (‖f (0, 1)‖ - ‖f (1, 1)‖),
             sq_nonneg (‖f (1, 0)‖ - ‖f (1, 1)‖)]

theorem sum_bulk_norm_sq_blockPartialState (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ)
    (S : Finset (Fin D × Fin (2 ^ k))) (y : ABNOut (2 ^ k)) :
    (∑ b : ABNBulk (2 ^ k) D, ‖blockPartialState D k hk δ S (b, y)‖ ^ 2) =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        (blockPartialWeight δ S P) ^ 2 * ‖blockBellCircuitVec k hk D P y‖ ^ 2 := by
  let c : (Fin D × Fin (2 ^ k) → ABNBellLabel) → ℂ := fun P =>
    ((blockPartialWeight δ S P : ℝ) : ℂ) * blockBellCircuitVec k hk D P y
  have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  have hexp : ∀ b : ABNBulk (2 ^ k) D,
      blockPartialState D k hk δ S (b, y) =
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, c P * blockBulkBellVec P b := by
    intro b
    unfold blockPartialState
    refine Finset.sum_congr rfl fun P _ => by dsimp [c]; ring
  have hsum_re : (∑ b : ABNBulk (2 ^ k) D, ‖blockPartialState D k hk δ S (b, y)‖ ^ 2) =
      (∑ b : ABNBulk (2 ^ k) D,
        star (blockPartialState D k hk δ S (b, y)) *
          blockPartialState D k hk δ S (b, y)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun b _ => hnsq _
  rw [hsum_re]
  have hinner :
      (∑ b : ABNBulk (2 ^ k) D,
        star (blockPartialState D k hk δ S (b, y)) *
          blockPartialState D k hk δ S (b, y)) =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (star (c P) * c Q) *
            ∑ b : ABNBulk (2 ^ k) D, star (blockBulkBellVec P b) * blockBulkBellVec Q b := by
    trans (∑ b : ABNBulk (2 ^ k) D,
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
            (star (c P) * c Q) * (star (blockBulkBellVec P b) * blockBulkBellVec Q b))
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [hexp b, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => by rw [star_mul]; ring
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => (Finset.mul_sum _ _ _).symm
  rw [hinner]
  have hdiag :
      (∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (star (c P) * c Q) *
            ∑ b : ABNBulk (2 ^ k) D, star (blockBulkBellVec P b) * blockBulkBellVec Q b) =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, star (c P) * c P := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_eq_single P]
    · rw [sum_star_blockBulkBellVec_mul, ite_true_of rfl, mul_one]
    · intro Q _ hQP
      rw [sum_star_blockBulkBellVec_mul, ite_false_of (Ne.symm hQP), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag, Complex.re_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← hnsq (c P)]
  dsimp [c]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem blockPartialWeight_sq_le_blockBellWeight_sq {m D : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (S : Finset (Fin D × Fin m)) (P : Fin D × Fin m → ABNBellLabel) :
    (blockPartialWeight δ S P) ^ 2 ≤ (blockBellWeight δ P) ^ 2 := by
  rw [← blockPartialWeight_empty δ P]
  have h0 : 0 ≤ blockPartialWeight δ S P := by
    unfold blockPartialWeight
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun loc _ => ?_)
    split_ifs <;> linarith
  have hle : blockPartialWeight δ S P ≤ blockPartialWeight δ ∅ P := by
    unfold blockPartialWeight
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hprod_le : ∀ F : Finset (Fin D × Fin m),
        (∏ loc ∈ F, if loc ∈ S then δ else if P loc = .bI then 1 else δ) ≤
        (∏ loc ∈ F, if loc ∈ (∅ : Finset (Fin D × Fin m)) then δ
          else if P loc = .bI then 1 else δ) := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_le : (if a ∈ S then δ else if P a = .bI then 1 else δ) ≤
              (if a ∈ (∅ : Finset (Fin D × Fin m)) then δ else if P a = .bI then 1 else δ) := by
            simp only [Finset.notMem_empty, ↓reduceIte]
            split_ifs <;> linarith
          have ha_nn : 0 ≤ (if a ∈ (∅ : Finset (Fin D × Fin m)) then δ
              else if P a = .bI then 1 else δ) := by
            simp only [Finset.notMem_empty, ↓reduceIte]
            split_ifs <;> linarith
          have hs_nn : 0 ≤ ∏ loc ∈ s,
              if loc ∈ S then δ else if P loc = .bI then 1 else δ :=
            Finset.prod_nonneg fun loc _ => by split_ifs <;> linarith
          exact mul_le_mul ha_le ih hs_nn ha_nn
    exact hprod_le Finset.univ
  exact pow_le_pow_left₀ h0 hle 2

/-- **Single-Block Final-Layer Energy Upper Bound (`B ≥ 2`):**
For any final-layer identity gate `g₀` (`g₀.U = 1`), when `k + 2 ≤ D`, `2 ≤ B`, `0 < δ ≤ 1`,
and `6 * (D * 2^k) * δ^2 ≤ 1`, the final-layer propagation penalty on `blockFlipState` satisfies
`expVal (abnGatePropTerm ⟨D - 1, _⟩ g₀ δ) (blockFlipState D k B hk δ) ≤
  8 * (6 * (D * 2^k) * δ^2) ^ (B - 2)`. -/
theorem expVal_abnGatePropTerm_final_blockFlipState_le
    {D k B : ℕ} (hk : 1 ≤ k) (hkD : k + 2 ≤ D) (hB : 2 ≤ B)
    (g₀ : ABNTwoQubitGate (2 ^ k)) (hU1 : g₀.U = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : 6 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤ 1) :
    let ℓ : Fin D := ⟨D - 1, by omega⟩
    expVal (abnGatePropTerm ℓ g₀ δ) (blockFlipState D k B hk δ) ≤
      8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2) := by
  dsimp only
  set ℓ : Fin D := ⟨D - 1, by omega⟩
  set Λ₂ := abnLambda ℓ g₀.j₁ δ * abnLambda ℓ g₀.j₂ δ
  set Ψ₂ := Λ₂ *ᵥ blockGroundState D k hk δ
  let τ : ABNOut (2 ^ k) → ℂ := fun y => ((treeCutSign B y : ℝ) : ℂ)
  have hU : g₀.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [hU1]; exact one_mem _
  have hnlt : ¬ (ℓ.1 + 1 < D) := by dsimp [ℓ]; omega
  rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hnlt g₀ hU δ, expVal_conjTranspose_mul_self]
  have hΛ_diag : IsOutDiag Λ₂ :=
    isOutDiag_mul (isOutDiag_abnLambda ℓ g₀.j₁ δ) (isOutDiag_abnLambda ℓ g₀.j₂ δ)
  have hΛ_flip : Λ₂ *ᵥ blockFlipState D k B hk δ = fun z => τ z.2 * Ψ₂ z := by
    funext z
    exact mulVec_outDiag_mul_outFn hΛ_diag τ (blockGroundState D k hk δ) z
  have hchoi_inv : abnFinalChoiProj ℓ g₀ *ᵥ Ψ₂ = Ψ₂ :=
    abnFinalChoiProj_mulVec_lambda2_blockGroundState hk hkD g₀ hU1 δ
  let Matched : ABNSystem (2 ^ k) D → Prop := fun x =>
    x.1 (ℓ, g₀.j₁, 1) = x.2 g₀.j₁ ∧ x.1 (ℓ, g₀.j₂, 1) = x.2 g₀.j₂
  have hvec_eval : ∀ x : ABNSystem (2 ^ k) D,
      (((1 - abnFinalChoiProj ℓ g₀) * Λ₂) *ᵥ blockFlipState D k B hk δ) x =
        if Matched x then
          (4⁻¹ : ℂ) * ∑ ab : Fin 2 × Fin 2,
            (τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2) * Ψ₂ (setFinalChoi ℓ g₀ x ab)
        else 0 := by
    intro x
    rw [← Matrix.mulVec_mulVec, hΛ_flip, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    change τ x.2 * Ψ₂ x - (abnFinalChoiProj ℓ g₀ *ᵥ (fun z => τ z.2 * Ψ₂ z)) x = _
    conv_lhs => arg 1; arg 2; rw [← hchoi_inv]
    rw [abnFinalChoiProj_mulVec_of_U_eq_one ℓ g₀ hU1 Ψ₂ x,
        abnFinalChoiProj_mulVec_of_U_eq_one ℓ g₀ hU1 (fun z => τ z.2 * Ψ₂ z) x]
    by_cases hmx : Matched x
    · rw [ite_true_of hmx, ite_true_of hmx, ite_true_of hmx]
      rw [← mul_assoc, mul_comm (τ x.2) (4⁻¹ : ℂ), mul_assoc, ← mul_sub,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ab _ => by ring
    · rw [ite_false_of hmx, ite_false_of hmx, ite_false_of hmx]; ring
  have hpt_bound : ∀ x : ABNSystem (2 ^ k) D,
      ‖(((1 - abnFinalChoiProj ℓ g₀) * Λ₂) *ᵥ blockFlipState D k B hk δ) x‖ ^ 2 ≤
        if Matched x then
          ∑ ab : Fin 2 × Fin 2,
            if B ≤ dp0 (setFinalChoi ℓ g₀ x ab).2 + 1 then
              ‖Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2
            else 0
        else 0 := by
    intro x
    rw [hvec_eval x]
    by_cases hmx : Matched x
    · rw [ite_true_of hmx, ite_true_of hmx, norm_mul, mul_pow]
      have h4 : ‖(4⁻¹ : ℂ)‖ ^ 2 = (1 / 16 : ℝ) := by norm_num
      rw [h4]
      have hcs := norm_sum_four_sq_le fun ab : Fin 2 × Fin 2 =>
        (τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2) * Ψ₂ (setFinalChoi ℓ g₀ x ab)
      have h1 : (1 / 16 : ℝ) *
          ‖∑ ab : Fin 2 × Fin 2,
            (τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2) * Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2 ≤
          ∑ ab : Fin 2 × Fin 2,
            ((1 / 4 : ℝ) * ‖τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2‖ ^ 2) *
              ‖Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2 := by
        calc (1 / 16 : ℝ) *
              ‖∑ ab : Fin 2 × Fin 2,
                (τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2) * Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2
            ≤ (1 / 16 : ℝ) *
                (4 * ∑ ab : Fin 2 × Fin 2,
                  ‖(τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2) * Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by norm_num)
          _ = ∑ ab : Fin 2 × Fin 2,
                ((1 / 4 : ℝ) * ‖τ x.2 - τ (setFinalChoi ℓ g₀ x ab).2‖ ^ 2) *
                  ‖Ψ₂ (setFinalChoi ℓ g₀ x ab)‖ ^ 2 := by
              have hquarter : (1 / 16 : ℝ) * 4 = 1 / 4 := by norm_num
              rw [← mul_assoc, hquarter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ab _ => by rw [norm_mul, mul_pow]; ring
      refine h1.trans (Finset.sum_le_sum fun ab _ => ?_)
      set z := setFinalChoi ℓ g₀ x ab
      by_cases hhigh : B ≤ dp0 z.2 + 1
      · rw [ite_true_of hhigh]
        have hτ_norm : ∀ y : ABNOut (2 ^ k), ‖τ y‖ = 1 := by
          intro y
          dsimp [τ]
          rw [Complex.norm_real, Real.norm_eq_abs]
          rcases treeCutSign_eq_one_or_neg_one B y with h | h <;> rw [h] <;> norm_num
        have hdiff_le : ‖τ x.2 - τ z.2‖ ≤ 2 := by
          calc ‖τ x.2 - τ z.2‖ ≤ ‖τ x.2‖ + ‖τ z.2‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [hτ_norm, hτ_norm]
            _ = 2 := by norm_num
        have hcoeff_le : (1 / 4 : ℝ) * ‖τ x.2 - τ z.2‖ ^ 2 ≤ 1 := by
          have hsq : ‖τ x.2 - τ z.2‖ ^ 2 ≤ 2 ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
          linarith
        calc ((1 / 4 : ℝ) * ‖τ x.2 - τ z.2‖ ^ 2) * ‖Ψ₂ z‖ ^ 2
            ≤ 1 * ‖Ψ₂ z‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg _)
          _ = ‖Ψ₂ z‖ ^ 2 := one_mul _
      · rw [ite_false_of hhigh]
        have hdp_z : dp0 z.2 + 2 ≤ B := by omega
        have hstep_xz : IsTwoBitStep x.2 z.2 := isTwoBitStep_setOnPair g₀.hne x.2 ab
        have hsign_eq : treeCutSign B z.2 = treeCutSign B x.2 :=
          treeCutSign_eq_of_twoBitStep_of_dp0_le (isTwoBitStep_symm hstep_xz) hdp_z
        have hτ_eq : τ x.2 = τ z.2 := by dsimp [τ]; rw [hsign_eq]
        rw [hτ_eq, sub_self, norm_zero]
        norm_num
    · rw [ite_false_of hmx, ite_false_of hmx, norm_zero]
      norm_num
  refine (Finset.sum_le_sum fun x _ => hpt_bound x).trans ?_
  -- Reindex the sum over `(Finset.univ.filter Matched) ×ˢ Finset.univ` via the self-inverse map
  have hne12_b : (ℓ, g₀.j₂, (1 : Fin 2)) ≠ (ℓ, g₀.j₁, 1) := by
    intro h; exact g₀.hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  have hsc_matched : ∀ (x : ABNSystem (2 ^ k) D) (ab : Fin 2 × Fin 2),
      Matched (setFinalChoi ℓ g₀ x ab) := by
    intro x ab
    unfold Matched setFinalChoi setOnPair; dsimp only
    rw [ite_true_of rfl, ite_true_of rfl,
        ite_false_of hne12_b, ite_true_of rfl,
        ite_false_of (Ne.symm g₀.hne), ite_true_of rfl]
    exact ⟨rfl, rfl⟩
  let Φ₀ : ABNSystem (2 ^ k) D × (Fin 2 × Fin 2) → ABNSystem (2 ^ k) D × (Fin 2 × Fin 2) :=
    fun p => (setFinalChoi ℓ g₀ p.1 p.2, (p.1.2 g₀.j₁, p.1.2 g₀.j₂))
  have hΦ₀_inv : ∀ p : ABNSystem (2 ^ k) D × (Fin 2 × Fin 2),
      Matched p.1 → Φ₀ (Φ₀ p) = p := by
    rintro ⟨x, ab⟩ hx
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext t
      dsimp [Φ₀, setFinalChoi]
      by_cases h1 : t = (ℓ, g₀.j₁, 1)
      · subst h1; rw [ite_true_of rfl]; exact hx.1.symm
      · by_cases h2 : t = (ℓ, g₀.j₂, 1)
        · subst h2; rw [ite_false_of h1, ite_true_of rfl]; exact hx.2.symm
        · rw [ite_false_of h1, ite_false_of h2, ite_false_of h1, ite_false_of h2]
    · funext w
      dsimp [Φ₀, setFinalChoi, setOnPair]
      by_cases h1 : w = g₀.j₁
      · subst h1; rw [ite_true_of rfl]
      · by_cases h2 : w = g₀.j₂
        · subst h2; rw [ite_false_of h1, ite_true_of rfl]
        · rw [ite_false_of h1, ite_false_of h2, ite_false_of h1, ite_false_of h2]
    · dsimp [Φ₀, setFinalChoi, setOnPair]
      rw [ite_true_of rfl, ite_false_of (Ne.symm g₀.hne), ite_true_of rfl]
  let highTerm : ABNSystem (2 ^ k) D → ℝ := fun z =>
    if B ≤ dp0 z.2 + 1 then ‖Ψ₂ z‖ ^ 2 else 0
  let S_M : Finset (ABNSystem (2 ^ k) D) := Finset.univ.filter Matched
  have hmatched_sum :
      (∑ x : ABNSystem (2 ^ k) D,
        if Matched x then
          ∑ ab : Fin 2 × Fin 2, highTerm (setFinalChoi ℓ g₀ x ab)
        else 0) =
      4 * ∑ z ∈ S_M, highTerm z := by
    rw [← Finset.sum_filter]
    change (∑ x ∈ S_M, ∑ ab ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      highTerm (Φ₀ (x, ab)).1) = _
    rw [← Finset.sum_product']
    have hbij : (∑ p ∈ S_M ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)), highTerm (Φ₀ p).1) =
        ∑ q ∈ S_M ×ˢ (Finset.univ : Finset (Fin 2 × Fin 2)), highTerm q.1 := by
      refine Finset.sum_bij (fun p _ => Φ₀ p) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S_M, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and] at hp ⊢
        exact hsc_matched p.1 p.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [S_M, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and] at hp₁ hp₂
        have := congrArg Φ₀ heq
        rwa [hΦ₀_inv p₁ hp₁, hΦ₀_inv p₂ hp₂] at this
      · intro q hq
        simp only [S_M, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and] at hq
        refine ⟨Φ₀ q, ?_, hΦ₀_inv q hq⟩
        simp only [S_M, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          and_true, true_and]
        exact hsc_matched q.1 q.2
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hconst4 : ∀ z : ABNSystem (2 ^ k) D,
        (∑ _ab : Fin 2 × Fin 2, highTerm z) = 4 * highTerm z := by
      intro z
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      norm_num
    simp_rw [hconst4, ← Finset.mul_sum]
  rw [hmatched_sum]
  have hsub_all : (∑ z ∈ S_M, highTerm z) ≤ ∑ z : ABNSystem (2 ^ k) D, highTerm z := by
    refine Finset.sum_le_univ_sum_of_nonneg fun z => ?_
    dsimp [highTerm]; split_ifs <;> positivity
  have hΨ₂_partial : Ψ₂ = blockPartialState D k hk δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} := by
    have hne_loc : (ℓ, g₀.j₁) ≠ (ℓ, g₀.j₂) := fun h => g₀.hne (Prod.mk.inj h).2
    dsimp [Ψ₂, Λ₂]
    rw [← Matrix.mulVec_mulVec, ← blockPartialState_empty D k hk δ,
      abnLambda_mulVec_blockPartialState D k hk δ ∅ (Finset.notMem_empty _),
      abnLambda_mulVec_blockPartialState D k hk δ (insert (ℓ, g₀.j₂) ∅)
        (by simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; exact hne_loc)]
    congr 1
  have hall_bound : (∑ z : ABNSystem (2 ^ k) D, highTerm z) ≤
      2 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2) := by
    dsimp [highTerm]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hy_eval : ∀ y : ABNOut (2 ^ k),
        (∑ b : ABNBulk (2 ^ k) D, if B ≤ dp0 y + 1 then ‖Ψ₂ (b, y)‖ ^ 2 else 0) =
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P) ^ 2 *
            (if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0) := by
      intro y
      by_cases hy : B ≤ dp0 y + 1
      · simp only [ite_true_of hy, hΨ₂_partial]
        exact sum_bulk_norm_sq_blockPartialState D k hk δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} y
      · simp only [ite_false_of hy, mul_zero, Finset.sum_const_zero]
    simp_rw [hy_eval]
    rw [Finset.sum_comm]
    have hP_bound : ∀ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        (∑ y : ABNOut (2 ^ k),
          (blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P) ^ 2 *
            (if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0)) ≤
        if B - 2 ≤ (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => P loc ≠ .bI).card then
          (blockBellWeight δ P) ^ 2
        else 0 := by
      intro P
      rw [← Finset.mul_sum]
      by_cases hP : B - 2 ≤ (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => P loc ≠ .bI).card
      · rw [ite_true_of hP]
        have hsum_y_le :
            (∑ y : ABNOut (2 ^ k),
              if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0) ≤ 1 := by
          have h1 : (∑ y : ABNOut (2 ^ k),
              if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0) ≤
              ∑ y : ABNOut (2 ^ k), ‖blockBellCircuitVec k hk D P y‖ ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs
            · exact le_refl _
            · exact sq_nonneg _
          have hu : ∑ y : ABNOut (2 ^ k), ‖blockBellCircuitVec k hk D P y‖ ^ 2 = 1 :=
            isUnitVec_blockBellCircuitVec k hk D P
          exact h1.trans hu.le
        calc (blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P) ^ 2 *
              (∑ y : ABNOut (2 ^ k),
                if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0)
            ≤ (blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hsum_y_le (sq_nonneg _)
          _ = (blockPartialWeight δ {(ℓ, g₀.j₁), (ℓ, g₀.j₂)} P) ^ 2 := mul_one _
          _ ≤ (blockBellWeight δ P) ^ 2 :=
              blockPartialWeight_sq_le_blockBellWeight_sq hδ0.le hδ1 _ P
      · rw [ite_false_of hP]
        have hzero_y : ∀ y : ABNOut (2 ^ k),
            (if B ≤ dp0 y + 1 then ‖blockBellCircuitVec k hk D P y‖ ^ 2 else 0) = 0 := by
          intro y
          by_cases hnz : blockBellCircuitVec k hk D P y = 0
          · rw [hnz, norm_zero]; split_ifs <;> norm_num
          · have hdp := dp0_le_bellWeight_add_one_of_blockBellCircuitVec_ne_zero hk
              (by omega) P y hnz
            have hnot : ¬ (B ≤ dp0 y + 1) := by omega
            exact ite_false_of hnot _ _
        simp_rw [hzero_y]
        simp
    refine (Finset.sum_le_sum fun P _ => hP_bound P).trans ?_
    have hDm : 1 ≤ D * 2 ^ k := Nat.mul_pos (by omega) (by positivity)
    have hcast : ((D * (2 ^ k : ℕ) : ℝ)) = ((D * 2 ^ k : ℝ)) := by norm_num
    simpa [hcast] using sum_blockBellWeight_sq_filter_le (m := 2 ^ k) (D := D) (B - 2) δ hδ0 hDm
      (by simpa [hcast] using hsmall)
  calc 4 * ∑ z ∈ S_M, highTerm z
      ≤ 4 * ∑ z : ABNSystem (2 ^ k) D, highTerm z :=
        mul_le_mul_of_nonneg_left hsub_all (by norm_num)
    _ ≤ 4 * (2 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)) :=
        mul_le_mul_of_nonneg_left hall_bound (by norm_num)
    _ = 8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2) := by ring

/-- **Full-System Parent-Hamiltonian Energy Upper Bound on `abnFlipState`:**
When `k + 2 ≤ D`, `2 ≤ B`, `0 < δ ≤ 1`, and `6 * (D * 2^k) * δ^2 ≤ 1`, `abnHIn` and all `D - 1`
bulk gate layers have identically zero expectation on `abnFlipState`, and the `2^(D - 1)` final-layer
gates contribute at most `2^(D - 1) * 8 * (6 * (D * 2^k) * δ^2)^(B - 2)`. -/
theorem expVal_abnHParent_abnFlipState_le
    {D k B : ℕ} (hD : 0 < D) (hk1 : 1 ≤ k) (hkD2 : k + 2 ≤ D) (hB : 2 ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : 6 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤ 1) :
    let hkD : k ≤ D := by omega
    expVal (abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ)
      (abnFlipState D k B hk1 hkD δ) ≤
      ((2 ^ (D - 1) : ℕ) : ℝ) * (8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)) := by
  dsimp only
  set hkD : k ≤ D := by omega
  let ℓ_last : Fin D := ⟨D - 1, by omega⟩
  let layerMat : Fin D → ABNMat (2 ^ D) D := fun ℓ =>
    ((abnTreeLayers D k hk1 hkD ℓ).map fun g => abnGatePropTerm ℓ g δ).sum
  let H_bulk : ABNMat (2 ^ D) D :=
    abnHIn hD (2 ^ D) δ + ∑ ℓ ∈ Finset.univ.erase ℓ_last, layerMat ℓ
  have hparent_split :
      abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ = H_bulk + layerMat ℓ_last := by
    unfold abnHParent
    dsimp [H_bulk, layerMat]
    rw [← Finset.add_sum_erase Finset.univ (fun ℓ =>
      ((abnTreeLayers D k hk1 hkD ℓ).map fun g => abnGatePropTerm ℓ g δ).sum)
      (Finset.mem_univ ℓ_last)]
    abel
  have hbulk_diag : IsOutDiag H_bulk := by
    refine isOutDiag_add (isOutDiag_abnHIn hD (2 ^ D) δ) (isOutDiag_sum _ _ fun ℓ hℓ => ?_)
    have hlt : ℓ.1 + 1 < D := by
      have hne : ℓ ≠ ℓ_last := (Finset.mem_erase.mp hℓ).1
      have hv : ℓ.1 ≠ D - 1 := fun h => hne (Fin.ext h)
      have := ℓ.2; omega
    refine isOutDiag_list_sum _ fun M hM => ?_
    rw [List.mem_map] at hM
    rcases hM with ⟨g, _, rfl⟩
    exact isOutDiag_abnGatePropTerm_of_lt ℓ hlt g δ
  have hlayer_nonneg : ∀ (ℓ : Fin D) (ψ : ABNVec (2 ^ D) D), 0 ≤ expVal (layerMat ℓ) ψ := by
    intro ℓ ψ
    dsimp [layerMat]
    rw [expVal_list_sum, List.map_map]
    have hunit := (isWirePartitionLayer_abnTreeLayers D k hk1 hkD ℓ).1
    have hrec : ∀ L : List (ABNTwoQubitGate (2 ^ D)),
        (∀ g ∈ L, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) →
        0 ≤ (L.map fun g => expVal (abnGatePropTerm ℓ g δ) ψ).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g gs ih =>
          intro hL
          rw [List.map_cons, List.sum_cons]
          refine add_nonneg ?_ (ih fun h hh => hL h (List.mem_cons_of_mem g hh))
          by_cases hlt : ℓ.1 + 1 < D
          · rw [abnGatePropTerm_of_lt_eq_sq ℓ hlt g (hL g List.mem_cons_self) δ]
            exact expVal_conjTranspose_mul_self_nonneg _ ψ
          · rw [abnGatePropTerm_of_not_lt_eq_sq ℓ hlt g (hL g List.mem_cons_self) δ]
            exact expVal_conjTranspose_mul_self_nonneg _ ψ
    exact hrec _ hunit
  have hin_nonneg : 0 ≤ expVal (abnHIn hD (2 ^ D) δ) (abnGroundState D k hk1 hkD δ) := by
    unfold abnHIn
    rw [expVal_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs
    · rw [abnInTerm_eq_sq]
      exact expVal_conjTranspose_mul_self_nonneg _ _
    · rw [expVal_zero]
  have hbulk_gs_nonneg : 0 ≤ expVal H_bulk (abnGroundState D k hk1 hkD δ) := by
    dsimp [H_bulk]
    rw [expVal_add, expVal_sum]
    exact add_nonneg hin_nonneg (Finset.sum_nonneg fun ℓ _ => hlayer_nonneg ℓ _)
  have hgs_zero : expVal (abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ)
      (abnGroundState D k hk1 hkD δ) = 0 :=
    expVal_abnHParent_abnGroundState hD hk1 hkD2 δ
  rw [hparent_split, expVal_add] at hgs_zero
  have hbulk_gs_zero : expVal H_bulk (abnGroundState D k hk1 hkD δ) = 0 := by
    have hlast_nn := hlayer_nonneg ℓ_last (abnGroundState D k hk1 hkD δ)
    linarith
  have hbulk_flip_zero : expVal H_bulk (abnFlipState D k B hk1 hkD δ) = 0 := by
    rw [expVal_abnFlipState_eq_of_isOutDiag hk1 hkD δ hbulk_diag, hbulk_gs_zero]
  rw [hparent_split, expVal_add, hbulk_flip_zero, zero_add]
  dsimp [layerMat]
  rw [expVal_list_sum, List.map_map]
  have hflip_prod : abnFlipState D k B hk1 hkD δ =
      (fun x : ABNSystem (2 ^ D) D =>
        ∏ r : Fin (2 ^ (D - k)), blockFlipState D k B hk1 δ (sysBlockEquiv hkD x r)) := by
    funext ⟨b, y⟩
    exact abnFlipState_eq_prod_blockFlipState D k B hk1 hkD δ b y
  set C_gate : ℝ := 8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)
  have hgate_le : ∀ g ∈ abnTreeLayers D k hk1 hkD ℓ_last,
      expVal (abnGatePropTerm ℓ_last g δ) (abnFlipState D k B hk1 hkD δ) ≤ C_gate := by
    intro g hg
    obtain ⟨r₀, g₀, hg₀, rfl, _, _⟩ := sameBlock_of_mem_abnTreeLayers hk1 hkD ℓ_last hg
    have hU1 : g₀.U = 1 :=
      blockLayerGates_eq_id_of_gt hk1 (by dsimp [ℓ_last]; omega) g₀ hg₀
    rw [liftBlockMat_abnGatePropTerm hkD r₀ ℓ_last g₀ δ, hflip_prod,
      expVal_liftBlockMat_prod hkD r₀ _ _ (fun _ _ => isUnitVec_blockFlipState D k B hk1 δ)]
    exact expVal_abnGatePropTerm_final_blockFlipState_le hk1 hkD2 hB g₀ hU1 hδ0 hδ1 hsmall
  have hlist_le : ∀ L : List (ABNTwoQubitGate (2 ^ D)),
      (∀ g ∈ L, expVal (abnGatePropTerm ℓ_last g δ) (abnFlipState D k B hk1 hkD δ) ≤ C_gate) →
      (L.map fun g => expVal (abnGatePropTerm ℓ_last g δ) (abnFlipState D k B hk1 hkD δ)).sum ≤
        (L.length : ℝ) * C_gate := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons g gs ih =>
        intro hL
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hg := hL g List.mem_cons_self
        have hgs := ih fun h hh => hL h (List.mem_cons_of_mem g hh)
        linarith
  refine (hlist_le _ hgate_le).trans ?_
  rw [length_abnTreeLayers D k hk1 hkD ℓ_last]

/-- **Term-Normalized Energy-Density Upper Bound on `abnFlipState`:**
Dividing by `abnTermCount (2^D) (abnTreeLayers D k hk1 hkD) = 2^D + D * 2^(D - 1) ≥ D * 2^(D - 1)`
yields `expVal abnHParent abnFlipState / abnTermCount ≤ 8 * (6 * (D * 2^k) * δ^2)^(B - 2)`. -/
theorem energy_density_abnHParent_abnFlipState_le
    {D k B : ℕ} (hD : 0 < D) (hk1 : 1 ≤ k) (hkD2 : k + 2 ≤ D) (hB : 2 ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : 6 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤ 1) :
    let hkD : k ≤ D := by omega
    expVal (abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ)
      (abnFlipState D k B hk1 hkD δ) /
      (abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) : ℝ) ≤
      8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2) := by
  dsimp only
  set hkD : k ≤ D := by omega
  have hnum := expVal_abnHParent_abnFlipState_le (B := B) hD hk1 hkD2 hB hδ0 hδ1 hsmall
  have htc_nat : 2 ^ (D - 1) ≤ abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) := by
    rw [abnTermCount_abnTreeLayers]
    have h1 : 1 * 2 ^ (D - 1) ≤ D * 2 ^ (D - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [one_mul] at h1
    exact le_trans h1 (Nat.le_add_left _ _)
  have htc_pos : (0 : ℝ) < (abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) : ℝ) := by
    have hp : 0 < 2 ^ (D - 1) := by positivity
    exact_mod_cast lt_of_lt_of_le hp htc_nat
  have htc_le : ((2 ^ (D - 1) : ℕ) : ℝ) ≤ (abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) : ℝ) := by
    exact_mod_cast htc_nat
  rw [div_le_iff₀ htc_pos]
  calc expVal (abnHParent hD (2 ^ D) (abnTreeLayers D k hk1 hkD) δ)
        (abnFlipState D k B hk1 hkD δ)
      ≤ ((2 ^ (D - 1) : ℕ) : ℝ) * (8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)) := hnum
    _ = (8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)) * ((2 ^ (D - 1) : ℕ) : ℝ) := mul_comm _ _
    _ ≤ (8 * (6 * ((D * 2 ^ k : ℝ)) * δ ^ 2) ^ (B - 2)) *
          (abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) : ℝ) :=
        mul_le_mul_of_nonneg_left htc_le (by positivity)

end

end TruthMines.Results.ABN24SuperpolynomialBarrier
