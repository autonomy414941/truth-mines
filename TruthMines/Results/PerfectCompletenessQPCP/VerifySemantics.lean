module

public import TruthMines.Results.PerfectCompletenessQPCP.RoundKraus

/-!
# Verification Circuit Semantics, Witness Restoration, and Amplified Soundness

Establishes the complete matrix semantics of `verifyTemplate M q w L R T` and
`compileNonAdaptive R T V`, connecting the gate-level non-adaptive circuit templates directly to
the single-round witness-preserving Kraus operators `roundKrausOp` and survival CP map
`singleRoundPassMap` from `RoundKraus.lean`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Threshold Schedule Bound and Classical Disjoint-Wire Invariance -/

lemma integerGroverSteps_le_T (q T N : ℕ) : integerGroverSteps q T N ≤ T := by
  unfold integerGroverSteps
  by_cases hN : N = 0
  · simp [hN]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hN hn)]
    have hsub :
        ((Finset.range (T + 1)).filter fun r =>
          (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N ≤ 2 * T) ⊆ Finset.range T := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_range]
      have h2q : 2 ≤ 2 ^ (q + 1) := by
        rw [pow_succ']
        have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        omega
      have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
      have h1 : (2 * r + 3) ^ 2 * 2 ≤ (2 * r + 3) ^ 2 * 2 ^ (q + 1) :=
        Nat.mul_le_mul_left _ h2q
      have h2 : (2 * r + 3) ^ 2 * 2 ^ (q + 1) * 1 ≤ (2 * r + 3) ^ 2 * 2 ^ (q + 1) * N :=
        Nat.mul_le_mul_left _ hN1
      have h3 : (2 * r + 3) ^ 2 * 2 ≤ 2 * T := by linarith [hr.2]
      have h4 : 2 * r + 3 ≤ (2 * r + 3) ^ 2 := by nlinarith
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

lemma runClassicalStep_agree_of_disjoint {q L w N : ℕ}
    (g : TemplateStep q L w N) (D : Fin N → Prop)
    (hdisj : ∀ z : Fin N, D z → stepDisjointWire g z)
    {y₁ y₂ : QubitBasis N} (hagree : ∀ z : Fin N, ¬ D z → y₁ z = y₂ z) :
    (∀ z : Fin N, ¬ D z → runClassicalStep g y₁ z = runClassicalStep g y₂ z) ∧
    (∀ z : Fin N, D z → runClassicalStep g y₁ z = y₁ z) := by
  cases g with
  | hadamard a =>
      exact ⟨fun z hz => hagree z hz, fun _ _ => rfl⟩
  | pauliZ a =>
      exact ⟨fun z hz => hagree z hz, fun _ _ => rfl⟩
  | ctrlStage t inv ctrl wires hd =>
      exact ⟨fun z hz => hagree z hz, fun _ _ => rfl⟩
  | pauliX a =>
      have ha : ¬ D a := fun hDa => (hdisj a hDa) rfl
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · by_cases hza : z = a
        · subst hza; simp [runClassicalStep, updateWire, hagree z ha]
        · simp [runClassicalStep, updateWire, hza, hagree z hz]
      · have hza : z ≠ a := fun h => ha (h ▸ hz)
        simp [runClassicalStep, updateWire, hza]
  | cnot c t hne =>
      have hc : ¬ D c := fun hDc => (hdisj c hDc).1 rfl
      have ht : ¬ D t := fun hDt => (hdisj t hDt).2 rfl
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · by_cases hzt : z = t
        · subst hzt; simp [runClassicalStep, updateWire, hagree c hc, hagree z ht]
        · simp [runClassicalStep, updateWire, hzt, hagree z hz]
      · have hzt : z ≠ t := fun h => ht (h ▸ hz)
        simp [runClassicalStep, updateWire, hzt]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      have hc₁ : ¬ D c₁ := fun hD => (hdisj c₁ hD).1 rfl
      have hc₂ : ¬ D c₂ := fun hD => (hdisj c₂ hD).2.1 rfl
      have ht : ¬ D t := fun hD => (hdisj t hD).2.2 rfl
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · by_cases hzt : z = t
        · subst hzt; simp [runClassicalStep, updateWire, hagree c₁ hc₁, hagree c₂ hc₂, hagree z ht]
        · simp [runClassicalStep, updateWire, hzt, hagree z hz]
      · have hzt : z ≠ t := fun h => ht (h ▸ hz)
        simp [runClassicalStep, updateWire, hzt]

lemma runClassicalCircuit_agree_of_disjoint {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (D : Fin N → Prop)
    (hdisj : ∀ z : Fin N, D z → ∀ g ∈ C, stepDisjointWire g z)
    {y₁ y₂ : QubitBasis N} (hagree : ∀ z : Fin N, ¬ D z → y₁ z = y₂ z) :
    (∀ z : Fin N, ¬ D z → runClassicalCircuit C y₁ z = runClassicalCircuit C y₂ z) ∧
    (∀ z : Fin N, D z → runClassicalCircuit C y₁ z = y₁ z) := by
  induction C generalizing y₁ y₂ with
  | nil =>
      exact ⟨fun z hz => hagree z hz, fun _ _ => rfl⟩
  | cons g rest ih =>
      have hg := runClassicalStep_agree_of_disjoint g D
        (fun z hz => hdisj z hz g List.mem_cons_self) hagree
      have hrest := ih (fun z hz g' hg' => hdisj z hz g' (List.mem_cons_of_mem g hg')) hg.1
      simp only [runClassicalCircuit_cons]
      exact ⟨hrest.1, fun z hz => (hrest.2 z hz).trans (hg.2 z hz)⟩

lemma stepDisjointWire_estScheduleCompute_of_roundSim_or_proof
    (M q w L R T : ℕ) (r : Fin R) (z : Fin (verTotalWires M q w L R T))
    (hz : (offRoundSim M q w L R T ≤ z.val ∧ z.val < offVerifyScr M q w L R T) ∨
          selTotalWires M q w L R T ≤ z.val) :
    ∀ g ∈ estScheduleComputeCircuit M q w L R T r, stepDisjointWire g z := by
  have hbound_sel := offOutMatchAcc_end M q w L R T
  have hval_ne : ∀ {w' : Fin (verTotalWires M q w L R T)},
      w'.val < offRoundSim M q w L R T ∨
        (offVerifyScr M q w L R T ≤ w'.val ∧ w'.val < selTotalWires M q w L R T) →
      z ≠ w' := by
    intro w' hw' heq
    rw [heq] at hz
    unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
      offEstHit offVerifyScr at hbound_sel
    omega
  unfold estScheduleComputeCircuit
  refine stepDisjointWire_append (stepDisjointWire_append ?_ ?_) ?_
  · refine stepDisjointWire_flatMap _ _ z fun j _ => ?_
    refine stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ z
      (fun idx => hval_ne (Or.inl ?_))
      (fun idx => hval_ne (Or.inl ?_))
      (fun s => hval_ne (Or.inr ⟨?_, ?_⟩))
      (hval_ne (Or.inr ⟨?_, ?_⟩))
    · simp only [vWire, liftSelWire_val, selEstPathWire, selEstDummyBlockWire, mkBlockWire_val]
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by have := idx.isLt; simp [h0] at this
      have hsub : (idx.val / L) * L + idx.val % L < dummyTrialWidth q w L := by
        have := pairIdx_lt ((Nat.div_lt_iff_lt_mul hL).mpr idx.isLt) (Nat.mod_lt idx.val hL)
        unfold dummyTrialWidth; omega
      have hlt := pairIdx_lt (pairIdx_lt r.isLt j.isLt) hsub
      unfold offRoundSim; omega
    · simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by have := idx.isLt; simp [h0] at this
      have hsub : (idx.val / L) * L + idx.val % L < dummyTrialWidth q w L := by
        have := pairIdx_lt ((Nat.div_lt_iff_lt_mul hL).mpr idx.isLt) (Nat.mod_lt idx.val hL)
        unfold dummyTrialWidth; omega
      have hlt := pairIdx_lt r.isLt hsub
      unfold offRoundSim offEstDummy offDedup; omega
    · change offVerifyScr M q w L R T ≤ offEqScrQL M q w L R T + s.val
      unfold offEqScrQL offRunStep offEstDP offEstHit; omega
    · change offEqScrQL M q w L R T + s.val < selTotalWires M q w L R T
      have hs := s.isLt
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes at hbound_sel; omega
    · simp only [vWire, liftSelWire_val, selEstHitWire, mkBlockWire_val]
      unfold offEstHit; omega
    · simp only [vWire, liftSelWire_val, selEstHitWire, mkBlockWire_val]
      have hj := j.isLt
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
        at hbound_sel; omega
  · refine stepDisjointWire_oneHotCountCircuit _ _ _ z
      (fun j => hval_ne (Or.inr ⟨?_, ?_⟩))
      (fun p => hval_ne (Or.inr ⟨?_, ?_⟩))
    · simp only [vWire, liftSelWire_val, selEstHitWire, mkBlockWire_val]; unfold offEstHit; omega
    · simp only [vWire, liftSelWire_val, selEstHitWire, mkBlockWire_val]; have hj := j.isLt
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
        at hbound_sel; omega
    · change offVerifyScr M q w L R T ≤ offEstDP M q w L R T + (p.1.val * (T + 1) + p.2.val)
      unfold offEstDP offEstHit; omega
    · change offEstDP M q w L R T + (p.1.val * (T + 1) + p.2.val) < selTotalWires M q w L R T
      have hp := pairIdx_lt p.1.isLt p.2.isLt
      unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
        at hbound_sel; omega
  · refine stepDisjointWire_flatMap _ _ z fun n _ => ?_
    refine stepDisjointWire_flatMap _ _ z fun k _ g hg => ?_
    by_cases hkn : k.val < integerGroverSteps q T n.val
    · simp only [hkn, ↓reduceIte, List.mem_singleton] at hg
      subst hg
      refine ⟨hval_ne (Or.inr ⟨?_, ?_⟩), hval_ne (Or.inr ⟨?_, ?_⟩)⟩
      · simp only [vWire, liftSelWire_val, selEstDPWire, mkBlockWire_val]
        unfold offEstDP offEstHit; omega
      · simp only [vWire, liftSelWire_val, selEstDPWire, mkBlockWire_val]
        have hp := pairIdx_lt (Fin.last T).isLt n.isLt
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
          at hbound_sel; omega
      · simp only [vWire, liftSelWire_val, selRunStepWire, mkBlockWire_val]
        unfold offRunStep offEstDP offEstHit; omega
      · simp only [vWire, liftSelWire_val, selRunStepWire, mkBlockWire_val]; have hk := k.isLt
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL at hbound_sel; omega
    · simp [hkn] at hg

/-! ## 2. Active Round Subspace Lifting (`embRoundActive`, `liftActiveOp`) and Controlled Jordan Steps -/

/-- Canonical equivalence `SimLocBasis q w L ≃ QubitBasis (simActiveWidth q w L)`. -/
def simLocEquivActive (q w L : ℕ) :
    SimLocBasis q w L ≃ QubitBasis (simActiveWidth q w L) :=
  (Equiv.mk
    (fun ⟨⟨ws, P⟩, u⟩ => (ws, (P, u)))
    (fun ⟨ws, P, u⟩ => ((ws, P), u))
    (fun ⟨⟨_, _⟩, _⟩ => rfl)
    (fun ⟨_, _, _⟩ => rfl)).trans (simActiveWiresEquiv q w L)

/-- Embedding of round `r`'s active `(ws, hist, activePf)` block (`simActiveWidth q w L` wires)
into `verTotalWires M q w L R T`. -/
def embRoundActive (M q w L R T : ℕ) (r : Fin R) :
    Fin (simActiveWidth q w L) ↪ Fin (verTotalWires M q w L R T) where
  toFun u :=
    vWire M q w L R T
      (selRoundSimBlockWire M q w L R T r ⟨u.val, by
        have := u.isLt; unfold roundSimWidth simActiveWidth at *; omega⟩)
  inj' u₁ u₂ h := by
    have hv := congrArg Fin.val h
    simp only [vWire, liftSelWire_val, selRoundSimBlockWire, mkBlockWire_val] at hv
    exact Fin.ext (by omega)

/-- Lift a local `SimLocBasis q w L` operator to `verTotalWires M q w L R T` acting on
`embRoundActive M q w L R T r` and identically on all complementary wires. -/
def liftActiveOp (M q w L R T : ℕ) (r : Fin R)
    (A : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ) :
    Matrix (QubitBasis (verTotalWires M q w L R T))
           (QubitBasis (verTotalWires M q w L R T)) ℂ :=
  Matrix.of fun x y =>
    let sx := (splitWiresEquiv (embRoundActive M q w L R T r)).symm x
    let sy := (splitWiresEquiv (embRoundActive M q w L R T r)).symm y
    if sx.2 = sy.2 then
      A ((simLocEquivActive q w L).symm sx.1) ((simLocEquivActive q w L).symm sy.1)
    else 0

lemma liftActiveOp_apply_merge (M q w L R T : ℕ) (r : Fin R)
    (A : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ)
    (p₁ p₂ : SimLocBasis q w L)
    (v₁ v₂ : ComplWires (embRoundActive M q w L R T r) → Bool) :
    liftActiveOp M q w L R T r A
      (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₁) v₁)
      (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₂) v₂) =
    if v₁ = v₂ then A p₁ p₂ else 0 := by
  unfold liftActiveOp
  rw [Matrix.of_apply]
  dsimp only
  have hx : (splitWiresEquiv (embRoundActive M q w L R T r)).symm
      (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₁) v₁) =
      (simLocEquivActive q w L p₁, v₁) :=
    (splitWiresEquiv (embRoundActive M q w L R T r)).left_inv (simLocEquivActive q w L p₁, v₁)
  have hy : (splitWiresEquiv (embRoundActive M q w L R T r)).symm
      (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₂) v₂) =
      (simLocEquivActive q w L p₂, v₂) :=
    (splitWiresEquiv (embRoundActive M q w L R T r)).left_inv (simLocEquivActive q w L p₂, v₂)
  rw [hx, hy, (simLocEquivActive q w L).symm_apply_apply,
    (simLocEquivActive q w L).symm_apply_apply]

lemma liftActiveOp_one (M q w L R T : ℕ) (r : Fin R) :
    liftActiveOp M q w L R T r 1 = 1 := by
  ext x y
  rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨u₁, v₁⟩, rfl⟩
  rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective y with ⟨⟨u₂, v₂⟩, rfl⟩
  rcases (simLocEquivActive q w L).surjective u₁ with ⟨p₁, rfl⟩
  rcases (simLocEquivActive q w L).surjective u₂ with ⟨p₂, rfl⟩
  rw [Matrix.one_apply]
  change liftActiveOp M q w L R T r 1
    (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₁) v₁)
    (mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₂) v₂) =
    if mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₁) v₁ =
       mergeWires (embRoundActive M q w L R T r) (simLocEquivActive q w L p₂) v₂ then 1 else 0
  rw [liftActiveOp_apply_merge]
  by_cases hv : v₁ = v₂
  · subst hv
    simp [mergeWires_inj, (simLocEquivActive q w L).injective.eq_iff, Matrix.one_apply]
  · simp [mergeWires_inj, hv]

lemma liftActiveOp_mul (M q w L R T : ℕ) (r : Fin R)
    (A B : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ) :
    liftActiveOp M q w L R T r (A * B) =
      liftActiveOp M q w L R T r A * liftActiveOp M q w L R T r B := by
  ext x y
  rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨u₁, v₁⟩, rfl⟩
  rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective y with ⟨⟨u₂, v₂⟩, rfl⟩
  rcases (simLocEquivActive q w L).surjective u₁ with ⟨p₁, rfl⟩
  rcases (simLocEquivActive q w L).surjective u₂ with ⟨p₂, rfl⟩
  let emb := embRoundActive M q w L R T r
  change liftActiveOp M q w L R T r (A * B)
      (mergeWires emb (simLocEquivActive q w L p₁) v₁)
      (mergeWires emb (simLocEquivActive q w L p₂) v₂) =
    (liftActiveOp M q w L R T r A * liftActiveOp M q w L R T r B)
      (mergeWires emb (simLocEquivActive q w L p₁) v₁)
      (mergeWires emb (simLocEquivActive q w L p₂) v₂)
  rw [liftActiveOp_apply_merge]
  conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv emb), Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext u₃
    rw [Finset.sum_eq_single v₂
      (fun v₃ _ hne => by
        have hsw : splitWiresEquiv emb (u₃, v₃) = mergeWires emb u₃ v₃ := rfl
        rcases (simLocEquivActive q w L).surjective u₃ with ⟨p₃, rfl⟩
        rw [hsw, liftActiveOp_apply_merge, liftActiveOp_apply_merge]
        simp [hne])
      (by simp)]
  by_cases hv : v₁ = v₂
  · subst hv
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl), Matrix.mul_apply,
      ← Equiv.sum_comp (simLocEquivActive q w L)]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    have hsw : splitWiresEquiv emb (simLocEquivActive q w L p₃, v₁) =
      mergeWires emb (simLocEquivActive q w L p₃) v₁ := rfl
    rw [hsw, liftActiveOp_apply_merge, liftActiveOp_apply_merge]
    simp
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hv hn)]
    symm
    refine Finset.sum_eq_zero fun u₃ _ => ?_
    rcases (simLocEquivActive q w L).surjective u₃ with ⟨p₃, rfl⟩
    have hsw : splitWiresEquiv emb (simLocEquivActive q w L p₃, v₂) =
      mergeWires emb (simLocEquivActive q w L p₃) v₂ := rfl
    rw [hsw, liftActiveOp_apply_merge, liftActiveOp_apply_merge]
    simp [hv]

/-- Clean control-and-scratch predicate outside `embRoundActive M q w L R T r` holding throughout
the Jordan reflection core of round `r`. -/
def GoodCoreState (M q w L R T : ℕ) (r : Fin R) (S : Fin q ↪ Fin M) (K_r : ℕ)
    (y : QubitBasis (verTotalWires M q w L R T)) : Prop :=
  y (vWire M q w L R T (selOneWire M q w L R T)) = true ∧
  (∀ (s : Fin q) (bit : Fin L),
    y (vWire M q w L R T (selPathWire M q w L R T r s bit)) = encodePathBits L S s bit) ∧
  (∀ k : Fin T,
    y (vWire M q w L R T (selRunStepWire M q w L R T k)) = decide (k.val < K_r)) ∧
  (∀ s : Fin (2 * (q * L) + 1), y (verEqScrQLEmb M q w L R T s) = false) ∧
  y (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false ∧
  y (vWire M q w L R T (selRejResWire M q w L R T)) = false ∧
  (∀ s : Fin ((L + 1 + w + q * L) + 1), y (verInMatchAccEmb M q w L R T s) = false)

private lemma not_mem_embRoundActive {M q w L R T : ℕ} (r : Fin R)
    (z : Fin (verTotalWires M q w L R T))
    (hz : z.val < offRoundSim M q w L R T ∨ offVerifyScr M q w L R T ≤ z.val) :
    ∀ u : Fin (simActiveWidth q w L), embRoundActive M q w L R T r u ≠ z := by
  intro u heq
  have hv : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) = z.val :=
    congrArg Fin.val heq
  have hsub : u.val < roundSimWidth q w L := by
    have := u.isLt; unfold roundSimWidth simActiveWidth at *; omega
  have hlt := pairIdx_lt r.isLt hsub
  unfold offVerifyScr at hz
  omega

lemma goodCoreState_of_liftActiveOp_ne_zero {M q w L R T : ℕ} (r : Fin R)
    (S : Fin q ↪ Fin M) (K_r : ℕ)
    (A : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ)
    {x y : QubitBasis (verTotalWires M q w L R T)}
    (hne : liftActiveOp M q w L R T r A x y ≠ 0)
    (hy : GoodCoreState M q w L R T r S K_r y) :
    GoodCoreState M q w L R T r S K_r x := by
  have hcompl : ∀ z : Fin (verTotalWires M q w L R T),
      (∀ u : Fin (simActiveWidth q w L), embRoundActive M q w L R T r u ≠ z) → x z = y z := by
    intro z hz
    unfold liftActiveOp at hne
    rw [Matrix.of_apply] at hne
    by_cases h2 : ((splitWiresEquiv (embRoundActive M q w L R T r)).symm x).2 =
        ((splitWiresEquiv (embRoundActive M q w L R T r)).symm y).2
    · exact congrFun h2 ⟨z, hz⟩
    · exfalso; apply hne; simp [h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcompl _ (not_mem_embRoundActive r _ (Or.inl (by
      simp only [vWire, liftSelWire_val, selOneWire, mkBlockWire_val]
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega)))]; exact hy.1
  · intro s bit
    rw [hcompl _ (not_mem_embRoundActive r _ (Or.inl (by
      simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
      have hsub : s.val * L + bit.val < dummyTrialWidth q w L := by
        have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega
      have := pairIdx_lt r.isLt hsub
      unfold offRoundSim offEstDummy offDedup; omega)))]; exact hy.2.1 s bit
  · intro k
    rw [hcompl _ (not_mem_embRoundActive r _ (Or.inr (by
      simp only [vWire, liftSelWire_val, selRunStepWire, mkBlockWire_val]
      unfold offRunStep offEstDP offEstHit; omega)))]; exact hy.2.2.1 k
  · intro s
    rw [hcompl _ (not_mem_embRoundActive r _ (Or.inr (by
      change offVerifyScr M q w L R T ≤ offEqScrQL M q w L R T + s.val
      unfold offEqScrQL offRunStep offEstDP offEstHit; omega)))]; exact hy.2.2.2.1 s
  · rw [hcompl _ (not_mem_embRoundActive r _ (Or.inr (by
      simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
      unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
      omega)))]; exact hy.2.2.2.2.1
  · rw [hcompl _ (not_mem_embRoundActive r _ (Or.inr (by
      simp only [vWire, liftSelWire_val, selRejResWire, mkBlockWire_val]
      unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)))]; exact hy.2.2.2.2.2.1
  · intro s
    rw [hcompl _ (not_mem_embRoundActive r _ (Or.inr (by
      change offVerifyScr M q w L R T ≤ offInMatchAcc M q w L R T + s.val
      unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)))]
    exact hy.2.2.2.2.2.2 s

private lemma mul_eq_liftActiveOp_on_good {M q w L R T : ℕ} (r : Fin R)
    (S : Fin q ↪ Fin M) (K_r : ℕ)
    (U₂ U₁ : Matrix (QubitBasis (verTotalWires M q w L R T))
                    (QubitBasis (verTotalWires M q w L R T)) ℂ)
    (A₂ A₁ : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ)
    (h₁ : ∀ x y, GoodCoreState M q w L R T r S K_r y →
      U₁ x y = liftActiveOp M q w L R T r A₁ x y)
    (h₂ : ∀ x y, GoodCoreState M q w L R T r S K_r y →
      U₂ x y = liftActiveOp M q w L R T r A₂ x y) :
    ∀ x y, GoodCoreState M q w L R T r S K_r y →
      (U₂ * U₁) x y = liftActiveOp M q w L R T r (A₂ * A₁) x y := by
  intro x y hy
  rw [liftActiveOp_mul, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [h₁ z y hy]
  by_cases h0 : liftActiveOp M q w L R T r A₁ z y = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h₂ x z (goodCoreState_of_liftActiveOp_ne_zero r S K_r A₁ h0 hy)]

lemma evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R)
    (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl)
    (x y : QubitBasis (verTotalWires M q w L R T)) :
    (y ctrl = false →
      evalTemplateCircuit V (ctrlPathSimCircuit M q w L R T r ctrl hctrl) x y =
        (1 : Matrix _ _ ℂ) x y ∧
      evalTemplateCircuit V (invertTemplateCircuit (ctrlPathSimCircuit M q w L R T r ctrl hctrl)) x y =
        (1 : Matrix _ _ ℂ) x y) ∧
    (y ctrl = true →
      evalTemplateCircuit V (ctrlPathSimCircuit M q w L R T r ctrl hctrl) x y =
        liftActiveOp M q w L R T r (locPathSimU V) x y ∧
      evalTemplateCircuit V (invertTemplateCircuit (ctrlPathSimCircuit M q w L R T r ctrl hctrl)) x y =
        liftActiveOp M q w L R T r (locPathSimU V)ᴴ x y) := by
  let embPS := embPathSim M q w L R T r ctrl hctrl
  let embAct := embRoundActive M q w L R T r
  have hstep_ctrl : ∀ g ∈ ctrlPathSimCircuit M q w L R T r ctrl hctrl,
      stepControlledOnWire ctrl g := by
    rw [ctrlPathSimCircuit_eq_mapTemplateCircuit]
    intro g hg
    rw [mapTemplateCircuit, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    have hc₀ := stepControlledOnWire_localCtrlPathSim q w L g₀ hg₀
    have hz0 : embPS ⟨0, by omega⟩ = ctrl := embPathSim_zero M q w L R T r ctrl hctrl
    cases g₀ with
    | hadamard _ | pauliX _ | pauliZ _ | cnot _ _ _ => exact False.elim hc₀
    | toffoli c₁ _ _ _ _ _ =>
        dsimp [mapTemplateStep, stepControlledOnWire] at hc₀ ⊢; subst hc₀; exact hz0
    | ctrlStage _ _ c _ _ =>
        dsimp [mapTemplateStep, stepControlledOnWire] at hc₀ ⊢; subst hc₀; exact hz0
  have hctrl_not_act : ∀ u : Fin (simActiveWidth q w L), embAct u ≠ ctrl :=
    fun u => hctrl ⟨u.val, by have := u.isLt; unfold roundSimWidth simActiveWidth at *; omega⟩
  have hps_succ : ∀ u : Fin (simActiveWidth q w L),
      embPS ⟨u.val + 1, by omega⟩ = embAct u :=
    fun u => embPathSim_succ M q w L R T r ctrl hctrl u
  -- Helper evaluating `mapTemplateCircuit embPS C_loc x y` when `y ctrl = true` and `C_loc` is controlled on `0`.
  have heval_true : ∀ (C_loc : TemplateCircuit q L w (simActiveWidth q w L + 1)),
      (∀ g₀ ∈ C_loc, stepControlledOnWire ⟨0, by omega⟩ g₀) →
      y ctrl = true →
      evalTemplateCircuit V (mapTemplateCircuit embPS C_loc) x y =
        liftActiveOp M q w L R T r
          (Matrix.of fun p₁ p₂ =>
            evalTemplateCircuit V C_loc
              (mkSimLocState true p₁.1.1 p₁.1.2 p₁.2)
              (mkSimLocState true p₂.1.1 p₂.1.2 p₂.2)) x y := by
    intro C_loc hC_ctrl hy_true
    rcases (splitWiresEquiv embPS).surjective x with ⟨⟨ux, vx⟩, rfl⟩
    rcases (splitWiresEquiv embPS).surjective y with ⟨⟨uy, vy⟩, rfl⟩
    have hsw_x : splitWiresEquiv embPS (ux, vx) = mergeWires embPS ux vx := rfl
    have hsw_y : splitWiresEquiv embPS (uy, vy) = mergeWires embPS uy vy := rfl
    rw [hsw_x, hsw_y, evalTemplateCircuit_mapTemplateCircuit]
    have huy0 : uy ⟨0, by omega⟩ = true := by
      have := mergeWires_wires embPS uy vy ⟨0, by omega⟩
      rw [embPathSim_zero] at this
      rw [← this, ← hsw_y]; exact hy_true
    -- Compare `(splitWiresEquiv embAct).symm (mergeWires embPS u v)`
    have hact_split : ∀ (u : QubitBasis (simActiveWidth q w L + 1)) (v : ComplWires embPS → Bool),
        ((splitWiresEquiv embAct).symm (mergeWires embPS u v)).1 =
          fun k : Fin (simActiveWidth q w L) => u ⟨k.val + 1, by omega⟩ := by
      intro u v; funext k
      change mergeWires embPS u v (embAct k) = _
      rw [← hps_succ k, mergeWires_wires]
    have hcompl_iff :
        (((splitWiresEquiv embAct).symm (mergeWires embPS ux vx)).2 =
         ((splitWiresEquiv embAct).symm (mergeWires embPS uy vy)).2) ↔
        (ux ⟨0, by omega⟩ = uy ⟨0, by omega⟩ ∧ vx = vy) := by
      constructor
      · intro h2
        have h0 : ux ⟨0, by omega⟩ = uy ⟨0, by omega⟩ := by
          have hc := congrFun h2 ⟨ctrl, hctrl_not_act⟩
          change mergeWires embPS ux vx ctrl = mergeWires embPS uy vy ctrl at hc
          rwa [← embPathSim_zero M q w L R T r ctrl hctrl, mergeWires_wires, mergeWires_wires] at hc
        refine ⟨h0, ?_⟩
        funext ⟨z, hz⟩
        have hz_not_act : ∀ k : Fin (simActiveWidth q w L), embAct k ≠ z := by
          intro k hk; exact hz ⟨k.val + 1, by omega⟩ (by rw [hps_succ k]; exact hk)
        have hc := congrFun h2 ⟨z, hz_not_act⟩
        change mergeWires embPS ux vx z = mergeWires embPS uy vy z at hc
        rwa [mergeWires_compl embPS ux vx ⟨z, hz⟩, mergeWires_compl embPS uy vy ⟨z, hz⟩] at hc
      · rintro ⟨h0, rfl⟩
        funext ⟨z, hz_act⟩
        change mergeWires embPS ux vx z = mergeWires embPS uy vx z
        by_cases hzc : z = ctrl
        · subst z
          rw [← embPathSim_zero M q w L R T r ctrl hctrl, mergeWires_wires, mergeWires_wires, h0]
        · have hz_ps : ∀ idx : Fin (simActiveWidth q w L + 1), embPS idx ≠ z := by
            intro idx hidx
            by_cases hi0 : idx.val = 0
            · have hi : idx = ⟨0, by omega⟩ := Fin.ext hi0
              rw [hi, embPathSim_zero] at hidx; exact hzc hidx.symm
            · let k : Fin (simActiveWidth q w L) := ⟨idx.val - 1, by omega⟩
              have hi : idx = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
              rw [hi, hps_succ k] at hidx; exact hz_act k hidx
          rw [mergeWires_compl embPS ux vx ⟨z, hz_ps⟩, mergeWires_compl embPS uy vx ⟨z, hz_ps⟩]
    unfold liftActiveOp
    rw [Matrix.of_apply]
    dsimp only
    change (if vx = vy then evalTemplateCircuit V C_loc ux uy else 0) =
      if ((splitWiresEquiv embAct).symm (mergeWires embPS ux vx)).2 =
         ((splitWiresEquiv embAct).symm (mergeWires embPS uy vy)).2 then
        (Matrix.of fun p₁ p₂ : SimLocBasis q w L =>
          evalTemplateCircuit V C_loc (mkSimLocState true p₁.1.1 p₁.1.2 p₁.2)
            (mkSimLocState true p₂.1.1 p₂.1.2 p₂.2))
          ((simLocEquivActive q w L).symm ((splitWiresEquiv embAct).symm (mergeWires embPS ux vx)).1)
          ((simLocEquivActive q w L).symm ((splitWiresEquiv embAct).symm (mergeWires embPS uy vy)).1)
      else 0
    simp only [hcompl_iff]
    rw [hact_split, hact_split]
    by_cases hv : vx = vy
    · subst hv
      by_cases hx0 : ux ⟨0, by omega⟩ = true
      · have h0eq : ux ⟨0, by omega⟩ = uy ⟨0, by omega⟩ := by rw [hx0, huy0]
        simp only [h0eq, and_self, ↓reduceIte, Matrix.of_apply]
        have hmk : ∀ u : QubitBasis (simActiveWidth q w L + 1),
            u ⟨0, by omega⟩ = true →
            (let p := (simLocEquivActive q w L).symm (fun k => u ⟨k.val + 1, by omega⟩)
             mkSimLocState true p.1.1 p.1.2 p.2) = u := by
          intro u hu0
          let p := (simLocEquivActive q w L).symm (fun k => u ⟨k.val + 1, by omega⟩)
          have hp_enc : encodeSimActiveWires (p.1.1, (p.1.2, p.2)) =
              (fun k : Fin (simActiveWidth q w L) => u ⟨k.val + 1, by omega⟩) :=
            (simLocEquivActive q w L).apply_symm_apply _
          funext idx
          by_cases hi0 : idx.val = 0
          · have hi : idx = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi, mkSimLocState_zero, hu0]
          · let k : Fin (simActiveWidth q w L) := ⟨idx.val - 1, by omega⟩
            have hi : idx = ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
            rw [hi, mkSimLocState_succ]
            exact congrFun hp_enc k
        rw [hmk ux hx0, hmk uy huy0]
      · have hx0f : ux ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hx0
        have h0ne : ux ⟨0, by omega⟩ ≠ uy ⟨0, by omega⟩ := by rw [hx0f, huy0]; decide
        simp only [h0ne, false_and, ↓reduceIte]
        exact (evalTemplateCircuit_of_controlledOnWire V ⟨0, by omega⟩ C_loc hC_ctrl ux uy).1 h0ne
    · simp [hv]
  refine ⟨fun hy_false => ⟨?_, ?_⟩, fun hy_true => ⟨?_, ?_⟩⟩
  · rw [(evalTemplateCircuit_of_controlledOnWire V ctrl _ hstep_ctrl x y).2 hy_false,
      Matrix.one_apply]
  · have hinv_ctrl := stepControlledOnWire_invertCircuit hstep_ctrl
    rw [(evalTemplateCircuit_of_controlledOnWire V ctrl _ hinv_ctrl x y).2 hy_false,
      Matrix.one_apply]
  · rw [ctrlPathSimCircuit_eq_mapTemplateCircuit]
    exact heval_true (localCtrlPathSimCircuit q w L)
      (stepControlledOnWire_localCtrlPathSim q w L) hy_true
  · rw [ctrlPathSimCircuit_eq_mapTemplateCircuit, invertTemplateCircuit_mapTemplateCircuit]
    rw [heval_true (invertTemplateCircuit (localCtrlPathSimCircuit q w L))
      (stepControlledOnWire_invertCircuit (stepControlledOnWire_localCtrlPathSim q w L)) hy_true]
    congr 1
    ext p₁ p₂
    rw [Matrix.of_apply, evalTemplateCircuit_invert, Matrix.conjTranspose_apply]
    rfl

lemma evalTemplateCircuit_ctrlReflRej_on_good {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (S : Fin q ↪ Fin M) (K_r : ℕ) (k : Fin T)
    (x y : QubitBasis (verTotalWires M q w L R T))
    (hy : GoodCoreState M q w L R T r S K_r y) :
    evalTemplateCircuit V (ctrlReflRejCircuit M q w L R T r k) x y =
      liftActiveOp M q w L R T r
        (if k.val < K_r then (1 - (2 : ℂ) • locProjRej w L S) else 1) x y := by
  rw [evalTemplateCircuit_ctrlReflRejCircuit]
  have hrej := runClassicalCircuit_rejPredicateComputeCircuit M q w L R T r y hy.2.2.2.1 hy.2.2.2.2.1
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, hrej]
    simp only [updateWire, ↓reduceIte, hy.2.2.2.2.2.1, Bool.xor_false, hy.2.2.1 k]
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨u, v⟩, hxu⟩
    rcases (simLocEquivActive q w L).surjective u with ⟨⟨⟨ws, P⟩, apf⟩, rfl⟩
    have hx_eq : x = mergeWires (embRoundActive M q w L R T r)
        (simLocEquivActive q w L ((ws, P), apf)) v := hxu.symm
    conv_rhs => rw [hx_eq, liftActiveOp_apply_merge]
    simp only [↓reduceIte]
    have hhist : ∀ (s : Fin q) (bit : Fin L),
        x (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) = P s bit := by
      intro s bit
      let uk : Fin (simActiveWidth q w L) := ⟨(L + 1 + w) + (s.val * L + bit.val), by
        have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
      have hw : vWire M q w L R T (selSimHistWire M q w L R T r s bit) =
          embRoundActive M q w L R T r uk := rfl
      rw [hw, hx_eq, mergeWires_wires]
      have hdec := (simActiveWiresEquiv q w L).left_inv (ws, (P, apf))
      exact congrFun (congrFun (congrArg (fun z => z.2.1) hdec) s) bit
    have hout : x (vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)) = ws.2.1 := by
      let uk : Fin (simActiveWidth q w L) := ⟨L, by unfold simActiveWidth; omega⟩
      have hw : vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩) =
          embRoundActive M q w L R T r uk := rfl
      rw [hw, hx_eq, mergeWires_wires]
      have hdec := (simActiveWiresEquiv q w L).left_inv (ws, (P, apf))
      exact congrArg (fun z => z.1.2.1) hdec
    have hpred_iff :
        ((∀ (s : Fin q) (bit : Fin L),
            x (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
              x (vWire M q w L R T (selPathWire M q w L R T r s bit))) ∧
          x (vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)) = false) ↔
        (P = encodePathBits L S ∧ ws.2.1 = false) := by
      simp_rw [hhist, hy.2.1, hout]
      exact ⟨fun ⟨h1, h2⟩ => ⟨funext fun s => funext fun bit => h1 s bit, h2⟩,
             fun ⟨h1, h2⟩ => ⟨fun s bit => congrFun (congrFun h1 s) bit, h2⟩⟩
    by_cases hk : k.val < K_r
    · simp only [hk, decide_true, Bool.true_and, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, locProjRej, Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases hp : P = encodePathBits L S ∧ ws.2.1 = false
      · have hp' := hpred_iff.mpr hp
        simp [hp, hp']; norm_num
      · have hp' : ¬ ((∀ (s : Fin q) (bit : Fin L),
            x (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) =
              x (vWire M q w L R T (selPathWire M q w L R T r s bit))) ∧
            x (vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)) = false) :=
          fun h => hp (hpred_iff.mp h)
        simp [hp, hp']
    · simp [hk, Matrix.one_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨ux, vx⟩, rfl⟩
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective y with ⟨⟨uy, vy⟩, rfl⟩
    rcases (simLocEquivActive q w L).surjective ux with ⟨px, rfl⟩
    rcases (simLocEquivActive q w L).surjective uy with ⟨py, rfl⟩
    let emb := embRoundActive M q w L R T r
    change (0 : ℂ) = liftActiveOp M q w L R T r _
      (mergeWires emb (simLocEquivActive q w L px) vx)
      (mergeWires emb (simLocEquivActive q w L py) vy)
    rw [liftActiveOp_apply_merge]
    by_cases hv : vx = vy
    · subst hv
      have hpne : px ≠ py := fun hpeq => by
        subst hpeq; exact hxy rfl
      by_cases hk : k.val < K_r
      · simp [hk, Matrix.sub_apply, Matrix.one_apply_ne hpne, locProjRej,
          Matrix.diagonal_apply_ne _ hpne]
      · simp [hk, Matrix.one_apply_ne hpne]
    · simp [hv]

lemma evalTemplateCircuit_ctrlReflIn_on_good {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (S : Fin q ↪ Fin M) (K_r : ℕ) (k : Fin T)
    (x y : QubitBasis (verTotalWires M q w L R T))
    (hy : GoodCoreState M q w L R T r S K_r y) :
    evalTemplateCircuit V (ctrlReflInCircuit M q w L R T r k) x y =
      liftActiveOp M q w L R T r
        (if k.val < K_r then ((2 : ℂ) • locProjIn q w L - 1) else 1) x y := by
  rcases evalTemplateCircuit_ctrlReflInCircuit M q w L R T V r k with ⟨d_diag, hdiag_eq, hdiag_val⟩
  rw [hdiag_eq]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, hdiag_val x hy.2.2.2.2.2.2, hy.2.2.1 k]
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨u, v⟩, hxu⟩
    rcases (simLocEquivActive q w L).surjective u with ⟨⟨⟨ws, P⟩, apf⟩, rfl⟩
    have hx_eq : x = mergeWires (embRoundActive M q w L R T r)
        (simLocEquivActive q w L ((ws, P), apf)) v := hxu.symm
    conv_rhs => rw [hx_eq, liftActiveOp_apply_merge]
    simp only [↓reduceIte]
    have hin_iff :
        (∀ idx : Fin (L + 1 + w + q * L),
          x (vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, by
            unfold roundSimWidth; omega⟩)) = false) ↔
        (ws, P) = initSimHist q w L := by
      have hpull : ∀ idx : Fin (L + 1 + w + q * L),
          x (vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, by
            unfold roundSimWidth; omega⟩)) =
          encodeSimActiveWires (ws, (P, apf)) ⟨idx.val, by unfold simActiveWidth; omega⟩ := by
        intro idx
        let uk : Fin (simActiveWidth q w L) := ⟨idx.val, by unfold simActiveWidth; omega⟩
        have hw : vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, by
            unfold roundSimWidth; omega⟩) = embRoundActive M q w L R T r uk := rfl
        rw [hw, hx_eq, mergeWires_wires]
        rfl
      simp_rw [hpull]
      constructor
      · intro hall
        have hdec : decodeSimActiveWires (encodeSimActiveWires (ws, (P, apf))) = (ws, (P, apf)) :=
          (simActiveWiresEquiv q w L).left_inv (ws, (P, apf))
        have hws_idx : ws.1 = zeroQubits L := by
          have heq := congrArg (fun z => z.1.1) hdec
          dsimp only at heq
          rw [← heq]; funext i; exact hall ⟨i.val, by omega⟩
        have hws_out : ws.2.1 = false := by
          have heq := congrArg (fun z => z.1.2.1) hdec
          dsimp only at heq
          rw [← heq]; exact hall ⟨L, by omega⟩
        have hws_anc : ws.2.2 = zeroQubits w := by
          have heq := congrArg (fun z => z.1.2.2) hdec
          dsimp only at heq
          rw [← heq]; funext j; exact hall ⟨L + 1 + j.val, by omega⟩
        have hP : P = (fun _ => zeroQubits L) := by
          have heq := congrArg (fun z => z.2.1) hdec
          dsimp only at heq
          rw [← heq]; funext s bit
          exact hall ⟨(L + 1 + w) + (s.val * L + bit.val), by
            have := pairIdx_lt s.isLt bit.isLt; omega⟩
        rcases ws with ⟨_, _, _⟩
        dsimp at hws_idx hws_out hws_anc
        subst hws_idx hws_out hws_anc hP
        rfl
      · rintro hinit idx
        rcases Prod.mk.inj hinit with ⟨rfl, rfl⟩
        dsimp [initSimHist, initAdaptiveWorkspace, zeroQubits, encodeSimActiveWires]
        by_cases h1 : idx.val < L + 1 + w
        · simp only [h1]
          by_cases h2 : idx.val < L
          · simp [h2]
          · by_cases h3 : idx.val = L <;> simp [h2, h3]
        · have h2 : idx.val < (L + 1 + w) + q * L := idx.isLt
          simp [h1, h2]
    by_cases hk : k.val < K_r
    · simp only [hk, decide_true, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, locProjIn, Matrix.diagonal_apply_eq, smul_eq_mul]
      by_cases hin : (ws, P) = initSimHist q w L
      · have hin' := hin_iff.mpr hin
        simp only [hin, hin', ↓reduceIte]; norm_num
      · have hin' : ¬ (∀ idx : Fin (L + 1 + w + q * L),
            x (vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨idx.val, _⟩)) = false) :=
          fun h => hin (hin_iff.mp h)
        simp [hin, hin']
    · simp [hk, Matrix.one_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective x with ⟨⟨ux, vx⟩, rfl⟩
    rcases (splitWiresEquiv (embRoundActive M q w L R T r)).surjective y with ⟨⟨uy, vy⟩, rfl⟩
    rcases (simLocEquivActive q w L).surjective ux with ⟨px, rfl⟩
    rcases (simLocEquivActive q w L).surjective uy with ⟨py, rfl⟩
    let emb := embRoundActive M q w L R T r
    change (0 : ℂ) = liftActiveOp M q w L R T r _
      (mergeWires emb (simLocEquivActive q w L px) vx)
      (mergeWires emb (simLocEquivActive q w L py) vy)
    rw [liftActiveOp_apply_merge]
    by_cases hv : vx = vy
    · subst hv
      have hpne : px ≠ py := fun hpeq => by subst hpeq; exact hxy rfl
      by_cases hk : k.val < K_r
      · simp [hk, Matrix.sub_apply, Matrix.one_apply_ne hpne, locProjIn,
          Matrix.diagonal_apply_ne _ hpne]
      · simp [hk, Matrix.one_apply_ne hpne]
    · simp [hv]

lemma evalTemplateCircuit_ctrlJordanStep_on_good {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (S : Fin q ↪ Fin M) (K_r : ℕ) (k : Fin T) :
    ∀ (x y : QubitBasis (verTotalWires M q w L R T)),
      GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V (ctrlJordanStepCircuit M q w L R T r k) x y =
        liftActiveOp M q w L R T r (if k.val < K_r then locJordanStep V S else 1) x y := by
  unfold ctrlJordanStepCircuit
  dsimp only
  rw [evalTemplateCircuit_append, evalTemplateCircuit_append, evalTemplateCircuit_append]
  let ctrlW := vWire M q w L R T (selRunStepWire M q w L R T k)
  have hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrlW :=
    fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRunStep offEstDP offEstHit offVerifyScr; omega))
  have hcU : ∀ x y, GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V (ctrlPathSimCircuit M q w L R T r ctrlW hctrl) x y =
        liftActiveOp M q w L R T r (if k.val < K_r then locPathSimU V else 1) x y := by
    intro x y hy
    have hps := evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp V r ctrlW hctrl x y
    have hyc := hy.2.2.1 k
    by_cases hk : k.val < K_r
    · simp only [hk, decide_true] at hyc ⊢
      exact (hps.2 hyc).1
    · simp only [hk, decide_false, ↓reduceIte] at hyc ⊢
      rw [(hps.1 hyc).1, liftActiveOp_one]
  have hcU_inv : ∀ x y, GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V
        (invertTemplateCircuit (ctrlPathSimCircuit M q w L R T r ctrlW hctrl)) x y =
        liftActiveOp M q w L R T r (if k.val < K_r then (locPathSimU V)ᴴ else 1) x y := by
    intro x y hy
    have hps := evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp V r ctrlW hctrl x y
    have hyc := hy.2.2.1 k
    by_cases hk : k.val < K_r
    · simp only [hk, decide_true] at hyc ⊢
      exact (hps.2 hyc).2
    · simp only [hk, decide_false, ↓reduceIte] at hyc ⊢
      rw [(hps.1 hyc).2, liftActiveOp_one]
  have h12 := mul_eq_liftActiveOp_on_good r S K_r _ _ _ _
    hcU (fun x y hy => evalTemplateCircuit_ctrlReflRej_on_good V r S K_r k x y hy)
  have h123 := mul_eq_liftActiveOp_on_good r S K_r _ _ _ _ h12 hcU_inv
  have h1234 := mul_eq_liftActiveOp_on_good r S K_r _ _ _ _ h123
    (fun x y hy => evalTemplateCircuit_ctrlReflIn_on_good V r S K_r k x y hy)
  intro x y hy
  rw [h1234 x y hy]
  congr 1
  by_cases hk : k.val < K_r
  · simp only [hk, ↓reduceIte, locJordanStep, jordanStep, Matrix.mul_assoc]
  · simp [hk]

lemma evalTemplateCircuit_allJordanSteps_on_good {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (S : Fin q ↪ Fin M)
    (K_r : ℕ) (hKT : K_r ≤ T) :
    ∀ (x y : QubitBasis (verTotalWires M q w L R T)),
      GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V
          ((List.finRange T).flatMap fun k => ctrlJordanStepCircuit M q w L R T r k) x y =
        liftActiveOp M q w L R T r ((locJordanStep V S) ^ K_r) x y := by
  rw [finRange_flatMap_eq_finPrefixFlatMap]
  have hpref : ∀ (m : ℕ) (hm : m ≤ T) (x y : QubitBasis (verTotalWires M q w L R T)),
      GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V
          (finPrefixFlatMap (fun k : Fin T => ctrlJordanStepCircuit M q w L R T r k) m hm) x y =
        liftActiveOp M q w L R T r ((locJordanStep V S) ^ (min K_r m)) x y := by
    intro m hm
    induction m with
    | zero =>
        intro x y _
        simp [finPrefixFlatMap, liftActiveOp_one]
    | succ m' ih =>
        have hm' : m' ≤ T := Nat.le_of_lt hm
        have hstep := evalTemplateCircuit_ctrlJordanStep_on_good V r S K_r ⟨m', hm⟩
        have hcomp := mul_eq_liftActiveOp_on_good r S K_r _ _ _ _ (ih hm') hstep
        intro x y hy
        simp only [finPrefixFlatMap, evalTemplateCircuit_append]
        rw [hcomp x y hy]
        congr 1
        by_cases hlt : m' < K_r
        · have hmin1 : min K_r m' = m' := Nat.min_eq_right (Nat.le_of_lt hlt)
          have hmin2 : min K_r (m' + 1) = m' + 1 := Nat.min_eq_right hlt
          simp only [hlt, ↓reduceIte, hmin1, hmin2, pow_succ']
        · have hge : K_r ≤ m' := Nat.le_of_not_lt hlt
          have hmin1 : min K_r m' = K_r := Nat.min_eq_left hge
          have hmin2 : min K_r (m' + 1) = K_r := Nat.min_eq_left (Nat.le_succ_of_le hge)
          simp only [hlt, ↓reduceIte, hmin1, hmin2, one_mul]
  intro x y hy
  rw [hpref T (le_refl T) x y hy, Nat.min_eq_left hKT]

/-! ## 3. Structured Verification Wire States (`mkVerState`) and Single-Round Semantics -/

/-- Structured computational-basis state on `verTotalWires M q w L R T` between verification
rounds (with all temporary scratch registers and `activePf` registers clean `false`). -/
def mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L)
    (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    QubitBasis (verTotalWires M q w L R T) :=
  fun z =>
    if hsel : z.val < selTotalWires M q w L R T then
      if z.val < offNAOut M q L R then
        selFinalBits M q w L R T d ⟨z.val, hsel⟩
      else if z.val = offNAOut M q L R then
        out_bit
      else if z.val = offCtrlConsts M q L R then
        c_one
      else if hlt_sd : z.val < offSelDummy M q L R then
        false
      else if hsd : z.val < offDedup M q w L R then
        let m := z.val - offSelDummy M q L R
        have hm : m < R * dummyTrialWidth q w L := by unfold offDedup at hsd; omega
        have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
        d ⟨m / dummyTrialWidth q w L, (Nat.div_lt_iff_lt_mul hdw).mpr hm⟩
          ⟨m % dummyTrialWidth q w L, Nat.mod_lt _ hdw⟩
      else if hlt_ed : z.val < offEstDummy M q w L R then
        false
      else if hed : z.val < offRoundSim M q w L R T then
        let m := z.val - offEstDummy M q w L R
        have hm : m < (R * T) * dummyTrialWidth q w L := by unfold offRoundSim at hed; omega
        have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
        let rj := m / dummyTrialWidth q w L
        have hrj : rj < R * T := (Nat.div_lt_iff_lt_mul hdw).mpr hm
        have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrj
        e ⟨rj / T, (Nat.div_lt_iff_lt_mul hT).mpr hrj⟩
          ⟨rj % T, Nat.mod_lt _ hT⟩
          ⟨m % dummyTrialWidth q w L, Nat.mod_lt _ hdw⟩
      else if hrs : z.val < offVerifyScr M q w L R T then
        let m := z.val - offRoundSim M q w L R T
        have hm : m < R * roundSimWidth q w L := by unfold offVerifyScr at hrs; omega
        have hrw : 0 < roundSimWidth q w L := by unfold roundSimWidth; omega
        let r : Fin R := ⟨m / roundSimWidth q w L, (Nat.div_lt_iff_lt_mul hrw).mpr hm⟩
        let sub := m % roundSimWidth q w L
        if hact : sub < simActiveWidth q w L then
          encodeSimActiveWires ((bh r).1, ((bh r).2, zeroQubits q)) ⟨sub, hact⟩
        else
          fl r
      else
        false
    else
      u_pf ⟨z.val - selTotalWires M q w L R T, by
        have := z.isLt; unfold verTotalWires at this; omega⟩

section MkVerStateAccessors

variable {M q w L R T : ℕ}
  (d : Fin R → QubitBasis (dummyTrialWidth q w L))
  (c_one out_bit : Bool)
  (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
  (bh : Fin R → SimHistReg q w L)
  (fl : Fin R → Bool)
  (u_pf : QubitBasis (compiledQueryCount M q R))

@[simp]
lemma mkVerState_naQuery (a : Fin (compiledQueryCount M q R)) (bit : Fin L) :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selNAQueryWire M q w L R T a bit)) =
      selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit) := by
  have hsel : (vWire M q w L R T (selNAQueryWire M q w L R T a bit)).val < selTotalWires M q w L R T :=
    (selNAQueryWire M q w L R T a bit).isLt
  have hlt : (vWire M q w L R T (selNAQueryWire M q w L R T a bit)).val < offNAOut M q L R := by
    change 0 + (a.val * L + bit.val) < compiledQueryCount M q R * L
    have := pairIdx_lt a.isLt bit.isLt; omega
  dsimp only [mkVerState]
  simp only [hsel, hlt, ↓reduceDIte, ↓reduceIte]
  rfl

@[simp]
lemma mkVerState_naOut :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selNAOutWire M q w L R T)) =
      out_bit := by
  have hv : (vWire M q w L R T (selNAOutWire M q w L R T)).val = offNAOut M q L R := by
    simp [vWire, selNAOutWire]
  have hsel : offNAOut M q L R < selTotalWires M q w L R T := by
    rw [← hv]; exact (selNAOutWire M q w L R T).isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offNAOut M q L R < offNAOut M q L R) := Nat.lt_irrefl _
  simp only [hv, hsel, h1, ↓reduceDIte, ↓reduceIte]

@[simp]
lemma mkVerState_one :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selOneWire M q w L R T)) =
      c_one := by
  have hv : (vWire M q w L R T (selOneWire M q w L R T)).val = offCtrlConsts M q L R := by
    simp [vWire, selOneWire]
  have hsel : offCtrlConsts M q L R < selTotalWires M q w L R T := by
    rw [← hv]; exact (selOneWire M q w L R T).isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offCtrlConsts M q L R < offNAOut M q L R) := by unfold offCtrlConsts; omega
  have h2 : offCtrlConsts M q L R ≠ offNAOut M q L R := by unfold offCtrlConsts; omega
  simp only [hv, hsel, h1, h2, ↓reduceDIte, ↓reduceIte]

@[simp]
lemma mkVerState_ctrlScratch :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selCtrlScratchWire M q w L R T)) =
      false := by
  have hv : (vWire M q w L R T (selCtrlScratchWire M q w L R T)).val =
      offCtrlConsts M q L R + 1 := by simp [vWire, selCtrlScratchWire]
  have hsel : offCtrlConsts M q L R + 1 < selTotalWires M q w L R T := by
    rw [← hv]; exact (selCtrlScratchWire M q w L R T).isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offCtrlConsts M q L R + 1 < offNAOut M q L R) := by unfold offCtrlConsts; omega
  have h2 : offCtrlConsts M q L R + 1 ≠ offNAOut M q L R := by unfold offCtrlConsts; omega
  have h3 : offCtrlConsts M q L R + 1 ≠ offCtrlConsts M q L R := by omega
  have h4 : offCtrlConsts M q L R + 1 < offSelDummy M q L R := by unfold offSelDummy; omega
  simp only [hv, hsel, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]

@[simp]
lemma mkVerState_dummyBlock (r : Fin R) (u : Fin (dummyTrialWidth q w L)) :
    mkVerState d c_one out_bit e bh fl u_pf
        (vWire M q w L R T (selDummyBlockWire M q w L R T r u)) = d r u := by
  have hv : (vWire M q w L R T (selDummyBlockWire M q w L R T r u)).val =
      offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) := rfl
  have hsel : offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) < selTotalWires M q w L R T :=
    (selDummyBlockWire M q w L R T r u).isLt
  have hpair := pairIdx_lt r.isLt u.isLt
  have hdw : 0 < dummyTrialWidth q w L := Nat.zero_lt_of_lt u.isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) < offNAOut M q L R) := by
    unfold offSelDummy offCtrlConsts; omega
  have h2 : offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) ≠ offNAOut M q L R := by
    unfold offSelDummy offCtrlConsts; omega
  have h3 : offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) ≠ offCtrlConsts M q L R := by
    unfold offSelDummy; omega
  have h4 : ¬ (offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) < offSelDummy M q L R) := by
    omega
  have h5 : offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) < offDedup M q w L R := by
    unfold offDedup; omega
  simp only [hv, hsel, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte]
  have hsub : offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) - offSelDummy M q L R =
      r.val * dummyTrialWidth q w L + u.val := Nat.add_sub_cancel_left _ _
  have hdiv : (r.val * dummyTrialWidth q w L + u.val) / dummyTrialWidth q w L = r.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_div hdw, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : (r.val * dummyTrialWidth q w L + u.val) % dummyTrialWidth q w L = u.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hr_eq : (⟨(offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) -
      offSelDummy M q L R) / dummyTrialWidth q w L,
      (Nat.div_lt_iff_lt_mul hdw).mpr (by rw [hsub]; exact hpair)⟩ : Fin R) = r :=
    Fin.ext (by dsimp; rw [hsub, hdiv])
  have hu_eq : (⟨(offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val) -
      offSelDummy M q L R) % dummyTrialWidth q w L,
      Nat.mod_lt _ hdw⟩ : Fin (dummyTrialWidth q w L)) = u :=
    Fin.ext (by dsimp; rw [hsub, hmod])
  rw [hr_eq, hu_eq]

@[simp]
lemma mkVerState_estDummyBlock (r : Fin R) (j : Fin T) (u : Fin (dummyTrialWidth q w L)) :
    mkVerState d c_one out_bit e bh fl u_pf
        (vWire M q w L R T (selEstDummyBlockWire M q w L R T r j u)) = e r j u := by
  let rj_val := r.val * T + j.val
  have hrj : rj_val < R * T := pairIdx_lt r.isLt j.isLt
  have hpair := pairIdx_lt hrj u.isLt
  have hv : (vWire M q w L R T (selEstDummyBlockWire M q w L R T r j u)).val =
      offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) := rfl
  have hsel : offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < selTotalWires M q w L R T :=
    (selEstDummyBlockWire M q w L R T r j u).isLt
  have hdw : 0 < dummyTrialWidth q w L := Nat.zero_lt_of_lt u.isLt
  have hT : 0 < T := Nat.zero_lt_of_lt j.isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < offNAOut M q L R) := by
    unfold offEstDummy offDedup offSelDummy offCtrlConsts; omega
  have h2 : offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) ≠ offNAOut M q L R := by
    unfold offEstDummy offDedup offSelDummy offCtrlConsts; omega
  have h3 : offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) ≠ offCtrlConsts M q L R := by
    unfold offEstDummy offDedup offSelDummy; omega
  have h4 : ¬ (offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < offSelDummy M q L R) := by
    unfold offEstDummy offDedup; omega
  have h5 : ¬ (offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < offDedup M q w L R) := by
    unfold offEstDummy; omega
  have h6 : ¬ (offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < offEstDummy M q w L R) := by
    omega
  have h7 : offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) < offRoundSim M q w L R T := by
    unfold offRoundSim; omega
  simp only [hv, hsel, h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, ↓reduceIte]
  have hsub : offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) - offEstDummy M q w L R =
      rj_val * dummyTrialWidth q w L + u.val := Nat.add_sub_cancel_left _ _
  have hdiv1 : (rj_val * dummyTrialWidth q w L + u.val) / dummyTrialWidth q w L = rj_val := by
    rw [Nat.mul_comm rj_val, Nat.mul_add_div hdw, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod1 : (rj_val * dummyTrialWidth q w L + u.val) % dummyTrialWidth q w L = u.val := by
    rw [Nat.mul_comm rj_val, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hdiv2 : rj_val / T = r.val := by
    dsimp [rj_val]; rw [Nat.mul_comm r.val, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod2 : rj_val % T = j.val := by
    dsimp [rj_val]; rw [Nat.mul_comm r.val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hr_eq : (⟨((offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) -
      offEstDummy M q w L R) / dummyTrialWidth q w L) / T,
      (Nat.div_lt_iff_lt_mul hT).mpr (by rw [hsub, hdiv1]; exact hrj)⟩ : Fin R) = r :=
    Fin.ext (by dsimp; rw [hsub, hdiv1, hdiv2])
  have hj_eq : (⟨((offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) -
      offEstDummy M q w L R) / dummyTrialWidth q w L) % T,
      Nat.mod_lt _ hT⟩ : Fin T) = j :=
    Fin.ext (by dsimp; rw [hsub, hdiv1, hmod2])
  have hu_eq : (⟨(offEstDummy M q w L R + (rj_val * dummyTrialWidth q w L + u.val) -
      offEstDummy M q w L R) % dummyTrialWidth q w L,
      Nat.mod_lt _ hdw⟩ : Fin (dummyTrialWidth q w L)) = u :=
    Fin.ext (by dsimp; rw [hsub, hmod1])
  rw [hr_eq, hj_eq, hu_eq]

lemma mkVerState_roundSimBlock (r : Fin R) (u : Fin (roundSimWidth q w L)) :
    mkVerState d c_one out_bit e bh fl u_pf
        (vWire M q w L R T (selRoundSimBlockWire M q w L R T r u)) =
      if hact : u.val < simActiveWidth q w L then
        encodeSimActiveWires ((bh r).1, ((bh r).2, zeroQubits q)) ⟨u.val, hact⟩
      else
        fl r := by
  have hv : (vWire M q w L R T (selRoundSimBlockWire M q w L R T r u)).val =
      offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) := rfl
  have hsel : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < selTotalWires M q w L R T :=
    (selRoundSimBlockWire M q w L R T r u).isLt
  have hpair := pairIdx_lt r.isLt u.isLt
  have hrw : 0 < roundSimWidth q w L := Nat.zero_lt_of_lt u.isLt
  dsimp only [mkVerState]
  have h1 : ¬ (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offNAOut M q L R) := by
    unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts; omega
  have h2 : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) ≠ offNAOut M q L R := by
    unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts; omega
  have h3 : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) ≠ offCtrlConsts M q L R := by
    unfold offRoundSim offEstDummy offDedup offSelDummy; omega
  have h4 : ¬ (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offSelDummy M q L R) := by
    unfold offRoundSim offEstDummy offDedup; omega
  have h5 : ¬ (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offDedup M q w L R) := by
    unfold offRoundSim offEstDummy; omega
  have h6 : ¬ (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offEstDummy M q w L R) := by
    unfold offRoundSim; omega
  have h7 : ¬ (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offRoundSim M q w L R T) := by
    omega
  have h8 : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) < offVerifyScr M q w L R T := by
    unfold offVerifyScr; omega
  simp only [hv, hsel, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceDIte, ↓reduceIte]
  have hsub : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) - offRoundSim M q w L R T =
      r.val * roundSimWidth q w L + u.val := Nat.add_sub_cancel_left _ _
  have hdiv : (r.val * roundSimWidth q w L + u.val) / roundSimWidth q w L = r.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_div hrw, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
  have hmod : (r.val * roundSimWidth q w L + u.val) % roundSimWidth q w L = u.val := by
    rw [Nat.mul_comm r.val, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
  have hr_eq : (⟨(offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) -
      offRoundSim M q w L R T) / roundSimWidth q w L,
      (Nat.div_lt_iff_lt_mul hrw).mpr (by rw [hsub]; exact hpair)⟩ : Fin R) = r :=
    Fin.ext (by dsimp; rw [hsub, hdiv])
  by_cases hact : u.val < simActiveWidth q w L
  · have hact' : (offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) -
        offRoundSim M q w L R T) % roundSimWidth q w L < simActiveWidth q w L := by
      rw [hsub, hmod]; exact hact
    simp only [hact, hact', ↓reduceDIte, hr_eq]
    congr 1; exact Fin.ext (by dsimp; rw [hsub, hmod])
  · have hact' : ¬ ((offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) -
        offRoundSim M q w L R T) % roundSimWidth q w L < simActiveWidth q w L) := by
      rw [hsub, hmod]; exact hact
    simp only [hact, hact', ↓reduceDIte, hr_eq]

@[simp]
lemma mkVerState_roundActive (r : Fin R) (u : Fin (simActiveWidth q w L)) :
    mkVerState d c_one out_bit e bh fl u_pf (embRoundActive M q w L R T r u) =
      encodeSimActiveWires ((bh r).1, ((bh r).2, zeroQubits q)) u := by
  change mkVerState d c_one out_bit e bh fl u_pf
    (vWire M q w L R T (selRoundSimBlockWire M q w L R T r ⟨u.val, _⟩)) = _
  rw [mkVerState_roundSimBlock]
  simp [u.isLt]

@[simp]
lemma mkVerState_activePf (r : Fin R) (s : Fin q) :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selActivePfWire M q w L R T r s)) =
      false := by
  let uk : Fin (simActiveWidth q w L) := ⟨(L + 1 + w) + q * L + s.val, by
    unfold simActiveWidth; omega⟩
  have hw : vWire M q w L R T (selActivePfWire M q w L R T r s) =
      embRoundActive M q w L R T r uk := rfl
  rw [hw, mkVerState_roundActive]
  have hdec : decodeSimActiveWires (encodeSimActiveWires ((bh r).1, ((bh r).2, zeroQubits q))) =
      ((bh r).1, ((bh r).2, zeroQubits q)) :=
    (simActiveWiresEquiv q w L).left_inv ((bh r).1, ((bh r).2, zeroQubits q))
  exact congrFun (congrArg (fun z => z.2.2) hdec) s

@[simp]
lemma mkVerState_roundFlag (r : Fin R) :
    mkVerState d c_one out_bit e bh fl u_pf (vWire M q w L R T (selRoundFlagWire M q w L R T r)) =
      fl r := by
  rw [mkVerState_roundSimBlock]
  have hnot : ¬ ((L + 1 + w) + q * L + q < simActiveWidth q w L) := by
    unfold simActiveWidth; omega
  simp only [hnot, ↓reduceDIte]

lemma mkVerState_dedupScr {z : Fin (verTotalWires M q w L R T)}
    (h1 : offDedup M q w L R ≤ z.val) (h2 : z.val < offEstDummy M q w L R) :
    mkVerState d c_one out_bit e bh fl u_pf z = false := by
  have hbound := offOutMatchAcc_end M q w L R T
  have hsel : z.val < selTotalWires M q w L R T := by
    unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP
      offEstHit offVerifyScr offRoundSim at hbound; omega
  dsimp only [mkVerState]
  have hn1 : ¬ (z.val < offNAOut M q L R) := by unfold offDedup offSelDummy offCtrlConsts at h1; omega
  have hn2 : z.val ≠ offNAOut M q L R := by unfold offDedup offSelDummy offCtrlConsts at h1; omega
  have hn3 : z.val ≠ offCtrlConsts M q L R := by unfold offDedup offSelDummy at h1; omega
  have hn4 : ¬ (z.val < offSelDummy M q L R) := by unfold offDedup at h1; omega
  have hn5 : ¬ (z.val < offDedup M q w L R) := by omega
  simp [hsel, hn1, hn2, hn3, hn4, hn5, h2]

lemma mkVerState_verifyScr {z : Fin (verTotalWires M q w L R T)}
    (h1 : offVerifyScr M q w L R T ≤ z.val) (h2 : z.val < selTotalWires M q w L R T) :
    mkVerState d c_one out_bit e bh fl u_pf z = false := by
  dsimp only [mkVerState]
  have hn1 : ¬ (z.val < offNAOut M q L R) := by
    unfold offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts at h1; omega
  have hn2 : z.val ≠ offNAOut M q L R := by
    unfold offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts at h1; omega
  have hn3 : z.val ≠ offCtrlConsts M q L R := by
    unfold offVerifyScr offRoundSim offEstDummy offDedup offSelDummy at h1; omega
  have hn4 : ¬ (z.val < offSelDummy M q L R) := by
    unfold offVerifyScr offRoundSim offEstDummy offDedup at h1; omega
  have hn5 : ¬ (z.val < offDedup M q w L R) := by
    unfold offVerifyScr offRoundSim offEstDummy at h1; omega
  have hn6 : ¬ (z.val < offEstDummy M q w L R) := by
    unfold offVerifyScr offRoundSim at h1; omega
  have hn7 : ¬ (z.val < offRoundSim M q w L R T) := by
    unfold offVerifyScr at h1; omega
  have hn8 : ¬ (z.val < offVerifyScr M q w L R T) := by omega
  simp [h2, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8]

@[simp]
lemma mkVerState_proof (a : Fin (compiledQueryCount M q R)) :
    mkVerState d c_one out_bit e bh fl u_pf (verProofWire M q w L R T a) = u_pf a := by
  dsimp only [mkVerState]
  have hnot : ¬ ((verProofWire M q w L R T a).val < selTotalWires M q w L R T) := by
    change ¬ (selTotalWires M q w L R T + a.val < selTotalWires M q w L R T); omega
  simp only [hnot, ↓reduceDIte]
  congr 1; exact Fin.ext (Nat.add_sub_cancel_left _ _)

end MkVerStateAccessors

/-- Extract `e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L)` from a `verTotalWires` state. -/
def verExtractEst (M q w L R T : ℕ) (x : QubitBasis (verTotalWires M q w L R T)) :
    Fin R → Fin T → QubitBasis (dummyTrialWidth q w L) :=
  fun r j u => x (vWire M q w L R T (selEstDummyBlockWire M q w L R T r j u))

/-- Extract `bh : Fin R → SimHistReg q w L` from a `verTotalWires` state. -/
def verExtractSimHist (M q w L R T : ℕ) (x : QubitBasis (verTotalWires M q w L R T)) :
    Fin R → SimHistReg q w L :=
  fun r => ((simLocEquivActive q w L).symm (fun u => x (embRoundActive M q w L R T r u))).1

/-- Extract `fl : Fin R → Bool` from a `verTotalWires` state. -/
def verExtractFlag (M q w L R T : ℕ) (x : QubitBasis (verTotalWires M q w L R T)) :
    Fin R → Bool :=
  fun r => x (vWire M q w L R T (selRoundFlagWire M q w L R T r))

/-- Extract `u_pf : QubitBasis (compiledQueryCount M q R)` from a `verTotalWires` state. -/
def verExtractProof (M q w L R T : ℕ) (x : QubitBasis (verTotalWires M q w L R T)) :
    QubitBasis (compiledQueryCount M q R) :=
  fun a => x (verProofWire M q w L R T a)

@[simp]
lemma verExtractEst_mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    verExtractEst M q w L R T (mkVerState d c_one out_bit e bh fl u_pf) = e := by
  funext r j u; simp [verExtractEst]

@[simp]
lemma verExtractSimHist_mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    verExtractSimHist M q w L R T (mkVerState d c_one out_bit e bh fl u_pf) = bh := by
  funext r
  unfold verExtractSimHist
  have hact : (fun u => mkVerState d c_one out_bit e bh fl u_pf (embRoundActive M q w L R T r u)) =
      simLocEquivActive q w L (bh r, zeroQubits q) := by
    funext u; rw [mkVerState_roundActive]; rfl
  rw [hact, (simLocEquivActive q w L).symm_apply_apply]

@[simp]
lemma verExtractFlag_mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    verExtractFlag M q w L R T (mkVerState d c_one out_bit e bh fl u_pf) = fl := by
  funext r; simp [verExtractFlag]

@[simp]
lemma verExtractProof_mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    verExtractProof M q w L R T (mkVerState d c_one out_bit e bh fl u_pf) = u_pf := by
  funext a; simp [verExtractProof]

/-- Inner quantum core of `roundSimCircuit M q w L R T r` (sandwiched between `sched ++ route`
and `(sched ++ route).reverse`). -/
def roundCoreCircuit (M q w L R T : ℕ) (r : Fin R) :
    TemplateCircuit q L w (verTotalWires M q w L R T) :=
  let oneW := vWire M q w L R T (selOneWire M q w L R T)
  have hone : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ oneW :=
    fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega)).symm
  let cU_one := ctrlPathSimCircuit M q w L R T r oneW hone
  ((List.finRange T).flatMap fun k => ctrlJordanStepCircuit M q w L R T r k) ++
    cU_one ++
    recordRoundFlagCircuit M q w L R T r ++
    invertTemplateCircuit cU_one

lemma roundSimCircuit_eq_sandwich (M q w L R T : ℕ) (r : Fin R) :
    roundSimCircuit M q w L R T r =
      (estScheduleComputeCircuit M q w L R T r ++ routeSwapCircuit M q w L R T r) ++
      roundCoreCircuit M q w L R T r ++
      (estScheduleComputeCircuit M q w L R T r ++ routeSwapCircuit M q w L R T r).reverse := by
  unfold roundSimCircuit roundCoreCircuit
  simp only [List.reverse_append, List.append_assoc]

lemma evalTemplateCircuit_roundCoreCircuit {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R) (S : Fin q ↪ Fin M)
    (K_r : ℕ) (hKT : K_r ≤ T)
    (z_out z_in : QubitBasis (verTotalWires M q w L R T))
    (hgood : GoodCoreState M q w L R T r S K_r z_in)
    (hflag_in : z_in (vWire M q w L R T (selRoundFlagWire M q w L R T r)) = false)
    (u_q : QubitBasis q)
    (hact_in : (simLocEquivActive q w L).symm
      ((splitWiresEquiv (embRoundActive M q w L R T r)).symm z_in).1 = (initSimHist q w L, u_q)) :
    evalTemplateCircuit V (roundCoreCircuit M q w L R T r) z_out z_in =
      if ∀ zw : Fin (verTotalWires M q w L R T),
          (∀ u : Fin (simActiveWidth q w L), embRoundActive M q w L R T r u ≠ zw) →
          zw ≠ vWire M q w L R T (selRoundFlagWire M q w L R T r) → z_out zw = z_in zw then
        locRoundBranchOp V S K_r
          (z_out (vWire M q w L R T (selRoundFlagWire M q w L R T r)))
          ((simLocEquivActive q w L).symm
            ((splitWiresEquiv (embRoundActive M q w L R T r)).symm z_out).1)
          u_q
      else 0 := by
  unfold roundCoreCircuit
  dsimp only
  let oneW := vWire M q w L R T (selOneWire M q w L R T)
  have hone : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ oneW :=
    fun _ => vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
      unfold offRoundSim offEstDummy offDedup offSelDummy; omega)).symm
  let cU_one := ctrlPathSimCircuit M q w L R T r oneW hone
  let J_steps := (List.finRange T).flatMap fun k => ctrlJordanStepCircuit M q w L R T r k
  let recFlag := recordRoundFlagCircuit M q w L R T r
  let flagW := vWire M q w L R T (selRoundFlagWire M q w L R T r)
  let embAct := embRoundActive M q w L R T r
  have hflag_not_act : ∀ u : Fin (simActiveWidth q w L), embAct u ≠ flagW := by
    intro u heq
    have hv : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + u.val) =
        offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + q)) :=
      congrArg Fin.val heq
    have := u.isLt; unfold simActiveWidth at this; omega
  have hpre : ∀ x y, GoodCoreState M q w L R T r S K_r y →
      evalTemplateCircuit V (J_steps ++ cU_one) x y =
        liftActiveOp M q w L R T r (locPathSimU V * (locJordanStep V S) ^ K_r) x y := by
    intro x y hy
    rw [evalTemplateCircuit_append]
    exact mul_eq_liftActiveOp_on_good r S K_r _ _ _ _
      (evalTemplateCircuit_allJordanSteps_on_good V r S K_r hKT)
      (fun x' y' hy' =>
        (evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp V r oneW hone x' y').2 hy'.1 |>.1)
      x y hy
  have hassoc : J_steps ++ cU_one ++ recFlag ++ invertTemplateCircuit cU_one =
      ((J_steps ++ cU_one) ++ recFlag) ++ invertTemplateCircuit cU_one := by
    simp [List.append_assoc]
  rw [hassoc, evalTemplateCircuit_append, evalTemplateCircuit_append, Matrix.mul_apply]
  have hrec_cl : IsClassicalCircuit recFlag := isClassicalCircuit_recordRoundFlagCircuit M q w L R T r
  let eRec : QubitBasis (verTotalWires M q w L R T) ≃ QubitBasis (verTotalWires M q w L R T) :=
    { toFun := runClassicalCircuit recFlag
      invFun := runClassicalCircuit recFlag.reverse
      left_inv := runClassicalCircuit_reverse recFlag
      right_inv := fun zw => by
        have := runClassicalCircuit_reverse recFlag.reverse zw
        simpa using this }
  rw [← Equiv.sum_comp eRec]
  have hterm : ∀ w' : QubitBasis (verTotalWires M q w L R T),
      (evalTemplateCircuit V recFlag * evalTemplateCircuit V (J_steps ++ cU_one)) (eRec w') z_in =
        liftActiveOp M q w L R T r (locPathSimU V * (locJordanStep V S) ^ K_r) w' z_in := by
    intro w'
    rw [evalTemplateCircuit_mul_classical_left V hrec_cl]
    change evalTemplateCircuit V (J_steps ++ cU_one) (eRec.symm (eRec w')) z_in = _
    rw [eRec.symm_apply_apply]
    exact hpre w' z_in hgood
  simp_rw [hterm]
  let v_in := ((splitWiresEquiv embAct).symm z_in).2
  have hzin_eq : z_in = mergeWires embAct (simLocEquivActive q w L (initSimHist q w L, u_q)) v_in := by
    have h1 : (splitWiresEquiv embAct).symm z_in =
        (simLocEquivActive q w L (initSimHist q w L, u_q), v_in) := by
      apply Prod.ext
      · rw [← hact_in, (simLocEquivActive q w L).apply_symm_apply]
      · rfl
    have h2 := (splitWiresEquiv embAct).apply_symm_apply z_in
    rw [h1] at h2
    exact h2.symm
  rw [← Equiv.sum_comp (splitWiresEquiv embAct), Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext u_m
    rw [Finset.sum_eq_single v_in
      (fun v_m _ hvne => by
        rcases (simLocEquivActive q w L).surjective u_m with ⟨p_m, rfl⟩
        have hsw : splitWiresEquiv embAct (simLocEquivActive q w L p_m, v_m) =
          mergeWires embAct (simLocEquivActive q w L p_m) v_m := rfl
        rw [hsw, hzin_eq, liftActiveOp_apply_merge]
        simp [hvne])
      (by simp)]
  rw [← Equiv.sum_comp (simLocEquivActive q w L)]
  let predOf (p_m : SimLocBasis q w L) : Bool :=
    decide (p_m.1.2 = encodePathBits L S ∧ p_m.1.1.2.1 = false)
  have heRec_val : ∀ p_m : SimLocBasis q w L,
      let w' := mergeWires embAct (simLocEquivActive q w L p_m) v_in
      eRec w' = mergeWires embAct (simLocEquivActive q w L p_m)
        (fun j : ComplWires embAct => if j.1 = flagW then predOf p_m else v_in j) ∧
      (eRec w') oneW = true := by
    intro p_m w'
    have hnz : liftActiveOp M q w L R T r (Matrix.of fun _ _ => (1 : ℂ)) w' z_in ≠ 0 := by
      dsimp [w']; rw [hzin_eq, liftActiveOp_apply_merge]; simp
    have hw'_good := goodCoreState_of_liftActiveOp_ne_zero r S K_r _ hnz hgood
    have hw'_flag : w' flagW = false := by
      dsimp [w']
      rw [mergeWires_compl embAct _ v_in ⟨flagW, hflag_not_act⟩]
      exact hflag_in
    have hrec_eq : eRec w' = updateWire w' flagW (predOf p_m) := by
      change runClassicalCircuit recFlag w' = _
      rw [runClassicalCircuit_recordRoundFlagCircuit,
        runClassicalCircuit_rejPredicateComputeCircuit M q w L R T r w'
          hw'_good.2.2.2.1 hw'_good.2.2.2.2.1]
      dsimp only [flagW] at hw'_flag ⊢
      simp only [updateWire, ↓reduceIte, hw'_good.2.2.2.2.2.1, hw'_flag, Bool.xor_false]
      congr 1
      dsimp only [predOf]
      apply decide_eq_decide.mpr
      rcases p_m with ⟨⟨ws_m, P_m⟩, apf_m⟩
      have hhist : ∀ (s : Fin q) (bit : Fin L),
          w' (vWire M q w L R T (selSimHistWire M q w L R T r s bit)) = P_m s bit := by
        intro s bit
        let uk : Fin (simActiveWidth q w L) := ⟨(L + 1 + w) + (s.val * L + bit.val), by
          have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
        have hw : vWire M q w L R T (selSimHistWire M q w L R T r s bit) = embAct uk := rfl
        dsimp [w']; rw [hw, mergeWires_wires]
        have hdec : decodeSimActiveWires (encodeSimActiveWires (ws_m, (P_m, apf_m))) =
            (ws_m, (P_m, apf_m)) := (simActiveWiresEquiv q w L).left_inv _
        exact congrFun (congrFun (congrArg (fun z => z.2.1) hdec) s) bit
      have hout : w' (vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩)) = ws_m.2.1 := by
        let uk : Fin (simActiveWidth q w L) := ⟨L, by unfold simActiveWidth; omega⟩
        have hw : vWire M q w L R T (selSimWSWire M q w L R T r ⟨L, by omega⟩) = embAct uk := rfl
        dsimp [w']; rw [hw, mergeWires_wires]
        have hdec : decodeSimActiveWires (encodeSimActiveWires (ws_m, (P_m, apf_m))) =
            (ws_m, (P_m, apf_m)) := (simActiveWiresEquiv q w L).left_inv _
        exact congrArg (fun z => z.1.2.1) hdec
      simp_rw [hhist, hw'_good.2.1, hout]
      exact ⟨fun ⟨h1, h2⟩ => ⟨funext fun s => funext fun bit => h1 s bit, h2⟩,
             fun ⟨h1, h2⟩ => ⟨fun s bit => congrFun (congrFun h1 s) bit, h2⟩⟩
    have hmerge_upd : updateWire w' flagW (predOf p_m) =
        mergeWires embAct (simLocEquivActive q w L p_m)
          (fun j : ComplWires embAct => if j.1 = flagW then predOf p_m else v_in j) := by
      funext z
      by_cases hzf : z = flagW
      · subst z
        simp only [updateWire, ↓reduceIte]
        rw [mergeWires_compl embAct _ _ ⟨flagW, hflag_not_act⟩]
        simp
      · simp only [updateWire, hzf, ↓reduceIte]
        by_cases hza : ∃ u : Fin (simActiveWidth q w L), embAct u = z
        · rcases hza with ⟨u, rfl⟩
          dsimp [w']; rw [mergeWires_wires, mergeWires_wires]
        · have hz_not : ∀ u : Fin (simActiveWidth q w L), embAct u ≠ z :=
            fun u hu => hza ⟨u, hu⟩
          dsimp [w']
          rw [mergeWires_compl embAct _ _ ⟨z, hz_not⟩, mergeWires_compl embAct _ _ ⟨z, hz_not⟩]
          simp [hzf]
    refine ⟨hrec_eq.trans hmerge_upd, ?_⟩
    rw [hrec_eq]
    have hone_ne : oneW ≠ flagW :=
      vWire_ne M q w L R T (mkBlockWire_ne_of_le (by
        unfold offRoundSim offEstDummy offDedup offSelDummy; omega))
    simp only [updateWire, hone_ne, ↓reduceIte]
    exact hw'_good.1
  let p_out := (simLocEquivActive q w L).symm ((splitWiresEquiv embAct).symm z_out).1
  let v_out := ((splitWiresEquiv embAct).symm z_out).2
  have hzout_eq : z_out = mergeWires embAct (simLocEquivActive q w L p_out) v_out := by
    have h1 : (splitWiresEquiv embAct).symm z_out =
        (simLocEquivActive q w L p_out, v_out) := by
      apply Prod.ext
      · rw [(simLocEquivActive q w L).apply_symm_apply]
      · rfl
    have h2 := (splitWiresEquiv embAct).apply_symm_apply z_out
    rw [h1] at h2
    exact h2.symm
  by_cases hout_cond : ∀ zw : Fin (verTotalWires M q w L R T),
      (∀ u : Fin (simActiveWidth q w L), embAct u ≠ zw) → zw ≠ flagW → z_out zw = z_in zw
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hout_cond)]
    let flag_out := z_out flagW
    have hsum_eq : ∀ p_m : SimLocBasis q w L,
        evalTemplateCircuit V (invertTemplateCircuit cU_one) z_out
          (eRec (splitWiresEquiv embAct (simLocEquivActive q w L p_m, v_in))) *
        liftActiveOp M q w L R T r (locPathSimU V * (locJordanStep V S) ^ K_r)
          (splitWiresEquiv embAct (simLocEquivActive q w L p_m, v_in)) z_in =
        (locPathSimU V)ᴴ p_out p_m *
          ((if flag_out = predOf p_m then (1 : ℂ) else 0) *
            (locPathSimU V * (locJordanStep V S) ^ K_r) p_m (initSimHist q w L, u_q)) := by
      intro p_m
      have hsw : splitWiresEquiv embAct (simLocEquivActive q w L p_m, v_in) =
        mergeWires embAct (simLocEquivActive q w L p_m) v_in := rfl
      rw [hsw]
      have her := heRec_val p_m
      rw [(evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp V r oneW hone z_out _).2 her.2 |>.2]
      rw [her.1]
      conv_lhs =>
        rw [hzout_eq, hzin_eq, liftActiveOp_apply_merge, liftActiveOp_apply_merge]
      simp only [↓reduceIte]
      have hv_iff :
          (v_out = fun j : ComplWires embAct => if j.1 = flagW then predOf p_m else v_in j) ↔
          flag_out = predOf p_m := by
        constructor
        · intro hv
          have hf := congrFun hv ⟨flagW, hflag_not_act⟩
          change z_out flagW = (if flagW = flagW then predOf p_m else z_in flagW) at hf
          simpa [flag_out] using hf
        · intro hf
          funext ⟨zw, hzw⟩
          change z_out zw = if zw = flagW then predOf p_m else z_in zw
          by_cases hwf : zw = flagW
          · subst zw; simp only [↓reduceIte]; exact hf
          · simp only [hwf, ↓reduceIte]
            exact hout_cond zw hzw hwf
      by_cases hf : flag_out = predOf p_m
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hv_iff.mpr hf)),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hf), one_mul]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hf (hv_iff.mp hn)),
            ite_eq_right_iff.mpr fun hn => False.elim (hf hn), zero_mul, mul_zero]
    rw [Finset.sum_congr rfl fun p_m _ => hsum_eq p_m]
    unfold locRoundBranchOp
    let E : Matrix (SimLocBasis q w L) (SimLocBasis q w L) ℂ :=
      if flag_out then locProjRej w L S else (1 - locProjRej w L S)
    have hE_diag : E = Matrix.diagonal (fun p_m => if flag_out = predOf p_m then (1 : ℂ) else 0) := by
      ext p₁ p₂
      by_cases hp : p₁ = p₂
      · subst hp
        dsimp [E, locProjRej, predOf]
        cases flag_out <;>
          by_cases hpr : p₁.1.2 = encodePathBits L S ∧ p₁.1.1.2.1 = false <;>
          simp [hpr]
      · dsimp [E, locProjRej]
        cases flag_out <;> simp [Matrix.diagonal_apply_ne _ hp, Matrix.one_apply_ne hp]
    change (∑ p_m : SimLocBasis q w L,
        (locPathSimU V)ᴴ p_out p_m *
          ((if flag_out = predOf p_m then (1 : ℂ) else 0) *
            (locPathSimU V * (locJordanStep V S) ^ K_r) p_m (initSimHist q w L, u_q))) =
      ((locPathSimU V)ᴴ * E * locPathSimU V * (locJordanStep V S) ^ K_r * locInitEmbed q w L)
        p_out u_q
    have hrhs_embed :
        ((locPathSimU V)ᴴ * E * locPathSimU V * (locJordanStep V S) ^ K_r * locInitEmbed q w L)
          p_out u_q =
        (((locPathSimU V)ᴴ * (E * (locPathSimU V * (locJordanStep V S) ^ K_r))))
          p_out (initSimHist q w L, u_q) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (initSimHist q w L)
        (fun bh' _ hbh' => Finset.sum_eq_zero fun u' _ => by
          simp [locInitEmbed, workspaceInitEmbed, hbh'])
        (by simp)]
      rw [Finset.sum_eq_single u_q
        (fun u' _ hu' => by simp [locInitEmbed, workspaceInitEmbed, hu'])
        (by simp)]
      simp [locInitEmbed, workspaceInitEmbed, Matrix.mul_assoc]
    rw [hrhs_embed, hE_diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p_m _ => ?_
    rw [Matrix.diagonal_mul]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hout_cond hn)]
    refine Finset.sum_eq_zero fun p_m _ => ?_
    have hsw : splitWiresEquiv embAct (simLocEquivActive q w L p_m, v_in) =
      mergeWires embAct (simLocEquivActive q w L p_m) v_in := rfl
    rw [hsw]
    have her := heRec_val p_m
    rw [(evalTemplateCircuit_ctrlPathSim_eq_liftActiveOp V r oneW hone z_out _).2 her.2 |>.2]
    rw [her.1, hzout_eq, liftActiveOp_apply_merge]
    have hv_ne : v_out ≠ (fun j : ComplWires embAct => if j.1 = flagW then predOf p_m else v_in j) := by
      intro hv
      apply hout_cond
      intro zw hzw hwf
      have hc := congrFun hv ⟨zw, hzw⟩
      change z_out zw = (if zw = flagW then predOf p_m else z_in zw) at hc
      simpa [hwf] using hc
    simp [hv_ne]

/-- `q'`-qubit Kraus operator acting along round `r`'s query slot map `slot : Fin q ↪ Fin q'`. -/
def slotKrausOp {q' M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (S : Fin q ↪ Fin M) (slot : Fin q ↪ Fin q') (K : ℕ)
    (bh : SimHistReg q w L) (flag : Bool) :
    Matrix (QubitBasis q') (QubitBasis q') ℂ :=
  Matrix.of fun u_out u_in =>
    let sx := (splitWiresEquiv slot).symm u_out
    let sy := (splitWiresEquiv slot).symm u_in
    if sx.2 = sy.2 then
      locRoundBranchOp V S K flag (bh, sx.1) sy.1
    else 0

/-- Threshold Grover step count for round `r` given selection path `S` and `T` estimation trials. -/
def roundEstGroverSteps {M q w L : ℕ} (T : ℕ) (S : Fin q ↪ Fin M)
    (e_r : Fin T → QubitBasis (dummyTrialWidth q w L)) : ℕ :=
  integerGroverSteps q T
    ((Finset.univ.filter fun j : Fin T =>
      (decodeDummyWires (e_r j)).1 = encodePathBits L S).card)

private lemma runClassical_sched_route_mkVerState {M q w L R T : ℕ}
    (hML : M ≤ 2 ^ L) (r : Fin R)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r' : Fin R, ValidDummyOutcome M (d r'))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    let y := mkVerState d true false e bh fl u_pf
    let C_cl := estScheduleComputeCircuit M q w L R T r ++ routeSwapCircuit M q w L R T r
    let z := runClassicalCircuit C_cl y
    let S_r := pathOfValidDummy (d r) (hd r)
    let slot_r := selRoundSlotOf T hML d hd r
    let K_r := roundEstGroverSteps T S_r (e r)
    GoodCoreState M q w L R T r S_r K_r z ∧
    z (vWire M q w L R T (selRoundFlagWire M q w L R T r)) = fl r ∧
    (simLocEquivActive q w L).symm
      ((splitWiresEquiv (embRoundActive M q w L R T r)).symm z).1 =
        (bh r, fun s => u_pf (slot_r s)) ∧
    (∀ s : Fin q, z (verProofWire M q w L R T (slot_r s)) = false) ∧
    (∀ a : Fin (compiledQueryCount M q R),
      (∀ s : Fin q, a ≠ slot_r s) → z (verProofWire M q w L R T a) = u_pf a) ∧
    (∀ (bh₀ : Fin R → SimHistReg q w L) (fl₀ : Fin R → Bool)
       (u₀ : QubitBasis (compiledQueryCount M q R)),
      (∀ r' : Fin R, r' ≠ r → bh r' = bh₀ r' ∧ fl r' = fl₀ r') →
      ∀ zw : Fin (verTotalWires M q w L R T),
        zw.val < selTotalWires M q w L R T →
        (∀ u : Fin (simActiveWidth q w L), embRoundActive M q w L R T r u ≠ zw) →
        zw ≠ vWire M q w L R T (selRoundFlagWire M q w L R T r) →
        z zw = runClassicalCircuit C_cl (mkVerState d true false e bh₀ fl₀ u₀) zw) := by
  intro y C_cl z S_r slot_r K_r
  have hb_end := offOutMatchAcc_end M q w L R T
  have hsched_zero : ∀ w' : Fin (verTotalWires M q w L R T),
      offEstHit M q w L R T ≤ w'.val → w'.val < offRejRes M q w L R T → y w' = false := by
    intro w' h1 h2
    exact mkVerState_verifyScr d true false e bh fl u_pf
      (by unfold offEstHit at h1; omega)
      (by unfold offOutMatchAcc offRouteMatch offInMatchAcc at hb_end; omega)
  let y₁ := runClassicalCircuit (estScheduleComputeCircuit M q w L R T r) y
  have hy₁_props := runClassicalCircuit_estScheduleComputeCircuit M q w L R T r y hsched_zero
  dsimp only at hy₁_props
  have hy₁_not_sched : ∀ w' : Fin (verTotalWires M q w L R T),
      (w'.val < offEstHit M q w L R T ∨ offEqScrQL M q w L R T ≤ w'.val) → y₁ w' = y w' :=
    fun w' hw' => hy₁_props.1 w' (by unfold isEstSchedWire; omega)
  have hN_eq :
      (Finset.univ.filter fun j : Fin T =>
        ∀ (s : Fin q) (bit : Fin L),
          y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
            y (vWire M q w L R T (selPathWire M q w L R T r s bit))).card =
      (Finset.univ.filter fun j : Fin T =>
        (decodeDummyWires (e r j)).1 = encodePathBits L S_r).card := by
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hest : ∀ (s : Fin q) (bit : Fin L),
        y (vWire M q w L R T (selEstPathWire M q w L R T r j s bit)) =
          (decodeDummyWires (e r j)).1 s bit :=
      fun s bit => mkVerState_estDummyBlock d true false e bh fl u_pf r j _
    have hselp : ∀ (s : Fin q) (bit : Fin L),
        y (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
          encodePathBits L S_r s bit := by
      intro s bit
      dsimp only [S_r]
      rw [encodePathBits_pathOfValidDummy (d r) (hd r)]
      exact mkVerState_dummyBlock d true false e bh fl u_pf r _
    simp_rw [hest, hselp]
    exact ⟨fun h => funext fun s => funext fun bit => h s bit,
           fun h s bit => congrFun (congrFun h s) bit⟩
  have hroute_match : ∀ (s : Fin q) (a : Fin (compiledQueryCount M q R)),
      (∀ bit : Fin L,
        y₁ (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
          y₁ (vWire M q w L R T (selNAQueryWire M q w L R T a bit))) ↔
      a = slot_r s := by
    intro s a
    have hp1 : ∀ bit : Fin L,
        y₁ (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
          selFinalBits M q w L R T d (selPathWire M q w L R T r s bit) := by
      intro bit
      rw [hy₁_not_sched _ (Or.inl (by
        simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
        have hsub : s.val * L + bit.val < dummyTrialWidth q w L := by
          have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega
        have := pairIdx_lt r.isLt hsub
        unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))]
      dsimp [y]
      rw [mkVerState_dummyBlock, (selFinalBits_props T rfl hML d hd).1 r _]
    have hp2 : ∀ bit : Fin L,
        y₁ (vWire M q w L R T (selNAQueryWire M q w L R T a bit)) =
          selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit) := by
      intro bit
      rw [hy₁_not_sched _ (Or.inl (by
        simp only [vWire, liftSelWire_val, selNAQueryWire, mkBlockWire_val]
        have := pairIdx_lt a.isLt bit.isLt
        unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts
          offNAOut; omega))]
      exact mkVerState_naQuery d true false e bh fl u_pf a bit
    simp_rw [hp1, hp2]
    exact selRoundSlotOf_match_iff T hML d hd r s a
  have hy₁_eqScrL : ∀ s : Fin (2 * L + 1), y₁ (verEqScrLEmb M q w L R T s) = false := by
    intro s
    have hpref := offPrefScrC_end M q w L R
    rw [hy₁_not_sched _ (Or.inl (by
      change offEqScrL M q w L R + s.val < offEstHit M q w L R T
      unfold offPrefScrC at hpref
      unfold offEstHit offVerifyScr offRoundSim; omega))]
    exact mkVerState_dedupScr d true false e bh fl u_pf
      (by change offDedup M q w L R ≤ offEqScrL M q w L R + s.val
          unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand; omega)
      (by change offEqScrL M q w L R + s.val < offEstDummy M q w L R
          unfold offPrefScrC at hpref; omega)
  have hy₁_routeMatch : y₁ (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false := by
    rw [hy₁_not_sched _ (Or.inr (by
      simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
      unfold offRouteMatch offInMatchAcc offRejRes; omega))]
    exact mkVerState_verifyScr d true false e bh fl u_pf
      (by simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
          unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
          omega)
      (by simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
          unfold offOutMatchAcc at hb_end; omega)
  have hz_eq_route : z = runClassicalCircuit (routeSwapCircuit M q w L R T r) y₁ :=
    runClassicalCircuit_append _ _ y
  have hz_route := runClassicalCircuit_routeSwapCircuit M q w L R T r slot_r y₁
    hroute_match hy₁_eqScrL hy₁_routeMatch
  dsimp only at hz_route
  rw [← hz_eq_route] at hz_route
  have hz_unchanged : ∀ w' : Fin (verTotalWires M q w L R T),
      (∀ s : Fin q, w' ≠ vWire M q w L R T (selActivePfWire M q w L R T r s)) →
      w'.val < selTotalWires M q w L R T →
      z w' = y₁ w' := by
    intro w' hw1 hw2
    exact hz_route.2.2 w' hw1 fun s heq => by
      rw [heq] at hw2
      change selTotalWires M q w L R T + (slot_r s).val < selTotalWires M q w L R T at hw2
      omega
  have hnot_apf_of_lt : ∀ {w' : Fin (verTotalWires M q w L R T)},
      (w'.val < offRoundSim M q w L R T ∨ offVerifyScr M q w L R T ≤ w'.val) →
      ∀ s : Fin q, w' ≠ vWire M q w L R T (selActivePfWire M q w L R T r s) := by
    intro w' hw' s heq
    rw [heq] at hw'
    simp only [vWire, liftSelWire_val, selActivePfWire, selRoundSimBlockWire, mkBlockWire_val] at hw'
    have hsub : (L + 1 + w) + q * L + s.val < roundSimWidth q w L := by unfold roundSimWidth; omega
    have := pairIdx_lt r.isLt hsub
    unfold offVerifyScr at hw'; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `GoodCoreState`
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz_unchanged _ (hnot_apf_of_lt (Or.inl (by
        simp only [vWire, liftSelWire_val, selOneWire, mkBlockWire_val]
        unfold offRoundSim offEstDummy offDedup offSelDummy; omega))) (selOneWire _ _ _ _ _ _).isLt,
        hy₁_not_sched _ (Or.inl (by
        simp only [vWire, liftSelWire_val, selOneWire, mkBlockWire_val]
        unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy; omega))]
      exact mkVerState_one d true false e bh fl u_pf
    · intro s bit
      rw [hz_unchanged _ (hnot_apf_of_lt (Or.inl (by
        simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
        have hsub : s.val * L + bit.val < dummyTrialWidth q w L := by
          have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega
        have := pairIdx_lt r.isLt hsub
        unfold offRoundSim offEstDummy offDedup; omega))) (selPathWire _ _ _ _ _ _ r s bit).isLt,
        hy₁_not_sched _ (Or.inl (by
        simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
        have hsub : s.val * L + bit.val < dummyTrialWidth q w L := by
          have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega
        have := pairIdx_lt r.isLt hsub
        unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))]
      dsimp only [y, S_r]
      rw [mkVerState_dummyBlock, encodePathBits_pathOfValidDummy (d r) (hd r)]
      rfl
    · intro k
      rw [hz_unchanged _ (hnot_apf_of_lt (Or.inr (by
        simp only [vWire, liftSelWire_val, selRunStepWire, mkBlockWire_val]
        unfold offRunStep offEstDP offEstHit; omega))) (selRunStepWire _ _ _ _ _ _ k).isLt]
      dsimp only [y₁, K_r, roundEstGroverSteps]
      rw [hy₁_props.2 k, hN_eq]; rfl
    · intro s
      rw [hz_unchanged _ (hnot_apf_of_lt (Or.inr (by
        change offVerifyScr M q w L R T ≤ offEqScrQL M q w L R T + s.val
        unfold offEqScrQL offRunStep offEstDP offEstHit; omega))) (selEqScrQLWire M q w L R T s).isLt,
        hy₁_not_sched _ (Or.inr (by
        change offEqScrQL M q w L R T ≤ offEqScrQL M q w L R T + s.val; omega))]
      exact mkVerState_verifyScr d true false e bh fl u_pf
        (by change offVerifyScr M q w L R T ≤ offEqScrQL M q w L R T + s.val
            unfold offEqScrQL offRunStep offEstDP offEstHit; omega)
        (selEqScrQLWire M q w L R T s).isLt
    · rw [hz_unchanged _ (hnot_apf_of_lt (Or.inr (by
        simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
        unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
        omega))) (selRouteMatchWire _ _ _ _ _ _).isLt]
      exact hy₁_routeMatch
    · rw [hz_unchanged _ (hnot_apf_of_lt (Or.inr (by
        simp only [vWire, liftSelWire_val, selRejResWire, mkBlockWire_val]
        unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)))
        (selRejResWire _ _ _ _ _ _).isLt,
        hy₁_not_sched _ (Or.inr (by
        simp only [vWire, liftSelWire_val, selRejResWire, mkBlockWire_val]
        unfold offRejRes; omega))]
      exact mkVerState_verifyScr d true false e bh fl u_pf
        (by simp only [vWire, liftSelWire_val, selRejResWire, mkBlockWire_val]
            unfold offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)
        (selRejResWire _ _ _ _ _ _).isLt
    · intro s
      rw [hz_unchanged _ (hnot_apf_of_lt (Or.inr (by
        change offVerifyScr M q w L R T ≤ offInMatchAcc M q w L R T + s.val
        unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)))
        (selInMatchAccWire M q w L R T s).isLt,
        hy₁_not_sched _ (Or.inr (by
        change offEqScrQL M q w L R T ≤ offInMatchAcc M q w L R T + s.val
        unfold offInMatchAcc offRejRes; omega))]
      exact mkVerState_verifyScr d true false e bh fl u_pf
        (by change offVerifyScr M q w L R T ≤ offInMatchAcc M q w L R T + s.val
            unfold offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit; omega)
        (selInMatchAccWire M q w L R T s).isLt
  · -- 2. `z (selRoundFlagWire r) = fl r`
    rw [hz_unchanged _ (fun s heq => by
      have hv : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + q)) =
          offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + s.val)) :=
        congrArg Fin.val heq
      have := s.isLt; omega) (selRoundFlagWire _ _ _ _ _ _ r).isLt,
      hy₁_not_sched _ (Or.inl (by
      simp only [vWire, liftSelWire_val, selRoundFlagWire, selRoundSimBlockWire, mkBlockWire_val]
      have hsub : (L + 1 + w) + q * L + q < roundSimWidth q w L := by unfold roundSimWidth; omega
      have := pairIdx_lt r.isLt hsub
      unfold offEstHit offVerifyScr; omega))]
    exact mkVerState_roundFlag d true false e bh fl u_pf r
  · -- 3. Active block of `z` is `(bh r, fun s => u_pf (slot_r s))`
    apply (simLocEquivActive q w L).injective
    rw [(simLocEquivActive q w L).apply_symm_apply]
    funext uk
    change z (embRoundActive M q w L R T r uk) =
      encodeSimActiveWires ((bh r).1, ((bh r).2, fun s => u_pf (slot_r s))) uk
    by_cases h1 : uk.val < (L + 1 + w) + q * L
    · rw [hz_unchanged _ (fun s heq => by
        have hv : offRoundSim M q w L R T + (r.val * roundSimWidth q w L + uk.val) =
            offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + s.val)) :=
          congrArg Fin.val heq
        omega) (selRoundSimBlockWire M q w L R T r ⟨uk.val, by have := uk.isLt; unfold roundSimWidth simActiveWidth at *; omega⟩).isLt,
        hy₁_not_sched _ (Or.inl (by
        change offRoundSim M q w L R T + (r.val * roundSimWidth q w L + uk.val) < offEstHit M q w L R T
        have hsub : uk.val < roundSimWidth q w L := by
          have := uk.isLt; unfold roundSimWidth simActiveWidth at *; omega
        have := pairIdx_lt r.isLt hsub
        unfold offEstHit offVerifyScr; omega))]
      dsimp [y]
      rw [mkVerState_roundActive]
      dsimp [encodeSimActiveWires]
      by_cases hws : uk.val < L + 1 + w <;> simp [hws, h1]
    · let s : Fin q := ⟨uk.val - ((L + 1 + w) + q * L), by
        have := uk.isLt; unfold simActiveWidth at this; omega⟩
      have huk_apf : embRoundActive M q w L R T r uk =
          vWire M q w L R T (selActivePfWire M q w L R T r s) := by
        apply Fin.ext
        change offRoundSim M q w L R T + (r.val * roundSimWidth q w L + uk.val) =
          offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + s.val))
        dsimp [s]; omega
      rw [huk_apf, hz_route.1 s,
        hy₁_not_sched _ (Or.inr (by
          change offEqScrQL M q w L R T ≤ selTotalWires M q w L R T + (slot_r s).val
          unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes at hb_end; omega))]
      dsimp [y]
      rw [mkVerState_proof]
      dsimp [encodeSimActiveWires]
      have hn1 : ¬ (uk.val < L + 1 + w) := by omega
      simp only [hn1, h1, ↓reduceDIte]
      rfl
  · -- 4. `z (verProofWire (slot_r s)) = false`
    intro s
    rw [hz_route.2.1 s,
      hy₁_not_sched _ (Or.inl (by
        simp only [vWire, liftSelWire_val, selActivePfWire, selRoundSimBlockWire, mkBlockWire_val]
        have hsub : (L + 1 + w) + q * L + s.val < roundSimWidth q w L := by
          unfold roundSimWidth; omega
        have := pairIdx_lt r.isLt hsub
        unfold offEstHit offVerifyScr; omega))]
    exact mkVerState_activePf d true false e bh fl u_pf r s
  · -- 5. `z (verProofWire a) = u_pf a` for `a ∉ Set.range slot_r`
    intro a ha
    rw [hz_route.2.2 _ (fun s => (vWire_ne_verProof M q w L R T _ a).symm)
      (fun s heq => ha s (by
        have hv := congrArg Fin.val heq
        dsimp [verProofWire] at hv; exact Fin.ext (by omega))),
      hy₁_not_sched _ (Or.inr (by
        change offEqScrQL M q w L R T ≤ selTotalWires M q w L R T + a.val
        unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes at hb_end; omega))]
    exact mkVerState_proof d true false e bh fl u_pf a
  · -- 6. Agreement on `< selTotalWires` outside round `r` block when `bh, fl` agree on `r' ≠ r`
    intro bh₀ fl₀ u₀ hother zw hzw_sel hzw_act hzw_flag
    let y₀ := mkVerState d true false e bh₀ fl₀ u₀
    let y₁₀ := runClassicalCircuit (estScheduleComputeCircuit M q w L R T r) y₀
    have hy₀_sched_zero : ∀ w' : Fin (verTotalWires M q w L R T),
        offEstHit M q w L R T ≤ w'.val → w'.val < offRejRes M q w L R T → y₀ w' = false := by
      intro w' h1 h2
      exact mkVerState_verifyScr d true false e bh₀ fl₀ u₀
        (by unfold offEstHit at h1; omega)
        (by unfold offOutMatchAcc offRouteMatch offInMatchAcc at hb_end; omega)
    have hy₁₀_props := runClassicalCircuit_estScheduleComputeCircuit M q w L R T r y₀ hy₀_sched_zero
    dsimp only at hy₁₀_props
    have hy₁₀_not_sched : ∀ w' : Fin (verTotalWires M q w L R T),
        (w'.val < offEstHit M q w L R T ∨ offEqScrQL M q w L R T ≤ w'.val) → y₁₀ w' = y₀ w' :=
      fun w' hw' => hy₁₀_props.1 w' (by unfold isEstSchedWire; omega)
    have hroute_match₀ : ∀ (s : Fin q) (a : Fin (compiledQueryCount M q R)),
        (∀ bit : Fin L,
          y₁₀ (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
            y₁₀ (vWire M q w L R T (selNAQueryWire M q w L R T a bit))) ↔
        a = slot_r s := by
      intro s a
      have hp1 : ∀ bit : Fin L,
          y₁₀ (vWire M q w L R T (selPathWire M q w L R T r s bit)) =
            selFinalBits M q w L R T d (selPathWire M q w L R T r s bit) := by
        intro bit
        rw [hy₁₀_not_sched _ (Or.inl (by
          simp only [vWire, liftSelWire_val, selPathWire, selDummyBlockWire, mkBlockWire_val]
          have hsub : s.val * L + bit.val < dummyTrialWidth q w L := by
            have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega
          have := pairIdx_lt r.isLt hsub
          unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup; omega))]
        dsimp [y₀]
        rw [mkVerState_dummyBlock, (selFinalBits_props T rfl hML d hd).1 r _]
      have hp2 : ∀ bit : Fin L,
          y₁₀ (vWire M q w L R T (selNAQueryWire M q w L R T a bit)) =
            selFinalBits M q w L R T d (selNAQueryWire M q w L R T a bit) := by
        intro bit
        rw [hy₁₀_not_sched _ (Or.inl (by
          simp only [vWire, liftSelWire_val, selNAQueryWire, mkBlockWire_val]
          have := pairIdx_lt a.isLt bit.isLt
          unfold offEstHit offVerifyScr offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts
            offNAOut; omega))]
        exact mkVerState_naQuery d true false e bh₀ fl₀ u₀ a bit
      simp_rw [hp1, hp2]
      exact selRoundSlotOf_match_iff T hML d hd r s a
    have hy₁₀_eqScrL : ∀ s : Fin (2 * L + 1), y₁₀ (verEqScrLEmb M q w L R T s) = false := by
      intro s
      have hpref := offPrefScrC_end M q w L R
      rw [hy₁₀_not_sched _ (Or.inl (by
        change offEqScrL M q w L R + s.val < offEstHit M q w L R T
        unfold offPrefScrC at hpref
        unfold offEstHit offVerifyScr offRoundSim; omega))]
      exact mkVerState_dedupScr d true false e bh₀ fl₀ u₀
        (by change offDedup M q w L R ≤ offEqScrL M q w L R + s.val
            unfold offEqScrL offWriteMatch offDedupDP offIsUnique offDupPair offCand; omega)
        (by change offEqScrL M q w L R + s.val < offEstDummy M q w L R
            unfold offPrefScrC at hpref; omega)
    have hy₁₀_routeMatch : y₁₀ (vWire M q w L R T (selRouteMatchWire M q w L R T)) = false := by
      rw [hy₁₀_not_sched _ (Or.inr (by
        simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
        unfold offRouteMatch offInMatchAcc offRejRes; omega))]
      exact mkVerState_verifyScr d true false e bh₀ fl₀ u₀
        (by simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
            unfold offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep offEstDP offEstHit
            omega)
        (by simp only [vWire, liftSelWire_val, selRouteMatchWire, mkBlockWire_val]
            unfold offOutMatchAcc at hb_end; omega)
    have hz₀_route := runClassicalCircuit_routeSwapCircuit M q w L R T r slot_r y₁₀
      hroute_match₀ hy₁₀_eqScrL hy₁₀_routeMatch
    dsimp only at hz₀_route
    have hzw_not_apf : ∀ s : Fin q, zw ≠ vWire M q w L R T (selActivePfWire M q w L R T r s) := by
      intro s heq
      let uk : Fin (simActiveWidth q w L) := ⟨(L + 1 + w) + q * L + s.val, by
        unfold simActiveWidth; omega⟩
      exact hzw_act uk heq.symm
    have hzw_not_pf : ∀ s : Fin q, zw ≠ verProofWire M q w L R T (slot_r s) := by
      intro s heq
      rw [heq] at hzw_sel
      change selTotalWires M q w L R T + (slot_r s).val < selTotalWires M q w L R T at hzw_sel
      omega
    rw [hz_unchanged zw hzw_not_apf hzw_sel, runClassicalCircuit_append,
      hz₀_route.2.2 zw hzw_not_apf hzw_not_pf]
    -- Show `y₁ zw = y₁₀ zw` via `runClassicalCircuit_agree_of_disjoint`!
    let D_set (w' : Fin (verTotalWires M q w L R T)) : Prop :=
      (offRoundSim M q w L R T ≤ w'.val ∧ w'.val < offVerifyScr M q w L R T) ∨
      selTotalWires M q w L R T ≤ w'.val
    have hD_agree : ∀ w' : Fin (verTotalWires M q w L R T), ¬ D_set w' → y w' = y₀ w' := by
      intro w' hw'
      have hsel' : w'.val < selTotalWires M q w L R T := by
        dsimp [D_set] at hw'; omega
      have hnot_rs : ¬ (offRoundSim M q w L R T ≤ w'.val ∧ w'.val < offVerifyScr M q w L R T) := by
        dsimp [D_set] at hw'; tauto
      dsimp [y, y₀, mkVerState]
      simp only [hsel', ↓reduceDIte]
      by_cases c1 : w'.val < offNAOut M q L R
      · simp [c1]
      · by_cases c2 : w'.val = offNAOut M q L R
        · simp [c2]
        · by_cases c3 : w'.val = offCtrlConsts M q L R
          · simp [c3]
          · by_cases c4 : w'.val < offSelDummy M q L R
            · simp [c1, c2, c3, c4]
            · by_cases c5 : w'.val < offDedup M q w L R
              · simp [c1, c2, c3, c4, c5]
              · by_cases c6 : w'.val < offEstDummy M q w L R
                · simp [c1, c2, c3, c4, c5, c6]
                · by_cases c7 : w'.val < offRoundSim M q w L R T
                  · simp [c1, c2, c3, c4, c5, c6, c7]
                  · have c8 : ¬ (w'.val < offVerifyScr M q w L R T) := fun hlt =>
                      hnot_rs ⟨Nat.le_of_not_lt c7, hlt⟩
                    simp [c1, c2, c3, c4, c5, c6, c7, c8]
    have hdisj_sched := runClassicalCircuit_agree_of_disjoint
      (estScheduleComputeCircuit M q w L R T r) D_set
      (fun w' hw' => stepDisjointWire_estScheduleCompute_of_roundSim_or_proof M q w L R T r w' hw')
      hD_agree
    dsimp only [y₁, y₁₀]
    by_cases hzw_D : D_set zw
    · rw [hdisj_sched.2 zw hzw_D,
          (runClassicalCircuit_agree_of_disjoint _ D_set
            (fun w' hw' => stepDisjointWire_estScheduleCompute_of_roundSim_or_proof M q w L R T r w' hw')
            (fun w' hw' => (hD_agree w' hw').symm)).2 zw hzw_D]
      -- Here `zw` is in `[offRoundSim, offVerifyScr)` (since `zw.val < selTotalWires`),
      -- AND `zw` is NOT in round `r`'s block (`hzw_act` and `hzw_flag`)!
      rcases hzw_D with ⟨hrs1, hrs2⟩ | hge
      · dsimp [y, y₀, mkVerState]
        have hn1 : ¬ (zw.val < offNAOut M q L R) := by
          unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts at hrs1; omega
        have hn2 : zw.val ≠ offNAOut M q L R := by
          unfold offRoundSim offEstDummy offDedup offSelDummy offCtrlConsts at hrs1; omega
        have hn3 : zw.val ≠ offCtrlConsts M q L R := by
          unfold offRoundSim offEstDummy offDedup offSelDummy at hrs1; omega
        have hn4 : ¬ (zw.val < offSelDummy M q L R) := by
          unfold offRoundSim offEstDummy offDedup at hrs1; omega
        have hn5 : ¬ (zw.val < offDedup M q w L R) := by
          unfold offRoundSim offEstDummy at hrs1; omega
        have hn6 : ¬ (zw.val < offEstDummy M q w L R) := by
          unfold offRoundSim at hrs1; omega
        have hn7 : ¬ (zw.val < offRoundSim M q w L R T) := by omega
        simp only [hzw_sel, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hrs2, ↓reduceDIte, ↓reduceIte]
        have hrw_pos : 0 < roundSimWidth q w L := by unfold roundSimWidth; omega
        let m := zw.val - offRoundSim M q w L R T
        have hm : m < R * roundSimWidth q w L := by unfold offVerifyScr at hrs2; omega
        let r' : Fin R := ⟨m / roundSimWidth q w L, (Nat.div_lt_iff_lt_mul hrw_pos).mpr hm⟩
        let sub := m % roundSimWidth q w L
        have hsub_lt : sub < roundSimWidth q w L := Nat.mod_lt m hrw_pos
        have hr'_ne : r' ≠ r := by
          intro hreq
          have hzw_val : zw.val = offRoundSim M q w L R T + (r.val * roundSimWidth q w L + sub) := by
            have hdm := Nat.div_add_mod' m (roundSimWidth q w L)
            have hr'v : m / roundSimWidth q w L = r.val := congrArg Fin.val hreq
            rw [hr'v] at hdm
            dsimp [m, sub] at *; omega
          by_cases hact_sub : sub < simActiveWidth q w L
          · exact hzw_act ⟨sub, hact_sub⟩ (Fin.ext (by
              change offRoundSim M q w L R T + (r.val * roundSimWidth q w L + sub) = zw.val
              exact hzw_val.symm))
          · have hsub_eq : sub = (L + 1 + w) + q * L + q := by
              unfold roundSimWidth at hsub_lt; unfold simActiveWidth at hact_sub; omega
            exact hzw_flag (Fin.ext (by
              change zw.val = offRoundSim M q w L R T + (r.val * roundSimWidth q w L + ((L + 1 + w) + q * L + q))
              rw [hzw_val, hsub_eq]))
        have hbhfl := hother r' hr'_ne
        change (if hact : sub < simActiveWidth q w L then
            encodeSimActiveWires ((bh r').1, ((bh r').2, zeroQubits q)) ⟨sub, hact⟩ else fl r') =
          (if hact : sub < simActiveWidth q w L then
            encodeSimActiveWires ((bh₀ r').1, ((bh₀ r').2, zeroQubits q)) ⟨sub, hact⟩ else fl₀ r')
        rw [hbhfl.1, hbhfl.2]
      · omega
    · exact hdisj_sched.1 zw hzw_D

/-- Single-round verification semantics on `mkVerState`: updates `(bh r, fl r)` and applies
`slotKrausOp` along `selRoundSlotOf T V.hML d hd r` while restoring all scratch and `activePf`
registers to `false`. -/
theorem evalTemplateCircuit_roundSimCircuit {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (r : Fin R)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r' : Fin R, ValidDummyOutcome M (d r'))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (hbh_r : bh r = initSimHist q w L) (hfl_r : fl r = false)
    (u_in : QubitBasis (compiledQueryCount M q R))
    (x : QubitBasis (verTotalWires M q w L R T)) :
    let bh_x := verExtractSimHist M q w L R T x r
    let fl_x := verExtractFlag M q w L R T x r
    let u_x := verExtractProof M q w L R T x
    let S_r := pathOfValidDummy (d r) (hd r)
    let slot_r := selRoundSlotOf T V.hML d hd r
    let K_r := roundEstGroverSteps T S_r (e r)
    evalTemplateCircuit V (roundSimCircuit M q w L R T r)
      x (mkVerState d true false e bh fl u_in) =
    if x = mkVerState d true false e (Function.update bh r bh_x) (Function.update fl r fl_x) u_x then
      slotKrausOp V S_r slot_r K_r bh_x fl_x u_x u_in
    else 0 := by
  intro bh_x fl_x u_x S_r slot_r K_r
  let C_cl := estScheduleComputeCircuit M q w L R T r ++ routeSwapCircuit M q w L R T r
  have hC_cl : IsClassicalCircuit C_cl :=
    isClassicalCircuit_append
      (isClassicalCircuit_estScheduleComputeCircuit M q w L R T r)
      (isClassicalCircuit_routeSwapCircuit M q w L R T r)
  rw [roundSimCircuit_eq_sandwich, evalTemplateCircuit_append, evalTemplateCircuit_append,
    evalTemplateCircuit_mul_classical_left V (isClassicalCircuit_reverse hC_cl),
    List.reverse_reverse, evalTemplateCircuit_mul_classical_right V _ hC_cl]
  let y_in := mkVerState d true false e bh fl u_in
  have hz_in_props := runClassical_sched_route_mkVerState V.hML r d hd e bh fl u_in
  dsimp only at hz_in_props
  have hKT : K_r ≤ T := integerGroverSteps_le_T q T _
  have hact_in : (simLocEquivActive q w L).symm
      ((splitWiresEquiv (embRoundActive M q w L R T r)).symm (runClassicalCircuit C_cl y_in)).1 =
      (initSimHist q w L, fun s => u_in (slot_r s)) := by
    rw [hz_in_props.2.2.1, hbh_r]
  have hflag_in : (runClassicalCircuit C_cl y_in) (vWire M q w L R T (selRoundFlagWire M q w L R T r)) =
      false := by
    rw [hz_in_props.2.1, hfl_r]
  rw [evalTemplateCircuit_roundCoreCircuit V r S_r K_r hKT
    (runClassicalCircuit C_cl x) (runClassicalCircuit C_cl y_in)
    hz_in_props.1 hflag_in (fun s => u_in (slot_r s)) hact_in]
  let embAct := embRoundActive M q w L R T r
  let flagW := vWire M q w L R T (selRoundFlagWire M q w L R T r)
  by_cases hx_eq : x = mkVerState d true false e
      (Function.update bh r bh_x) (Function.update fl r fl_x) u_x
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx_eq)]
    let bh' := Function.update bh r bh_x
    let fl' := Function.update fl r fl_x
    have hz_x_props := runClassical_sched_route_mkVerState V.hML r d hd e bh' fl' u_x
    dsimp only at hz_x_props
    rw [hx_eq]
    have hother : ∀ r' : Fin R, r' ≠ r → bh' r' = bh r' ∧ fl' r' = fl r' :=
      fun r' hr' => ⟨Function.update_of_ne hr' bh_x bh, Function.update_of_ne hr' fl_x fl⟩
    have hout_iff :
        (∀ zw : Fin (verTotalWires M q w L R T),
          (∀ u : Fin (simActiveWidth q w L), embAct u ≠ zw) → zw ≠ flagW →
          runClassicalCircuit C_cl (mkVerState d true false e bh' fl' u_x) zw =
            runClassicalCircuit C_cl y_in zw) ↔
        ((splitWiresEquiv slot_r).symm u_x).2 = ((splitWiresEquiv slot_r).symm u_in).2 := by
      constructor
      · intro hall
        funext ⟨a, ha⟩
        have ha' : ∀ s : Fin q, a ≠ slot_r s := fun s hs => ha s hs.symm
        have hw_act : ∀ u : Fin (simActiveWidth q w L),
            embAct u ≠ verProofWire M q w L R T a :=
          fun _ => vWire_ne_verProof M q w L R T _ a
        have hw_flag : verProofWire M q w L R T a ≠ flagW :=
          (vWire_ne_verProof M q w L R T _ a).symm
        have heq := hall (verProofWire M q w L R T a) hw_act hw_flag
        rw [hz_x_props.2.2.2.2.1 a ha', hz_in_props.2.2.2.2.1 a ha'] at heq
        exact heq
      · intro hcompl zw hzw_act hzw_flag
        by_cases hsel : zw.val < selTotalWires M q w L R T
        · exact hz_x_props.2.2.2.2.2 bh fl u_in hother zw hsel hzw_act hzw_flag
        · let a : Fin (compiledQueryCount M q R) := ⟨zw.val - selTotalWires M q w L R T, by
            have := zw.isLt; unfold verTotalWires at this; omega⟩
          have hzw_pf : zw = verProofWire M q w L R T a :=
            Fin.ext (by change zw.val = selTotalWires M q w L R T + a.val; dsimp [a]; omega)
          rw [hzw_pf]
          by_cases has : ∃ s : Fin q, a = slot_r s
          · rcases has with ⟨s, ha_eq⟩
            rw [ha_eq, hz_x_props.2.2.2.1 s, hz_in_props.2.2.2.1 s]
          · have ha' : ∀ s : Fin q, a ≠ slot_r s := fun s hs => has ⟨s, hs⟩
            rw [hz_x_props.2.2.2.2.1 a ha', hz_in_props.2.2.2.2.1 a ha']
            exact congrFun hcompl ⟨a, fun s hs => ha' s hs.symm⟩
    unfold slotKrausOp
    rw [Matrix.of_apply]
    dsimp only
    by_cases hcompl : ((splitWiresEquiv slot_r).symm u_x).2 = ((splitWiresEquiv slot_r).symm u_in).2
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hout_iff.mpr hcompl)),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
      rw [hz_x_props.2.1, hz_x_props.2.2.1]
      simp [bh', fl']
      rfl
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcompl (hout_iff.mp hn)),
          ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn)]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hx_eq hn)]
    refine ite_eq_right_iff.mpr fun hout_cond => False.elim (hx_eq ?_)
    let z_x := runClassicalCircuit C_cl x
    let p_z := (simLocEquivActive q w L).symm ((splitWiresEquiv embAct).symm z_x).1
    let fl_z := z_x flagW
    let u_cand := mergeWires slot_r p_z.2 ((splitWiresEquiv slot_r).symm u_in).2
    let bh_cand := Function.update bh r p_z.1
    let fl_cand := Function.update fl r fl_z
    let y_cand := mkVerState d true false e bh_cand fl_cand u_cand
    have hz_cand := runClassical_sched_route_mkVerState V.hML r d hd e bh_cand fl_cand u_cand
    dsimp only at hz_cand
    have hother : ∀ r' : Fin R, r' ≠ r → bh_cand r' = bh r' ∧ fl_cand r' = fl r' :=
      fun r' hr' => ⟨Function.update_of_ne hr' p_z.1 bh, Function.update_of_ne hr' fl_z fl⟩
    have hz_eq_all : runClassicalCircuit C_cl y_cand = z_x := by
      funext zw
      by_cases hact : ∃ u : Fin (simActiveWidth q w L), embAct u = zw
      · rcases hact with ⟨u, rfl⟩
        have h1 : (simLocEquivActive q w L).symm
            ((splitWiresEquiv embAct).symm (runClassicalCircuit C_cl y_cand)).1 = p_z := by
          rw [hz_cand.2.2.1]
          have hbh_r' : bh_cand r = p_z.1 := Function.update_self r p_z.1 bh
          have hu_r' : (fun s => u_cand (slot_r s)) = p_z.2 :=
            funext fun s => mergeWires_wires slot_r p_z.2 _ s
          rw [hbh_r', hu_r']
        have h2 := congrArg (simLocEquivActive q w L) h1
        rw [(simLocEquivActive q w L).apply_symm_apply,
            (simLocEquivActive q w L).apply_symm_apply] at h2
        exact congrFun h2 u
      · have hzw_act : ∀ u : Fin (simActiveWidth q w L), embAct u ≠ zw :=
          fun u hu => hact ⟨u, hu⟩
        by_cases hwf : zw = flagW
        · subst zw
          rw [hz_cand.2.1]
          exact Function.update_self r fl_z fl
        · dsimp only [z_x]
          rw [hout_cond zw hzw_act hwf]
          by_cases hsel : zw.val < selTotalWires M q w L R T
          · exact hz_cand.2.2.2.2.2 bh fl u_in hother zw hsel hzw_act hwf
          · let a : Fin (compiledQueryCount M q R) := ⟨zw.val - selTotalWires M q w L R T, by
              have := zw.isLt; unfold verTotalWires at this; omega⟩
            have hzw_pf : zw = verProofWire M q w L R T a :=
              Fin.ext (by change zw.val = selTotalWires M q w L R T + a.val; dsimp [a]; omega)
            rw [hzw_pf]
            by_cases has : ∃ s : Fin q, a = slot_r s
            · rcases has with ⟨s, ha_eq⟩
              rw [ha_eq, hz_cand.2.2.2.1 s, hz_in_props.2.2.2.1 s]
            · have ha' : ∀ s : Fin q, a ≠ slot_r s := fun s hs => has ⟨s, hs⟩
              rw [hz_cand.2.2.2.2.1 a ha', hz_in_props.2.2.2.2.1 a ha']
              exact mergeWires_compl slot_r p_z.2 _ ⟨a, fun s hs => ha' s hs.symm⟩
    have hx_cand : x = y_cand := runClassicalCircuit_injective C_cl hz_eq_all.symm
    have hbh_x : bh_x = p_z.1 := by
      dsimp [bh_x]; rw [hx_cand]; dsimp [y_cand]
      rw [verExtractSimHist_mkVerState]
      exact Function.update_self r p_z.1 bh
    have hfl_x : fl_x = fl_z := by
      dsimp [fl_x]; rw [hx_cand]; dsimp [y_cand]
      rw [verExtractFlag_mkVerState]
      exact Function.update_self r fl_z fl
    have hu_x : u_x = u_cand := by
      dsimp [u_x]; rw [hx_cand]; dsimp [y_cand]; exact verExtractProof_mkVerState _ _ _ _ _ _ _
    rw [hbh_x, hfl_x, hu_x]
    exact hx_cand

/-! ## 4. Multi-Round Composition and Full `verifyTemplate` Semantics -/

/-- `t`-round sequential product of `q'`-qubit `slotKrausOp` matrices (`t ≤ R`). -/
def multiRoundSlotOp {M q w L R : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool) :
    ∀ (t : ℕ) (_ : t ≤ R),
      Matrix (QubitBasis (compiledQueryCount M q R))
             (QubitBasis (compiledQueryCount M q R)) ℂ
  | 0, _ => 1
  | t + 1, ht =>
      let r : Fin R := ⟨t, ht⟩
      let S_r := pathOfValidDummy (d r) (hd r)
      let slot_r := selRoundSlotOf T hML d hd r
      let K_r := roundEstGroverSteps T S_r (e r)
      slotKrausOp V S_r slot_r K_r (bh r) (fl r) *
        multiRoundSlotOp V T hML d hd e bh fl t (Nat.le_of_lt ht)

private lemma multiRoundSlotOp_congr {M q w L R : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ) (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    {bh₁ bh₂ : Fin R → SimHistReg q w L} {fl₁ fl₂ : Fin R → Bool}
    (t : ℕ) (ht : t ≤ R)
    (hbh : ∀ r : Fin R, r.val < t → bh₁ r = bh₂ r)
    (hfl : ∀ r : Fin R, r.val < t → fl₁ r = fl₂ r) :
    multiRoundSlotOp V T hML d hd e bh₁ fl₁ t ht =
      multiRoundSlotOp V T hML d hd e bh₂ fl₂ t ht := by
  induction t with
  | zero => rfl
  | succ t' ih =>
      simp only [multiRoundSlotOp]
      rw [hbh ⟨t', ht⟩ (Nat.lt_succ_self t'), hfl ⟨t', ht⟩ (Nat.lt_succ_self t'),
        ih (Nat.le_of_lt ht)
          (fun r hr => hbh r (Nat.lt_succ_of_lt hr))
          (fun r hr => hfl r (Nat.lt_succ_of_lt hr))]

lemma evalTemplateCircuit_finPrefixRounds {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (u_in : QubitBasis (compiledQueryCount M q R))
    (t : ℕ) (ht : t ≤ R)
    (x : QubitBasis (verTotalWires M q w L R T)) :
    let bh_x := verExtractSimHist M q w L R T x
    let fl_x := verExtractFlag M q w L R T x
    let u_x := verExtractProof M q w L R T x
    evalTemplateCircuit V
      (finPrefixFlatMap (fun r : Fin R => roundSimCircuit M q w L R T r) t ht)
      x (mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in) =
    if (∀ r : Fin R, t ≤ r.val → bh_x r = initSimHist q w L ∧ fl_x r = false) ∧
       x = mkVerState d true false e bh_x fl_x u_x then
      multiRoundSlotOp V T V.hML d hd e bh_x fl_x t ht u_x u_in
    else 0 := by
  induction t generalizing x with
  | zero =>
      intro bh_x fl_x u_x
      simp only [finPrefixFlatMap, evalTemplateCircuit_nil, Matrix.one_apply, multiRoundSlotOp]
      by_cases hcond : (∀ r : Fin R, 0 ≤ r.val → bh_x r = initSimHist q w L ∧ fl_x r = false) ∧
          x = mkVerState d true false e bh_x fl_x u_x
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond)]
        rcases hcond with ⟨htail, hx_mk⟩
        have hbh : bh_x = (fun _ => initSimHist q w L) := funext fun r => (htail r (Nat.zero_le _)).1
        have hfl : fl_x = (fun _ => false) := funext fun r => (htail r (Nat.zero_le _)).2
        by_cases hu : u_x = u_in
        · have hx_eq : x = mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in := by
            rw [hx_mk, hbh, hfl, hu]
          simp [hx_eq, hu]
        · have hx_ne : x ≠ mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in := by
            intro h; apply hu
            have := congrArg (verExtractProof M q w L R T) h
            simpa [u_x] using this
          simp [hx_ne, hu]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn)]
        have hx_ne : x ≠ mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in := by
          intro h; apply hcond
          have hbh : bh_x = (fun _ => initSimHist q w L) := by dsimp [bh_x]; rw [h]; simp
          have hfl : fl_x = (fun _ => false) := by dsimp [fl_x]; rw [h]; simp
          have hu : u_x = u_in := by dsimp [u_x]; rw [h]; simp
          exact ⟨fun r _ => by simp [hbh, hfl], by rw [hbh, hfl, hu]; exact h⟩
        simp [hx_ne]
  | succ t' ih =>
      intro bh_x fl_x u_x
      let r_t : Fin R := ⟨t', ht⟩
      simp only [finPrefixFlatMap, evalTemplateCircuit_append, Matrix.mul_apply]
      let bh_prev := Function.update bh_x r_t (initSimHist q w L)
      let fl_prev := Function.update fl_x r_t false
      by_cases hcond : (∀ r : Fin R, t' + 1 ≤ r.val → bh_x r = initSimHist q w L ∧ fl_x r = false) ∧
          x = mkVerState d true false e bh_x fl_x u_x
      · rcases hcond with ⟨htail, hx_mk⟩
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨htail, hx_mk⟩)]
        have hprev_tail : ∀ r : Fin R, t' ≤ r.val → bh_prev r = initSimHist q w L ∧ fl_prev r = false := by
          intro r hr
          by_cases hrt : r = r_t
          · subst r; simp [bh_prev, fl_prev]
          · have hgt : t' + 1 ≤ r.val := by
              have hne_val : r.val ≠ t' := fun hv => hrt (Fin.ext hv)
              omega
            dsimp only [bh_prev, fl_prev]
            rw [Function.update_of_ne hrt, Function.update_of_ne hrt]
            exact htail r hgt
        have hupd_bh : Function.update bh_prev r_t (bh_x r_t) = bh_x := by
          funext r
          by_cases hrt : r = r_t
          · subst r; exact Function.update_self _ _ _
          · simp [bh_prev, Function.update_of_ne hrt]
        have hupd_fl : Function.update fl_prev r_t (fl_x r_t) = fl_x := by
          funext r
          by_cases hrt : r = r_t
          · subst r; exact Function.update_self _ _ _
          · simp [fl_prev, Function.update_of_ne hrt]
        let mkMid (u_mid : QubitBasis (compiledQueryCount M q R)) :=
          mkVerState d true false e bh_prev fl_prev u_mid
        have hmkMid_inj : Function.Injective mkMid := by
          intro u₁ u₂ heq
          have := congrArg (verExtractProof M q w L R T) heq
          simpa [mkMid] using this
        have hsum_restrict :
            (∑ z : QubitBasis (verTotalWires M q w L R T),
              evalTemplateCircuit V (roundSimCircuit M q w L R T r_t) x z *
                evalTemplateCircuit V
                  (finPrefixFlatMap (fun r : Fin R => roundSimCircuit M q w L R T r)
                    t' (Nat.le_of_lt ht))
                  z (mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in)) =
            ∑ z ∈ Finset.univ.map ⟨mkMid, hmkMid_inj⟩,
              evalTemplateCircuit V (roundSimCircuit M q w L R T r_t) x z *
                evalTemplateCircuit V
                  (finPrefixFlatMap (fun r : Fin R => roundSimCircuit M q w L R T r)
                    t' (Nat.le_of_lt ht))
                  z (mkVerState d true false e (fun _ => initSimHist q w L) (fun _ => false) u_in) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz_not => ?_
          rw [ih (Nat.le_of_lt ht) z]
          let bhz := verExtractSimHist M q w L R T z
          let flz := verExtractFlag M q w L R T z
          let uz := verExtractProof M q w L R T z
          by_cases hz_ok : (∀ r : Fin R, t' ≤ r.val → bhz r = initSimHist q w L ∧ flz r = false) ∧
              z = mkVerState d true false e bhz flz uz
          · rcases hz_ok with ⟨hztail, hz_mk⟩
            rw [hz_mk, evalTemplateCircuit_roundSimCircuit V r_t d hd e bhz flz
              (hztail r_t (le_refl t')).1 (hztail r_t (le_refl t')).2 uz x]
            by_cases hx_upd : x = mkVerState d true false e
                (Function.update bhz r_t (bh_x r_t)) (Function.update flz r_t (fl_x r_t)) u_x
            · exfalso; apply hz_not
              have hbh_eq : bh_x = Function.update bhz r_t (bh_x r_t) := by
                have := congrArg (verExtractSimHist M q w L R T) hx_upd
                simpa [bh_x] using this
              have hfl_eq : fl_x = Function.update flz r_t (fl_x r_t) := by
                have := congrArg (verExtractFlag M q w L R T) hx_upd
                simpa [fl_x] using this
              have hbhz_eq : bhz = bh_prev := by
                funext r
                by_cases hrt : r = r_t
                · subst r; simp [bh_prev, (hztail r_t (le_refl t')).1]
                · have hr := congrFun hbh_eq r
                  rw [Function.update_of_ne hrt] at hr
                  simp [bh_prev, Function.update_of_ne hrt, hr]
              have hflz_eq : flz = fl_prev := by
                funext r
                by_cases hrt : r = r_t
                · subst r; simp [fl_prev, (hztail r_t (le_refl t')).2]
                · have hr := congrFun hfl_eq r
                  rw [Function.update_of_ne hrt] at hr
                  simp [fl_prev, Function.update_of_ne hrt, hr]
              rw [Finset.mem_map]
              exact ⟨uz, Finset.mem_univ _, by dsimp [mkMid]; rw [← hbhz_eq, ← hflz_eq, ← hz_mk]⟩
            · change (if x = mkVerState d true false e
                  (Function.update bhz r_t (bh_x r_t)) (Function.update flz r_t (fl_x r_t)) u_x
                then _ else 0) * _ = 0
              rw [ite_eq_right_iff.mpr fun hn => False.elim (hx_upd hn), zero_mul]
          · change _ * (if (∀ r : Fin R, t' ≤ r.val → bhz r = initSimHist q w L ∧ flz r = false) ∧
                z = mkVerState d true false e bhz flz uz then _ else 0) = 0
            rw [ite_eq_right_iff.mpr fun hn => False.elim (hz_ok hn), mul_zero]
        rw [hsum_restrict, Finset.sum_map]
        simp only [multiRoundSlotOp, Matrix.mul_apply, Function.Embedding.coeFn_mk]
        refine Finset.sum_congr rfl fun u_mid _ => ?_
        have hih_mid := ih (Nat.le_of_lt ht) (mkMid u_mid)
        have hcond_mid :
            (∀ r : Fin R, t' ≤ r.val →
              verExtractSimHist M q w L R T (mkMid u_mid) r = initSimHist q w L ∧
              verExtractFlag M q w L R T (mkMid u_mid) r = false) ∧
            mkMid u_mid = mkVerState d true false e
              (verExtractSimHist M q w L R T (mkMid u_mid))
              (verExtractFlag M q w L R T (mkMid u_mid))
              (verExtractProof M q w L R T (mkMid u_mid)) := by
          dsimp only [mkMid]
          refine ⟨?_, ?_⟩
          · simp only [verExtractSimHist_mkVerState, verExtractFlag_mkVerState]
            exact hprev_tail
          · simp only [verExtractSimHist_mkVerState, verExtractFlag_mkVerState,
              verExtractProof_mkVerState]
        dsimp only at hih_mid
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcond_mid)] at hih_mid
        simp only [mkMid, verExtractSimHist_mkVerState, verExtractFlag_mkVerState,
          verExtractProof_mkVerState] at hih_mid
        dsimp only [mkMid]
        rw [hih_mid, evalTemplateCircuit_roundSimCircuit V r_t d hd e bh_prev fl_prev
          (Function.update_self _ _ _) (Function.update_self _ _ _) u_mid x]
        change (if x = mkVerState d true false e
            (Function.update bh_prev r_t (bh_x r_t))
            (Function.update fl_prev r_t (fl_x r_t)) u_x then _ else 0) * _ = _
        rw [hupd_bh, hupd_fl, ite_eq_left_iff.mpr fun hn => False.elim (hn hx_mk)]
        congr 1
        have hcongr_op := multiRoundSlotOp_congr V T V.hML d hd e
          (bh₁ := bh_prev) (bh₂ := bh_x) (fl₁ := fl_prev) (fl₂ := fl_x)
          t' (Nat.le_of_lt ht)
          (fun r hr => by
            dsimp only [bh_prev]
            exact Function.update_of_ne (fun h : r = r_t => by
              have hv : r.val = t' := congrArg Fin.val h; omega) (initSimHist q w L) bh_x)
          (fun r hr => by
            dsimp only [fl_prev]
            exact Function.update_of_ne (fun h : r = r_t => by
              have hv : r.val = t' := congrArg Fin.val h; omega) false fl_x)
        exact congrFun (congrFun hcongr_op u_mid) u_in
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcond hn)]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [ih (Nat.le_of_lt ht) z]
        let bhz := verExtractSimHist M q w L R T z
        let flz := verExtractFlag M q w L R T z
        let uz := verExtractProof M q w L R T z
        by_cases hz_ok : (∀ r : Fin R, t' ≤ r.val → bhz r = initSimHist q w L ∧ flz r = false) ∧
            z = mkVerState d true false e bhz flz uz
        · rcases hz_ok with ⟨hztail, hz_mk⟩
          rw [hz_mk, evalTemplateCircuit_roundSimCircuit V r_t d hd e bhz flz
            (hztail r_t (le_refl t')).1 (hztail r_t (le_refl t')).2 uz x]
          by_cases hx_upd : x = mkVerState d true false e
              (Function.update bhz r_t (bh_x r_t)) (Function.update flz r_t (fl_x r_t)) u_x
          · exfalso; apply hcond
            have hbh_eq : bh_x = Function.update bhz r_t (bh_x r_t) := by
              have := congrArg (verExtractSimHist M q w L R T) hx_upd
              simpa [bh_x] using this
            have hfl_eq : fl_x = Function.update flz r_t (fl_x r_t) := by
              have := congrArg (verExtractFlag M q w L R T) hx_upd
              simpa [fl_x] using this
            refine ⟨fun r hr => ?_, ?_⟩
            · have hrt : r ≠ r_t := fun h => by
                have hv : r.val = t' := congrArg Fin.val h; omega
              rw [hbh_eq, hfl_eq, Function.update_of_ne hrt, Function.update_of_ne hrt]
              exact hztail r (by omega)
            · rwa [← hbh_eq, ← hfl_eq] at hx_upd
          · change (if x = mkVerState d true false e
                (Function.update bhz r_t (bh_x r_t)) (Function.update flz r_t (fl_x r_t)) u_x
              then _ else 0) * _ = 0
            rw [ite_eq_right_iff.mpr fun hn => False.elim (hx_upd hn), zero_mul]
        · change _ * (if (∀ r : Fin R, t' ≤ r.val → bhz r = initSimHist q w L ∧ flz r = false) ∧
              z = mkVerState d true false e bhz flz uz then _ else 0) = 0
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hz_ok hn), mul_zero]

private lemma finRange_mul_flatMap {α : Type*} (R T : ℕ) (f : Fin R → Fin T → List α) :
    ((List.finRange R).flatMap fun r => (List.finRange T).flatMap fun j => f r j) =
    (List.finRange (R * T)).flatMap fun k =>
      have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by have := k.isLt; simp [h0] at this
      f ⟨k.val / T, (Nat.div_lt_iff_lt_mul hT).mpr k.isLt⟩ ⟨k.val % T, Nat.mod_lt k.val hT⟩ := by
  by_cases hT0 : T = 0
  · subst hT0
    simp
  · have hT : 0 < T := Nat.pos_of_ne_zero hT0
    induction R with
    | zero => simp
    | succ R' ih =>
        have hfin_succ : List.finRange (R' + 1) =
            (List.finRange R').map Fin.castSucc ++ [Fin.last R'] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_append, List.length_map, List.length_finRange]
            by_cases hlt : i < R'
            · simp [hlt]
            · simp only [hlt, ↓reduceDIte, List.getElem_singleton, List.getElem_finRange]
              simp only [List.length_finRange] at hi1
              ext; dsimp; omega
        have hfin_add : List.finRange ((R' + 1) * T) =
            (List.finRange (R' * T)).map (Fin.castLE (by rw [Nat.add_mul, Nat.one_mul]; omega)) ++
            (List.finRange T).map (fun j : Fin T =>
              (⟨R' * T + j.val, by rw [Nat.add_mul, Nat.one_mul]; omega⟩ : Fin ((R' + 1) * T))) := by
          apply List.ext_getElem
          · simp [Nat.add_mul]
          · intro i hi1 hi2
            simp only [List.getElem_append, List.length_map, List.length_finRange]
            by_cases hlt : i < R' * T
            · simp [hlt]
            · simp only [hlt, ↓reduceDIte, List.getElem_map, List.getElem_finRange]
              ext; dsimp; omega
        rw [hfin_succ, List.flatMap_append, List.flatMap_map, List.flatMap_singleton,
          hfin_add, List.flatMap_append, List.flatMap_map, List.flatMap_map]
        congr 1
        · rw [ih]; rfl
        · congr 1; funext j
          have hdiv : (R' * T + j.val) / T = R' := by
            rw [Nat.mul_comm R' T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hmod : (R' * T + j.val) % T = j.val := by
            rw [Nat.mul_comm R' T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          congr 1
          · exact Fin.ext hdiv.symm
          · exact Fin.ext hmod.symm

/-- Full matrix evaluation of `verifyTemplate M q w L R T` on initial verify state
`mkVerState d false false 0 (fun _ => initSimHist q w L) (fun _ => false) u_in`. -/
theorem evalTemplateCircuit_verifyTemplate {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (u_in : QubitBasis (compiledQueryCount M q R))
    (x : QubitBasis (verTotalWires M q w L R T)) :
    let e_x := verExtractEst M q w L R T x
    let bh_x := verExtractSimHist M q w L R T x
    let fl_x := verExtractFlag M q w L R T x
    let u_x := verExtractProof M q w L R T x
    evalTemplateCircuit V (verifyTemplate M q w L R T) x
      (mkVerState d false false
        (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
        (fun _ => initSimHist q w L) (fun _ => false) u_in) =
    if x = mkVerState d false (decide (∀ r : Fin R, fl_x r = false)) e_x bh_x fl_x u_x then
      (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e_x r j)) *
        multiRoundSlotOp V T V.hML d hd e_x bh_x fl_x R (le_refl R) u_x u_in
    else 0 := by
  intro e_x bh_x fl_x u_x
  unfold verifyTemplate
  dsimp only
  let oneW := vWire M q w L R T (selOneWire M q w L R T)
  let runEstDummies : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r =>
      (List.finRange T).flatMap fun j =>
        dummyTrialCircuit oneW (verEstDummyBlockEmb M q w L R T r j)
          (fun _ => by
            dsimp only [verEstDummyBlockEmb, Function.Embedding.coeFn_mk]
            exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
              unfold offEstDummy offDedup offSelDummy; omega)))
  let allRounds : TemplateCircuit q L w (verTotalWires M q w L R T) :=
    (List.finRange R).flatMap fun r => roundSimCircuit M q w L R T r
  let finOut := finalOutCircuit M q w L R T
  have hX_cl : IsClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _) := by
    intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl
  have hfout_cl : IsClassicalCircuit finOut := isClassicalCircuit_finalOutCircuit M q w L R T
  have hassoc :
      [.pauliX oneW] ++ runEstDummies ++ allRounds ++ finOut ++ [.pauliX oneW] =
      ([.pauliX oneW] ++ ((runEstDummies ++ allRounds) ++ finOut)) ++ [.pauliX oneW] := by
    simp [List.append_assoc]
  let y_init := mkVerState d false false
    (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
    (fun _ => initSimHist q w L) (fun _ => false) u_in
  rw [hassoc, evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_left V hX_cl]
  have hrevX : ([.pauliX oneW] : TemplateCircuit q L w _).reverse = [.pauliX oneW] := rfl
  rw [hrevX]
  rw [evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_right V _ hX_cl]
  rw [evalTemplateCircuit_append, evalTemplateCircuit_mul_classical_left V hfout_cl]
  let x₁ := runClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _) x
  let x₂ := runClassicalCircuit finOut.reverse x₁
  have hy_one : runClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _) y_init =
      mkVerState d true false
        (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
        (fun _ => initSimHist q w L) (fun _ => false) u_in := by
    funext zw
    simp only [runClassicalCircuit_cons, runClassicalCircuit_nil, runClassicalStep]
    by_cases h1 : zw = oneW
    · subst zw
      dsimp only [y_init, oneW]
      simp [updateWire]
    · simp only [updateWire, h1, ↓reduceIte]
      dsimp [y_init, mkVerState]
      by_cases hsel : zw.val < selTotalWires M q w L R T
      · have hne_val : zw.val ≠ offCtrlConsts M q L R := fun hv =>
          h1 (Fin.ext (by simp [oneW, vWire, selOneWire, hv]))
        simp [hsel, hne_val]
      · simp [hsel]
  rw [hy_one]
  let y_one := mkVerState d true false
    (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
    (fun _ => initSimHist q w L) (fun _ => false) u_in
  -- Evaluate `runEstDummies` via `finRange_mul_flatMap` and `evalTemplateCircuit_multiDummyTrials`
  let blkFlat (k : Fin (R * T)) : Fin (dummyTrialWidth q w L) ↪ Fin (verTotalWires M q w L R T) :=
    have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by have := k.isLt; simp [h0] at this
    verEstDummyBlockEmb M q w L R T ⟨k.val / T, (Nat.div_lt_iff_lt_mul hT).mpr k.isLt⟩
      ⟨k.val % T, Nat.mod_lt k.val hT⟩
  have honeFlat : ∀ (k : Fin (R * T)) u, blkFlat k u ≠ oneW := by
    intro k u
    dsimp only [blkFlat, verEstDummyBlockEmb, Function.Embedding.coeFn_mk]
    exact vWire_ne M q w L R T (mkBlockWire_ne_of_ge (by
      unfold offEstDummy offDedup offSelDummy; omega))
  have hblk_disj : ∀ (k₁ k₂ : Fin (R * T)) (u₁ u₂ : Fin (dummyTrialWidth q w L)),
      blkFlat k₁ u₁ = blkFlat k₂ u₂ → k₁ = k₂ := by
    intro k₁ k₂ u₁ u₂ heq
    have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by have := k₁.isLt; simp [h0] at this
    have hv := mkBlockWire_inj (liftSelWire_injective heq)
    dsimp only at hv
    have hrj1 : (k₁.val / T) * T + k₁.val % T = k₁.val := Nat.div_add_mod' k₁.val T
    have hrj2 : (k₂.val / T) * T + k₂.val % T = k₂.val := Nat.div_add_mod' k₂.val T
    rw [hrj1, hrj2] at hv
    exact Fin.ext (pairIdx_inj u₁.isLt u₂.isLt hv).1
  have hrunEst_eq : runEstDummies =
      (List.finRange (R * T)).flatMap fun k => dummyTrialCircuit oneW (blkFlat k) (honeFlat k) :=
    finRange_mul_flatMap R T _
  have heval_est : ∀ w_mid : QubitBasis (verTotalWires M q w L R T),
      evalTemplateCircuit V runEstDummies w_mid y_one =
        let e_m := verExtractEst M q w L R T w_mid
        if w_mid = mkVerState d true false e_m
            (fun _ => initSimHist q w L) (fun _ => false) u_in then
          ∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e_m r j)
        else 0 := by
    intro w_mid
    rw [hrunEst_eq, evalTemplateCircuit_multiDummyTrials V oneW blkFlat honeFlat hblk_disj y_one
      (mkVerState_one _ _ _ _ _ _ _) (fun k u => by
        dsimp [blkFlat, y_one]
        exact mkVerState_estDummyBlock _ _ _ _ _ _ _ _ _ u)]
    let e_m := verExtractEst M q w L R T w_mid
    have hcond_iff :
        (w_mid oneW = true ∧
          ∀ zw : Fin (verTotalWires M q w L R T), zw ≠ oneW →
            (∀ (k : Fin (R * T)) u, zw ≠ blkFlat k u) → w_mid zw = y_one zw) ↔
        w_mid = mkVerState d true false e_m (fun _ => initSimHist q w L) (fun _ => false) u_in := by
      constructor
      · rintro ⟨hw1, hrest⟩
        funext zw
        by_cases hzo : zw = oneW
        · subst zw; rw [hw1]; exact (mkVerState_one _ _ _ _ _ _ _).symm
        · by_cases hzb : ∃ (k : Fin (R * T)) (u : Fin (dummyTrialWidth q w L)), zw = blkFlat k u
          · rcases hzb with ⟨k, u, rfl⟩
            have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by have := k.isLt; simp [h0] at this
            let rk : Fin R := ⟨k.val / T, (Nat.div_lt_iff_lt_mul hT).mpr k.isLt⟩
            let jk : Fin T := ⟨k.val % T, Nat.mod_lt k.val hT⟩
            change w_mid (vWire M q w L R T (selEstDummyBlockWire M q w L R T rk jk u)) =
              mkVerState d true false e_m (fun _ => initSimHist q w L) (fun _ => false) u_in
                (vWire M q w L R T (selEstDummyBlockWire M q w L R T rk jk u))
            rw [mkVerState_estDummyBlock]
            rfl
          · have hnb : ∀ (k : Fin (R * T)) u, zw ≠ blkFlat k u := fun k u h => hzb ⟨k, u, h⟩
            rw [hrest zw hzo hnb]
            -- `y_one` and `mkVerState ... e_m ...` agree outside `verEstDummyBlockEmb`!
            dsimp [y_one, mkVerState]
            by_cases hsel : zw.val < selTotalWires M q w L R T
            · simp only [hsel, ↓reduceDIte]
              by_cases c1 : zw.val < offNAOut M q L R
              · simp [c1]
              · by_cases c2 : zw.val = offNAOut M q L R
                · simp [c2]
                · by_cases c3 : zw.val = offCtrlConsts M q L R
                  · simp [c3]
                  · by_cases c4 : zw.val < offSelDummy M q L R
                    · simp [c1, c2, c3, c4]
                    · by_cases c5 : zw.val < offDedup M q w L R
                      · simp [c1, c2, c3, c4, c5]
                      · by_cases c6 : zw.val < offEstDummy M q w L R
                        · simp [c1, c2, c3, c4, c5, c6]
                        · by_cases c7 : zw.val < offRoundSim M q w L R T
                          · exfalso
                            let m := zw.val - offEstDummy M q w L R
                            have hm : m < (R * T) * dummyTrialWidth q w L := by
                              unfold offRoundSim at c7; omega
                            have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
                            let k : Fin (R * T) := ⟨m / dummyTrialWidth q w L,
                              (Nat.div_lt_iff_lt_mul hdw).mpr hm⟩
                            let u : Fin (dummyTrialWidth q w L) := ⟨m % dummyTrialWidth q w L,
                              Nat.mod_lt m hdw⟩
                            have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by
                              have := k.isLt; simp [h0] at this
                            apply hnb k u
                            apply Fin.ext
                            have hdm1 := Nat.div_add_mod' k.val T
                            have hdm2 := Nat.div_add_mod' m (dummyTrialWidth q w L)
                            change zw.val = offEstDummy M q w L R +
                              (((k.val / T) * T + k.val % T) * dummyTrialWidth q w L + u.val)
                            rw [hdm1]
                            dsimp [k, u, m] at *; omega
                          · simp [c1, c2, c3, c4, c5, c6, c7]
            · simp [hsel]
      · intro hweq
        refine ⟨by rw [hweq]; exact mkVerState_one _ _ _ _ _ _ _, fun zw hzo hnb => ?_⟩
        rw [hweq]
        dsimp [y_one, mkVerState]
        by_cases hsel : zw.val < selTotalWires M q w L R T
        · simp only [hsel, ↓reduceDIte]
          by_cases c1 : zw.val < offNAOut M q L R
          · simp [c1]
          · by_cases c2 : zw.val = offNAOut M q L R
            · simp [c2]
            · by_cases c3 : zw.val = offCtrlConsts M q L R
              · simp [c3]
              · by_cases c4 : zw.val < offSelDummy M q L R
                · simp [c1, c2, c3, c4]
                · by_cases c5 : zw.val < offDedup M q w L R
                  · simp [c1, c2, c3, c4, c5]
                  · by_cases c6 : zw.val < offEstDummy M q w L R
                    · simp [c1, c2, c3, c4, c5, c6]
                    · by_cases c7 : zw.val < offRoundSim M q w L R T
                      · exfalso
                        let m := zw.val - offEstDummy M q w L R
                        have hm : m < (R * T) * dummyTrialWidth q w L := by
                          unfold offRoundSim at c7; omega
                        have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
                        let k : Fin (R * T) := ⟨m / dummyTrialWidth q w L,
                          (Nat.div_lt_iff_lt_mul hdw).mpr hm⟩
                        let u : Fin (dummyTrialWidth q w L) := ⟨m % dummyTrialWidth q w L,
                          Nat.mod_lt m hdw⟩
                        have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by
                          have := k.isLt; simp [h0] at this
                        apply hnb k u
                        apply Fin.ext
                        have hdm1 := Nat.div_add_mod' k.val T
                        have hdm2 := Nat.div_add_mod' m (dummyTrialWidth q w L)
                        change zw.val = offEstDummy M q w L R +
                          (((k.val / T) * T + k.val % T) * dummyTrialWidth q w L + u.val)
                        rw [hdm1]; dsimp [k, u, m] at *; omega
                      · simp [c1, c2, c3, c4, c5, c6, c7]
        · simp [hsel]
    simp only [hcond_iff]
    by_cases hw : w_mid = mkVerState d true false e_m
        (fun _ => initSimHist q w L) (fun _ => false) u_in
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hw),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hw)]
      by_cases hT0 : T = 0
      · subst hT0; simp
      · have hT : 0 < T := Nat.pos_of_ne_zero hT0
        let eqvRT : Fin R × Fin T ≃ Fin (R * T) :=
          { toFun := fun ⟨r, j⟩ => ⟨r.val * T + j.val, pairIdx_lt r.isLt j.isLt⟩
            invFun := fun k => ⟨⟨k.val / T, (Nat.div_lt_iff_lt_mul hT).mpr k.isLt⟩,
                                ⟨k.val % T, Nat.mod_lt k.val hT⟩⟩
            left_inv := fun ⟨r, j⟩ => by
              ext <;> dsimp
              · rw [Nat.mul_comm r.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
              · rw [Nat.mul_comm r.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            right_inv := fun k => Fin.ext (Nat.div_add_mod' k.val T) }
        rw [← Equiv.prod_comp eqvRT, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
        congr 1; funext u
        have hdiv : (r.val * T + j.val) / T = r.val := by
          rw [Nat.mul_comm r.val T, Nat.mul_add_div hT, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hmod : (r.val * T + j.val) % T = j.val := by
          rw [Nat.mul_comm r.val T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hr_eq : (⟨(r.val * T + j.val) / T,
            (Nat.div_lt_iff_lt_mul hT).mpr (pairIdx_lt r.isLt j.isLt)⟩ : Fin R) = r :=
          Fin.ext hdiv
        have hj_eq : (⟨(r.val * T + j.val) % T,
            Nat.mod_lt _ hT⟩ : Fin T) = j := Fin.ext hmod
        change w_mid (vWire M q w L R T (selEstDummyBlockWire M q w L R T
            ⟨(r.val * T + j.val) / T, _⟩ ⟨(r.val * T + j.val) % T, _⟩ u)) =
          w_mid (vWire M q w L R T (selEstDummyBlockWire M q w L R T r j u))
        rw [hr_eq, hj_eq]
    · change (if w_mid = mkVerState d true false e_m
          (fun _ => initSimHist q w L) (fun _ => false) u_in then _ else (0 : ℂ)) =
        (if w_mid = mkVerState d true false e_m
          (fun _ => initSimHist q w L) (fun _ => false) u_in then _ else 0)
      rw [ite_eq_right_iff.mpr fun hn => False.elim (hw hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hw hn)]
  -- Combine `runEstDummies` and `allRounds` on `x₂`
  rw [evalTemplateCircuit_append, Matrix.mul_apply]
  have hallRounds_eq : allRounds =
      finPrefixFlatMap (fun r : Fin R => roundSimCircuit M q w L R T r) R (le_refl R) :=
    finRange_flatMap_eq_finPrefixFlatMap _
  rw [hallRounds_eq]
  -- Relationship between `x` and `x₂`
  have hfin_fwd : ∀ (e' : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
      (bh' : Fin R → SimHistReg q w L) (fl' : Fin R → Bool)
      (u' : QubitBasis (compiledQueryCount M q R)),
      runClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _)
        (runClassicalCircuit finOut (mkVerState d true false e' bh' fl' u')) =
      mkVerState d false (decide (∀ r : Fin R, fl' r = false)) e' bh' fl' u' := by
    intro e' bh' fl' u'
    have hacc_zero : ∀ s : Fin (R + 1),
        mkVerState d true false e' bh' fl' u' (verOutMatchAccEmb M q w L R T s) = false := by
      intro s
      exact mkVerState_verifyScr d true false e' bh' fl' u'
        (by change offVerifyScr M q w L R T ≤ offOutMatchAcc M q w L R T + s.val
            unfold offOutMatchAcc offRouteMatch offInMatchAcc offRejRes offEqScrQL offRunStep
              offEstDP offEstHit; omega)
        (selOutMatchAccWire M q w L R T s).isLt
    rw [runClassicalCircuit_finalOutCircuit M q w L R T _ hacc_zero]
    simp only [mkVerState_roundFlag, mkVerState_naOut, Bool.xor_false,
      runClassicalCircuit_cons, runClassicalCircuit_nil, runClassicalStep]
    funext zw
    by_cases h1 : zw = oneW
    · subst zw
      have hne_out : oneW ≠ vWire M q w L R T (selNAOutWire M q w L R T) :=
        vWire_ne M q w L R T (mkBlockWire_ne_of_le (by unfold offCtrlConsts; omega)).symm
      simp only [updateWire, ↓reduceIte, hne_out]
      dsimp only [oneW]
      simp
    · simp only [updateWire, h1, ↓reduceIte]
      by_cases h2 : zw = vWire M q w L R T (selNAOutWire M q w L R T)
      · subst zw; simp
      · simp only [h2, ↓reduceIte]
        dsimp [mkVerState]
        by_cases hsel : zw.val < selTotalWires M q w L R T
        · have hn_out : zw.val ≠ offNAOut M q L R := fun hv =>
            h2 (Fin.ext (by simp [vWire, selNAOutWire, hv]))
          have hn_one : zw.val ≠ offCtrlConsts M q L R := fun hv =>
            h1 (Fin.ext (by simp [oneW, vWire, selOneWire, hv]))
          simp [hsel, hn_out, hn_one]
        · simp [hsel]
  have hx₂_iff : ∀ (e' : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
      (bh' : Fin R → SimHistReg q w L) (fl' : Fin R → Bool)
      (u' : QubitBasis (compiledQueryCount M q R)),
      x₂ = mkVerState d true false e' bh' fl' u' ↔
      x = mkVerState d false (decide (∀ r : Fin R, fl' r = false)) e' bh' fl' u' := by
    intro e' bh' fl' u'
    constructor
    · intro hx2
      have h1 : x₁ = runClassicalCircuit finOut (mkVerState d true false e' bh' fl' u') := by
        rw [← hx2]; dsimp [x₂]
        have := runClassicalCircuit_reverse finOut.reverse x₁
        simpa using this.symm
      have h2 : x = runClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _) x₁ := by
        dsimp [x₁]; exact (runClassicalStep_invol (.pauliX oneW : TemplateStep q L w _) x).symm
      rw [h2, h1, hfin_fwd]
    · intro hx_mk
      have h1 : x₁ = runClassicalCircuit finOut (mkVerState d true false e' bh' fl' u') := by
        apply runClassicalCircuit_injective ([.pauliX oneW] : TemplateCircuit q L w _)
        have hinv : runClassicalCircuit ([.pauliX oneW] : TemplateCircuit q L w _) x₁ = x :=
          runClassicalStep_invol (.pauliX oneW : TemplateStep q L w _) x
        rw [hinv, hfin_fwd, hx_mk]
      dsimp [x₂]; rw [h1, runClassicalCircuit_reverse]
  by_cases hx_valid : x = mkVerState d false (decide (∀ r : Fin R, fl_x r = false)) e_x bh_x fl_x u_x
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx_valid)]
    have hx₂_mk : x₂ = mkVerState d true false e_x bh_x fl_x u_x :=
      (hx₂_iff e_x bh_x fl_x u_x).mpr hx_valid
    let w₀ := mkVerState d true false e_x (fun _ => initSimHist q w L) (fun _ => false) u_in
    rw [Finset.sum_eq_single w₀
      (fun w_mid _ hne => by
        rw [heval_est w_mid]
        dsimp only
        let e_m := verExtractEst M q w L R T w_mid
        by_cases hw_mk : w_mid = mkVerState d true false e_m
            (fun _ => initSimHist q w L) (fun _ => false) u_in
        · have hem_ne : e_m ≠ e_x := fun heq => hne (by rw [hw_mk, heq])
          rw [hw_mk, evalTemplateCircuit_finPrefixRounds V d hd e_m u_in R (le_refl R) x₂]
          have hnot_eq : x₂ ≠ mkVerState d true false e_m
              (verExtractSimHist M q w L R T x₂)
              (verExtractFlag M q w L R T x₂)
              (verExtractProof M q w L R T x₂) := by
            intro heq2
            apply hem_ne
            have := congrArg (verExtractEst M q w L R T) (heq2.symm.trans hx₂_mk)
            simpa using this
          change (if (∀ r : Fin R, R ≤ r.val → _) ∧
              x₂ = mkVerState d true false e_m
                (verExtractSimHist M q w L R T x₂)
                (verExtractFlag M q w L R T x₂)
                (verExtractProof M q w L R T x₂) then _ else 0) * _ = 0
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hnot_eq hn.2), zero_mul]
        · change _ * (if w_mid = mkVerState d true false e_m
              (fun _ => initSimHist q w L) (fun _ => false) u_in then _ else 0) = 0
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hw_mk hn), mul_zero])
      (by simp)]
    rw [heval_est w₀]
    dsimp only [w₀]
    simp only [verExtractEst_mkVerState, ↓reduceIte]
    have hfin_w0 := evalTemplateCircuit_finPrefixRounds V d hd e_x u_in R (le_refl R) x₂
    dsimp only at hfin_w0
    have hvac : ∀ r : Fin R, R ≤ r.val →
        verExtractSimHist M q w L R T x₂ r = initSimHist q w L ∧
        verExtractFlag M q w L R T x₂ r = false :=
      fun r hr => False.elim (Nat.not_le_of_gt r.isLt hr)
    have hbh2 : verExtractSimHist M q w L R T x₂ = bh_x := by rw [hx₂_mk]; simp
    have hfl2 : verExtractFlag M q w L R T x₂ = fl_x := by rw [hx₂_mk]; simp
    have hu2 : verExtractProof M q w L R T x₂ = u_x := by rw [hx₂_mk]; simp
    have hx₂_cond :
        (∀ r : Fin R, R ≤ r.val →
          verExtractSimHist M q w L R T x₂ r = initSimHist q w L ∧
          verExtractFlag M q w L R T x₂ r = false) ∧
        x₂ = mkVerState d true false e_x
          (verExtractSimHist M q w L R T x₂)
          (verExtractFlag M q w L R T x₂)
          (verExtractProof M q w L R T x₂) := by
      rw [hbh2, hfl2, hu2]; exact ⟨fun r hr => False.elim (Nat.not_le_of_gt r.isLt hr), hx₂_mk⟩
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hx₂_cond)] at hfin_w0
    rw [hbh2, hfl2, hu2] at hfin_w0
    rw [hfin_w0, mul_comm]
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hx_valid hn)]
    refine Finset.sum_eq_zero fun w_mid _ => ?_
    rw [heval_est w_mid]
    dsimp only
    let e_m := verExtractEst M q w L R T w_mid
    by_cases hw_mk : w_mid = mkVerState d true false e_m
        (fun _ => initSimHist q w L) (fun _ => false) u_in
    · rw [hw_mk, evalTemplateCircuit_finPrefixRounds V d hd e_m u_in R (le_refl R) x₂]
      let bh2 := verExtractSimHist M q w L R T x₂
      let fl2 := verExtractFlag M q w L R T x₂
      let u2 := verExtractProof M q w L R T x₂
      by_cases hx2_eq : x₂ = mkVerState d true false e_m bh2 fl2 u2
      · exfalso; apply hx_valid
        have hx_from_2 := (hx₂_iff e_m bh2 fl2 u2).mp hx2_eq
        have he_eq : e_x = e_m := by
          dsimp [e_x]; rw [hx_from_2]; exact verExtractEst_mkVerState _ _ _ _ _ _ _
        have hbh_eq : bh_x = bh2 := by
          dsimp [bh_x]; rw [hx_from_2]; exact verExtractSimHist_mkVerState _ _ _ _ _ _ _
        have hfl_eq : fl_x = fl2 := by
          dsimp [fl_x]; rw [hx_from_2]; exact verExtractFlag_mkVerState _ _ _ _ _ _ _
        have hu_eq : u_x = u2 := by
          dsimp [u_x]; rw [hx_from_2]; exact verExtractProof_mkVerState _ _ _ _ _ _ _
        rwa [he_eq, hbh_eq, hfl_eq, hu_eq]
      · change (if (∀ r : Fin R, R ≤ r.val → _) ∧
            x₂ = mkVerState d true false e_m bh2 fl2 u2 then _ else 0) * _ = 0
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hx2_eq hn.2), zero_mul]
    · change _ * (if w_mid = mkVerState d true false e_m
          (fun _ => initSimHist q w L) (fun _ => false) u_in then _ else 0) = 0
      rw [ite_eq_right_iff.mpr fun hn => False.elim (hw_mk hn), mul_zero]


/-! ## 5. End-to-End `compileNonAdaptive` Channel Factorization, Completeness, Witness Restoration,
and Soundness -/

/-- Lift a `q'`-qubit proof operator `A` to `M` qubits along `J : Fin q' ↪ Fin M`, acting as the
identity on all `M - q'` unqueried proof qubits. -/
def liftProofOp {q' M : ℕ} (J : Fin q' ↪ Fin M)
    (A : Matrix (QubitBasis q') (QubitBasis q') ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun p_out p_in =>
    if ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j then
      A (fun a => p_out (J a)) (fun a => p_in (J a))
    else 0

private lemma splitWires_snd_eq_iff {t M : ℕ} (S : Fin t ↪ Fin M)
    (p₁ p₂ : QubitBasis M) :
    ((splitWiresEquiv S).symm p₁).2 = ((splitWiresEquiv S).symm p₂).2 ↔
      ∀ j : Fin M, (∀ s : Fin t, S s ≠ j) → p₁ j = p₂ j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    funext j
    exact h j.1 j.2

lemma liftProofOp_apply_merge {q' M : ℕ} (J : Fin q' ↪ Fin M)
    (A : Matrix (QubitBasis q') (QubitBasis q') ℂ)
    (u₁ u₂ : QubitBasis q') (v₁ v₂ : ComplWires J → Bool) :
    liftProofOp J A (mergeWires J u₁ v₁) (mergeWires J u₂ v₂) =
      if v₁ = v₂ then A u₁ u₂ else 0 := by
  unfold liftProofOp
  rw [Matrix.of_apply]
  have hx : (splitWiresEquiv J).symm (mergeWires J u₁ v₁) = (u₁, v₁) :=
    (splitWiresEquiv J).symm_apply_apply (u₁, v₁)
  have hy : (splitWiresEquiv J).symm (mergeWires J u₂ v₂) = (u₂, v₂) :=
    (splitWiresEquiv J).symm_apply_apply (u₂, v₂)
  have hu₁ : (fun a => mergeWires J u₁ v₁ (J a)) = u₁ := funext (mergeWires_wires J u₁ v₁)
  have hu₂ : (fun a => mergeWires J u₂ v₂ (J a)) = u₂ := funext (mergeWires_wires J u₂ v₂)
  simp only [← splitWires_snd_eq_iff J, hx, hy, hu₁, hu₂]

lemma liftProofOp_one {q' M : ℕ} (J : Fin q' ↪ Fin M) :
    liftProofOp J (1 : Matrix (QubitBasis q') (QubitBasis q') ℂ) = 1 := by
  ext p₁ p₂
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv J).surjective p₁
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv J).surjective p₂
  change liftProofOp J 1 (mergeWires J u₁ v₁) (mergeWires J u₂ v₂) =
    (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ) (mergeWires J u₁ v₁) (mergeWires J u₂ v₂)
  rw [liftProofOp_apply_merge, Matrix.one_apply, Matrix.one_apply]
  simp only [mergeWires_inj]
  by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [hv, hu]

lemma liftProofOp_mul {q' M : ℕ} (J : Fin q' ↪ Fin M)
    (A B : Matrix (QubitBasis q') (QubitBasis q') ℂ) :
    liftProofOp J (A * B) = liftProofOp J A * liftProofOp J B := by
  ext p₁ p₂
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := (splitWiresEquiv J).surjective p₁
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := (splitWiresEquiv J).surjective p₂
  change liftProofOp J (A * B) (mergeWires J u₁ v₁) (mergeWires J u₂ v₂) =
    (liftProofOp J A * liftProofOp J B) (mergeWires J u₁ v₁) (mergeWires J u₂ v₂)
  rw [liftProofOp_apply_merge]
  conv_rhs =>
    rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv J), Fintype.sum_prod_type]
  dsimp only [splitWiresEquiv, Equiv.coe_fn_mk]
  have hinner : ∀ u_m : QubitBasis q',
      (∑ v_m : ComplWires J → Bool,
        liftProofOp J A (mergeWires J u₁ v₁) (mergeWires J u_m v_m) *
          liftProofOp J B (mergeWires J u_m v_m) (mergeWires J u₂ v₂)) =
      if v₁ = v₂ then A u₁ u_m * B u_m u₂ else 0 := by
    intro u_m
    rw [Finset.sum_eq_single v₁
      (fun v_m _ hne => by
        rw [liftProofOp_apply_merge]
        simp [hne.symm])
      (by simp)]
    rw [liftProofOp_apply_merge, liftProofOp_apply_merge]
    by_cases hv : v₁ = v₂ <;> simp [hv]
  simp_rw [hinner]
  by_cases hv : v₁ = v₂
  · simp [hv, Matrix.mul_apply]
  · simp [hv]

lemma liftProofOp_slotKrausOp {q' M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (J : Fin q' ↪ Fin M) (S : Fin q ↪ Fin M) (slot : Fin q ↪ Fin q')
    (hcomp : ∀ s : Fin q, J (slot s) = S s)
    (K : ℕ) (bh : SimHistReg q w L) (flag : Bool) :
    liftProofOp J (slotKrausOp V S slot K bh flag) = roundKrausOp V S K bh flag := by
  ext p_out p_in
  unfold liftProofOp slotKrausOp roundKrausOp
  simp only [Matrix.of_apply, splitWires_snd_eq_iff slot, splitWires_snd_eq_iff S]
  have hcond :
      ((∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j) ∧
       (∀ a : Fin q', (∀ s : Fin q, slot s ≠ a) → p_out (J a) = p_in (J a))) ↔
      (∀ j : Fin M, (∀ s : Fin q, S s ≠ j) → p_out j = p_in j) := by
    constructor
    · rintro ⟨hc1, hc2⟩ j hj
      by_cases hex : ∃ a : Fin q', J a = j
      · rcases hex with ⟨a, rfl⟩
        exact hc2 a fun s hs => hj s (by rw [← hcomp s, hs])
      · exact hc1 j fun a ha => hex ⟨a, ha⟩
    · intro hS
      refine ⟨fun j hj => hS j fun s hs => hj (slot s) (by rw [hcomp s, hs]),
              fun a ha => hS (J a) fun s hs => ha s (J.injective (by rw [hcomp s, hs]))⟩
  have hfst_out : ((splitWiresEquiv slot).symm (fun a => p_out (J a))).1 =
      ((splitWiresEquiv S).symm p_out).1 := by
    funext s; change p_out (J (slot s)) = p_out (S s); rw [hcomp s]
  have hfst_in : ((splitWiresEquiv slot).symm (fun a => p_in (J a))).1 =
      ((splitWiresEquiv S).symm p_in).1 := by
    funext s; change p_in (J (slot s)) = p_in (S s); rw [hcomp s]
  rw [hfst_out, hfst_in]
  by_cases h1 : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h1)]
    by_cases h2 : ∀ a : Fin q', (∀ s : Fin q, slot s ≠ a) → p_out (J a) = p_in (J a)
    · have hS : ∀ j : Fin M, (∀ s : Fin q, S s ≠ j) → p_out j = p_in j := hcond.mp ⟨h1, h2⟩
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h2),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hS)]
    · have hnS : ¬ (∀ j : Fin M, (∀ s : Fin q, S s ≠ j) → p_out j = p_in j) :=
        fun hS => h2 (hcond.mpr hS).2
      rw [ite_eq_right_iff.mpr fun hn => False.elim (h2 hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hnS hn)]
  · have hnS : ¬ (∀ j : Fin M, (∀ s : Fin q, S s ≠ j) → p_out j = p_in j) :=
      fun hS => h1 (hcond.mpr hS).1
    rw [ite_eq_right_iff.mpr fun hn => False.elim (h1 hn),
        ite_eq_right_iff.mpr fun hn => False.elim (hnS hn)]

/-- Sequential `M`-qubit Kraus operator across the first `t ≤ R` verification rounds. -/
noncomputable def multiRoundKrausOp {M q w L R : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool) :
    ∀ (t : ℕ) (_ : t ≤ R), Matrix (QubitBasis M) (QubitBasis M) ℂ
  | 0, _ => 1
  | t + 1, ht =>
      let r : Fin R := ⟨t, ht⟩
      let S_r := pathOfValidDummy (d r) (hd r)
      let K_r := roundEstGroverSteps T S_r (e r)
      roundKrausOp V S_r K_r (bh r) (fl r) *
        multiRoundKrausOp V T d hd e bh fl t (Nat.le_of_lt ht)

lemma liftProofOp_multiRoundSlotOp {M q w L R : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (t : ℕ) (ht : t ≤ R) :
    liftProofOp (selQueryTupleOf T V.hML d hd)
      (multiRoundSlotOp V T V.hML d hd e bh fl t ht) =
    multiRoundKrausOp V T d hd e bh fl t ht := by
  induction t with
  | zero => exact liftProofOp_one _
  | succ t' ih =>
      simp only [multiRoundSlotOp, multiRoundKrausOp]
      rw [liftProofOp_mul, ih (Nat.le_of_lt ht),
        liftProofOp_slotKrausOp V (selQueryTupleOf T V.hML d hd)
          (pathOfValidDummy (d ⟨t', ht⟩) (hd ⟨t', ht⟩))
          (selRoundSlotOf T V.hML d hd ⟨t', ht⟩)
          (selQueryTupleOf_comp_roundSlot T V.hML d hd ⟨t', ht⟩)]

/-- Extract `d : Fin R → QubitBasis (dummyTrialWidth q w L)` from a `verTotalWires` state. -/
def verExtractDummy (M q w L R T : ℕ) (x : QubitBasis (verTotalWires M q w L R T)) :
    Fin R → QubitBasis (dummyTrialWidth q w L) :=
  fun r u => x (vWire M q w L R T (selDummyBlockWire M q w L R T r u))

@[simp]
lemma verExtractDummy_mkVerState {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L)) (c_one out_bit : Bool)
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L) (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    verExtractDummy M q w L R T (mkVerState d c_one out_bit e bh fl u_pf) = d := by
  funext r u
  exact mkVerState_dummyBlock d c_one out_bit e bh fl u_pf r u

/-- Canonical final non-adaptive workspace configuration reached after `verifyTemplate` on branch
parameters `(d, e, bh, fl)`. -/
def mkFinalNAWorkspace (M : ℕ) {q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L)
    (fl : Fin R → Bool) :
    NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T) :=
  decodeNAWorkspaceWires (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T)
    (fun z : Fin (selTotalWires M q w L R T) =>
      mkVerState d false (decide (∀ r : Fin R, fl r = false)) e bh fl
        (zeroQubits (compiledQueryCount M q R)) (vWire M q w L R T z))

private lemma decodeNAVerifyWires_symm_mkFinalNAWorkspace {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L)
    (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    (decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm (mkFinalNAWorkspace M d e bh fl, u_pf) =
    mkVerState d false (decide (∀ r : Fin R, fl r = false)) e bh fl u_pf := by
  funext k
  dsimp only [decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk, mkFinalNAWorkspace]
  by_cases h : k.val < selTotalWires M q w L R T
  · have h' : k.val < compiledQueryCount M q R * L + 1 + compiledWorkspaceWidth M q w L R T := h
    simp only [h', ↓reduceDIte]
    have hinv := (decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm_apply_apply
      (fun z : Fin (selTotalWires M q w L R T) =>
        mkVerState d false (decide (∀ r : Fin R, fl r = false)) e bh fl
          (zeroQubits (compiledQueryCount M q R)) (vWire M q w L R T z))
    change (decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm
      ((decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
        (compiledWorkspaceWidth M q w L R T)) _) ⟨k.val, h'⟩ = _
    rw [hinv]
    dsimp [vWire, mkVerState]
    simp only [h, ↓reduceDIte]
    rfl
  · have h' : ¬ (k.val < compiledQueryCount M q R * L + 1 + compiledWorkspaceWidth M q w L R T) := h
    simp only [h', ↓reduceDIte]
    dsimp [mkVerState]
    simp only [h, ↓reduceDIte]

private lemma decodeNAVerifyWires_symm_eq_mkVerState_iff {M q w L R T : ℕ}
    (ws : NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T))
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L)
    (fl : Fin R → Bool)
    (u_pf : QubitBasis (compiledQueryCount M q R)) :
    (decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm (ws, u_pf) =
      mkVerState d false (decide (∀ r : Fin R, fl r = false)) e bh fl u_pf ↔
    ws = mkFinalNAWorkspace M d e bh fl := by
  constructor
  · intro h
    rw [← decodeNAVerifyWires_symm_mkFinalNAWorkspace d e bh fl u_pf] at h
    exact congrArg Prod.fst ((decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm.injective h)
  · rintro rfl
    exact decodeNAVerifyWires_symm_mkFinalNAWorkspace d e bh fl u_pf

private lemma mkFinalNAWorkspace_out {M q w L R T : ℕ}
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin R → SimHistReg q w L)
    (fl : Fin R → Bool) :
    (mkFinalNAWorkspace M d e bh fl).2.1 = decide (∀ r : Fin R, fl r = false) := by
  dsimp [mkFinalNAWorkspace, decodeNAWorkspaceWires]
  exact mkVerState_naOut d false (decide (∀ r : Fin R, fl r = false)) e bh fl
    (zeroQubits (compiledQueryCount M q R))

private lemma mkFinalNAWorkspace_inj {M q w L R T : ℕ}
    {d₁ d₂ : Fin R → QubitBasis (dummyTrialWidth q w L)}
    {e₁ e₂ : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L)}
    {bh₁ bh₂ : Fin R → SimHistReg q w L}
    {fl₁ fl₂ : Fin R → Bool}
    (h : mkFinalNAWorkspace M d₁ e₁ bh₁ fl₁ = mkFinalNAWorkspace M d₂ e₂ bh₂ fl₂) :
    d₁ = d₂ ∧ e₁ = e₂ ∧ bh₁ = bh₂ ∧ fl₁ = fl₂ := by
  have hver : mkVerState d₁ false (decide (∀ r : Fin R, fl₁ r = false)) e₁ bh₁ fl₁
        (zeroQubits (compiledQueryCount M q R)) =
      mkVerState d₂ false (decide (∀ r : Fin R, fl₂ r = false)) e₂ bh₂ fl₂
        (zeroQubits (compiledQueryCount M q R)) := by
    rw [← decodeNAVerifyWires_symm_mkFinalNAWorkspace,
      ← decodeNAVerifyWires_symm_mkFinalNAWorkspace, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [verExtractDummy_mkVerState] using congrArg (verExtractDummy M q w L R T) hver
  · simpa using congrArg (verExtractEst M q w L R T) hver
  · simpa using congrArg (verExtractSimHist M q w L R T) hver
  · simpa using congrArg (verExtractFlag M q w L R T) hver

private lemma decodeNAVerifyWires_symm_selFinalBits {M q w L R T : ℕ}
    (hML : M ≤ 2 ^ L)
    (d : Fin R → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin R, ValidDummyOutcome M (d r))
    (u_in : QubitBasis (compiledQueryCount M q R)) :
    (decodeNAVerifyWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm
      (decodeNAWorkspaceWires (compiledQueryCount M q R) L
        (compiledWorkspaceWidth M q w L R T) (selFinalBits M q w L R T d), u_in) =
    mkVerState d false false
      (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
      (fun _ => initSimHist q w L) (fun _ => false) u_in := by
  have hp := selFinalBits_props T rfl hML d hd
  funext k
  dsimp only [decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk]
  by_cases hsel : k.val < selTotalWires M q w L R T
  · have hsel' : k.val < compiledQueryCount M q R * L + 1 + compiledWorkspaceWidth M q w L R T :=
      hsel
    simp only [hsel', ↓reduceDIte]
    have hinv := (decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm_apply_apply (selFinalBits M q w L R T d)
    change (decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
      (compiledWorkspaceWidth M q w L R T)).symm
      ((decodeNAWorkspaceWiresEquiv (compiledQueryCount M q R) L
        (compiledWorkspaceWidth M q w L R T)) (selFinalBits M q w L R T d)) ⟨k.val, hsel'⟩ = _
    rw [hinv]
    let z : Fin (selTotalWires M q w L R T) := ⟨k.val, hsel⟩
    change selFinalBits M q w L R T d z =
      mkVerState d false false
        (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
        (fun _ => initSimHist q w L) (fun _ => false) u_in (vWire M q w L R T z)
    by_cases c1 : z.val < offNAOut M q L R
    · dsimp [mkVerState, vWire]; simp [c1]
    · by_cases c2 : z.val = offNAOut M q L R
      · have hz : z = selNAOutWire M q w L R T := Fin.ext c2
        rw [hz, hp.2.2.2.2.1, mkVerState_naOut]
      · by_cases c3 : z.val = offCtrlConsts M q L R
        · have hz : z = selOneWire M q w L R T := Fin.ext c3
          rw [hz, hp.2.2.2.2.2.1, mkVerState_one]
        · by_cases c4 : z.val < offSelDummy M q L R
          · have hcval : z.val = offCtrlConsts M q L R + 1 := by
              unfold offSelDummy offCtrlConsts at *; omega
            have hz : z = selCtrlScratchWire M q w L R T := Fin.ext hcval
            rw [hz, hp.2.2.2.2.2.2.1, mkVerState_ctrlScratch]
          · by_cases c5 : z.val < offDedup M q w L R
            · let m := z.val - offSelDummy M q L R
              have hm : m < R * dummyTrialWidth q w L := by unfold offDedup at c5; omega
              have hdw : 0 < dummyTrialWidth q w L := by unfold dummyTrialWidth; omega
              let r : Fin R := ⟨m / dummyTrialWidth q w L, (Nat.div_lt_iff_lt_mul hdw).mpr hm⟩
              let u : Fin (dummyTrialWidth q w L) := ⟨m % dummyTrialWidth q w L, Nat.mod_lt m hdw⟩
              have hz : z = selDummyBlockWire M q w L R T r u := by
                apply Fin.ext
                have hdm := Nat.div_add_mod' m (dummyTrialWidth q w L)
                change z.val = offSelDummy M q L R + (r.val * dummyTrialWidth q w L + u.val)
                dsimp [r, u, m] at *; omega
              rw [hz, hp.1 r u, mkVerState_dummyBlock]
            · have hge : offDedup M q w L R ≤ z.val := Nat.le_of_not_lt c5
              rw [hp.2.2.2.2.2.2.2 z hge]
              have hzv : z.val < selTotalWires M q w L R T := z.isLt
              dsimp [mkVerState, vWire]
              simp only [hzv, c1, c2, c3, c4, c5, ↓reduceDIte, ↓reduceIte]
              by_cases c6 : z.val < offEstDummy M q w L R
              · simp [c6]
              · by_cases c7 : z.val < offRoundSim M q w L R T
                · simp [c6, c7, zeroQubits]
                · by_cases c8 : z.val < offVerifyScr M q w L R T
                  · simp only [c6, c7, c8, ↓reduceDIte]
                    by_cases c9 : (z.val - offRoundSim M q w L R T) % roundSimWidth q w L <
                        simActiveWidth q w L
                    · simp only [c9, ↓reduceDIte]
                      dsimp [encodeSimActiveWires, initSimHist, initAdaptiveWorkspace, zeroQubits]
                      split_ifs <;> rfl
                    · simp [c9]
                  · simp [c6, c7, c8]
  · have hsel' : ¬ (k.val < compiledQueryCount M q R * L + 1 + compiledWorkspaceWidth M q w L R T) :=
      hsel
    simp only [hsel', ↓reduceDIte]
    dsimp [mkVerState]
    simp only [hsel, ↓reduceDIte]

/-- Subtype of valid single-round dummy-trial outcomes together with the full branch tuple
`(d, e, bh, fl)` indexing nonzero final workspace states of `compileNonAdaptive R T V`. -/
noncomputable instance instDecidableValidDummyOutcome {M q w L : ℕ}
    (d : QubitBasis (dummyTrialWidth q w L)) : Decidable (ValidDummyOutcome M d) :=
  Classical.propDecidable _

abbrev ValidDummyTrial (M q w L : ℕ) : Type :=
  {d : QubitBasis (dummyTrialWidth q w L) // ValidDummyOutcome M d}

abbrev CompiledBranchIdx (M q w L R T : ℕ) : Type :=
  (Fin R → ValidDummyTrial M q w L) ×
  (Fin R → Fin T → QubitBasis (dummyTrialWidth q w L)) ×
  (Fin R → SimHistReg q w L) ×
  (Fin R → Bool)

def mkBranchWorkspace {M q w L R T : ℕ} (b : CompiledBranchIdx M q w L R T) :
    NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T) :=
  mkFinalNAWorkspace M (fun r => (b.1 r).1) b.2.1 b.2.2.1 b.2.2.2

lemma mkBranchWorkspace_injective (M q w L R T : ℕ) :
    Function.Injective (@mkBranchWorkspace M q w L R T) := by
  intro ⟨d₁, e₁, bh₁, fl₁⟩ ⟨d₂, e₂, bh₂, fl₂⟩ h
  rcases mkFinalNAWorkspace_inj h with ⟨hd, rfl, rfl, rfl⟩
  have hd_eq : d₁ = d₂ := funext fun r => Subtype.ext (congrFun hd r)
  subst hd_eq
  rfl

private lemma dite_true_val {P : Prop} [Decidable P] {α : Type*} (hP : P) (f : P → α) (b : α) :
    (if h : P then f h else b) = f hP := by
  split_ifs; rfl

/-- Exact matrix evaluation of `naOutcomeOp (compileNonAdaptive R T V) J accept`:
`naOutcomeOp` vanishes on every workspace state outside `Set.range mkBranchWorkspace`, and on
`mkBranchWorkspace (d, e, bh, fl)` it enforces `selQueryTupleOf = J` and
`decide (∀ r, fl r = false) = accept` and acts on the `M`-qubit proof by `multiRoundKrausOp`. -/
theorem naOutcomeOp_compileNonAdaptive {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (J : Fin (compiledQueryCount M q R) ↪ Fin M) (accept : Bool)
    (ws_out : NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T))
    (p_out p_in : QubitBasis M) :
    ((∀ b : CompiledBranchIdx M q w L R T, ws_out ≠ mkBranchWorkspace b) →
      naOutcomeOp (compileNonAdaptive R T V) J accept (ws_out, p_out) p_in = 0) ∧
    (∀ b : CompiledBranchIdx M q w L R T,
      naOutcomeOp (compileNonAdaptive R T V) J accept (mkBranchWorkspace b, p_out) p_in =
        if selQueryTupleOf T V.hML (fun r => (b.1 r).1) (fun r => (b.1 r).2) = J ∧
           decide (∀ r : Fin R, b.2.2.2 r = false) = accept then
          ((∏ r : Fin R, dummyTrialAmp V (b.1 r).1) *
            (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (b.2.1 r j))) *
            multiRoundKrausOp V T (fun r => (b.1 r).1) (fun r => (b.1 r).2)
              b.2.1 b.2.2.1 b.2.2.2 R (le_refl R) p_out p_in
        else 0) := by
  let q' := compiledQueryCount M q R
  let w' := compiledWorkspaceWidth M q w L R T
  let V_NA := compileNonAdaptive R T V
  let e_ws := decodeNAWorkspaceWiresEquiv q' L w'
  let e_ver := decodeNAVerifyWiresEquiv q' L w'
  have hSJ : ∀ (ws_m : NAWorkspace q' L w') (pm : QubitBasis M),
      ((((naTupleProj q' L w' J * V_NA.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' L w') M)) (ws_m, pm) p_in =
      let x_m := e_ws.symm ws_m
      let d_m : Fin R → QubitBasis (dummyTrialWidth q w L) :=
        fun r u => x_m (selDummyBlockWire M q w L R T r u)
      if pm = p_in then
        if hd_m : ∀ r : Fin R, ValidDummyOutcome M (d_m r) then
          if ws_m = e_ws (selFinalBits M q w L R T d_m) ∧
             selQueryTupleOf T V.hML d_m hd_m = J then
            ∏ r : Fin R, dummyTrialAmp V (d_m r)
          else 0
        else 0
      else 0 := by
    intro ws_m pm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (initNAWorkspace q' L w')
      (fun w₀ _ hw₀ => Finset.sum_eq_zero fun q₀ _ => by simp [workspaceInitEmbed, hw₀])
      (by simp)]
    rw [Finset.sum_eq_single p_in
      (fun q₀ _ hq₀ => by simp [workspaceInitEmbed, hq₀])
      (by simp)]
    simp only [workspaceInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one,
      Matrix.kroneckerMap_apply, Matrix.one_apply, naTupleProj, naRawTupleProj,
      Matrix.diagonal_mul]
    have hinit : e_ws.symm (initNAWorkspace q' L w') = zeroQubits (selTotalWires M q w L R T) := by
      apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
    have hsel_entry : V_NA.selectUnitary ws_m (initNAWorkspace q' L w') =
        evalTemplateCircuit V (selectTemplate M q w L R T)
          (e_ws.symm ws_m) (zeroQubits (selTotalWires M q w L R T)) := by
      change (Matrix.reindex e_ws e_ws (evalTemplateCircuit V (selectTemplate M q w L R T)))
          ws_m (initNAWorkspace q' L w') = _
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hinit]
    rw [hsel_entry, evalTemplateCircuit_selectTemplate V hvalid (e_ws.symm ws_m)]
    dsimp only
    let x_m := e_ws.symm ws_m
    let d_m : Fin R → QubitBasis (dummyTrialWidth q w L) :=
      fun r u => x_m (selDummyBlockWire M q w L R T r u)
    by_cases hpm : pm = p_in
    · subst hpm
      simp only [↓reduceIte, mul_one]
      by_cases hd_m : ∀ r : Fin R, ValidDummyOutcome M (d_m r)
      · rw [dite_true_val hd_m]
        by_cases hx_eq : x_m = selFinalBits M q w L R T d_m
        · have hws_eq : ws_m = e_ws (selFinalBits M q w L R T d_m) := by
            rw [← hx_eq]; exact (e_ws.apply_symm_apply ws_m).symm
          have hws1 : ws_m.1 =
              fun a => natToBitVec L ((selQueryTupleOf T V.hML d_m hd_m) a).val := by
            rw [hws_eq]; exact selFinalBits_naQuery_eq T V.hML d_m hd_m
          have hJ_iff : (ws_m.1 = fun a => natToBitVec L (J a).val) ↔
              selQueryTupleOf T V.hML d_m hd_m = J := by
            rw [hws1]
            constructor
            · intro hfn
              ext a
              have ha := congrArg bitVecToNat (congrFun hfn a)
              rw [bitVecToNat_natToBitVec
                    (Nat.lt_of_lt_of_le ((selQueryTupleOf T V.hML d_m hd_m) a).isLt V.hML),
                  bitVecToNat_natToBitVec
                    (Nat.lt_of_lt_of_le (J a).isLt V.hML)] at ha
              exact ha
            · rintro rfl; rfl
          change (if ws_m.1 = fun a => natToBitVec L (J a).val then (1 : ℂ) else 0) *
              (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
                  x_m = selFinalBits M q w L R T d_m then
                ∏ r : Fin R, dummyTrialAmp V (d_m r)
               else 0) =
            if ws_m = e_ws (selFinalBits M q w L R T d_m) ∧
               selQueryTupleOf T V.hML d_m hd_m = J then
              ∏ r : Fin R, dummyTrialAmp V (d_m r)
            else 0
          have h2_eq : (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
                x_m = selFinalBits M q w L R T d_m then
              ∏ r : Fin R, dummyTrialAmp V (d_m r) else 0) =
              ∏ r : Fin R, dummyTrialAmp V (d_m r) :=
            ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨hd_m, hx_eq⟩)
          rw [h2_eq]
          by_cases hJ : selQueryTupleOf T V.hML d_m hd_m = J
          · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hJ_iff.mpr hJ)), one_mul,
                ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨hws_eq, hJ⟩)]
          · rw [ite_eq_right_iff.mpr fun hn => False.elim (hJ (hJ_iff.mp hn)), zero_mul,
                ite_eq_right_iff.mpr fun hn => False.elim (hJ hn.2)]
        · have hws_ne : ws_m ≠ e_ws (selFinalBits M q w L R T d_m) :=
            fun hw => hx_eq (by dsimp [x_m]; rw [hw, e_ws.symm_apply_apply])
          have h2_zero : (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
                x_m = selFinalBits M q w L R T d_m then
              ∏ r : Fin R, dummyTrialAmp V (d_m r) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hn => False.elim (hx_eq hn.2)
          change (if ws_m.1 = fun a => natToBitVec L (J a).val then (1 : ℂ) else 0) *
              (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
                  x_m = selFinalBits M q w L R T d_m then
                ∏ r : Fin R, dummyTrialAmp V (d_m r) else 0) =
            if ws_m = e_ws (selFinalBits M q w L R T d_m) ∧
               selQueryTupleOf T V.hML d_m hd_m = J then _ else 0
          rw [h2_zero, mul_zero, ite_eq_right_iff.mpr fun hn => False.elim (hws_ne hn.1)]
      · rw [dite_eq_right_iff.mpr fun h => False.elim (hd_m h)]
        have h2_zero : (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
              x_m = selFinalBits M q w L R T d_m then
            ∏ r : Fin R, dummyTrialAmp V (d_m r) else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc => False.elim (hd_m hc.1)
        change (if ws_m.1 = fun a => natToBitVec L (J a).val then (1 : ℂ) else 0) *
            (if (∀ r : Fin R, ValidDummyOutcome M (d_m r)) ∧
                x_m = selFinalBits M q w L R T d_m then
              ∏ r : Fin R, dummyTrialAmp V (d_m r) else 0) = 0
        rw [h2_zero, mul_zero]
    · simp only [hpm, ↓reduceIte, mul_zero]
  have hmain : ∀ ws₀ : NAWorkspace q' L w',
      naOutcomeOp V_NA J accept (ws₀, p_out) p_in =
        if ws₀.2.1 = accept then
          ∑ ws_m : NAWorkspace q' L w',
            embedLocalOp J V_NA.verifyUnitary (ws₀, p_out) (ws_m, p_in) *
              ((((naTupleProj q' L w' J * V_NA.selectUnitary) ⊗ₖ
                  (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
                workspaceInitEmbed (initNAWorkspace q' L w') M)) (ws_m, p_in) p_in
        else 0 := by
    intro ws₀
    change ((((naOutProj q' L w' accept) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        embedLocalOp J V_NA.verifyUnitary) *
      (((naTupleProj q' L w' J * V_NA.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        workspaceInitEmbed (initNAWorkspace q' L w') M)) (ws₀, p_out) p_in = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hleft : ∀ (ws_m : NAWorkspace q' L w') (pm : QubitBasis M),
        (((naOutProj q' L w' accept) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
          embedLocalOp J V_NA.verifyUnitary) (ws₀, p_out) (ws_m, pm) =
        if ws₀.2.1 = accept then
          embedLocalOp J V_NA.verifyUnitary (ws₀, p_out) (ws_m, pm)
        else 0 := by
      intro ws_m pm
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ws₀
        (fun w₁ _ hw₁ => Finset.sum_eq_zero fun q₁ _ => by
          simp [Matrix.kroneckerMap_apply, naOutProj, hw₁.symm])
        (by simp)]
      rw [Finset.sum_eq_single p_out
        (fun q₁ _ hq₁ => by
          simp [Matrix.kroneckerMap_apply, hq₁.symm])
        (by simp)]
      simp only [Matrix.kroneckerMap_apply, naOutProj, Matrix.diagonal_apply, ↓reduceIte,
        Matrix.one_apply, mul_one]
      by_cases ha : ws₀.2.1 = accept <;> simp [ha]
    simp_rw [hleft]
    by_cases ha : ws₀.2.1 = accept
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_congr rfl fun ws_m _ => ?_
      rw [Finset.sum_eq_single p_in
        (fun pm _ hpm => by
          rw [hSJ ws_m pm]
          dsimp only
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hpm hn), mul_zero])
        (by simp)]
    · simp [ha]
  have hver_eval : ∀ (ws₀ : NAWorkspace q' L w')
      (d : Fin R → QubitBasis (dummyTrialWidth q w L))
      (hd : ∀ r : Fin R, ValidDummyOutcome M (d r)),
      embedLocalOp J V_NA.verifyUnitary (ws₀, p_out) (e_ws (selFinalBits M q w L R T d), p_in) =
        let x_ver := e_ver.symm (ws₀, fun a => p_out (J a))
        let e_x := verExtractEst M q w L R T x_ver
        let bh_x := verExtractSimHist M q w L R T x_ver
        let fl_x := verExtractFlag M q w L R T x_ver
        if ws₀ = mkFinalNAWorkspace M d e_x bh_x fl_x then
          (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e_x r j)) *
            liftProofOp J (multiRoundSlotOp V T V.hML d hd e_x bh_x fl_x R (le_refl R)) p_out p_in
        else 0 := by
    intro ws₀ d hd
    unfold embedLocalOp liftProofOp
    simp only [Matrix.of_apply]
    have hV_ver : V_NA.verifyUnitary (ws₀, fun a => p_out (J a))
        (e_ws (selFinalBits M q w L R T d), fun a => p_in (J a)) =
      evalTemplateCircuit V (verifyTemplate M q w L R T)
        (e_ver.symm (ws₀, fun a => p_out (J a)))
        (mkVerState d false false
          (fun (_ : Fin R) (_ : Fin T) => zeroQubits (dummyTrialWidth q w L))
          (fun _ => initSimHist q w L) (fun _ => false) (fun a => p_in (J a))) := by
      change (Matrix.reindex e_ver e_ver (evalTemplateCircuit V (verifyTemplate M q w L R T)))
          (ws₀, fun a => p_out (J a)) (e_ws (selFinalBits M q w L R T d), fun a => p_in (J a)) = _
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
      exact decodeNAVerifyWires_symm_selFinalBits V.hML d hd (fun a => p_in (J a))
    rw [hV_ver, evalTemplateCircuit_verifyTemplate V d hd (fun a => p_in (J a))
      (e_ver.symm (ws₀, fun a => p_out (J a)))]
    let x_ver := e_ver.symm (ws₀, fun a => p_out (J a))
    let e_x := verExtractEst M q w L R T x_ver
    let bh_x := verExtractSimHist M q w L R T x_ver
    let fl_x := verExtractFlag M q w L R T x_ver
    have hu_x : verExtractProof M q w L R T x_ver = (fun a => p_out (J a)) := by
      funext a
      dsimp [verExtractProof, x_ver, e_ver, decodeNAVerifyWiresEquiv, verProofWire]
      have hnot : ¬ (selTotalWires M q w L R T + a.val < q' * L + 1 + w') := by
        change ¬ (selTotalWires M q w L R T + a.val < selTotalWires M q w L R T); omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg (fun idx => p_out (J idx))
        (Fin.ext (Nat.add_sub_cancel_left (selTotalWires M q w L R T) a.val))
    have hx_iff : x_ver = mkVerState d false (decide (∀ r : Fin R, fl_x r = false)) e_x bh_x fl_x
          (verExtractProof M q w L R T x_ver) ↔
        ws₀ = mkFinalNAWorkspace M d e_x bh_x fl_x := by
      rw [hu_x]
      exact decodeNAVerifyWires_symm_eq_mkVerState_iff ws₀ d e_x bh_x fl_x (fun a => p_out (J a))
    change (if ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j then
        if x_ver = mkVerState d false (decide (∀ r : Fin R, fl_x r = false)) e_x bh_x fl_x
            (verExtractProof M q w L R T x_ver) then
          (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e_x r j)) *
            multiRoundSlotOp V T V.hML d hd e_x bh_x fl_x R (le_refl R)
              (verExtractProof M q w L R T x_ver) (fun a => p_in (J a))
        else 0
      else 0) =
      if ws₀ = mkFinalNAWorkspace M d e_x bh_x fl_x then
        (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e_x r j)) *
          (if ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j then
            multiRoundSlotOp V T V.hML d hd e_x bh_x fl_x R (le_refl R)
              (fun a => p_out (J a)) (fun a => p_in (J a))
           else 0)
      else 0
    by_cases hcompl : ∀ j : Fin M, (∀ a : Fin q', J a ≠ j) → p_out j = p_in j
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
      by_cases hws : ws₀ = mkFinalNAWorkspace M d e_x bh_x fl_x
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hx_iff.mpr hws)),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hws), hu_x]
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hws (hx_iff.mp hn)),
            ite_eq_right_iff.mpr fun hn => False.elim (hws hn)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn), mul_zero]
      by_cases hws : ws₀ = mkFinalNAWorkspace M d e_x bh_x fl_x <;> simp [hws]
  constructor
  · intro hnotin
    rw [hmain ws_out]
    by_cases ha : ws_out.2.1 = accept
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun ws_m _ => ?_
      rw [hSJ ws_m p_in]
      dsimp only
      simp only [↓reduceIte]
      let x_m := e_ws.symm ws_m
      let d_m : Fin R → QubitBasis (dummyTrialWidth q w L) :=
        fun r u => x_m (selDummyBlockWire M q w L R T r u)
      by_cases hd_m : ∀ r : Fin R, ValidDummyOutcome M (d_m r)
      · rw [dite_true_val hd_m]
        by_cases hws_m : ws_m = e_ws (selFinalBits M q w L R T d_m) ∧
            selQueryTupleOf T V.hML d_m hd_m = J
        · have hemb : embedLocalOp J V_NA.verifyUnitary (ws_out, p_out) (ws_m, p_in) =
              embedLocalOp J V_NA.verifyUnitary (ws_out, p_out)
                (e_ws (selFinalBits M q w L R T d_m), p_in) := by rw [hws_m.1]
          rw [hemb, hver_eval ws_out d_m hd_m]
          dsimp only
          let x_ver := e_ver.symm (ws_out, fun a => p_out (J a))
          let b₀ : CompiledBranchIdx M q w L R T :=
            (fun r => ⟨d_m r, hd_m r⟩, verExtractEst M q w L R T x_ver,
              verExtractSimHist M q w L R T x_ver, verExtractFlag M q w L R T x_ver)
          have hne : ws_out ≠ mkFinalNAWorkspace M d_m
              (verExtractEst M q w L R T x_ver)
              (verExtractSimHist M q w L R T x_ver)
              (verExtractFlag M q w L R T x_ver) := hnotin b₀
          rw [ite_eq_right_iff.mpr fun hn => False.elim (hne hn), zero_mul]
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (hws_m hn), mul_zero]
      · rw [dite_eq_right_iff.mpr fun h => False.elim (hd_m h), mul_zero]
    · simp [ha]
  · rintro ⟨d, e, bh, fl⟩
    let d_raw : Fin R → QubitBasis (dummyTrialWidth q w L) := fun r => (d r).1
    have hd : ∀ r : Fin R, ValidDummyOutcome M (d_raw r) := fun r => (d r).2
    change naOutcomeOp V_NA J accept (mkFinalNAWorkspace M d_raw e bh fl, p_out) p_in =
      if selQueryTupleOf T V.hML d_raw hd = J ∧
         decide (∀ r : Fin R, fl r = false) = accept then
        ((∏ r : Fin R, dummyTrialAmp V (d_raw r)) *
          (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (e r j))) *
          multiRoundKrausOp V T d_raw hd e bh fl R (le_refl R) p_out p_in
      else 0
    rw [hmain (mkFinalNAWorkspace M d_raw e bh fl), mkFinalNAWorkspace_out]
    by_cases hout : decide (∀ r : Fin R, fl r = false) = accept
    · simp only [hout, ↓reduceIte, and_true]
      let ws_t := e_ws (selFinalBits M q w L R T d_raw)
      rw [Finset.sum_eq_single ws_t
        (fun ws_m _ hne => by
          rw [hSJ ws_m p_in]
          dsimp only
          simp only [↓reduceIte]
          let x_m := e_ws.symm ws_m
          let d_m : Fin R → QubitBasis (dummyTrialWidth q w L) :=
            fun r u => x_m (selDummyBlockWire M q w L R T r u)
          by_cases hd_m : ∀ r : Fin R, ValidDummyOutcome M (d_m r)
          · rw [dite_true_val hd_m]
            by_cases hws_m : ws_m = e_ws (selFinalBits M q w L R T d_m) ∧
                selQueryTupleOf T V.hML d_m hd_m = J
            · have hemb : embedLocalOp J V_NA.verifyUnitary
                  (mkFinalNAWorkspace M d_raw e bh fl, p_out) (ws_m, p_in) =
                  embedLocalOp J V_NA.verifyUnitary
                    (mkFinalNAWorkspace M d_raw e bh fl, p_out)
                    (e_ws (selFinalBits M q w L R T d_m), p_in) := by rw [hws_m.1]
              rw [hemb, hver_eval (mkFinalNAWorkspace M d_raw e bh fl) d_m hd_m]
              dsimp only
              have hne_ws : mkFinalNAWorkspace M d_raw e bh fl ≠
                  mkFinalNAWorkspace M d_m
                    (verExtractEst M q w L R T
                      (e_ver.symm (mkFinalNAWorkspace M d_raw e bh fl, fun a => p_out (J a))))
                    (verExtractSimHist M q w L R T
                      (e_ver.symm (mkFinalNAWorkspace M d_raw e bh fl, fun a => p_out (J a))))
                    (verExtractFlag M q w L R T
                      (e_ver.symm (mkFinalNAWorkspace M d_raw e bh fl, fun a => p_out (J a)))) := by
                intro heq
                have hd_eq := (mkFinalNAWorkspace_inj heq).1
                apply hne
                rw [hws_m.1, ← hd_eq]
              rw [ite_eq_right_iff.mpr fun hn => False.elim (hne_ws hn), zero_mul]
            · rw [ite_eq_right_iff.mpr fun hn => False.elim (hws_m hn), mul_zero]
          · rw [dite_eq_right_iff.mpr fun h => False.elim (hd_m h), mul_zero])
        (by simp)]
      rw [hSJ ws_t p_in, hver_eval (mkFinalNAWorkspace M d_raw e bh fl) d_raw hd]
      dsimp only
      have hdm_eq : (fun (r : Fin R) (u : Fin (dummyTrialWidth q w L)) =>
          (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u)) = d_raw := by
        funext r u
        dsimp [ws_t]
        rw [e_ws.symm_apply_apply]
        exact (selFinalBits_props T rfl V.hML d_raw hd).1 r u
      have hxver_eq : e_ver.symm (mkFinalNAWorkspace M d_raw e bh fl, fun a => p_out (J a)) =
          mkVerState d_raw false (decide (∀ r : Fin R, fl r = false)) e bh fl
            (fun a => p_out (J a)) :=
        decodeNAVerifyWires_symm_mkFinalNAWorkspace d_raw e bh fl (fun a => p_out (J a))
      rw [hxver_eq]
      simp only [verExtractEst_mkVerState, verExtractSimHist_mkVerState, verExtractFlag_mkVerState,
        ↓reduceIte]
      have hSJ_val :
          (if hd_m : ∀ r : Fin R, ValidDummyOutcome M
              ((fun r u => (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u)) r) then
            if ws_t = e_ws (selFinalBits M q w L R T
                (fun r u => (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u))) ∧
               selQueryTupleOf T V.hML
                (fun r u => (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u)) hd_m = J then
              ∏ r : Fin R, dummyTrialAmp V
                ((fun r u => (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u)) r)
            else 0
          else 0) =
          if selQueryTupleOf T V.hML d_raw hd = J then
            ∏ r : Fin R, dummyTrialAmp V (d_raw r)
          else 0 := by
        have hdm_r : ∀ r : Fin R,
            (fun u => (e_ws.symm ws_t) (selDummyBlockWire M q w L R T r u)) = d_raw r :=
          congrFun hdm_eq
        revert hd
        simp only [hdm_r, hdm_eq]
        intro hd
        rw [dite_true_val hd]
        have hws_t : ws_t = e_ws (selFinalBits M q w L R T d_raw) := rfl
        simp [hws_t]
      rw [hSJ_val]
      by_cases hJ : selQueryTupleOf T V.hML d_raw hd = J
      · subst hJ
        simp only [↓reduceIte]
        rw [liftProofOp_multiRoundSlotOp V T d_raw hd e bh fl R (le_refl R)]
        ring
      · simp [hJ]
    · simp [hout]

/-- Reduced `M`-qubit post-measurement witness CP map of a non-adaptive verifier `V_NA` conditioned
on output `accept : Bool`. -/
noncomputable def compiledOutcomeMap {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L') (accept : Bool)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  ∑ J : Fin q' ↪ Fin M,
    partialTraceNAWorkspace (naOutcomeOp V_NA J accept * ξ * (naOutcomeOp V_NA J accept)ᴴ)

private lemma trace_partialTraceNAWorkspace_conj {M q' w' L' : ℕ}
    (A : Matrix (NAWorkspace q' L' w' × QubitBasis M) (QubitBasis M) ℂ)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    (partialTraceNAWorkspace (A * ξ * Aᴴ)).trace = (Aᴴ * A * ξ).trace := by
  have hcyc : (Aᴴ * A * ξ).trace = (A * ξ * Aᴴ).trace := by
    rw [Matrix.mul_assoc Aᴴ A ξ, Matrix.trace_mul_comm Aᴴ (A * ξ), Matrix.mul_assoc A ξ Aᴴ]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceNAWorkspace, Matrix.of_apply]
  rw [Finset.sum_comm]
  symm
  exact Fintype.sum_prod_type fun wp : NAWorkspace q' L' w' × QubitBasis M =>
    (A * ξ * Aᴴ) wp wp

lemma acceptProbNA_eq_trace_compiledOutcomeMap {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    V_NA.acceptProbNA ξ = (compiledOutcomeMap V_NA true ξ).trace.re := by
  unfold NonAdaptiveQPCPVerifier.acceptProbNA compiledOutcomeMap
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [trace_partialTraceNAWorkspace_conj]

lemma rejectProbNA_eq_trace_compiledOutcomeMap {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    V_NA.rejectProbNA ξ = (compiledOutcomeMap V_NA false ξ).trace.re := by
  unfold NonAdaptiveQPCPVerifier.rejectProbNA compiledOutcomeMap
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [trace_partialTraceNAWorkspace_conj]

lemma outputWitnessState_eq_add_compiledOutcomeMap {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    V_NA.outputWitnessState ξ =
      compiledOutcomeMap V_NA true ξ + compiledOutcomeMap V_NA false ξ := by
  unfold NonAdaptiveQPCPVerifier.outputWitnessState compiledOutcomeMap
  rw [Finset.sum_add_distrib]

private lemma finset_sum_psd_ver {ι α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma compiledOutcomeMap_posSemidef {M q' w' L' : ℕ}
    (V_NA : NonAdaptiveQPCPVerifier M q' w' L') (accept : Bool)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : ξ.PosSemidef) :
    (compiledOutcomeMap V_NA accept ξ).PosSemidef := by
  unfold compiledOutcomeMap
  refine finset_sum_psd_ver Finset.univ _ fun J _ => ?_
  let ρ := naOutcomeOp V_NA J accept * ξ * (naOutcomeOp V_NA J accept)ᴴ
  have hρ : ρ.PosSemidef := by
    simpa [ρ] using hξ.conjTranspose_mul_mul_same (naOutcomeOp V_NA J accept)ᴴ
  let slice (ws : NAWorkspace q' L' w') :
      Matrix (QubitBasis M) (NAWorkspace q' L' w' × QubitBasis M) ℂ :=
    Matrix.of fun p wy => if wy.1 = ws ∧ wy.2 = p then 1 else 0
  have hpt : partialTraceNAWorkspace ρ =
      ∑ ws : NAWorkspace q' L' w', slice ws * ρ * (slice ws)ᴴ := by
    ext p₁ p₂
    rw [partialTraceNAWorkspace, Matrix.of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ws _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ws
      (fun w₂ _ hw₂ => Finset.sum_eq_zero fun q₂ _ => by
        simp [slice, Matrix.conjTranspose_apply, hw₂])
      (by simp)]
    rw [Finset.sum_eq_single p₂
      (fun q₂ _ hq₂ => by simp [slice, Matrix.conjTranspose_apply, hq₂])
      (by simp)]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ws
      (fun w₁ _ hw₁ => Finset.sum_eq_zero fun q₁ _ => by simp [slice, hw₁])
      (by simp)]
    rw [Finset.sum_eq_single p₁
      (fun q₁ _ hq₁ => by simp [slice, hq₁])
      (by simp)]
    simp [slice, Matrix.conjTranspose_apply]
  rw [hpt]
  refine finset_sum_psd_ver Finset.univ _ fun ws _ => ?_
  simpa using hρ.conjTranspose_mul_mul_same (slice ws)ᴴ

lemma compiledOutcomeMap_compileNonAdaptive {M q w L R T : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (accept : Bool) (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    compiledOutcomeMap (compileNonAdaptive R T V) accept ξ =
      ∑ b : CompiledBranchIdx M q w L R T,
        if decide (∀ r : Fin R, b.2.2.2 r = false) = accept then
          (((∏ r : Fin R, ‖dummyTrialAmp V (b.1 r).1‖ ^ 2) *
            (∏ r : Fin R, ∏ j : Fin T, ‖dummyTrialAmp V (b.2.1 r j)‖ ^ 2)) : ℝ) •
            (let K := multiRoundKrausOp V T (fun r => (b.1 r).1) (fun r => (b.1 r).2)
              b.2.1 b.2.2.1 b.2.2.2 R (le_refl R)
             K * ξ * Kᴴ)
        else 0 := by
  ext p₁ p₂
  unfold compiledOutcomeMap partialTraceNAWorkspace
  simp only [Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  let embB : CompiledBranchIdx M q w L R T ↪
      NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T) :=
    ⟨mkBranchWorkspace, mkBranchWorkspace_injective M q w L R T⟩
  have hrestrict :
      (∑ ws : NAWorkspace (compiledQueryCount M q R) L (compiledWorkspaceWidth M q w L R T),
        ∑ J : Fin (compiledQueryCount M q R) ↪ Fin M,
          (naOutcomeOp (compileNonAdaptive R T V) J accept * ξ *
            (naOutcomeOp (compileNonAdaptive R T V) J accept)ᴴ) (ws, p₁) (ws, p₂)) =
      ∑ ws ∈ Finset.univ.map embB,
        ∑ J : Fin (compiledQueryCount M q R) ↪ Fin M,
          (naOutcomeOp (compileNonAdaptive R T V) J accept * ξ *
            (naOutcomeOp (compileNonAdaptive R T V) J accept)ᴴ) (ws, p₁) (ws, p₂) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ws _ hnot => ?_
    have hnotin : ∀ b : CompiledBranchIdx M q w L R T, ws ≠ mkBranchWorkspace b := by
      intro b hb
      apply hnot
      rw [Finset.mem_map]
      exact ⟨b, Finset.mem_univ b, hb.symm⟩
    refine Finset.sum_eq_zero fun J _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    rw [Finset.sum_eq_zero fun q₁ _ => by
      rw [(naOutcomeOp_compileNonAdaptive V hvalid J accept ws p₁ q₁).1 hnotin, zero_mul],
      zero_mul]
  rw [hrestrict, Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [embB, Function.Embedding.coeFn_mk]
  let J_b := selQueryTupleOf T V.hML (fun r => (b.1 r).1) (fun r => (b.1 r).2)
  rw [Finset.sum_eq_single J_b
    (fun J _ hJ => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_eq_zero fun q₂ _ => ?_
      rw [Finset.sum_eq_zero fun q₁ _ => by
        rw [(naOutcomeOp_compileNonAdaptive V hvalid J accept (mkBranchWorkspace b) p₁ q₁).2 b]
        have hneJ : selQueryTupleOf T V.hML (fun r => (b.1 r).1) (fun r => (b.1 r).2) ≠ J := hJ.symm
        rw [ite_eq_right_iff.mpr fun hc => False.elim (hneJ hc.1), zero_mul], zero_mul])
    (by simp)]
  by_cases hout : decide (∀ r : Fin R, b.2.2.2 r = false) = accept
  · simp only [hout, ↓reduceIte, Matrix.smul_apply, Complex.real_smul]
    let α : ℂ := (∏ r : Fin R, dummyTrialAmp V (b.1 r).1) *
      (∏ r : Fin R, ∏ j : Fin T, dummyTrialAmp V (b.2.1 r j))
    let K := multiRoundKrausOp V T (fun r => (b.1 r).1) (fun r => (b.1 r).2)
      b.2.1 b.2.2.1 b.2.2.2 R (le_refl R)
    have hnorm : α * star α =
        ((((∏ r : Fin R, ‖dummyTrialAmp V (b.1 r).1‖ ^ 2) *
           (∏ r : Fin R, ∏ j : Fin T, ‖dummyTrialAmp V (b.2.1 r j)‖ ^ 2)) : ℝ) : ℂ) := by
      have hz : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hz]
      congr 1
      dsimp [α]
      rw [norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, norm_prod, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [norm_prod, ← Finset.prod_pow]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hentry : ∀ p q : QubitBasis M,
        naOutcomeOp (compileNonAdaptive R T V) J_b accept (mkBranchWorkspace b, p) q =
          α * K p q := by
      intro p q
      rw [(naOutcomeOp_compileNonAdaptive V hvalid J_b accept (mkBranchWorkspace b) p q).2 b]
      simp [J_b, hout, α, K]
    simp_rw [hentry, star_mul']
    rw [← hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => by ring
  · simp only [hout, ↓reduceIte, Matrix.zero_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun q₂ _ => ?_
    rw [Finset.sum_eq_zero fun q₁ _ => by
      rw [(naOutcomeOp_compileNonAdaptive V hvalid J_b accept (mkBranchWorkspace b) p₁ q₁).2 b]
      simp [hout], zero_mul]

/-- Pure `M`-qubit `R`-round survival sum corresponding to `compiledOutcomeMap ... true`. -/
private noncomputable def multiRoundPassSum {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T R : ℕ) (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  ∑ d : Fin R → ValidDummyTrial M q w L,
    ∑ e : Fin R → Fin T → QubitBasis (dummyTrialWidth q w L),
      (((∏ r : Fin R, ‖dummyTrialAmp V (d r).1‖ ^ 2) *
        (∏ r : Fin R, ∏ j : Fin T, ‖dummyTrialAmp V (e r j)‖ ^ 2)) : ℝ) •
        ∑ bh : Fin R → SimHistReg q w L,
          let K := multiRoundKrausOp V T (fun r => (d r).1) (fun r => (d r).2)
            e bh (fun _ => false) R (le_refl R)
          K * ξ * Kᴴ

private def piFinSuccLastEquiv (R' : ℕ) (α : Type*) :
    (Fin (R' + 1) → α) ≃ (Fin R' → α) × α where
  toFun f := (fun r => f r.castSucc, f (Fin.last R'))
  invFun p i := if h : i.val < R' then p.1 ⟨i.val, h⟩ else p.2
  left_inv f := by
    funext i
    by_cases h : i.val < R'
    · simp only [h, ↓reduceDIte]
      exact congrArg f (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      exact congrArg f (Fin.ext (by rw [Fin.val_last]; have := i.isLt; omega))
  right_inv := fun ⟨g, a⟩ => by
    refine Prod.ext ?_ ?_
    · funext r; dsimp; simp [r.isLt]
    · dsimp; simp

private lemma multiRoundKrausOp_castSucc {M q w L R' : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (T : ℕ)
    (d : Fin (R' + 1) → QubitBasis (dummyTrialWidth q w L))
    (hd : ∀ r : Fin (R' + 1), ValidDummyOutcome M (d r))
    (e : Fin (R' + 1) → Fin T → QubitBasis (dummyTrialWidth q w L))
    (bh : Fin (R' + 1) → SimHistReg q w L) (fl : Fin (R' + 1) → Bool)
    (t : ℕ) (ht : t ≤ R') :
    multiRoundKrausOp V T d hd e bh fl t (Nat.le_succ_of_le ht) =
      multiRoundKrausOp V T (fun r => d r.castSucc) (fun r => hd r.castSucc)
        (fun r => e r.castSucc) (fun r => bh r.castSucc) (fun r => fl r.castSucc) t ht := by
  induction t with
  | zero => rfl
  | succ t' ih =>
      simp only [multiRoundKrausOp]
      rw [ih (Nat.le_of_lt ht)]
      rfl

private lemma sum_validDummyTrial_eq_sum_path {M q w L : ℕ} {β : Type*} [AddCommMonoid β]
    [Module ℝ β] (V : AdaptiveQPCPVerifier M q w L)
    (F : (Fin q ↪ Fin M) → β) :
    (∑ d : ValidDummyTrial M q w L,
      (‖dummyTrialAmp V d.1‖ ^ 2 : ℝ) • F (pathOfValidDummy d.1 d.2)) =
    ∑ S : Fin q ↪ Fin M, (dummyPathProb V S : ℝ) • F S := by
  have hvalid_of_encode : ∀ (S : Fin q ↪ Fin M) (d₀ : QubitBasis (dummyTrialWidth q w L)),
      (decodeDummyWires d₀).1 = encodePathBits L S → ValidDummyOutcome M d₀ := by
    intro S d₀ henc
    refine ⟨fun s => ?_, fun s₁ s₂ h => ?_⟩
    · rw [henc]; dsimp [encodePathBits]
      rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (S s).isLt V.hML)]
      exact (S s).isLt
    · dsimp at h
      rw [henc] at h; dsimp [encodePathBits] at h
      rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (S s₁).isLt V.hML),
          bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (S s₂).isLt V.hML)] at h
      exact S.injective (Fin.ext h)
  have hpath_unique : ∀ (d : ValidDummyTrial M q w L) (S : Fin q ↪ Fin M),
      (decodeDummyWires d.1).1 = encodePathBits L S ↔ pathOfValidDummy d.1 d.2 = S := by
    intro d S
    rw [← encodePathBits_pathOfValidDummy d.1 d.2]
    constructor
    · intro henc
      ext s
      have hs := congrArg bitVecToNat (congrFun henc s)
      dsimp [encodePathBits] at hs
      rw [bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (pathOfValidDummy d.1 d.2 s).isLt V.hML),
          bitVecToNat_natToBitVec (Nat.lt_of_lt_of_le (S s).isLt V.hML)] at hs
      exact hs
    · rintro rfl; rfl
  have hrhs : ∀ S : Fin q ↪ Fin M,
      (dummyPathProb V S : ℝ) • F S =
        ∑ d : ValidDummyTrial M q w L,
          if pathOfValidDummy d.1 d.2 = S then (‖dummyTrialAmp V d.1‖ ^ 2 : ℝ) • F S else 0 := by
    intro S
    rw [← sum_norm_sq_dummyTrialAmp_path V S, Finset.sum_smul]
    let embV : ValidDummyTrial M q w L ↪ QubitBasis (dummyTrialWidth q w L) :=
      ⟨Subtype.val, Subtype.val_injective⟩
    have hsub :
        (∑ d₀ : QubitBasis (dummyTrialWidth q w L),
          (if (decodeDummyWires d₀).1 = encodePathBits L S then ‖dummyTrialAmp V d₀‖ ^ 2 else 0) •
            F S) =
        ∑ d₀ ∈ Finset.univ.map embV,
          (if (decodeDummyWires d₀).1 = encodePathBits L S then ‖dummyTrialAmp V d₀‖ ^ 2 else 0) •
            F S := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun d₀ _ hnot => ?_
      have hne : (decodeDummyWires d₀).1 ≠ encodePathBits L S := fun henc =>
        hnot (Finset.mem_map.mpr ⟨⟨d₀, hvalid_of_encode S d₀ henc⟩, Finset.mem_univ _, rfl⟩)
      simp [hne]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [embV]
    by_cases hp : pathOfValidDummy d.1 d.2 = S
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ((hpath_unique d S).mpr hp)),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hp)]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hp ((hpath_unique d S).mp hn)),
          ite_eq_right_iff.mpr fun hn => False.elim (hp hn), zero_smul]
  simp_rw [hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (pathOfValidDummy d.1 d.2)]
  simp

private lemma multiRoundPassSum_eq_iteratedPassMap {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (T R : ℕ)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    multiRoundPassSum V T R ξ = ((singleRoundPassMap V T)^[R]) ξ := by
  induction R with
  | zero =>
      unfold multiRoundPassSum
      simp [multiRoundKrausOp]
  | succ R' ih =>
      rw [Function.iterate_succ_apply', ← ih]
      unfold multiRoundPassSum
      rw [← Equiv.sum_comp (piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm,
        Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp
        (piFinSuccLastEquiv R' (Fin T → QubitBasis (dummyTrialWidth q w L))).symm,
        Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp (piFinSuccLastEquiv R' (SimHistReg q w L)).symm,
        Fintype.sum_prod_type (α₁ := Fin R' → SimHistReg q w L) (α₂ := SimHistReg q w L)]
      -- Simplify `multiRoundKrausOp` and products on `(init, last)` tuples!
      have hcongr_last : ∀ {dl₁ dl₂ : ValidDummyTrial M q w L} (_ : dl₁ = dl₂)
          {el₁ el₂ : Fin T → QubitBasis (dummyTrialWidth q w L)} (_ : el₁ = el₂)
          {bhl₁ bhl₂ : SimHistReg q w L} (_ : bhl₁ = bhl₂),
          roundKrausOp V (pathOfValidDummy dl₁.1 dl₁.2)
            (roundEstGroverSteps T (pathOfValidDummy dl₁.1 dl₁.2) el₁) bhl₁ false =
          roundKrausOp V (pathOfValidDummy dl₂.1 dl₂.2)
            (roundEstGroverSteps T (pathOfValidDummy dl₂.1 dl₂.2) el₂) bhl₂ false := by
        rintro dl₁ _ rfl el₁ _ rfl bhl₁ _ rfl; rfl
      have hcongr_init : ∀ {di₁ di₂ : Fin R' → ValidDummyTrial M q w L} (_ : di₁ = di₂)
          {ei₁ ei₂ : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L)} (_ : ei₁ = ei₂)
          {bhi₁ bhi₂ : Fin R' → SimHistReg q w L} (_ : bhi₁ = bhi₂),
          multiRoundKrausOp V T (fun r => (di₁ r).1) (fun r => (di₁ r).2)
            ei₁ bhi₁ (fun _ => false) R' (le_refl R') =
          multiRoundKrausOp V T (fun r => (di₂ r).1) (fun r => (di₂ r).2)
            ei₂ bhi₂ (fun _ => false) R' (le_refl R') := by
        rintro di₁ _ rfl ei₁ _ rfl bhi₁ _ rfl; rfl
      have hterm : ∀ (d_i : Fin R' → ValidDummyTrial M q w L) (d_l : ValidDummyTrial M q w L)
          (e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L))
          (e_l : Fin T → QubitBasis (dummyTrialWidth q w L)),
          ((((∏ r : Fin (R' + 1),
                ‖dummyTrialAmp V
                  (((piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm (d_i, d_l)) r).1‖ ^ 2) *
             (∏ r : Fin (R' + 1), ∏ j : Fin T,
                ‖dummyTrialAmp V
                  (((piFinSuccLastEquiv R' (Fin T → QubitBasis (dummyTrialWidth q w L))).symm
                    (e_i, e_l)) r j)‖ ^ 2)) : ℝ) •
             ∑ bh_i : Fin R' → SimHistReg q w L, ∑ bh_l : SimHistReg q w L,
               let K := multiRoundKrausOp V T
                 (fun r => (((piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm (d_i, d_l)) r).1)
                 (fun r => (((piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm (d_i, d_l)) r).2)
                 ((piFinSuccLastEquiv R' (Fin T → QubitBasis (dummyTrialWidth q w L))).symm (e_i, e_l))
                 ((piFinSuccLastEquiv R' (SimHistReg q w L)).symm (bh_i, bh_l))
                 (fun _ => false) (R' + 1) (le_refl (R' + 1))
               K * ξ * Kᴴ) =
          ((‖dummyTrialAmp V d_l.1‖ ^ 2 * ∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) : ℝ) •
            ∑ bh_l : SimHistReg q w L,
              let S_l := pathOfValidDummy d_l.1 d_l.2
              let K_l := roundEstGroverSteps T S_l e_l
              roundKrausOp V S_l K_l bh_l false *
                ((((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
                   (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
                  ∑ bh_i : Fin R' → SimHistReg q w L,
                    let K_i := multiRoundKrausOp V T (fun r => (d_i r).1) (fun r => (d_i r).2)
                      e_i bh_i (fun _ => false) R' (le_refl R')
                    K_i * ξ * K_iᴴ) *
                (roundKrausOp V S_l K_l bh_l false)ᴴ := by
        intro d_i d_l e_i e_l
        set d := (piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm (d_i, d_l)
        set e := (piFinSuccLastEquiv R' (Fin T → QubitBasis (dummyTrialWidth q w L))).symm
          (e_i, e_l)
        have hd_init : (fun r : Fin R' => d r.castSucc) = d_i :=
          ((piFinSuccLastEquiv R' _).right_inv (d_i, d_l) |> congrArg Prod.fst)
        have hd_last : d (Fin.last R') = d_l :=
          ((piFinSuccLastEquiv R' _).right_inv (d_i, d_l) |> congrArg Prod.snd)
        have he_init : (fun r : Fin R' => e r.castSucc) = e_i :=
          ((piFinSuccLastEquiv R' _).right_inv (e_i, e_l) |> congrArg Prod.fst)
        have he_last : e (Fin.last R') = e_l :=
          ((piFinSuccLastEquiv R' _).right_inv (e_i, e_l) |> congrArg Prod.snd)
        have hpd : (∏ r : Fin (R' + 1), ‖dummyTrialAmp V (d r).1‖ ^ 2) =
            (∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) * ‖dummyTrialAmp V d_l.1‖ ^ 2 := by
          rw [Fin.prod_univ_castSucc, hd_last]
          congr 1; refine Finset.prod_congr rfl fun r _ => by
            have h1 := congrFun hd_init r
            change ‖dummyTrialAmp V (d r.castSucc).1‖ ^ 2 = _; rw [h1]
        have hpe : (∏ r : Fin (R' + 1), ∏ j : Fin T, ‖dummyTrialAmp V (e r j)‖ ^ 2) =
            (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2) *
              (∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) := by
          rw [Fin.prod_univ_castSucc, he_last]
          congr 1; refine Finset.prod_congr rfl fun r _ => by
            have h1 := congrFun he_init r
            change (∏ j : Fin T, ‖dummyTrialAmp V (e r.castSucc j)‖ ^ 2) = _; rw [h1]
        have hK : ∀ (bh_i : Fin R' → SimHistReg q w L) (bh_l : SimHistReg q w L),
            multiRoundKrausOp V T (fun r => (d r).1) (fun r => (d r).2) e
              ((piFinSuccLastEquiv R' (SimHistReg q w L)).symm (bh_i, bh_l))
              (fun _ => false) (R' + 1) (le_refl (R' + 1)) =
            roundKrausOp V (pathOfValidDummy d_l.1 d_l.2)
                (roundEstGroverSteps T (pathOfValidDummy d_l.1 d_l.2) e_l) bh_l false *
              multiRoundKrausOp V T (fun r => (d_i r).1) (fun r => (d_i r).2)
                e_i bh_i (fun _ => false) R' (le_refl R') := by
          intro bh_i bh_l
          set bh := (piFinSuccLastEquiv R' (SimHistReg q w L)).symm (bh_i, bh_l)
          have hbh_init : (fun r : Fin R' => bh r.castSucc) = bh_i :=
            ((piFinSuccLastEquiv R' _).right_inv (bh_i, bh_l) |> congrArg Prod.fst)
          have hbh_last : bh (Fin.last R') = bh_l :=
            ((piFinSuccLastEquiv R' _).right_inv (bh_i, bh_l) |> congrArg Prod.snd)
          simp only [multiRoundKrausOp]
          rw [multiRoundKrausOp_castSucc V T (fun r => (d r).1) (fun r => (d r).2) e bh
            (fun _ => false) R' (le_refl R')]
          have hr_last : (⟨R', Nat.lt_succ_self R'⟩ : Fin (R' + 1)) = Fin.last R' := rfl
          congr 1
          · rw [hr_last]
            exact hcongr_last hd_last he_last hbh_last
          · exact hcongr_init hd_init he_init hbh_init
        rw [hpd, hpe, Finset.sum_comm]
        simp_rw [hK, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
          Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun bh_l _ => Finset.sum_congr rfl fun bh_i _ => ?_
        have hmul_c :
            ((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) * ‖dummyTrialAmp V d_l.1‖ ^ 2) *
              ((∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2) *
                (∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2)) =
            (‖dummyTrialAmp V d_l.1‖ ^ 2 * ∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) *
              ((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
                (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) := by ring
        rw [hmul_c]
        simp only [Matrix.mul_assoc]
      have hsum_eq :
          (∑ d_i : Fin R' → ValidDummyTrial M q w L,
            ∑ d_l : ValidDummyTrial M q w L,
              ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
                ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
                  (let d := (piFinSuccLastEquiv R' (ValidDummyTrial M q w L)).symm (d_i, d_l)
                   let e := (piFinSuccLastEquiv R'
                     (Fin T → QubitBasis (dummyTrialWidth q w L))).symm (e_i, e_l)
                   (((∏ r : Fin (R' + 1), ‖dummyTrialAmp V (d r).1‖ ^ 2) *
                     (∏ r : Fin (R' + 1), ∏ j : Fin T, ‖dummyTrialAmp V (e r j)‖ ^ 2)) : ℝ) •
                     ∑ bh_i : Fin R' → SimHistReg q w L, ∑ bh_l : SimHistReg q w L,
                       let bh := (piFinSuccLastEquiv R' (SimHistReg q w L)).symm (bh_i, bh_l)
                       let K := multiRoundKrausOp V T (fun r => (d r).1) (fun r => (d r).2)
                         e bh (fun _ => false) (R' + 1) (le_refl (R' + 1))
                       K * ξ * Kᴴ)) =
          ∑ d_i : Fin R' → ValidDummyTrial M q w L,
            ∑ d_l : ValidDummyTrial M q w L,
              ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
                ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
                  ((‖dummyTrialAmp V d_l.1‖ ^ 2 *
                    ∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) : ℝ) •
                    ∑ bh_l : SimHistReg q w L,
                      let S_l := pathOfValidDummy d_l.1 d_l.2
                      let K_l := roundEstGroverSteps T S_l e_l
                      roundKrausOp V S_l K_l bh_l false *
                        ((((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
                           (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
                          ∑ bh_i : Fin R' → SimHistReg q w L,
                            let K_i := multiRoundKrausOp V T (fun r => (d_i r).1)
                              (fun r => (d_i r).2) e_i bh_i (fun _ => false) R' (le_refl R')
                            K_i * ξ * K_iᴴ) *
                        (roundKrausOp V S_l K_l bh_l false)ᴴ :=
        Finset.sum_congr rfl fun d_i _ => Finset.sum_congr rfl fun d_l _ =>
          Finset.sum_congr rfl fun e_i _ => Finset.sum_congr rfl fun e_l _ =>
            hterm d_i d_l e_i e_l
      rw [hsum_eq, Finset.sum_comm]
      have hpull_e : ∀ d_l : ValidDummyTrial M q w L,
          (∑ d_i : Fin R' → ValidDummyTrial M q w L,
            ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
              ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
                ((‖dummyTrialAmp V d_l.1‖ ^ 2 * ∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) : ℝ) •
                  ∑ bh_l : SimHistReg q w L,
                    let S_l := pathOfValidDummy d_l.1 d_l.2
                    let K_l := roundEstGroverSteps T S_l e_l
                    roundKrausOp V S_l K_l bh_l false *
                      ((((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
                         (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
                        ∑ bh_i : Fin R' → SimHistReg q w L,
                          let K_i := multiRoundKrausOp V T (fun r => (d_i r).1) (fun r => (d_i r).2)
                            e_i bh_i (fun _ => false) R' (le_refl R')
                          K_i * ξ * K_iᴴ) *
                      (roundKrausOp V S_l K_l bh_l false)ᴴ) =
          (‖dummyTrialAmp V d_l.1‖ ^ 2 : ℝ) •
            ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
              (∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2 : ℝ) •
                ∑ bh_l : SimHistReg q w L,
                  let S_l := pathOfValidDummy d_l.1 d_l.2
                  let K_l := roundEstGroverSteps T S_l e_l
                  roundKrausOp V S_l K_l bh_l false *
                    (∑ d_i : Fin R' → ValidDummyTrial M q w L,
                      ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
                        (((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
                          (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
                          ∑ bh_i : Fin R' → SimHistReg q w L,
                            let K_i := multiRoundKrausOp V T (fun r => (d_i r).1)
                              (fun r => (d_i r).2) e_i bh_i (fun _ => false) R' (le_refl R')
                            K_i * ξ * K_iᴴ) *
                    (roundKrausOp V S_l K_l bh_l false)ᴴ := by
        intro d_l
        let term_init (d_i : Fin R' → ValidDummyTrial M q w L)
            (e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L)) :
            Matrix (QubitBasis M) (QubitBasis M) ℂ :=
          (((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
            (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
            ∑ bh_i : Fin R' → SimHistReg q w L,
              let K_i := multiRoundKrausOp V T (fun r => (d_i r).1)
                (fun r => (d_i r).2) e_i bh_i (fun _ => false) R' (le_refl R')
              K_i * ξ * K_iᴴ
        change (∑ d_i : Fin R' → ValidDummyTrial M q w L,
            ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
              ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
                ((‖dummyTrialAmp V d_l.1‖ ^ 2 * ∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2) : ℝ) •
                  ∑ bh_l : SimHistReg q w L,
                    let S_l := pathOfValidDummy d_l.1 d_l.2
                    let K_l := roundEstGroverSteps T S_l e_l
                    roundKrausOp V S_l K_l bh_l false * term_init d_i e_i *
                      (roundKrausOp V S_l K_l bh_l false)ᴴ) =
          (‖dummyTrialAmp V d_l.1‖ ^ 2 : ℝ) •
            ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
              (∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2 : ℝ) •
                ∑ bh_l : SimHistReg q w L,
                  let S_l := pathOfValidDummy d_l.1 d_l.2
                  let K_l := roundEstGroverSteps T S_l e_l
                  roundKrausOp V S_l K_l bh_l false *
                    (∑ d_i : Fin R' → ValidDummyTrial M q w L,
                      ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
                        term_init d_i e_i) *
                    (roundKrausOp V S_l K_l bh_l false)ᴴ
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin R' → Fin T → _))]
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun e_l _ => ?_
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin R' → ValidDummyTrial M q w L)),
          smul_smul, ← Finset.smul_sum]
        congr 1
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin R' → Fin T → _)),
          Finset.sum_comm (s := Finset.univ (α := Fin R' → ValidDummyTrial M q w L))]
        refine Finset.sum_congr rfl fun bh_l _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hpull_e]
      let σ' := ∑ d_i : Fin R' → ValidDummyTrial M q w L,
        ∑ e_i : Fin R' → Fin T → QubitBasis (dummyTrialWidth q w L),
          (((∏ r : Fin R', ‖dummyTrialAmp V (d_i r).1‖ ^ 2) *
            (∏ r : Fin R', ∏ j : Fin T, ‖dummyTrialAmp V (e_i r j)‖ ^ 2)) : ℝ) •
            ∑ bh_i : Fin R' → SimHistReg q w L,
              let K_i := multiRoundKrausOp V T (fun r => (d_i r).1)
                (fun r => (d_i r).2) e_i bh_i (fun _ => false) R' (le_refl R')
              K_i * ξ * K_iᴴ
      let F_step (S_l : Fin q ↪ Fin M) : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
        ∑ e_l : Fin T → QubitBasis (dummyTrialWidth q w L),
          (∏ j : Fin T, ‖dummyTrialAmp V (e_l j)‖ ^ 2 : ℝ) •
            ∑ bh_l : SimHistReg q w L,
              let K_l := roundEstGroverSteps T S_l e_l
              roundKrausOp V S_l K_l bh_l false * σ' * (roundKrausOp V S_l K_l bh_l false)ᴴ
      change (∑ d_l : ValidDummyTrial M q w L,
        (‖dummyTrialAmp V d_l.1‖ ^ 2 : ℝ) • F_step (pathOfValidDummy d_l.1 d_l.2)) =
        singleRoundPassMap V T σ'
      rw [sum_validDummyTrial_eq_sum_path V F_step]
      dsimp only [F_step]
      unfold singleRoundPassMap roundEstGroverSteps
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e_l _ => ?_
      rw [smul_smul]

/-- **Exact Matrix-Level Channel Factorization**: the accepted post-measurement `M`-qubit witness
state of `compileNonAdaptive R T V` on any `ξ` equals the `R`-fold iterate of `singleRoundPassMap V T`. -/
theorem compiledOutcomeMap_true_eq_iteratedPassMap {M q w L : ℕ}
    (R T : ℕ) (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    compiledOutcomeMap (compileNonAdaptive R T V) true ξ =
      ((singleRoundPassMap V T)^[R]) ξ := by
  rw [compiledOutcomeMap_compileNonAdaptive V hvalid true ξ,
    ← multiRoundPassSum_eq_iteratedPassMap V T R ξ]
  unfold multiRoundPassSum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun bh _ => ?_
  rw [Finset.sum_eq_single (fun _ : Fin R => false)
    (fun fl _ hne => by
      have hnot : ¬ (∀ r : Fin R, fl r = false) := fun hall => hne (funext hall)
      simp [hnot])
    (by simp)]
  simp

/-- **Exact Acceptance Probability Factorization**: `(compileNonAdaptive R T V).acceptProbNA ξ`
equals the trace of the `R`-fold iterated single-round survival map `((singleRoundPassMap V T)^[R]) ξ`. -/
theorem acceptProbNA_compileNonAdaptive_eq_iteratedPassMap {M q w L : ℕ}
    (R T : ℕ) (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    (compileNonAdaptive R T V).acceptProbNA ξ =
      (((singleRoundPassMap V T)^[R]) ξ).trace.re := by
  rw [acceptProbNA_eq_trace_compiledOutcomeMap,
    compiledOutcomeMap_true_eq_iteratedPassMap R T V hvalid ξ]

/-! ### Exact Perfect Completeness (`c = 1`) and Untouched Witness Restoration -/

lemma singleRoundPassMap_eq_self_of_acceptProb_eq_one {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) (T : ℕ)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (hacc : V.acceptProb ξ = 1) :
    singleRoundPassMap V T ξ = ξ := by
  let U : Matrix (QubitBasis M) (QubitBasis M) ℂ :=
    (hξ.1.isHermitian.eigenvectorUnitary : Matrix (QubitBasis M) (QubitBasis M) ℂ)
  let d : QubitBasis M → ℂ := fun m => ((hξ.1.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : ξ = U * Matrix.diagonal d * Uᴴ := hξ.1.isHermitian.spectral_theorem
  have hU_col : ∀ i m : QubitBasis M, U i m = (hξ.1.isHermitian.eigenvectorBasis m).ofLp i :=
    fun _ _ => rfl
  have hkraus_ξ : ∀ (S : Fin q ↪ Fin M) (K : ℕ) (bh : SimHistReg q w L),
      roundKrausOp V S K bh false * ξ * (roundKrausOp V S K bh false)ᴴ =
        if bh = initSimHist q w L then ξ else 0 := by
    intro S K bh
    let A := roundKrausOp V S K bh false
    have hAU : ∀ (z m : QubitBasis M), hξ.1.isHermitian.eigenvalues m ≠ 0 →
        (A * U) z m = if bh = initSimHist q w L then U z m else 0 := by
      intro z m hm
      have heig := congrFun (roundKrausOp_honest_eigvec V hvalid hξ hacc S K bh false m hm) z
      simp only [and_true, Matrix.mulVec, dotProduct] at heig
      rw [Matrix.mul_apply]
      have hite : (if bh = initSimHist q w L then (hξ.1.isHermitian.eigenvectorBasis m).ofLp else 0) z =
          if bh = initSimHist q w L then U z m else 0 := by
        by_cases hbh : bh = initSimHist q w L <;> simp [hbh, hU_col]
      rw [← hite]
      simpa [A, hU_col] using heig
    ext x y
    have hexpand : ∀ B : Matrix (QubitBasis M) (QubitBasis M) ℂ,
        (B * (U * Matrix.diagonal d * Uᴴ) * Bᴴ) x y =
          ∑ m : QubitBasis M, (B * U) x m * d m * star ((B * U) y m) := by
      intro B
      have hassoc : B * (U * Matrix.diagonal d * Uᴴ) * Bᴴ =
          ((B * U) * Matrix.diagonal d) * (B * U)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    rw [hspec, hexpand A]
    have hrhs : (if bh = initSimHist q w L then U * Matrix.diagonal d * Uᴴ else 0) x y =
        ∑ m : QubitBasis M,
          if bh = initSimHist q w L then U x m * d m * star (U y m) else 0 := by
      by_cases hbh : bh = initSimHist q w L
      · simp only [hbh, ↓reduceIte]
        have h1 := hexpand (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)
        simpa using h1
      · simp [hbh]
    rw [hrhs]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : hξ.1.isHermitian.eigenvalues m = 0
    · have hdm : d m = 0 := by simp [d, hm]
      simp [hdm]
    · rw [hAU x m hm, hAU y m hm]
      by_cases hbh : bh = initSimHist q w L <;> simp [hbh]
  unfold singleRoundPassMap
  simp_rw [hkraus_ξ]
  have hbh_sum : (∑ bh : SimHistReg q w L, if bh = initSimHist q w L then ξ else 0) = ξ := by
    rw [Finset.sum_ite_eq' Finset.univ]
    simp
  simp_rw [hbh_sum]
  have he_sum : ∀ S : Fin q ↪ Fin M,
      (∑ e : Fin T → QubitBasis (dummyTrialWidth q w L),
        (dummyPathProb V S * ∏ j : Fin T, ‖dummyTrialAmp V (e j)‖ ^ 2 : ℝ) • ξ) =
      (dummyPathProb V S : ℝ) • ξ := by
    intro S
    simp_rw [← smul_smul (dummyPathProb V S)]
    rw [← Finset.smul_sum, ← Finset.sum_smul, sum_dummyTrialAmp_pi_eq_one V, one_smul]
  simp_rw [he_sum]
  rw [← Finset.sum_smul, sum_dummyPathProb_eq_one V hvalid, one_smul]

private lemma posSemidef_eq_zero_of_trace_re_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {M_mat : Matrix α α ℂ} (hpsd : M_mat.PosSemidef) (htr : M_mat.trace.re = 0) :
    M_mat = 0 := by
  let U : Matrix α α ℂ := (hpsd.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℂ := fun m => ((hpsd.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : M_mat = U * Matrix.diagonal d * Uᴴ := hpsd.isHermitian.spectral_theorem
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hpsd.isHermitian.eigenvectorUnitary.2
  have htr_sum : M_mat.trace = ∑ m : α, d m := by
    calc
      M_mat.trace = ((U * Matrix.diagonal d) * Uᴴ).trace := by rw [hspec]
      _ = (Uᴴ * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d).trace := by rw [hU_left, Matrix.one_mul]
      _ = ∑ m : α, d m := by simp [Matrix.trace]
  have hsum_re : (∑ m : α, hpsd.isHermitian.eigenvalues m) = 0 := by
    have := congrArg Complex.re htr_sum
    rw [htr, Complex.re_sum] at this
    simpa [d] using this.symm
  have hall0 : ∀ m : α, hpsd.isHermitian.eigenvalues m = 0 := fun m =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpsd.eigenvalues_nonneg i).mp hsum_re m
      (Finset.mem_univ m)
  have hd0 : Matrix.diagonal d = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, d, hall0]
  rw [hspec, hd0, Matrix.mul_zero, Matrix.zero_mul]

/-- **Exact Perfect Completeness (`c = 1`) and Untouched Witness Restoration**:
whenever `V` accepts an `M`-qubit density matrix `ξ` with probability `1`, `compileNonAdaptive R T V`
accepts `ξ` with probability `1` and leaves the reduced `M`-qubit witness register identically in
state `ξ`. -/
theorem compileNonAdaptive_completeness_and_restoration {M q w L : ℕ}
    (R T : ℕ) (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ)
    (hacc : V.acceptProb ξ = 1) :
    (compileNonAdaptive R T V).acceptProbNA ξ = 1 ∧
    (compileNonAdaptive R T V).outputWitnessState ξ = ξ := by
  have hiter : ((singleRoundPassMap V T)^[R]) ξ = ξ := by
    induction R with
    | zero => rfl
    | succ R' ih =>
        rw [Function.iterate_succ_apply', ih,
          singleRoundPassMap_eq_self_of_acceptProb_eq_one V hvalid T hξ hacc]
  have htrue : compiledOutcomeMap (compileNonAdaptive R T V) true ξ = ξ := by
    rw [compiledOutcomeMap_true_eq_iteratedPassMap R T V hvalid ξ, hiter]
  have haccNA : (compileNonAdaptive R T V).acceptProbNA ξ = 1 := by
    rw [acceptProbNA_eq_trace_compiledOutcomeMap, htrue, hξ.2, Complex.one_re]
  have hvalidNA := validDistinctQueriesNA_compileNonAdaptive R T V hvalid
  have hrejNA : (compileNonAdaptive R T V).rejectProbNA ξ = 0 := by
    have hsum := acceptProbNA_add_rejectProbNA_eq_one (compileNonAdaptive R T V) hvalidNA hξ
    linarith
  have hfalse : compiledOutcomeMap (compileNonAdaptive R T V) false ξ = 0 := by
    refine posSemidef_eq_zero_of_trace_re_eq_zero
      (compiledOutcomeMap_posSemidef (compileNonAdaptive R T V) false hξ.1) ?_
    rwa [← rejectProbNA_eq_trace_compiledOutcomeMap]
  refine ⟨haccNA, ?_⟩
  rw [outputWitnessState_eq_add_compiledOutcomeMap, htrue, hfalse, add_zero]

/-! ### Pointwise Single-State Rejection Bound and Multi-Round Exponential Soundness -/

private lemma iteratedPassMap_trace_le {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) (T k : ℕ)
    {σ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hσ : σ.PosSemidef) :
    (((singleRoundPassMap V T)^[k]) σ).PosSemidef ∧
    (((singleRoundPassMap V T)^[k]) σ).trace.re ≤ σ.trace.re := by
  induction k with
  | zero =>
      simp only [Function.iterate_zero, id_eq]
      exact ⟨hσ, le_refl _⟩
  | succ k' ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨singleRoundPassMap_posSemidef V T ih.1,
        (singleRoundPassMap_trace_le V hvalid T ih.1).trans ih.2⟩

/-- **Pointwise Single-State Rejection Lower Bound**: for EVERY `M`-qubit density matrix `ξ`
(without assuming uniform soundness across all witnesses) and every `R ≥ 1`, `T ≥ 1`, the rejection
probability of `compileNonAdaptive R T V` on `ξ` is lower-bounded directly in terms of `V.rejectProb ξ`. -/
theorem compileNonAdaptive_pointwise_reject_lower {M q w L : ℕ}
    {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ) :
    (V.rejectProb ξ - (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ)) / (27 * (2 : ℝ) ^ q) ≤
      (compileNonAdaptive R T V).rejectProbNA ξ := by
  have hvalidNA := validDistinctQueriesNA_compileNonAdaptive R T V hvalid
  have hsum := acceptProbNA_add_rejectProbNA_eq_one (compileNonAdaptive R T V) hvalidNA hξ
  have hacc_le : (compileNonAdaptive R T V).acceptProbNA ξ ≤
      (singleRoundPassMap V T ξ).trace.re := by
    rw [acceptProbNA_compileNonAdaptive_eq_iteratedPassMap R T V hvalid ξ]
    have hR_eq : R = (R - 1) + 1 := (Nat.sub_add_cancel hR).symm
    rw [hR_eq, Function.iterate_add_apply, Function.iterate_one]
    exact (iteratedPassMap_trace_le V hvalid T (R - 1)
      (singleRoundPassMap_posSemidef V T hξ.1)).2
  have h1 := singleRoundPassMap_reject_lower V hvalid hT hξ
  linarith

private lemma psd_trace_eq_ofReal_re {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) :
    0 ≤ σ.trace.re ∧ σ.trace = ((σ.trace.re : ℝ) : ℂ) := by
  let U : Matrix α α ℂ := (hσ.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let d : α → ℂ := fun m => ((hσ.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : σ = U * Matrix.diagonal d * Uᴴ := hσ.isHermitian.spectral_theorem
  have hU_left : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hσ.isHermitian.eigenvectorUnitary.2
  have htr : σ.trace = ∑ m : α, d m := by
    calc
      σ.trace = ((U * Matrix.diagonal d) * Uᴴ).trace := by rw [hspec]
      _ = (Uᴴ * (U * Matrix.diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * U) * Matrix.diagonal d).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d).trace := by rw [hU_left, Matrix.one_mul]
      _ = ∑ m : α, d m := by simp [Matrix.trace]
  refine ⟨?_, ?_⟩
  · rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun m _ => ?_
    simpa [d] using hσ.eigenvalues_nonneg m
  · apply Complex.ext
    · simp
    · rw [htr, Complex.im_sum, Complex.ofReal_im]
      exact Finset.sum_eq_zero fun m _ => by simp [d]

/-- **Multi-Round Exponential Soundness Amplification**: if `V.acceptProb ρ ≤ s` holds for all
`M`-qubit density matrices `ρ` and `(1 - s) * T ≥ 16 * 2^q * M^q`, then `R` independent simulation
rounds over the deduplicated `min (R * q) M`-qubit query union exponentially suppress acceptance
to `(1 - (1 - s) / (54 * 2^q))^R`. -/
theorem compileNonAdaptive_amplified_soundness {M q w L : ℕ}
    (R : ℕ) {T : ℕ} (hT : 1 ≤ T) {s : ℝ}
    (hT_bound : 16 * (2 : ℝ) ^ q * (M : ℝ) ^ q ≤ (1 - s) * (T : ℝ))
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V)
    (hsound : ∀ ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
      IsDensityMatrix ρ → V.acceptProb ρ ≤ s)
    {ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ} (hξ : IsDensityMatrix ξ) :
    (compileNonAdaptive R T V).acceptProbNA ξ ≤
      (1 - (1 - s) / (54 * (2 : ℝ) ^ q)) ^ R := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  let α : ℝ := 1 - (1 - s) / (54 * (2 : ℝ) ^ q)
  have hs_nonneg : 0 ≤ s := by
    have hacc_nn : 0 ≤ V.acceptProb ξ := by
      unfold AdaptiveQPCPVerifier.acceptProb
      exact Finset.sum_nonneg fun S _ => pathOutcomeProb_nonneg V hξ S true
    exact hacc_nn.trans (hsound ξ hξ)
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    have h1 : (1 - s) / (54 * (2 : ℝ) ^ q) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have h2q_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      linarith
    linarith
  have hstep_dm : ∀ ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
      IsDensityMatrix ρ → (singleRoundPassMap V T ρ).trace.re ≤ α := by
    intro ρ hρ
    have hsum_ρ := acceptProb_add_rejectProb_eq_one V hvalid hρ
    have hacc_ρ := hsound ρ hρ
    have hrej_ρ : 1 - s ≤ V.rejectProb ρ := by linarith
    have herr_le : (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ) ≤ (1 - s) / 2 := by
      rw [div_le_div_iff₀ hT_pos (by norm_num)]
      linarith
    have h1 := singleRoundPassMap_reject_lower V hvalid hT hρ
    have h2 : ((1 - s) / 2) / (27 * (2 : ℝ) ^ q) ≤
        (V.rejectProb ρ - (8 * (2 : ℝ) ^ q * (M : ℝ) ^ q) / (T : ℝ)) / (27 * (2 : ℝ) ^ q) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    have h3 : ((1 - s) / 2) / (27 * (2 : ℝ) ^ q) = (1 - s) / (54 * (2 : ℝ) ^ q) := by ring
    dsimp [α]; linarith
  have hstep_psd : ∀ σ : Matrix (QubitBasis M) (QubitBasis M) ℂ,
      σ.PosSemidef → (singleRoundPassMap V T σ).trace.re ≤ α * σ.trace.re := by
    intro σ hσ
    rcases psd_trace_eq_ofReal_re hσ with ⟨htr_nn, htr_eq⟩
    by_cases htr0 : σ.trace.re = 0
    · have hle := singleRoundPassMap_trace_le V hvalid T hσ
      rw [htr0, mul_zero]
      linarith
    · have htr_pos : 0 < σ.trace.re := lt_of_le_of_ne htr_nn (Ne.symm htr0)
      let t := σ.trace.re
      let ρ := (t⁻¹ : ℝ) • σ
      have hρ_dm : IsDensityMatrix ρ := by
        refine ⟨hσ.smul (inv_nonneg.mpr (le_of_lt htr_pos)), ?_⟩
        dsimp [ρ]
        rw [Matrix.trace_smul, htr_eq, Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt htr_pos), Complex.ofReal_one]
      have hσ_eq : σ = t • ρ := by
        dsimp [ρ]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt htr_pos), one_smul]
      have hphi : singleRoundPassMap V T σ = t • singleRoundPassMap V T ρ := by
        conv_lhs => rw [hσ_eq]
        exact singleRoundPassMap_real_smul V T t ρ
      have hre : (singleRoundPassMap V T σ).trace.re = t * (singleRoundPassMap V T ρ).trace.re := by
        rw [hphi, Matrix.trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, mul_comm α t]
      exact mul_le_mul_of_nonneg_left (hstep_dm ρ hρ_dm) (le_of_lt htr_pos)
  have hiter : ∀ k : ℕ, (((singleRoundPassMap V T)^[k]) ξ).PosSemidef ∧
      (((singleRoundPassMap V T)^[k]) ξ).trace.re ≤ α ^ k * ξ.trace.re := by
    intro k
    induction k with
    | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        exact ⟨hξ.1, le_refl _⟩
    | succ k' ih =>
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        refine ⟨singleRoundPassMap_posSemidef V T ih.1, ?_⟩
        exact (hstep_psd _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hα_nonneg)
  rw [acceptProbNA_compileNonAdaptive_eq_iteratedPassMap R T V hvalid ξ]
  have hres := (hiter R).2
  rw [hξ.2, Complex.one_re, mul_one] at hres
  exact hres

end TruthMines.Results.PerfectCompletenessQPCP
end
