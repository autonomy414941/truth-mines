module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TruthMines.Results.ABN24SuperpolynomialBarrier.TreePebblingBarrier

/-!
# Tiled Dyadic Fanout Circuit, Canonical `ABN24` Ground State, and Output-Sign-Flipped State

Constructs the depth-`D` wire-partitioning 2-qubit unitary circuit `abnTreeLayers` on `n = 2^D`
wires (tiling `R = 2^{D - k}` parallel height-`k` dyadic `CNOT` fanout trees with identity padding
through final layer `D - 1`), the canonical `R`-fold product `ABN24` shifted-EPR ground state
`abnGroundState`, and the output-sign-flipped state `abnFlipState`, proving:
1. Unitarity of `gateId2`, `gateHadLeft`, and `gateCNOT`;
2. `IsWirePartitionLayer`, identity final layer `W_{D-1} = I`, intra-block gate locality, and
   exact term count `abnTermCount = 2^D + D · 2^{D-1}`;
3. Exact computational-basis propagation of `blockLayerGates` matching `cnotTreeLayerX` and
   `cnotTreeSuffixX` from `TreePebblingBarrier.lean`; and
4. Unit norm (`IsUnitVec`) of `abnGroundState` and `abnFlipState` together with universal
   expectation invariance under output-column real `±1` diagonal unitaries for bulk-only operators.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

/-! ## 1. Elementary 2-Qubit Unitary Gates -/

/-- Two-qubit identity gate `I ⊗ I`. -/
def gateId2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1

/-- Two-qubit gate `H ⊗ I` (Hadamard on the first qubit, identity on the second qubit). -/
def gateHadLeft : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.2 = q.2 then
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if p.1 = 1 ∧ q.1 = 1 then -1 else 1)
    else 0

/-- Two-qubit `CNOT` gate (control on first qubit, target on second qubit). -/
def gateCNOT : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2 = q.1 + q.2 then 1 else 0

theorem c_inv_sqrt_two_add :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ +
      ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  norm_num

theorem c_two_inv_sqrt_two :
    ((Real.sqrt 2 : ℂ))⁻¹ + ((Real.sqrt 2 : ℂ))⁻¹ = (Real.sqrt 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]
  rw [hsq]
  norm_num

theorem gateId2_mem_unitaryGroup : gateId2 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  Submonoid.one_mem _

theorem star_gateHadLeft : star gateHadLeft = gateHadLeft := by
  ext p q
  change star (gateHadLeft q p) = gateHadLeft p q
  unfold gateHadLeft
  simp only [Matrix.of_apply]
  fin_cases p <;> fin_cases q <;> simp

theorem gateHadLeft_mul_self : gateHadLeft * gateHadLeft = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;>
    · simp only [gateHadLeft, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      norm_num
      try exact c_inv_sqrt_two_add

theorem gateHadLeft_mem_unitaryGroup : gateHadLeft ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  rw [star_gateHadLeft]
  exact gateHadLeft_mul_self

theorem star_gateCNOT : star gateCNOT = gateCNOT := by
  ext p q
  change star (gateCNOT q p) = gateCNOT p q
  fin_cases p <;> fin_cases q <;> simp [gateCNOT]

theorem gateCNOT_mul_self : gateCNOT * gateCNOT = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases p <;> fin_cases q <;> simp [gateCNOT]

theorem gateCNOT_mem_unitaryGroup : gateCNOT ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_gateCNOT]
  exact gateCNOT_mul_self

/-! ## 2. Single-Block Dyadic Wire-Partition Layers on `2^k` Wires -/

theorem two_pow_pred_double {k : ℕ} (hk : 1 ≤ k) : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
  have h1 : k = (k - 1) + 1 := by omega
  conv_rhs => rw [h1, Nat.pow_succ]
  omega

/-- Partition `Fin (2^k)` (`k ≥ 1`) into `2^(k-1)` pairs `(j, 2^(k-1) + j)`, applying `U0` on
pair `j = 0` (`(0, 2^(k-1))`) and `gateId2` on all pairs `j > 0`. -/
def topStrideGates (k : ℕ) (hk : 1 ≤ k)
    (U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : List (ABNTwoQubitGate (2 ^ k)) :=
  (List.finRange (2 ^ (k - 1))).map fun j =>
    let hdbl := two_pow_pred_double hk
    { j₁ := ⟨j.1, by have := j.2; omega⟩
      j₂ := ⟨2 ^ (k - 1) + j.1, by have := j.2; omega⟩
      hne := by
        intro h
        have h1 : j.1 = 2 ^ (k - 1) + j.1 := congrArg Fin.val h
        have h2 : 0 < 2 ^ (k - 1) := by positivity
        omega
      U := if j.1 = 0 then U0 else gateId2 }

@[simp] theorem length_topStrideGates (k : ℕ) (hk : 1 ≤ k)
    (U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (topStrideGates k hk U0).length = 2 ^ (k - 1) := by
  simp [topStrideGates]

/-- Helper: filtering `List.finRange m` by `i => i = target` yields length `1`. -/
theorem length_filter_finRange_eq {m : ℕ} (target : Fin m) :
    ((List.finRange m).filter fun j : Fin m => decide (j = target)).length = 1 := by
  have hcount : ((List.finRange m).filter fun j : Fin m => decide (j = target)) = [target] := by
    apply List.ext_getElem
    · have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
      have hmem : target ∈ List.finRange m := List.mem_finRange target
      rw [← List.countP_eq_length_filter]
      have hcount_eq : (List.finRange m).count target = 1 :=
        List.count_eq_one_of_mem hnodup hmem
      have hpred : (fun j : Fin m => decide (j = target)) = (fun j : Fin m => j == target) := by
        funext j; by_cases hj : j = target <;> simp [hj]
      rw [hpred]
      exact hcount_eq
    · intro i hi1 hi2
      have hmem : ((List.finRange m).filter fun j : Fin m => decide (j = target))[i] ∈
          (List.finRange m).filter fun j : Fin m => decide (j = target) := List.getElem_mem hi1
      rw [List.mem_filter, decide_eq_true_eq] at hmem
      have hi0 : i = 0 := by simp at hi2; exact hi2
      subst hi0
      simpa using hmem.2
  rw [hcount]; rfl

theorem isWirePartitionLayer_topStrideGates (k : ℕ) (hk : 1 ≤ k)
    {U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    IsWirePartitionLayer (topStrideGates k hk U0) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    unfold topStrideGates at hg
    rw [List.mem_map] at hg
    rcases hg with ⟨j, _, rfl⟩
    dsimp
    split_ifs
    · exact hU0
    · exact gateId2_mem_unitaryGroup
  · intro w
    unfold topStrideGates
    rw [List.filter_map, List.length_map]
    have hdbl := two_pow_pred_double hk
    by_cases hw : w.1 < 2 ^ (k - 1)
    · let target : Fin (2 ^ (k - 1)) := ⟨w.1, hw⟩
      refine (congrArg List.length (List.filter_congr fun j _ => ?_)).trans
        (length_filter_finRange_eq target)
      dsimp [target]
      rw [decide_eq_decide]
      simp only [Fin.ext_iff]
      omega
    · let target : Fin (2 ^ (k - 1)) := ⟨w.1 - 2 ^ (k - 1), by have := w.2; omega⟩
      refine (congrArg List.length (List.filter_congr fun j _ => ?_)).trans
        (length_filter_finRange_eq target)
      dsimp [target]
      rw [decide_eq_decide]
      simp only [Fin.ext_iff]
      have := j.2
      omega

/-- Lift a 2-qubit gate on `2^k` wires into the left half `0 .. 2^k - 1` of `2^(k+1)` wires. -/
def liftLeftHalf (k : ℕ) (g : ABNTwoQubitGate (2 ^ k)) : ABNTwoQubitGate (2 ^ (k + 1)) where
  j₁ := ⟨g.j₁.1, by rw [Nat.pow_succ]; have := g.j₁.2; omega⟩
  j₂ := ⟨g.j₂.1, by rw [Nat.pow_succ]; have := g.j₂.2; omega⟩
  hne := by
    intro h
    apply g.hne
    have hv := congrArg (@Fin.val (2 ^ (k + 1))) h
    exact Fin.ext hv
  U := g.U

/-- Lift a 2-qubit gate on `2^k` wires into the right half `2^k .. 2^(k+1) - 1` of `2^(k+1)` wires. -/
def liftRightHalf (k : ℕ) (g : ABNTwoQubitGate (2 ^ k)) : ABNTwoQubitGate (2 ^ (k + 1)) where
  j₁ := ⟨2 ^ k + g.j₁.1, by rw [Nat.pow_succ]; have := g.j₁.2; omega⟩
  j₂ := ⟨2 ^ k + g.j₂.1, by rw [Nat.pow_succ]; have := g.j₂.2; omega⟩
  hne := by
    intro h
    apply g.hne
    have hv := congrArg (@Fin.val (2 ^ (k + 1))) h
    dsimp at hv
    exact Fin.ext (by omega)
  U := g.U

theorem isWirePartitionLayer_halves {k : ℕ} {L₁ L₂ : List (ABNTwoQubitGate (2 ^ k))}
    (h1 : IsWirePartitionLayer L₁) (h2 : IsWirePartitionLayer L₂) :
    IsWirePartitionLayer (L₁.map (liftLeftHalf k) ++ L₂.map (liftRightHalf k)) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [List.mem_append, List.mem_map, List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩ | ⟨g₀, hg₀, rfl⟩
    · exact h1.1 g₀ hg₀
    · exact h2.1 g₀ hg₀
  · intro w
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    by_cases hw : w.1 < 2 ^ k
    · let wL : Fin (2 ^ k) := ⟨w.1, hw⟩
      have hL_pred : (fun g : ABNTwoQubitGate (2 ^ k) =>
          decide (w = (liftLeftHalf k g).j₁ ∨ w = (liftLeftHalf k g).j₂)) =
          (fun g : ABNTwoQubitGate (2 ^ k) => decide (wL = g.j₁ ∨ wL = g.j₂)) := by
        funext g; simp [liftLeftHalf, wL, Fin.ext_iff]
      have hR_empty : (L₂.filter ((fun g : ABNTwoQubitGate (2 ^ (k + 1)) =>
          decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftRightHalf k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g _ hg
        change decide (w = (liftRightHalf k g).j₁ ∨ w = (liftRightHalf k g).j₂) = true at hg
        rw [decide_eq_true_eq] at hg
        rcases hg with h | h
        · have hv := congrArg (@Fin.val (2 ^ (k + 1))) h; dsimp [liftRightHalf] at hv; omega
        · have hv := congrArg (@Fin.val (2 ^ (k + 1))) h; dsimp [liftRightHalf] at hv; omega
      have hR_len : (L₂.filter ((fun g : ABNTwoQubitGate (2 ^ (k + 1)) =>
          decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftRightHalf k)).length = 0 := by
        rw [hR_empty]; rfl
      change (L₁.filter (fun g => decide (w = (liftLeftHalf k g).j₁ ∨ w = (liftLeftHalf k g).j₂))).length +
        (L₂.filter ((fun g => decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftRightHalf k)).length = 1
      rw [hL_pred, hR_len, add_zero]
      exact h1.2 wL
    · have hw' : w.1 - 2 ^ k < 2 ^ k := by
        have := lt_two_pow_succ_double w.2; omega
      let wR : Fin (2 ^ k) := ⟨w.1 - 2 ^ k, hw'⟩
      have hL_empty : (L₁.filter ((fun g : ABNTwoQubitGate (2 ^ (k + 1)) =>
          decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftLeftHalf k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro g _ hg
        change decide (w = (liftLeftHalf k g).j₁ ∨ w = (liftLeftHalf k g).j₂) = true at hg
        rw [decide_eq_true_eq] at hg
        rcases hg with h | h
        · have hv := congrArg (@Fin.val (2 ^ (k + 1))) h
          dsimp [liftLeftHalf] at hv; have := g.j₁.2; omega
        · have hv := congrArg (@Fin.val (2 ^ (k + 1))) h
          dsimp [liftLeftHalf] at hv; have := g.j₂.2; omega
      have hL_len : (L₁.filter ((fun g : ABNTwoQubitGate (2 ^ (k + 1)) =>
          decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftLeftHalf k)).length = 0 := by
        rw [hL_empty]; rfl
      have hR_pred : (fun g : ABNTwoQubitGate (2 ^ k) =>
          decide (w = (liftRightHalf k g).j₁ ∨ w = (liftRightHalf k g).j₂)) =
          (fun g : ABNTwoQubitGate (2 ^ k) => decide (wR = g.j₁ ∨ wR = g.j₂)) := by
        funext g
        simp only [liftRightHalf, decide_eq_decide, Fin.ext_iff]
        dsimp [wR]; omega
      change (L₁.filter ((fun g => decide (w = g.j₁ ∨ w = g.j₂)) ∘ liftLeftHalf k)).length +
        (L₂.filter (fun g => decide (w = (liftRightHalf k g).j₁ ∨ w = (liftRightHalf k g).j₂))).length = 1
      rw [hL_len, zero_add, hR_pred]
      exact h2.2 wR

/-- Single-block wire-partitioning gate list implementing level `s` of the height-`k` dyadic
`CNOT` fanout tree on `2^k` wires (`k ≥ 1`). -/
def blockCnotLevelGates : ∀ (k : ℕ), 1 ≤ k → ℕ → List (ABNTwoQubitGate (2 ^ k))
  | k, hk, 0 => topStrideGates k hk gateCNOT
  | k, hk, s + 1 =>
      match k with
      | 0 => absurd hk (by omega)
      | 1 => topStrideGates 1 hk gateId2
      | k' + 2 =>
          let sub := blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s
          sub.map (liftLeftHalf (k' + 1)) ++ sub.map (liftRightHalf (k' + 1))

theorem length_blockCnotLevelGates :
    ∀ (k : ℕ) (hk : 1 ≤ k) (s : ℕ), (blockCnotLevelGates k hk s).length = 2 ^ (k - 1)
  | k, hk, 0 => length_topStrideGates k hk gateCNOT
  | 1, hk, _ + 1 => length_topStrideGates 1 hk gateId2
  | k' + 2, _, s + 1 => by
      simp only [blockCnotLevelGates, List.length_append, List.length_map,
        length_blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s]
      have h1 : k' + 2 - 1 = k' + 1 := by omega
      have h2 : k' + 1 - 1 = k' := by omega
      rw [h1, h2, Nat.pow_succ]; omega

theorem isWirePartitionLayer_blockCnotLevelGates :
    ∀ (k : ℕ) (hk : 1 ≤ k) (s : ℕ), IsWirePartitionLayer (blockCnotLevelGates k hk s)
  | k, hk, 0 => isWirePartitionLayer_topStrideGates k hk gateCNOT_mem_unitaryGroup
  | 1, hk, _ + 1 => isWirePartitionLayer_topStrideGates 1 hk gateId2_mem_unitaryGroup
  | k' + 2, _, s + 1 =>
      isWirePartitionLayer_halves
        (isWirePartitionLayer_blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s)
        (isWirePartitionLayer_blockCnotLevelGates (k' + 1) (Nat.succ_pos k') s)

/-- Single-block gate list at depth layer `ℓ : ℕ`:
- `ℓ = 0`: Hadamard on root wire `0` (`topStrideGates k hk gateHadLeft`);
- `1 ≤ ℓ ≤ k`: dyadic `CNOT` fanout level `s = ℓ - 1`;
- `ℓ > k`: identity padding (`topStrideGates k hk gateId2`). -/
def blockLayerGates (k : ℕ) (hk : 1 ≤ k) : ℕ → List (ABNTwoQubitGate (2 ^ k))
  | 0 => topStrideGates k hk gateHadLeft
  | s + 1 =>
      if s < k then blockCnotLevelGates k hk s
      else topStrideGates k hk gateId2

@[simp] theorem length_blockLayerGates (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) :
    (blockLayerGates k hk ℓ).length = 2 ^ (k - 1) := by
  cases ℓ with
  | zero => exact length_topStrideGates k hk gateHadLeft
  | succ s =>
      dsimp only [blockLayerGates]
      split_ifs
      · exact length_blockCnotLevelGates k hk s
      · exact length_topStrideGates k hk gateId2

theorem isWirePartitionLayer_blockLayerGates (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) :
    IsWirePartitionLayer (blockLayerGates k hk ℓ) := by
  cases ℓ with
  | zero => exact isWirePartitionLayer_topStrideGates k hk gateHadLeft_mem_unitaryGroup
  | succ s =>
      dsimp only [blockLayerGates]
      split_ifs
      · exact isWirePartitionLayer_blockCnotLevelGates k hk s
      · exact isWirePartitionLayer_topStrideGates k hk gateId2_mem_unitaryGroup

theorem blockLayerGates_eq_id_of_gt {k : ℕ} (hk : 1 ≤ k) {ℓ : ℕ} (hgt : k < ℓ) :
    ∀ g ∈ blockLayerGates k hk ℓ, g.U = 1 := by
  cases ℓ with
  | zero => omega
  | succ s =>
      have hnot : ¬ (s < k) := by omega
      unfold blockLayerGates
      simp only [hnot, ↓reduceIte, topStrideGates, List.mem_map]
      rintro g ⟨j, _, rfl⟩
      dsimp
      split_ifs <;> rfl

/-! ## 3. Block-Wire Bijection and Tiled `2^D`-Wire Circuit `abnTreeLayers` -/

theorem pow_sub_mul_pow {k D : ℕ} (hk : k ≤ D) : 2 ^ (D - k) * 2 ^ k = 2 ^ D := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]

/-- Block index `r ∈ Fin (2^(D - k))` of wire `w ∈ Fin (2^D)`. -/
def wireBlock {k D : ℕ} (hk : k ≤ D) (w : Fin (2 ^ D)) : Fin (2 ^ (D - k)) :=
  ⟨w.1 / 2 ^ k, by
    have h1 : w.1 < 2 ^ k * 2 ^ (D - k) := by
      have hw := w.2
      have hpow := pow_sub_mul_pow hk
      linarith
    exact Nat.div_lt_of_lt_mul h1⟩

/-- Local intra-block wire index `u ∈ Fin (2^k)` of wire `w ∈ Fin (2^D)`. -/
def wireLocal (k : ℕ) {D : ℕ} (w : Fin (2 ^ D)) : Fin (2 ^ k) :=
  ⟨w.1 % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

/-- Global wire index `r * 2^k + u ∈ Fin (2^D)` from block `r` and local wire `u`. -/
def mkWire {k D : ℕ} (hk : k ≤ D) (r : Fin (2 ^ (D - k))) (u : Fin (2 ^ k)) : Fin (2 ^ D) :=
  ⟨r.1 * 2 ^ k + u.1, by
    rw [← pow_sub_mul_pow hk]
    have hr : r.1 + 1 ≤ 2 ^ (D - k) := r.2
    have hmul : (r.1 + 1) * 2 ^ k ≤ 2 ^ (D - k) * 2 ^ k := Nat.mul_le_mul_right _ hr
    have hu := u.2
    nlinarith⟩

@[simp] theorem wireBlock_mkWire {k D : ℕ} (hk : k ≤ D)
    (r : Fin (2 ^ (D - k))) (u : Fin (2 ^ k)) :
    wireBlock hk (mkWire hk r u) = r := by
  apply Fin.ext
  dsimp [wireBlock, mkWire]
  have hpos : 0 < 2 ^ k := by positivity
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt u.2, zero_add]

@[simp] theorem wireLocal_mkWire {k D : ℕ} (hk : k ≤ D)
    (r : Fin (2 ^ (D - k))) (u : Fin (2 ^ k)) :
    wireLocal k (mkWire hk r u) = u := by
  apply Fin.ext
  dsimp [wireLocal, mkWire]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]

@[simp] theorem mkWire_block_local {k D : ℕ} (hk : k ≤ D) (w : Fin (2 ^ D)) :
    mkWire hk (wireBlock hk w) (wireLocal k w) = w := by
  apply Fin.ext
  dsimp [mkWire, wireBlock, wireLocal]
  have := Nat.div_add_mod w.1 (2 ^ k)
  linarith

/-- Equivalence `(Fin (2^(D - k)) × Fin (2^k)) ≃ Fin (2^D)`. -/
def wireBlockEquiv {k D : ℕ} (hk : k ≤ D) :
    (Fin (2 ^ (D - k)) × Fin (2 ^ k)) ≃ Fin (2 ^ D) where
  toFun p := mkWire hk p.1 p.2
  invFun w := (wireBlock hk w, wireLocal k w)
  left_inv p := Prod.ext (wireBlock_mkWire hk p.1 p.2) (wireLocal_mkWire hk p.1 p.2)
  right_inv w := mkWire_block_local hk w

/-- Slice an `n = 2^D`-wire output string `y : ABNOut (2^D)` onto block `r : Fin (2^(D - k))`. -/
def blockSlice {k D : ℕ} (hk : k ≤ D) (y : ABNOut (2 ^ D)) (r : Fin (2 ^ (D - k))) :
    TreeBits k :=
  fun u => y (mkWire hk r u)

/-- Slice a bulk configuration `b : ABNBulk (2^D) D` onto block `r : Fin (2^(D - k))`. -/
def blockBulkSlice {k D : ℕ} (hk : k ≤ D) (b : ABNBulk (2 ^ D) D) (r : Fin (2 ^ (D - k))) :
    ABNBulk (2 ^ k) D :=
  fun (ℓ, u, h) => b (ℓ, mkWire hk r u, h)

/-- Equivalence `ABNOut (2^D) ≃ (Fin (2^(D - k)) → TreeBits k)`. -/
def outBlockEquiv {k D : ℕ} (hk : k ≤ D) :
    ABNOut (2 ^ D) ≃ (Fin (2 ^ (D - k)) → TreeBits k) where
  toFun y := blockSlice hk y
  invFun f w := f (wireBlock hk w) (wireLocal k w)
  left_inv y := by funext w; simp [blockSlice]
  right_inv f := by funext r u; simp [blockSlice]

/-- Equivalence `ABNBulk (2^D) D ≃ (Fin (2^(D - k)) → ABNBulk (2^ k) D)`. -/
def bulkBlockEquiv {k D : ℕ} (hk : k ≤ D) :
    ABNBulk (2 ^ D) D ≃ (Fin (2 ^ (D - k)) → ABNBulk (2 ^ k) D) where
  toFun b := blockBulkSlice hk b
  invFun f loc := f (wireBlock hk loc.2.1) (loc.1, wireLocal k loc.2.1, loc.2.2)
  left_inv b := by funext ⟨ℓ, w, h⟩; simp [blockBulkSlice]
  right_inv f := by funext r ⟨ℓ, u, h⟩; simp [blockBulkSlice]

/-- Lift a single-block 2-qubit gate on `2^k` wires into block `r : Fin (2^(D - k))` of `2^D`. -/
def liftBlockGate {k D : ℕ} (hk : k ≤ D) (r : Fin (2 ^ (D - k)))
    (g : ABNTwoQubitGate (2 ^ k)) : ABNTwoQubitGate (2 ^ D) where
  j₁ := mkWire hk r g.j₁
  j₂ := mkWire hk r g.j₂
  hne := by
    intro h
    apply g.hne
    have := congrArg (wireLocal k) h
    simpa using this
  U := g.U

/-- Tiled `2^D`-wire circuit `abnTreeLayers D k`: `R = 2^(D - k)` parallel disjoint copies of
`blockLayerGates k` across `Fin D`. -/
def abnTreeLayers (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (ℓ : Fin D) :
    List (ABNTwoQubitGate (2 ^ D)) :=
  (List.finRange (2 ^ (D - k))).flatMap fun r =>
    (blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r)

theorem sameBlock_of_mem_abnTreeLayers {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D)
    (ℓ : Fin D) {g : ABNTwoQubitGate (2 ^ D)} (hg : g ∈ abnTreeLayers D k hk1 hkD ℓ) :
    ∃ (r : Fin (2 ^ (D - k))) (g₀ : ABNTwoQubitGate (2 ^ k)),
      g₀ ∈ blockLayerGates k hk1 ℓ.1 ∧ g = liftBlockGate hkD r g₀ ∧
      wireBlock hkD g.j₁ = r ∧ wireBlock hkD g.j₂ = r := by
  unfold abnTreeLayers at hg
  rw [List.mem_flatMap] at hg
  rcases hg with ⟨r, _, hg_map⟩
  rw [List.mem_map] at hg_map
  rcases hg_map with ⟨g₀, hg₀, rfl⟩
  exact ⟨r, g₀, hg₀, rfl, wireBlock_mkWire hkD r g₀.j₁, wireBlock_mkWire hkD r g₀.j₂⟩

theorem length_abnTreeLayers (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (ℓ : Fin D) :
    (abnTreeLayers D k hk1 hkD ℓ).length = 2 ^ (D - 1) := by
  unfold abnTreeLayers
  rw [List.length_flatMap]
  have hmap : List.map (fun r : Fin (2 ^ (D - k)) =>
      ((blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r)).length)
      (List.finRange (2 ^ (D - k))) =
      List.replicate (2 ^ (D - k)) (2 ^ (k - 1)) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [length_blockLayerGates]
  rw [hmap, List.sum_replicate, smul_eq_mul, ← Nat.pow_add]
  congr 1
  omega

theorem abnTermCount_abnTreeLayers (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) :
    abnTermCount (2 ^ D) (abnTreeLayers D k hk1 hkD) = 2 ^ D + D * 2 ^ (D - 1) := by
  unfold abnTermCount
  simp [length_abnTreeLayers D k hk1 hkD]

theorem finalLayer_abnTreeLayers_eq_one {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k + 2 ≤ D) :
    ∀ g ∈ abnTreeLayers D k hk1 (by omega) ⟨D - 1, by omega⟩, g.U = 1 := by
  intro g hg
  obtain ⟨r, g₀, hg₀, rfl, _, _⟩ := sameBlock_of_mem_abnTreeLayers hk1 (by omega) _ hg
  exact blockLayerGates_eq_id_of_gt hk1 (by dsimp; omega) g₀ hg₀

theorem isWirePartitionLayer_abnTreeLayers (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (ℓ : Fin D) :
    IsWirePartitionLayer (abnTreeLayers D k hk1 hkD ℓ) := by
  have hblk := isWirePartitionLayer_blockLayerGates k hk1 ℓ.1
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨_, g₀, hg₀, rfl, _, _⟩ := sameBlock_of_mem_abnTreeLayers hk1 hkD ℓ hg
    exact hblk.1 g₀ hg₀
  · intro w
    unfold abnTreeLayers
    rw [List.filter_flatMap, List.length_flatMap]
    let r₀ := wireBlock hkD w
    let u₀ := wireLocal k w
    have hsum_eq : ∀ L : List (Fin (2 ^ (D - k))),
        (L.map fun r =>
          (((blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r)).filter fun g =>
            decide (w = g.j₁ ∨ w = g.j₂)).length).sum =
        (L.filter fun r => decide (r = r₀)).length := by
      intro L
      induction L with
      | nil => rfl
      | cons r rs ih =>
          rw [List.map_cons, List.sum_cons]
          by_cases hr : r = r₀
          · subst hr
            have hhead : (((blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r₀)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 1 := by
              rw [List.filter_map, List.length_map]
              have hcongr : List.filter
                  ((fun g : ABNTwoQubitGate (2 ^ D) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftBlockGate hkD r₀)
                  (blockLayerGates k hk1 ℓ.1) =
                  List.filter (fun g₀ : ABNTwoQubitGate (2 ^ k) => decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂))
                    (blockLayerGates k hk1 ℓ.1) := by
                refine List.filter_congr fun g₀ _ => ?_
                change decide (w = (liftBlockGate hkD r₀ g₀).j₁ ∨ w = (liftBlockGate hkD r₀ g₀).j₂) =
                  decide (u₀ = g₀.j₁ ∨ u₀ = g₀.j₂)
                rw [decide_eq_decide]
                dsimp [liftBlockGate]
                constructor
                · rintro (h1 | h2)
                  · left; have := congrArg (wireLocal k) h1; simpa [u₀] using this
                  · right; have := congrArg (wireLocal k) h2; simpa [u₀] using this
                · rintro (h1 | h2)
                  · left; rw [← mkWire_block_local hkD w, ← h1]
                  · right; rw [← mkWire_block_local hkD w, ← h2]
              rw [hcongr]
              exact hblk.2 u₀
            rw [hhead, ih, List.filter_cons_of_pos (by simp), List.length_cons]
            omega
          · have hhead : (((blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r)).filter
                fun g => decide (w = g.j₁ ∨ w = g.j₂)).length = 0 := by
              rw [List.filter_map, List.length_map]
              have hempty : ((blockLayerGates k hk1 ℓ.1).filter
                  ((fun g : ABNTwoQubitGate (2 ^ D) => decide (w = g.j₁ ∨ w = g.j₂)) ∘
                    liftBlockGate hkD r)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro g₀ _ hg₀
                change decide (w = (liftBlockGate hkD r g₀).j₁ ∨ w = (liftBlockGate hkD r g₀).j₂) = true at hg₀
                rw [decide_eq_true_eq] at hg₀
                dsimp [liftBlockGate] at hg₀
                rcases hg₀ with h1 | h2
                · have := congrArg (wireBlock hkD) h1; simp at this; exact hr this.symm
                · have := congrArg (wireBlock hkD) h2; simp at this; exact hr this.symm
              rw [hempty]; rfl
            rw [hhead, zero_add, ih, List.filter_cons_of_neg (by simp [hr])]
    rw [hsum_eq]
    exact length_filter_finRange_eq r₀

/-! ## 4. Propagated Bell Paulis, Canonical `ABN24` Ground State, and Output-Sign-Flipped State -/

/-- The `2 × 2` propagated Pauli operator `p_B` associated with `ABNBellLabel` via
`|Φ_p⟩ = (I ⊗ p_B) |Φ_I⟩` (`bXZ` corresponds to `Z · X = !![0, 1; -1, 0]`). -/
def ABNBellLabel.pauliMat : ABNBellLabel → Matrix (Fin 2) (Fin 2) ℂ
  | .bI  => !![1, 0; 0, 1]
  | .bX  => !![0, 1; 1, 0]
  | .bXZ => !![0, 1; -1, 0]
  | .bZ  => !![1, 0; 0, -1]

theorem ABNBellLabel.vec_eq_pauliMat (p : ABNBellLabel) (a b : Fin 2) :
    p.vec (a, b) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * p.pauliMat b a := by
  cases p <;> fin_cases a <;> fin_cases b <;>
    simp [ABNBellLabel.vec, ABNBellLabel.pauliMat]

theorem ABNBellLabel.pauliMat_mem_unitaryGroup (p : ABNBellLabel) :
    p.pauliMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  cases p <;> fin_cases a <;> fin_cases b <;>
    simp [ABNBellLabel.pauliMat, Matrix.star_apply]

/-- Fundamental 2-qubit teleportation contraction identity:
`∑_{p ∈ P} |Φ_p⟩_{(a, b)} · (p_B)_{(c, d)} = √2 · δ_{a, d} · δ_{b, c}`. -/
theorem ABNBellLabel.sum_vec_mul_pauliMat (a b c d : Fin 2) :
    (∑ p : ABNBellLabel, p.vec (a, b) * p.pauliMat c d) =
      if a = d ∧ b = c then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hsum : (∑ p : ABNBellLabel, p.vec (a, b) * p.pauliMat c d) =
      ABNBellLabel.bI.vec (a, b) * ABNBellLabel.bI.pauliMat c d +
      ABNBellLabel.bX.vec (a, b) * ABNBellLabel.bX.pauliMat c d +
      ABNBellLabel.bXZ.vec (a, b) * ABNBellLabel.bXZ.pauliMat c d +
      ABNBellLabel.bZ.vec (a, b) * ABNBellLabel.bZ.pauliMat c d := by
    have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
    rw [huniv]
    simp [add_assoc]
  rw [hsum]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    · simp only [ABNBellLabel.vec, ABNBellLabel.pauliMat, Matrix.of_apply]
      dsimp
      norm_num
      try exact c_two_inv_sqrt_two

/-- Orthonormality of the four 2-qubit Bell states `|Φ_p⟩` (`p ∈ ABNBellLabel`). -/
theorem ABNBellLabel.sum_star_vec_mul_vec (p q : ABNBellLabel) :
    (∑ ab : Fin 2 × Fin 2, star (p.vec ab) * q.vec ab) = if p = q then 1 else 0 := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  cases p <;> cases q <;>
    · simp only [ABNBellLabel.vec]
      norm_num
      try exact c_inv_sqrt_two_add

/-- Completeness of the four 2-qubit Bell projectors: `∑_p |Φ_p⟩⟨Φ_p| = I_4`. -/
theorem ABNBellLabel.sum_vec_mul_star_vec (ab cd : Fin 2 × Fin 2) :
    (∑ p : ABNBellLabel, p.vec ab * star (p.vec cd)) = if ab = cd then 1 else 0 := by
  have hsum : (∑ p : ABNBellLabel, p.vec ab * star (p.vec cd)) =
      ABNBellLabel.bI.vec ab * star (ABNBellLabel.bI.vec cd) +
      ABNBellLabel.bX.vec ab * star (ABNBellLabel.bX.vec cd) +
      ABNBellLabel.bXZ.vec ab * star (ABNBellLabel.bXZ.vec cd) +
      ABNBellLabel.bZ.vec ab * star (ABNBellLabel.bZ.vec cd) := by
    have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
    rw [huniv]; simp [add_assoc]
  rw [hsum]
  fin_cases ab <;> fin_cases cd <;>
    · simp only [ABNBellLabel.vec, Prod.mk.injEq]
      norm_num
      try exact c_inv_sqrt_two_add

/-- Tensor-product `m`-qubit operator `⨂_{u < m} (P u).pauliMat` on `ABNOut m`. -/
def bellPauliStringOp {m : ℕ} (P : Fin m → ABNBellLabel) : Matrix (ABNOut m) (ABNOut m) ℂ :=
  Matrix.of fun x y => ∏ u : Fin m, (P u).pauliMat (x u) (y u)

theorem bellPauliStringOp_mem_unitaryGroup {m : ℕ} (P : Fin m → ABNBellLabel) :
    bellPauliStringOp P ∈ Matrix.unitaryGroup (ABNOut m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hprod : (∑ y : ABNOut m, bellPauliStringOp P x y * (star (bellPauliStringOp P)) y z) =
      ∏ u : Fin m, ∑ b : Fin 2, (P u).pauliMat (x u) b * star ((P u).pauliMat (z u) b) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [bellPauliStringOp, Matrix.star_apply, Matrix.of_apply, ← Finset.prod_mul_distrib,
      star_prod]
  rw [hprod]
  have hunit : ∀ u : Fin m,
      (∑ b : Fin 2, (P u).pauliMat (x u) b * star ((P u).pauliMat (z u) b)) =
        if x u = z u then 1 else 0 := by
    intro u
    have hu := (Matrix.mem_unitaryGroup_iff.mp (P u).pauliMat_mem_unitaryGroup)
    have hentry := congrFun (congrFun hu (x u)) (z u)
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using hentry
  simp_rw [hunit]
  by_cases hxz : x = z
  · subst hxz; simp
  · simp only [hxz, ↓reduceIte]
    have hex : ∃ u : Fin m, x u ≠ z u := by
      by_contra hall
      apply hxz; funext u
      by_contra hne; exact hall ⟨u, hne⟩
    rcases hex with ⟨u₀, hu₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])

theorem abnGateUnitary_mem_unitaryGroup {m : ℕ} (g : ABNTwoQubitGate m)
    (hU : g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    abnGateUnitary g ∈ Matrix.unitaryGroup (ABNOut m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hUU := Matrix.mem_unitaryGroup_iff.mp hU
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hrest : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = z w
  · let mkY : Fin 2 × Fin 2 → ABNOut m := fun ab w =>
      if w = g.j₁ then ab.1 else if w = g.j₂ then ab.2 else x w
    let S : Finset (ABNOut m) :=
      Finset.univ.filter fun y => ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w
    have hrestrict : (∑ y : ABNOut m, abnGateUnitary g x y * (star (abnGateUnitary g)) y z) =
        ∑ y ∈ S, abnGateUnitary g x y * (star (abnGateUnitary g)) y z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun y _ hy => ?_
      have hnot : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w) := by
        simpa [S] using hy
      simp [abnGateUnitary, hnot]
    have hsum_4 : (∑ y ∈ S, abnGateUnitary g x y * (star (abnGateUnitary g)) y z) =
        ∑ ab : Fin 2 × Fin 2,
          g.U (x g.j₁, x g.j₂) ab * star (g.U (z g.j₁, z g.j₂) ab) := by
      symm
      refine Finset.sum_bij (fun ab _ => mkY ab) ?_ ?_ ?_ ?_
      · intro ab _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hw1 hw2
        simp [mkY, hw1, hw2]
      · intro ab₁ _ ab₂ _ heq
        have h1 := congrFun heq g.j₁
        have h2 := congrFun heq g.j₂
        simp [mkY, Ne.symm g.hne] at h1 h2
        exact Prod.ext h1 h2
      · intro y hy
        have hxy : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w :=
          (Finset.mem_filter.mp hy).2
        refine ⟨(y g.j₁, y g.j₂), Finset.mem_univ _, ?_⟩
        funext w
        dsimp [mkY]
        by_cases hw1 : w = g.j₁
        · subst hw1; simp
        · by_cases hw2 : w = g.j₂
          · subst hw2; simp [hw1]
          · simp [hw1, hw2, hxy w hw1 hw2]
      · intro ab _
        have h1 : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = mkY ab w := by
          intro w hw1 hw2; simp [mkY, hw1, hw2]
        have h2 : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → z w = mkY ab w := by
          intro w hw1 hw2; simp [mkY, hw1, hw2, (hrest w hw1 hw2).symm]
        have hj1 : mkY ab g.j₁ = ab.1 := by simp [mkY]
        have hj2 : mkY ab g.j₂ = ab.2 := by simp [mkY, Ne.symm g.hne]
        change g.U (x g.j₁, x g.j₂) ab * star (g.U (z g.j₁, z g.j₂) ab) =
          abnGateUnitary g x (mkY ab) * star (abnGateUnitary g z (mkY ab))
        unfold abnGateUnitary
        simp only [Matrix.of_apply, hj1, hj2]
        split_ifs; rfl
    rw [hrestrict, hsum_4]
    have hU_entry := congrFun (congrFun hUU (x g.j₁, x g.j₂)) (z g.j₁, z g.j₂)
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, Prod.mk.injEq] at hU_entry
    rw [hU_entry]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [hxz, ite_false, ite_eq_right_iff, and_imp]
      intro h1 h2
      exfalso; apply hxz
      funext w
      by_cases hw1 : w = g.j₁
      · subst hw1; exact h1
      · by_cases hw2 : w = g.j₂
        · subst hw2; exact h2
        · exact hrest w hw1 hw2
  · have hzero : ∀ y : ABNOut m, abnGateUnitary g x y * (star (abnGateUnitary g)) y z = 0 := by
      intro y
      by_cases hxy : ∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w
      · have hzy : ¬ (∀ w : Fin m, w ≠ g.j₁ → w ≠ g.j₂ → z w = y w) := by
          intro hzy
          apply hrest
          intro w hw1 hw2
          exact (hxy w hw1 hw2).trans (hzy w hw1 hw2).symm
        change abnGateUnitary g x y * star (abnGateUnitary g z y) = 0
        unfold abnGateUnitary
        simp only [Matrix.of_apply, hzy, ↓reduceIte, star_zero, mul_zero]
      · unfold abnGateUnitary
        simp only [Matrix.of_apply, hxy, ↓reduceIte, zero_mul]
    have hxz : x ≠ z := by
      rintro rfl; exact hrest (fun _ _ _ => rfl)
    simp_rw [hzero]
    simp [hxz]

theorem list_prod_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) (hL : ∀ M ∈ L, M ∈ Matrix.unitaryGroup ι ℂ) :
    L.prod ∈ Matrix.unitaryGroup ι ℂ := by
  induction L with
  | nil => simp
  | cons M Ms ih =>
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ (hL M List.mem_cons_self)
        (ih fun N hN => hL N (List.mem_cons_of_mem M hN))

theorem isUnitVec_mulVec_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {ψ : ι → ℂ} (hψ : IsUnitVec ψ) : IsUnitVec (U *ᵥ ψ) := by
  have hU' : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  unfold IsUnitVec at hψ ⊢
  have hnorm_re : ∀ v : ι → ℂ, (∑ x : ι, ‖v x‖ ^ 2) = (star v ⬝ᵥ v).re := by
    intro v
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  rw [hnorm_re, Matrix.star_mulVec]
  have hUU : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU'
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, ← hnorm_re]
  exact hψ

/-- All-zero computational basis ket `|0^m⟩` on `ABNOut m`. -/
def zeroOutKet (m : ℕ) : ABNOut m → ℂ :=
  fun y => if y = 0 then 1 else 0

theorem isUnitVec_zeroOutKet (m : ℕ) : IsUnitVec (zeroOutKet m) := by
  unfold IsUnitVec zeroOutKet
  rw [Finset.sum_eq_single (0 : ABNOut m)]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unitary matrix of single-block depth layer `ℓ` on `2^k` wires. -/
def blockLayerUnitary (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) : Matrix (ABNOut (2 ^ k)) (ABNOut (2 ^ k)) ℂ :=
  ((blockLayerGates k hk ℓ).map abnGateUnitary).prod

theorem blockLayerUnitary_mem_unitaryGroup (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ) :
    blockLayerUnitary k hk ℓ ∈ Matrix.unitaryGroup (ABNOut (2 ^ k)) ℂ := by
  unfold blockLayerUnitary
  apply list_prod_mem_unitaryGroup
  intro M hM
  rw [List.mem_map] at hM
  rcases hM with ⟨g, hg, rfl⟩
  exact abnGateUnitary_mem_unitaryGroup g ((isWirePartitionLayer_blockLayerGates k hk ℓ).1 g hg)

/-- Propagated `2^k`-wire output state `W_{D-1} P_{D-1} ... W_0 P_0 |0^(2^k)⟩` for a single-block
Bell configuration `P : Fin d × Fin (2^k) → ABNBellLabel` (`ABN24` Section 2.2, p. 7). -/
def blockBellCircuitVec (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ), (Fin d × Fin (2 ^ k) → ABNBellLabel) → (ABNOut (2 ^ k) → ℂ)
  | 0, _ => zeroOutKet (2 ^ k)
  | d + 1, P =>
      let prev := blockBellCircuitVec k hk d (fun (i, u) => P (i.castSucc, u))
      let Pd := bellPauliStringOp (fun u => P (Fin.last d, u))
      blockLayerUnitary k hk d *ᵥ (Pd *ᵥ prev)

theorem isUnitVec_blockBellCircuitVec (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (P : Fin d × Fin (2 ^ k) → ABNBellLabel),
      IsUnitVec (blockBellCircuitVec k hk d P)
  | 0, _ => isUnitVec_zeroOutKet (2 ^ k)
  | d + 1, P => by
      unfold blockBellCircuitVec
      apply isUnitVec_mulVec_unitary (blockLayerUnitary_mem_unitaryGroup k hk d)
      apply isUnitVec_mulVec_unitary (bellPauliStringOp_mem_unitaryGroup _)
      exact isUnitVec_blockBellCircuitVec k hk d _

/-- Product Bell vector `|Φ_P⟩` on `ABNBulk m D` for `P : Fin D × Fin m → ABNBellLabel`. -/
def blockBulkBellVec {m D : ℕ} (P : Fin D × Fin m → ABNBellLabel) (b : ABNBulk m D) : ℂ :=
  ∏ loc : Fin D × Fin m, (P loc).vec (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))

/-- Equivalence `ABNBulk m D ≃ (Fin D × Fin m → Fin 2 × Fin 2)` pairing `(0, 1)` at each `(ℓ, u)`. -/
def bulkPairEquiv (m D : ℕ) : ABNBulk m D ≃ (Fin D × Fin m → Fin 2 × Fin 2) where
  toFun b loc := (b (loc.1, loc.2, 0), b (loc.1, loc.2, 1))
  invFun f t := if t.2.2 = 0 then (f (t.1, t.2.1)).1 else (f (t.1, t.2.1)).2
  left_inv b := by
    funext ⟨ℓ, u, h⟩
    fin_cases h <;> rfl
  right_inv f := by
    funext ⟨ℓ, u⟩
    simp

theorem sum_star_blockBulkBellVec_mul {m D : ℕ}
    (P Q : Fin D × Fin m → ABNBellLabel) :
    (∑ b : ABNBulk m D, star (blockBulkBellVec P b) * blockBulkBellVec Q b) =
      if P = Q then 1 else 0 := by
  rw [← Equiv.sum_comp (bulkPairEquiv m D).symm]
  have hprod :
      (∑ f : Fin D × Fin m → Fin 2 × Fin 2,
        star (blockBulkBellVec P ((bulkPairEquiv m D).symm f)) *
          blockBulkBellVec Q ((bulkPairEquiv m D).symm f)) =
      ∏ loc : Fin D × Fin m,
        ∑ ab : Fin 2 × Fin 2, star ((P loc).vec ab) * (Q loc).vec ab := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold blockBulkBellVec
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun loc _ => ?_
    have h0 : (bulkPairEquiv m D).symm f (loc.1, loc.2, 0) = (f loc).1 := rfl
    have h1 : (bulkPairEquiv m D).symm f (loc.1, loc.2, 1) = (f loc).2 := rfl
    rw [h0, h1]
  rw [hprod]
  simp_rw [ABNBellLabel.sum_star_vec_mul_vec]
  by_cases hPQ : P = Q
  · subst hPQ; simp
  · simp only [hPQ, ↓reduceIte]
    have hex : ∃ loc : Fin D × Fin m, P loc ≠ Q loc := by
      by_contra hall
      apply hPQ; funext loc
      by_contra hne; exact hall ⟨loc, hne⟩
    rcases hex with ⟨loc₀, hloc₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ loc₀) (by simp [hloc₀])

/-- Normalized `ABN24` Bell weight `(1 + 3 δ^2)^(-D m / 2) · δ^|P|` on `D × m` shifted EPRs. -/
def blockBellWeight {m D : ℕ} (δ : ℝ) (P : Fin D × Fin m → ABNBellLabel) : ℝ :=
  ((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * m) *
    δ ^ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card

theorem sum_blockBellWeight_sq (m D : ℕ) (δ : ℝ) :
    (∑ P : Fin D × Fin m → ABNBellLabel, (blockBellWeight δ P) ^ 2) = 1 := by
  have hpos : 0 < 1 + 3 * δ ^ 2 := by positivity
  unfold blockBellWeight
  have hterm : ∀ P : Fin D × Fin m → ABNBellLabel,
      (((Real.sqrt (1 + 3 * δ ^ 2))⁻¹) ^ (D * m) *
        δ ^ (Finset.univ.filter fun loc : Fin D × Fin m => P loc ≠ .bI).card) ^ 2 =
      ((1 + 3 * δ ^ 2)⁻¹) ^ (D * m) *
        ∏ loc : Fin D × Fin m, (if P loc = .bI then (1 : ℝ) else δ ^ 2) := by
    intro P
    rw [mul_pow, ← pow_mul, mul_comm (D * m) 2, pow_mul, inv_pow, Real.sq_sqrt hpos.le]
    congr 1
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_prod :
      (∑ P : Fin D × Fin m → ABNBellLabel,
        ∏ loc : Fin D × Fin m, (if P loc = .bI then (1 : ℝ) else δ ^ 2)) =
      (1 + 3 * δ ^ 2) ^ (D * m) := by
    have hps := (Fintype.prod_sum (fun (_ : Fin D × Fin m) (p : ABNBellLabel) =>
      if p = .bI then (1 : ℝ) else δ ^ 2)).symm
    rw [hps]
    have hloc :
        (∑ p : ABNBellLabel, (if p = .bI then (1 : ℝ) else δ ^ 2)) = 1 + 3 * δ ^ 2 := by
      have huniv : (Finset.univ : Finset ABNBellLabel) = {.bI, .bX, .bXZ, .bZ} := rfl
      rw [huniv]
      simp
      ring
    simp_rw [hloc]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hsum_prod, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hpos.ne')]

/-- Single-block canonical `ABN24` ground state on `2^k` wires and depth `D`. -/
def blockGroundState (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ) : ABNVec (2 ^ k) D :=
  fun x =>
    ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
      ((blockBellWeight δ P : ℝ) : ℂ) * blockBulkBellVec P x.1 * blockBellCircuitVec k hk D P x.2

/-- Single-block output-sign-flipped state `τ_B(y) · blockGroundState(b, y)`. -/
def blockFlipState (D k B : ℕ) (hk : 1 ≤ k) (δ : ℝ) : ABNVec (2 ^ k) D :=
  fun x => ((treeCutSign B x.2 : ℝ) : ℂ) * blockGroundState D k hk δ x

theorem isUnitVec_blockGroundState (D k : ℕ) (hk : 1 ≤ k) (δ : ℝ) :
    IsUnitVec (blockGroundState D k hk δ) := by
  unfold IsUnitVec
  have hre : (∑ x : ABNSystem (2 ^ k) D, ‖blockGroundState D k hk δ x‖ ^ 2) =
      (∑ x : ABNSystem (2 ^ k) D,
        star (blockGroundState D k hk δ x) * blockGroundState D k hk δ x).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  rw [hre, Fintype.sum_prod_type]
  have hswap :
      (∑ b : ABNBulk (2 ^ k) D, ∑ y : ABNOut (2 ^ k),
        star (blockGroundState D k hk δ (b, y)) * blockGroundState D k hk δ (b, y)) =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (((blockBellWeight δ P * blockBellWeight δ Q : ℝ) : ℂ) *
            (∑ b : ABNBulk (2 ^ k) D, star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
            (∑ y : ABNOut (2 ^ k),
              star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D Q y)) := by
    calc (∑ b : ABNBulk (2 ^ k) D, ∑ y : ABNOut (2 ^ k),
            star (blockGroundState D k hk δ (b, y)) * blockGroundState D k hk δ (b, y))
        = ∑ b : ABNBulk (2 ^ k) D, ∑ y : ABNOut (2 ^ k),
            ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
              ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
                (((blockBellWeight δ P * blockBellWeight δ Q : ℝ) : ℂ) *
                  (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
                  (star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D Q y)) := by
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
            unfold blockGroundState
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ => ?_
            simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
            ring
      _ = ∑ P, ∑ Q, ∑ b, ∑ y,
            (((blockBellWeight δ P * blockBellWeight δ Q : ℝ) : ℂ) *
              (star (blockBulkBellVec P b) * blockBulkBellVec Q b) *
              (star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D Q y)) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun P _ => ?_
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
      _ = _ := by
            refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
            simp_rw [mul_assoc, ← Finset.mul_sum, ← mul_assoc]
            rw [← Finset.sum_mul]
            ring
  rw [hswap]
  simp_rw [sum_star_blockBulkBellVec_mul]
  have hdiag :
      (∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (((blockBellWeight δ P * blockBellWeight δ Q : ℝ) : ℂ) *
            (if P = Q then (1 : ℂ) else 0) *
            (∑ y : ABNOut (2 ^ k),
              star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D Q y))) =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
        (((blockBellWeight δ P ^ 2 : ℝ) : ℂ) *
          (∑ y : ABNOut (2 ^ k),
            star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D P y)) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_eq_single P]
    · simp [sq]
    · intro Q _ hQP; simp [Ne.symm hQP]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag, Complex.re_sum]
  have hunit_P : ∀ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
      ((((blockBellWeight δ P ^ 2 : ℝ) : ℂ) *
        (∑ y : ABNOut (2 ^ k),
          star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D P y))).re =
      blockBellWeight δ P ^ 2 := by
    intro P
    have h1 := isUnitVec_blockBellCircuitVec k hk D P
    unfold IsUnitVec at h1
    have hsum_y : (∑ y : ABNOut (2 ^ k),
        star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D P y) = 1 := by
      have heq : ∀ y : ABNOut (2 ^ k),
          star (blockBellCircuitVec k hk D P y) * blockBellCircuitVec k hk D P y =
          ((‖blockBellCircuitVec k hk D P y‖ ^ 2 : ℝ) : ℂ) := by
        intro y
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      simp_rw [heq, ← Complex.ofReal_sum, h1, Complex.ofReal_one]
    rw [hsum_y, mul_one, Complex.ofReal_re]
  simp_rw [hunit_P]
  exact sum_blockBellWeight_sq (2 ^ k) D δ

theorem isUnitVec_blockFlipState (D k B : ℕ) (hk : 1 ≤ k) (δ : ℝ) :
    IsUnitVec (blockFlipState D k B hk δ) := by
  unfold IsUnitVec blockFlipState
  have hpt : ∀ x : ABNSystem (2 ^ k) D,
      ‖((treeCutSign B x.2 : ℝ) : ℂ) * blockGroundState D k hk δ x‖ ^ 2 =
        ‖blockGroundState D k hk δ x‖ ^ 2 := by
    intro x
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      treeCutSign_sq, one_mul]
  simp_rw [hpt]
  exact isUnitVec_blockGroundState D k hk δ

/-- Full `n = 2^D`-wire canonical `ABN24` ground state `Ψgs = ⨂_{r < 2^(D-k)} blockGroundState`. -/
def abnGroundState (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ) : ABNVec (2 ^ D) D :=
  fun x =>
    ∏ r : Fin (2 ^ (D - k)),
      blockGroundState D k hk1 δ (blockBulkSlice hkD x.1 r, blockSlice hkD x.2 r)

/-- Full `n = 2^D`-wire output-column block-product sign `∏_{r < 2^(D-k)} treeCutSign B y^{(r)}`. -/
def abnOutCutSign (D k B : ℕ) (hkD : k ≤ D) (y : ABNOut (2 ^ D)) : ℝ :=
  ∏ r : Fin (2 ^ (D - k)), treeCutSign B (blockSlice hkD y r)

@[simp] theorem abnOutCutSign_sq (D k B : ℕ) (hkD : k ≤ D) (y : ABNOut (2 ^ D)) :
    (abnOutCutSign D k B hkD y) ^ 2 = 1 := by
  unfold abnOutCutSign
  rw [← Finset.prod_pow]
  simp

/-- Full `n = 2^D`-wire metastable sign-flipped state `Ψ(b, y) = abnOutCutSign(y) · Ψgs(b, y)`. -/
def abnFlipState (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ) : ABNVec (2 ^ D) D :=
  fun x => ((abnOutCutSign D k B hkD x.2 : ℝ) : ℂ) * abnGroundState D k hk1 hkD δ x

theorem abnFlipState_eq_prod_blockFlipState (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (b : ABNBulk (2 ^ D) D) (y : ABNOut (2 ^ D)) :
    abnFlipState D k B hk1 hkD δ (b, y) =
      ∏ r : Fin (2 ^ (D - k)),
        blockFlipState D k B hk1 δ (blockBulkSlice hkD b r, blockSlice hkD y r) := by
  unfold abnFlipState abnOutCutSign abnGroundState blockFlipState
  dsimp only
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]

theorem isUnitVec_abnGroundState (D k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ) :
    IsUnitVec (abnGroundState D k hk1 hkD δ) := by
  unfold IsUnitVec
  rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (bulkBlockEquiv hkD).symm]
  conv_lhs =>
    arg 2; ext fb
    rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ (fb : Fin (2 ^ (D - k)) → ABNBulk (2 ^ k) D)
      (fy : Fin (2 ^ (D - k)) → TreeBits k),
      ‖abnGroundState D k hk1 hkD δ
        ((bulkBlockEquiv hkD).symm fb, (outBlockEquiv hkD).symm fy)‖ ^ 2 =
      ∏ r : Fin (2 ^ (D - k)), ‖blockGroundState D k hk1 δ (fb r, fy r)‖ ^ 2 := by
    intro fb fy
    unfold abnGroundState
    dsimp only
    have hb : blockBulkSlice hkD ((bulkBlockEquiv hkD).symm fb) = fb :=
      (bulkBlockEquiv hkD).apply_symm_apply fb
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) = fy :=
      (outBlockEquiv hkD).apply_symm_apply fy
    rw [hb, hy, norm_prod, ← Finset.prod_pow]
  simp_rw [hpt]
  have hfy : ∀ fb : Fin (2 ^ (D - k)) → ABNBulk (2 ^ k) D,
      (∑ fy : Fin (2 ^ (D - k)) → TreeBits k,
        ∏ r : Fin (2 ^ (D - k)), ‖blockGroundState D k hk1 δ (fb r, fy r)‖ ^ 2) =
      ∏ r : Fin (2 ^ (D - k)), ∑ yr : TreeBits k, ‖blockGroundState D k hk1 δ (fb r, yr)‖ ^ 2 := by
    intro fb
    exact (Fintype.prod_sum fun r yr => ‖blockGroundState D k hk1 δ (fb r, yr)‖ ^ 2).symm
  simp_rw [hfy]
  rw [← Fintype.prod_sum (fun r br => ∑ yr : TreeBits k, ‖blockGroundState D k hk1 δ (br, yr)‖ ^ 2)]
  have h1 : (∑ br : ABNBulk (2 ^ k) D, ∑ yr : TreeBits k,
      ‖blockGroundState D k hk1 δ (br, yr)‖ ^ 2) = 1 := by
    have hunit := isUnitVec_blockGroundState D k hk1 δ
    unfold IsUnitVec at hunit
    rwa [Fintype.sum_prod_type] at hunit
  simp_rw [h1]
  simp

/-- **Universal Output-Diagonal Invariance Lemma:**
For any operator `M : ABNMat n D` that acts trivially on the output register (`x.2 ≠ y.2 → M x y = 0`)
and any real sign function `s : ABNOut n → ℝ` with `∀ y, (s y)^2 = 1`, multiplying `ψ` by `s(x.2)`
leaves `expVal M` identically unchanged! -/
theorem expVal_mul_outSign {n D : ℕ} (M : ABNMat n D)
    (hM : ∀ x y : ABNSystem n D, x.2 ≠ y.2 → M x y = 0)
    (s : ABNOut n → ℝ) (hs : ∀ y : ABNOut n, (s y) ^ 2 = 1)
    (ψ : ABNVec n D) :
    expVal M (fun x => ((s x.2 : ℝ) : ℂ) * ψ x) = expVal M ψ := by
  unfold expVal
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x.2 = y.2
  · rw [← hxy]
    have hsq : (((s x.2 : ℝ) : ℂ) * ((s x.2 : ℝ) : ℂ)) = 1 := by
      norm_cast; rw [← sq, hs x.2]
    have hring : (starRingEnd ℂ) (ψ x) * ((s x.2 : ℝ) : ℂ) *
        (M x y * (((s x.2 : ℝ) : ℂ) * ψ y)) =
        ((((s x.2 : ℝ) : ℂ) * ((s x.2 : ℝ) : ℂ))) *
          ((starRingEnd ℂ) (ψ x) * (M x y * ψ y)) := by ring
    rw [hring, hsq, one_mul]
  · rw [hM x y hxy]
    ring

theorem isUnitVec_abnFlipState (D k B : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (hgs : IsUnitVec (abnGroundState D k hk1 hkD δ)) :
    IsUnitVec (abnFlipState D k B hk1 hkD δ) := by
  unfold IsUnitVec abnFlipState
  have hpt : ∀ x : ABNSystem (2 ^ D) D,
      ‖((abnOutCutSign D k B hkD x.2 : ℝ) : ℂ) * abnGroundState D k hk1 hkD δ x‖ ^ 2 =
        ‖abnGroundState D k hk1 hkD δ x‖ ^ 2 := by
    intro x
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      abnOutCutSign_sq, one_mul]
  simp_rw [hpt]
  exact hgs

end

end TruthMines.Results.ABN24SuperpolynomialBarrier
