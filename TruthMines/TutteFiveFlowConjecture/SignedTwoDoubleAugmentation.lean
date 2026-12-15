import TruthMines.TutteFiveFlowConjecture.BalancedZeroDoubleAugmentation

/-!
# Nonzero-Flow Cut Conservation, `|f| = 2` Sign-Reversal Allowance, and Conservation-Enhanced Odd-Zero Dominance

Couples `exists_balanced_zeroFlip` (`BalancedZeroDoubleAugmentation.lean`) with two unused structural
ingredients of `F = f + 2 * h` double augmentation on `D = flipOrientation G (fourFlowFlip f zFlip)`:

1. **Nonzero-edge cut conservation (`fourFlow_fiber_cut_eq`)**: because `|f|` is a circulation on `D`,
   every vertex cut `S ⊆ V` satisfies
   `a₁(S) + 2 * a₂(S) + 3 * a₃(S) = b₁(S) + 2 * b₂(S) + 3 * b₃(S)`.
2. **Per-edge `|f e| = 2` sign-reversal allowance (`tFlip : E → Bool`)**: allowing any subset of
   `|f e| = 2` edges to reverse sign (`h_D(e) ∈ [-3, -2]`, so `F_D(e) ∈ {-4, -2}`) instead of
   preserving sign (`h_D(e) ∈ [0, 1]`, so `F_D(e) ∈ {2, 4}`).

Main results:
- `exists_signedTwo_doubleAugmentation_fiveFlow_iff_cut_margin`: exact necessary and sufficient cut
  inequality for `F = f + 2 * h` aligned with `(zFlip, tFlip)`.
- `hasNowhereZeroIntFlow_five_of_intFourFlow_allTwoReversed_margin`: full `|f| = 2` sign-reversal
  dual criterion `z⁺(S) ≤ 2 * z⁻(S) + a₁(S) + a₂(S) + 2 * b₁(S) + 3 * b₃(S)`.
- `hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance` &
  `hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance`: symmetric and
  directional conservation-enhanced odd-zero dominance `5`-flow theorems (retaining `a₃(S)` vs.
  `b₃(S)` directionality in `directional_oddZero_dominance` is essential on
  `subdivGraph petersenGraph k` for `k ≥ 1`, where `S = {Sum.inl 0, Sum.inr ⟨2, 0⟩}` violates the
  symmetric form while `directional_oddZero_dominance` succeeds for every `k : ℕ`).
- `hasNowhereZeroIntFlow_five_of_intTwoFlowWithZeros_cut_bound`: for any `{0, ±1, ±2}`-circulation
  `f` (`∀ e, |f e| ≤ 2`), `3 * min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|)) ≤ |∂(S)|`
  on every cut `S ⊆ V` suffices for a nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Lower capacity `l(e)` on `flipOrientation G (fourFlowFlip f zFlip)` with per-edge sign-reversal
mask `tFlip : E → Bool` on `|f e| = 2` edges (`[-3, -2]` when `tFlip e = true`, `[0, 1]` when
`tFlip e = false`). -/
def signedDoubleAugLow {E : Type} (f : E → ℤ) (tFlip : E → Bool) (e : E) : ℤ :=
  if |f e| = 0 then 1
  else if |f e| = 1 then -2
  else if |f e| = 2 then (if tFlip e then -3 else 0)
  else -3

/-- Upper capacity `u(e)` on `flipOrientation G (fourFlowFlip f zFlip)` with per-edge sign-reversal
mask `tFlip : E → Bool` on `|f e| = 2` edges. -/
def signedDoubleAugUpp {E : Type} (f : E → ℤ) (tFlip : E → Bool) (e : E) : ℤ :=
  if |f e| = 0 then 2
  else if |f e| = 1 then 1
  else if |f e| = 2 then (if tFlip e then -2 else 1)
  else 0

lemma signedDoubleAugLow_le_upp {E : Type} (f : E → ℤ) (tFlip : E → Bool) (e : E) :
    signedDoubleAugLow f tFlip e ≤ signedDoubleAugUpp f tFlip e := by
  dsimp [signedDoubleAugLow, signedDoubleAugUpp]
  split_ifs <;> omega

/-- Subset of edges in `C` with `|f e| = 2` selected for sign reversal (`tFlip e = true`). -/
def cutTwoFlip {E : Type} [DecidableEq E] (C : Finset E) (f : E → ℤ) (tFlip : E → Bool) :
    Finset E :=
  C.filter (fun e => |f e| = 2 ∧ tFlip e = true)

private lemma sum_abs_fourFlow_eq_fibers {E : Type} [DecidableEq E]
    (C : Finset E) {f : E → ℤ} (hbnd : ∀ e : E, |f e| < 4) :
    (∑ e ∈ C, |f e|) =
      ((cutAbsFiber C f 1).card : ℤ) +
      2 * ((cutAbsFiber C f 2).card : ℤ) +
      3 * ((cutAbsFiber C f 3).card : ℤ) := by
  have hcard : ∀ m : ℤ, ((cutAbsFiber C f m).card : ℤ) =
      ∑ e ∈ C, (if |f e| = m then (1 : ℤ) else 0) := by
    intro m
    dsimp [cutAbsFiber]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : |f e| = m <;> simp [hm]
  rw [hcard 1, hcard 2, hcard 3, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt := hbnd e
  have hnn : 0 ≤ |f e| := abs_nonneg (f e)
  have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]

/-- **Nonzero-Edge Flow Conservation Identity on `flipOrientation G (fourFlowFlip f zFlip)`**:
for any integer `4`-flow `f` on `G`, any zero-edge orientation `zFlip : E → Bool`, and any vertex
cut `S ⊆ V`, the outgoing and incoming magnitude fibers satisfy
`a₁(S) + 2 * a₂(S) + 3 * a₃(S) = b₁(S) + 2 * b₂(S) + 3 * b₃(S)`. -/
theorem fourFlow_fiber_cut_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool) (S : Finset V) :
    let D := flipOrientation G (fourFlowFlip f zFlip)
    (cutAbsFiber (outCutEdges D S) f 1).card +
      2 * (cutAbsFiber (outCutEdges D S) f 2).card +
      3 * (cutAbsFiber (outCutEdges D S) f 3).card =
    (cutAbsFiber (inCutEdges D S) f 1).card +
      2 * (cutAbsFiber (inCutEdges D S) f 2).card +
      3 * (cutAbsFiber (inCutEdges D S) f 3).card := by
  intro D
  let fPos : E → ℤ := fun e => |f e|
  have hfPos_circ : IsCirculation D fPos := by
    rw [signed_circulation_iff_flipped]
    have heq : (fun e => if fourFlowFlip f zFlip e then -fPos e else fPos e) = f := by
      ext e
      dsimp [fourFlowFlip, fPos]
      by_cases heZ : e ∈ zeroEdges f
      · have h0 : f e = 0 := (Finset.mem_filter.mp heZ).2
        simp [heZ, h0]
      · simp only [heZ, ↓reduceIte]
        by_cases hneg : f e < 0
        · simp [hneg, abs_of_neg hneg]
        · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    rw [heq]; exact hf.1
  have hbal := circulation_cut_eq hfPos_circ S
  dsimp only [fPos] at hbal
  rw [sum_abs_fourFlow_eq_fibers (inCutEdges D S) hf.2,
    sum_abs_fourFlow_eq_fibers (outCutEdges D S) hf.2] at hbal
  omega

private lemma sum_signed_fourFlow {E : Type} [DecidableEq E]
    (C : Finset E) {f : E → ℤ} (hbnd : ∀ e : E, |f e| < 4)
    (tFlip : E → Bool) (w₀ w₁ w₂_keep w₂_flip w₃ : ℤ) :
    (∑ e ∈ C,
      (if |f e| = 0 then w₀
       else if |f e| = 1 then w₁
       else if |f e| = 2 then (if tFlip e then w₂_flip else w₂_keep)
       else w₃)) =
    w₀ * ((cutAbsFiber C f 0).card : ℤ) +
    w₁ * ((cutAbsFiber C f 1).card : ℤ) +
    w₂_keep * ((cutAbsFiber C f 2).card : ℤ) +
    (w₂_flip - w₂_keep) * ((cutTwoFlip C f tFlip).card : ℤ) +
    w₃ * ((cutAbsFiber C f 3).card : ℤ) := by
  have hcard : ∀ m : ℤ, ((cutAbsFiber C f m).card : ℤ) =
      ∑ e ∈ C, (if |f e| = m then (1 : ℤ) else 0) := by
    intro m
    dsimp [cutAbsFiber]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : |f e| = m <;> simp [hm]
  have hflip : ((cutTwoFlip C f tFlip).card : ℤ) =
      ∑ e ∈ C, (if |f e| = 2 ∧ tFlip e = true then (1 : ℤ) else 0) := by
    dsimp [cutTwoFlip]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : |f e| = 2 ∧ tFlip e = true <;> simp [hm]
  rw [hcard 0, hcard 1, hcard 2, hcard 3, hflip,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt := hbnd e
  have hnn : 0 ≤ |f e| := abs_nonneg (f e)
  have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · cases tFlip e <;> simp [h2]
  · simp [h3]

/-- **Exact Necessary and Sufficient Cut Criterion for `F = f + 2 * h` with Per-Edge `|f| = 2` Sign Reversal**:
given an integer `4`-flow `f` on `G`, a zero-edge orientation `zFlip : E → Bool`, and a sign-reversal
mask `tFlip : E → Bool` on `{e | |f e| = 2}`, let `D = flipOrientation G (fourFlowFlip f zFlip)`.
There exists an integer circulation `h` on `G` such that `F = f + 2 * h` is a nowhere-zero `5`-flow
aligned with `zFlip` on `zeroEdges f`, reversing sign on `{e | |f e| = 2 ∧ tFlip e}`, and preserving
sign on `{e | |f e| = 2 ∧ ¬ tFlip e}` if and only if every cut `S ⊆ V` satisfies
`z⁺(S) + 3 * b₂^flip(S) ≤ 2 * z⁻(S) + 2 * a₁(S) + 3 * a₂^flip(S) + 3 * a₃(S) + b₁(S) + b₂(S)`. -/
theorem exists_signedTwo_doubleAugmentation_fiveFlow_iff_cut_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip tFlip : E → Bool) :
    let D := flipOrientation G (fourFlowFlip f zFlip)
    (∃ h : E → ℤ,
      IsCirculation G h ∧
      (∀ e : E, f e + 2 * h e ≠ 0 ∧ |f e + 2 * h e| < 5) ∧
      (∀ e ∈ zeroEdges f, 0 < (if zFlip e then -h e else h e)) ∧
      (∀ e : E, |f e| = 2 →
        if tFlip e then f e * (f e + 2 * h e) < 0 else 0 < f e * (f e + 2 * h e))) ↔
    (∀ S : Finset V,
      (outCutEdges D S ∩ zeroEdges f).card +
        3 * (cutTwoFlip (inCutEdges D S) f tFlip).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f).card +
        2 * (cutAbsFiber (outCutEdges D S) f 1).card +
        3 * (cutTwoFlip (outCutEdges D S) f tFlip).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card +
        (cutAbsFiber (inCutEdges D S) f 1).card +
        (cutAbsFiber (inCutEdges D S) f 2).card) := by
  intro D
  have hflip_equiv :
      (∃ h : E → ℤ,
        IsCirculation G h ∧
        (∀ e : E, f e + 2 * h e ≠ 0 ∧ |f e + 2 * h e| < 5) ∧
        (∀ e ∈ zeroEdges f, 0 < (if zFlip e then -h e else h e)) ∧
        (∀ e : E, |f e| = 2 →
          if tFlip e then f e * (f e + 2 * h e) < 0 else 0 < f e * (f e + 2 * h e))) ↔
      (∃ hD : E → ℤ,
        IsCirculation D hD ∧
        ∀ e : E, signedDoubleAugLow f tFlip e ≤ hD e ∧ hD e ≤ signedDoubleAugUpp f tFlip e) := by
    constructor
    · rintro ⟨h, hh_circ, hF_nz5, hz_pos, htwo_sgn⟩
      let hD : E → ℤ := fun e => if fourFlowFlip f zFlip e then -h e else h e
      have hhD_circ : IsCirculation D hD := by
        rw [signed_circulation_iff_flipped]
        have heq : (fun e => if fourFlowFlip f zFlip e then -hD e else hD e) = h := by
          ext e; dsimp [hD]; cases fourFlowFlip f zFlip e <;> simp
        rwa [heq]
      refine ⟨hD, hhD_circ, fun e => ?_⟩
      have hlt4 := hf.2 e
      have hnn : 0 ≤ |f e| := abs_nonneg (f e)
      have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
      rcases hF_nz5 e with ⟨hnzF, hlt5F⟩
      rw [abs_lt] at hlt5F
      rcases hcases with h0 | h1 | h2 | h3
      · have hf0 : f e = 0 := abs_eq_zero.mp h0
        have heZ : e ∈ zeroEdges f := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hf0⟩
        have hzp := hz_pos e heZ
        dsimp [signedDoubleAugLow, signedDoubleAugUpp, hD, fourFlowFlip]
        simp only [h0, heZ, ↓reduceIte]
        rw [hf0] at hlt5F
        cases hzf : zFlip e <;> simp [hzf] at hzp ⊢ <;> omega
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h1; norm_num at h1
        dsimp [signedDoubleAugLow, signedDoubleAugUpp, hD, fourFlowFlip]
        simp only [h1, hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h1 with hf1 | hf1 <;> rw [hf1] at hlt5F ⊢ <;> simp <;> omega
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
        have h2s := htwo_sgn e h2
        dsimp [signedDoubleAugLow, signedDoubleAugUpp, hD, fourFlowFlip]
        simp only [h2, hneZ, ↓reduceIte]
        cases htf : tFlip e <;> simp only [htf, ↓reduceIte, Bool.false_eq_true] at h2s ⊢ <;>
          (rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2 <;>
            rw [hf2] at hlt5F h2s ⊢ <;> simp <;> omega)
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h3; norm_num at h3
        dsimp [signedDoubleAugLow, signedDoubleAugUpp, hD, fourFlowFlip]
        simp only [h3, hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h3 with hf3 | hf3 <;> rw [hf3] at hlt5F ⊢ <;> simp <;> omega
    · rintro ⟨hD, hhD_circ, hbnd⟩
      let h : E → ℤ := fun e => if fourFlowFlip f zFlip e then -hD e else hD e
      have hh_circ : IsCirculation G h :=
        (signed_circulation_iff_flipped G (fourFlowFlip f zFlip) hD).mp hhD_circ
      refine ⟨h, hh_circ, fun e => ?_, fun e heZ => ?_, fun e h2 => ?_⟩
      · have hb := hbnd e
        have hlt4 := hf.2 e
        have hnn : 0 ≤ |f e| := abs_nonneg (f e)
        have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
        dsimp [signedDoubleAugLow, signedDoubleAugUpp] at hb
        dsimp [h, fourFlowFlip]
        rcases hcases with h0 | h1 | h2 | h3
        · have hf0 : f e = 0 := abs_eq_zero.mp h0
          have heZ : e ∈ zeroEdges f := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hf0⟩
          simp only [h0, ↓reduceIte] at hb
          simp only [heZ, hf0, ↓reduceIte]; rw [abs_lt]
          cases zFlip e <;> simp <;> omega
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h1; norm_num at h1
          simp only [h1, ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]; rw [abs_lt]
          rcases eq_or_eq_neg_of_abs_eq h1 with hf1 | hf1 <;> rw [hf1] <;> simp <;> omega
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
          simp only [h2, (by norm_num : (2 : ℤ) ≠ 0), (by norm_num : (2 : ℤ) ≠ 1), ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]; rw [abs_lt]
          cases htf : tFlip e <;> simp only [htf, ↓reduceIte, Bool.false_eq_true] at hb <;>
            (rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2 <;> rw [hf2] <;> simp <;> omega)
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h3; norm_num at h3
          simp only [h3, (by norm_num : (3 : ℤ) ≠ 0), (by norm_num : (3 : ℤ) ≠ 1),
            (by norm_num : (3 : ℤ) ≠ 2), ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]; rw [abs_lt]
          rcases eq_or_eq_neg_of_abs_eq h3 with hf3 | hf3 <;> rw [hf3] <;> simp <;> omega
      · have hb := hbnd e
        have hf0 : f e = 0 := (Finset.mem_filter.mp heZ).2
        have h0 : |f e| = 0 := by simp [hf0]
        dsimp [signedDoubleAugLow, signedDoubleAugUpp] at hb
        simp only [h0, ↓reduceIte] at hb
        dsimp [h, fourFlowFlip]; simp only [heZ, ↓reduceIte]
        cases zFlip e <;> simp <;> omega
      · have hb := hbnd e
        have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
        dsimp [signedDoubleAugLow, signedDoubleAugUpp] at hb
        simp only [h2, (by norm_num : (2 : ℤ) ≠ 0), (by norm_num : (2 : ℤ) ≠ 1), ↓reduceIte] at hb
        dsimp [h, fourFlowFlip]; simp only [hneZ, ↓reduceIte]
        cases htf : tFlip e <;> simp only [htf, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;>
          (rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2 <;> rw [hf2] <;> simp <;> omega)
  rw [hflip_equiv,
    exists_bounded_circulation_iff_cut_le D (signedDoubleAugLow f tFlip) (signedDoubleAugUpp f tFlip)
      (signedDoubleAugLow_le_upp f tFlip)]
  refine forall_congr' fun S => ?_
  have hsum_low := sum_signed_fourFlow (outCutEdges D S) hf.2 tFlip 1 (-2) 0 (-3) (-3)
  have hsum_upp := sum_signed_fourFlow (inCutEdges D S) hf.2 tFlip 2 1 1 (-2) 0
  dsimp [signedDoubleAugLow, signedDoubleAugUpp]
  rw [hsum_low, hsum_upp,
    cutAbsFiber_zero_eq_inter_zeroEdges (outCutEdges D S) f,
    cutAbsFiber_zero_eq_inter_zeroEdges (inCutEdges D S) f]
  omega

/-- **Full `|f| = 2` Sign-Reversal Dual Cut-Margin `5`-Flow Theorem**:
setting `tFlip = fun _ => true` (reversing sign on all `|f e| = 2` edges to `{∓2, ∓4}`) and
eliminating `b₂(S)` via `fourFlow_fiber_cut_eq`, `G` admits a nowhere-zero integer `5`-flow
`F = f + 2 * h` whenever every cut `S ⊆ V` satisfies
`z⁺(S) ≤ 2 * z⁻(S) + a₁(S) + a₂(S) + 2 * b₁(S) + 3 * b₃(S)`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_allTwoReversed_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool)
    (hmargin : ∀ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      (outCutEdges D S ∩ zeroEdges f).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f).card +
        (cutAbsFiber (outCutEdges D S) f 1).card +
        (cutAbsFiber (outCutEdges D S) f 2).card +
        2 * (cutAbsFiber (inCutEdges D S) f 1).card +
        3 * (cutAbsFiber (inCutEdges D S) f 3).card) :
    HasNowhereZeroIntFlow G 5 := by
  have hcut_iff :=
    (exists_signedTwo_doubleAugmentation_fiveFlow_iff_cut_margin hf zFlip (fun _ => true)).mpr
  have hsat : ∀ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      (outCutEdges D S ∩ zeroEdges f).card +
        3 * (cutTwoFlip (inCutEdges D S) f (fun _ => true)).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f).card +
        2 * (cutAbsFiber (outCutEdges D S) f 1).card +
        3 * (cutTwoFlip (outCutEdges D S) f (fun _ => true)).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card +
        (cutAbsFiber (inCutEdges D S) f 1).card +
        (cutAbsFiber (inCutEdges D S) f 2).card := by
    intro S
    dsimp only
    set D := flipOrientation G (fourFlowFlip f zFlip)
    have htwo_eq : ∀ C : Finset E, cutTwoFlip C f (fun _ => true) = cutAbsFiber C f 2 := by
      intro C; ext e; simp [cutTwoFlip, cutAbsFiber]
    rw [htwo_eq (inCutEdges D S), htwo_eq (outCutEdges D S)]
    have hcons :
        (cutAbsFiber (outCutEdges D S) f 1).card +
          2 * (cutAbsFiber (outCutEdges D S) f 2).card +
          3 * (cutAbsFiber (outCutEdges D S) f 3).card =
        (cutAbsFiber (inCutEdges D S) f 1).card +
          2 * (cutAbsFiber (inCutEdges D S) f 2).card +
          3 * (cutAbsFiber (inCutEdges D S) f 3).card :=
      fourFlow_fiber_cut_eq hf zFlip S
    have hm := hmargin S
    dsimp only at hm
    change (outCutEdges D S ∩ zeroEdges f).card ≤
      2 * (inCutEdges D S ∩ zeroEdges f).card +
      (cutAbsFiber (outCutEdges D S) f 1).card +
      (cutAbsFiber (outCutEdges D S) f 2).card +
      2 * (cutAbsFiber (inCutEdges D S) f 1).card +
      3 * (cutAbsFiber (inCutEdges D S) f 3).card at hm
    omega
  rcases hcut_iff hsat with ⟨h, hh_circ, hF_nz5, _, _⟩
  refine ⟨fun e => f e + 2 * h e, fun v => ?_, fun e => hF_nz5 e⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf.1 v, hh_circ v]

/-- **Conservation-Enhanced Odd-Zero Cut-Dominance `5`-Flow Theorem**:
combining `exists_balanced_zeroFlip` with `fourFlow_fiber_cut_eq`, for any integer `4`-flow `f` on
a finite loopless oriented multigraph `G` (of arbitrary flow resistance `r_f(G)`), let
`O_Z = oddZeroVerts G f` and `m_Z(S) = min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|))`.
If every vertex cut `S ⊆ V` satisfies **either**:
- `3 * m_Z(S) ≤ |∂(S) ∩ Z(f)| + 2 * c₁(S)`, **or**
- `6 * m_Z(S) + 3 * c₃(S) ≤ 2 * |∂(S) ∩ Z(f)| + 3 * c₁(S) + 2 * c₂(S)`,
where `cₖ(S) = |cutAbsFiber (cutEdges G S) f k|`, then `G` admits a nowhere-zero integer `5`-flow
`F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hdom : ∀ S : Finset V,
      let z := (cutEdges G S ∩ zeroEdges f).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₂ := (cutAbsFiber (cutEdges G S) f 2).card
      let c₃ := (cutAbsFiber (cutEdges G S) f 3).card
      3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * c₃ ≤ 2 * z + 3 * c₁ + 2 * c₂) :
    HasNowhereZeroIntFlow G 5 := by
  rcases exists_balanced_zeroFlip hloop f with ⟨zFlip, hzFlip⟩
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin hf zFlip
  intro S
  set D := flipOrientation G (fourFlowFlip f zFlip)
  rcases hzFlip S with ⟨hleZ, hleS, hleSc⟩
  have hcutD : cutEdges D S = cutEdges G S := by
    ext e
    simp only [mem_cutEdges_iff, CrossesCut, D, flipOrientation]
    cases fourFlowFlip f zFlip e <;> simp [and_comm, or_comm]
  have hdisjD : Disjoint (outCutEdges D S) (inCutEdges D S) := by
    rw [Finset.disjoint_left]
    intro e ho hi
    exact (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp ho).2.1
  have hz_sum :
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card =
        (cutEdges G S ∩ zeroEdges f).card := by
    have hun : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
        cutEdges D S ∩ zeroEdges f := by
      ext e; simp only [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
    have hdisj : Disjoint (outCutEdges D S ∩ zeroEdges f) (inCutEdges D S ∩ zeroEdges f) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjD)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hck_sum : ∀ k : ℤ,
      (cutAbsFiber (outCutEdges D S) f k).card + (cutAbsFiber (inCutEdges D S) f k).card =
        (cutAbsFiber (cutEdges G S) f k).card := by
    intro k
    have hun : cutAbsFiber (outCutEdges D S) f k ∪ cutAbsFiber (inCutEdges D S) f k =
        cutAbsFiber (cutEdges D S) f k := by
      ext e; simp only [cutAbsFiber, cutEdges, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (cutAbsFiber (outCutEdges D S) f k) (cutAbsFiber (inCutEdges D S) f k) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjD)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hc1 := hck_sum 1
  have hc2 := hck_sum 2
  have hc3 := hck_sum 3
  have hcons :
      (cutAbsFiber (outCutEdges D S) f 1).card +
        2 * (cutAbsFiber (outCutEdges D S) f 2).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card =
      (cutAbsFiber (inCutEdges D S) f 1).card +
        2 * (cutAbsFiber (inCutEdges D S) f 2).card +
        3 * (cutAbsFiber (inCutEdges D S) f 3).card :=
    fourFlow_fiber_cut_eq hf zFlip S
  rw [abs_le] at hleZ hleS hleSc
  set mZ := min (cutEdges G S ∩ zeroEdges f).card
    (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
  have hmin_diff :
      ((outCutEdges D S ∩ zeroEdges f).card : ℤ) - ((inCutEdges D S ∩ zeroEdges f).card : ℤ) ≤
        (mZ : ℕ) := by
    have hm1 := Nat.min_le_left (cutEdges G S ∩ zeroEdges f).card
      (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
    have hm2 := Nat.min_le_left (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    have hm3 := Nat.min_le_right (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    omega
  rcases hdom S with h1 | h2 <;> omega

/-- **Directional `|f| = 3` Conservation-Enhanced Odd-Zero Dominance `5`-Flow Theorem**:
retaining the positive `15 * a₃(S) - 3 * b₃(S)` asymmetry from `fourFlow_fiber_cut_eq` on
`D = flipOrientation G (fourFlowFlip f (fun _ => false))` (note `outCutEdges D S` and `inCutEdges D S`
outside `zeroEdges f` depend only on `f`, never on `zFlip`!), `G` admits a nowhere-zero integer
`5`-flow `F = f + 2 * h` whenever every cut `S ⊆ V` satisfies either
`3 * m_Z(S) ≤ z(S) + 2 * c₁(S)` or
`6 * m_Z(S) + 3 * b₃(S) ≤ 2 * z(S) + 3 * c₁(S) + 2 * c₂(S) + 15 * a₃(S)`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_directional_oddZero_dominance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hdom : ∀ S : Finset V,
      let D₀ := flipOrientation G (fourFlowFlip f (fun _ => false))
      let z := (cutEdges G S ∩ zeroEdges f).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₂ := (cutAbsFiber (cutEdges G S) f 2).card
      let a₃ := (cutAbsFiber (outCutEdges D₀ S) f 3).card
      let b₃ := (cutAbsFiber (inCutEdges D₀ S) f 3).card
      3 * mZ ≤ z + 2 * c₁ ∨ 6 * mZ + 3 * b₃ ≤ 2 * z + 3 * c₁ + 2 * c₂ + 15 * a₃) :
    HasNowhereZeroIntFlow G 5 := by
  rcases exists_balanced_zeroFlip hloop f with ⟨zFlip, hzFlip⟩
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin hf zFlip
  intro S
  set D := flipOrientation G (fourFlowFlip f zFlip)
  set D₀ := flipOrientation G (fourFlowFlip f (fun _ => false))
  rcases hzFlip S with ⟨hleZ, hleS, hleSc⟩
  have hcutD : cutEdges D S = cutEdges G S := by
    ext e
    simp only [mem_cutEdges_iff, CrossesCut, D, flipOrientation]
    cases fourFlowFlip f zFlip e <;> simp [and_comm, or_comm]
  have hdisjD : Disjoint (outCutEdges D S) (inCutEdges D S) := by
    rw [Finset.disjoint_left]
    intro e ho hi
    exact (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp ho).2.1
  have hz_sum :
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card =
        (cutEdges G S ∩ zeroEdges f).card := by
    have hun : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
        cutEdges D S ∩ zeroEdges f := by
      ext e; simp only [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
    have hdisj : Disjoint (outCutEdges D S ∩ zeroEdges f) (inCutEdges D S ∩ zeroEdges f) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjD)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hck_sum : ∀ k : ℤ,
      (cutAbsFiber (outCutEdges D S) f k).card + (cutAbsFiber (inCutEdges D S) f k).card =
        (cutAbsFiber (cutEdges G S) f k).card := by
    intro k
    have hun : cutAbsFiber (outCutEdges D S) f k ∪ cutAbsFiber (inCutEdges D S) f k =
        cutAbsFiber (cutEdges D S) f k := by
      ext e; simp only [cutAbsFiber, cutEdges, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (cutAbsFiber (outCutEdges D S) f k) (cutAbsFiber (inCutEdges D S) f k) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjD)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have ha3_eq : cutAbsFiber (outCutEdges D S) f 3 = cutAbsFiber (outCutEdges D₀ S) f 3 := by
    ext e
    by_cases heZ : e ∈ zeroEdges f
    · have hf0 : f e = 0 := (Finset.mem_filter.mp heZ).2
      simp [cutAbsFiber, hf0]
    · simp [cutAbsFiber, outCutEdges, D, D₀, flipOrientation, fourFlowFlip, heZ]
  have hb3_eq : cutAbsFiber (inCutEdges D S) f 3 = cutAbsFiber (inCutEdges D₀ S) f 3 := by
    ext e
    by_cases heZ : e ∈ zeroEdges f
    · have hf0 : f e = 0 := (Finset.mem_filter.mp heZ).2
      simp [cutAbsFiber, hf0]
    · simp [cutAbsFiber, inCutEdges, D, D₀, flipOrientation, fourFlowFlip, heZ]
  have hc1 := hck_sum 1
  have hc2 := hck_sum 2
  have hcons :
      (cutAbsFiber (outCutEdges D S) f 1).card +
        2 * (cutAbsFiber (outCutEdges D S) f 2).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card =
      (cutAbsFiber (inCutEdges D S) f 1).card +
        2 * (cutAbsFiber (inCutEdges D S) f 2).card +
        3 * (cutAbsFiber (inCutEdges D S) f 3).card :=
    fourFlow_fiber_cut_eq hf zFlip S
  rw [abs_le] at hleZ hleS hleSc
  set mZ := min (cutEdges G S ∩ zeroEdges f).card
    (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
  have hmin_diff :
      ((outCutEdges D S ∩ zeroEdges f).card : ℤ) - ((inCutEdges D S ∩ zeroEdges f).card : ℤ) ≤
        (mZ : ℕ) := by
    have hm1 := Nat.min_le_left (cutEdges G S ∩ zeroEdges f).card
      (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
    have hm2 := Nat.min_le_left (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    have hm3 := Nat.min_le_right (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    omega
  have hdS := hdom S
  dsimp only at hdS
  rw [← ha3_eq, ← hb3_eq] at hdS
  rcases hdS with h1 | h2 <;> omega

/-- **`{0, ±1, ±2}`-Flow `1/3` Odd-Zero Cut-Bound `5`-Flow Corollary**:
if `f : E → ℤ` is a circulation on a loopless multigraph `G` with `∀ e, |f e| ≤ 2` (`c₃(S) = 0`),
and every cut `S ⊆ V` satisfies
`3 * min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|)) ≤ |∂(S)|`,
then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_intTwoFlowWithZeros_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hcirc : IsCirculation G f) (hbnd2 : ∀ e : E, |f e| ≤ 2)
    (hcut : ∀ S : Finset V,
      3 * min (cutEdges G S ∩ zeroEdges f).card
            (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) ≤
        (cutEdges G S).card) :
    HasNowhereZeroIntFlow G 5 := by
  have hf : IsIntFourFlow G f := ⟨hcirc, fun e => lt_of_le_of_lt (hbnd2 e) (by norm_num)⟩
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_conservation_oddZero_dominance hloop hf
  intro S
  right
  have hc3_zero : (cutAbsFiber (cutEdges G S) f 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h3 : |f e| = 3 := (Finset.mem_filter.mp he).2
    have h2 := hbnd2 e
    omega
  have hpart :
      (cutEdges G S).card =
        (cutEdges G S ∩ zeroEdges f).card +
        (cutAbsFiber (cutEdges G S) f 1).card +
        (cutAbsFiber (cutEdges G S) f 2).card := by
    have hsum := sum_ite_abs_fourFlow_card_aux (cutEdges G S) hbnd2
    rw [cutAbsFiber_zero_eq_inter_zeroEdges] at hsum
    exact hsum
  have hcS := hcut S
  omega
where
  sum_ite_abs_fourFlow_card_aux (C : Finset E) (hbnd2 : ∀ e : E, |f e| ≤ 2) :
      C.card = (cutAbsFiber C f 0).card + (cutAbsFiber C f 1).card + (cutAbsFiber C f 2).card := by
    have h01 : Disjoint (cutAbsFiber C f 0) (cutAbsFiber C f 1) := by
      rw [Finset.disjoint_left]
      intro e h0 h1
      have ha0 := (Finset.mem_filter.mp h0).2
      have ha1 := (Finset.mem_filter.mp h1).2
      omega
    have h01_2 : Disjoint (cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) (cutAbsFiber C f 2) := by
      rw [Finset.disjoint_left]
      intro e h01' h2
      have ha2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01' with h0 | h1
      · have ha0 := (Finset.mem_filter.mp h0).2; omega
      · have ha1 := (Finset.mem_filter.mp h1).2; omega
    have hun : (cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) ∪ cutAbsFiber C f 2 = C := by
      ext e
      simp only [cutAbsFiber, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      · intro he
        have hnn := abs_nonneg (f e)
        have hle := hbnd2 e
        have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨he, h0⟩)
        · exact Or.inl (Or.inr ⟨he, h1⟩)
        · exact Or.inr ⟨he, h2⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint h01_2, Finset.card_union_of_disjoint h01] at hc
    exact hc.symm

end TruthMines.TutteFiveFlowConjecture
