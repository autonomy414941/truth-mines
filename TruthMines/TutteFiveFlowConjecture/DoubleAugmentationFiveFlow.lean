import TruthMines.TutteFiveFlowConjecture.BoundedCirculation
import TruthMines.TutteFiveFlowConjecture.ZeroSetCutMargin

/-!
# Direct `F = f₀ + 2h` Double-Augmentation `5`-Flow Theorems from Integer `4`-Flows

Applies Hoffman's general `[l(e), u(e)]` circulation theorem (`BoundedCirculation.lean`) directly
to the canonical reorientation `D = flipOrientation G (fourFlowFlip f zFlip)` of an **arbitrary**
integer `4`-flow `f` (`IsIntFourFlow G f`, arbitrary flow resistance `r_f(G) ≥ 0`) without
presupposing a `5`-flow.

Because parity-preserving augmentation `F_D(e) = |f(e)| + 2 * h_D(e)` never crosses `0` on odd
fibers `|f(e)| ∈ {1, 3}`, each magnitude fiber admits a wide contiguous capacity interval:
- `|f(e)| = 0`: `h_D(e) ∈ [1, 2]` (`F_D(e) ∈ {2, 4}`),
- `|f(e)| = 1`: `h_D(e) ∈ [-2, 1]` (`F_D(e) ∈ {-3, -1, 1, 3}`),
- `|f(e)| = 2`: `h_D(e) ∈ [0, 1]` (`F_D(e) ∈ {2, 4}`),
- `|f(e)| = 3`: `h_D(e) ∈ [-3, 0]` (`F_D(e) ∈ {-3, -1, 1, 3}`).

Main results:
1. `exists_doubleAugmentation_fiveFlow_iff_cut_margin`: necessary and sufficient cut inequality
   `z⁺(S) ≤ 2 * z⁻(S) + 2 * a₁(S) + 3 * a₃(S) + b₁(S) + b₂(S)` for the existence of an integer
   circulation `h` yielding a nowhere-zero `5`-flow `F = f + 2 * h` aligned with `zFlip` on
   `zeroEdges f` and preserving sign on `|f e| = 2`.
2. `hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin`: directional `5`-flow theorem
   valid for arbitrary `r_f(G)` (and non-vacuous on degree-`3` cuts `{v}` of cubic snarks).
3. `hasNowhereZeroIntFlow_five_of_intFourFlow_unit_dominance`: orientation-free sufficient
   condition `(cutEdges G S ∩ zeroEdges f).card ≤ ((cutEdges G S).filter (fun e => |f e| = 1)).card`
   for every cut `S ⊆ V`, allowing up to `50%` zero edges in every cut (including cubic singletons
   with one zero edge and two unit edges `(0, +1, -1)`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Lower capacity `l(e)` on `flipOrientation G (fourFlowFlip f zFlip)` for `F = f + 2h`. -/
def doubleAugLow {E : Type} (f : E → ℤ) (e : E) : ℤ :=
  if |f e| = 0 then 1
  else if |f e| = 1 then -2
  else if |f e| = 2 then 0
  else -3

/-- Upper capacity `u(e)` on `flipOrientation G (fourFlowFlip f zFlip)` for `F = f + 2h`. -/
def doubleAugUpp {E : Type} (f : E → ℤ) (e : E) : ℤ :=
  if |f e| = 0 then 2
  else if |f e| = 1 then 1
  else if |f e| = 2 then 1
  else 0

lemma doubleAugLow_le_doubleAugUpp {E : Type} (f : E → ℤ) (e : E) :
    doubleAugLow f e ≤ doubleAugUpp f e := by
  dsimp [doubleAugLow, doubleAugUpp]
  split_ifs <;> omega

/-- Subset of edges in `C` where `|f e| = m`. -/
def cutAbsFiber {E : Type} [DecidableEq E] (C : Finset E) (f : E → ℤ) (m : ℤ) : Finset E :=
  C.filter (fun e => |f e| = m)

private lemma sum_ite_abs_fourFlow {E : Type} [DecidableEq E]
    (C : Finset E) {f : E → ℤ} (hbnd : ∀ e : E, |f e| < 4)
    (w₀ w₁ w₂ w₃ : ℤ) :
    (∑ e ∈ C,
      (if |f e| = 0 then w₀
       else if |f e| = 1 then w₁
       else if |f e| = 2 then w₂
       else w₃)) =
    w₀ * ((cutAbsFiber C f 0).card : ℤ) +
    w₁ * ((cutAbsFiber C f 1).card : ℤ) +
    w₂ * ((cutAbsFiber C f 2).card : ℤ) +
    w₃ * ((cutAbsFiber C f 3).card : ℤ) := by
  have hcard : ∀ m : ℤ, ((cutAbsFiber C f m).card : ℤ) =
      ∑ e ∈ C, (if |f e| = m then (1 : ℤ) else 0) := by
    intro m
    dsimp [cutAbsFiber]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hm : |f e| = m <;> simp [hm]
  rw [hcard 0, hcard 1, hcard 2, hcard 3,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt := hbnd e
  have hnn : 0 ≤ |f e| := abs_nonneg (f e)
  have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]

lemma cutAbsFiber_zero_eq_inter_zeroEdges {E : Type} [Fintype E] [DecidableEq E]
    (C : Finset E) (f : E → ℤ) :
    cutAbsFiber C f 0 = C ∩ zeroEdges f := by
  ext e
  simp [cutAbsFiber, zeroEdges]
/-- **Exact Necessary and Sufficient Cut Criterion for `F = f + 2h` Double Augmentation**:
given any integer `4`-flow `f` on `G` and any orientation `zFlip` of `zeroEdges f`, let
`D = flipOrientation G (fourFlowFlip f zFlip)`. There exists an integer circulation `h : E → ℤ` on
`G` such that `F = f + 2 * h` is a nowhere-zero `5`-flow satisfying
- `0 < (if zFlip e then -h e else h e)` on `e ∈ zeroEdges f`, and
- `0 < f e * (f e + 2 * h e)` whenever `|f e| = 2`
if and only if every cut `S ⊆ V` satisfies
`z⁺(S) ≤ 2 * z⁻(S) + 2 * a₁(S) + 3 * a₃(S) + b₁(S) + b₂(S)`,
where `z⁺(S) = |outCutEdges D S ∩ Z|`, `z⁻(S) = |inCutEdges D S ∩ Z|`,
`aₖ(S) = |cutAbsFiber (outCutEdges D S) f k|`, and `bₖ(S) = |cutAbsFiber (inCutEdges D S) f k|`. -/
theorem exists_doubleAugmentation_fiveFlow_iff_cut_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool) :
    let D := flipOrientation G (fourFlowFlip f zFlip)
    (∃ h : E → ℤ,
      IsCirculation G h ∧
      (∀ e : E, f e + 2 * h e ≠ 0 ∧ |f e + 2 * h e| < 5) ∧
      (∀ e ∈ zeroEdges f, 0 < (if zFlip e then -h e else h e)) ∧
      (∀ e : E, |f e| = 2 → 0 < f e * (f e + 2 * h e))) ↔
    (∀ S : Finset V,
      (outCutEdges D S ∩ zeroEdges f).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f).card +
        2 * (cutAbsFiber (outCutEdges D S) f 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card +
        (cutAbsFiber (inCutEdges D S) f 1).card +
        (cutAbsFiber (inCutEdges D S) f 2).card) := by
  intro D
  have hflip_equiv :
      (∃ h : E → ℤ,
        IsCirculation G h ∧
        (∀ e : E, f e + 2 * h e ≠ 0 ∧ |f e + 2 * h e| < 5) ∧
        (∀ e ∈ zeroEdges f, 0 < (if zFlip e then -h e else h e)) ∧
        (∀ e : E, |f e| = 2 → 0 < f e * (f e + 2 * h e))) ↔
      (∃ hD : E → ℤ,
        IsCirculation D hD ∧
        ∀ e : E, doubleAugLow f e ≤ hD e ∧ hD e ≤ doubleAugUpp f e) := by
    constructor
    · rintro ⟨h, hh_circ, hF_nz5, hz_pos, htwo_pos⟩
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
        dsimp [doubleAugLow, doubleAugUpp, hD, fourFlowFlip]
        simp only [h0, heZ, ↓reduceIte]
        rw [hf0] at hlt5F
        cases hzf : zFlip e <;> simp [hzf] at hzp ⊢ <;> omega
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h1; norm_num at h1
        dsimp [doubleAugLow, doubleAugUpp, hD, fourFlowFlip]
        simp only [h1, hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h1 with hf1 | hf1
        · rw [hf1] at hlt5F ⊢; simp; omega
        · rw [hf1] at hlt5F ⊢; simp; omega
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
        have h2p := htwo_pos e h2
        dsimp [doubleAugLow, doubleAugUpp, hD, fourFlowFlip]
        simp only [h2, hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2
        · rw [hf2] at hlt5F h2p ⊢; simp; omega
        · rw [hf2] at hlt5F h2p ⊢; simp; omega
      · have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h3; norm_num at h3
        dsimp [doubleAugLow, doubleAugUpp, hD, fourFlowFlip]
        simp only [h3, hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h3 with hf3 | hf3
        · rw [hf3] at hlt5F ⊢; simp; omega
        · rw [hf3] at hlt5F ⊢; simp; omega
    · rintro ⟨hD, hhD_circ, hbnd⟩
      let h : E → ℤ := fun e => if fourFlowFlip f zFlip e then -hD e else hD e
      have hh_circ : IsCirculation G h :=
        (signed_circulation_iff_flipped G (fourFlowFlip f zFlip) hD).mp hhD_circ
      refine ⟨h, hh_circ, fun e => ?_, fun e heZ => ?_, fun e h2 => ?_⟩
      · have hb := hbnd e
        have hlt4 := hf.2 e
        have hnn : 0 ≤ |f e| := abs_nonneg (f e)
        have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
        dsimp [doubleAugLow, doubleAugUpp] at hb
        dsimp [h, fourFlowFlip]
        rcases hcases with h0 | h1 | h2 | h3
        · have hf0 : f e = 0 := abs_eq_zero.mp h0
          have heZ : e ∈ zeroEdges f := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hf0⟩
          simp only [h0, ↓reduceIte] at hb
          simp only [heZ, hf0, ↓reduceIte]
          rw [abs_lt]
          cases zFlip e <;> simp <;> omega
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h1; norm_num at h1
          simp only [h1, ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]
          rw [abs_lt]
          rcases eq_or_eq_neg_of_abs_eq h1 with hf1 | hf1 <;>
            rw [hf1] <;> simp <;> omega
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
          simp only [h2, ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]
          rw [abs_lt]
          rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2 <;>
            rw [hf2] <;> simp <;> omega
        · have hneZ : e ∉ zeroEdges f := by
            intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h3; norm_num at h3
          simp only [h3, (by norm_num : (3 : ℤ) ≠ 0), (by norm_num : (3 : ℤ) ≠ 1),
            (by norm_num : (3 : ℤ) ≠ 2), ↓reduceIte] at hb
          simp only [hneZ, ↓reduceIte]
          rw [abs_lt]
          rcases eq_or_eq_neg_of_abs_eq h3 with hf3 | hf3 <;>
            rw [hf3] <;> simp <;> omega
      · have hb := hbnd e
        have hf0 : f e = 0 := (Finset.mem_filter.mp heZ).2
        have h0 : |f e| = 0 := by simp [hf0]
        dsimp [doubleAugLow, doubleAugUpp] at hb
        simp only [h0, ↓reduceIte] at hb
        dsimp [h, fourFlowFlip]
        simp only [heZ, ↓reduceIte]
        cases zFlip e <;> simp <;> omega
      · have hb := hbnd e
        have hneZ : e ∉ zeroEdges f := by
          intro hm; have : f e = 0 := (Finset.mem_filter.mp hm).2; rw [this] at h2; norm_num at h2
        dsimp [doubleAugLow, doubleAugUpp] at hb
        simp only [h2, ↓reduceIte] at hb
        dsimp [h, fourFlowFlip]
        simp only [hneZ, ↓reduceIte]
        rcases eq_or_eq_neg_of_abs_eq h2 with hf2 | hf2 <;>
          rw [hf2] <;> simp <;> omega
  rw [hflip_equiv,
    exists_bounded_circulation_iff_cut_le D (doubleAugLow f) (doubleAugUpp f)
      (doubleAugLow_le_doubleAugUpp f)]
  refine forall_congr' fun S => ?_
  have hsum_low :
      ∑ e ∈ outCutEdges D S, doubleAugLow f e =
        1 * ((cutAbsFiber (outCutEdges D S) f 0).card : ℤ) +
        (-2) * ((cutAbsFiber (outCutEdges D S) f 1).card : ℤ) +
        0 * ((cutAbsFiber (outCutEdges D S) f 2).card : ℤ) +
        (-3) * ((cutAbsFiber (outCutEdges D S) f 3).card : ℤ) :=
    sum_ite_abs_fourFlow (outCutEdges D S) hf.2 1 (-2) 0 (-3)
  have hsum_upp :
      ∑ e ∈ inCutEdges D S, doubleAugUpp f e =
        2 * ((cutAbsFiber (inCutEdges D S) f 0).card : ℤ) +
        1 * ((cutAbsFiber (inCutEdges D S) f 1).card : ℤ) +
        1 * ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ) +
        0 * ((cutAbsFiber (inCutEdges D S) f 3).card : ℤ) :=
    sum_ite_abs_fourFlow (inCutEdges D S) hf.2 2 1 1 0
  rw [hsum_low, hsum_upp,
    cutAbsFiber_zero_eq_inter_zeroEdges (outCutEdges D S) f,
    cutAbsFiber_zero_eq_inter_zeroEdges (inCutEdges D S) f]
  omega
/-- **Direct Double-Augmentation `5`-Flow Theorem (`F = f + 2h`, Arbitrary `r_f(G)`)**:
if `f` is an integer `4`-flow on `G` and `zFlip : E → Bool` orients `zeroEdges f` so that every
cut `S ⊆ V` satisfies
`z⁺(S) ≤ 2 * z⁻(S) + 2 * a₁(S) + 3 * a₃(S) + b₁(S) + b₂(S)` on
`D = flipOrientation G (fourFlowFlip f zFlip)`, then `G` admits a nowhere-zero integer `5`-flow
explicitly given by `F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool)
    (hmargin : ∀ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      (outCutEdges D S ∩ zeroEdges f).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f).card +
        2 * (cutAbsFiber (outCutEdges D S) f 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f 3).card +
        (cutAbsFiber (inCutEdges D S) f 1).card +
        (cutAbsFiber (inCutEdges D S) f 2).card) :
    HasNowhereZeroIntFlow G 5 := by
  rcases (exists_doubleAugmentation_fiveFlow_iff_cut_margin hf zFlip).mpr hmargin with
    ⟨h, hh_circ, hF_nz5, _, _⟩
  refine ⟨fun e => f e + 2 * h e, fun v => ?_, fun e => hF_nz5 e⟩
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf.1 v, hh_circ v]

/-- **Unit-Flow Cut-Dominance `5`-Flow Theorem (`|∂(S) ∩ Z(f)| ≤ |{e ∈ ∂(S) | |f e| = 1}|`)**:
for any integer `4`-flow `f` on `G` (of arbitrary flow resistance `r_f(G)`), if on every vertex cut
`S ⊆ V` the number of zero edges in `∂(S)` does not exceed the number of unit-magnitude edges
(`|f e| = 1`) in `∂(S)`, then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`.

Unlike uniform `k`-edge-connectivity hypotheses, this bound allows up to `50%` zero edges in every
cut and holds non-vacuously on degree-`3` vertex cuts `{v}` of cubic graphs whenever a zero edge
meets two unit edges `(0, +1, -1)`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_unit_dominance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hdom : ∀ S : Finset V,
      (cutEdges G S ∩ zeroEdges f).card ≤ (cutAbsFiber (cutEdges G S) f 1).card) :
    HasNowhereZeroIntFlow G 5 := by
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_doubleAug_margin hf (fun _ => false)
  intro S
  set D := flipOrientation G (fourFlowFlip f (fun _ => false))
  have hcutD : cutEdges D S = cutEdges G S :=
    cutEdges_flipOrientation G (fourFlowFlip f (fun _ => false)) S
  have hZ_le : (outCutEdges D S ∩ zeroEdges f).card ≤ (cutEdges G S ∩ zeroEdges f).card := by
    rw [← hcutD]
    exact Finset.card_le_card
      (Finset.inter_subset_inter_right (Finset.subset_union_left (s₁ := outCutEdges D S)))
  have hU_part :
      (cutAbsFiber (cutEdges G S) f 1).card =
        (cutAbsFiber (outCutEdges D S) f 1).card +
        (cutAbsFiber (inCutEdges D S) f 1).card := by
    rw [← hcutD]
    have hfeq :
        cutAbsFiber (cutEdges D S) f 1 =
          cutAbsFiber (outCutEdges D S) f 1 ∪ cutAbsFiber (inCutEdges D S) f 1 := by
      dsimp [cutAbsFiber, cutEdges]
      exact Finset.filter_union _ _ _
    have hdisj :
        Disjoint (cutAbsFiber (outCutEdges D S) f 1) (cutAbsFiber (inCutEdges D S) f 1) :=
      (disjoint_outCutEdges_inCutEdges D S).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfeq, Finset.card_union_of_disjoint hdisj]
  have hd := hdom S
  omega

end TruthMines.TutteFiveFlowConjecture
