import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation
import TruthMines.TutteFiveFlowConjecture.ThreeMatchingCanonicalArms

/-!
# Color-Fiber Integer `4`-Flow Lifts and Monochromatic Kempe Cut Double-Augmentation Compatibility

Bridges Klein-four Kempe component decompositions (`ThreeMatchingCanonicalArms.lean`) directly to
Hoffman's `F = f₀ + 2 * h` `5`-flow double-augmentation cut inequality
(`DoubleAugmentationFiveFlow.lean`, `SignedTwoDoubleAugmentation.lean`):

1. `exists_intFourFlow_colorFibers_of_kleinFour`:
   every Klein-four circulation `φ : E → ZMod 2 × ZMod 2` lifts via `f₀ = ψ₁ + 2 * ψ₂` to an
   integer `4`-flow with `zeroEdges f₀ = zeroEdges φ`, `|f₀| = 1` on `colorEdges φ (1, 0)`,
   `|f₀| = 2` on `colorEdges φ (0, 1)`, and `|f₀| ∈ {1, 3}` on `colorEdges φ (1, 1)`.
2. `doubleAug_margin_of_monochromatic_c10_cut`, `doubleAug_margin_of_monochromatic_c01_cut`,
   and `doubleAug_margin_of_monochromatic_c11_twoZero_cut`:
   proves that on `f₀`, every `(1, 0)`-monochromatic Kempe cut with `|∂S ∩ Z| ≤ |∂S \ Z|`, every
   `(0, 1)`-monochromatic Kempe cut with `2 |∂S ∩ Z| ≤ |∂S \ Z|` (or `4 ≤ |∂S \ Z|` under
   non-monodirectional `3`-zero orientation), and every `(1, 1)`-monochromatic `≤ 2`-zero Kempe cut
   with `1 ≤ |∂S \ Z|` satisfies the exact Hoffman `5`-flow double-augmentation cut inequality on
   both `S` and `Finset.univ \ S` (`cutEdges_univ_sdiff_eq`).

Used in `ThreeMatchingCanonicalJoins.lean` to prove the `2`-vs.-`3` active Kempe-join dichotomy and
full double-augmentation compatibility across all canonical Kempe cuts in `(1, 1, 4)` Branch 4.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma prod_fst_sum_local {ι A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma prod_snd_sum_local {ι A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Color-Fiber Preserving Integer `4`-Flow Lift of a Klein-Four Circulation**:
every Klein-four circulation `φ : E → ZMod 2 × ZMod 2` lifts to an integer `4`-flow
`f₀ = ψ₁ + 2 * ψ₂` with `zeroEdges f₀ = zeroEdges φ`, `|f₀| = 1` on `colorEdges φ (1, 0)`,
`|f₀| = 2` on `colorEdges φ (0, 1)`, and `|f₀| ∈ {1, 3}` on `colorEdges φ (1, 1)`. -/
theorem exists_intFourFlow_colorFibers_of_kleinFour
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ) :
    ∃ f₀ : E → ℤ,
      IsIntFourFlow G f₀ ∧
      zeroEdges f₀ = zeroEdges φ ∧
      (∀ e ∈ colorEdges φ (1, 0), |f₀ e| = 1) ∧
      (∀ e ∈ colorEdges φ (0, 1), |f₀ e| = 2) ∧
      (∀ e ∈ colorEdges φ (1, 1), |f₀ e| = 1 ∨ |f₀ e| = 3) := by
  let g₁ : E → ZMod 2 := fun e => (φ e).1
  let g₂ : E → ZMod 2 := fun e => (φ e).2
  have hg₁_circ : IsCirculation G g₁ := by
    intro v; have h := congrArg Prod.fst (hφ v)
    rw [prod_fst_sum_local, prod_fst_sum_local] at h; exact h
  have hg₂_circ : IsCirculation G g₂ := by
    intro v; have h := congrArg Prod.snd (hφ v)
    rw [prod_snd_sum_local, prod_snd_sum_local] at h; exact h
  rcases lift_zmod2_circulation_to_sign hg₁_circ with ⟨ψ₁, hψ₁_circ, hψ₁_abs, hψ₁_mod, hψ₁_z⟩
  rcases lift_zmod2_circulation_to_sign hg₂_circ with ⟨ψ₂, hψ₂_circ, hψ₂_abs, hψ₂_mod, hψ₂_z⟩
  let f₀ : E → ℤ := fun e => ψ₁ e + 2 * ψ₂ e
  have h1_unit : ∀ e : E, g₁ e = 1 → ψ₁ e = 1 ∨ ψ₁ e = -1 := by
    intro e hg1
    have habs := abs_le.mp (hψ₁_abs e)
    have hnz : ψ₁ e ≠ 0 := by
      intro h0; have hm := hψ₁_mod e; rw [h0] at hm; simp [hg1] at hm
    omega
  have h2_unit : ∀ e : E, g₂ e = 1 → ψ₂ e = 1 ∨ ψ₂ e = -1 := by
    intro e hg2
    have habs := abs_le.mp (hψ₂_abs e)
    have hnz : ψ₂ e ≠ 0 := by
      intro h0; have hm := hψ₂_mod e; rw [h0] at hm; simp [hg2] at hm
    omega
  have hf₀ : IsIntFourFlow G f₀ := by
    refine ⟨fun v => ?_, fun e => ?_⟩
    · dsimp [f₀]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v]
    · have h1 := abs_le.mp (hψ₁_abs e)
      have h2 := abs_le.mp (hψ₂_abs e)
      rw [abs_lt]; dsimp [f₀]; omega
  have hZ : zeroEdges f₀ = zeroEdges φ := by
    ext e
    simp only [zeroEdges, Finset.mem_filter, Finset.mem_univ, true_and, f₀]
    constructor
    · intro h0
      have h1 := abs_le.mp (hψ₁_abs e); have h2 := abs_le.mp (hψ₂_abs e)
      have hp1 : ψ₁ e = 0 := by omega
      have hp2 : ψ₂ e = 0 := by omega
      have hg1 : g₁ e = 0 := by rw [← hψ₁_mod e, hp1]; simp
      have hg2 : g₂ e = 0 := by rw [← hψ₂_mod e, hp2]; simp
      exact Prod.ext hg1 hg2
    · intro h0
      have hp1 : ψ₁ e = 0 := hψ₁_z e (by dsimp [g₁]; rw [h0]; rfl)
      have hp2 : ψ₂ e = 0 := hψ₂_z e (by dsimp [g₂]; rw [h0]; rfl)
      omega
  refine ⟨f₀, hf₀, hZ, ?_, ?_, ?_⟩
  · intro e he
    have hpe : φ e = (1, 0) := (Finset.mem_filter.mp he).2
    have hp2 : ψ₂ e = 0 := hψ₂_z e (by dsimp [g₂]; rw [hpe])
    rcases h1_unit e (by dsimp [g₁]; rw [hpe]) with h1 | h1 <;> simp [f₀, hp2, h1]
  · intro e he
    have hpe : φ e = (0, 1) := (Finset.mem_filter.mp he).2
    have hp1 : ψ₁ e = 0 := hψ₁_z e (by dsimp [g₁]; rw [hpe])
    rcases h2_unit e (by dsimp [g₂]; rw [hpe]) with h2 | h2 <;> (dsimp [f₀]; rw [hp1, h2]; norm_num)
  · intro e he
    have hpe : φ e = (1, 1) := (Finset.mem_filter.mp he).2
    rcases h1_unit e (by dsimp [g₁]; rw [hpe]) with h1 | h1 <;>
    rcases h2_unit e (by dsimp [g₂]; rw [hpe]) with h2 | h2 <;>
      (dsimp [f₀]; rw [h1, h2]; norm_num)

private lemma cut_sdiff_zero_split
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {f : E → ℤ} (hf : IsIntFourFlow G f)
    (zFlip : E → Bool) (S : Finset V) :
    let D := flipOrientation G (fourFlowFlip f zFlip)
    (cutEdges G S ∩ zeroEdges f).card =
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card ∧
    (cutEdges G S \ zeroEdges f).card =
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (outCutEdges D S) f 2).card +
      (cutAbsFiber (outCutEdges D S) f 3).card +
      (cutAbsFiber (inCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 2).card +
      (cutAbsFiber (inCutEdges D S) f 3).card := by
  intro D
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hdisj_oi : Disjoint (outCutEdges D S) (inCutEdges D S) := disjoint_outCutEdges_inCutEdges D S
  have hZ_split : (cutEdges G S ∩ zeroEdges f).card =
      (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card := by
    rw [← hcutD]
    have hdZ : Disjoint (outCutEdges D S ∩ zeroEdges f) (inCutEdges D S ∩ zeroEdges f) :=
      hdisj_oi.mono Finset.inter_subset_left Finset.inter_subset_left
    have huZ : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
        cutEdges D S ∩ zeroEdges f := by
      ext e; simp [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
    rw [← Finset.card_union_of_disjoint hdZ, huZ]
  have hside : ∀ C : Finset E,
      C.card = (C ∩ zeroEdges f).card + (cutAbsFiber C f 1).card +
        (cutAbsFiber C f 2).card + (cutAbsFiber C f 3).card := by
    intro C
    have hd01 : Disjoint (cutAbsFiber C f 0) (cutAbsFiber C f 1) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp a).2; have := (Finset.mem_filter.mp b).2; omega
    have hd012 : Disjoint (cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) (cutAbsFiber C f 2) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp b).2
      rcases Finset.mem_union.mp a with ha | ha <;> (have := (Finset.mem_filter.mp ha).2; omega)
    have hd0123 : Disjoint ((cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) ∪ cutAbsFiber C f 2)
        (cutAbsFiber C f 3) := by
      rw [Finset.disjoint_left]; intro e a b
      have := (Finset.mem_filter.mp b).2
      simp only [Finset.mem_union] at a
      rcases a with (ha | ha) | ha <;>
        (have := (Finset.mem_filter.mp ha).2; omega)
    have hun : ((cutAbsFiber C f 0 ∪ cutAbsFiber C f 1) ∪ cutAbsFiber C f 2) ∪
        cutAbsFiber C f 3 = C := by
      ext e; simp only [cutAbsFiber, Finset.mem_union, Finset.mem_filter]
      refine ⟨by rintro (((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he, fun he => ?_⟩
      have := abs_nonneg (f e); have := hf.2 e
      have hc : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl ⟨he, h0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨he, h1⟩))
      · exact Or.inl (Or.inr ⟨he, h2⟩)
      · exact Or.inr ⟨he, h3⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hd01, cutAbsFiber_zero_eq_inter_zeroEdges] at hc
    exact hc.symm
  have htot : (cutEdges G S).card = (outCutEdges D S).card + (inCutEdges D S).card := by
    rw [← hcutD]; exact Finset.card_union_of_disjoint hdisj_oi
  have hsd := Finset.card_sdiff_add_card_inter (cutEdges G S) (zeroEdges f)
  have ho := hside (outCutEdges D S)
  have hi := hside (inCutEdges D S)
  exact ⟨hZ_split, by omega⟩

/-- **Double-Augmentation Margin on `(1, 0)`-Monochromatic Kempe Cuts (`|f₀| = 1`)**:
every cut `S` with `cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 0)` and
`(cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card` satisfies the exact
Hoffman `F = f₀ + 2 * h` double-augmentation cut inequality for **every** zero orientation `zFlip`. -/
theorem doubleAug_margin_of_monochromatic_c10_cut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀)
    (hc10 : ∀ e ∈ colorEdges φ (1, 0), |f₀ e| = 1)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 0))
    (hle : (cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card)
    (zFlip : E → Bool) :
    let D := flipOrientation G (fourFlowFlip f₀ zFlip)
    (outCutEdges D S ∩ zeroEdges f₀).card ≤
      2 * (inCutEdges D S ∩ zeroEdges f₀).card +
      2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
      3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
      (cutAbsFiber (inCutEdges D S) f₀ 1).card +
      (cutAbsFiber (inCutEdges D S) f₀ 2).card := by
  intro D
  have hsp := cut_sdiff_zero_split G hf₀ zFlip S
  change (cutEdges G S ∩ zeroEdges f₀).card =
      (outCutEdges D S ∩ zeroEdges f₀).card + (inCutEdges D S ∩ zeroEdges f₀).card ∧
    (cutEdges G S \ zeroEdges f₀).card =
      (cutAbsFiber (outCutEdges D S) f₀ 1).card + (cutAbsFiber (outCutEdges D S) f₀ 2).card +
      (cutAbsFiber (outCutEdges D S) f₀ 3).card +
      (cutAbsFiber (inCutEdges D S) f₀ 1).card + (cutAbsFiber (inCutEdges D S) f₀ 2).card +
      (cutAbsFiber (inCutEdges D S) f₀ 3).card at hsp
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hzero_k : ∀ (C : Finset E) (k : ℤ), C ⊆ cutEdges D S → k ≠ 1 → k ≠ 0 →
      (cutAbsFiber C f₀ k).card = 0 := by
    intro C k hC hk1 hk0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hfk⟩
    have he_cut : e ∈ cutEdges G S := hcutD ▸ hC heC
    have he_notZ : e ∉ zeroEdges f₀ := by
      intro heZ; have h0 := (Finset.mem_filter.mp heZ).2; rw [h0] at hfk; simp at hfk; exact hk0 hfk.symm
    have h1 := hc10 e (hmono (Finset.mem_sdiff.mpr ⟨he_cut, he_notZ⟩))
    exact hk1 (hfk.symm.trans h1)
  have ha2 := hzero_k (outCutEdges D S) 2 Finset.subset_union_left (by decide) (by decide)
  have ha3 := hzero_k (outCutEdges D S) 3 Finset.subset_union_left (by decide) (by decide)
  have hb2 := hzero_k (inCutEdges D S) 2 Finset.subset_union_right (by decide) (by decide)
  have hb3 := hzero_k (inCutEdges D S) 3 Finset.subset_union_right (by decide) (by decide)
  rw [ha2, ha3, hb2, hb3] at hsp
  omega

/-- **Double-Augmentation Margin on `(0, 1)`-Monochromatic Kempe Cuts (`|f₀| = 2`)**:
every cut `S` with `cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (0, 1)` has equal outgoing and
incoming `|f₀| = 2` fibers `a₂(S) = b₂(S) = |∂S \ Z| / 2`, hence satisfies Hoffman's
`F = f₀ + 2 * h` double-augmentation inequality for **every** `zFlip` whenever
`2 * (cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card`, and for every
`zFlip` with `(outCutEdges D S ∩ zeroEdges f₀).card ≤ 2 ∨ 1 ≤ (inCutEdges D S ∩ zeroEdges f₀).card`
whenever `4 ≤ (cutEdges G S \ zeroEdges f₀).card` and `(cutEdges G S ∩ zeroEdges f₀).card ≤ 3`. -/
theorem doubleAug_margin_of_monochromatic_c01_cut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀)
    (hc01 : ∀ e ∈ colorEdges φ (0, 1), |f₀ e| = 2)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (0, 1))
    (zFlip : E → Bool) :
    let D := flipOrientation G (fourFlowFlip f₀ zFlip)
    (2 * (cutEdges G S ∩ zeroEdges f₀).card ≤ (cutEdges G S \ zeroEdges f₀).card →
      (outCutEdges D S ∩ zeroEdges f₀).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f₀).card +
        2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
        (cutAbsFiber (inCutEdges D S) f₀ 1).card +
        (cutAbsFiber (inCutEdges D S) f₀ 2).card) ∧
    (4 ≤ (cutEdges G S \ zeroEdges f₀).card →
      (cutEdges G S ∩ zeroEdges f₀).card ≤ 3 →
      ((outCutEdges D S ∩ zeroEdges f₀).card ≤ 2 ∨ 1 ≤ (inCutEdges D S ∩ zeroEdges f₀).card) →
      (outCutEdges D S ∩ zeroEdges f₀).card ≤
        2 * (inCutEdges D S ∩ zeroEdges f₀).card +
        2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
        3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
        (cutAbsFiber (inCutEdges D S) f₀ 1).card +
        (cutAbsFiber (inCutEdges D S) f₀ 2).card) := by
  intro D
  have hsp := cut_sdiff_zero_split G hf₀ zFlip S
  have hcons := fourFlow_fiber_cut_eq hf₀ zFlip S
  change (cutEdges G S ∩ zeroEdges f₀).card =
      (outCutEdges D S ∩ zeroEdges f₀).card + (inCutEdges D S ∩ zeroEdges f₀).card ∧
    (cutEdges G S \ zeroEdges f₀).card =
      (cutAbsFiber (outCutEdges D S) f₀ 1).card + (cutAbsFiber (outCutEdges D S) f₀ 2).card +
      (cutAbsFiber (outCutEdges D S) f₀ 3).card +
      (cutAbsFiber (inCutEdges D S) f₀ 1).card + (cutAbsFiber (inCutEdges D S) f₀ 2).card +
      (cutAbsFiber (inCutEdges D S) f₀ 3).card at hsp
  change (cutAbsFiber (outCutEdges D S) f₀ 1).card +
      2 * (cutAbsFiber (outCutEdges D S) f₀ 2).card +
      3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card =
    (cutAbsFiber (inCutEdges D S) f₀ 1).card +
      2 * (cutAbsFiber (inCutEdges D S) f₀ 2).card +
      3 * (cutAbsFiber (inCutEdges D S) f₀ 3).card at hcons
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hzero_k : ∀ (C : Finset E) (k : ℤ), C ⊆ cutEdges D S → k ≠ 2 → k ≠ 0 →
      (cutAbsFiber C f₀ k).card = 0 := by
    intro C k hC hk2 hk0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hfk⟩
    have he_cut : e ∈ cutEdges G S := hcutD ▸ hC heC
    have he_notZ : e ∉ zeroEdges f₀ := by
      intro heZ; have h0 := (Finset.mem_filter.mp heZ).2; rw [h0] at hfk; simp at hfk; exact hk0 hfk.symm
    have h2 := hc01 e (hmono (Finset.mem_sdiff.mpr ⟨he_cut, he_notZ⟩))
    exact hk2 (hfk.symm.trans h2)
  have ha1 := hzero_k (outCutEdges D S) 1 Finset.subset_union_left (by decide) (by decide)
  have ha3 := hzero_k (outCutEdges D S) 3 Finset.subset_union_left (by decide) (by decide)
  have hb1 := hzero_k (inCutEdges D S) 1 Finset.subset_union_right (by decide) (by decide)
  have hb3 := hzero_k (inCutEdges D S) 3 Finset.subset_union_right (by decide) (by decide)
  rw [ha1, ha3, hb1, hb3] at hsp hcons
  refine ⟨fun _ => by omega, fun _ _ hdir => ?_⟩
  rcases hdir with _ | _ <;> omega

/-- **Double-Augmentation Margin on `(1, 1)`-Monochromatic `≤ 2`-Zero Kempe Cuts (`|f₀| ∈ {1, 3}`)**:
every cut `S` with `cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 1)`,
`(cutEdges G S ∩ zeroEdges f₀).card ≤ 2`, and `1 ≤ (cutEdges G S \ zeroEdges f₀).card` satisfies
`2 ≤ 2 * a₁(S) + 3 * a₃(S)` and hence satisfies Hoffman's `F = f₀ + 2 * h` double-augmentation cut
inequality for **every** zero orientation `zFlip`. -/
theorem doubleAug_margin_of_monochromatic_c11_twoZero_cut
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {φ : E → ZMod 2 × ZMod 2} {f₀ : E → ℤ}
    (hf₀ : IsIntFourFlow G f₀)
    (hc11 : ∀ e ∈ colorEdges φ (1, 1), |f₀ e| = 1 ∨ |f₀ e| = 3)
    {S : Finset V}
    (hmono : cutEdges G S \ zeroEdges f₀ ⊆ colorEdges φ (1, 1))
    (hz_le2 : (cutEdges G S ∩ zeroEdges f₀).card ≤ 2)
    (hnz_pos : 1 ≤ (cutEdges G S \ zeroEdges f₀).card)
    (zFlip : E → Bool) :
    let D := flipOrientation G (fourFlowFlip f₀ zFlip)
    (outCutEdges D S ∩ zeroEdges f₀).card ≤
      2 * (inCutEdges D S ∩ zeroEdges f₀).card +
      2 * (cutAbsFiber (outCutEdges D S) f₀ 1).card +
      3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card +
      (cutAbsFiber (inCutEdges D S) f₀ 1).card +
      (cutAbsFiber (inCutEdges D S) f₀ 2).card := by
  intro D
  have hsp := cut_sdiff_zero_split G hf₀ zFlip S
  have hcons := fourFlow_fiber_cut_eq hf₀ zFlip S
  change (cutEdges G S ∩ zeroEdges f₀).card =
      (outCutEdges D S ∩ zeroEdges f₀).card + (inCutEdges D S ∩ zeroEdges f₀).card ∧
    (cutEdges G S \ zeroEdges f₀).card =
      (cutAbsFiber (outCutEdges D S) f₀ 1).card + (cutAbsFiber (outCutEdges D S) f₀ 2).card +
      (cutAbsFiber (outCutEdges D S) f₀ 3).card +
      (cutAbsFiber (inCutEdges D S) f₀ 1).card + (cutAbsFiber (inCutEdges D S) f₀ 2).card +
      (cutAbsFiber (inCutEdges D S) f₀ 3).card at hsp
  change (cutAbsFiber (outCutEdges D S) f₀ 1).card +
      2 * (cutAbsFiber (outCutEdges D S) f₀ 2).card +
      3 * (cutAbsFiber (outCutEdges D S) f₀ 3).card =
    (cutAbsFiber (inCutEdges D S) f₀ 1).card +
      2 * (cutAbsFiber (inCutEdges D S) f₀ 2).card +
      3 * (cutAbsFiber (inCutEdges D S) f₀ 3).card at hcons
  have hcutD : cutEdges D S = cutEdges G S := cutEdges_flipOrientation G _ S
  have hzero2 : ∀ C : Finset E, C ⊆ cutEdges D S → (cutAbsFiber C f₀ 2).card = 0 := by
    intro C hC
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heC, hf2⟩
    have he_cut : e ∈ cutEdges G S := hcutD ▸ hC heC
    have he_notZ : e ∉ zeroEdges f₀ := by
      intro heZ; have h0 := (Finset.mem_filter.mp heZ).2; rw [h0] at hf2; norm_num at hf2
    rcases hc11 e (hmono (Finset.mem_sdiff.mpr ⟨he_cut, he_notZ⟩)) with h1 | h3 <;> omega
  have ha2 := hzero2 (outCutEdges D S) Finset.subset_union_left
  have hb2 := hzero2 (inCutEdges D S) Finset.subset_union_right
  rw [ha2, hb2] at hsp hcons
  omega

/-- Complement symmetry of `cutEdges G`, allowing all three monochromatic double-augmentation
margin theorems above to apply directly to `Finset.univ \ S` as well as `S`. -/
lemma cutEdges_univ_sdiff_eq
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

end TruthMines.TutteFiveFlowConjecture
