import TruthMines.TutteFiveFlowConjecture.SignedTwoDoubleAugmentation

/-!
# Eulerian-Balanced `|f| = 2` Sign-Reversal Duality and `{1, 3}`-Symmetric Double Augmentation

Applies `exists_balanced_unit_flow_on_subset` to the `|f e| = 2` edge fiber
`twoEdges f := {e | |f e| = 2}` on `D = flipOrientation G (fourFlowFlip f zFlip)` to construct an
optimal per-edge sign-reversal mask `tFlip : E → Bool` (`exists_balanced_twoFlip`), and combines it
with `exists_balanced_zeroFlip`, `fourFlow_fiber_cut_eq`, and
`exists_signedTwo_doubleAugmentation_fiveFlow_iff_cut_margin` to prove:

1. `hasNowhereZeroIntFlow_five_of_intFourFlow_balancedTwo_oddZero_dominance`:
   completely orientation-free, `{1, 3}`-symmetric double-augmentation `5`-flow criterion
   `3 * m_Z(S) + 3 * m_2(S) ≤ z(S) + 3 * c₁(S) + c₂(S) + 3 * c₃(S)` on every vertex cut `S ⊆ V`,
   moving `3 * c₃(S)` from the obstructing side to the supporting side with full weight `+3`.
2. `hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianTwo_cut_bound`:
   whenever `oddTwoVerts G f = ∅` (the `|f| = 2` subgraph is Eulerian),
   `3 * m_Z(S) ≤ |∂_G(S)| + 2 * c₁(S) + 2 * c₃(S)` suffices for a nowhere-zero `5`-flow.
3. `hasNowhereZeroIntFlow_five_of_oddAbsFourFlow_cut_bound`:
   for any `{0, ±1, ±3}`-circulation `f` (`∀ e, |f e| ≠ 2`),
   `3 * m_Z(S) + 2 * z(S) ≤ 3 * |∂_G(S)|` suffices for a nowhere-zero integer `5`-flow. (Note: the
   uniform specialization `5 * z(S) ≤ 3 * |∂_G(S)|` applies primarily to higher-degree multigraphs
   or Hamiltonian odd `2`-factors on cubic graphs, whereas the `m_Z(S)`-aware criteria here and in
   `SignedTwoDoubleAugmentation.lean` handle multi-component odd subgraphs separated by zero cuts.)
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- The `|f e| = 2` edge fiber `{e : E | |f e| = 2}`. -/
def twoEdges {E : Type} [Fintype E] (f : E → ℤ) : Finset E :=
  Finset.univ.filter (fun e => |f e| = 2)

/-- Vertices of odd degree in the `|f e| = 2` edge fiber `twoEdges f`. -/
def oddTwoVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f : E → ℤ) : Finset V :=
  oddSubgraphVerts G (twoEdges f)

lemma oddSubgraphVerts_flipOrientation
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (fl : E → Bool) (H : Finset E) :
    oddSubgraphVerts (flipOrientation G fl) H = oddSubgraphVerts G H := by
  have hinc : ∀ v : V, incidentEdges (flipOrientation G fl) v = incidentEdges G v := by
    intro v
    ext e
    rw [incidentEdges, incidentEdges, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, flipOrientation]
    cases fl e <;> simp [or_comm]
  ext v
  simp [oddSubgraphVerts, hinc v]

/-- **Optimal Eulerian / Near-Eulerian `|f| = 2` Sign-Reversal Mask (`exists_balanced_twoFlip`)**:
for any loopless multigraph `G`, any `f : E → ℤ`, and any `zFlip : E → Bool`, letting
`D = flipOrientation G (fourFlowFlip f zFlip)`, there exists `tFlip : E → Bool` such that on every
cut `S ⊆ V`,
`|2 * (a₂_flip(S) - b₂_flip(S)) - (a₂(S) - b₂(S))| ≤ min (c₂(S), min (|S ∩ O₂|, |(V \ S) ∩ O₂|))`
where `O₂ = oddTwoVerts G f`. -/
theorem exists_balanced_twoFlip
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (f : E → ℤ) (zFlip : E → Bool) :
    ∃ tFlip : E → Bool, ∀ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      let a₂ := ((cutAbsFiber (outCutEdges D S) f 2).card : ℤ)
      let b₂ := ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ)
      let a₂f := ((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ)
      let b₂f := ((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ)
      |2 * (a₂f - b₂f) - (a₂ - b₂)| ≤ ((cutAbsFiber (cutEdges G S) f 2).card : ℤ) ∧
      |2 * (a₂f - b₂f) - (a₂ - b₂)| ≤ ((S ∩ oddTwoVerts G f).card : ℤ) ∧
      |2 * (a₂f - b₂f) - (a₂ - b₂)| ≤ (((Finset.univ \ S) ∩ oddTwoVerts G f).card : ℤ) := by
  set D := flipOrientation G (fourFlowFlip f zFlip)
  have hloopD : ∀ e : E, D.src e ≠ D.dst e := by
    intro e
    dsimp [D, flipOrientation]
    cases fourFlowFlip f zFlip e
    · exact hloop e
    · exact (hloop e).symm
  let E₂ := twoEdges f
  rcases exists_balanced_unit_flow_on_subset hloopD E₂ with ⟨ψ, hψ_out, hψ_one, hψ_net⟩
  let tFlip : E → Bool := fun e => decide (ψ e = 1)
  refine ⟨tFlip, fun S => ?_⟩
  have hoddD : oddSubgraphVerts D E₂ = oddTwoVerts G f :=
    oddSubgraphVerts_flipOrientation G (fourFlowFlip f zFlip) E₂
  have hcut_sum_eq : ∀ C : Finset E,
      (∑ e ∈ C, ψ e) =
        2 * ((cutTwoFlip C f tFlip).card : ℤ) - ((cutAbsFiber C f 2).card : ℤ) := by
    intro C
    have hc_flip : ((cutTwoFlip C f tFlip).card : ℤ) =
        ∑ e ∈ C, (if |f e| = 2 ∧ tFlip e = true then (1 : ℤ) else 0) := by
      dsimp [cutTwoFlip]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : |f e| = 2 ∧ tFlip e = true <;> simp [h]
    have hc_fib : ((cutAbsFiber C f 2).card : ℤ) =
        ∑ e ∈ C, (if |f e| = 2 then (1 : ℤ) else 0) := by
      dsimp [cutAbsFiber]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : |f e| = 2 <;> simp [h]
    rw [hc_flip, hc_fib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he2 : |f e| = 2
    · have hmem2 : e ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he2⟩
      rcases eq_or_eq_neg_of_abs_eq (hψ_one e hmem2) with hp | hm
      · have htf : tFlip e = true := by simp [tFlip, hp]
        simp [he2, htf, hp]
      · have htf : tFlip e = false := by simp [tFlip, hm]
        simp [he2, htf, hm]
    · have hnot2 : e ∉ E₂ := fun h => he2 (Finset.mem_filter.mp h).2
      simp [he2, hψ_out e hnot2]
  have habs_bound : ∀ A : Finset V,
      |2 * (((cutTwoFlip (outCutEdges D A) f tFlip).card : ℤ) -
            ((cutTwoFlip (inCutEdges D A) f tFlip).card : ℤ)) -
          (((cutAbsFiber (outCutEdges D A) f 2).card : ℤ) -
           ((cutAbsFiber (inCutEdges D A) f 2).card : ℤ))| ≤
        ((A ∩ oddTwoVerts G f).card : ℤ) := by
    intro A
    have hdiff :
        2 * (((cutTwoFlip (outCutEdges D A) f tFlip).card : ℤ) -
              ((cutTwoFlip (inCutEdges D A) f tFlip).card : ℤ)) -
            (((cutAbsFiber (outCutEdges D A) f 2).card : ℤ) -
             ((cutAbsFiber (inCutEdges D A) f 2).card : ℤ)) =
        (∑ e ∈ outCutEdges D A, ψ e) - (∑ e ∈ inCutEdges D A, ψ e) := by
      rw [hcut_sum_eq (outCutEdges D A), hcut_sum_eq (inCutEdges D A)]
      ring
    rw [hdiff, abs_sub_comm, ← sum_vertex_netFlow_eq_cut_diff D A ψ]
    refine (Finset.abs_sum_le_sum_abs _ A).trans ?_
    have hsum_ind :
        (∑ x ∈ A,
          |(∑ e ∈ Finset.univ.filter (fun e => D.dst e = x), ψ e) -
           (∑ e ∈ Finset.univ.filter (fun e => D.src e = x), ψ e)|) =
        ((A ∩ oddTwoVerts G f).card : ℤ) := by
      simp_rw [hψ_net, hoddD]
      rw [← Finset.sum_filter]
      have hf : A.filter (fun x => x ∈ oddTwoVerts G f) = A ∩ oddTwoVerts G f := by
        ext x; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_of_eq hsum_ind
  -- Part 1: bound by `c₂(S) = a₂(S) + b₂(S)`
  have ha2f_le : (cutTwoFlip (outCutEdges D S) f tFlip).card ≤
      (cutAbsFiber (outCutEdges D S) f 2).card :=
    Finset.card_le_card fun e he =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
  have hb2f_le : (cutTwoFlip (inCutEdges D S) f tFlip).card ≤
      (cutAbsFiber (inCutEdges D S) f 2).card :=
    Finset.card_le_card fun e he =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.1⟩
  have hc2_sum :
      (cutAbsFiber (outCutEdges D S) f 2).card + (cutAbsFiber (inCutEdges D S) f 2).card =
        (cutAbsFiber (cutEdges G S) f 2).card := by
    have hcutD : cutEdges D S = cutEdges G S :=
      cutEdges_flipOrientation G (fourFlowFlip f zFlip) S
    have hun : cutAbsFiber (outCutEdges D S) f 2 ∪ cutAbsFiber (inCutEdges D S) f 2 =
        cutAbsFiber (cutEdges D S) f 2 := by
      dsimp [cutAbsFiber, cutEdges]; exact (Finset.filter_union _ _ _).symm
    have hdisj : Disjoint (cutAbsFiber (outCutEdges D S) f 2) (cutAbsFiber (inCutEdges D S) f 2) :=
      (disjoint_outCutEdges_inCutEdges D S).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hle_c2 :
      |2 * (((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ) -
            ((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ)) -
          (((cutAbsFiber (outCutEdges D S) f 2).card : ℤ) -
           ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ))| ≤
        ((cutAbsFiber (cutEdges G S) f 2).card : ℤ) := by
    rw [abs_le]; omega
  -- Part 3: complement symmetry `outCutEdges D (univ \ S) = inCutEdges D S`
  have hout_compl : outCutEdges D (Finset.univ \ S) = inCutEdges D S := by
    ext e; simp [outCutEdges, inCutEdges]
  have hin_compl : inCutEdges D (Finset.univ \ S) = outCutEdges D S := by
    ext e; simp [outCutEdges, inCutEdges]
  have hle_Sc :
      |2 * (((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ) -
            ((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ)) -
          (((cutAbsFiber (outCutEdges D S) f 2).card : ℤ) -
           ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ))| ≤
        (((Finset.univ \ S) ∩ oddTwoVerts G f).card : ℤ) := by
    have h := habs_bound (Finset.univ \ S)
    rw [hout_compl, hin_compl] at h
    have hneg :
        |2 * (((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ) -
              ((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ)) -
            (((cutAbsFiber (inCutEdges D S) f 2).card : ℤ) -
             ((cutAbsFiber (outCutEdges D S) f 2).card : ℤ))| =
        |2 * (((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ) -
              ((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ)) -
            (((cutAbsFiber (outCutEdges D S) f 2).card : ℤ) -
             ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ))| := by
      rw [← abs_neg]; congr 1; ring
    rwa [← hneg]
  exact ⟨hle_c2, habs_bound S, hle_Sc⟩

/-- **Balanced `|f| = 2` Sign-Reversal & `{1, 3}`-Symmetric Double-Augmentation `5`-Flow Theorem**:
for any integer `4`-flow `f` on a finite loopless oriented multigraph `G`, let
`O_Z = oddZeroVerts G f` and `O₂ = oddTwoVerts G f`. If every vertex cut `S ⊆ V` satisfies
`3 * m_Z(S) + 3 * m_2(S) ≤ z(S) + 3 * c₁(S) + c₂(S) + 3 * c₃(S)`,
then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_balancedTwo_oddZero_dominance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hdom : ∀ S : Finset V,
      let z := (cutEdges G S ∩ zeroEdges f).card
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₂ := (cutAbsFiber (cutEdges G S) f 2).card
      let c₃ := (cutAbsFiber (cutEdges G S) f 3).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      let m₂ := min c₂ (min (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card)
      3 * mZ + 3 * m₂ ≤ z + 3 * c₁ + c₂ + 3 * c₃) :
    HasNowhereZeroIntFlow G 5 := by
  rcases exists_balanced_zeroFlip hloop f with ⟨zFlip, hzFlip⟩
  rcases exists_balanced_twoFlip hloop f zFlip with ⟨tFlip, htFlip⟩
  rcases (exists_signedTwo_doubleAugmentation_fiveFlow_iff_cut_margin hf zFlip tFlip).mpr
      (fun S => by
        set D := flipOrientation G (fourFlowFlip f zFlip)
        rcases hzFlip S with ⟨hz1, hz2, hz3⟩
        rcases htFlip S with ⟨ht1, ht2, ht3⟩
        have hcutD : cutEdges D S = cutEdges G S :=
          cutEdges_flipOrientation G (fourFlowFlip f zFlip) S
        have hdisjD : Disjoint (outCutEdges D S) (inCutEdges D S) :=
          disjoint_outCutEdges_inCutEdges D S
        have hz_sum :
            (outCutEdges D S ∩ zeroEdges f).card + (inCutEdges D S ∩ zeroEdges f).card =
              (cutEdges G S ∩ zeroEdges f).card := by
          have hun : (outCutEdges D S ∩ zeroEdges f) ∪ (inCutEdges D S ∩ zeroEdges f) =
              cutEdges D S ∩ zeroEdges f := by
            dsimp [cutEdges]; exact (Finset.union_inter_distrib_right _ _ _).symm
          rw [← hcutD, ← hun, Finset.card_union_of_disjoint
            (hdisjD.mono Finset.inter_subset_left Finset.inter_subset_left)]
        have hck_sum : ∀ m : ℤ,
            (cutAbsFiber (outCutEdges D S) f m).card + (cutAbsFiber (inCutEdges D S) f m).card =
              (cutAbsFiber (cutEdges G S) f m).card := by
          intro m
          have hun : cutAbsFiber (outCutEdges D S) f m ∪ cutAbsFiber (inCutEdges D S) f m =
              cutAbsFiber (cutEdges D S) f m := by
            dsimp [cutAbsFiber, cutEdges]; exact (Finset.filter_union _ _ _).symm
          have hdisj : Disjoint (cutAbsFiber (outCutEdges D S) f m) (cutAbsFiber (inCutEdges D S) f m) :=
            hdisjD.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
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
        rw [abs_le] at hz1 hz2 hz3 ht1 ht2 ht3
        set mZ := min (cutEdges G S ∩ zeroEdges f).card
          (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
        set m₂ := min (cutAbsFiber (cutEdges G S) f 2).card
          (min (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card)
        have hmZ_diff :
            ((outCutEdges D S ∩ zeroEdges f).card : ℤ) -
              ((inCutEdges D S ∩ zeroEdges f).card : ℤ) ≤ (mZ : ℕ) := by
          have h1 := Nat.min_le_left (cutEdges G S ∩ zeroEdges f).card
            (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
          have h2 := Nat.min_le_left (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
          have h3 := Nat.min_le_right (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
          omega
        have hm2_diff :
            -((m₂ : ℕ) : ℤ) ≤
              2 * (((cutTwoFlip (outCutEdges D S) f tFlip).card : ℤ) -
                    ((cutTwoFlip (inCutEdges D S) f tFlip).card : ℤ)) -
                (((cutAbsFiber (outCutEdges D S) f 2).card : ℤ) -
                 ((cutAbsFiber (inCutEdges D S) f 2).card : ℤ)) := by
          have h1 := Nat.min_le_left (cutAbsFiber (cutEdges G S) f 2).card
            (min (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card)
          have h2 := Nat.min_le_left (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card
          have h3 := Nat.min_le_right (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card
          omega
        have hdS := hdom S
        dsimp only at hdS hcons
        omega) with ⟨h, hh_circ, hh_nz, _, _⟩
  refine ⟨fun e => f e + 2 * h e, ?_, hh_nz⟩
  intro v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hf.1 v, hh_circ v]

private lemma card_cutEdges_fourFlow_partition
    {E : Type} [Fintype E] [DecidableEq E] (C : Finset E) {f : E → ℤ}
    (hbnd : ∀ e : E, |f e| < 4) :
    C.card =
      (C ∩ zeroEdges f).card +
      (cutAbsFiber C f 1).card +
      (cutAbsFiber C f 2).card +
      (cutAbsFiber C f 3).card := by
  have h1 : C.card = ∑ e ∈ C, 1 := by simp
  have hcard0 : (C ∩ zeroEdges f).card = ∑ e ∈ C, (if |f e| = 0 then 1 else 0) := by
    have heq : C ∩ zeroEdges f = C.filter (fun e => |f e| = 0) := by
      ext e
      rw [Finset.mem_inter, Finset.mem_filter, zeroEdges, Finset.mem_filter]
      simp
    rw [heq, Finset.card_filter]
  have hcardm : ∀ m : ℤ, (cutAbsFiber C f m).card = ∑ e ∈ C, (if |f e| = m then 1 else 0) :=
    fun m => Finset.card_filter _ _
  rw [h1, hcard0, hcardm 1, hcardm 2, hcardm 3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hlt := hbnd e
  have hnn := abs_nonneg (f e)
  have hcases : |f e| = 0 ∨ |f e| = 1 ∨ |f e| = 2 ∨ |f e| = 3 := by omega
  rcases hcases with h0 | h1' | h2 | h3
  · simp [h0]
  · simp [h1']
  · simp [h2]
  · simp [h3]

/-- **Eulerian `|f| = 2` Subgraph Cut-Bound `5`-Flow Corollary**:
if `f` is an integer `4`-flow on a loopless multigraph `G` with `oddTwoVerts G f = ∅` (every
vertex has even degree in `{e | |f e| = 2}`), and every cut `S ⊆ V` satisfies
`3 * m_Z(S) ≤ |∂_G(S)| + 2 * c₁(S) + 2 * c₃(S)` (in particular `3 * m_Z(S) ≤ |∂_G(S)|`),
then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianTwo_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (heul2 : oddTwoVerts G f = ∅)
    (hcut : ∀ S : Finset V,
      let z := (cutEdges G S ∩ zeroEdges f).card
      let c₁ := (cutAbsFiber (cutEdges G S) f 1).card
      let c₃ := (cutAbsFiber (cutEdges G S) f 3).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      3 * mZ ≤ (cutEdges G S).card + 2 * c₁ + 2 * c₃) :
    HasNowhereZeroIntFlow G 5 := by
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_balancedTwo_oddZero_dominance hloop hf
  intro S
  dsimp only
  have hm2 : min (cutAbsFiber (cutEdges G S) f 2).card
      (min (S ∩ oddTwoVerts G f).card ((Finset.univ \ S) ∩ oddTwoVerts G f).card) = 0 := by
    rw [heul2, Finset.inter_empty, Finset.card_empty, Nat.zero_min, Nat.min_zero]
  have hpart := card_cutEdges_fourFlow_partition (cutEdges G S) hf.2
  have hcS := hcut S
  dsimp only at hcS
  omega

/-- **`{0, ±1, ±3}`-Circulation `3/5` Cut-Bound `5`-Flow Corollary**:
if `f` is an integer `4`-flow on a loopless multigraph `G` with no `|f e| = 2` edges
(`∀ e, |f e| ≠ 2`), and every cut `S ⊆ V` satisfies
`3 * m_Z(S) + 2 * z(S) ≤ 3 * |∂_G(S)|` (in particular `5 * z(S) ≤ 3 * |∂_G(S)|`, allowing up to
`60%` zero edges in every cut), then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`. -/
theorem hasNowhereZeroIntFlow_five_of_oddAbsFourFlow_cut_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hno2 : ∀ e : E, |f e| ≠ 2)
    (hcut : ∀ S : Finset V,
      let z := (cutEdges G S ∩ zeroEdges f).card
      let mZ := min z (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
      3 * mZ + 2 * z ≤ 3 * (cutEdges G S).card) :
    HasNowhereZeroIntFlow G 5 := by
  have heul2 : oddTwoVerts G f = ∅ := by
    have hemp2 : twoEdges f = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      exact hno2 e (Finset.mem_filter.mp he).2
    rw [oddTwoVerts, hemp2, oddSubgraphVerts, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hodd : Odd (incidentEdges G v ∩ ∅).card := (Finset.mem_filter.mp hv).2
    rw [Finset.inter_empty, Finset.card_empty] at hodd
    rcases hodd with ⟨m, hm⟩; omega
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianTwo_cut_bound hloop hf heul2
  intro S
  dsimp only
  have hc2_zero : (cutAbsFiber (cutEdges G S) f 2).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact hno2 e (Finset.mem_filter.mp he).2
  have hpart := card_cutEdges_fourFlow_partition (cutEdges G S) hf.2
  have hcS := hcut S
  dsimp only at hcS
  omega

end TruthMines.TutteFiveFlowConjecture
