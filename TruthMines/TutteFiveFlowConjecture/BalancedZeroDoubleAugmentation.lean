import TruthMines.TutteFiveFlowConjecture.DoubleAugmentationFiveFlow
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow

/-!
# Eulerian-Balanced Zero-Subgraph Orientations and Odd-Zero Cut-Dominance `5`-Flow Theorems

Constructs an optimal Eulerian / near-Eulerian orientation `zFlip : E → Bool` on any edge subset
`Z ⊆ E` of any finite loopless oriented multigraph `G` by pairing odd-`Z`-degree vertices within
each `Z`-connected component along edge-disjoint trails (`Trail`) and lifting the remaining
even-degree `(ℤ/2ℤ)`-circulation via `lift_zmod2_circulation_to_sign`.

Combining this balanced zero-subgraph orientation with `exists_doubleAugmentation_fiveFlow_iff_cut_margin`
(`DoubleAugmentationFiveFlow.lean`) yields three general `5`-flow theorems valid for arbitrary
`4`-flow resistance `r_f(G) ≥ 0`:

1. `exists_balanced_zeroFlip`: for any loopless `G` and `f : E → ℤ`, there exists `zFlip : E → Bool`
   such that on `D = flipOrientation G (fourFlowFlip f zFlip)`, every cut `S ⊆ V` satisfies
   `|(z⁺(S) : ℤ) - (z⁻(S) : ℤ)| ≤ min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|))`,
   where `O_Z = oddZeroVerts G f` is the set of vertices incident to an odd number of zero edges.
2. `hasNowhereZeroIntFlow_five_of_intFourFlow_oddZero_dominance`: if every cut `S ⊆ V` satisfies
   `3 * min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|)) ≤ |∂(S) ∩ Z(f)| + 2 * c₁(S)`,
   then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h` (strictly generalizing
   `hasNowhereZeroIntFlow_five_of_intFourFlow_unit_dominance` on loopless multigraphs).
3. `hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianZero`: every integer `4`-flow `f` on a
   loopless multigraph `G` whose zero subgraph `zeroEdges f` is Eulerian (`oddZeroVerts G f = ∅`,
   regardless of the cardinality `(zeroEdges f).card`; note that `MinimalZeroForest.lean` shows
   such a graph in fact already admits a nowhere-zero `4`-flow `f + ψ` and hence `r_f(G) = 0`)
   extends directly via `F = f + 2 * h` to a nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Vertices of `G` incident to an odd number of edges in `Z ⊆ E`. -/
def oddSubgraphVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (Z : Finset E) : Finset V :=
  Finset.univ.filter (fun v => Odd (incidentEdges G v ∩ Z).card)

/-- Vertices of `G` incident to an odd number of zero edges of `f : E → ℤ`. -/
def oddZeroVerts {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f : E → ℤ) : Finset V :=
  oddSubgraphVerts G (zeroEdges f)

private lemma zmod2_zero_or_one_bal : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma odd_iff_natCast_zmod2_eq_one_bal (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · constructor
    · intro h; omega
    · intro h
      have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr ⟨n / 2, by omega⟩
      rw [hz] at h; exact absurd h zero_ne_one
  · constructor
    · intro _
      rcases zmod2_zero_or_one_bal (n : ZMod 2) with hz | ho
      · exfalso
        rcases (ZMod.natCast_eq_zero_iff n 2).mp hz with ⟨k, hk⟩
        omega
      · exact ho
    · intro _; exact h1

private lemma zmod2_deg_eq_netFlow_ind
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (Z : Finset E) (v : V) :
    let g : E → ZMod 2 := fun e => if e ∈ Z then 1 else 0
    ((incidentEdges G v ∩ Z).card : ZMod 2) =
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e) := by
  intro g
  have hsub_add : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [hsub_add]
  have hdisj :
      Disjoint (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hloop e (h2.2.trans h1.2.symm)
  have hunion :
      Finset.univ.filter (fun e : E => G.dst e = v) ∪
      Finset.univ.filter (fun e : E => G.src e = v) = incidentEdges G v := by
    ext e; simp [incidentEdges]
  rw [← Finset.sum_union hdisj, hunion]
  dsimp [g]
  rw [← Finset.sum_filter]
  have hfilt : (incidentEdges G v).filter (fun e => e ∈ Z) = incidentEdges G v ∩ Z := by
    ext e; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma trail_mod2_eq_ite_bal {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {A : Finset E} {u v : V} (T : Trail G A u v) (e : E) :
    ((T.flow e : ℤ) : ZMod 2) = if e ∈ T.edgeSet then 1 else 0 := by
  have habs := T.flow_abs_le_one e
  rw [abs_le] at habs
  by_cases hm : e ∈ T.edgeSet
  · have hnz := (T.flow_ne_zero_iff_mem_edgeSet e).mpr hm
    have h1 : T.flow e = 1 ∨ T.flow e = -1 := by omega
    rcases h1 with h | h <;> simp [hm, h]
  · have hz : T.flow e = 0 := by
      by_contra hnz
      exact hm ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
    simp [hm, hz]

private lemma zmod2_deg_trail_edgeSet
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {A : Finset E} {u w : V} (huw : u ≠ w) (T : Trail G A u w) (v : V) :
    ((incidentEdges G v ∩ T.edgeSet).card : ZMod 2) = if v = u ∨ v = w then 1 else 0 := by
  have hnet := congrArg (fun n : ℤ => (n : ZMod 2)) (T.netFlow_eq v)
  simp only [Int.cast_sub, Int.cast_sum, trail_mod2_eq_ite_bal T] at hnet
  rw [← zmod2_deg_eq_netFlow_ind hloop T.edgeSet v] at hnet
  rw [hnet]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  by_cases hvu : v = u
  · subst hvu; simp [huw.symm]
  · by_cases hvw : v = w
    · subst hvw; simp [huw, hvu]
    · simp [Ne.symm hvu, Ne.symm hvw, hvu, hvw]

/-- **Balanced `{-1, 0, +1}` Unit-Flow Decomposition on Any Edge Subset `Z ⊆ E`**:
every edge subset `Z ⊆ E` of a finite loopless oriented multigraph `G` admits an integer unit flow
`ψ : E → ℤ` vanishing outside `Z` with `|ψ e| = 1` on `Z` whose vertex net inflow has magnitude `1`
on `oddSubgraphVerts G Z` and `0` everywhere else. -/
theorem exists_balanced_unit_flow_on_subset
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (Z : Finset E) :
    ∃ ψ : E → ℤ,
      (∀ e : E, e ∉ Z → ψ e = 0) ∧
      (∀ e ∈ Z, |ψ e| = 1) ∧
      (∀ v : V,
        |(∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
         (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e)| =
        if v ∈ oddSubgraphVerts G Z then 1 else 0) := by
  induction hn : Z.card using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    by_cases hodd_empty : oddSubgraphVerts G Z = ∅
    · let g : E → ZMod 2 := fun e => if e ∈ Z then 1 else 0
      have hg_circ : IsCirculation G g := by
        intro v
        have hnot_odd : ¬ Odd (incidentEdges G v ∩ Z).card := by
          intro ho
          have hm : v ∈ oddSubgraphVerts G Z := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ho⟩
          rw [hodd_empty] at hm
          exact Finset.notMem_empty v hm
        have hz0 : ((incidentEdges G v ∩ Z).card : ZMod 2) = 0 := by
          rcases zmod2_zero_or_one_bal ((incidentEdges G v ∩ Z).card : ZMod 2) with h0 | h1
          · exact h0
          · exact False.elim (hnot_odd ((odd_iff_natCast_zmod2_eq_one_bal _).mpr h1))
        have hdeg := zmod2_deg_eq_netFlow_ind hloop Z v
        dsimp only at hdeg
        rw [hz0] at hdeg
        exact sub_eq_zero.mp hdeg.symm
      rcases lift_zmod2_circulation_to_sign hg_circ with ⟨ψ, hψ_circ, hψ_le1, hψ_mod, hψ_zero⟩
      refine ⟨ψ, fun e he => hψ_zero e (by simp [g, he]), fun e he => ?_, fun v => ?_⟩
      · have hm1 : (ψ e : ZMod 2) = 1 := by simpa [g, he] using hψ_mod e
        have hnz : ψ e ≠ 0 := by
          intro hz; rw [hz] at hm1; exact zero_ne_one hm1
        have hle := hψ_le1 e
        rw [abs_le] at hle
        have hpm : ψ e = 1 ∨ ψ e = -1 := by omega
        rcases hpm with h | h <;> simp [h]
      · have hv_not : v ∉ oddSubgraphVerts G Z := by rw [hodd_empty]; exact Finset.notMem_empty v
        simp [hψ_circ v, hv_not]
    · rcases Finset.nonempty_iff_ne_empty.mpr hodd_empty with ⟨u, hu_odd⟩
      have hu_deg1 : ((incidentEdges G u ∩ Z).card : ZMod 2) = 1 :=
        (odd_iff_natCast_zmod2_eq_one_bal _).mp (Finset.mem_filter.mp hu_odd).2
      let R := compOf G Z u
      have hu_R : u ∈ R := mem_compOf_self G Z u
      -- Handshaking mod `2` on `R = compOf G Z u` finds a distinct odd partner `w ∈ R`!
      have hsum_R_zero : ∑ v ∈ R, ((incidentEdges G v ∩ Z).card : ZMod 2) = 0 := by
        let g : E → ZMod 2 := fun e => if e ∈ Z then 1 else 0
        have hrew : ∀ v ∈ R, ((incidentEdges G v ∩ Z).card : ZMod 2) =
            (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
            (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e) :=
          fun v _ => zmod2_deg_eq_netFlow_ind hloop Z v
        rw [Finset.sum_congr rfl hrew, sum_vertex_netFlow_eq_cut_diff G R g]
        have hin0 : ∑ e ∈ inCutEdges G R, g e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rw [inCutEdges, Finset.mem_filter] at he
          by_cases heZ : e ∈ Z
          · exfalso
            apply he.2.1
            rw [mem_compOf_iff]
            exact ((mem_compOf_iff G Z u (G.dst e)).mp he.2.2).tail ⟨e, heZ, Or.inr ⟨rfl, rfl⟩⟩
          · simp [g, heZ]
        have hout0 : ∑ e ∈ outCutEdges G R, g e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          rw [outCutEdges, Finset.mem_filter] at he
          by_cases heZ : e ∈ Z
          · exfalso
            apply he.2.2
            rw [mem_compOf_iff]
            exact ((mem_compOf_iff G Z u (G.src e)).mp he.2.1).tail ⟨e, heZ, Or.inl ⟨rfl, rfl⟩⟩
          · simp [g, heZ]
        rw [hin0, hout0, sub_self]
      have hex_partner : ∃ w ∈ R, w ≠ u ∧ w ∈ oddSubgraphVerts G Z := by
        by_contra hnone
        push Not at hnone
        have hsingle : ∑ v ∈ R, ((incidentEdges G v ∩ Z).card : ZMod 2) =
            ((incidentEdges G u ∩ Z).card : ZMod 2) := by
          refine Finset.sum_eq_single u (fun v hvR hvu => ?_) (fun hnu => False.elim (hnu hu_R))
          have hnot_odd : v ∉ oddSubgraphVerts G Z := hnone v hvR hvu
          rcases zmod2_zero_or_one_bal ((incidentEdges G v ∩ Z).card : ZMod 2) with h0 | h1
          · exact h0
          · exfalso
            exact hnot_odd (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
              (odd_iff_natCast_zmod2_eq_one_bal _).mpr h1⟩)
        rw [hsingle, hu_deg1] at hsum_R_zero
        exact one_ne_zero hsum_R_zero
      rcases hex_partner with ⟨w, hw_R, hwu_ne, hw_odd⟩
      have huw_ne : u ≠ w := hwu_ne.symm
      rcases nonempty_trail_of_reflTransGen G Z ((mem_compOf_iff G Z u w).mp hw_R) with ⟨T⟩
      have hT_sub : T.edgeSet ⊆ Z := T.edgeSet_subset
      have hT_nonempty : T.edgeSet.Nonempty := by
        cases T with
        | nil _ _ => exact False.elim (huw_ne rfl)
        | consFwd e _ _ _ _ => exact ⟨e, by simp [Trail.edgeSet]⟩
        | consBwd e _ _ _ _ => exact ⟨e, by simp [Trail.edgeSet]⟩
      let Z' : Finset E := Z \ T.edgeSet
      have hZ'_lt : Z'.card < n := by
        dsimp only [Z']
        rw [← hn]
        rcases hT_nonempty with ⟨e₀, he₀T⟩
        have hpart := Finset.card_sdiff_add_card_eq_card hT_sub
        have hpos : 0 < T.edgeSet.card := Finset.card_pos.mpr ⟨e₀, he₀T⟩
        omega
      have hodd_Z' : ∀ v : V,
          v ∈ oddSubgraphVerts G Z' ↔ (v ∈ oddSubgraphVerts G Z ∧ v ≠ u ∧ v ≠ w) := by
        intro v
        have hpart_inc :
            (incidentEdges G v ∩ Z).card =
              (incidentEdges G v ∩ Z').card + (incidentEdges G v ∩ T.edgeSet).card := by
          have hun : (incidentEdges G v ∩ Z') ∪ (incidentEdges G v ∩ T.edgeSet) =
              incidentEdges G v ∩ Z := by
            ext e
            simp only [Z', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            constructor
            · rintro (⟨hi, heZ, _⟩ | ⟨hi, heT⟩)
              · exact ⟨hi, heZ⟩
              · exact ⟨hi, hT_sub heT⟩
            · rintro ⟨hi, heZ⟩
              by_cases heT : e ∈ T.edgeSet
              · exact Or.inr ⟨hi, heT⟩
              · exact Or.inl ⟨hi, heZ, heT⟩
          have hdisj : Disjoint (incidentEdges G v ∩ Z') (incidentEdges G v ∩ T.edgeSet) := by
            rw [Finset.disjoint_left]
            intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
          rw [← hun, Finset.card_union_of_disjoint hdisj]
        simp only [oddSubgraphVerts, Finset.mem_filter, Finset.mem_univ, true_and,
          odd_iff_natCast_zmod2_eq_one_bal]
        have hcast : ((incidentEdges G v ∩ Z).card : ZMod 2) =
            ((incidentEdges G v ∩ Z').card : ZMod 2) +
            ((incidentEdges G v ∩ T.edgeSet).card : ZMod 2) := by
          rw [hpart_inc, Nat.cast_add]
        rw [zmod2_deg_trail_edgeSet hloop huw_ne T v] at hcast
        have hw_deg1 : ((incidentEdges G w ∩ Z).card : ZMod 2) = 1 :=
          (odd_iff_natCast_zmod2_eq_one_bal _).mp (Finset.mem_filter.mp hw_odd).2
        by_cases hvu : v = u
        · subst hvu
          simp only [true_or, ↓reduceIte, hu_deg1, ne_eq, not_true_eq_false, false_and,
            and_false, iff_false] at hcast ⊢
          intro h1; rw [h1] at hcast; exact one_ne_zero hcast
        · by_cases hvw : v = w
          · subst hvw
            simp only [or_true, ↓reduceIte, hw_deg1, ne_eq, not_true_eq_false, and_false,
              iff_false] at hcast ⊢
            intro h1; rw [h1] at hcast; exact one_ne_zero hcast
          · have hnor : ¬ (v = u ∨ v = w) := by tauto
            simp only [hnor, ↓reduceIte, add_zero] at hcast
            rw [hcast]
            simp [hvu, hvw]
      rcases ih Z'.card hZ'_lt Z' rfl with ⟨ψ', hψ'_out, hψ'_one, hψ'_net⟩
      refine ⟨fun e => ψ' e + T.flow e, fun e he => ?_, fun e heZ => ?_, fun v => ?_⟩
      · have heZ' : e ∉ Z' := fun hm => he (Finset.mem_sdiff.mp hm).1
        have heT : e ∉ T.edgeSet := fun hm => he (hT_sub hm)
        have hTf0 : T.flow e = 0 := by
          by_contra hnz; exact heT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
        simp [hψ'_out e heZ', hTf0]
      · dsimp only
        by_cases heT : e ∈ T.edgeSet
        · have heZ' : e ∉ Z' := fun hm => (Finset.mem_sdiff.mp hm).2 heT
          rw [hψ'_out e heZ', zero_add]
          have hnz := (T.flow_ne_zero_iff_mem_edgeSet e).mpr heT
          have hle := T.flow_abs_le_one e
          rw [abs_le] at hle
          have hpm : T.flow e = 1 ∨ T.flow e = -1 := by omega
          rcases hpm with h | h <;> simp [h]
        · have heZ' : e ∈ Z' := Finset.mem_sdiff.mpr ⟨heZ, heT⟩
          have hTf0 : T.flow e = 0 := by
            by_contra hnz; exact heT ((T.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
          rw [hTf0, add_zero]
          exact hψ'_one e heZ'
      · have hsum_split :
            (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (ψ' e + T.flow e)) -
            (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (ψ' e + T.flow e)) =
            ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ' e) -
             (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ' e)) +
            ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), T.flow e) -
             (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), T.flow e)) := by
          simp only [Finset.sum_add_distrib]; ring
        rw [hsum_split, T.netFlow_eq v]
        have hnet' := hψ'_net v
        by_cases hvu : v = u
        · subst hvu
          have hu_notZ' : v ∉ oddSubgraphVerts G Z' := by rw [hodd_Z']; simp
          simp only [hu_notZ', ↓reduceIte, abs_eq_zero] at hnet'
          rw [hnet', zero_add]
          simp [huw_ne.symm, hu_odd]
        · by_cases hvw : v = w
          · subst hvw
            have hw_notZ' : v ∉ oddSubgraphVerts G Z' := by rw [hodd_Z']; simp
            simp only [hw_notZ', ↓reduceIte, abs_eq_zero] at hnet'
            rw [hnet', zero_add]
            simp [huw_ne, hw_odd]
          · simp only [Ne.symm hvw, Ne.symm hvu, ↓reduceIte, sub_self, add_zero]
            rw [hnet']
            by_cases hvZ : v ∈ oddSubgraphVerts G Z
            · have hvZ' : v ∈ oddSubgraphVerts G Z' := (hodd_Z' v).mpr ⟨hvZ, hvu, hvw⟩
              simp [hvZ, hvZ']
            · have hvZ' : v ∉ oddSubgraphVerts G Z' := fun hm => hvZ ((hodd_Z' v).mp hm).1
              simp [hvZ, hvZ']

/-- **Optimal Eulerian / Near-Eulerian Zero-Subgraph Orientation (`exists_balanced_zeroFlip`)**:
for any loopless multigraph `G` and `f : E → ℤ`, there exists `zFlip : E → Bool` such that on
`D = flipOrientation G (fourFlowFlip f zFlip)`, every cut `S ⊆ V` satisfies
`|(z⁺(S) : ℤ) - (z⁻(S) : ℤ)| ≤ min (|∂(S) ∩ Z(f)|, min (|S ∩ oddZeroVerts G f|, |(V \ S) ∩ oddZeroVerts G f|))`. -/
theorem exists_balanced_zeroFlip
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (f : E → ℤ) :
    ∃ zFlip : E → Bool, ∀ S : Finset V,
      let D := flipOrientation G (fourFlowFlip f zFlip)
      let zPlus : ℤ := ((outCutEdges D S ∩ zeroEdges f).card : ℤ)
      let zMinus : ℤ := ((inCutEdges D S ∩ zeroEdges f).card : ℤ)
      |zPlus - zMinus| ≤ ((cutEdges G S ∩ zeroEdges f).card : ℤ) ∧
      |zPlus - zMinus| ≤ ((S ∩ oddZeroVerts G f).card : ℤ) ∧
      |zPlus - zMinus| ≤ (((Finset.univ \ S) ∩ oddZeroVerts G f).card : ℤ) := by
  let Z := zeroEdges f
  rcases exists_balanced_unit_flow_on_subset hloop Z with ⟨ψ, hψ_out, hψ_one, hψ_net⟩
  let zFlip : E → Bool := fun e => decide (ψ e < 0)
  refine ⟨zFlip, fun S => ?_⟩
  set D := flipOrientation G (fourFlowFlip f zFlip)
  have hcut_diff_eq : ∀ A : Finset V,
      ((inCutEdges D A ∩ Z).card : ℤ) - ((outCutEdges D A ∩ Z).card : ℤ) =
      (∑ e ∈ inCutEdges G A, ψ e) - (∑ e ∈ outCutEdges G A, ψ e) := by
    intro A
    have hcard_sum : ∀ C : Finset E,
        ((C ∩ Z).card : ℤ) = ∑ e : E, (if e ∈ C ∧ e ∈ Z then (1 : ℤ) else 0) := by
      intro C
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun e : E => e ∈ C ∧ e ∈ Z) = C ∩ Z := by ext e; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcut_sum : ∀ C : Finset E,
        ∑ e ∈ C, ψ e = ∑ e : E, (if e ∈ C then ψ e else 0) := by
      intro C
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun e : E => e ∈ C) = C := by ext e; simp
      rw [hf]
    rw [hcard_sum (inCutEdges D A), hcard_sum (outCutEdges D A), ← Finset.sum_sub_distrib,
      hcut_sum (inCutEdges G A), hcut_sum (outCutEdges G A), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heZ : e ∈ Z
    · have h1 := hψ_one e heZ
      have hpm : ψ e = 1 ∨ ψ e = -1 := by
        rcases eq_or_eq_neg_of_abs_eq h1 with h | h
        · exact Or.inl h
        · exact Or.inr h
      have hff : fourFlowFlip f zFlip e = zFlip e := by simp [fourFlowFlip, Z, heZ]
      rcases hpm with hp | hm
      · have hzf : zFlip e = false := by simp [zFlip, hp]
        by_cases hs : G.src e ∈ A <;> by_cases hd : G.dst e ∈ A <;>
          simp [inCutEdges, outCutEdges, D, flipOrientation, hff, hzf, heZ, hs, hd, hp]
      · have hzf : zFlip e = true := by simp [zFlip, hm]
        by_cases hs : G.src e ∈ A <;> by_cases hd : G.dst e ∈ A <;>
          simp [inCutEdges, outCutEdges, D, flipOrientation, hff, hzf, heZ, hs, hd, hm]
    · simp [heZ, hψ_out e heZ]
  have habs_bound : ∀ A : Finset V,
      |((outCutEdges D A ∩ Z).card : ℤ) - ((inCutEdges D A ∩ Z).card : ℤ)| ≤
        ((A ∩ oddZeroVerts G f).card : ℤ) := by
    intro A
    have hneg :
        |((outCutEdges D A ∩ Z).card : ℤ) - ((inCutEdges D A ∩ Z).card : ℤ)| =
        |((inCutEdges D A ∩ Z).card : ℤ) - ((outCutEdges D A ∩ Z).card : ℤ)| :=
      abs_sub_comm _ _
    rw [hneg, hcut_diff_eq A, ← sum_vertex_netFlow_eq_cut_diff G A ψ]
    have htri := Finset.abs_sum_le_sum_abs
      (fun v => (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
                (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e)) A
    refine htri.trans ?_
    have hsum_ind :
        (∑ x ∈ A,
          |(∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), ψ e) -
           (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), ψ e)|) =
        ((A ∩ oddZeroVerts G f).card : ℤ) := by
      simp_rw [hψ_net]
      rw [← Finset.sum_filter]
      have hf : A.filter (fun x => x ∈ oddSubgraphVerts G Z) = A ∩ oddZeroVerts G f := by
        ext x; simp [oddZeroVerts, Z]
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_of_eq hsum_ind
  -- Part 1: `|z⁺ - z⁻| ≤ z⁺ + z⁻ = |∂_G(S) ∩ Z|`
  have hpart_Z :
      (outCutEdges D S ∩ Z).card + (inCutEdges D S ∩ Z).card = (cutEdges G S ∩ Z).card := by
    have hcutD : cutEdges D S = cutEdges G S := by
      ext e
      simp only [mem_cutEdges_iff, CrossesCut, D, flipOrientation]
      cases fourFlowFlip f zFlip e <;> simp [and_comm, or_comm]
    have hun : (outCutEdges D S ∩ Z) ∪ (inCutEdges D S ∩ Z) = cutEdges D S ∩ Z := by
      ext e; simp only [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
    have hdisj : Disjoint (outCutEdges D S ∩ Z) (inCutEdges D S ∩ Z) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have ho := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have hi := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      exact hi.1 ho.1
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hle_Z :
      |((outCutEdges D S ∩ Z).card : ℤ) - ((inCutEdges D S ∩ Z).card : ℤ)| ≤
        ((cutEdges G S ∩ Z).card : ℤ) := by
    rw [abs_le]
    omega
  -- Part 3: complement symmetry `outCutEdges D (univ \ S) = inCutEdges D S`
  have hout_compl : outCutEdges D (Finset.univ \ S) = inCutEdges D S := by
    ext e; simp [outCutEdges, inCutEdges]
  have hin_compl : inCutEdges D (Finset.univ \ S) = outCutEdges D S := by
    ext e; simp [outCutEdges, inCutEdges]
  have hle_Sc :
      |((outCutEdges D S ∩ Z).card : ℤ) - ((inCutEdges D S ∩ Z).card : ℤ)| ≤
        (((Finset.univ \ S) ∩ oddZeroVerts G f).card : ℤ) := by
    have h := habs_bound (Finset.univ \ S)
    rw [hout_compl, hin_compl, abs_sub_comm] at h
    exact h
  exact ⟨hle_Z, habs_bound S, hle_Sc⟩

/-- **Odd-Zero Cut-Dominance `5`-Flow Theorem (`hasNowhereZeroIntFlow_five_of_intFourFlow_oddZero_dominance`)**:
for any integer `4`-flow `f` on a finite loopless oriented multigraph `G` (of arbitrary flow
resistance `r_f(G)`), let `O_Z = oddZeroVerts G f`. If every vertex cut `S ⊆ V` satisfies
`3 * min (|∂(S) ∩ Z(f)|, min (|S ∩ O_Z|, |(V \ S) ∩ O_Z|)) ≤ |∂(S) ∩ Z(f)| + 2 * |{e ∈ ∂(S) | |f e| = 1}|`,
then `G` admits a nowhere-zero integer `5`-flow `F = f + 2 * h`.

This strictly strengthens `hasNowhereZeroIntFlow_five_of_intFourFlow_unit_dominance` on loopless
multigraphs: whenever `|∂(S) ∩ Z(f)| ≤ c₁(S)`, the left-hand side is at most `3 * |∂(S) ∩ Z(f)| ≤ |∂(S) ∩ Z(f)| + 2 * c₁(S)`, while cuts crossing cycles or long paths of zero edges need far fewer
(often zero) unit-flow edges. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_oddZero_dominance
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (hdom : ∀ S : Finset V,
      3 * min (cutEdges G S ∩ zeroEdges f).card
            (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) ≤
        (cutEdges G S ∩ zeroEdges f).card + 2 * (cutAbsFiber (cutEdges G S) f 1).card) :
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
  have hc1_sum :
      (cutAbsFiber (outCutEdges D S) f 1).card + (cutAbsFiber (inCutEdges D S) f 1).card =
        (cutAbsFiber (cutEdges G S) f 1).card := by
    have hun : cutAbsFiber (outCutEdges D S) f 1 ∪ cutAbsFiber (inCutEdges D S) f 1 =
        cutAbsFiber (cutEdges D S) f 1 := by
      ext e; simp only [cutAbsFiber, cutEdges, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (cutAbsFiber (outCutEdges D S) f 1) (cutAbsFiber (inCutEdges D S) f 1) :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisjD)
    rw [← hcutD, ← hun, Finset.card_union_of_disjoint hdisj]
  have hdomS := hdom S
  rw [abs_le] at hleZ hleS hleSc
  have hmin_diff :
      ((outCutEdges D S ∩ zeroEdges f).card : ℤ) - ((inCutEdges D S ∩ zeroEdges f).card : ℤ) ≤
        (min (cutEdges G S ∩ zeroEdges f).card
          (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card) : ℕ) := by
    have hm1 := Nat.min_le_left (cutEdges G S ∩ zeroEdges f).card
      (min (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card)
    have hm2 := Nat.min_le_left (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    have hm3 := Nat.min_le_right (S ∩ oddZeroVerts G f).card ((Finset.univ \ S) ∩ oddZeroVerts G f).card
    omega
  omega

/-- **Eulerian-Zero-Subgraph `5`-Flow Corollary (`hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianZero`)**:
every integer `4`-flow `f` on a finite loopless oriented multigraph `G` whose zero subgraph
`zeroEdges f` has even degree at every vertex (`oddZeroVerts G f = ∅`, regardless of
`(zeroEdges f).card`; see `MinimalZeroForest.lean` for the sharper `4`-flow collapse `r_f(G) = 0`)
extends directly via `F = f + 2 * h` to a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_intFourFlow_eulerianZero
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {f : E → ℤ} (hf : IsIntFourFlow G f)
    (heuler : oddZeroVerts G f = ∅) :
    HasNowhereZeroIntFlow G 5 := by
  apply hasNowhereZeroIntFlow_five_of_intFourFlow_oddZero_dominance hloop hf
  intro S
  rw [heuler, Finset.inter_empty, Finset.card_empty]
  simp

end TruthMines.TutteFiveFlowConjecture
