import TruthMines.TutteFiveFlowConjecture.MinimalZeroForest
import TruthMines.TutteFiveFlowConjecture.OddnessFourFiveFlow

/-!
# Cubic `r_f(G) = 3` Zero-Set Dichotomy (`K_{1,3}` Hub-Claw vs. `3 K_2` Matching) and `5`-Flow Reductions

Classifies minimal-zero integer `4`-flows (`(zeroEdges f).card = 3`) and Klein-four circulations on
finite loopless cubic multigraphs `G` with `flowResistance G = 3`, combining cubic Kirchhoff parity
with `MinimalZeroForest.lean` (`oddSubgraphVerts_nonempty_of_subset_min_intFourFlow`):

1. `cubic_intFourFlow_zeroDeg_cases` & `oddZeroVerts_eq_edgeEndpoints_of_cubic`: at every vertex `v`
   of a loopless cubic graph `G` and every integer `4`-flow `f`, `|(incidentEdges G v) ∩ Z(f)| ∈ {0, 1, 3}`,
   so `oddZeroVerts G f = edgeEndpoints G (zeroEdges f)`.
2. `cubic_flowResistance_three_zeroEdges_dichotomy`: for every loopless cubic graph `G` with
   `flowResistance G = 3` and every `4`-flow `f` with `(zeroEdges f).card = 3`, **either**:
   - **Hub-Claw Case (`K_{1,3}`)**: `∃ h : V, zeroEdges f = incidentEdges G h` with `4` pairwise
     distinct endpoints (`(oddZeroVerts G f).card = 4`) and **`weakOddness G ≤ 4`**
     (`ω'(G) ≤ 4 < 6 = 2 * r_f(G)`, realized with unbounded `ω(G) → ∞` by `flowSnark b`), **or**
   - **Matching Case (`3 K_2`)**: `(∀ v : V, (incidentEdges G v ∩ zeroEdges f).card ≤ 1)` with `6`
     distinct endpoints (`(oddZeroVerts G f).card = 6`).
3. `oddness_le_four_of_matching_avoiding_color_kempeJoin` &
   `hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_threeMatching_kempeJoin`: in the `3 K_2`
   matching case, if a Klein-four circulation `φ` (`|zeroEdges φ| = 3`) has a nonzero color `c₃`
   absent from the `6` zero-endpoints and any two distinct zero-endpoints share a component of the
   complementary `(c₁, c₂)`-Kempe `2`-factor, then `oddness G ≤ 4`—and hence every cyclically
   `6`-edge-connected bridgeless cubic graph with such a flow admits a nowhere-zero integer `5`-flow.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- At every vertex `v` of a loopless cubic multigraph `G`, an integer circulation `f` cannot vanish
on exactly `2` of the `3` incident edges, so `(incidentEdges G v ∩ zeroEdges f).card ∈ {0, 1, 3}`. -/
lemma cubic_intFourFlow_zeroDeg_cases
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {f : E → ℤ} (hcirc : IsCirculation G f) (v : V) :
    (incidentEdges G v ∩ zeroEdges f).card = 0 ∨
    (incidentEdges G v ∩ zeroEdges f).card = 1 ∨
    (incidentEdges G v ∩ zeroEdges f).card = 3 := by
  rcases hcubic.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, hinc⟩
  have hinc' : incidentEdges G v = ({e₁, e₂, e₃} : Finset E) := hinc
  have h1 : e₁ ∉ ({e₂, e₃} : Finset E) := by simp [h12, h13]
  have h2 : e₂ ∉ ({e₃} : Finset E) := by simp [h23]
  -- Signed Kirchhoff sum over `{e₁, e₂, e₃}` at `v`
  let sgn (e : E) : ℤ := if G.dst e = v then 1 else -1
  have hsum_zero : sgn e₁ * f e₁ + sgn e₂ * f e₂ + sgn e₃ * f e₃ = 0 := by
    have hdisj :
        Disjoint (Finset.univ.filter (fun e : E => G.dst e = v))
          (Finset.univ.filter (fun e : E => G.src e = v)) := by
      rw [Finset.disjoint_left]
      intro e hd hs
      exact hcubic.1 e ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hd).2.symm)
    have hun :
        Finset.univ.filter (fun e : E => G.dst e = v) ∪
        Finset.univ.filter (fun e : E => G.src e = v) = incidentEdges G v := by
      ext e; simp [incidentEdges]
    have hnet : ∑ e ∈ incidentEdges G v, sgn e * f e = 0 := by
      rw [← hun, Finset.sum_union hdisj]
      have hd_eq : ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), sgn e * f e =
          ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), f e := by
        refine Finset.sum_congr rfl fun e he => ?_
        simp [sgn, (Finset.mem_filter.mp he).2]
      have hs_eq : ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), sgn e * f e =
          -(∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), f e) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        have hs := (Finset.mem_filter.mp he).2
        have hnd : G.dst e ≠ v := fun hd => hcubic.1 e (hs.trans hd.symm)
        simp [sgn, hnd]
      rw [hd_eq, hs_eq, hcirc v]
      ring
    rw [hinc', Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← add_assoc] at hnet
    exact hnet
  have hsgn_nz : ∀ e : E, sgn e = 1 ∨ sgn e = -1 := by
    intro e; dsimp [sgn]; split_ifs <;> simp
  have hle3 : (incidentEdges G v ∩ zeroEdges f).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      (card_incidentEdges_of_isLooplessCubic hcubic v).le
  have hnot2 : (incidentEdges G v ∩ zeroEdges f).card ≠ 2 := by
    intro hcard2
    have hfilt : incidentEdges G v ∩ zeroEdges f = ({e₁, e₂, e₃} : Finset E).filter (fun e => f e = 0) := by
      rw [hinc']; ext e; simp [zeroEdges]
    rw [hfilt, Finset.card_filter, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hcard2
    rcases hsgn_nz e₁ with hs1 | hs1 <;>
    rcases hsgn_nz e₂ with hs2 | hs2 <;>
    rcases hsgn_nz e₃ with hs3 | hs3 <;>
    (by_cases hz1 : f e₁ = 0 <;> by_cases hz2 : f e₂ = 0 <;> by_cases hz3 : f e₃ = 0 <;>
      simp [hz1, hz2, hz3] at hcard2 <;>
      rw [hs1, hs2, hs3] at hsum_zero <;> omega)
  omega

/-- On any loopless cubic multigraph `G` and any integer circulation `f`, every vertex incident to
`zeroEdges f` has odd zero-degree (`1` or `3`), so `oddZeroVerts G f = edgeEndpoints G (zeroEdges f)`. -/
theorem oddZeroVerts_eq_edgeEndpoints_of_cubic
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {f : E → ℤ} (hcirc : IsCirculation G f) :
    oddZeroVerts G f = edgeEndpoints G (zeroEdges f) := by
  ext v
  rw [mem_edgeEndpoints_iff]
  simp only [oddZeroVerts, oddSubgraphVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases cubic_intFourFlow_zeroDeg_cases hcubic hcirc v with h0 | h1 | h3
  · rw [h0, ← Finset.card_pos, h0]
    exact ⟨fun ⟨k, hk⟩ => by omega, fun h => by omega⟩
  · rw [h1, ← Finset.card_pos, h1]
    exact ⟨fun _ => by omega, fun _ => ⟨0, by omega⟩⟩
  · rw [h3, ← Finset.card_pos, h3]
    exact ⟨fun _ => by omega, fun _ => ⟨1, by omega⟩⟩

private lemma sum_incident_inter_eq_two_mul_card
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) (Z : Finset E) :
    ∑ v : V, (incidentEdges G v ∩ Z).card = 2 * Z.card := by
  have hrew : ∀ v : V,
      (incidentEdges G v ∩ Z).card =
      ∑ e ∈ Z, (if G.dst e = v ∨ G.src e = v then 1 else 0) := by
    intro v
    have hf : incidentEdges G v ∩ Z = Z.filter (fun e => G.dst e = v ∨ G.src e = v) := by
      ext e; simp [incidentEdges, and_comm]
    rw [hf, Finset.card_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hedge : ∀ e ∈ Z, (∑ v : V, (if G.dst e = v ∨ G.src e = v then 1 else 0)) = 2 := by
    intro e _
    rw [← Finset.card_filter]
    have hpair :
        Finset.univ.filter (fun v : V => G.dst e = v ∨ G.src e = v) = {G.dst e, G.src e} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [hpair, Finset.card_pair (hloop e).symm]
  rw [Finset.sum_congr rfl hedge, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Cubic `flowResistance G = 3` Minimal Zero-Set Dichotomy (`K_{1,3}` Hub-Claw vs. `3 K_2` Matching)**:
for every finite loopless cubic multigraph `G` with `flowResistance G = 3` and every minimal-zero
integer `4`-flow `f` (`(zeroEdges f).card = 3`), **either**:
1. **Hub-Claw (`K_{1,3}`)**: `∃ h : V, zeroEdges f = incidentEdges G h` with `4` distinct endpoints
   (`(edgeEndpoints G (zeroEdges f)).card = 4`, `(oddZeroVerts G f).card = 4`) and
   **`weakOddness G ≤ 4`** (`ω'(G) ≤ 4 < 6 = 2 * flowResistance G`), **or**
2. **Matching (`3 K_2`)**: `(∀ v : V, (incidentEdges G v ∩ zeroEdges f).card ≤ 1)` with `6` distinct
   endpoints (`(edgeEndpoints G (zeroEdges f)).card = 6`, `(oddZeroVerts G f).card = 6`). -/
theorem cubic_flowResistance_three_zeroEdges_dichotomy
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hrf3 : flowResistance G = 3)
    {f : E → ℤ} (hf : IsIntFourFlow G f) (hZ3 : (zeroEdges f).card = 3) :
    (∃ h : V,
      zeroEdges f = incidentEdges G h ∧
      (edgeEndpoints G (zeroEdges f)).card = 4 ∧
      (oddZeroVerts G f).card = 4 ∧
      weakOddness G ≤ 4) ∨
    ((∀ v : V, (incidentEdges G v ∩ zeroEdges f).card ≤ 1) ∧
      (edgeEndpoints G (zeroEdges f)).card = 6 ∧
      (oddZeroVerts G f).card = 6) := by
  set Z := zeroEdges f
  have hodd_eq := oddZeroVerts_eq_edgeEndpoints_of_cubic hcubic hf.1
  have hhand := sum_incident_inter_eq_two_mul_card hcubic.1 Z
  rw [hZ3] at hhand
  by_cases hmatch : ∀ v : V, (incidentEdges G v ∩ Z).card ≤ 1
  · right
    have hsum_D : ∑ v : V, (incidentEdges G v ∩ Z).card = (edgeEndpoints G Z).card := by
      have hsum_in :
          ∑ v ∈ edgeEndpoints G Z, (incidentEdges G v ∩ Z).card = (edgeEndpoints G Z).card := by
        have h1 : ∀ v ∈ edgeEndpoints G Z, (incidentEdges G v ∩ Z).card = 1 := by
          intro v hv
          have hpos : 0 < (incidentEdges G v ∩ Z).card :=
            Finset.card_pos.mpr ((mem_edgeEndpoints_iff G Z v).mp hv)
          have hle := hmatch v
          omega
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      have hsum_out :
          ∑ v : V, (incidentEdges G v ∩ Z).card =
          ∑ v ∈ edgeEndpoints G Z, (incidentEdges G v ∩ Z).card := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => ?_
        rw [Finset.card_eq_zero]
        by_contra hne
        exact hnot ((mem_edgeEndpoints_iff G Z v).mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      rw [hsum_out, hsum_in]
    have hD6 : (edgeEndpoints G Z).card = 6 := by omega
    exact ⟨hmatch, hD6, by rw [hodd_eq, hD6]⟩
  · left
    push Not at hmatch
    rcases hmatch with ⟨h, hh_gt1⟩
    have hcases_h := cubic_intFourFlow_zeroDeg_cases hcubic hf.1 h
    change (incidentEdges G h ∩ Z).card = 0 ∨ (incidentEdges G h ∩ Z).card = 1 ∨
      (incidentEdges G h ∩ Z).card = 3 at hcases_h
    have hh3 : (incidentEdges G h ∩ Z).card = 3 := by
      rcases hcases_h with h0 | h1 | h3 <;> omega
    have hZ_eq : Z = incidentEdges G h := by
      have hsub : incidentEdges G h ∩ Z ⊆ Z := Finset.inter_subset_right
      have heq1 : incidentEdges G h ∩ Z = Z :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hsub2 : incidentEdges G h ∩ Z ⊆ incidentEdges G h := Finset.inter_subset_left
      have hinc3 := card_incidentEdges_of_isLooplessCubic hcubic h
      have heq2 : incidentEdges G h ∩ Z = incidentEdges G h :=
        Finset.eq_of_subset_of_card_le hsub2 (by omega)
      exact heq1.symm.trans heq2
    -- Prove no other vertex `v ≠ h` has `deg_Z(v) ≥ 2` (by `oddSubgraphVerts_nonempty_of_subset_min_intFourFlow`!)
    have hmin : (zeroEdges f).card = flowResistance G := hZ3.trans hrf3.symm
    have hother_le1 : ∀ v : V, v ≠ h → (incidentEdges G v ∩ Z).card ≤ 1 := by
      intro v hvh
      by_contra hgt1
      have hge2 : 2 ≤ (incidentEdges G v ∩ Z).card := by omega
      rcases Finset.one_lt_card.mp (show 1 < (incidentEdges G v ∩ Z).card by omega) with
        ⟨e₁, he₁, e₂, he₂, hne12⟩
      let C : Finset E := {e₁, e₂}
      have hC_ne : C.Nonempty := ⟨e₁, Finset.mem_insert_self e₁ {e₂}⟩
      have hC_sub : C ⊆ Z := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact (Finset.mem_inter.mp he₁).2
        · rw [Finset.mem_singleton.mp he']
          exact (Finset.mem_inter.mp he₂).2
      -- Both `e₁` and `e₂` connect `h` and `v`, so `C` has degree `2` at `h` and `v` and `0` elsewhere!
      have hep_hv : ∀ e ∈ C, ({G.src e, G.dst e} : Finset V) = {h, v} := by
        intro e he
        have heh : e ∈ incidentEdges G h := by
          rw [← hZ_eq]; exact hC_sub he
        have hev : e ∈ incidentEdges G v := by
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact (Finset.mem_inter.mp he₁).1
          · rw [Finset.mem_singleton.mp he']; exact (Finset.mem_inter.mp he₂).1
        rcases (Finset.mem_filter.mp heh).2 with hdh | hsh <;>
        rcases (Finset.mem_filter.mp hev).2 with hdv | hsv
        · exact False.elim (hvh (hdv.symm.trans hdh))
        · rw [hsv, hdh, Finset.pair_comm]
        · rw [hsh, hdv]
        · exact False.elim (hvh (hsv.symm.trans hsh))
      have hC_even : oddSubgraphVerts G C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hodd_x : Odd (incidentEdges G x ∩ C).card := (Finset.mem_filter.mp hx).2
        by_cases hxhv : x = h ∨ x = v
        · have heqC : incidentEdges G x ∩ C = C := by
            ext e
            simp only [Finset.mem_inter, and_iff_right_iff_imp]
            intro heC
            have hmem : x ∈ ({G.src e, G.dst e} : Finset V) := by
              rw [hep_hv e heC]; rcases hxhv with rfl | rfl <;> simp
            rcases Finset.mem_insert.mp hmem with hs | hd
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hs.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_singleton.mp hd).symm⟩
          rw [heqC, Finset.card_pair hne12] at hodd_x
          rcases hodd_x with ⟨m, hm⟩; omega
        · have hempC : incidentEdges G x ∩ C = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            rcases Finset.mem_inter.mp he with ⟨hinc_x, heC⟩
            have hmem : x ∈ ({G.src e, G.dst e} : Finset V) := by
              rcases (Finset.mem_filter.mp hinc_x).2 with hd | hs
              · simp [hd]
              · simp [hs]
            rw [hep_hv e heC] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            exact hxhv hmem
          rw [hempC, Finset.card_empty] at hodd_x
          rcases hodd_x with ⟨m, hm⟩; omega
      exact (Finset.not_nonempty_iff_eq_empty.mpr hC_even)
        (oddSubgraphVerts_nonempty_of_subset_min_intFourFlow hcubic.1 hf hmin hC_ne hC_sub)
    -- Compute `(edgeEndpoints G Z).card = 4` from handshaking `3 + (|D| - 1) * 1 = 6`!
    have hh_mem_D : h ∈ edgeEndpoints G Z := by
      rw [mem_edgeEndpoints_iff]
      exact Finset.card_pos.mp (by omega)
    have hsum_D :
        ∑ v : V, (incidentEdges G v ∩ Z).card = 3 + ((edgeEndpoints G Z).erase h).card := by
      have hsum_out :
          ∑ v : V, (incidentEdges G v ∩ Z).card =
          ∑ v ∈ edgeEndpoints G Z, (incidentEdges G v ∩ Z).card := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => ?_
        rw [Finset.card_eq_zero]
        by_contra hne
        exact hnot ((mem_edgeEndpoints_iff G Z v).mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      have hins :
          ∑ v ∈ edgeEndpoints G Z, (incidentEdges G v ∩ Z).card =
          (incidentEdges G h ∩ Z).card +
            ∑ v ∈ (edgeEndpoints G Z).erase h, (incidentEdges G v ∩ Z).card :=
        (Finset.add_sum_erase _ _ hh_mem_D).symm
      rw [hsum_out, hins, hh3]
      congr 1
      have h1 : ∀ v ∈ (edgeEndpoints G Z).erase h, (incidentEdges G v ∩ Z).card = 1 := by
        intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hvh, hvD⟩
        have hpos : 0 < (incidentEdges G v ∩ Z).card :=
          Finset.card_pos.mpr ((mem_edgeEndpoints_iff G Z v).mp hvD)
        have hle := hother_le1 v hvh
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hD4 : (edgeEndpoints G Z).card = 4 := by
      have her := Finset.card_erase_add_one hh_mem_D
      omega
    -- Deduce `weakOddness G ≤ 4` via `exists_intFourFlow_zeroSubset_iff_kleinFour`!
    have hwo4 : weakOddness G ≤ 4 := by
      have hex4 : ∃ f₀ : E → ℤ, IsIntFourFlow G f₀ ∧ zeroEdges f₀ ⊆ Z := ⟨f, hf, Finset.Subset.refl _⟩
      rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G Z).mp hex4 with ⟨φ, hφ, hZφ_sub⟩
      let a : ZMod 2 × ZMod 2 := (1, 0)
      let b : ZMod 2 × ZMod 2 := (0, 1)
      have ha : a ≠ 0 := by decide
      have hb : b ≠ 0 := by decide
      have hab : a ≠ b := by decide
      let F := kempeEdges φ a b
      let F₁ := colorEdges φ a
      have hEven : IsEvenFactor G F := isEvenFactor_kempeEdges hcubic hφ ha hb hab
      have hsub : F₁ ⊆ F := by
        intro e he
        simp only [F₁, F, colorEdges, kempeEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact Or.inl he
      have hDφ_sub : edgeEndpoints G (zeroEdges φ) ⊆ edgeEndpoints G Z := by
        intro v hv
        rw [mem_edgeEndpoints_iff] at hv ⊢
        rcases hv with ⟨e, he_mem⟩
        rcases Finset.mem_inter.mp he_mem with ⟨he_inc, heZφ⟩
        exact ⟨e, Finset.mem_inter.mpr ⟨he_inc, hZφ_sub heZφ⟩⟩
      have hhit : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ edgeEndpoints G Z).Nonempty := by
        intro C hC hodd
        rw [factorComponents, Finset.mem_image] at hC
        rcases hC with ⟨v₀, _, rfl⟩
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
          intro w hw
          have hwD : w ∉ edgeEndpoints G (zeroEdges φ) := fun hd =>
            Finset.notMem_empty w (hempty ▸ Finset.mem_inter.mpr ⟨hw, hDφ_sub hd⟩)
          exact card_incident_colorEdges_of_notMem_zero hcubic hφ ha hwD
        exact not_odd_card_compOf_of_unit_submatching G F F₁
          (fun e _ => hcubic.1 e) hsub hdeg1 hodd
      exact weakOddness_le_of_hasWeakOddnessLe
        ⟨F, hEven, (oddComponentCount_le_card_of_hitting G F (edgeEndpoints G Z) hhit).trans hD4.le⟩
    exact ⟨h, hZ_eq, hD4, by rw [hodd_eq, hD4], hwo4⟩

private lemma tripleCount_color_or_zero_eq_one_match :
    ∀ c x y z : ZMod 2 × ZMod 2,
      c ≠ 0 → x + y + z = 0 →
      (tripleCount (fun w => decide (w = 0)) x y z = 0 ∨
       (tripleCount (fun w => decide (w = 0)) x y z = 1 ∧
        tripleCount (fun w => decide (w = c)) x y z = 0)) →
      tripleCount (fun w => decide (w = c ∨ w = 0)) x y z = 1 := by decide

/-- **Matching-Zero `r_f = 3` Kempe-Join Oddness Collapse (`ω(G) ≤ 4`)**:
let `φ` be a Klein-four circulation on a loopless cubic graph `G` whose zero set `zeroEdges φ` is a
matching of size `≤ 3` (`∀ v, (incidentEdges G v ∩ zeroEdges φ).card ≤ 1` and
`(edgeEndpoints G (zeroEdges φ)).card ≤ 6`). If some nonzero color `c₃ ≠ 0` is absent from all
zero-endpoints and **any two distinct zero-endpoints `x ≠ y`** lie in the same component of the
complementary `2`-factor `F = Finset.univ \ (colorEdges φ c₃ ∪ zeroEdges φ)`, then `oddness G ≤ 4`. -/
theorem oddness_le_four_of_threeMatching_avoiding_color_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ v : V, (incidentEdges G v ∩ zeroEdges φ).card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {c₃ : ZMod 2 × ZMod 2} (hc₃ : c₃ ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0)
    {x y : V} (hx : x ∈ edgeEndpoints G (zeroEdges φ)) (hy : y ∈ edgeEndpoints G (zeroEdges φ))
    (hxy_ne : x ≠ y)
    (hjoin : y ∈ compOf G (Finset.univ \ (colorEdges φ c₃ ∪ zeroEdges φ)) x) :
    oddness G ≤ 4 := by
  let M : Finset E := colorEdges φ c₃ ∪ zeroEdges φ
  let D := edgeEndpoints G (zeroEdges φ)
  have hM : IsOneFactor G M := by
    intro v
    rcases exists_cubic_klein_triple hcubic hφ v with ⟨e₁, e₂, e₃, _, _, _, _, hsum, hcnt⟩
    have hrew_M : M = Finset.univ.filter (fun e => decide (φ e = c₃ ∨ φ e = 0) = true) := by
      ext e; simp [M, colorEdges, zeroEdges]
    have hrew_z : zeroEdges φ = Finset.univ.filter (fun e => decide (φ e = 0) = true) := by
      ext e; simp [zeroEdges]
    have hrew_c : colorEdges φ c₃ = Finset.univ.filter (fun e => decide (φ e = c₃) = true) := by
      ext e; simp [colorEdges]
    rw [hrew_M, hcnt (fun w => decide (w = c₃ ∨ w = 0))]
    by_cases hv : v ∈ D
    · have hpos : 0 < (incidentEdges G v ∩ zeroEdges φ).card :=
        Finset.card_pos.mpr ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mp hv)
      have hle1 := hmatch v
      have hz1 : (incidentEdges G v ∩ zeroEdges φ).card = 1 := by omega
      have hc0 : (incidentEdges G v ∩ colorEdges φ c₃).card = 0 := havoid v hv
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz1
      rw [hrew_c, hcnt (fun w => decide (w = c₃))] at hc0
      exact tripleCount_color_or_zero_eq_one_match c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inr ⟨hz1, hc0⟩)
    · have hz0 : (incidentEdges G v ∩ zeroEdges φ).card = 0 := by
        rw [Finset.card_eq_zero]
        by_contra hne
        exact hv ((mem_edgeEndpoints_iff G (zeroEdges φ) v).mpr
          (Finset.nonempty_iff_ne_empty.mpr hne))
      rw [hrew_z, hcnt (fun w => decide (w = 0))] at hz0
      exact tripleCount_color_or_zero_eq_one_match c₃ (φ e₁) (φ e₂) (φ e₃) hc₃ hsum (Or.inl hz0)
  let F := Finset.univ \ M
  have hF : IsTwoFactor G F := isTwoFactor_compl_of_isOneFactor hcubic hM
  rcases klein_exists_second_nonzero c₃ hc₃ with ⟨c₁, hc₁, hc₁_ne⟩
  let F₁ := colorEdges φ c₁
  have hsub : F₁ ⊆ F := by
    intro e he
    simp only [F₁, F, M, colorEdges, zeroEdges, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [he]
    exact fun h => h.elim hc₁_ne hc₁
  -- Every odd component of `F` hits `D.erase y`! Because any component containing `y` is
  -- `compOf G F x`, which already contains `x ∈ D.erase y`!
  let D' := D.erase y
  have hx_D' : x ∈ D' := Finset.mem_erase.mpr ⟨hxy_ne, hx⟩
  have hhit' : ∀ C ∈ factorComponents G F, Odd C.card → (C ∩ D').Nonempty := by
    intro C hC hodd
    by_cases hyC : y ∈ C
    · rw [factorComponents, Finset.mem_image] at hC
      rcases hC with ⟨v₀, _, rfl⟩
      have heq_y : compOf G F v₀ = compOf G F y := (compOf_eq_of_mem G F hyC).symm
      have heq_x : compOf G F y = compOf G F x := compOf_eq_of_mem G F hjoin
      have hxC : x ∈ compOf G F v₀ := by
        rw [heq_y, heq_x]; exact mem_compOf_self G F x
      exact ⟨x, Finset.mem_inter.mpr ⟨hxC, hx_D'⟩⟩
    · rw [factorComponents, Finset.mem_image] at hC
      rcases hC with ⟨v₀, _, rfl⟩
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdeg1 : ∀ w ∈ compOf G F v₀, (incidentEdges G w ∩ F₁).card = 1 := by
        intro w hw
        have hwD : w ∉ D := by
          intro hd
          have hwy : w ≠ y := fun h => hyC (h ▸ hw)
          exact Finset.notMem_empty w
            (hempty ▸ Finset.mem_inter.mpr ⟨hw, Finset.mem_erase.mpr ⟨hwy, hd⟩⟩)
        exact card_incident_colorEdges_of_notMem_zero hcubic hφ hc₁ hwD
      exact not_odd_card_compOf_of_unit_submatching G F F₁
        (fun e _ => hcubic.1 e) hsub hdeg1 hodd
  have hle_D' : oddComponentCount G F ≤ D'.card :=
    oddComponentCount_le_card_of_hitting G F D' hhit'
  have hD'_le5 : D'.card ≤ 5 := by
    have her : D'.card + 1 = D.card := Finset.card_erase_add_one hy
    have hD6 : D.card ≤ 6 := hD_le6
    omega
  have hle5 : oddComponentCount G F ≤ 5 := hle_D'.trans hD'_le5
  have heven := even_oddComponentCount_of_isLooplessCubic hcubic F
  have hle4 : oddComponentCount G F ≤ 4 := by
    rcases heven with ⟨k, hk⟩
    omega
  exact oddness_le_of_hasOddnessLe ⟨F, hF, hle4⟩

/-- **Nowhere-Zero `5`-Flow Theorem for Cyclically `6`-Edge-Connected Cubic Graphs in the `r_f = 3` Matching Kempe-Join Regime**:
combining `oddness_le_four_of_threeMatching_avoiding_color_kempeJoin` with
`hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four`, every cyclically
`6`-edge-connected bridgeless loopless cubic multigraph admitting a `≤ 3`-matching Klein-four
circulation whose zero-endpoints omit one color `c₃ ≠ 0` and share at least one complementary
Kempe component admits a nowhere-zero integer `5`-flow. -/
theorem hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_threeMatching_kempeJoin
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    {φ : E → ZMod 2 × ZMod 2} (hφ : IsCirculation G φ)
    (hmatch : ∀ v : V, (incidentEdges G v ∩ zeroEdges φ).card ≤ 1)
    (hD_le6 : (edgeEndpoints G (zeroEdges φ)).card ≤ 6)
    {c₃ : ZMod 2 × ZMod 2} (hc₃ : c₃ ≠ 0)
    (havoid : ∀ v ∈ edgeEndpoints G (zeroEdges φ), (incidentEdges G v ∩ colorEdges φ c₃).card = 0)
    {x y : V} (hx : x ∈ edgeEndpoints G (zeroEdges φ)) (hy : y ∈ edgeEndpoints G (zeroEdges φ))
    (hxy_ne : x ≠ y)
    (hjoin : y ∈ compOf G (Finset.univ \ (colorEdges φ c₃ ∪ zeroEdges φ)) x) :
    HasNowhereZeroIntFlow G 5 :=
  hasNowhereZeroIntFlow_five_of_cyclicallySixConnected_oddness_le_four hbr hcubic hcyc6
    (oddness_le_four_of_threeMatching_avoiding_color_kempeJoin hcubic hφ hmatch hD_le6
      hc₃ havoid hx hy hxy_ne hjoin)

end TruthMines.TutteFiveFlowConjecture
