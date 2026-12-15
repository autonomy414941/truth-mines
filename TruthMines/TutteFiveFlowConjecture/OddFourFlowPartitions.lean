import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.OddFourCanonicalSubgraph
import TruthMines.TutteFiveFlowConjecture.KleinFourFlow
import TruthMines.TutteFiveFlowConjecture.HakimiSignBalance

/-!
# Dual `(M, F₂)` Flow Partitions and Bad `6`-Edge-Cut Extraction for `ω(G) = 4`

Constructs the two paired sign partitions `B, B₀ ⊆ V` from an `OddFourSetup G` by decomposing
`H = M ∪ F₂` into two edge-disjoint `Z`-connecting trails `P₁, P₂` plus an Eulerian residual
`H''` lifted via `lift_zmod2_circulation_to_sign`, and proves that if a cyclically
`6`-edge-connected bridgeless loopless cubic graph fails `{±5/3}` sign-balance on `B*`, the
violating cut normalizes to a bad `6`-edge cut `X` with `|(cutEdges G X) ∩ M| = 4`,
`|(cutEdges G X) ∩ F₂| = 2`, `cutEdges G X ⊆ H`, and `X ∩ Z = Z \ B*`
(Mazzuoccolo–Steffen 2017, §2 & Claims 3.1–3.5).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Trail Parity Subtraction and Eulerian Decomposition of `H = M ∪ F₂` -/

private lemma zmod2_zero_or_one_part : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma odd_iff_natCast_zmod2_eq_one (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · constructor
    · intro h; omega
    · intro h
      have hz : (n : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff n 2).mpr ⟨n / 2, by omega⟩
      rw [hz] at h; exact absurd h zero_ne_one
  · constructor
    · intro _
      rcases zmod2_zero_or_one_part (n : ZMod 2) with hz | ho
      · exfalso
        rcases (ZMod.natCast_eq_zero_iff n 2).mp hz with ⟨k, hk⟩
        omega
      · exact ho
    · intro _; exact h1

private lemma trail_mod2_eq_ite {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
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

private lemma odd_deg_trail_edgeSet_iff
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {A : Finset E} {u w : V} (huw : u ≠ w) (T : Trail G A u w) (v : V) :
    Odd (incidentEdges G v ∩ T.edgeSet).card ↔ (v = u ∨ v = w) := by
  have hnet := congrArg (fun n : ℤ => (n : ZMod 2)) (T.netFlow_eq v)
  simp only [Int.cast_sub, Int.cast_sum] at hnet
  have hsub_add : ∀ a b : ZMod 2, a - b = a + b := by decide
  rw [hsub_add] at hnet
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
  rw [← Finset.sum_union hdisj, hunion] at hnet
  simp_rw [trail_mod2_eq_ite T] at hnet
  rw [← Finset.sum_filter] at hnet
  have hfilt : (incidentEdges G v).filter (fun e => e ∈ T.edgeSet) =
      incidentEdges G v ∩ T.edgeSet := by ext e; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one] at hnet
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero] at hnet
  have hrhs :
      ((if w = v then (1 : ZMod 2) else 0) - (if u = v then (1 : ZMod 2) else 0)) =
        if v = u ∨ v = w then 1 else 0 := by
    by_cases hvu : v = u
    · subst hvu
      have hne : w ≠ v := huw.symm
      simp [hne]
    · by_cases hvw : v = w
      · subst hvw
        have hne : u ≠ v := Ne.symm hvu
        simp [hne, hvu]
      · simp [Ne.symm hvu, Ne.symm hvw, hvu, hvw]
  rw [hrhs] at hnet
  rw [odd_iff_natCast_zmod2_eq_one]
  by_cases hvw : v = u ∨ v = w
  · simp [hvw] at hnet; exact ⟨fun _ => hvw, fun _ => hnet⟩
  · simp [hvw] at hnet; exact ⟨fun h => False.elim (one_ne_zero (h.symm.trans hnet)), fun h => False.elim (hvw h)⟩

private noncomputable def permFromOrder (a b c : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Equiv.Perm (Fin 4) := by
  let f : Fin 4 → Fin 4 := fun i =>
    if i = 0 then 0 else if i = 1 then a else if i = 2 then b else c
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> tauto
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

private lemma permFromOrder_zero (a b c : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permFromOrder a b c ha0 hb0 hc0 hab hac hbc 0 = 0 := by
  simp [permFromOrder]

private lemma permFromOrder_one (a b c : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permFromOrder a b c ha0 hb0 hc0 hab hac hbc 1 = a := by
  simp [permFromOrder]

private lemma permFromOrder_two (a b c : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permFromOrder a b c ha0 hb0 hc0 hab hac hbc 2 = b := by
  simp [permFromOrder]

private lemma permFromOrder_three (a b c : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    permFromOrder a b c ha0 hb0 hc0 hab hac hbc 3 = c := by
  simp [permFromOrder]

/-- Given a flow `ψ : E → ℤ` supported on `S.H = S.M ∪ S.F2` with `|ψ e| = 1` on `S.H` and
prescribed net inflows at `S.Z` (and `0` outside `S.Z`), extracts the matching-inflow vertex set
`B = {v | netIn(ψ|_M, v) = 1}` and proves its two cut inequalities. -/
private lemma flowPartition_bounds_of_unit_H_flow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (S : OddFourSetup G)
    {ψ : E → ℤ}
    (hsupp : ∀ e : E, e ∉ S.H → ψ e = 0)
    (habs : ∀ e ∈ S.H, |ψ e| = 1)
    (hnet_out : ∀ v : V, v ∉ S.Z →
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψ e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψ e) = 0)
    {s : Fin 4 → ℤ}
    (_hs_pm : ∀ i : Fin 4, s i = 1 ∨ s i = -1)
    (hnet_z : ∀ i : Fin 4,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = S.z i), ψ e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = S.z i), ψ e) = s i) :
    ∃ B : Finset V,
      (∀ i : Fin 4, S.z i ∈ B ↔ s i = 1) ∧
      (∀ U : Finset V,
        |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤ ((cutEdges G U ∩ S.M).card : ℤ)) ∧
      (∀ U : Finset V,
        |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤
          ((cutEdges G U ∩ S.F2).card : ℤ) +
          |((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)|) := by
  let ψM : E → ℤ := fun e => if e ∈ S.M then ψ e else 0
  let ψF2 : E → ℤ := fun e => if e ∈ S.F2 then ψ e else 0
  have hψ_split : ∀ e : E, ψ e = ψM e + ψF2 e := by
    intro e
    by_cases hm : e ∈ S.M
    · have hf2 : e ∉ S.F2 := Finset.disjoint_left.mp S.disjoint_M_F2 hm
      simp [ψM, ψF2, hm, hf2]
    · by_cases hf2 : e ∈ S.F2
      · simp [ψM, ψF2, hm, hf2]
      · have hnotH : e ∉ S.H := by simp [OddFourSetup.H, hm, hf2]
        simp [ψM, ψF2, hm, hf2, hsupp e hnotH]
  let netIn : (E → ℤ) → V → ℤ := fun g v =>
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), g e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), g e)
  have hnet_split : ∀ v : V, netIn ψ v = netIn ψM v + netIn ψF2 v := by
    intro v
    dsimp [netIn]
    simp_rw [hψ_split]
    simp only [Finset.sum_add_distrib]
    linarith
  have hnetM_pm : ∀ v : V, netIn ψM v = 1 ∨ netIn ψM v = -1 := by
    intro v
    rcases Finset.card_eq_one.mp (S.isOneFactor_M hcubic v) with ⟨e₀, he₀⟩
    have he₀_mem : e₀ ∈ incidentEdges G v ∩ S.M := he₀ ▸ Finset.mem_singleton_self e₀
    have he₀M : e₀ ∈ S.M := (Finset.mem_inter.mp he₀_mem).2
    have he₀H : e₀ ∈ S.H := Finset.mem_union_left _ he₀M
    have habs0 : ψ e₀ = 1 ∨ ψ e₀ = -1 := by
      have h := habs e₀ he₀H
      rw [abs_eq (by norm_num)] at h
      exact h
    have hd_filt : ∀ e ∈ Finset.univ.filter (fun e => G.dst e = v), e ≠ e₀ → ψM e = 0 := by
      intro e hd hne
      have hinc : e ∈ incidentEdges G v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp hd).2⟩
      have hnotM : e ∉ S.M := fun hm => by
        have : e ∈ ({e₀} : Finset E) := he₀ ▸ Finset.mem_inter.mpr ⟨hinc, hm⟩
        exact hne (Finset.mem_singleton.mp this)
      simp [ψM, hnotM]
    have hs_filt : ∀ e ∈ Finset.univ.filter (fun e => G.src e = v), e ≠ e₀ → ψM e = 0 := by
      intro e hs hne
      have hinc : e ∈ incidentEdges G v :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp hs).2⟩
      have hnotM : e ∉ S.M := fun hm => by
        have : e ∈ ({e₀} : Finset E) := he₀ ▸ Finset.mem_inter.mpr ⟨hinc, hm⟩
        exact hne (Finset.mem_singleton.mp this)
      simp [ψM, hnotM]
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp he₀_mem).1).2 with hdst | hsrc
    · have hnsrc : G.src e₀ ≠ v := fun h => hcubic.1 e₀ (h.trans hdst.symm)
      have h1 : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψM e = ψ e₀ := by
        rw [Finset.sum_eq_single e₀ hd_filt]
        · simp [ψM, he₀M]
        · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hdst⟩))
      have h2 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψM e = 0 := by
        refine Finset.sum_eq_zero fun e hs => hs_filt e hs ?_
        rintro rfl; exact hnsrc (Finset.mem_filter.mp hs).2
      dsimp [netIn]; rw [h1, h2, sub_zero]; exact habs0
    · have hndst : G.dst e₀ ≠ v := fun h => hcubic.1 e₀ (hsrc.trans h.symm)
      have h1 : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), ψM e = 0 := by
        refine Finset.sum_eq_zero fun e hd => hd_filt e hd ?_
        rintro rfl; exact hndst (Finset.mem_filter.mp hd).2
      have h2 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), ψM e = ψ e₀ := by
        rw [Finset.sum_eq_single e₀ hs_filt]
        · simp [ψM, he₀M]
        · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hsrc⟩))
      dsimp [netIn]; rw [h1, h2, zero_sub]
      rcases habs0 with h | h <;> [right; left] <;> omega
  let B : Finset V := Finset.univ.filter (fun v => netIn ψM v = 1)
  have hnetM_ite : ∀ v : V, netIn ψM v = if v ∈ B then 1 else -1 := by
    intro v
    rcases hnetM_pm v with h1 | hm1
    · have hvB : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩
      simp [hvB, h1]
    · have hvB : v ∉ B := by simp [B, hm1]
      simp [hvB, hm1]
  have hsum_ite : ∀ W : Finset V,
      ∑ v ∈ W, (if v ∈ B then (1 : ℤ) else -1) = ((W ∩ B).card : ℤ) - ((W \ B).card : ℤ) := by
    intro W
    have hpart : (W \ B) ∪ (W ∩ B) = W := Finset.sdiff_union_inter W B
    have hdisj : Disjoint (W \ B) (W ∩ B) := Finset.disjoint_sdiff_inter W B
    have h1 : ∑ v ∈ W ∩ B, (if v ∈ B then (1 : ℤ) else -1) = ((W ∩ B).card : ℤ) := by
      have hc : ∑ v ∈ W ∩ B, (if v ∈ B then (1 : ℤ) else -1) = ∑ _v ∈ W ∩ B, 1 :=
        Finset.sum_congr rfl (fun v hv => by simp [(Finset.mem_inter.mp hv).2])
      rw [hc]; simp
    have h2 : ∑ v ∈ W \ B, (if v ∈ B then (1 : ℤ) else -1) = -((W \ B).card : ℤ) := by
      have hc : ∑ v ∈ W \ B, (if v ∈ B then (1 : ℤ) else -1) = ∑ _v ∈ W \ B, (-1 : ℤ) :=
        Finset.sum_congr rfl (fun v hv => by simp [(Finset.mem_sdiff.mp hv).2])
      rw [hc]; simp
    calc
      ∑ v ∈ W, (if v ∈ B then (1 : ℤ) else -1)
        = (∑ v ∈ W \ B, (if v ∈ B then (1 : ℤ) else -1)) +
          (∑ v ∈ W ∩ B, (if v ∈ B then (1 : ℤ) else -1)) := by
            conv_lhs => rw [← hpart]
            exact Finset.sum_union hdisj
      _ = ((W ∩ B).card : ℤ) - ((W \ B).card : ℤ) := by linarith
  have hnetF2_z : ∀ i : Fin 4, netIn ψF2 (S.z i) = 0 := by
    intro i
    have h0 := S.hF2_deg_z i
    have hd0 : ∑ e ∈ Finset.univ.filter (fun e => G.dst e = S.z i), ψF2 e = 0 := by
      refine Finset.sum_eq_zero fun e hd => ?_
      have hinc : e ∈ incidentEdges G (S.z i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl (Finset.mem_filter.mp hd).2⟩
      have hnot : e ∉ S.F2 := fun hf2 => by
        have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hinc, hf2⟩⟩
        omega
      simp [ψF2, hnot]
    have hs0 : ∑ e ∈ Finset.univ.filter (fun e => G.src e = S.z i), ψF2 e = 0 := by
      refine Finset.sum_eq_zero fun e hs => ?_
      have hinc : e ∈ incidentEdges G (S.z i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr (Finset.mem_filter.mp hs).2⟩
      have hnot : e ∉ S.F2 := fun hf2 => by
        have := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨hinc, hf2⟩⟩
        omega
      simp [ψF2, hnot]
    dsimp [netIn]; rw [hd0, hs0, sub_self]
  have hz_mem_B : ∀ i : Fin 4, S.z i ∈ B ↔ s i = 1 := by
    intro i
    have hsp := hnet_split (S.z i)
    have hnz : netIn ψ (S.z i) = s i := hnet_z i
    rw [hnz, hnetF2_z i, add_zero] at hsp
    simp [B, ← hsp]
  have hcut_sub_bound : ∀ (A : Finset E), A ⊆ S.H → ∀ U : Finset V,
      |(∑ v ∈ U, netIn (fun e => if e ∈ A then ψ e else 0) v)| ≤
        ((cutEdges G U ∩ A).card : ℤ) := by
    intro A hAH U
    let g : E → ℤ := fun e => if e ∈ A then ψ e else 0
    have hcut := sum_vertex_netFlow_eq_cut_diff G U g
    change ∑ v ∈ U, netIn g v = _ at hcut
    rw [hcut]
    have hle_in : |∑ e ∈ inCutEdges G U, g e| ≤ ((inCutEdges G U ∩ A).card : ℤ) := by
      calc
        |∑ e ∈ inCutEdges G U, g e| ≤ ∑ e ∈ inCutEdges G U, |g e| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e ∈ inCutEdges G U, (if e ∈ A then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ha : e ∈ A
          · simp [g, ha, habs e (hAH ha)]
          · simp [g, ha]
        _ = ((inCutEdges G U ∩ A).card : ℤ) := by
          rw [← Finset.sum_filter]
          have hf : (inCutEdges G U).filter (fun e => e ∈ A) = inCutEdges G U ∩ A := by
            ext e; simp
          rw [hf]; simp
    have hle_out : |∑ e ∈ outCutEdges G U, g e| ≤ ((outCutEdges G U ∩ A).card : ℤ) := by
      calc
        |∑ e ∈ outCutEdges G U, g e| ≤ ∑ e ∈ outCutEdges G U, |g e| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ e ∈ outCutEdges G U, (if e ∈ A then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases ha : e ∈ A
          · simp [g, ha, habs e (hAH ha)]
          · simp [g, ha]
        _ = ((outCutEdges G U ∩ A).card : ℤ) := by
          rw [← Finset.sum_filter]
          have hf : (outCutEdges G U).filter (fun e => e ∈ A) = outCutEdges G U ∩ A := by
            ext e; simp
          rw [hf]; simp
    have hcard_split :
        (cutEdges G U ∩ A).card = (outCutEdges G U ∩ A).card + (inCutEdges G U ∩ A).card := by
      have hu : outCutEdges G U ∩ A ∪ inCutEdges G U ∩ A = cutEdges G U ∩ A := by
        ext e; simp only [cutEdges, Finset.mem_union, Finset.mem_inter]; tauto
      have hd : Disjoint (outCutEdges G U ∩ A) (inCutEdges G U ∩ A) :=
        (disjoint_outCutEdges_inCutEdges G U).mono Finset.inter_subset_left Finset.inter_subset_left
      rw [← hu, Finset.card_union_of_disjoint hd]
    have htri := abs_sub (∑ e ∈ inCutEdges G U, g e) (∑ e ∈ outCutEdges G U, g e)
    push_cast [hcard_split]
    linarith
  refine ⟨B, hz_mem_B, fun U => ?_, fun U => ?_⟩
  · have hM := hcut_sub_bound S.M Finset.subset_union_left U
    have hsumM : ∑ v ∈ U, netIn ψM v = ((U ∩ B).card : ℤ) - ((U \ B).card : ℤ) := by
      simp_rw [hnetM_ite]
      exact hsum_ite U
    rwa [← hsumM]
  · have hF2 := hcut_sub_bound S.F2 Finset.subset_union_right U
    have hsumM : ∑ v ∈ U, netIn ψM v = ((U ∩ B).card : ℤ) - ((U \ B).card : ℤ) := by
      simp_rw [hnetM_ite]
      exact hsum_ite U
    have hsum_tot :
        ∑ v ∈ U, netIn ψ v =
          ((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ) := by
      have hpart : (U \ S.Z) ∪ (U ∩ S.Z) = U := Finset.sdiff_union_inter U S.Z
      have hdisj : Disjoint (U \ S.Z) (U ∩ S.Z) := Finset.disjoint_sdiff_inter U S.Z
      have h0 : ∑ v ∈ U \ S.Z, netIn ψ v = 0 :=
        Finset.sum_eq_zero fun v hv => hnet_out v (Finset.mem_sdiff.mp hv).2
      have hZ_eq : ∑ v ∈ U ∩ S.Z, netIn ψ v =
          ∑ v ∈ U ∩ S.Z, (if v ∈ B then (1 : ℤ) else -1) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvZ := (Finset.mem_inter.mp hv).2
        rw [OddFourSetup.Z, Finset.mem_image] at hvZ
        rcases hvZ with ⟨i, _, rfl⟩
        have hsp := hnet_split (S.z i)
        rw [hnetF2_z i, add_zero, hnetM_ite (S.z i)] at hsp
        exact hsp
      calc
        ∑ v ∈ U, netIn ψ v
          = (∑ v ∈ U \ S.Z, netIn ψ v) + (∑ v ∈ U ∩ S.Z, netIn ψ v) := by
              conv_lhs => rw [← hpart]
              exact Finset.sum_union hdisj
        _ = ((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ) := by
              rw [h0, zero_add, hZ_eq, hsum_ite (U ∩ S.Z)]
    have hadd : ∑ v ∈ U, netIn ψ v = (∑ v ∈ U, netIn ψM v) + (∑ v ∈ U, netIn ψF2 v) := by
      simp_rw [hnet_split]
      exact Finset.sum_add_distrib
    rw [hsum_tot, hsumM] at hadd
    change |∑ v ∈ U, netIn ψF2 v| ≤ _ at hF2
    rw [abs_le] at hF2 ⊢
    constructor <;>
      rcases le_or_gt 0 (((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)) with hq | hq
    · rw [abs_of_nonneg hq]; linarith
    · rw [abs_of_neg hq]; linarith
    · rw [abs_of_nonneg hq]; linarith
    · rw [abs_of_neg hq]; linarith

/-- **Dual Flow-Partition Existence Theorem**:
after reindexing `Fin 4` of any `OddFourSetup G` so that `P₁` pairs `(z 0, z 1)` and `P₂` pairs
`(z 2, z 3)` in `H = M ∪ F₂`, there exist two sign partitions `B, B₀ ⊆ V` satisfying both
`(M, F₂)` cut inequalities with `Z ∩ B = {z 1, z 3}` (`Z \ B = {z 0, z 2}`) and
`Z ∩ B₀ = {z 1, z 2}` (`Z \ B₀ = {z 0, z 3}`). -/
theorem exists_dual_flowPartitions
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (S₀ : OddFourSetup G) :
    ∃ (S : OddFourSetup G) (B B₀ : Finset V),
      (S.z 0 ∉ B ∧ S.z 1 ∈ B ∧ S.z 2 ∉ B ∧ S.z 3 ∈ B) ∧
      (S.z 0 ∉ B₀ ∧ S.z 1 ∈ B₀ ∧ S.z 2 ∈ B₀ ∧ S.z 3 ∉ B₀) ∧
      (∀ U : Finset V,
        |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤ ((cutEdges G U ∩ S.M).card : ℤ)) ∧
      (∀ U : Finset V,
        |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤
          ((cutEdges G U ∩ S.F2).card : ℤ) +
          |((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)|) ∧
      (∀ U : Finset V,
        |((U ∩ B₀).card : ℤ) - ((U \ B₀).card : ℤ)| ≤ ((cutEdges G U ∩ S.M).card : ℤ)) ∧
      (∀ U : Finset V,
        |((U ∩ B₀).card : ℤ) - ((U \ B₀).card : ℤ)| ≤
          ((cutEdges G U ∩ S.F2).card : ℤ) +
          |((U ∩ S.Z ∩ B₀).card : ℤ) - (((U ∩ S.Z) \ B₀).card : ℤ)|) := by
  classical
  have hloop := hcubic.1
  let K₁ := compOf G S₀.H (S₀.z 0)
  have hK₁_mem : K₁ ∈ factorComponents G S₀.H :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hK₁_cut0 : (cutEdges G K₁ ∩ S₀.H).card = 0 := by
    rw [cutEdges_inter_factor_eq_empty_of_mem_factorComponents G S₀.H hK₁_mem, Finset.card_empty]
  have hK₁_not_odd : ¬ Odd (K₁ ∩ S₀.Z).card := by
    rw [← S₀.odd_cutEdges_inter_H_iff hcubic K₁, hK₁_cut0]
    rintro ⟨k, hk⟩; omega
  have hz0_KZ : S₀.z 0 ∈ K₁ ∩ S₀.Z :=
    Finset.mem_inter.mpr ⟨mem_compOf_self G S₀.H _, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hKZ_ge2 : 1 < (K₁ ∩ S₀.Z).card := by
    rcases Nat.not_odd_iff_even.mp hK₁_not_odd with ⟨m, hm⟩
    have hpos := Finset.card_pos.mpr ⟨S₀.z 0, hz0_KZ⟩
    omega
  rcases Finset.exists_mem_ne hKZ_ge2 (S₀.z 0) with ⟨za, hza_mem, hza_ne⟩
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hza_mem).2 with ⟨a, _, rfl⟩
  have ha0 : a ≠ 0 := fun h => hza_ne (h ▸ rfl)
  have hrest2 : ((Finset.univ.erase (0 : Fin 4)).erase a).card = 2 := by
    have ha_er : a ∈ (Finset.univ : Finset (Fin 4)).erase 0 :=
      Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩
    rw [Finset.card_erase_of_mem ha_er, Finset.card_erase_of_mem (Finset.mem_univ 0)]
    decide
  rcases Finset.card_eq_two.mp hrest2 with ⟨b, c, hbc, hbc_eq⟩
  have hb_in : b ∈ (Finset.univ.erase (0 : Fin 4)).erase a :=
    hbc_eq ▸ Finset.mem_insert_self b _
  have hc_in : c ∈ (Finset.univ.erase (0 : Fin 4)).erase a :=
    hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
  have hab : a ≠ b := (Finset.mem_erase.mp hb_in).1.symm
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_in).2).1
  have hac : a ≠ c := (Finset.mem_erase.mp hc_in).1.symm
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_in).2).1
  let σ := permFromOrder a b c ha0 hb0 hc0 hab hac hbc
  let S := S₀.reindex σ
  have hSH : S.H = S₀.H := rfl
  have hz0_eq : S.z 0 = S₀.z 0 := by
    change S₀.z (σ 0) = S₀.z 0
    rw [permFromOrder_zero]
  have hz1_eq : S.z 1 = S₀.z a := by
    change S₀.z (σ 1) = S₀.z a
    rw [permFromOrder_one]
  have hpath01 : Relation.ReflTransGen (AdjIn G S.H) (S.z 0) (S.z 1) := by
    rw [hSH, hz0_eq, hz1_eq]
    exact (mem_compOf_iff G S₀.H _ _).mp (Finset.mem_inter.mp hza_mem).1
  rcases nonempty_trail_of_reflTransGen G S.H hpath01 with ⟨P₁⟩
  let H' := S.H \ P₁.edgeSet
  have hP₁_sub : P₁.edgeSet ⊆ S.H := P₁.edgeSet_subset
  have hdeg_H' : ∀ v : V, Odd (incidentEdges G v ∩ H').card ↔ (v = S.z 2 ∨ v = S.z 3) := by
    intro v
    have hpart : (incidentEdges G v ∩ H') ∪ (incidentEdges G v ∩ P₁.edgeSet) =
        incidentEdges G v ∩ S.H := by
      ext e
      by_cases hp : e ∈ P₁.edgeSet
      · simp [H', hp, hP₁_sub hp]
      · simp [H', hp]
    have hdisj : Disjoint (incidentEdges G v ∩ H') (incidentEdges G v ∩ P₁.edgeSet) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hcard_sum : (incidentEdges G v ∩ S.H).card =
        (incidentEdges G v ∩ H').card + (incidentEdges G v ∩ P₁.edgeSet).card := by
      rw [← hpart, Finset.card_union_of_disjoint hdisj]
    have hP₁_odd := odd_deg_trail_edgeSet_iff hloop
      (fun h => absurd (S.z_injective h) (by decide)) P₁ v
    have hZ_iff : v ∈ S.Z ↔ (v = S.z 0 ∨ v = S.z 1 ∨ v = S.z 2 ∨ v = S.z 3) := by
      simp only [OddFourSetup.Z, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hH_card := S.deg_H hcubic v
    have h02 : S.z 0 ≠ S.z 2 := fun h => absurd (S.z_injective h) (by decide)
    have h03 : S.z 0 ≠ S.z 3 := fun h => absurd (S.z_injective h) (by decide)
    have h12 : S.z 1 ≠ S.z 2 := fun h => absurd (S.z_injective h) (by decide)
    have h13 : S.z 1 ≠ S.z 3 := fun h => absurd (S.z_injective h) (by decide)
    by_cases hvZ : v ∈ S.Z
    · simp only [hvZ, ↓reduceIte] at hH_card
      rcases hZ_iff.mp hvZ with rfl | rfl | rfl | rfl
      · have hp1 : Odd (incidentEdges G (S.z 0) ∩ P₁.edgeSet).card := hP₁_odd.mpr (Or.inl rfl)
        rcases hp1 with ⟨k, hk⟩
        simp only [h02, h03, or_self, iff_false]
        rintro ⟨m, hm⟩; omega
      · have hp1 : Odd (incidentEdges G (S.z 1) ∩ P₁.edgeSet).card := hP₁_odd.mpr (Or.inr rfl)
        rcases hp1 with ⟨k, hk⟩
        simp only [h12, h13, or_self, iff_false]
        rintro ⟨m, hm⟩; omega
      · have hp0 : ¬ Odd (incidentEdges G (S.z 2) ∩ P₁.edgeSet).card := by
          rw [hP₁_odd]; rintro (h | h); exact h02 h.symm; exact h12 h.symm
        rcases Nat.not_odd_iff_even.mp hp0 with ⟨k, hk⟩
        simp only [true_or, iff_true]
        exact ⟨0, by omega⟩
      · have hp0 : ¬ Odd (incidentEdges G (S.z 3) ∩ P₁.edgeSet).card := by
          rw [hP₁_odd]; rintro (h | h); exact h03 h.symm; exact h13 h.symm
        rcases Nat.not_odd_iff_even.mp hp0 with ⟨k, hk⟩
        simp only [or_true, iff_true]
        exact ⟨0, by omega⟩
    · have hvZ' := hvZ
      rw [hZ_iff] at hvZ'
      have hnP : ¬ Odd (incidentEdges G v ∩ P₁.edgeSet).card := by
        rw [hP₁_odd]; rintro (rfl | rfl) <;> simp at hvZ'
      have hn23 : ¬ (v = S.z 2 ∨ v = S.z 3) := by
        rintro (rfl | rfl) <;> simp at hvZ'
      simp only [hvZ, ↓reduceIte] at hH_card
      rcases Nat.not_odd_iff_even.mp hnP with ⟨k, hk⟩
      simp only [hn23, iff_false]
      rintro ⟨m, hm⟩; omega
  -- `S.z 3 ∈ compOf G H' (S.z 2)` by handshaking parity in `H'`
  have hpath23 : Relation.ReflTransGen (AdjIn G H') (S.z 2) (S.z 3) := by
    let K₂ := compOf G H' (S.z 2)
    by_contra hnot
    have hz2_K₂ : S.z 2 ∈ K₂ := mem_compOf_self G H' _
    have hz3_not : S.z 3 ∉ K₂ := fun hm => hnot ((mem_compOf_iff G H' _ _).mp hm)
    have hK₂_mem : K₂ ∈ factorComponents G H' :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hcut0 : (cutEdges G K₂ ∩ H').card = 0 := by
      rw [cutEdges_inter_factor_eq_empty_of_mem_factorComponents G H' hK₂_mem, Finset.card_empty]
    have hdegK₂ := subgraph_degree_sum_eq_two_mul_internal_add_cut hloop H' K₂
    rw [hcut0, add_zero] at hdegK₂
    have hsplit_sum := Finset.add_sum_erase K₂ (fun v => (incidentEdges G v ∩ H').card) hz2_K₂
    have heven_rest : (∑ v ∈ K₂.erase (S.z 2), (incidentEdges G v ∩ H').card) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun v hv => ?_), Finset.sum_const_zero,
        Nat.zero_mod]
      have hne2 : v ≠ S.z 2 := (Finset.mem_erase.mp hv).1
      have hne3 : v ≠ S.z 3 := fun h => hz3_not (h ▸ (Finset.mem_erase.mp hv).2)
      have hno : ¬ Odd (incidentEdges G v ∩ H').card := by
        rw [hdeg_H']; rintro (h | h); exact hne2 h; exact hne3 h
      rcases Nat.not_odd_iff_even.mp hno with ⟨m, hm⟩
      omega
    rcases (hdeg_H' (S.z 2)).mpr (Or.inl rfl) with ⟨k, hk⟩
    omega
  rcases nonempty_trail_of_reflTransGen G H' hpath23 with ⟨P₂⟩
  let H'' := H' \ P₂.edgeSet
  have hP₂_sub : P₂.edgeSet ⊆ H' := P₂.edgeSet_subset
  have hg''_circ : IsCirculation G (fun e => if e ∈ H'' then (1 : ZMod 2) else 0) := by
    intro v
    have hdisj_ds : Disjoint
        (Finset.univ.filter (fun e : E => G.dst e = v))
        (Finset.univ.filter (fun e : E => G.src e = v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hloop e (h2.2.trans h1.2.symm)
    have hunion_ds :
        Finset.univ.filter (fun e : E => G.dst e = v) ∪
        Finset.univ.filter (fun e : E => G.src e = v) = incidentEdges G v := by
      ext e; simp [incidentEdges]
    have hpart : (incidentEdges G v ∩ H'') ∪ (incidentEdges G v ∩ P₂.edgeSet) =
        incidentEdges G v ∩ H' := by
      ext e
      by_cases hp : e ∈ P₂.edgeSet
      · simp [H'', hp, hP₂_sub hp]
      · simp [H'', hp]
    have hdisj : Disjoint (incidentEdges G v ∩ H'') (incidentEdges G v ∩ P₂.edgeSet) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    have hcard_sum : (incidentEdges G v ∩ H').card =
        (incidentEdges G v ∩ H'').card + (incidentEdges G v ∩ P₂.edgeSet).card := by
      rw [← hpart, Finset.card_union_of_disjoint hdisj]
    have hP₂_odd := odd_deg_trail_edgeSet_iff hloop
      (fun h => absurd (S.z_injective h) (by decide)) P₂ v
    have hH''_even : Even (incidentEdges G v ∩ H'').card := by
      by_cases hv23 : v = S.z 2 ∨ v = S.z 3
      · rcases (hdeg_H' v).mpr hv23 with ⟨k₁, hk₁⟩
        rcases hP₂_odd.mpr hv23 with ⟨k₂, hk₂⟩
        exact ⟨k₁ - k₂, by omega⟩
      · have hn1 : ¬ Odd (incidentEdges G v ∩ H').card := fun h => hv23 ((hdeg_H' v).mp h)
        have hn2 : ¬ Odd (incidentEdges G v ∩ P₂.edgeSet).card := fun h => hv23 (hP₂_odd.mp h)
        rcases Nat.not_odd_iff_even.mp hn1 with ⟨k₁, hk₁⟩
        rcases Nat.not_odd_iff_even.mp hn2 with ⟨k₂, hk₂⟩
        exact ⟨k₁ - k₂, by omega⟩
    have hsum0 : (∑ e ∈ incidentEdges G v, (if e ∈ H'' then (1 : ZMod 2) else 0)) = 0 := by
      rw [← Finset.sum_filter]
      have hf : (incidentEdges G v).filter (fun e => e ∈ H'') = incidentEdges G v ∩ H'' := by
        ext e; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
      rcases hH''_even with ⟨m, hm⟩
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr ⟨m, by omega⟩
    rw [← hunion_ds, Finset.sum_union hdisj_ds] at hsum0
    have hneg : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact hneg _ _ hsum0
  rcases lift_zmod2_circulation_to_sign hg''_circ with ⟨ψ₀, hψ₀_circ, hψ₀_abs, hψ₀_mod, hψ₀_zero⟩
  have hψ₀_on_H'' : ∀ e : E, (e ∈ H'' → |ψ₀ e| = 1) ∧ (e ∉ H'' → ψ₀ e = 0) := by
    intro e
    constructor
    · intro hm
      have hmod := hψ₀_mod e
      simp only [hm, ↓reduceIte] at hmod
      have hnz : ψ₀ e ≠ 0 := fun h0 => by rw [h0] at hmod; exact zero_ne_one hmod
      have hb := hψ₀_abs e
      have hge1 : 1 ≤ |ψ₀ e| := Int.one_le_abs hnz
      omega
    · intro hnm
      exact hψ₀_zero e (by simp [hnm])
  -- Construct `ψ⁺ = ψ₀ + P₁.flow + P₂.flow` and `ψ⁻ = ψ₀ + P₁.flow - P₂.flow`
  let mkPsi (ε : ℤ) : E → ℤ := fun e => ψ₀ e + P₁.flow e + ε * P₂.flow e
  have hmkPsi_supp : ∀ ε : ℤ, ∀ e : E, e ∉ S.H → mkPsi ε e = 0 := by
    intro ε e heH
    have hn1 : e ∉ P₁.edgeSet := fun hm => heH (hP₁_sub hm)
    have hn2 : e ∉ P₂.edgeSet := fun hm => heH ((Finset.mem_sdiff.mp (hP₂_sub hm)).1)
    have hn0 : e ∉ H'' := fun hm => heH ((Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).1)
    have hz1 : P₁.flow e = 0 := by
      by_contra hnz; exact hn1 ((P₁.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
    have hz2 : P₂.flow e = 0 := by
      by_contra hnz; exact hn2 ((P₂.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
    simp [mkPsi, (hψ₀_on_H'' e).2 hn0, hz1, hz2]
  have hmkPsi_abs : ∀ ε : ℤ, |ε| = 1 → ∀ e ∈ S.H, |mkPsi ε e| = 1 := by
    intro ε hε e heH
    by_cases hp1 : e ∈ P₁.edgeSet
    · have hnH' : e ∉ H' := fun hm => (Finset.mem_sdiff.mp hm).2 hp1
      have hn2 : e ∉ P₂.edgeSet := fun hm => hnH' (hP₂_sub hm)
      have hn0 : e ∉ H'' := fun hm => hnH' (Finset.mem_sdiff.mp hm).1
      have hz2 : P₂.flow e = 0 := by
        by_contra hnz; exact hn2 ((P₂.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
      have hnz1 := (P₁.flow_ne_zero_iff_mem_edgeSet e).mpr hp1
      have hb1 := P₁.flow_abs_le_one e
      have ha1 : |P₁.flow e| = 1 := le_antisymm hb1 (Int.one_le_abs hnz1)
      simp [mkPsi, (hψ₀_on_H'' e).2 hn0, hz2, ha1]
    · have heH' : e ∈ H' := Finset.mem_sdiff.mpr ⟨heH, hp1⟩
      have hz1 : P₁.flow e = 0 := by
        by_contra hnz; exact hp1 ((P₁.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
      by_cases hp2 : e ∈ P₂.edgeSet
      · have hn0 : e ∉ H'' := fun hm => (Finset.mem_sdiff.mp hm).2 hp2
        have hnz2 := (P₂.flow_ne_zero_iff_mem_edgeSet e).mpr hp2
        have hb2 := P₂.flow_abs_le_one e
        have ha2 : |P₂.flow e| = 1 := le_antisymm hb2 (Int.one_le_abs hnz2)
        simp [mkPsi, (hψ₀_on_H'' e).2 hn0, hz1, abs_mul, hε, ha2]
      · have he0 : e ∈ H'' := Finset.mem_sdiff.mpr ⟨heH', hp2⟩
        have hz2 : P₂.flow e = 0 := by
          by_contra hnz; exact hp2 ((P₂.flow_ne_zero_iff_mem_edgeSet e).mp hnz)
        simp [mkPsi, hz1, hz2, (hψ₀_on_H'' e).1 he0]
  have hmkPsi_net : ∀ (ε : ℤ) (v : V),
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), mkPsi ε e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), mkPsi ε e) =
        ((if S.z 1 = v then 1 else 0) - (if S.z 0 = v then 1 else 0)) +
        ε * ((if S.z 3 = v then 1 else 0) - (if S.z 2 = v then 1 else 0)) := by
    intro ε v
    dsimp [mkPsi]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 := hψ₀_circ v
    have h1 := P₁.netFlow_eq v
    have h2 :
        ε * (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), P₂.flow e) -
        ε * (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), P₂.flow e) =
        ε * ((if S.z 3 = v then 1 else 0) - (if S.z 2 = v then 1 else 0)) := by
      rw [← mul_sub, P₂.netFlow_eq v]
    linarith
  have hnet_out_zero : ∀ (ε : ℤ) (v : V), v ∉ S.Z →
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), mkPsi ε e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), mkPsi ε e) = 0 := by
    intro ε v hvZ
    rw [hmkPsi_net]
    have hne : ∀ i : Fin 4, S.z i ≠ v := fun i h =>
      hvZ (h ▸ Finset.mem_image_of_mem S.z (Finset.mem_univ i))
    simp [hne 0, hne 1, hne 2, hne 3]
  let sPlus : Fin 4 → ℤ := fun i => if i = 1 ∨ i = 3 then 1 else -1
  let sMinus : Fin 4 → ℤ := fun i => if i = 1 ∨ i = 2 then 1 else -1
  have hsPlus_pm : ∀ i : Fin 4, sPlus i = 1 ∨ sPlus i = -1 := by
    intro i; fin_cases i <;> decide
  have hsMinus_pm : ∀ i : Fin 4, sMinus i = 1 ∨ sMinus i = -1 := by
    intro i; fin_cases i <;> decide
  have hnet_z_plus : ∀ i : Fin 4,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = S.z i), mkPsi 1 e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = S.z i), mkPsi 1 e) = sPlus i := by
    intro i
    rw [hmkPsi_net]
    have hinj : ∀ a b : Fin 4, S.z a = S.z b ↔ a = b :=
      fun a b => ⟨fun h => S.z_injective h, fun h => h ▸ rfl⟩
    simp only [hinj]
    fin_cases i <;> decide
  have hnet_z_minus : ∀ i : Fin 4,
      (∑ e ∈ Finset.univ.filter (fun e => G.dst e = S.z i), mkPsi (-1) e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.src e = S.z i), mkPsi (-1) e) = sMinus i := by
    intro i
    rw [hmkPsi_net]
    have hinj : ∀ a b : Fin 4, S.z a = S.z b ↔ a = b :=
      fun a b => ⟨fun h => S.z_injective h, fun h => h ▸ rfl⟩
    simp only [hinj]
    fin_cases i <;> decide
  rcases flowPartition_bounds_of_unit_H_flow hcubic S (hmkPsi_supp 1)
    (hmkPsi_abs 1 (by norm_num)) (hnet_out_zero 1) hsPlus_pm hnet_z_plus with
    ⟨B, hBz, hBM, hBF2⟩
  rcases flowPartition_bounds_of_unit_H_flow hcubic S (hmkPsi_supp (-1))
    (hmkPsi_abs (-1) (by norm_num)) (hnet_out_zero (-1)) hsMinus_pm hnet_z_minus with
    ⟨B₀, hB₀z, hB₀M, hB₀F2⟩
  refine ⟨S, B, B₀, ?_, ?_, hBM, hBF2, hB₀M, hB₀F2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hBz 0]; decide
    · rw [hBz 1]; decide
    · rw [hBz 2]; decide
    · rw [hBz 3]; decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hB₀z 0]; decide
    · rw [hB₀z 1]; decide
    · rw [hB₀z 2]; decide
    · rw [hB₀z 3]; decide

/-! ### Bad `6`-Edge-Cut Extraction on Cyclically `6`-Edge-Connected Cubic Graphs -/

private lemma cutEdges_compl_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (U : Finset V) :
    cutEdges G (Finset.univ \ U) = cutEdges G U := by
  ext e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  exact or_comm

private lemma small_cut_trivial_of_cyclicallySixConnected
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    {U : Finset V} (hle3 : (cutEdges G U).card ≤ 3) :
    U.card ≤ 1 ∨ (Finset.univ \ U).card ≤ 1 := by
  by_cases hcycU : ContainsCycleIn G U
  · by_cases hcycUc : ContainsCycleIn G (Finset.univ \ U)
    · have hge6 := hcyc6 U hcycU hcycUc
      omega
    · right
      by_cases hemp : Finset.univ \ U = ∅
      · rw [hemp, Finset.card_empty]; omega
      · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
        have hint_lt : (internalEdges G (Finset.univ \ U)).card < (Finset.univ \ U).card := by
          by_contra hge
          exact hcycUc (exists_short_closedTrailIn_of_card_le_internalEdges
            hcubic.1 hne (by omega)).choose_spec.2.2.2
        have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic (Finset.univ \ U)
        rw [cutEdges_compl_eq] at h3
        omega
  · left
    by_cases hemp : U = ∅
    · rw [hemp, Finset.card_empty]; omega
    · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
      have hint_lt : (internalEdges G U).card < U.card := by
        by_contra hge
        exact hcycU (exists_short_closedTrailIn_of_card_le_internalEdges
          hcubic.1 hne (by omega)).choose_spec.2.2.2
      have h3 := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic U
      omega

/-- **Bad `6`-Edge-Cut Extraction Lemma (Mazzuoccolo–Steffen 2017, Claims 3.1–3.5)**:
in a bridgeless loopless cubic graph `G` with `IsCyclicallyKEdgeConnected G 6`, if `B* ⊆ V`
satisfies the two `(M, F₂)` flow-partition cut inequalities with `(Z ∩ B*).card = 2`,
`(Z \ B*).card = 2`, `z 0 ∉ B*`, and `¬ HasNowhereZeroIntFlow G 5`, then there exists a normalized
`6`-edge cut `X ⊆ V` satisfying `(cutEdges G X).card = 6`, `(cutEdges G X ∩ M).card = 4`,
`(cutEdges G X ∩ F₂).card = 2`, `cutEdges G X ⊆ H`, and `X ∩ Z = Z \ B*`. -/
theorem exists_bad_sixCut_of_not_fiveFlow
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hcyc6 : IsCyclicallyKEdgeConnected G 6)
    (S : OddFourSetup G)
    {B : Finset V}
    (hZB_card : (S.Z ∩ B).card = 2)
    (hZnotB_card : (S.Z \ B).card = 2)
    (hBM : ∀ U : Finset V,
      |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤ ((cutEdges G U ∩ S.M).card : ℤ))
    (hBF2 : ∀ U : Finset V,
      |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| ≤
        ((cutEdges G U ∩ S.F2).card : ℤ) +
        |((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)|)
    (hno5 : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ X : Finset V,
      (cutEdges G X).card = 6 ∧
      (cutEdges G X ∩ S.M).card = 4 ∧
      (cutEdges G X ∩ S.F2).card = 2 ∧
      cutEdges G X ⊆ S.H ∧
      X ∩ S.Z = S.Z \ B := by
  have hfail : ∃ U : Finset V,
      (3 : ℤ) * ((cutEdges G U).card : ℤ) <
        (5 : ℤ) * |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)| := by
    by_contra hall
    push Not at hall
    exact hno5 ((cubic_hasNowhereZeroIntFlow_five_iff_balancedSignPartition hcubic).mpr ⟨B, hall⟩)
  rcases hfail with ⟨U, hU_gt⟩
  -- At `U = univ`, `|B.card - (univ \ B).card| ≤ 0`, so `B.card = (univ \ B).card`
  have hB_half : (B.card : ℤ) = ((Finset.univ \ B).card : ℤ) := by
    have huniv := hBM Finset.univ
    have hcut_univ : cutEdges G Finset.univ = ∅ := by ext e; simp [cutEdges, outCutEdges, inCutEdges]
    have hi : Finset.univ ∩ B = B := Finset.univ_inter B
    rw [hcut_univ, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, hi] at huniv
    rw [abs_le] at huniv
    linarith
  set d := (cutEdges G U).card
  set c₁ := (cutEdges G U ∩ S.M).card
  set c₂ := (cutEdges G U ∩ S.F2).card
  set kZ : ℤ := |((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)|
  set qZ : ℤ := |((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)|
  have hk_nonneg : 0 ≤ kZ := abs_nonneg _
  have hq_nonneg : 0 ≤ qZ := abs_nonneg _
  have hk_le_c1 : kZ ≤ (c₁ : ℤ) := hBM U
  have hk_le_c2_q : kZ ≤ (c₂ : ℤ) + qZ := hBF2 U
  have hc12_le_d : c₁ + c₂ ≤ d := by
    have hdisj : Disjoint (cutEdges G U ∩ S.M) (cutEdges G U ∩ S.F2) :=
      S.disjoint_M_F2.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have huB_le : (U ∩ S.Z ∩ B).card ≤ 2 := by
    rw [← hZB_card]
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hunB_le : ((U ∩ S.Z) \ B).card ≤ 2 := by
    rw [← hZnotB_card]
    refine Finset.card_le_card fun v hv => ?_
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hq_le2 : qZ ≤ 2 := by
    dsimp [qZ]
    rw [abs_le]
    have h1 : ((U ∩ S.Z ∩ B).card : ℤ) ≤ 2 := by exact_mod_cast huB_le
    have h2 : (((U ∩ S.Z) \ B).card : ℤ) ≤ 2 := by exact_mod_cast hunB_le
    have h3 : (0 : ℤ) ≤ ((U ∩ S.Z ∩ B).card : ℤ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (((U ∩ S.Z) \ B).card : ℤ) := Nat.cast_nonneg _
    constructor <;> linarith
  -- Parity: `kZ + d` is even!
  have heven_kd : ∃ m : ℤ, kZ + (d : ℤ) = 2 * m := by
    rcases even_card_add_cutEdges_of_isLooplessCubic hcubic U with ⟨r, hr⟩
    have hU_split : U.card = (U ∩ B).card + (U \ B).card := by
      have hp : (U \ B) ∪ (U ∩ B) = U := Finset.sdiff_union_inter U B
      have hd : Disjoint (U \ B) (U ∩ B) := Finset.disjoint_sdiff_inter U B
      conv_lhs => rw [← hp]
      rw [Finset.card_union_of_disjoint hd, add_comm]
    have hrZ : (U.card : ℤ) + (d : ℤ) = 2 * (r : ℤ) := by
      have : U.card + d = 2 * r := by omega
      exact_mod_cast this
    have hUSZ : (U.card : ℤ) = ((U ∩ B).card : ℤ) + ((U \ B).card : ℤ) := by
      exact_mod_cast hU_split
    dsimp [kZ]
    rcases le_or_gt 0 (((U ∩ B).card : ℤ) - ((U \ B).card : ℤ)) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact ⟨(r : ℤ) - ((U \ B).card : ℤ), by linarith⟩
    · rw [abs_of_neg h0]
      exact ⟨(r : ℤ) - ((U ∩ B).card : ℤ), by linarith⟩
  -- Rule out `d ≤ 3`
  have hd_ge4 : 4 ≤ d := by
    by_contra hlt4
    have hle3 : d ≤ 3 := by omega
    have hd_ne1 : d ≠ 1 := by
      intro h1
      rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
      have hc₀ := (mem_cutEdges_iff G U e₀).mp (he₀ ▸ Finset.mem_singleton_self e₀)
      rcases hbr U e₀ hc₀ with ⟨e₁, hne, hc₁⟩
      have hm₁ := (mem_cutEdges_iff G U e₁).mpr hc₁
      rw [he₀, Finset.mem_singleton] at hm₁
      exact hne hm₁
    have hk_le1 : kZ ≤ 1 := by
      rcases small_cut_trivial_of_cyclicallySixConnected hcubic hcyc6 hle3 with hU1 | hUc1
      · have hU_split : U.card = (U ∩ B).card + (U \ B).card := by
          conv_lhs => rw [← Finset.sdiff_union_inter U B]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter U B), add_comm]
        dsimp [kZ]; rw [abs_le]
        have : ((U ∩ B).card : ℤ) + ((U \ B).card : ℤ) ≤ 1 := by exact_mod_cast (hU_split ▸ hU1)
        have h1 : (0 : ℤ) ≤ ((U ∩ B).card : ℤ) := Nat.cast_nonneg _
        have h2 : (0 : ℤ) ≤ ((U \ B).card : ℤ) := Nat.cast_nonneg _
        constructor <;> linarith
      · -- Complement equality: `(U ∩ B) - (U \ B) = -(((univ \ U) ∩ B) - ((univ \ U) \ B))`
        have hB_part : B.card = (U ∩ B).card + ((Finset.univ \ U) ∩ B).card := by
          have hp : (U ∩ B) ∪ ((Finset.univ \ U) ∩ B) = B := by
            ext v; by_cases hv : v ∈ U <;> simp [hv]
          have hd : Disjoint (U ∩ B) ((Finset.univ \ U) ∩ B) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
          conv_lhs => rw [← hp]
          rw [Finset.card_union_of_disjoint hd]
        have hnB_part : (Finset.univ \ B).card =
            (U \ B).card + ((Finset.univ \ U) \ B).card := by
          have hp : (U \ B) ∪ ((Finset.univ \ U) \ B) = Finset.univ \ B := by
            ext v; by_cases hv : v ∈ U <;> simp [hv]
          have hd : Disjoint (U \ B) ((Finset.univ \ U) \ B) := by
            rw [Finset.disjoint_left]
            intro v h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
          conv_lhs => rw [← hp]
          rw [Finset.card_union_of_disjoint hd]
        have hB_partZ : (B.card : ℤ) =
            ((U ∩ B).card : ℤ) + (((Finset.univ \ U) ∩ B).card : ℤ) := by exact_mod_cast hB_part
        have hnB_partZ : ((Finset.univ \ B).card : ℤ) =
            ((U \ B).card : ℤ) + (((Finset.univ \ U) \ B).card : ℤ) := by exact_mod_cast hnB_part
        have hUc_split : (Finset.univ \ U).card =
            ((Finset.univ \ U) ∩ B).card + ((Finset.univ \ U) \ B).card := by
          conv_lhs => rw [← Finset.sdiff_union_inter (Finset.univ \ U) B]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ B), add_comm]
        have hUc_le1 :
            (((Finset.univ \ U) ∩ B).card : ℤ) + (((Finset.univ \ U) \ B).card : ℤ) ≤ 1 := by
          exact_mod_cast (hUc_split ▸ hUc1)
        have h1 : (0 : ℤ) ≤ (((Finset.univ \ U) ∩ B).card : ℤ) := Nat.cast_nonneg _
        have h2 : (0 : ℤ) ≤ (((Finset.univ \ U) \ B).card : ℤ) := Nat.cast_nonneg _
        dsimp [kZ]; rw [abs_le]
        constructor <;> linarith
    rcases heven_kd with ⟨m, hm⟩
    have hd_le3Z : (d : ℤ) ≤ 3 := by exact_mod_cast hle3
    have hd_ne1Z : (d : ℤ) ≠ 1 := by exact_mod_cast hd_ne1
    have hd_nonnegZ : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
    change (3 : ℤ) * (d : ℤ) < 5 * kZ at hU_gt
    omega
  -- Now `d ≥ 4` and all 7 integer constraints force `(d, kZ, c₁, c₂, qZ) = (6, 4, 4, 2, 2)`!
  rcases heven_kd with ⟨m, hm⟩
  have hd_ge4Z : (4 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_ge4
  have hc12_le_dZ : (c₁ : ℤ) + (c₂ : ℤ) ≤ (d : ℤ) := by exact_mod_cast hc12_le_d
  have hc1_nonnegZ : (0 : ℤ) ≤ (c₁ : ℤ) := Nat.cast_nonneg _
  have hc2_nonnegZ : (0 : ℤ) ≤ (c₂ : ℤ) := Nat.cast_nonneg _
  change (3 : ℤ) * (d : ℤ) < 5 * kZ at hU_gt
  have h2k : 2 * kZ ≤ (d : ℤ) + 2 := by linarith
  have h5m : 4 * (d : ℤ) + 1 ≤ 5 * m := by linarith
  have h4m : 4 * m ≤ 3 * (d : ℤ) + 2 := by linarith
  have hd_le6Z : (d : ℤ) ≤ 6 := by linarith
  have hd_le6 : d ≤ 6 := by exact_mod_cast hd_le6Z
  have hd_cases : d = 4 ∨ d = 5 ∨ d = 6 := by omega
  have hd6 : d = 6 := by
    rcases hd_cases with hd | hd | hd
    · exfalso; rw [hd] at h5m h4m; norm_num at h5m h4m; omega
    · exfalso; rw [hd] at h5m h4m; norm_num at h5m h4m; omega
    · exact hd
  have hd6Z : (d : ℤ) = 6 := by exact_mod_cast hd6
  have hm5 : m = 5 := by rw [hd6Z] at h5m h4m; omega
  have hk4 : kZ = 4 := by linarith
  have hc1_4 : c₁ = 4 := by omega
  have hc2_2 : c₂ = 2 := by omega
  have hqZ_2 : qZ = 2 := by omega
  have hvals : d = 6 ∧ c₁ = 4 ∧ c₂ = 2 ∧ qZ = 2 := ⟨hd6, hc1_4, hc2_2, hqZ_2⟩
  -- From `qZ = 2`, either `U ∩ Z = Z ∩ B` or `U ∩ Z = Z \ B`
  have hUZ_cases : U ∩ S.Z = S.Z ∩ B ∨ U ∩ S.Z = S.Z \ B := by
    have hq2 := hvals.2.2.2
    dsimp [qZ] at hq2
    have hpartUZ : ((U ∩ S.Z) \ B) ∪ (U ∩ S.Z ∩ B) = U ∩ S.Z :=
      Finset.sdiff_union_inter (U ∩ S.Z) B
    rcases le_or_gt 0 (((U ∩ S.Z ∩ B).card : ℤ) - (((U ∩ S.Z) \ B).card : ℤ)) with h0 | h0
    · rw [abs_of_nonneg h0] at hq2
      have hc : (U ∩ S.Z ∩ B).card = 2 ∧ ((U ∩ S.Z) \ B).card = 0 := by omega
      left
      have hemp : (U ∩ S.Z) \ B = ∅ := Finset.card_eq_zero.mp hc.2
      rw [← hpartUZ, hemp, Finset.empty_union]
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hZB_card, hc.1])
      simp only [Finset.mem_inter] at hv ⊢
      exact ⟨hv.1.2, hv.2⟩
    · rw [abs_of_neg h0] at hq2
      have hc : ((U ∩ S.Z) \ B).card = 2 ∧ (U ∩ S.Z ∩ B).card = 0 := by omega
      right
      have hemp : U ∩ S.Z ∩ B = ∅ := Finset.card_eq_zero.mp hc.2
      rw [← hpartUZ, hemp, Finset.union_empty]
      refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [hZnotB_card, hc.1])
      simp only [Finset.mem_sdiff, Finset.mem_inter] at hv ⊢
      exact ⟨hv.1.2, hv.2⟩
  -- Normalize `X := U` if `U ∩ Z = Z \ B`, else `X := Finset.univ \ U`
  have hsubH_of : ∀ W : Finset V,
      (cutEdges G W).card = 6 →
      (cutEdges G W ∩ S.M).card = 4 →
      (cutEdges G W ∩ S.F2).card = 2 →
      cutEdges G W ⊆ S.H := by
    intro W hd6 hm4 hf2
    have hdisj : Disjoint (cutEdges G W ∩ S.M) (cutEdges G W ∩ S.F2) :=
      S.disjoint_M_F2.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion_eq : (cutEdges G W ∩ S.M) ∪ (cutEdges G W ∩ S.F2) = cutEdges G W := by
      refine Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) ?_
      rw [Finset.card_union_of_disjoint hdisj, hm4, hf2, hd6]
    rw [← hunion_eq]
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h1).2
    · exact Finset.mem_union_right _ (Finset.mem_inter.mp h2).2
  rcases hUZ_cases with hZB | hZnB
  · refine ⟨Finset.univ \ U, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cutEdges_compl_eq]; exact hvals.1
    · rw [cutEdges_compl_eq]; exact hvals.2.1
    · rw [cutEdges_compl_eq]; exact hvals.2.2.1
    · rw [cutEdges_compl_eq]; exact hsubH_of U hvals.1 hvals.2.1 hvals.2.2.1
    · ext v
      by_cases hvZ : v ∈ S.Z
      · by_cases hvU : v ∈ U
        · have hvZB : v ∈ S.Z ∩ B := hZB ▸ Finset.mem_inter.mpr ⟨hvU, hvZ⟩
          have hvB : v ∈ B := (Finset.mem_inter.mp hvZB).2
          simp [hvZ, hvU, hvB]
        · have hnotZB : v ∉ S.Z ∩ B := fun hm => hvU (Finset.mem_inter.mp (hZB.symm ▸ hm)).1
          have hnotB : v ∉ B := fun hb => hnotZB (Finset.mem_inter.mpr ⟨hvZ, hb⟩)
          simp [hvZ, hvU, hnotB]
      · simp [hvZ]
  · exact ⟨U, hvals.1, hvals.2.1, hvals.2.2.1,
      hsubH_of U hvals.1 hvals.2.1 hvals.2.2.1, hZnB⟩

end TruthMines.TutteFiveFlowConjecture
