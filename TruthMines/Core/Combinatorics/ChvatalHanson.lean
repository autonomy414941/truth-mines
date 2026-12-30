module

public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Chvátal–Hanson Theorem on Maximum Edges under Degree and Matching Bounds

For any finite `2`-uniform pair family (or `SimpleGraph`) with maximum vertex degree at most `D`
and matching number at most `q`, Chvátal and Hanson (1976, *Degrees and matchings*, J. Combin.
Theory Ser. B 20, 128–138) proved that the number of edges is at most
`chvatalHanson D q = D * q + (D / 2) * (q / ((D + 1) / 2))`.

We derive the theorem from Mathlib's `SimpleGraph.exists_isTutteViolator` via the Tutte–Berge
join `G ∨ K_{n - 2(q + 1)}` and a component-wise cut/clique inequality.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Combinatorics.ChvatalHanson

open scoped BigOperators

/-- The Chvátal–Hanson extremal edge function
`C(D, q) = D * q + ⌊D / 2⌋ * ⌊q / ⌈D / 2⌉⌋`. -/
def chvatalHanson (D q : ℕ) : ℕ :=
  D * q + (D / 2) * (q / ((D + 1) / 2))

/-- A finite hypergraph `E` is a `2`-uniform pair graph if every member has cardinality `2`. -/
def IsPairGraph {α : Type*} (E : Finset (Finset α)) : Prop :=
  ∀ e ∈ E, e.card = 2

/-- A family `M` of sets is a matching if its members are pairwise disjoint. -/
def IsPairMatching {α : Type*} (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- Vertex degree in a `2`-uniform pair family `E`. -/
def pairVertexDeg {α : Type*} [DecidableEq α] (E : Finset (Finset α)) (x : α) : ℕ :=
  (E.filter (fun e => x ∈ e)).card

private lemma component_edge_bound {D c e_in : ℕ}
    (hdeg : 2 * e_in ≤ D * c) (hcliq : 2 * e_in ≤ c * (c - 1)) :
    e_in ≤ D * (c / 2) + (if (D + 1) / 2 ≤ c / 2 then D / 2 else 0) := by
  split_ifs with hbig
  · have hc_split : c ≤ 2 * (c / 2) + 1 := by omega
    have h1 : 2 * e_in ≤ D * (2 * (c / 2) + 1) :=
      hdeg.trans (Nat.mul_le_mul_left D hc_split)
    have h2 : D * (2 * (c / 2) + 1) = 2 * (D * (c / 2)) + D := by ring
    rw [h2] at h1
    omega
  · rw [Nat.add_zero]
    by_cases heven : c % 2 = 0
    · have hc_eq : c = 2 * (c / 2) := by omega
      rw [hc_eq] at hdeg
      have h2 : D * (2 * (c / 2)) = 2 * (D * (c / 2)) := by ring
      rw [h2] at hdeg
      omega
    · have hc_le_D : c ≤ D := by omega
      have hc1 : c - 1 = 2 * (c / 2) := by omega
      rw [hc1] at hcliq
      have h1 : c * (2 * (c / 2)) ≤ D * (2 * (c / 2)) :=
        Nat.mul_le_mul_right (2 * (c / 2)) hc_le_D
      have h2 : 2 * e_in ≤ 2 * (D * (c / 2)) := by
        calc 2 * e_in ≤ c * (2 * (c / 2)) := hcliq
          _ ≤ D * (2 * (c / 2)) := h1
          _ = 2 * (D * (c / 2)) := by ring
      omega

private lemma sum_inter_card_eq_sum_deg {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (S : Finset α) :
    ∑ e ∈ E, (e ∩ S).card = ∑ x ∈ S, pairVertexDeg E x := by
  calc
    ∑ e ∈ E, (e ∩ S).card
        = ∑ e ∈ E, ∑ x ∈ S, (if x ∈ e then 1 else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ x ∈ S, ∑ e ∈ E, (if x ∈ e then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ S, pairVertexDeg E x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [pairVertexDeg]
          rw [Finset.card_filter]

private lemma card_le_chvatalHanson_of_partition {n D q : ℕ} (hD : 1 ≤ D)
    (E : Finset (Finset (Fin n))) (hPair : IsPairGraph E)
    (hDeg : ∀ v : Fin n, pairVertexDeg E v ≤ D)
    (X : Finset (Fin n)) (comps : Finset (Finset (Fin n)))
    (hCover : ∀ v : Fin n, v ∈ X ∨ ∃ C ∈ comps, v ∈ C)
    (hNoCross : ∀ e ∈ E, ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
      ¬ ((e ∩ C₁).Nonempty ∧ (e ∩ C₂).Nonempty))
    (hDef : X.card + ∑ C ∈ comps, (C.card / 2) ≤ q) :
    E.card ≤ chvatalHanson D q := by
  let E_X := E.filter (fun e => (e ∩ X).Nonempty)
  let E_in : Finset (Fin n) → Finset (Finset (Fin n)) := fun C => E.filter (fun e => e ⊆ C)
  have hSub : E ⊆ E_X ∪ comps.biUnion E_in := by
    intro e he
    by_cases hex : (e ∩ X).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hex⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hex
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hPair e he)
      have huX : u ∉ X := fun h => by
        have : u ∈ ({u, v} : Finset (Fin n)) ∩ X := Finset.mem_inter.mpr ⟨by simp, h⟩
        rw [hex] at this; exact Finset.notMem_empty u this
      have hvX : v ∉ X := fun h => by
        have : v ∈ ({u, v} : Finset (Fin n)) ∩ X := Finset.mem_inter.mpr ⟨by simp, h⟩
        rw [hex] at this; exact Finset.notMem_empty v this
      obtain ⟨C₁, hC₁, huC₁⟩ := (hCover u).resolve_left huX
      obtain ⟨C₂, hC₂, hvC₂⟩ := (hCover v).resolve_left hvX
      have hEqC : C₁ = C₂ := by
        by_contra hne
        exact hNoCross {u, v} he C₁ hC₁ C₂ hC₂ hne
          ⟨⟨u, Finset.mem_inter.mpr ⟨by simp, huC₁⟩⟩,
           ⟨v, Finset.mem_inter.mpr ⟨by simp, hvC₂⟩⟩⟩
      subst hEqC
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C₁, hC₁, ?_⟩)
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hCardSplit : E.card ≤ E_X.card + ∑ C ∈ comps, (E_in C).card := by
    calc
      E.card ≤ (E_X ∪ comps.biUnion E_in).card := Finset.card_le_card hSub
      _ ≤ E_X.card + (comps.biUnion E_in).card := Finset.card_union_le _ _
      _ ≤ E_X.card + ∑ C ∈ comps, (E_in C).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hBoundEX : E_X.card ≤ D * X.card := by
    calc
      E_X.card = ∑ _e ∈ E_X, 1 := by simp
      _ ≤ ∑ e ∈ E_X, (e ∩ X).card :=
          Finset.sum_le_sum fun e he => Finset.card_pos.mpr (Finset.mem_filter.mp he).2
      _ ≤ ∑ e ∈ E, (e ∩ X).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ E)
      _ = ∑ x ∈ X, pairVertexDeg E x := sum_inter_card_eq_sum_deg E X
      _ ≤ ∑ _x ∈ X, D := Finset.sum_le_sum fun x _ => hDeg x
      _ = D * X.card := by simp [Nat.mul_comm]
  have hBoundIn : ∀ C ∈ comps,
      (E_in C).card ≤ D * (C.card / 2) + (if (D + 1) / 2 ≤ C.card / 2 then D / 2 else 0) := by
    intro C _
    have h2deg : 2 * (E_in C).card ≤ D * C.card := by
      calc
        2 * (E_in C).card = ∑ _e ∈ E_in C, 2 := by simp [Nat.mul_comm]
        _ = ∑ e ∈ E_in C, (e ∩ C).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, heC⟩
            rw [Finset.inter_eq_left.mpr heC, hPair e heE]
        _ ≤ ∑ e ∈ E, (e ∩ C).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ E)
        _ = ∑ u ∈ C, pairVertexDeg E u := sum_inter_card_eq_sum_deg E C
        _ ≤ ∑ _u ∈ C, D := Finset.sum_le_sum fun u _ => hDeg u
        _ = D * C.card := by simp [Nat.mul_comm]
    have h2cliq : 2 * (E_in C).card ≤ C.card * (C.card - 1) := by
      have hSubPow : E_in C ⊆ C.powersetCard 2 := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, heC⟩
        exact Finset.mem_powersetCard.mpr ⟨heC, hPair e heE⟩
      have hle : (E_in C).card ≤ C.card.choose 2 := by
        simpa [Finset.card_powersetCard] using Finset.card_le_card hSubPow
      have hch := Nat.descFactorial_eq_factorial_mul_choose C.card 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one] at hch
      have hfac : (2 : ℕ).factorial = 2 := rfl
      rw [hfac] at hch
      nlinarith
    exact component_edge_bound h2deg h2cliq
  let bigComps := comps.filter (fun C => (D + 1) / 2 ≤ C.card / 2)
  have hBigCard : bigComps.card ≤ q / ((D + 1) / 2) := by
    have hd2_pos : 0 < (D + 1) / 2 := by omega
    rw [Nat.le_div_iff_mul_le hd2_pos]
    calc
      bigComps.card * ((D + 1) / 2)
          = ∑ _C ∈ bigComps, ((D + 1) / 2) := by simp
      _ ≤ ∑ C ∈ bigComps, (C.card / 2) :=
          Finset.sum_le_sum fun C hC => (Finset.mem_filter.mp hC).2
      _ ≤ ∑ C ∈ comps, (C.card / 2) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ comps)
      _ ≤ q := le_trans (Nat.le_add_left _ _) hDef
  have hSumIn :
      ∑ C ∈ comps, (E_in C).card ≤ D * (∑ C ∈ comps, (C.card / 2)) + (D / 2) * bigComps.card := by
    calc
      ∑ C ∈ comps, (E_in C).card
          ≤ ∑ C ∈ comps, (D * (C.card / 2) + (if (D + 1) / 2 ≤ C.card / 2 then D / 2 else 0)) :=
          Finset.sum_le_sum hBoundIn
      _ = (∑ C ∈ comps, D * (C.card / 2)) +
          (∑ C ∈ comps, (if (D + 1) / 2 ≤ C.card / 2 then D / 2 else 0)) :=
          Finset.sum_add_distrib
      _ = D * (∑ C ∈ comps, (C.card / 2)) + (D / 2) * bigComps.card := by
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          simp [bigComps, Nat.mul_comm]
  calc
    E.card ≤ E_X.card + ∑ C ∈ comps, (E_in C).card := hCardSplit
    _ ≤ D * X.card + (D * (∑ C ∈ comps, (C.card / 2)) + (D / 2) * bigComps.card) :=
        Nat.add_le_add hBoundEX hSumIn
    _ = D * (X.card + ∑ C ∈ comps, (C.card / 2)) + (D / 2) * bigComps.card := by ring
    _ ≤ D * q + (D / 2) * (q / ((D + 1) / 2)) :=
        Nat.add_le_add (Nat.mul_le_mul_left D hDef) (Nat.mul_le_mul_left (D / 2) hBigCard)
    _ = chvatalHanson D q := rfl

private lemma card_le_chvatalHanson_fin {n : ℕ} (D q : ℕ)
    (E' : Finset (Finset (Fin n))) (hPair' : IsPairGraph E')
    (hDeg' : ∀ v : Fin n, pairVertexDeg E' v ≤ D)
    (hMatch' : ∀ M ⊆ E', IsPairMatching M → M.card ≤ q)
    (hn : 2 * (q + 1) ≤ n) :
    E'.card ≤ chvatalHanson D q := by
  classical
  by_cases hD0 : D = 0
  · subst hD0
    have hEmpty : E' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨u, _, _, rfl⟩ := Finset.card_eq_two.mp (hPair' e he)
      have hpos : 1 ≤ pairVertexDeg E' u :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨he, by simp⟩⟩
      have h0 := hDeg' u
      omega
    simp [hEmpty, chvatalHanson]
  have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
  let d : ℕ := n - 2 * (q + 1)
  let W := Fin n ⊕ Fin d
  let G_star : SimpleGraph W :=
    { Adj := fun a b => a ≠ b ∧
        match a, b with
        | Sum.inl i, Sum.inl j => ({i, j} : Finset (Fin n)) ∈ E'
        | _, _ => True
      symm := ⟨fun a b ⟨hne, h⟩ => by
        refine ⟨hne.symm, ?_⟩
        cases a <;> cases b <;> simp_all [Finset.pair_comm]⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hEvenW : Even (Nat.card W) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact ⟨n - (q + 1), by omega⟩
  have hNoPM : ∀ M : G_star.Subgraph, ¬ M.IsPerfectMatching := by
    intro M hPM
    have hSpan : ∀ w : W, w ∈ M.verts := fun w => hPM.2 w
    let mate : W → W := fun w => (hPM.1 (hSpan w)).choose
    have hMateAdj : ∀ w : W, M.Adj w (mate w) := fun w => (hPM.1 (hSpan w)).choose_spec.1
    have hMateUniq : ∀ (w y : W), M.Adj w y → y = mate w :=
      fun w y h => (hPM.1 (hSpan w)).choose_spec.2 y h
    have hMateInvol : Function.Involutive mate := by
      intro w
      exact (hMateUniq (mate w) w (M.adj_symm (hMateAdj w))).symm
    have hMateInj : Function.Injective mate := hMateInvol.injective
    have hMateG : ∀ w : W, G_star.Adj w (mate w) := fun w => M.adj_sub (hMateAdj w)
    let isOut : Fin n → Prop := fun i => ∃ k : Fin d, mate (Sum.inl i) = Sum.inr k
    let B_out : Finset (Fin n) := Finset.univ.filter isOut
    let A_in : Finset (Fin n) := Finset.univ.filter (fun i => ¬ isOut i)
    have hPartAB : A_in.card + B_out.card = n := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) isOut
      rw [Finset.card_univ, Fintype.card_fin] at h
      dsimp only [A_in, B_out]
      omega
    have hBout_le : B_out.card ≤ d := by
      let toD : Fin n → Fin d → Prop := fun i k => mate (Sum.inl i) = Sum.inr k
      have hInjB : ∀ x ∈ B_out, ∃ k ∈ (Finset.univ : Finset (Fin d)), mate (Sum.inl x) = Sum.inr k := by
        intro x hx
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hx).2
        exact ⟨k, Finset.mem_univ k, hk⟩
      choose f_out _ hf_eq using fun (x : {x // x ∈ B_out}) => hInjB x.1 x.2
      have hfInj : Function.Injective f_out := by
        intro x₁ x₂ hfeq
        have h1 := hf_eq x₁
        have h2 := hf_eq x₂
        rw [hfeq] at h1
        have := Sum.inl.inj (hMateInj (h1.trans h2.symm))
        exact Subtype.ext this
      have := Fintype.card_le_of_injective f_out hfInj
      simpa [Fintype.card_coe, Fintype.card_fin] using this
    have hAin_ge : 2 * (q + 1) ≤ A_in.card := by omega
    let tau : Fin n → Fin n := fun i =>
      match mate (Sum.inl i) with
      | Sum.inl j => j
      | Sum.inr _ => i
    have hTauSpec : ∀ i ∈ A_in, mate (Sum.inl i) = Sum.inl (tau i) := by
      intro i hi
      have hnot : ¬ isOut i := (Finset.mem_filter.mp hi).2
      dsimp [tau]
      cases hEq : mate (Sum.inl i) with
      | inl j => rfl
      | inr k => exfalso; exact hnot ⟨k, hEq⟩
    have hTauMemE : ∀ i ∈ A_in, ({i, tau i} : Finset (Fin n)) ∈ E' := by
      intro i hi
      have hG := hMateG (Sum.inl i)
      rw [hTauSpec i hi] at hG
      exact hG.2
    have hTauInvol : ∀ i ∈ A_in, tau (tau i) = i := by
      intro i hi
      have h1 := hTauSpec i hi
      have h2 : mate (Sum.inl (tau i)) = Sum.inl i := by
        rw [← h1, hMateInvol]
      dsimp [tau]
      rw [h2]
    let M_all : Finset (Finset (Fin n)) := A_in.image (fun i => ({i, tau i} : Finset (Fin n)))
    have hM_sub : M_all ⊆ E' := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      exact hTauMemE i hi
    have hM_disj : IsPairMatching M_all := by
      intro e₁ he₁ e₂ he₂ hne
      change Disjoint e₁ e₂
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp he₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, hi₂, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      have hEqPair : ({i₁, tau i₁} : Finset (Fin n)) = {i₂, tau i₂} := by
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
        · subst h; rfl
        · rw [h, hTauInvol i₂ hi₂, Finset.pair_comm]
        · subst h; rw [hTauInvol i₁ hi₁, Finset.pair_comm]
        · have : tau (tau i₁) = tau (tau i₂) := congrArg tau h
          rw [hTauInvol i₁ hi₁, hTauInvol i₂ hi₂] at this
          subst this; rfl
      exact hne hEqPair
    have hAin_sub : A_in ⊆ M_all.biUnion id := by
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨{i, tau i}, Finset.mem_image.mpr ⟨i, hi, rfl⟩, by simp⟩
    have hMall_card : 2 * (q + 1) ≤ 2 * M_all.card := by
      calc
        2 * (q + 1) ≤ A_in.card := hAin_ge
        _ ≤ (M_all.biUnion id).card := Finset.card_le_card hAin_sub
        _ ≤ ∑ e ∈ M_all, e.card := Finset.card_biUnion_le
        _ = ∑ _e ∈ M_all, 2 := Finset.sum_congr rfl fun e he => hPair' e (hM_sub he)
        _ = 2 * M_all.card := by simp [Nat.mul_comm]
    have hle_q := hMatch' M_all hM_sub hM_disj
    omega
  obtain ⟨U_star, hViol⟩ := G_star.exists_isTutteViolator hNoPM hEvenW
  dsimp [SimpleGraph.IsTutteViolator] at hViol
  let H_sub := (⊤ : G_star.Subgraph).deleteVerts U_star
  change U_star.ncard < H_sub.coe.oddComponents.ncard at hViol
  -- Every vertex in Fin d must belong to U_star
  have hRightInU : ∀ k : Fin d, Sum.inr k ∈ U_star := by
    intro k
    by_contra hk_not
    have hw₀_mem : (Sum.inr k : W) ∈ H_sub.verts := by
      simp [H_sub, SimpleGraph.Subgraph.deleteVerts, hk_not]
    let w₀ : H_sub.verts := ⟨Sum.inr k, hw₀_mem⟩
    have hAllEq : ∀ K : H_sub.coe.ConnectedComponent, K = H_sub.coe.connectedComponentMk w₀ := by
      intro K
      refine K.ind fun z => ?_
      apply SimpleGraph.ConnectedComponent.sound
      by_cases hzw : z = w₀
      · subst hzw; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable ?_
        have hzne : z.1 ≠ w₀.1 := fun h => hzw (Subtype.ext h)
        have hGadj : G_star.Adj z.1 w₀.1 := by
          refine ⟨hzne, ?_⟩
          cases hzv : z.1 <;> simp [w₀]
        exact (H_sub.coe_adj z w₀).mpr ((SimpleGraph.Subgraph.deleteVerts_adj).mpr
          ⟨trivial, z.2.2, trivial, w₀.2.2, hGadj⟩)
    have hSubSingle : H_sub.coe.oddComponents ⊆ {H_sub.coe.connectedComponentMk w₀} := by
      intro K _; exact Set.mem_singleton_iff.mpr (hAllEq K)
    have hOddLe1 : H_sub.coe.oddComponents.ncard ≤ 1 := by
      calc
        H_sub.coe.oddComponents.ncard
            ≤ ({H_sub.coe.connectedComponentMk w₀} : Set H_sub.coe.ConnectedComponent).ncard :=
            Set.ncard_le_ncard hSubSingle (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    have hU0 : U_star.ncard = 0 := by omega
    have hUempty : U_star = ∅ := (Set.ncard_eq_zero (s := U_star)).mp hU0
    have hOddEq1 : H_sub.coe.oddComponents.ncard = 1 := by omega
    have hOddCard : Odd (Nat.card H_sub.verts) := by
      rw [← H_sub.coe.odd_ncard_oddComponents, hOddEq1]
      exact odd_one
    have hVertsUniv : H_sub.verts = Set.univ := by
      ext z; simp [H_sub, hUempty]
    have hNatEq : Nat.card H_sub.verts = Nat.card W := by
      rw [Nat.card_coe_set_eq, hVertsUniv, Set.ncard_univ]
    rw [hNatEq] at hOddCard
    exact (Nat.not_odd_iff_even.mpr hEvenW) hOddCard
  -- Project U_star and components of H_sub.coe onto Fin n
  let X : Finset (Fin n) := Finset.univ.filter (fun i => Sum.inl i ∈ U_star)
  have hU_card : U_star.ncard = X.card + d := by
    rw [Set.ncard_eq_toFinset_card']
    have hEqFin : U_star.toFinset =
        (X.image Sum.inl) ∪ ((Finset.univ : Finset (Fin d)).image Sum.inr) := by
      ext w
      simp only [Set.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, X, Finset.mem_filter]
      cases w with
      | inl i =>
          constructor
          · intro hi; exact Or.inl ⟨i, hi, rfl⟩
          · rintro (⟨a, ha, hEq⟩ | ⟨a, hEq⟩)
            · cases hEq; exact ha
            · cases hEq
      | inr k =>
          constructor
          · intro _; exact Or.inr ⟨k, rfl⟩
          · intro _; exact hRightInU k
    have hDisjLR : Disjoint (X.image (Sum.inl : Fin n → W))
        ((Finset.univ : Finset (Fin d)).image (Sum.inr : Fin d → W)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨k, _, hk⟩
      cases hk
    rw [hEqFin, Finset.card_union_of_disjoint hDisjLR,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin]
  have hInlMem : ∀ i : Fin n, i ∉ X ↔ (Sum.inl i : W) ∈ H_sub.verts := by
    intro i
    simp [X, H_sub, SimpleGraph.Subgraph.deleteVerts]
  let compSet : H_sub.coe.ConnectedComponent → Finset (Fin n) := fun K =>
    Finset.univ.filter (fun i => ∃ hi : (Sum.inl i : W) ∈ H_sub.verts,
      H_sub.coe.connectedComponentMk ⟨Sum.inl i, hi⟩ = K)
  have hCompCard : ∀ K : H_sub.coe.ConnectedComponent, (compSet K).card = K.supp.ncard := by
    intro K
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun i hi => ⟨Sum.inl i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hiH, hEqK⟩
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff, hEqK]
    · intro i₁ _ i₂ _ hEq
      exact Sum.inl.inj (congrArg Subtype.val hEq)
    · intro z hz
      have hzK : H_sub.coe.connectedComponentMk z = K := by
        simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using Set.mem_toFinset.mp hz
      rcases z with ⟨w, hw⟩
      cases w with
      | inl i =>
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨hw, hzK⟩⟩, rfl⟩
      | inr k =>
          exfalso
          exact hw.2 (hRightInU k)
  have hCompNonempty : ∀ K : H_sub.coe.ConnectedComponent, (compSet K).Nonempty := by
    intro K
    rw [← Finset.card_pos, hCompCard K]
    exact (Set.ncard_pos).mpr K.nonempty_supp
  have hCompInj : Function.Injective compSet := by
    intro K₁ K₂ hEq
    obtain ⟨i, hi1⟩ := hCompNonempty K₁
    have hi2 : i ∈ compSet K₂ := hEq ▸ hi1
    rcases (Finset.mem_filter.mp hi1).2 with ⟨h1, hK1⟩
    rcases (Finset.mem_filter.mp hi2).2 with ⟨_, hK2⟩
    exact hK1.symm.trans hK2
  let comps : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset H_sub.coe.ConnectedComponent).image compSet
  have hDisjComps : (comps : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    change Disjoint C₁ C₂
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨K₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨K₂, _, rfl⟩
    rcases (Finset.mem_filter.mp hi1).2 with ⟨_, hK1⟩
    rcases (Finset.mem_filter.mp hi2).2 with ⟨_, hK2⟩
    exact hne (congrArg compSet (hK1.symm.trans hK2))
  have hDisjCX : ∀ C ∈ comps, Disjoint C X := by
    intro C hC
    rw [Finset.disjoint_left]
    intro i hiC hiX
    rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
    rcases (Finset.mem_filter.mp hiC).2 with ⟨hiH, _⟩
    exact ((hInlMem i).mpr hiH) hiX
  have hCover : ∀ v : Fin n, v ∈ X ∨ ∃ C ∈ comps, v ∈ C := by
    intro v
    by_cases hvX : v ∈ X
    · exact Or.inl hvX
    · right
      have hvH : (Sum.inl v : W) ∈ H_sub.verts := (hInlMem v).mp hvX
      let K := H_sub.coe.connectedComponentMk ⟨Sum.inl v, hvH⟩
      refine ⟨compSet K, Finset.mem_image.mpr ⟨K, Finset.mem_univ K, rfl⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨hvH, rfl⟩⟩
  have hNoCross : ∀ e ∈ E', ∀ C₁ ∈ comps, ∀ C₂ ∈ comps, C₁ ≠ C₂ →
      ¬ ((e ∩ C₁).Nonempty ∧ (e ∩ C₂).Nonempty) := by
    intro e he C₁ hC₁ C₂ hC₂ hne ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    rcases Finset.mem_inter.mp hu with ⟨hue, huC₁⟩
    rcases Finset.mem_inter.mp hv with ⟨hve, hvC₂⟩
    rcases Finset.mem_image.mp hC₁ with ⟨K₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨K₂, _, rfl⟩
    rcases (Finset.mem_filter.mp huC₁).2 with ⟨huH, hK₁⟩
    rcases (Finset.mem_filter.mp hvC₂).2 with ⟨hvH, hK₂⟩
    by_cases huv : u = v
    · subst huv
      exact hne (congrArg compSet (hK₁.symm.trans hK₂))
    · have he_eq : e = {u, v} := by
        obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (hPair' e he)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hue hve
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact (huv rfl).elim
        · rfl
        · exact Finset.pair_comm _ _
        · exact (huv rfl).elim
      rw [he_eq] at he
      have hGadj : G_star.Adj (Sum.inl u) (Sum.inl v) :=
        ⟨fun h => huv (Sum.inl.inj h), he⟩
      have hHadj : H_sub.coe.Adj ⟨Sum.inl u, huH⟩ ⟨Sum.inl v, hvH⟩ :=
        (H_sub.coe_adj _ _).mpr ((SimpleGraph.Subgraph.deleteVerts_adj).mpr
          ⟨trivial, huH.2, trivial, hvH.2, hGadj⟩)
      have hKeq : K₁ = K₂ := by
        rw [← hK₁, ← hK₂]
        exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hHadj)
      exact hne (congrArg compSet hKeq)
  -- Establish X.card + ∑ C ∈ comps, (C.card / 2) ≤ q from hViol
  have hSumComps : X.card + ∑ C ∈ comps, C.card = n := by
    have hUnionEq : X ∪ comps.biUnion id = (Finset.univ : Finset (Fin n)) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact hCover v
    have hDisjUX : Disjoint X (comps.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro C hC; exact (hDisjCX C hC).symm
    have h1 := congrArg Finset.card hUnionEq
    rw [Finset.card_union_of_disjoint hDisjUX, Finset.card_biUnion hDisjComps,
      Finset.card_univ, Fintype.card_fin] at h1
    simpa [id_eq] using h1
  let oddFin : Finset H_sub.coe.ConnectedComponent :=
    Finset.univ.filter (fun K => Odd (compSet K).card)
  have hOddCount : H_sub.coe.oddComponents.ncard = oddFin.card := by
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext K
    simp [SimpleGraph.oddComponents, oddFin, hCompCard K]
  have hParitySum :
      ∑ C ∈ comps, C.card = oddFin.card + 2 * ∑ C ∈ comps, (C.card / 2) := by
    rw [Finset.sum_image (fun K₁ _ K₂ _ h => hCompInj h),
        Finset.sum_image (fun K₁ _ K₂ _ h => hCompInj h)]
    have hPoint : ∀ K : H_sub.coe.ConnectedComponent,
        (compSet K).card = (if Odd (compSet K).card then 1 else 0) + 2 * ((compSet K).card / 2) := by
      intro K
      split_ifs with hodd
      · rcases hodd with ⟨m, hm⟩
        omega
      · rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨m, hm⟩
        omega
    calc
      ∑ K : H_sub.coe.ConnectedComponent, (compSet K).card
          = ∑ K : H_sub.coe.ConnectedComponent,
              ((if Odd (compSet K).card then 1 else 0) + 2 * ((compSet K).card / 2)) :=
            Finset.sum_congr rfl fun K _ => hPoint K
      _ = (∑ K : H_sub.coe.ConnectedComponent, (if Odd (compSet K).card then 1 else 0)) +
          2 * ∑ K : H_sub.coe.ConnectedComponent, ((compSet K).card / 2) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = oddFin.card + 2 * ∑ K : H_sub.coe.ConnectedComponent, ((compSet K).card / 2) := by
            rw [← Finset.sum_filter]
            simp [oddFin]
  rw [hU_card, hOddCount] at hViol
  have hDef : X.card + ∑ C ∈ comps, (C.card / 2) ≤ q := by omega
  exact card_le_chvatalHanson_of_partition hD E' hPair' hDeg' X comps hCover hNoCross hDef

/-- **Chvátal–Hanson Theorem for `2`-Uniform Pair Families.**
If `E` is a finite family of `2`-element sets with maximum vertex degree at most `D` and
matching number at most `q`, then `E.card ≤ chvatalHanson D q`. -/
theorem chvatal_hanson_pair_family {α : Type*} [DecidableEq α]
    (D q : ℕ) (E : Finset (Finset α))
    (hPair : IsPairGraph E)
    (hDeg : ∀ x : α, pairVertexDeg E x ≤ D)
    (hMatch : ∀ M ⊆ E, IsPairMatching M → M.card ≤ q) :
    E.card ≤ chvatalHanson D q := by
  classical
  let S : Finset α := E.biUnion id
  let n : ℕ := max S.card (2 * (q + 1))
  have hS_le : S.card ≤ n := le_max_left _ _
  have hn_ge : 2 * (q + 1) ≤ n := le_max_right _ _
  let eqv : S ≃ Fin S.card := S.equivFin
  let φ : S → Fin n := fun x => Fin.castLE hS_le (eqv x)
  have hφ_inj : Function.Injective φ := (Fin.castLE_injective hS_le).comp eqv.injective
  let mapEdge : Finset α → Finset (Fin n) := fun e =>
    (S.attach.filter (fun x => x.1 ∈ e)).image φ
  have hSubS : ∀ e ∈ E, e ⊆ S := fun e he z hz =>
    Finset.mem_biUnion.mpr ⟨e, he, hz⟩
  have hMapCard : ∀ e, e ⊆ S → (mapEdge e).card = e.card := by
    intro e heS
    rw [Finset.card_image_of_injective _ hφ_inj]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro a ha; exact ⟨⟨a, heS ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha⟩, rfl⟩
  have hMapMem : ∀ {e : Finset α} (heS : e ⊆ S) (x : S), φ x ∈ mapEdge e ↔ x.1 ∈ e := by
    intro e _ x
    simp only [mapEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨y, hy, hEq⟩
      rwa [hφ_inj hEq] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hMapInjOn : ∀ e₁ ∈ E, ∀ e₂ ∈ E, mapEdge e₁ = mapEdge e₂ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ hEq
    ext a
    constructor
    · intro ha
      have hx : ⟨a, hSubS e₁ he₁ ha⟩ ∈ S.attach := Finset.mem_attach _ _
      have h1 : φ ⟨a, hSubS e₁ he₁ ha⟩ ∈ mapEdge e₁ := (hMapMem (hSubS e₁ he₁) _).mpr ha
      rw [hEq] at h1
      exact (hMapMem (hSubS e₂ he₂) _).mp h1
    · intro ha
      have h1 : φ ⟨a, hSubS e₂ he₂ ha⟩ ∈ mapEdge e₂ := (hMapMem (hSubS e₂ he₂) _).mpr ha
      rw [← hEq] at h1
      exact (hMapMem (hSubS e₁ he₁) _).mp h1
  let E' : Finset (Finset (Fin n)) := E.image mapEdge
  have hCardEq : E'.card = E.card := Finset.card_image_of_injOn hMapInjOn
  rw [← hCardEq]
  refine card_le_chvatalHanson_fin D q E' ?_ ?_ ?_ hn_ge
  · intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [hMapCard e (hSubS e he)]
    exact hPair e he
  · intro v
    by_cases hv : ∃ x : S, φ x = v
    · obtain ⟨x, rfl⟩ := hv
      have hDegLe : pairVertexDeg E' (φ x) ≤ pairVertexDeg E x.1 := by
        dsimp [pairVertexDeg, E']
        rw [Finset.filter_image]
        refine (Finset.card_image_le).trans (Finset.card_le_card ?_)
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, hmem⟩
        exact Finset.mem_filter.mpr ⟨heE, (hMapMem (hSubS e heE) x).mp hmem⟩
      exact hDegLe.trans (hDeg x.1)
    · have hZero : pairVertexDeg E' v = 0 := by
        dsimp [pairVertexDeg]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'E, hv_mem⟩
        rcases Finset.mem_image.mp he'E with ⟨e, _, rfl⟩
        rcases Finset.mem_image.mp hv_mem with ⟨x, _, hEq⟩
        exact hv ⟨x, hEq⟩
      rw [hZero]; exact Nat.zero_le D
  · intro M' hM'sub hM'disj
    let M : Finset (Finset α) := E.filter (fun e => mapEdge e ∈ M')
    have hBijM : M'.card = M.card := by
      symm
      refine Finset.card_bij (fun e _ => mapEdge e) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_filter.mp he).2
      · intro e₁ he₁ e₂ he₂ hEq
        exact hMapInjOn e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hEq
      · intro e' he'
        obtain ⟨e, heE, rfl⟩ := Finset.mem_image.mp (hM'sub he')
        exact ⟨e, Finset.mem_filter.mpr ⟨heE, he'⟩, rfl⟩
    rw [hBijM]
    refine hMatch M (Finset.filter_subset _ E) ?_
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint e₁ e₂
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₁) with ⟨he₁E, hm₁⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₂) with ⟨he₂E, hm₂⟩
    have hne' : mapEdge e₁ ≠ mapEdge e₂ := fun h => hne (hMapInjOn e₁ he₁E e₂ he₂E h)
    have hDisj' : Disjoint (mapEdge e₁) (mapEdge e₂) := hM'disj hm₁ hm₂ hne'
    let x : S := ⟨a, hSubS e₁ he₁E ha1⟩
    have h1 : φ x ∈ mapEdge e₁ := (hMapMem (hSubS e₁ he₁E) x).mpr ha1
    have h2 : φ x ∈ mapEdge e₂ := (hMapMem (hSubS e₂ he₂E) x).mpr ha2
    exact Finset.disjoint_left.mp hDisj' h1 h2

end TruthMines.Core.Combinatorics.ChvatalHanson
