import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs
import TruthMines.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Cubic Handshaking Cut-Parity and Girth-`5` Cycle-Separating `4`- and `5`-Cut Characterizations

Proves the exact cubic handshaking cut-parity identity
`3 * S.card = 2 * (internalEdges G S).card + (cutEdges G S).card`, odd-subset `3`-cut lower bounds
for bridgeless cubic multigraphs, short-cycle extraction when `S.card ≤ (internalEdges G S).card`,
and exact girth-`5` characterizations of cycle-separating `4`- and `5`-edge cuts on strict snarks.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Edges of `G` with both endpoints inside `S`. -/
def internalEdges {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => G.src e ∈ S ∧ G.dst e ∈ S)

/-- **Cubic Handshaking Cut-Parity Formula**:
in every loopless cubic multigraph `G`, for every vertex subset `S ⊆ V`,
`3 * S.card = 2 * (internalEdges G S).card + (cutEdges G S).card`. -/
theorem three_mul_card_eq_two_mul_internalEdges_add_cutEdges
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (S : Finset V) :
    3 * S.card = 2 * (internalEdges G S).card + (cutEdges G S).card := by
  have hsum :
      ∑ v ∈ S, (incidentEdges G v).card = 3 * S.card := by
    have hconst : ∀ v ∈ S, (incidentEdges G v).card = 3 := fun v _ =>
      card_incidentEdges_of_isLooplessCubic hcubic v
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hinc_split :
      ∀ v : V,
        (incidentEdges G v).card =
          (Finset.univ.filter (fun e : E => G.src e = v)).card +
          (Finset.univ.filter (fun e : E => G.dst e = v)).card := by
    intro v
    have heq :
        incidentEdges G v =
          Finset.univ.filter (fun e : E => G.src e = v) ∪
          Finset.univ.filter (fun e : E => G.dst e = v) := by
      ext e
      simp only [incidentEdges, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact or_comm
    have hdisj :
        Disjoint (Finset.univ.filter (fun e : E => G.src e = v))
          (Finset.univ.filter (fun e : E => G.dst e = v)) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hcubic.1 e (h1.2.trans h2.2.symm)
    rw [heq, Finset.card_union_of_disjoint hdisj]
  have hdouble :
      (∑ v ∈ S, (incidentEdges G v).card : ℤ) =
        2 * ((internalEdges G S).card : ℤ) + ((cutEdges G S).card : ℤ) := by
    have h1 :
        (∑ v ∈ S, (incidentEdges G v).card : ℤ) =
          (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => G.src e = v), (1 : ℤ)) +
          (∑ v ∈ S, ∑ e ∈ Finset.univ.filter (fun e : E => G.dst e = v), (1 : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hinc_split v]
      simp
    rw [h1, sum_endpoint_in_set_eq S G.src (fun _ => (1 : ℤ)),
      sum_endpoint_in_set_eq S G.dst (fun _ => (1 : ℤ)), ← Finset.sum_add_distrib]
    have hrhs :
        2 * ((internalEdges G S).card : ℤ) + ((cutEdges G S).card : ℤ) =
          ∑ e : E,
            ((if e ∈ internalEdges G S then (2 : ℤ) else 0) +
             (if e ∈ cutEdges G S then (1 : ℤ) else 0)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [mul_comm]
    rw [hrhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;>
      simp [internalEdges, cutEdges, outCutEdges, inCutEdges, hs, hd]
  have hsumZ : (∑ v ∈ S, (incidentEdges G v).card : ℤ) = 3 * (S.card : ℤ) := by
    exact_mod_cast hsum
  have hnat : (3 * (S.card : ℤ)) = 2 * ((internalEdges G S).card : ℤ) + ((cutEdges G S).card : ℤ) := by
    linarith
  exact_mod_cast hnat

/-- In every loopless cubic multigraph, `S.card` and `(cutEdges G S).card` have the same parity. -/
theorem even_card_add_cutEdges_of_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (S : Finset V) :
    Even (S.card + (cutEdges G S).card) := by
  have h := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  refine ⟨S.card * 2 - (internalEdges G S).card, ?_⟩
  omega

/-- In every loopless cubic multigraph, `(cutEdges G S).card` is odd iff `S.card` is odd. -/
theorem odd_cutEdges_iff_odd_card_of_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (S : Finset V) :
    Odd (cutEdges G S).card ↔ Odd S.card := by
  have h := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  constructor
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega
  · rintro ⟨k, hk⟩
    by_contra hnot
    rcases Nat.not_odd_iff_even.mp hnot with ⟨m, hm⟩
    omega

/-- In every bridgeless loopless cubic multigraph, every odd-sized vertex subset has cut size at
least `3` (since the cut size is odd and cannot be `1`). -/
theorem three_le_cutEdges_of_odd_card_of_isBridgeless_of_isLooplessCubic
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    {S : Finset V} (hodd : Odd S.card) :
    3 ≤ (cutEdges G S).card := by
  have hcut_odd : Odd (cutEdges G S).card :=
    (odd_cutEdges_iff_odd_card_of_isLooplessCubic hcubic S).mpr hodd
  rcases hcut_odd with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · have h1 : (cutEdges G S).card = 1 := by omega
    rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
    have he₀_mem : e₀ ∈ cutEdges G S := he₀ ▸ Finset.mem_singleton_self e₀
    rcases hbr S e₀ ((mem_cutEdges_iff G S e₀).mp he₀_mem) with ⟨e₁, hne, hc₁⟩
    have he₁_mem : e₁ ∈ cutEdges G S := (mem_cutEdges_iff G S e₁).mpr hc₁
    rw [he₀, Finset.mem_singleton] at he₁_mem
    exact False.elim (hne he₁_mem)
  · omega

/-! ### Non-Backtracking Walk & Short Closed-Trail Extraction on Dense Subsets -/

private lemma exists_closedTrail_of_minInternalDeg_two
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {S : Finset V} (hne : S.Nonempty)
    (hdeg2 : ∀ v ∈ S, 2 ≤ (incidentEdges G v ∩ internalEdges G S).card) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ S.card ∧
      ∃ (_ : NeZero m) (v : ZMod m → V) (cEdge : ZMod m → E),
        (∀ j : ZMod m, v j ∈ S) ∧
        Function.Injective cEdge ∧
        ∀ j : ZMod m,
          (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
          (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j) := by
  classical
  have hnext_ex :
      ∀ (u : {x : V // x ∈ S}) (ep : E),
        ∃ (e' : E) (u' : {x : V // x ∈ S}),
          e' ∈ internalEdges G S ∧ e' ≠ ep ∧
          ((G.src e' = u.1 ∧ G.dst e' = u'.1) ∨ (G.src e' = u'.1 ∧ G.dst e' = u.1)) := by
    intro u ep
    have hcard : 1 ≤ ((incidentEdges G u.1 ∩ internalEdges G S).erase ep).card := by
      have h2 := hdeg2 u.1 u.2
      by_cases hm : ep ∈ incidentEdges G u.1 ∩ internalEdges G S
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    rcases Finset.card_pos.mp hcard with ⟨e', he'⟩
    have hne_ep : e' ≠ ep := (Finset.mem_erase.mp he').1
    have hmem : e' ∈ incidentEdges G u.1 ∩ internalEdges G S := (Finset.mem_erase.mp he').2
    rcases Finset.mem_inter.mp hmem with ⟨hinc, hint⟩
    rw [incidentEdges, Finset.mem_filter] at hinc
    rw [internalEdges, Finset.mem_filter] at hint
    rcases hinc.2 with hdst | hsrc
    · refine ⟨e', ⟨G.src e', hint.2.1⟩, ?_, hne_ep, Or.inr ⟨rfl, hdst⟩⟩
      rw [internalEdges, Finset.mem_filter]; exact hint
    · refine ⟨e', ⟨G.dst e', hint.2.2⟩, ?_, hne_ep, Or.inl ⟨hsrc, rfl⟩⟩
      rw [internalEdges, Finset.mem_filter]; exact hint
  rcases hne with ⟨u₀, hu₀⟩
  have h0_pos : 0 < (incidentEdges G u₀ ∩ internalEdges G S).card := by
    have := hdeg2 u₀ hu₀; omega
  rcases Finset.card_pos.mp h0_pos with ⟨e₀, he₀⟩
  -- Build a non-backtracking walk `(uSeq n, eSeq n)` for `n : ℕ` where `eSeq (n + 1)` connects
  -- `uSeq n` to `uSeq (n + 1)` and `eSeq (n + 1) ≠ eSeq n`.
  let stepFn : {x : V // x ∈ S} × E → {x : V // x ∈ S} × E := fun p =>
    let e' := Classical.choose (hnext_ex p.1 p.2)
    let u' := Classical.choose (Classical.choose_spec (hnext_ex p.1 p.2))
    (u', e')
  let state : ℕ → {x : V // x ∈ S} × E := fun n => stepFn^[n] (⟨u₀, hu₀⟩, e₀)
  have hstate_succ : ∀ n : ℕ, state (n + 1) = stepFn (state n) := fun n =>
    Function.iterate_succ_apply' stepFn n (⟨u₀, hu₀⟩, e₀)
  have hstep_spec :
      ∀ n : ℕ,
        (state (n + 1)).2 ∈ internalEdges G S ∧
        (state (n + 1)).2 ≠ (state n).2 ∧
        ((G.src (state (n + 1)).2 = (state n).1.1 ∧ G.dst (state (n + 1)).2 = (state (n + 1)).1.1) ∨
         (G.src (state (n + 1)).2 = (state (n + 1)).1.1 ∧ G.dst (state (n + 1)).2 = (state n).1.1)) := by
    intro n
    rw [hstate_succ n]
    exact Classical.choose_spec (Classical.choose_spec (hnext_ex (state n).1 (state n).2))
  -- By pigeonhole on `Fin (S.card + 1) → {x // x ∈ S}`, some `b ≤ S.card` repeats an earlier vertex
  have hrep_ex : ∃ b : ℕ, b ≤ S.card ∧ ∃ a < b, (state a).1 = (state b).1 := by
    have hcard_lt : Fintype.card {x : V // x ∈ S} < Fintype.card (Fin (S.card + 1)) := by
      simp
    obtain ⟨i, j, hij_ne, hij_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (S.card + 1) => (state k.1).1) hcard_lt
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact ⟨j.1, Nat.le_of_lt_succ j.2, i.1, hlt, hij_eq⟩
    · exact False.elim (hij_ne (Fin.ext heq))
    · exact ⟨i.1, Nat.le_of_lt_succ i.2, j.1, hgt, hij_eq.symm⟩
  let b := Nat.find hrep_ex
  rcases Nat.find_spec hrep_ex with ⟨hb_le, a, hab_lt, hab_eq⟩
  have hb_min : ∀ y < b, ∀ x < y, (state x).1 ≠ (state y).1 := by
    intro y hy x hxy hxy_eq
    exact Nat.find_min hrep_ex hy ⟨by omega, x, hxy, hxy_eq⟩
  have hinj_lt_b : ∀ x < b, ∀ y < b, (state x).1.1 = (state y).1.1 → x = y := by
    intro x hx y hy hval
    have hsub : (state x).1 = (state y).1 := Subtype.ext hval
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact False.elim (hb_min y hy x hlt hsub)
    · rfl
    · exact False.elim (hb_min x hx y hgt hsub.symm)
  have hb_ne_succ : b ≠ a + 1 := by
    intro hba1
    have hep_a := (hstep_spec a).2.2
    have heq_a : (state (a + 1)).1.1 = (state a).1.1 := by
      rw [← hba1]; exact congrArg Subtype.val hab_eq.symm
    rcases hep_a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hloop (state (a + 1)).2 (h1.trans (heq_a.symm.trans h2.symm))
    · exact hloop (state (a + 1)).2 (h1.trans (heq_a.trans h2.symm))
  set m := b - a
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_le : m ≤ S.card := by omega
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  let v : ZMod m → V := fun j => (state (a + ZMod.val j)).1.1
  let cEdge : ZMod m → E := fun j => (state (a + ZMod.val j + 1)).2
  have hv_mem : ∀ j : ZMod m, v j ∈ S := fun j => (state (a + ZMod.val j)).1.2
  have hv_succ : ∀ j : ZMod m, v (j + 1) = (state (a + ZMod.val j + 1)).1.1 := by
    intro j
    dsimp [v]
    have hj_lt : ZMod.val j < m := ZMod.val_lt j
    by_cases hlast : ZMod.val j + 1 = m
    · have hval0 : ZMod.val (j + 1) = 0 := by
        rw [ZMod.val_add, ZMod.val_one, hlast, Nat.mod_self]
      rw [hval0, Nat.add_zero]
      have hab : a + ZMod.val j + 1 = b := by omega
      rw [hab]
      exact congrArg Subtype.val hab_eq
    · have hval_succ : ZMod.val (j + 1) = ZMod.val j + 1 := by
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      rw [hval_succ, Nat.add_assoc]
  have hep :
      ∀ j : ZMod m,
        (G.src (cEdge j) = v j ∧ G.dst (cEdge j) = v (j + 1)) ∨
        (G.src (cEdge j) = v (j + 1) ∧ G.dst (cEdge j) = v j) := by
    intro j
    rw [hv_succ j]
    exact (hstep_spec (a + ZMod.val j)).2.2
  have hcEdge_inj : Function.Injective cEdge := by
    intro i j hij
    by_contra hne_ij
    have hi_lt : ZMod.val i < m := ZMod.val_lt i
    have hj_lt : ZMod.val j < m := ZMod.val_lt j
    have hval_ne : ZMod.val i ≠ ZMod.val j := fun h => hne_ij (ZMod.val_injective m h)
    -- Symmetrize so `r < s < m`
    suffices hord :
        ∀ r s : ℕ, r < s → s < m → (state (a + r + 1)).2 ≠ (state (a + s + 1)).2 by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · exact hord (ZMod.val i) (ZMod.val j) hlt hj_lt hij
      · exact hord (ZMod.val j) (ZMod.val i) hgt hi_lt hij.symm
    intro r s hrs hsm heq_e
    have hr_ep := (hstep_spec (a + r)).2.2
    have hs_ep := (hstep_spec (a + s)).2.2
    rw [heq_e] at hr_ep
    -- Endpoints `{state (a+r), state (a+r+1)}` and `{state (a+s), state (a+s+1)}` coincide!
    have hpair :
        ((state (a + r)).1.1 = (state (a + s)).1.1 ∧
         (state (a + r + 1)).1.1 = (state (a + s + 1)).1.1) ∨
        ((state (a + r)).1.1 = (state (a + s + 1)).1.1 ∧
         (state (a + r + 1)).1.1 = (state (a + s)).1.1) := by
      rcases hr_ep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs_ep with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
      · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
    rcases hpair with ⟨heq1, _⟩ | ⟨_, heq2⟩
    · have := hinj_lt_b (a + r) (by omega) (a + s) (by omega) heq1
      omega
    · have hsr1 : a + r + 1 = a + s :=
        hinj_lt_b (a + r + 1) (by omega) (a + s) (by omega) heq2
      have hs_eq : a + s = a + r + 1 := hsr1.symm
      have hback := (hstep_spec (a + s)).2.1
      rw [hs_eq] at hback heq_e
      exact hback heq_e.symm
  exact ⟨m, hm1, hm_le, ‹NeZero m›, v, cEdge, hv_mem, hcEdge_inj, hep⟩

/-- Leaf-pruning dense-subset cycle theorem: in any finite loopless multigraph `G`, every nonempty
subset `S ⊆ V` with `S.card ≤ (internalEdges G S).card` contains a closed distinct-edge trail of
length `1 ≤ m ≤ S.card` (and in particular satisfies `ContainsCycleIn G S`). -/
theorem exists_short_closedTrailIn_of_card_le_internalEdges
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e) :
    ∀ {S : Finset V}, S.Nonempty → S.card ≤ (internalEdges G S).card →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ S.card ∧ HasClosedTrailOfLength G m ∧ ContainsCycleIn G S := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hne hle
    by_cases hmin2 : ∀ v ∈ S, 2 ≤ (incidentEdges G v ∩ internalEdges G S).card
    · rcases exists_closedTrail_of_minInternalDeg_two hloop hne hmin2 with
        ⟨m, hm1, hmS, hnz, v, cEdge, hvS, hinj, hep⟩
      exact ⟨m, hm1, hcard ▸ hmS, ⟨hnz, v, cEdge, hinj, hep⟩,
        ⟨m, hnz, v, cEdge, hm1, hvS, hinj, hep⟩⟩
    · push Not at hmin2
      rcases hmin2 with ⟨v₀, hv₀S, hlt2⟩
      set S' := S.erase v₀
      have hcard_S' : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hv₀S, hcard]
      -- `internalEdges G S` partitions into `internalEdges G S'` and `incidentEdges G v₀ ∩ internalEdges G S`
      have hsub_erase :
          internalEdges G S \ (incidentEdges G v₀ ∩ internalEdges G S) ⊆ internalEdges G S' := by
        intro e he
        rw [Finset.mem_sdiff, Finset.mem_inter] at he
        have hint := he.1
        rw [internalEdges, Finset.mem_filter] at hint ⊢
        have hnot_inc : e ∉ incidentEdges G v₀ := fun hinc => he.2 ⟨hinc, he.1⟩
        have hs_ne : G.src e ≠ v₀ := fun h =>
          hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
        have hd_ne : G.dst e ≠ v₀ := fun h =>
          hnot_inc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hs_ne, hint.2.1⟩,
          Finset.mem_erase.mpr ⟨hd_ne, hint.2.2⟩⟩
      have hint_le :
          (internalEdges G S).card ≤
            (internalEdges G S').card + (incidentEdges G v₀ ∩ internalEdges G S).card := by
        have h1 := Finset.card_le_card hsub_erase
        have h2 :
            (internalEdges G S).card ≤
              (internalEdges G S \ (incidentEdges G v₀ ∩ internalEdges G S)).card +
              (incidentEdges G v₀ ∩ internalEdges G S).card :=
          Finset.card_le_card_sdiff_add_card
        omega
      have hle_S' : n - 1 ≤ (internalEdges G S').card := by omega
      have hne_S' : S'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hS_single : S = {v₀} := by
          ext x
          constructor
          · intro hx
            by_cases hxv : x = v₀
            · exact Finset.mem_singleton.mpr hxv
            · have : x ∈ S' := Finset.mem_erase.mpr ⟨hxv, hx⟩
              rw [hempty] at this
              exact False.elim (Finset.notMem_empty x this)
          · intro hx; rw [Finset.mem_singleton.mp hx]; exact hv₀S
        have hint_empty : internalEdges G {v₀} = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [internalEdges, Finset.mem_filter, Finset.mem_singleton,
            Finset.mem_singleton] at he
          exact hloop e (he.2.1.trans he.2.2.symm)
        have hn1 : n = 1 := by rw [← hcard, hS_single, Finset.card_singleton]
        rw [hS_single, hint_empty, Finset.card_empty] at hle
        omega
      have hn_pos : 1 ≤ n := by rw [← hcard]; exact Finset.card_pos.mpr hne
      rcases ih (n - 1) (by omega) hcard_S' hne_S' hle_S' with
        ⟨m, hm1, hmS', htrail, ⟨m', hnz', v', cEdge', hm1', hvS'', hinj', hep'⟩⟩
      refine ⟨m, hm1, by omega, htrail,
        ⟨m', hnz', v', cEdge', hm1', fun j => Finset.erase_subset v₀ S (hvS'' j), hinj', hep'⟩⟩

/-- If `G` has girth at least `g`, every nonempty subset `S` with `S.card < g` is sparse
(`(internalEdges G S).card + 1 ≤ S.card`). -/
theorem internalEdges_lt_card_of_hasGirthAtLeast
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {g : ℕ} (hgirth : HasGirthAtLeast G g)
    {S : Finset V} (hne : S.Nonempty) (hlt : S.card < g) :
    (internalEdges G S).card + 1 ≤ S.card := by
  by_contra hnot
  have hle : S.card ≤ (internalEdges G S).card := by omega
  rcases exists_short_closedTrailIn_of_card_le_internalEdges hloop hne hle with
    ⟨m, hm1, hmS, htrail, _⟩
  exact hgirth m hm1 (lt_of_le_of_lt hmS hlt) htrail

/-- If `G` has girth at least `g` and `ContainsCycleIn G S`, then `g ≤ (internalEdges G S).card`. -/
theorem girth_le_internalEdges_of_containsCycleIn
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {g : ℕ} (hgirth : HasGirthAtLeast G g)
    {S : Finset V} (hcyc : ContainsCycleIn G S) :
    g ≤ (internalEdges G S).card := by
  rcases hcyc with ⟨m, hnz, v, cEdge, hm1, hvS, hinj, hep⟩
  have hgm : g ≤ m := by
    by_contra hlt
    exact hgirth m hm1 (by omega) ⟨hnz, v, cEdge, hinj, hep⟩
  have himg_sub : Finset.univ.image cEdge ⊆ internalEdges G S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    rw [internalEdges, Finset.mem_filter]
    rcases hep j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact ⟨Finset.mem_univ _, hs ▸ hvS j, hd ▸ hvS (j + 1)⟩
    · exact ⟨Finset.mem_univ _, hs ▸ hvS (j + 1), hd ▸ hvS j⟩
  have hcard_img : (Finset.univ.image cEdge).card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hm_le : m ≤ (internalEdges G S).card := by
    rw [← hcard_img]
    exact Finset.card_le_card himg_sub
  exact hgm.trans hm_le

/-! ### Exact Girth-`5` `4`-Cut and `5`-Cut Characterizations & Independent-Pair `6`-Cut Balance -/

/-- On every girth-`≥ 5` loopless cubic graph (in particular every strict snark), any `4`-edge cut
`|(cutEdges G S)| = 4` satisfies `ContainsCycleIn G S ↔ 3 ≤ S.card`, and when `ContainsCycleIn G S`
holds we have `6 ≤ S.card` (while `¬ ContainsCycleIn G S` forces `S.card = 2`, a single edge). -/
theorem containsCycleIn_iff_three_le_card_of_cutEdges_eq_four
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hgirth5 : HasGirthAtLeast G 5)
    {S : Finset V} (hcut4 : (cutEdges G S).card = 4) :
    (ContainsCycleIn G S ↔ 3 ≤ S.card) ∧
    (ContainsCycleIn G S → 6 ≤ S.card) ∧
    (¬ ContainsCycleIn G S → S.card = 2) := by
  have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  have hcyc_ge6 : ContainsCycleIn G S → 6 ≤ S.card := by
    intro hcyc
    have h5 : 5 ≤ (internalEdges G S).card := girth_le_internalEdges_of_containsCycleIn hgirth5 hcyc
    omega
  have hge3_cyc : 3 ≤ S.card → ContainsCycleIn G S := by
    intro h3
    by_cases hlt5 : S.card < 5
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hsparse := internalEdges_lt_card_of_hasGirthAtLeast hcubic.1 hgirth5 hne hlt5
      omega
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hle : S.card ≤ (internalEdges G S).card := by omega
      exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 hne hle).choose_spec.2.2.2
  have hncyc_eq2 : ¬ ContainsCycleIn G S → S.card = 2 := by
    intro hncyc
    have hlt3 : S.card < 3 := by
      by_contra hnot; exact hncyc (hge3_cyc (by omega))
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp [cutEdges, outCutEdges, inCutEdges] at hcut4
    omega
  exact ⟨⟨fun h => by have := hcyc_ge6 h; omega, hge3_cyc⟩, hcyc_ge6, hncyc_eq2⟩

/-- On every girth-`≥ 5` loopless cubic graph (in particular every strict snark), any `5`-edge cut
`|(cutEdges G S)| = 5` satisfies `ContainsCycleIn G S ↔ 4 ≤ S.card`, and when `ContainsCycleIn G S`
holds we have `5 ≤ S.card` (while `¬ ContainsCycleIn G S` forces `S.card = 3`, a `3`-vertex path). -/
theorem containsCycleIn_iff_four_le_card_of_cutEdges_eq_five
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hcubic : IsLooplessCubic G) (hgirth5 : HasGirthAtLeast G 5)
    {S : Finset V} (hcut5 : (cutEdges G S).card = 5) :
    (ContainsCycleIn G S ↔ 4 ≤ S.card) ∧
    (ContainsCycleIn G S → 5 ≤ S.card) ∧
    (¬ ContainsCycleIn G S → S.card = 3) := by
  have hhand := three_mul_card_eq_two_mul_internalEdges_add_cutEdges hcubic S
  have hcyc_ge5 : ContainsCycleIn G S → 5 ≤ S.card := by
    intro hcyc
    have h5 : 5 ≤ (internalEdges G S).card := girth_le_internalEdges_of_containsCycleIn hgirth5 hcyc
    omega
  have hge4_cyc : 4 ≤ S.card → ContainsCycleIn G S := by
    intro h4
    by_cases hlt5 : S.card < 5
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hsparse := internalEdges_lt_card_of_hasGirthAtLeast hcubic.1 hgirth5 hne hlt5
      omega
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hle : S.card ≤ (internalEdges G S).card := by omega
      exact (exists_short_closedTrailIn_of_card_le_internalEdges hcubic.1 hne hle).choose_spec.2.2.2
  have hncyc_eq3 : ¬ ContainsCycleIn G S → S.card = 3 := by
    intro hncyc
    have hlt4 : S.card < 4 := by
      by_contra hnot; exact hncyc (hge4_cyc (by omega))
    omega
  exact ⟨⟨fun h => by have := hcyc_ge5 h; omega, hge4_cyc⟩, hcyc_ge5, hncyc_eq3⟩

end TruthMines.TutteFiveFlowConjecture
