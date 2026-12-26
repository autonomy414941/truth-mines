module

public import TruthMines.Results.TutteFiveFlowConjecture.CycSixSnarkGraph
public import TruthMines.Results.TutteFiveFlowConjecture.SnarkStrictDefs

/-!
# Unconditional Cyclic `6`-Edge-Connectivity of `cycSixFlowSnark b`

Establishes `cycSixFlowSnark_isCyclicallySixEdgeConnected (b : ℕ) :
IsCyclicallyKEdgeConnected (cycSixFlowSnark b) 6` for every parameter `b : ℕ`:

1. **Base Forest Certificate (`not_containsCycleIn_of_no_gad`)**: On the base graph outside `C`, the
   explicit depth-`≤ 3` orientation `(remDepth, remParent)` proves that no closed distinct-edge
   trail in `cycSixFlowSnark b` can avoid `.gad` vertices.
2. **Three Edge-Disjoint Closed Tracks (`six_le_cutEdges_of_full_and_empty_gad`)**: Across the ring
   of `21 + 18 * b` gadgets `Y = J₅ \ {1, 6}` (`LY = [0, 4, 15], RY = [3, 8, 1]`), three pairwise
   edge-disjoint tracks yield `6 ≤ (cutEdges (cycSixFlowSnark b) T).card` whenever both a full
   gadget (`18` vertices) and an empty gadget (`0` vertices) occur.
3. **Gadget Cut-Mask Factorization & Leaf Peeling**: By cut symmetry `(S, V \ S)`, at least one side
   `T` of any `≤ 5`-cut has zero full gadgets (`∀ k, yMaskCard (gadMask b T k) < 18`). Then at most
   two gadgets are non-empty, non-adjacent pairs cost `≥ 3 + 3 = 6`, adjacent pairs have a singleton
   gadget of induced degree `≤ 1`, and an isolated non-empty gadget has `≤ 3` vertices that peel
   to a `.gad`-free set, contradicting `not_containsCycleIn_of_no_gad`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

attribute [local irreducible] instFintypeSnarkV
  instFintypeCycEdge instFintypeRemEdge instFintypeCycSnarkV instFintypeCycSnarkE

/-! ### Part 1: Strict Forest Certificate on `RemEdge b` and Leaf-Peeling on `ContainsCycleIn` -/

private def remDepth {b : ℕ} : SnarkV b → ℕ
  | .hub => 0
  | .corner _ v =>
    match v.val with
    | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 3 | 6 => 0 | 7 => 0 | _ => 1
  | .block _ _ v =>
    match v.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 0 | _ => 2

private def remParent (b : ℕ) : SnarkV b → Option (RemEdge b)
  | .hub => none
  | .corner c v =>
    match v.val with
    | 0 => some (.cRem c 0)
    | 1 => some (.cRem c 1)
    | 2 => some (.cRem c 2)
    | 3 => some (.wire1 (c - 1) (Fin.last b))
    | 4 => some (.cRem c 4)
    | 5 => some (.cRem c 3)
    | 8 => some (.spoke c)
    | _ => none
  | .block c i v =>
    match v.val with
    | 1 => some (.bRem c i 0)
    | 2 => some (.bRem c i 1)
    | 3 => some (.wire1 c i.castSucc)
    | 4 => some (.bRem c i 4)
    | 5 => some (.bRem c i 3)
    | 7 => some (.bRem c i 2)
    | _ => none

private lemma fin3_add_sub_one : ∀ c : Fin 3, (c + 1) - 1 = c := by decide

private lemma remEdge_forest_step (b : ℕ) (e : RemEdge b) :
    (remDepth (remSrc b e) + 1 = remDepth (remDst b e) ∧
      remParent b (remDst b e) = some e) ∨
    (remDepth (remDst b e) + 1 = remDepth (remSrc b e) ∧
      remParent b (remSrc b e) = some e) := by
  cases e with
  | spoke c =>
    exact Or.inl ⟨rfl, rfl⟩
  | cRem c r =>
    fin_cases r <;> simp [remSrc, remDst, cRemSrc, cRemDst, remDepth, remParent]
  | bRem c i r =>
    fin_cases r <;> simp [remSrc, remDst, bRemSrc, bRemDst, remDepth, remParent]
  | wire1 c j =>
    refine Or.inl ?_
    have hsrc : remDepth (remSrc b (.wire1 c j)) = 0 := by
      dsimp [remSrc, wireSrc]
      split_ifs <;> rfl
    rw [hsrc, zero_add]
    dsimp [remDst, wireDst]
    by_cases hj : (j : ℕ) < b
    · simp only [hj, ↓reduceDIte, xLeftTerm, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte,
        remDepth, remParent]
      dsimp
      exact ⟨rfl, congrArg (fun x => some (RemEdge.wire1 c x)) (Fin.ext rfl)⟩
    · have hj_last : j = Fin.last b := Fin.ext (by have := j.isLt; dsimp [Fin.last]; omega)
      subst hj_last
      have hnot : ¬ ((Fin.last b : ℕ) < b) := Nat.lt_irrefl b
      simp only [hnot, ↓reduceDIte, cLeftTerm, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte,
        remDepth, remParent, fin3_add_sub_one]
      exact ⟨rfl, rfl⟩

lemma not_containsCycleIn_of_no_gad (b : ℕ) (T : Finset (CycSnarkV b))
    (hno : ∀ (k : CycEdge b) (u : Fin 18), CycSnarkV.gad k u ∉ T) :
    ¬ ContainsCycleIn (cycSixFlowSnark b) T := by
  rintro ⟨m, hm, v, cEdge, hm1, hvT, hinj, hstep⟩
  have hrem_only : ∀ j : ZMod m, ∃ re : RemEdge b, cEdge j = .rem re := by
    intro j
    rcases hstep j with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have hsT : (cycSixFlowSnark b).src (cEdge j) ∈ T := hs ▸ hvT j
      have hdT : (cycSixFlowSnark b).dst (cEdge j) ∈ T := hd ▸ hvT (j + 1)
      cases he : cEdge j with
      | rem re => exact ⟨re, rfl⟩
      | yInt k e => rw [he] at hsT; exact False.elim (hno k (ySrc e) hsT)
      | mainL k => rw [he] at hdT; exact False.elim (hno k 0 hdT)
      | mainR k => rw [he] at hsT; exact False.elim (hno k 3 hsT)
      | pass k t => rw [he] at hsT; exact False.elim (hno k (yRightPass t) hsT)
    · have hsT : (cycSixFlowSnark b).src (cEdge j) ∈ T := hs ▸ hvT (j + 1)
      have hdT : (cycSixFlowSnark b).dst (cEdge j) ∈ T := hd ▸ hvT j
      cases he : cEdge j with
      | rem re => exact ⟨re, rfl⟩
      | yInt k e => rw [he] at hsT; exact False.elim (hno k (ySrc e) hsT)
      | mainL k => rw [he] at hdT; exact False.elim (hno k 0 hdT)
      | mainR k => rw [he] at hsT; exact False.elim (hno k 3 hsT)
      | pass k t => rw [he] at hsT; exact False.elim (hno k (yRightPass t) hsT)
  have hbase_only : ∀ j : ZMod m, ∃ bw : SnarkV b, v j = .base bw := by
    intro j
    cases hvj : v j with
    | base bw => exact ⟨bw, rfl⟩
    | gad k u =>
      have hmem := hvT j
      rw [hvj] at hmem
      exact False.elim (hno k u hmem)
  choose re hre using hrem_only
  choose bv hbv using hbase_only
  have hne : (Finset.univ : Finset (ZMod m)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  rcases Finset.exists_max_image (Finset.univ : Finset (ZMod m)) (fun j => remDepth (bv j)) hne
    with ⟨j₀, _, hmax⟩
  have hstep_bv : ∀ j : ZMod m,
      (remSrc b (re j) = bv j ∧ remDst b (re j) = bv (j + 1)) ∨
      (remSrc b (re j) = bv (j + 1) ∧ remDst b (re j) = bv j) := by
    intro j
    have hs := hstep j
    rw [hre j, hbv j, hbv (j + 1)] at hs
    simpa [cycSixFlowSnark] using hs
  have hpar_cur : remParent b (bv j₀) = some (re j₀) := by
    have hle : remDepth (bv (j₀ + 1)) ≤ remDepth (bv j₀) := hmax (j₀ + 1) (Finset.mem_univ _)
    rcases hstep_bv j₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rcases remEdge_forest_step b (re j₀) with ⟨h1, hp⟩ | ⟨h1, hp⟩
      · rw [hs, hd] at h1; omega
      · simpa [hs] using hp
    · rcases remEdge_forest_step b (re j₀) with ⟨h1, hp⟩ | ⟨h1, hp⟩
      · simpa [hd] using hp
      · rw [hs, hd] at h1; omega
  have hpar_prev : remParent b (bv j₀) = some (re (j₀ - 1)) := by
    have hle : remDepth (bv (j₀ - 1)) ≤ remDepth (bv j₀) := hmax (j₀ - 1) (Finset.mem_univ _)
    have hsub : (j₀ - 1) + 1 = j₀ := sub_add_cancel j₀ 1
    rcases hstep_bv (j₀ - 1) with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hsub] at hd
      rcases remEdge_forest_step b (re (j₀ - 1)) with ⟨h1, hp⟩ | ⟨h1, hp⟩
      · simpa [hd] using hp
      · rw [hs, hd] at h1; omega
    · rw [hsub] at hs
      rcases remEdge_forest_step b (re (j₀ - 1)) with ⟨h1, hp⟩ | ⟨h1, hp⟩
      · rw [hs, hd] at h1; omega
      · simpa [hs] using hp
  have hre_eq : re (j₀ - 1) = re j₀ := Option.some.inj (hpar_prev.symm.trans hpar_cur)
  have hc_eq : cEdge (j₀ - 1) = cEdge j₀ := by rw [hre (j₀ - 1), hre j₀, hre_eq]
  have hj_eq : j₀ - 1 = j₀ := hinj hc_eq
  have hm_eq_one : m = 1 := by
    have h10 : (1 : ZMod m) = 0 := by
      calc
        (1 : ZMod m) = j₀ - (j₀ - 1) := by ring
        _ = j₀ - j₀ := by rw [hj_eq]
        _ = 0 := sub_self j₀
    by_contra hm_ne
    have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero h10
  have hj1 : j₀ + 1 = j₀ := by
    have h10 : (1 : ZMod m) = 0 := by subst hm_eq_one; subsingleton
    rw [h10, add_zero]
  rcases hstep j₀ with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [hj1] at hd
    exact cycSixFlowSnark_loopless b (cEdge j₀) (hs.trans hd.symm)
  · rw [hj1] at hs
    exact cycSixFlowSnark_loopless b (cEdge j₀) (hs.trans hd.symm)

private lemma mem_incidentEdges_iff {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (w : V) (e : E) :
    e ∈ incidentEdges G w ↔ G.src e = w ∨ G.dst e = w := by
  simp [incidentEdges, or_comm]

/-- Internal edges of `G[S]` incident to vertex `w`. -/
def internalIncident {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset V) (w : V) : Finset E :=
  (incidentEdges G w).filter (fun e => G.src e ∈ S ∧ G.dst e ∈ S)

/-- Leaf-peeling preservation of `ContainsCycleIn`: in any loopless graph `G`, a vertex `w` with at
most `1` incident edge inside `G[S]` cannot lie on any closed distinct-edge trail in `G[S]`. -/
lemma containsCycleIn_erase_of_card_internalIncident_le_one
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    (S : Finset V) (w : V)
    (hdeg : (internalIncident G S w).card ≤ 1)
    (hcyc : ContainsCycleIn G S) :
    ContainsCycleIn G (S.erase w) := by
  rcases hcyc with ⟨m, hm, v, cEdge, hm1, hvS, hinj, hstep⟩
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq : m = 1 := by omega
    have h01 : (0 : ZMod m) + 1 = 0 := by subst hm_eq; subsingleton
    rcases hstep 0 with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [h01] at hd; exact hloop (cEdge 0) (hs.trans hd.symm)
    · rw [h01] at hs; exact hloop (cEdge 0) (hs.trans hd.symm)
  have hnot_w : ∀ j : ZMod m, v j ≠ w := by
    intro j hjw
    have hprev_mem : cEdge (j - 1) ∈ internalIncident G S w := by
      have hsub : (j - 1) + 1 = j := sub_add_cancel j 1
      simp only [internalIncident, Finset.mem_filter, mem_incidentEdges_iff]
      rcases hstep (j - 1) with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · rw [hsub] at hd
        exact ⟨Or.inr (hd.trans hjw), hs ▸ hvS (j - 1), hd ▸ hvS j⟩
      · rw [hsub] at hs
        exact ⟨Or.inl (hs.trans hjw), hs ▸ hvS j, hd ▸ hvS (j - 1)⟩
    have hcur_mem : cEdge j ∈ internalIncident G S w := by
      simp only [internalIncident, Finset.mem_filter, mem_incidentEdges_iff]
      rcases hstep j with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact ⟨Or.inl (hs.trans hjw), hs ▸ hvS j, hd ▸ hvS (j + 1)⟩
      · exact ⟨Or.inr (hd.trans hjw), hs ▸ hvS (j + 1), hd ▸ hvS j⟩
    have hj_ne : j - 1 ≠ j := by
      intro heq
      have h10 : (1 : ZMod m) = 0 := by
        calc
          (1 : ZMod m) = j - (j - 1) := by ring
          _ = j - j := by rw [heq]
          _ = 0 := sub_self j
      have : Fact (1 < m) := ⟨by omega⟩
      exact one_ne_zero h10
    have he_ne : cEdge (j - 1) ≠ cEdge j := fun h => hj_ne (hinj h)
    have hpair_sub : ({cEdge (j - 1), cEdge j} : Finset E) ⊆ internalIncident G S w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hprev_mem
      · exact hcur_mem
    have h2 : 2 ≤ (internalIncident G S w).card := by
      have hc := Finset.card_le_card hpair_sub
      rw [Finset.card_pair he_ne] at hc
      exact hc
    omega
  exact ⟨m, hm, v, cEdge, hm1,
    fun j => Finset.mem_erase.mpr ⟨hnot_w j, hvS j⟩, hinj, hstep⟩

/-! ### Part 2: `ZMod` Ring Equivalence on `CycEdge b` and Three Edge-Disjoint Tracks -/

abbrev cycArmLen (b : ℕ) : ℕ := 7 + 6 * b
abbrev cycRingLen (b : ℕ) : ℕ := 3 * cycArmLen b

instance instNeZeroCycRingLen (b : ℕ) : NeZero (cycRingLen b) :=
  ⟨by dsimp [cycRingLen, cycArmLen]; omega⟩

def cycRingEquiv (b : ℕ) : ZMod (cycRingLen b) ≃ CycEdge b where
  toFun r :=
    let c : Fin 3 := ⟨r.val / (7 + 6 * b),
      (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by have := ZMod.val_lt r; dsimp [cycRingLen, cycArmLen] at *; omega)⟩
    let q : ℕ := r.val % (7 + 6 * b)
    have hq : q < 7 + 6 * b := Nat.mod_lt _ (by omega)
    if h7 : q < 7 then
      .cStep c ⟨q, h7⟩
    else
      .bStep c ⟨(q - 7) / 6, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)⟩
        ⟨(q - 7) % 6, Nat.mod_lt _ (by omega)⟩
  invFun
    | .cStep c s => ((c.1 * (7 + 6 * b) + s.1 : ℕ) : ZMod (cycRingLen b))
    | .bStep c i s => ((c.1 * (7 + 6 * b) + (7 + (i.1 * 6 + s.1)) : ℕ) : ZMod (cycRingLen b))
  left_inv r := by
    have hdiv_r : (r.val / (7 + 6 * b)) * (7 + 6 * b) + r.val % (7 + 6 * b) = r.val :=
      Nat.div_add_mod' r.val (7 + 6 * b)
    dsimp only
    split_ifs with h7
    · dsimp only
      rw [hdiv_r, ZMod.natCast_zmod_val]
    · dsimp only
      set q := r.val % (7 + 6 * b)
      have hdiv_q : ((q - 7) / 6) * 6 + (q - 7) % 6 = q - 7 := Nat.div_add_mod' (q - 7) 6
      have hq_eq : 7 + (((q - 7) / 6) * 6 + (q - 7) % 6) = q := by omega
      rw [hq_eq, hdiv_r, ZMod.natCast_zmod_val]
  right_inv k := by
    cases k with
    | cStep c s =>
      have hc := c.2; have hs := s.2
      have hlt_L : s.1 < 7 + 6 * b := by omega
      have hlt_R : c.1 * (7 + 6 * b) + s.1 < cycRingLen b := by
        dsimp [cycRingLen, cycArmLen]; nlinarith
      have hv : (((c.1 * (7 + 6 * b) + s.1 : ℕ) : ZMod (cycRingLen b))).val =
          c.1 * (7 + 6 * b) + s.1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_R]
      have hdiv : (c.1 * (7 + 6 * b) + s.1) / (7 + 6 * b) = c.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hlt_L, zero_add]
      have hmod : (c.1 * (7 + 6 * b) + s.1) % (7 + 6 * b) = s.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_L]
      dsimp only
      simp only [hv, hmod, hs, ↓reduceDIte, CycEdge.cStep.injEq]
      exact ⟨Fin.ext hdiv, trivial⟩
    | bStep c i s =>
      dsimp only
      have hc := c.2; have hi := i.2; have hs := s.2
      set q := 7 + (i.1 * 6 + s.1)
      have hq_lt : q < 7 + 6 * b := by dsimp [q]; nlinarith
      have hlt_R : c.1 * (7 + 6 * b) + q < cycRingLen b := by
        dsimp [cycRingLen, cycArmLen, q]; nlinarith
      have hv : (((c.1 * (7 + 6 * b) + q : ℕ) : ZMod (cycRingLen b))).val =
          c.1 * (7 + 6 * b) + q := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_R]
      have hdiv : (c.1 * (7 + 6 * b) + q) / (7 + 6 * b) = c.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hq_lt, zero_add]
      have hmod : (c.1 * (7 + 6 * b) + q) % (7 + 6 * b) = q := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]
      have hn7 : ¬ (q < 7) := by dsimp [q]; omega
      have hq_div : (q - 7) / 6 = i.1 := by
        have hsub : q - 7 = i.1 * 6 + s.1 := by dsimp [q]; omega
        rw [hsub, add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
      have hq_mod : (q - 7) % 6 = s.1 := by
        have hsub : q - 7 = i.1 * 6 + s.1 := by dsimp [q]; omega
        rw [hsub, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      simp only [hv, hmod, hn7, ↓reduceDIte, CycEdge.bStep.injEq]
      exact ⟨Fin.ext hdiv, Fin.ext hq_div, Fin.ext hq_mod⟩

lemma cycRingEquiv_add_one (b : ℕ) (r : ZMod (cycRingLen b)) :
    cycRingEquiv b (r + 1) = cycNext b (cycRingEquiv b r) := by
  set k := cycRingEquiv b r with hk
  have hr : r = (cycRingEquiv b).symm k := by rw [hk, Equiv.symm_apply_apply]
  suffices hsymm : r + 1 = (cycRingEquiv b).symm (cycNext b k) by
    rw [hsymm, Equiv.apply_symm_apply]
  rw [hr]
  cases k with
  | cStep c s =>
    by_cases hs : (s : ℕ) < 6
    · simp only [cycNext, hs, ↓reduceDIte, cycRingEquiv, Equiv.coe_fn_symm_mk]
      push_cast; ring
    · have hs6_eq : s = 6 := Fin.ext (by have := s.2; dsimp; omega)
      subst hs6_eq
      by_cases hb : 0 < b
      · simp only [cycNext, show ¬ (((6 : Fin 7) : ℕ) < 6) by decide, ↓reduceDIte, hb,
          cycRingEquiv, Equiv.coe_fn_symm_mk, Fin.val_zero, add_zero]
        rw [show ((6 : Fin 7) : ℕ) = 6 from rfl]
        push_cast; ring
      · have hb0 : b = 0 := by omega
        subst hb0
        simp only [cycNext, show ¬ (((6 : Fin 7) : ℕ) < 6) by decide, ↓reduceDIte,
          show ¬ (0 < 0) by decide, cycRingEquiv, Equiv.coe_fn_symm_mk]
        fin_cases c <;> decide
  | bStep c i s =>
    by_cases hs : (s : ℕ) < 5
    · simp only [cycNext, hs, ↓reduceDIte, cycRingEquiv, Equiv.coe_fn_symm_mk]
      push_cast; ring
    · have hs5_eq : s = 5 := Fin.ext (by have := s.2; dsimp; omega)
      subst hs5_eq
      by_cases hi : (i : ℕ) + 1 < b
      · simp only [cycNext, show ¬ (((5 : Fin 6) : ℕ) < 5) by decide, ↓reduceDIte, hi,
          cycRingEquiv, Equiv.coe_fn_symm_mk, Fin.val_zero, add_zero]
        rw [show ((5 : Fin 6) : ℕ) = 5 from rfl]
        push_cast; ring
      · have hib : i.1 + 1 = b := by have := i.2; omega
        simp only [cycNext, show ¬ (((5 : Fin 6) : ℕ) < 5) by decide, ↓reduceDIte, hi,
          cycRingEquiv, Equiv.coe_fn_symm_mk, Fin.val_zero, add_zero]
        rw [show ((5 : Fin 6) : ℕ) = 5 from rfl]
        have hstep : 7 + (i.1 * 6 + 5) + 1 = 7 + 6 * b := by linarith
        have hlhs : ((c.1 * (7 + 6 * b) + (7 + (i.1 * 6 + 5)) : ℕ) : ZMod (cycRingLen b)) + 1 =
            (((c.1 + 1) * (7 + 6 * b) : ℕ) : ZMod (cycRingLen b)) := by
          calc
            ((c.1 * (7 + 6 * b) + (7 + (i.1 * 6 + 5)) : ℕ) : ZMod (cycRingLen b)) + 1
                = ((c.1 * (7 + 6 * b) + (7 + (i.1 * 6 + 5) + 1) : ℕ) : ZMod (cycRingLen b)) := by
                  push_cast; ring
            _ = (((c.1 + 1) * (7 + 6 * b) : ℕ) : ZMod (cycRingLen b)) := by
                  rw [hstep]; push_cast; ring
        rw [hlhs]
        fin_cases c
        · rfl
        · rfl
        · have h3 : (2 + 1) * (7 + 6 * b) = cycRingLen b := rfl
          change (((2 + 1) * (7 + 6 * b) : ℕ) : ZMod (cycRingLen b)) =
            ((0 * (7 + 6 * b) : ℕ) : ZMod (cycRingLen b))
          rw [h3, zero_mul, CharP.cast_eq_zero, Nat.cast_zero]

lemma cycNext_ne_self (b : ℕ) (k : CycEdge b) : cycNext b k ≠ k := by
  intro h
  let r := (cycRingEquiv b).symm k
  have hr1 : cycRingEquiv b (r + 1) = cycRingEquiv b r := by
    rw [cycRingEquiv_add_one, Equiv.apply_symm_apply, h]
  have h10 : (1 : ZMod (cycRingLen b)) = 0 := by
    have heq := (cycRingEquiv b).injective hr1
    calc
      (1 : ZMod (cycRingLen b)) = (r + 1) - r := by ring
      _ = r - r := by rw [heq]
      _ = 0 := sub_self r
  have : Fact (1 < cycRingLen b) := ⟨by dsimp [cycRingLen, cycArmLen]; omega⟩
  exact one_ne_zero h10

lemma cycPrev_ne_self (b : ℕ) (k : CycEdge b) : cycPrev b k ≠ k := by
  intro h
  have := congrArg (cycNext b) h
  rw [cycNext_cycPrev] at this
  exact cycNext_ne_self b k this.symm

lemma cycNext_cycNext_ne_self (b : ℕ) (k : CycEdge b) :
    cycNext b (cycNext b k) ≠ k := by
  intro h
  let r := (cycRingEquiv b).symm k
  have hr2 : cycRingEquiv b (r + 1 + 1) = cycRingEquiv b r := by
    rw [cycRingEquiv_add_one, cycRingEquiv_add_one, Equiv.apply_symm_apply, h]
  have h20 : ((2 : ℕ) : ZMod (cycRingLen b)) = 0 := by
    have heq := (cycRingEquiv b).injective hr2
    calc
      ((2 : ℕ) : ZMod (cycRingLen b)) = (r + 1 + 1) - r := by push_cast; ring
      _ = r - r := by rw [heq]
      _ = 0 := sub_self r
  have hv := congrArg ZMod.val h20
  have hlt : 2 < cycRingLen b := by dsimp [cycRingLen, cycArmLen]; omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
  omega

/-! ### Cut-Bit Accounting on `cycSixFlowSnark b` and the Three Closed Ring Tracks -/

def cycCutBit (b : ℕ) (S : Finset (CycSnarkV b)) (e : CycSnarkE b) : ℕ :=
  b2n (decide ((cycSixFlowSnark b).src e ∈ S) != decide ((cycSixFlowSnark b).dst e ∈ S))

lemma sum_cycCutBit_le_card_cutEdges_of_injective
    {α : Type} [Fintype α] (b : ℕ) (S : Finset (CycSnarkV b))
    (emb : α → CycSnarkE b) (hemb : Function.Injective emb) :
    ∑ a : α, cycCutBit b S (emb a) ≤ (cutEdges (cycSixFlowSnark b) S).card := by
  classical
  have hcard : (cutEdges (cycSixFlowSnark b) S).card = ∑ e : CycSnarkE b, cycCutBit b S e := by
    have hmem : ∀ e : CycSnarkE b,
        e ∈ cutEdges (cycSixFlowSnark b) S ↔
          (decide ((cycSixFlowSnark b).src e ∈ S) !=
           decide ((cycSixFlowSnark b).dst e ∈ S)) = true := by
      intro e
      rw [mem_cutEdges_iff, CrossesCut]
      by_cases hs : (cycSixFlowSnark b).src e ∈ S <;>
        by_cases hd : (cycSixFlowSnark b).dst e ∈ S <;> simp [hs, hd]
    have heq : cutEdges (cycSixFlowSnark b) S =
        Finset.univ.filter (fun e : CycSnarkE b =>
          (decide ((cycSixFlowSnark b).src e ∈ S) !=
           decide ((cycSixFlowSnark b).dst e ∈ S)) = true) := by
      ext e; simp [hmem e]
    rw [heq, Finset.card_filter]
    exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hcard]
  let A : Finset (CycSnarkE b) := Finset.univ.image emb
  have himg : ∑ a : α, cycCutBit b S (emb a) = ∑ e ∈ A, cycCutBit b S e :=
    (Finset.sum_image (fun _ _ _ _ h => hemb h)).symm
  rw [himg]
  have hu : (Finset.univ \ A) ∪ A = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ A)
  rw [← hu, Finset.sum_union Finset.sdiff_disjoint]
  omega

def gadMask (b : ℕ) (S : Finset (CycSnarkV b)) (k : CycEdge b) (u : Fin 18) : Bool :=
  decide (CycSnarkV.gad k u ∈ S)

def yMaskCard (m : Fin 18 → Bool) : ℕ := ∑ u : Fin 18, b2n (m u)

def yIntCut (m : Fin 18 → Bool) : ℕ :=
  ∑ e : Fin 24, b2n (m (ySrc e) != m (yDst e))

def yLeftCut (m : Fin 18 → Bool) : ℕ := b2n (m 0) + b2n (m 4) + b2n (m 15)
def yRightCut (m : Fin 18 → Bool) : ℕ := b2n (m 3) + b2n (m 8) + b2n (m 1)

lemma yMaskCard_le_18 (m : Fin 18 → Bool) : yMaskCard m ≤ 18 := by
  calc
    yMaskCard m ≤ ∑ _u : Fin 18, 1 := Finset.sum_le_sum fun u _ => b2n_le_one (m u)
    _ = 18 := by simp

lemma yMaskCard_eq_18_iff (m : Fin 18 → Bool) :
    yMaskCard m = 18 ↔ ∀ u : Fin 18, m u = true := by
  constructor
  · intro h18 u
    by_contra hnot
    have hfalse : m u = false := by cases hx : m u <;> simp_all
    have hrest : ∑ w ∈ (Finset.univ.erase u : Finset (Fin 18)), b2n (m w) ≤ 17 := by
      calc
        ∑ w ∈ (Finset.univ.erase u : Finset (Fin 18)), b2n (m w)
            ≤ ∑ _w ∈ (Finset.univ.erase u : Finset (Fin 18)), 1 :=
              Finset.sum_le_sum fun w _ => b2n_le_one (m w)
        _ = 17 := by simp
    have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin 18))
      (fun w => b2n (m w)) (Finset.mem_univ u)).symm
    change yMaskCard m = _ at hsplit
    have hv0 : b2n (m u) = 0 := by simp [hfalse, b2n]
    omega
  · intro hall; dsimp [yMaskCard]; simp [hall, b2n]

lemma yMaskCard_eq_zero_iff (m : Fin 18 → Bool) :
    yMaskCard m = 0 ↔ ∀ u : Fin 18, m u = false := by
  constructor
  · intro h0 u
    by_contra hnot
    have htrue : m u = true := by cases hx : m u <;> simp_all
    have hle : b2n (m u) ≤ yMaskCard m :=
      Finset.single_le_sum (f := fun w => b2n (m w))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have hv1 : b2n (m u) = 1 := by simp [htrue, b2n]
    omega
  · intro hall; dsimp [yMaskCard]; simp [hall, b2n]

private def trackEmb (b : ℕ) :
    CycEdge b × (Fin 5 ⊕ Fin 4 ⊕ Fin 4) → CycSnarkE b
  | (k, .inl 0) => .yInt k 1
  | (k, .inl 1) => .yInt k 2
  | (k, .inl 2) => .yInt k 4
  | (k, .inl 3) => .mainR k
  | (k, .inl 4) => .mainL (cycNext b k)
  | (k, .inr (.inl 0)) => .yInt k 5
  | (k, .inr (.inl 1)) => .yInt k 7
  | (k, .inr (.inl 2)) => .yInt k 8
  | (k, .inr (.inl 3)) => .pass k 0
  | (k, .inr (.inr 0)) => .yInt k 19
  | (k, .inr (.inr 1)) => .yInt k 21
  | (k, .inr (.inr 2)) => .yInt k 23
  | (k, .inr (.inr 3)) => .pass k 1

private lemma cycNext_injective (b : ℕ) : Function.Injective (cycNext b) := by
  intro k₁ k₂ h
  have := congrArg (cycPrev b) h
  simpa [cycPrev_cycNext] using this

private lemma trackEmb_injective (b : ℕ) : Function.Injective (trackEmb b) := by
  rintro ⟨k₁, s₁⟩ ⟨k₂, s₂⟩ h
  rcases s₁ with a₁ | (b₁ | c₁) <;> rcases s₂ with a₂ | (b₂ | c₂)
  · fin_cases a₁ <;> fin_cases a₂ <;> simp [trackEmb] at h
    all_goals first | (subst h; rfl) | (rw [cycNext_injective b h])
  · fin_cases a₁ <;> fin_cases b₂ <;> simp [trackEmb] at h
  · fin_cases a₁ <;> fin_cases c₂ <;> simp [trackEmb] at h
  · fin_cases b₁ <;> fin_cases a₂ <;> simp [trackEmb] at h
  · fin_cases b₁ <;> fin_cases b₂ <;> simp [trackEmb] at h
    all_goals (subst h; rfl)
  · fin_cases b₁ <;> fin_cases c₂ <;> simp [trackEmb] at h
  · fin_cases c₁ <;> fin_cases a₂ <;> simp [trackEmb] at h
  · fin_cases c₁ <;> fin_cases b₂ <;> simp [trackEmb] at h
  · fin_cases c₁ <;> fin_cases c₂ <;> simp [trackEmb] at h
    all_goals (subst h; rfl)

lemma six_le_cutEdges_of_full_and_empty_gad (b : ℕ) (S : Finset (CycSnarkV b))
    (hfull : ∃ k₁ : CycEdge b, yMaskCard (gadMask b S k₁) = 18)
    (hemp : ∃ k₂ : CycEdge b, yMaskCard (gadMask b S k₂) = 0) :
    6 ≤ (cutEdges (cycSixFlowSnark b) S).card := by
  rcases hfull with ⟨k₁, hk₁⟩
  rcases hemp with ⟨k₂, hk₂⟩
  have hk₁_true := (yMaskCard_eq_18_iff _).mp hk₁
  have hk₂_false := (yMaskCard_eq_zero_iff _).mp hk₂
  have hL2 : 2 ≤ cycRingLen b := by dsimp [cycRingLen, cycArmLen]; omega
  let r₁ : ZMod (cycRingLen b) := (cycRingEquiv b).symm k₁
  let r₂ : ZMod (cycRingLen b) := (cycRingEquiv b).symm k₂
  have h5chain : ∀ a x1 x2 x3 x4 d : Bool, a ≠ d →
      1 ≤ b2n (a != x1) + b2n (x1 != x2) + b2n (x3 != x2) + b2n (x3 != x4) + b2n (x4 != d) := by
    decide
  have h4chain1 : ∀ a x1 x2 x3 d : Bool, a ≠ d →
      1 ≤ b2n (a != x1) + b2n (x2 != x1) + b2n (x2 != x3) + b2n (x3 != d) := by
    decide
  have h4chain2 : ∀ a x1 x2 x3 d : Bool, a ≠ d →
      1 ≤ b2n (x1 != a) + b2n (x1 != x2) + b2n (x2 != x3) + b2n (x3 != d) := by
    decide
  have hsum_le := sum_cycCutBit_le_card_cutEdges_of_injective b S (trackEmb b)
    (trackEmb_injective b)
  rw [Fintype.sum_prod_type] at hsum_le
  have hsplit :
      (∑ k : CycEdge b, ∑ s : Fin 5 ⊕ Fin 4 ⊕ Fin 4, cycCutBit b S (trackEmb b (k, s))) =
      (∑ k : CycEdge b, ∑ a : Fin 5, cycCutBit b S (trackEmb b (k, .inl a))) +
      (∑ k : CycEdge b, ∑ a : Fin 4, cycCutBit b S (trackEmb b (k, .inr (.inl a)))) +
      (∑ k : CycEdge b, ∑ a : Fin 4, cycCutBit b S (trackEmb b (k, .inr (.inr a)))) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  rw [hsplit] at hsum_le
  let P0 (r : ZMod (cycRingLen b)) : Bool := gadMask b S (cycRingEquiv b r) 0
  let P1 (r : ZMod (cycRingLen b)) : Bool := gadMask b S (cycRingEquiv b r) 4
  let P2 (r : ZMod (cycRingLen b)) : Bool := gadMask b S (cycRingEquiv b r) 15
  have hT0 : 2 ≤ ∑ k : CycEdge b, ∑ a : Fin 5, cycCutBit b S (trackEmb b (k, .inl a)) := by
    rw [← Equiv.sum_comp (cycRingEquiv b)]
    have hne0 : P0 r₁ ≠ P0 r₂ := by
      dsimp [P0, r₁, r₂]; simp [hk₁_true 0, hk₂_false 0]
    have htr := two_le_transitions_of_nonconst hL2 P0 hne0
    refine le_trans htr ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h
    · dsimp [P0] at h
      rw [cycRingEquiv_add_one] at h
      have h5 : (∑ a : Fin 5, cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl a))) =
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl 0)) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl 1)) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl 2)) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl 3)) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inl 4)) := by
        rw [Fin.sum_univ_five]
      rw [h5]
      dsimp [trackEmb, cycCutBit, cycSixFlowSnark, ySrc, yDst, gadMask] at h ⊢
      exact h5chain _ _ _ _ _ _ h
    · exact Nat.zero_le _
  have hT1 : 2 ≤ ∑ k : CycEdge b, ∑ a : Fin 4, cycCutBit b S (trackEmb b (k, .inr (.inl a))) := by
    rw [← Equiv.sum_comp (cycRingEquiv b)]
    have hne1 : P1 r₁ ≠ P1 r₂ := by
      dsimp [P1, r₁, r₂]; simp [hk₁_true 4, hk₂_false 4]
    have htr := two_le_transitions_of_nonconst hL2 P1 hne1
    refine le_trans htr ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h
    · dsimp [P1] at h
      rw [cycRingEquiv_add_one] at h
      have h4 : (∑ a : Fin 4, cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inl a)))) =
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inl 0))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inl 1))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inl 2))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inl 3))) := by
        rw [Fin.sum_univ_four]
      rw [h4]
      simp only [trackEmb, cycCutBit, cycSixFlowSnark, ySrc, yDst, yRightPass, yLeftPass, Fin.isValue, gadMask] at h ⊢
      exact h4chain1 _ _ _ _ _ h
    · exact Nat.zero_le _
  have hT2 : 2 ≤ ∑ k : CycEdge b, ∑ a : Fin 4, cycCutBit b S (trackEmb b (k, .inr (.inr a))) := by
    rw [← Equiv.sum_comp (cycRingEquiv b)]
    have hne2 : P2 r₁ ≠ P2 r₂ := by
      dsimp [P2, r₁, r₂]; simp [hk₁_true 15, hk₂_false 15]
    have htr := two_le_transitions_of_nonconst hL2 P2 hne2
    refine le_trans htr ?_
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h
    · dsimp [P2] at h
      rw [cycRingEquiv_add_one] at h
      have h4 : (∑ a : Fin 4, cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inr a)))) =
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inr 0))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inr 1))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inr 2))) +
          cycCutBit b S (trackEmb b (cycRingEquiv b r, .inr (.inr 3))) := by
        rw [Fin.sum_univ_four]
      rw [h4]
      simp only [trackEmb, cycCutBit, cycSixFlowSnark, ySrc, yDst, yRightPass, yLeftPass, Fin.isValue, gadMask] at h ⊢
      exact h4chain2 _ _ _ _ _ h
    · exact Nat.zero_le _
  omega

/-! ### Part 3: Factored `18`-Vertex Gadget Cut-Mask Bounds (`Y = J₅ \ {1, 6}`) -/

private def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  b2n b0 + 2 * b2n b1 + 4 * b2n b2 + 8 * b2n b3 + 16 * b2n b4 + 32 * b2n b5

private def pop6 (b0 b1 b2 b3 b4 b5 : Bool) : ℕ :=
  b2n b0 + b2n b1 + b2n b2 + b2n b3 + b2n b4 + b2n b5

private def cutAFast (m7 m8 m9 m15 m16 m17 m0 m1 m2 m3 m4 m5 : Bool) : ℕ :=
  let _ := (m8, m15)
  b2n (m0 != m1) + b2n (m0 != m2) + b2n (m2 != m5) + b2n (m3 != m4) + b2n (m3 != m5) +
  b2n (m4 != m7) + b2n (m5 != m9) + b2n (m16 != m2) + b2n (m17 != m1)

private def cutBCDFast (m7 m8 m9 m15 m16 m17 m6 m10 m11 m12 m13 m14 : Bool) : ℕ :=
  b2n (m6 != m7) + b2n (m6 != m8) + b2n (m6 != m9) +
  b2n (m7 != m11) + b2n (m8 != m12) + b2n (m9 != m13) +
  b2n (m10 != m11) + b2n (m10 != m12) + b2n (m10 != m13) +
  b2n (m11 != m15) + b2n (m12 != m16) + b2n (m13 != m17) +
  b2n (m14 != m15) + b2n (m14 != m16) + b2n (m14 != m17)

private def minBCD (idx s : ℕ) : ℕ :=
  match idx with
  | 0 => match s with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 9 | _ => 12
  | 1 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 2 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 3 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 4 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 5 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 6 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 7 => match s with | 0 => 6 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 6
  | 8 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 9 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 10 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 11 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 12 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 13 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 14 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 15 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 16 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 17 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 18 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 19 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 20 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 21 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 22 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 23 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 24 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 25 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 26 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 27 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 28 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 29 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 30 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 31 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | 32 => match s with | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 10
  | 33 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 34 => match s with | 0 => 4 | 1 => 5 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 35 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 36 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | _ => 8
  | 37 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 38 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 39 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 40 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 41 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 42 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 43 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 44 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 45 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 46 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 47 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | 48 => match s with | 0 => 4 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 8
  | 49 => match s with | 0 => 6 | 1 => 5 | 2 => 6 | 3 => 7 | 4 => 6 | 5 => 5 | _ => 6
  | 50 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 51 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 52 => match s with | 0 => 6 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 5 | _ => 6
  | 53 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 6 | 5 => 5 | _ => 4
  | 54 => match s with | 0 => 8 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 55 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | 56 => match s with | 0 => 6 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 6
  | 57 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 58 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 59 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | 60 => match s with | 0 => 8 | 1 => 5 | 2 => 4 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 4
  | 61 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | 62 => match s with | 0 => 10 | 1 => 7 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 2
  | _ => match s with | 0 => 12 | 1 => 9 | 2 => 6 | 3 => 5 | 4 => 4 | 5 => 3 | _ => 0

private lemma minBCD_le_cutBCDFast :
    ∀ m7 m8 m9 m15 m16 m17 m6 m10 m11 m12 m13 m14 : Bool,
      minBCD (pack6 m7 m8 m9 m15 m16 m17) (pop6 m6 m10 m11 m12 m13 m14) ≤
        cutBCDFast m7 m8 m9 m15 m16 m17 m6 m10 m11 m12 m13 m14 := by
  decide

private lemma pop6_le_six (b0 b1 b2 b3 b4 b5 : Bool) :
    pop6 b0 b1 b2 b3 b4 b5 < 7 := by
  have h0 := b2n_le_one b0; have h1 := b2n_le_one b1; have h2 := b2n_le_one b2
  have h3 := b2n_le_one b3; have h4 := b2n_le_one b4; have h5 := b2n_le_one b5
  dsimp [pop6]; omega

private lemma yMask_factored_bounds :
    ∀ (m7 m8 m9 m15 m16 m17 m0 m1 m2 m3 m4 m5 : Bool) (sB : Fin 7),
      let tot := pop6 m7 m8 m9 m15 m16 m17 + pop6 m0 m1 m2 m3 m4 m5 + sB.1
      let ic := cutAFast m7 m8 m9 m15 m16 m17 m0 m1 m2 m3 m4 m5 +
                minBCD (pack6 m7 m8 m9 m15 m16 m17) sB.1
      let cL := b2n m0 + b2n m4 + b2n m15
      let cR := b2n m3 + b2n m8 + b2n m1
      (0 < tot → tot < 18 →
        2 ≤ ic ∧
        3 ≤ ic + cL + cR ∧
        (ic + cL + cR ≤ 5 → tot ≤ 3) ∧
        (cL + ic ≤ 3 → (tot = 1 ∨ (tot = 2 ∧ cL + ic = 3))) ∧
        (ic + cR ≤ 3 → (tot = 1 ∨ (tot = 2 ∧ ic + cR == 3)))) := by
  decide

private lemma yMaskCard_eq_pops (m : Fin 18 → Bool) :
    yMaskCard m =
      pop6 (m 7) (m 8) (m 9) (m 15) (m 16) (m 17) +
      pop6 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) +
      pop6 (m 6) (m 10) (m 11) (m 12) (m 13) (m 14) := by
  have h18 : ∀ f : Fin 18 → ℕ, (∑ u : Fin 18, f u) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 + f 16 + f 17 := by
    intro f
    have : (Finset.univ : Finset (Fin 18)) =
        {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17} := by decide
    rw [this]
    simp [Finset.sum_insert, add_assoc]
  dsimp [yMaskCard, pop6]
  rw [h18]
  ac_rfl

private lemma yIntCut_eq_fast (m : Fin 18 → Bool) :
    yIntCut m =
      cutAFast (m 7) (m 8) (m 9) (m 15) (m 16) (m 17) (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) +
      cutBCDFast (m 7) (m 8) (m 9) (m 15) (m 16) (m 17)
        (m 6) (m 10) (m 11) (m 12) (m 13) (m 14) := by
  have h24 : ∀ f : Fin 24 → ℕ, (∑ e : Fin 24, f e) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
    intro f
    have : (Finset.univ : Finset (Fin 24)) =
        {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23} := by decide
    rw [this]
    simp [Finset.sum_insert, add_assoc]
  dsimp [yIntCut]
  rw [h24]
  dsimp [ySrc, yDst, cutAFast, cutBCDFast]
  ac_rfl

lemma yMask_mixed_bounds (m : Fin 18 → Bool)
    (hpos : 0 < yMaskCard m) (hlt : yMaskCard m < 18) :
    2 ≤ yIntCut m ∧
    3 ≤ yIntCut m + yLeftCut m + yRightCut m ∧
    (yIntCut m + yLeftCut m + yRightCut m ≤ 5 → yMaskCard m ≤ 3) ∧
    (yLeftCut m + yIntCut m ≤ 3 →
      (yMaskCard m = 1 ∨ (yMaskCard m = 2 ∧ yLeftCut m + yIntCut m = 3))) ∧
    (yIntCut m + yRightCut m ≤ 3 →
      (yMaskCard m = 1 ∨ (yMaskCard m = 2 ∧ yIntCut m + yRightCut m = 3))) := by
  let sB : Fin 7 := ⟨pop6 (m 6) (m 10) (m 11) (m 12) (m 13) (m 14),
    pop6_le_six (m 6) (m 10) (m 11) (m 12) (m 13) (m 14)⟩
  have hcard : yMaskCard m =
      pop6 (m 7) (m 8) (m 9) (m 15) (m 16) (m 17) +
      pop6 (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) + sB.1 := yMaskCard_eq_pops m
  have hic_le :
      cutAFast (m 7) (m 8) (m 9) (m 15) (m 16) (m 17) (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) +
        minBCD (pack6 (m 7) (m 8) (m 9) (m 15) (m 16) (m 17)) sB.1 ≤ yIntCut m := by
    rw [yIntCut_eq_fast]
    have hle := minBCD_le_cutBCDFast (m 7) (m 8) (m 9) (m 15) (m 16) (m 17)
      (m 6) (m 10) (m 11) (m 12) (m 13) (m 14)
    dsimp [sB]; omega
  have hpos' := hcard ▸ hpos
  have hlt' := hcard ▸ hlt
  rcases yMask_factored_bounds (m 7) (m 8) (m 9) (m 15) (m 16) (m 17)
      (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) sB hpos' hlt' with
    ⟨h1, h2, h3, h4, h5⟩
  dsimp [yLeftCut, yRightCut]
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hcard]; exact h3 (by omega)
  · rw [hcard]
    rcases h4 (by omega) with ha | ⟨ha, hb⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, by omega⟩
  · rw [hcard]
    rcases h5 (by omega) with ha | ⟨ha, hb⟩
    · exact Or.inl ha
    · have hb' : _ = 3 := beq_iff_eq.mp hb; exact Or.inr ⟨ha, by omega⟩

/-! ### Part 4: Local Leaf-Peeling Lemmas on Singleton and `≤ 3`-Vertex Isolated Gadgets -/

private lemma ySrc_ne_yDst (e : Fin 24) : ySrc e ≠ yDst e := by
  revert e; decide

private lemma card_internalIncident_le_one_of_singleton_left_empty
    (b : ℕ) (T : Finset (CycSnarkV b)) (k : CycEdge b) (w : Fin 18)
    (huniq : ∀ u : Fin 18, CycSnarkV.gad k u ∈ T ↔ u = w)
    (hprev : ∀ u : Fin 18, CycSnarkV.gad (cycPrev b k) u ∉ T) :
    (internalIncident (cycSixFlowSnark b) T (.gad k w)).card ≤ 1 := by
  let extSet : Finset (CycSnarkE b) :=
    if w = 0 then {.mainL k}
    else if w = 3 then {.mainR k}
    else if w = 8 then {.pass k 0}
    else if w = 1 then {.pass k 1}
    else ∅
  have hsub : internalIncident (cycSixFlowSnark b) T (.gad k w) ⊆ extSet := by
    intro e he
    simp only [internalIncident, Finset.mem_filter, mem_incidentEdges_iff] at he
    rcases he with ⟨hinc, hsT, hdT⟩
    cases e with
    | rem _ =>
      rcases hinc with hs | hd
      · simp [cycSixFlowSnark] at hs
      · simp [cycSixFlowSnark] at hd
    | mainL k' =>
      rcases hinc with hs | hd
      · simp [cycSixFlowSnark] at hs
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hw0⟩
        dsimp [extSet]; rw [← hw0]; simp
    | mainR k' =>
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hw3⟩
        dsimp [extSet]; rw [← hw3]; simp
      · simp [cycSixFlowSnark] at hd
    | pass k' t =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hw_rp⟩
        dsimp [extSet]; rw [← hw_rp]
        fin_cases t <;> simp [yRightPass]
      · rcases CycSnarkV.gad.inj hd with ⟨hk_eq, _⟩
        have hk'_eq : k' = cycPrev b k := (cycNext_eq_iff b k' k).mp hk_eq
        rw [hk'_eq] at hsT
        exact False.elim (hprev _ hsT)
    | yInt k' e₀ =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hsw⟩
        have hdw : yDst e₀ = w := (huniq _).mp hdT
        exact False.elim (ySrc_ne_yDst e₀ (hsw.trans hdw.symm))
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hdw⟩
        have hsw : ySrc e₀ = w := (huniq _).mp hsT
        exact False.elim (ySrc_ne_yDst e₀ (hsw.trans hdw.symm))
  have hcard_le1 : extSet.card ≤ 1 := by
    dsimp [extSet]; repeat (split_ifs <;> simp)
  exact le_trans (Finset.card_le_card hsub) hcard_le1

private lemma card_internalIncident_le_one_of_singleton_right_empty
    (b : ℕ) (T : Finset (CycSnarkV b)) (k : CycEdge b) (w : Fin 18)
    (huniq : ∀ u : Fin 18, CycSnarkV.gad k u ∈ T ↔ u = w)
    (hnext : ∀ u : Fin 18, CycSnarkV.gad (cycNext b k) u ∉ T) :
    (internalIncident (cycSixFlowSnark b) T (.gad k w)).card ≤ 1 := by
  let extSet : Finset (CycSnarkE b) :=
    if w = 0 then {.mainL k}
    else if w = 3 then {.mainR k}
    else if w = 4 then {.pass (cycPrev b k) 0}
    else if w = 15 then {.pass (cycPrev b k) 1}
    else ∅
  have hsub : internalIncident (cycSixFlowSnark b) T (.gad k w) ⊆ extSet := by
    intro e he
    simp only [internalIncident, Finset.mem_filter, mem_incidentEdges_iff] at he
    rcases he with ⟨hinc, hsT, hdT⟩
    cases e with
    | rem _ =>
      rcases hinc with hs | hd
      · simp [cycSixFlowSnark] at hs
      · simp [cycSixFlowSnark] at hd
    | mainL k' =>
      rcases hinc with hs | hd
      · simp [cycSixFlowSnark] at hs
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hw0⟩
        dsimp [extSet]; rw [← hw0]; simp
    | mainR k' =>
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hw3⟩
        dsimp [extSet]; rw [← hw3]; simp
      · simp [cycSixFlowSnark] at hd
    | pass k' t =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, _⟩
        exact False.elim (hnext _ hdT)
      · rcases CycSnarkV.gad.inj hd with ⟨hk_eq, hw_lp⟩
        have hk'_eq : k' = cycPrev b k := (cycNext_eq_iff b k' k).mp hk_eq
        subst hk'_eq; dsimp [extSet]; rw [← hw_lp]
        fin_cases t <;> simp [yLeftPass]
    | yInt k' e₀ =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hsw⟩
        have hdw : yDst e₀ = w := (huniq _).mp hdT
        exact False.elim (ySrc_ne_yDst e₀ (hsw.trans hdw.symm))
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hdw⟩
        have hsw : ySrc e₀ = w := (huniq _).mp hsT
        exact False.elim (ySrc_ne_yDst e₀ (hsw.trans hdw.symm))
  have hcard_le1 : extSet.card ≤ 1 := by
    dsimp [extSet]; repeat (split_ifs <;> simp)
  exact le_trans (Finset.card_le_card hsub) hcard_le1

private def yUpperDeg (u1 u2 u3 w : Fin 18) : ℕ :=
  (if w = 0 ∨ w = 3 then 1 else 0) +
  ((Finset.univ : Finset (Fin 24)).filter (fun e =>
    (ySrc e = w ∧ (yDst e = u1 ∨ yDst e = u2 ∨ yDst e = u3)) ∨
    (yDst e = w ∧ (ySrc e = u1 ∨ ySrc e = u2 ∨ ySrc e = u3)))).card

private lemma exists_leaf_of_triple :
    ∀ u1 u2 u3 : Fin 18,
      yUpperDeg u1 u2 u3 u1 ≤ 1 ∨
      yUpperDeg u1 u2 u3 u2 ≤ 1 ∨
      yUpperDeg u1 u2 u3 u3 ≤ 1 := by
  decide

private lemma card_internalIncident_le_yUpperDeg
    (b : ℕ) (T : Finset (CycSnarkV b)) (k : CycEdge b) (u1 u2 u3 w : Fin 18)
    (hsub : ∀ u : Fin 18, CycSnarkV.gad k u ∈ T → u = u1 ∨ u = u2 ∨ u = u3)
    (hprev : ∀ u : Fin 18, CycSnarkV.gad (cycPrev b k) u ∉ T)
    (hnext : ∀ u : Fin 18, CycSnarkV.gad (cycNext b k) u ∉ T) :
    (internalIncident (cycSixFlowSnark b) T (.gad k w)).card ≤ yUpperDeg u1 u2 u3 w := by
  let extSet : Finset (CycSnarkE b) :=
    if w = 0 then {.mainL k} else if w = 3 then {.mainR k} else ∅
  let intMap : Fin 24 → CycSnarkE b := fun e => .yInt k e
  let intIdx : Finset (Fin 24) := Finset.univ.filter (fun e =>
    (ySrc e = w ∧ (yDst e = u1 ∨ yDst e = u2 ∨ yDst e = u3)) ∨
    (yDst e = w ∧ (ySrc e = u1 ∨ ySrc e = u2 ∨ ySrc e = u3)))
  have hsub_set : internalIncident (cycSixFlowSnark b) T (.gad k w) ⊆
      extSet ∪ intIdx.image intMap := by
    intro e he
    simp only [internalIncident, Finset.mem_filter, mem_incidentEdges_iff] at he
    rcases he with ⟨hinc, hsT, hdT⟩
    cases e with
    | rem _ =>
      rcases hinc with hs | hd
      · simp [cycSixFlowSnark] at hs
      · simp [cycSixFlowSnark] at hd
    | mainL k' =>
      dsimp [cycSixFlowSnark] at hinc
      rcases hinc with hs | hd
      · simp at hs
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hw0⟩
        exact Finset.mem_union_left _ (by dsimp [extSet]; rw [← hw0]; simp)
    | mainR k' =>
      dsimp [cycSixFlowSnark] at hinc
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hw3⟩
        exact Finset.mem_union_left _ (by dsimp [extSet]; rw [← hw3]; simp)
      · simp at hd
    | pass k' t =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, _⟩
        exact False.elim (hnext (yLeftPass t) hdT)
      · rcases CycSnarkV.gad.inj hd with ⟨hk_eq, _⟩
        have hk'_eq : k' = cycPrev b k := (cycNext_eq_iff b k' k).mp hk_eq
        rw [hk'_eq] at hsT
        exact False.elim (hprev (yRightPass t) hsT)
    | yInt k' e₀ =>
      dsimp [cycSixFlowSnark] at hinc hsT hdT
      rcases hinc with hs | hd
      · rcases CycSnarkV.gad.inj hs with ⟨rfl, hsrc_w⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₀, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hsrc_w, hsub _ hdT⟩⟩
      · rcases CycSnarkV.gad.inj hd with ⟨rfl, hdst_w⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₀, ?_, rfl⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hdst_w, hsub _ hsT⟩⟩
  have hext_card : extSet.card = (if w = 0 ∨ w = 3 then 1 else 0) := by
    dsimp [extSet]
    by_cases h0 : w = 0
    · subst h0; simp
    · by_cases h3 : w = 3
      · subst h3; simp
      · simp [h0, h3]
  calc
    (internalIncident (cycSixFlowSnark b) T (.gad k w)).card
        ≤ (extSet ∪ intIdx.image intMap).card := Finset.card_le_card hsub_set
    _ ≤ extSet.card + (intIdx.image intMap).card := Finset.card_union_le _ _
    _ ≤ extSet.card + intIdx.card := Nat.add_le_add_left Finset.card_image_le _
    _ = yUpperDeg u1 u2 u3 w := by rw [hext_card]; rfl

private lemma finset_eq_triple_of_nonempty_card_le_three {α : Type} [DecidableEq α]
    (U : Finset α) (hne : U.Nonempty) (hle : U.card ≤ 3) :
    ∃ u1 u2 u3 : α, U = {u1, u2, u3} := by
  have hc : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 := by
    have hpos := Finset.Nonempty.card_pos hne; omega
  rcases hc with h1 | h2 | h3
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    exact ⟨a, a, a, by ext x; simp⟩
  · rcases Finset.card_eq_two.mp h2 with ⟨a, d, _, rfl⟩
    exact ⟨a, d, d, by ext x; simp⟩
  · rcases Finset.card_eq_three.mp h3 with ⟨a, d, c, _, _, _, rfl⟩
    exact ⟨a, d, c, rfl⟩

private lemma yMaskCard_eq_card_filter (b : ℕ) (T : Finset (CycSnarkV b)) (k : CycEdge b) :
    yMaskCard (gadMask b T k) =
      ((Finset.univ : Finset (Fin 18)).filter (fun u => CycSnarkV.gad k u ∈ T)).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun u _ => by dsimp [yMaskCard, gadMask, b2n]; split_ifs <;> simp_all

private lemma not_containsCycleIn_of_single_active_le_three
    (b : ℕ) (k₀ : CycEdge b) :
    ∀ (n : ℕ) (T : Finset (CycSnarkV b)),
      ((Finset.univ : Finset (Fin 18)).filter (fun u => CycSnarkV.gad k₀ u ∈ T)).card = n →
      n ≤ 3 →
      (∀ k : CycEdge b, k ≠ k₀ → ∀ u : Fin 18, CycSnarkV.gad k u ∉ T) →
      ¬ ContainsCycleIn (cycSixFlowSnark b) T
  | 0, T, hcard0, _, hother => by
    have hk0_emp : ∀ u : Fin 18, CycSnarkV.gad k₀ u ∉ T := by
      have hemp := Finset.card_eq_zero.mp hcard0
      intro u hu
      have : u ∈ (Finset.univ : Finset (Fin 18)).filter (fun u => CycSnarkV.gad k₀ u ∈ T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hemp] at this; exact Finset.notMem_empty u this
    refine not_containsCycleIn_of_no_gad b T fun k u => ?_
    by_cases hk : k = k₀
    · subst hk; exact hk0_emp u
    · exact hother k hk u
  | n + 1, T, hcard, hle3, hother => by
    intro hcyc
    let U : Finset (Fin 18) := Finset.univ.filter (fun u => CycSnarkV.gad k₀ u ∈ T)
    have hU_card : U.card = n + 1 := hcard
    have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
    rcases finset_eq_triple_of_nonempty_card_le_three U hU_ne (by omega) with
      ⟨u1, u2, u3, hU_eq⟩
    have hu_in_U : ∀ x ∈ ({u1, u2, u3} : Finset (Fin 18)), CycSnarkV.gad k₀ x ∈ T := by
      intro x hx
      rw [← hU_eq] at hx
      exact (Finset.mem_filter.mp hx).2
    have hsub : ∀ u : Fin 18, CycSnarkV.gad k₀ u ∈ T → u = u1 ∨ u = u2 ∨ u = u3 := by
      intro u hu
      have hmem : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hU_eq] at hmem
      simpa using hmem
    have hprev : ∀ u : Fin 18, CycSnarkV.gad (cycPrev b k₀) u ∉ T :=
      hother (cycPrev b k₀) (cycPrev_ne_self b k₀)
    have hnext : ∀ u : Fin 18, CycSnarkV.gad (cycNext b k₀) u ∉ T :=
      hother (cycNext b k₀) (cycNext_ne_self b k₀)
    have hex_w : ∃ w : Fin 18, CycSnarkV.gad k₀ w ∈ T ∧ yUpperDeg u1 u2 u3 w ≤ 1 := by
      rcases exists_leaf_of_triple u1 u2 u3 with h1 | h2 | h3
      · exact ⟨u1, hu_in_U u1 (by simp), h1⟩
      · exact ⟨u2, hu_in_U u2 (by simp), h2⟩
      · exact ⟨u3, hu_in_U u3 (by simp), h3⟩
    rcases hex_w with ⟨w, hwT, hw_deg⟩
    have hdeg_le1 : (internalIncident (cycSixFlowSnark b) T (.gad k₀ w)).card ≤ 1 :=
      le_trans (card_internalIncident_le_yUpperDeg b T k₀ u1 u2 u3 w hsub hprev hnext) hw_deg
    have hcyc' := containsCycleIn_erase_of_card_internalIncident_le_one
      (cycSixFlowSnark b) (cycSixFlowSnark_loopless b) T (.gad k₀ w) hdeg_le1 hcyc
    let T' := T.erase (.gad k₀ w)
    have hU'_eq : Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₀ u ∈ T') = U.erase w := by
      ext u; simp [U, T']
    have hcard' : (Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₀ u ∈ T')).card = n := by
      rw [hU'_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwT⟩), hU_card]
      rfl
    have hother' : ∀ k : CycEdge b, k ≠ k₀ → ∀ u : Fin 18, CycSnarkV.gad k u ∉ T' :=
      fun k hk u hu => hother k hk u (Finset.mem_of_mem_erase hu)
    exact not_containsCycleIn_of_single_active_le_three b k₀ n T' hcard' (by omega) hother' hcyc'

/-! ### Part 5: Non-`.rem` Cut Accounting and Main Cyclic `6`-Edge-Connectivity Theorem -/

private def nonRemEmb (b : ℕ) :
    (CycEdge b × Fin 24) ⊕ (CycEdge b × Fin 4) → CycSnarkE b
  | .inl (k, e) => .yInt k e
  | .inr (k, 0) => .mainR k
  | .inr (k, 1) => .mainL (cycNext b k)
  | .inr (k, 2) => .pass k 0
  | .inr (k, 3) => .pass k 1

private lemma nonRemEmb_injective (b : ℕ) : Function.Injective (nonRemEmb b) := by
  rintro (⟨k₁, e₁⟩ | ⟨k₁, s₁⟩) (⟨k₂, e₂⟩ | ⟨k₂, s₂⟩) h
  · rcases CycSnarkE.yInt.inj h with ⟨rfl, rfl⟩; rfl
  · fin_cases s₂ <;> simp [nonRemEmb] at h
  · fin_cases s₁ <;> simp [nonRemEmb] at h
  · fin_cases s₁ <;> fin_cases s₂ <;> simp [nonRemEmb] at h
    all_goals first | (subst h; rfl) | (rw [cycNext_injective b h])

private def juncCut (b : ℕ) (T : Finset (CycSnarkV b)) (k : CycEdge b) : ℕ :=
  ∑ s : Fin 4, cycCutBit b T (nonRemEmb b (.inr (k, s)))

private lemma sum_yIntCut_add_juncCut_le (b : ℕ) (T : Finset (CycSnarkV b)) :
    (∑ k : CycEdge b, yIntCut (gadMask b T k)) +
    (∑ k : CycEdge b, juncCut b T k) ≤
      (cutEdges (cycSixFlowSnark b) T).card := by
  have hle := sum_cycCutBit_le_card_cutEdges_of_injective b T (nonRemEmb b) (nonRemEmb_injective b)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type] at hle
  have hy : (∑ k : CycEdge b, ∑ e : Fin 24, cycCutBit b T (nonRemEmb b (.inl (k, e)))) =
      ∑ k : CycEdge b, yIntCut (gadMask b T k) := rfl
  rw [hy] at hle
  exact hle

private lemma yLeftCut_le_juncCut_of_prev_empty (b : ℕ) (T : Finset (CycSnarkV b))
    (k : CycEdge b) (hemp : yMaskCard (gadMask b T (cycPrev b k)) = 0) :
    yLeftCut (gadMask b T k) ≤ juncCut b T (cycPrev b k) := by
  have hfalse := (yMaskCard_eq_zero_iff _).mp hemp
  have htri : ∀ x c : Bool, b2n c ≤ b2n (false != x) + b2n (x != c) := by decide
  have hf_bne : ∀ c : Bool, b2n (false != c) = b2n c := by decide
  dsimp [juncCut]
  rw [Fin.sum_univ_four]
  have he0 : nonRemEmb b (.inr (cycPrev b k, 0)) = .mainR (cycPrev b k) := rfl
  have he1 : nonRemEmb b (.inr (cycPrev b k, 1)) = .mainL k := by
    dsimp [nonRemEmb]; rw [cycNext_cycPrev]
  have he2 : nonRemEmb b (.inr (cycPrev b k, 2)) = .pass (cycPrev b k) 0 := rfl
  have he3 : nonRemEmb b (.inr (cycPrev b k, 3)) = .pass (cycPrev b k) 1 := rfl
  rw [he0, he1, he2, he3]
  simp only [cycCutBit, cycSixFlowSnark, yRightPass, yLeftPass, cycNext_cycPrev,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  change yLeftCut (gadMask b T k) ≤
    b2n (gadMask b T (cycPrev b k) 3 != decide (CycSnarkV.base (cycStart b k) ∈ T)) +
    b2n (decide (CycSnarkV.base (cycStart b k) ∈ T) != gadMask b T k 0) +
    b2n (gadMask b T (cycPrev b k) 8 != gadMask b T k 4) +
    b2n (gadMask b T (cycPrev b k) 1 != gadMask b T k 15)
  have h0 := htri (decide (CycSnarkV.base (cycStart b k) ∈ T)) (gadMask b T k 0)
  rw [hfalse 3, hfalse 8, hfalse 1]
  simp only [hf_bne] at h0 ⊢
  dsimp [yLeftCut]; omega

private lemma yRightCut_le_juncCut_of_next_empty (b : ℕ) (T : Finset (CycSnarkV b))
    (k : CycEdge b) (hemp : yMaskCard (gadMask b T (cycNext b k)) = 0) :
    yRightCut (gadMask b T k) ≤ juncCut b T k := by
  have hfalse := (yMaskCard_eq_zero_iff _).mp hemp
  have htri : ∀ a x : Bool, b2n a ≤ b2n (a != x) + b2n (x != false) := by decide
  have hf_bne : ∀ a : Bool, b2n (a != false) = b2n a := by decide
  dsimp [juncCut]
  rw [Fin.sum_univ_four]
  simp only [nonRemEmb, cycCutBit, cycSixFlowSnark, yRightPass, yLeftPass,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  change yRightCut (gadMask b T k) ≤
    b2n (gadMask b T k 3 != decide (CycSnarkV.base (cycStart b (cycNext b k)) ∈ T)) +
    b2n (decide (CycSnarkV.base (cycStart b (cycNext b k)) ∈ T) != gadMask b T (cycNext b k) 0) +
    b2n (gadMask b T k 8 != gadMask b T (cycNext b k) 4) +
    b2n (gadMask b T k 1 != gadMask b T (cycNext b k) 15)
  have h0 := htri (gadMask b T k 3) (decide (CycSnarkV.base (cycStart b (cycNext b k)) ∈ T))
  rw [hfalse 0, hfalse 4, hfalse 15]
  simp only [hf_bne] at h0 ⊢
  dsimp [yRightCut]; omega

private lemma sum_two_le_univ {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ℕ) {x y : α} (hxy : x ≠ y) :
    f x + f y ≤ ∑ a : α, f a := by
  have hsub : ({x, y} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  calc
    f x + f y = ∑ a ∈ ({x, y} : Finset α), f a := (Finset.sum_pair hxy).symm
    _ ≤ ∑ a : α, f a := Finset.sum_le_sum_of_subset hsub

private lemma sum_four_le_univ {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ℕ) {x1 x2 x3 x4 : α}
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) :
    f x1 + f x2 + f x3 + f x4 ≤ ∑ a : α, f a := by
  let S : Finset α := {x1, x2, x3, x4}
  have hsum : ∑ a ∈ S, f a = f x1 + f x2 + f x3 + f x4 := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34]
    omega
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

private lemma not_containsCycleIn_of_no_full_gad_cut_le_five
    (b : ℕ) (T : Finset (CycSnarkV b))
    (hcut : (cutEdges (cycSixFlowSnark b) T).card ≤ 5)
    (hnofull : ∀ k : CycEdge b, yMaskCard (gadMask b T k) < 18) :
    ¬ ContainsCycleIn (cycSixFlowSnark b) T := by
  have hnonrem : (∑ k : CycEdge b, yIntCut (gadMask b T k)) +
      (∑ k : CycEdge b, juncCut b T k) ≤ 5 :=
    le_trans (sum_yIntCut_add_juncCut_le b T) hcut
  generalize hAct_def :
      (Finset.univ.filter (fun k : CycEdge b => 0 < yMaskCard (gadMask b T k))) = Active
  have hmem_Act : ∀ k : CycEdge b, k ∈ Active ↔ 0 < yMaskCard (gadMask b T k) := by
    intro k; rw [← hAct_def]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hAct_ge2 : ∀ k ∈ Active, 2 ≤ yIntCut (gadMask b T k) := by
    intro k hk
    exact (yMask_mixed_bounds _ ((hmem_Act k).mp hk) (hnofull k)).1
  have hAct_card_le2 : Active.card ≤ 2 := by
    have h2 : 2 * Active.card ≤ ∑ k : CycEdge b, yIntCut (gadMask b T k) := by
      calc
        2 * Active.card = ∑ _k ∈ Active, 2 := by simp [mul_comm]
        _ ≤ ∑ k ∈ Active, yIntCut (gadMask b T k) := Finset.sum_le_sum hAct_ge2
        _ ≤ ∑ k : CycEdge b, yIntCut (gadMask b T k) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Active)
    omega
  have hemp_of_not_mem : ∀ k : CycEdge b, k ∉ Active →
      yMaskCard (gadMask b T k) = 0 := by
    intro k hk
    rw [hmem_Act, not_lt, Nat.le_zero] at hk
    exact hk
  have hnot_gad_of_not_mem : ∀ k : CycEdge b, k ∉ Active →
      ∀ u : Fin 18, CycSnarkV.gad k u ∉ T := by
    intro k hk u
    have h0 := (yMaskCard_eq_zero_iff _).mp (hemp_of_not_mem k hk) u
    dsimp [gadMask] at h0
    simpa using h0
  have hcases : Active.card = 0 ∨ Active.card = 1 ∨ Active.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hemp := Finset.card_eq_zero.mp h0
    exact not_containsCycleIn_of_no_gad b T fun k u =>
      hnot_gad_of_not_mem k (by simp [hemp]) u
  · rcases Finset.card_eq_one.mp h1 with ⟨k₀, hk₀_eq⟩
    have hk₀_mem : k₀ ∈ Active := by rw [hk₀_eq]; exact Finset.mem_singleton_self k₀
    have hk₀_pos : 0 < yMaskCard (gadMask b T k₀) := ((hmem_Act k₀).mp hk₀_mem)
    have hprev_out : cycPrev b k₀ ∉ Active := by
      rw [hk₀_eq, Finset.mem_singleton]; exact cycPrev_ne_self b k₀
    have hnext_out : cycNext b k₀ ∉ Active := by
      rw [hk₀_eq, Finset.mem_singleton]; exact cycNext_ne_self b k₀
    have hjL := yLeftCut_le_juncCut_of_prev_empty b T k₀ (hemp_of_not_mem _ hprev_out)
    have hjR := yRightCut_le_juncCut_of_next_empty b T k₀ (hemp_of_not_mem _ hnext_out)
    have hj_sum := sum_two_le_univ (juncCut b T) (cycPrev_ne_self b k₀)
    have hic_le : yIntCut (gadMask b T k₀) ≤ ∑ k : CycEdge b, yIntCut (gadMask b T k) :=
      Finset.single_le_sum (f := fun k => yIntCut (gadMask b T k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
    have htot5 : yIntCut (gadMask b T k₀) + yLeftCut (gadMask b T k₀) +
        yRightCut (gadMask b T k₀) ≤ 5 := by omega
    have hsz3 : yMaskCard (gadMask b T k₀) ≤ 3 :=
      (yMask_mixed_bounds _ hk₀_pos (hnofull k₀)).2.2.1 htot5
    rw [yMaskCard_eq_card_filter] at hsz3
    exact not_containsCycleIn_of_single_active_le_three b k₀ _ T rfl hsz3
      (fun k hk => hnot_gad_of_not_mem k (by rw [hk₀_eq, Finset.mem_singleton]; exact hk))
  · rcases Finset.card_eq_two.mp h2 with ⟨p, q, hpq_ne, hAct_eq⟩
    have hadj_aux : ∀ k₁ k₂ : CycEdge b,
        k₁ ≠ k₂ → Active = {k₁, k₂} → cycNext b k₁ = k₂ →
        ¬ ContainsCycleIn (cycSixFlowSnark b) T := by
      intro k₁ k₂ hk12 hAeq hnext12 hcyc
      have hk₁_mem : k₁ ∈ Active := by rw [hAeq]; simp
      have hk₂_mem : k₂ ∈ Active := by rw [hAeq]; simp
      have hk₁_pos : 0 < yMaskCard (gadMask b T k₁) := ((hmem_Act k₁).mp hk₁_mem)
      have hk₂_pos : 0 < yMaskCard (gadMask b T k₂) := ((hmem_Act k₂).mp hk₂_mem)
      have hprev1_ne_k2 : cycPrev b k₁ ≠ k₂ := by
        intro h
        have := congrArg (cycNext b) h
        rw [cycNext_cycPrev, ← hnext12] at this
        exact cycNext_cycNext_ne_self b k₁ this.symm
      have hprev1_out : cycPrev b k₁ ∉ Active := by
        rw [hAeq]; simp [cycPrev_ne_self b k₁, hprev1_ne_k2]
      have hnext2_ne_k1 : cycNext b k₂ ≠ k₁ := by
        rw [← hnext12]; exact cycNext_cycNext_ne_self b k₁
      have hnext2_out : cycNext b k₂ ∉ Active := by
        rw [hAeq]; simp [hnext2_ne_k1, cycNext_ne_self b k₂]
      have hjL := yLeftCut_le_juncCut_of_prev_empty b T k₁ (hemp_of_not_mem _ hprev1_out)
      have hjR := yRightCut_le_juncCut_of_next_empty b T k₂ (hemp_of_not_mem _ hnext2_out)
      have hj_sum := sum_two_le_univ (juncCut b T) hprev1_ne_k2
      have hic_sum := sum_two_le_univ (fun k => yIntCut (gadMask b T k)) hk12
      have hb1 := yMask_mixed_bounds _ hk₁_pos (hnofull k₁)
      have hb2 := yMask_mixed_bounds _ hk₂_pos (hnofull k₂)
      have h1_le3 : yLeftCut (gadMask b T k₁) + yIntCut (gadMask b T k₁) ≤ 3 := by
        have := hb2.1; omega
      have h2_le3 : yIntCut (gadMask b T k₂) + yRightCut (gadMask b T k₂) ≤ 3 := by
        have := hb1.1; omega
      rcases hb1.2.2.2.1 h1_le3 with hsz1_1 | ⟨hsz1_2, hcost1_3⟩
      · rw [yMaskCard_eq_card_filter] at hsz1_1
        rcases Finset.card_eq_one.mp hsz1_1 with ⟨w₁, hw₁_eq⟩
        have huniq1 : ∀ u : Fin 18, CycSnarkV.gad k₁ u ∈ T ↔ u = w₁ := by
          intro u
          have := Finset.ext_iff.mp hw₁_eq u
          simpa using this
        have hdeg1 := card_internalIncident_le_one_of_singleton_left_empty b T k₁ w₁
          huniq1 (hnot_gad_of_not_mem _ hprev1_out)
        have hcyc' := containsCycleIn_erase_of_card_internalIncident_le_one
          (cycSixFlowSnark b) (cycSixFlowSnark_loopless b) T (.gad k₁ w₁) hdeg1 hcyc
        let T' := T.erase (.gad k₁ w₁)
        have hsz2_le3 : (Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₂ u ∈ T')).card ≤ 3 := by
          have heq2 : Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₂ u ∈ T') =
              Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₂ u ∈ T) := by
            ext u; simp [T', hk12.symm]
          rw [heq2, ← yMaskCard_eq_card_filter]
          rcases hb2.2.2.2.2 h2_le3 with h | ⟨h, _⟩ <;> omega
        have hother' : ∀ k : CycEdge b, k ≠ k₂ → ∀ u : Fin 18, CycSnarkV.gad k u ∉ T' := by
          intro k hk u hu
          by_cases hk1 : k = k₁
          · subst hk1
            have huT : CycSnarkV.gad k u ∈ T := Finset.mem_of_mem_erase hu
            have huw : u = w₁ := (huniq1 u).mp huT
            subst huw
            exact (Finset.mem_erase.mp hu).1 rfl
          · have hout : k ∉ Active := by rw [hAeq]; simp [hk1, hk]
            exact hnot_gad_of_not_mem k hout u (Finset.mem_of_mem_erase hu)
        exact not_containsCycleIn_of_single_active_le_three b k₂ _ T' rfl hsz2_le3 hother' hcyc'
      · rcases hb2.2.2.2.2 h2_le3 with hsz2_1 | ⟨_, hcost2_3⟩
        · rw [yMaskCard_eq_card_filter] at hsz2_1
          rcases Finset.card_eq_one.mp hsz2_1 with ⟨w₂, hw₂_eq⟩
          have huniq2 : ∀ u : Fin 18, CycSnarkV.gad k₂ u ∈ T ↔ u = w₂ := by
            intro u
            have := Finset.ext_iff.mp hw₂_eq u
            simpa using this
          have hdeg2 := card_internalIncident_le_one_of_singleton_right_empty b T k₂ w₂
            huniq2 (hnot_gad_of_not_mem _ hnext2_out)
          have hcyc' := containsCycleIn_erase_of_card_internalIncident_le_one
            (cycSixFlowSnark b) (cycSixFlowSnark_loopless b) T (.gad k₂ w₂) hdeg2 hcyc
          let T' := T.erase (.gad k₂ w₂)
          have hsz1_le3 : (Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₁ u ∈ T')).card ≤ 3 := by
            have heq1 : Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₁ u ∈ T') =
                Finset.univ.filter (fun u : Fin 18 => CycSnarkV.gad k₁ u ∈ T) := by
              ext u; simp [T', hk12]
            rw [heq1, ← yMaskCard_eq_card_filter]; omega
          have hother' : ∀ k : CycEdge b, k ≠ k₁ → ∀ u : Fin 18, CycSnarkV.gad k u ∉ T' := by
            intro k hk u hu
            by_cases hk2 : k = k₂
            · subst hk2
              have huT : CycSnarkV.gad k u ∈ T := Finset.mem_of_mem_erase hu
              have huw : u = w₂ := (huniq2 u).mp huT
              subst huw
              exact (Finset.mem_erase.mp hu).1 rfl
            · have hout : k ∉ Active := by rw [hAeq]; simp [hk, hk2]
              exact hnot_gad_of_not_mem k hout u (Finset.mem_of_mem_erase hu)
          exact not_containsCycleIn_of_single_active_le_three b k₁ _ T' rfl hsz1_le3 hother' hcyc'
        · omega
    by_cases hnext_pq : cycNext b p = q
    · exact hadj_aux p q hpq_ne hAct_eq hnext_pq
    · by_cases hnext_qp : cycNext b q = p
      · have hAct_swap : Active = {q, p} := by rw [hAct_eq, Finset.pair_comm]
        exact hadj_aux q p hpq_ne.symm hAct_swap hnext_qp
      · exfalso
        have hp_mem : p ∈ Active := by rw [hAct_eq]; simp
        have hq_mem : q ∈ Active := by rw [hAct_eq]; simp
        have hp_pos : 0 < yMaskCard (gadMask b T p) := ((hmem_Act p).mp hp_mem)
        have hq_pos : 0 < yMaskCard (gadMask b T q) := ((hmem_Act q).mp hq_mem)
        have hprev_p_ne_q : cycPrev b p ≠ q := fun h =>
          hnext_qp (by rw [← h, cycNext_cycPrev])
        have hprev_q_ne_p : cycPrev b q ≠ p := fun h =>
          hnext_pq (by rw [← h, cycNext_cycPrev])
        have hprev_pq : cycPrev b p ≠ cycPrev b q := fun h =>
          hpq_ne (by have := congrArg (cycNext b) h; simpa [cycNext_cycPrev] using this)
        have hpL_out : cycPrev b p ∉ Active := by
          rw [hAct_eq]; simp [cycPrev_ne_self b p, hprev_p_ne_q]
        have hpR_out : cycNext b p ∉ Active := by
          rw [hAct_eq]; simp [cycNext_ne_self b p, hnext_pq]
        have hqL_out : cycPrev b q ∉ Active := by
          rw [hAct_eq]; simp [hprev_q_ne_p, cycPrev_ne_self b q]
        have hqR_out : cycNext b q ∉ Active := by
          rw [hAct_eq]; simp [hnext_qp, cycNext_ne_self b q]
        have hj1 := yLeftCut_le_juncCut_of_prev_empty b T p (hemp_of_not_mem _ hpL_out)
        have hj2 := yRightCut_le_juncCut_of_next_empty b T p (hemp_of_not_mem _ hpR_out)
        have hj3 := yLeftCut_le_juncCut_of_prev_empty b T q (hemp_of_not_mem _ hqL_out)
        have hj4 := yRightCut_le_juncCut_of_next_empty b T q (hemp_of_not_mem _ hqR_out)
        have hj_four := sum_four_le_univ (juncCut b T)
          (cycPrev_ne_self b p) hprev_pq hprev_p_ne_q
          hprev_q_ne_p.symm hpq_ne (cycPrev_ne_self b q)
        have hic_two := sum_two_le_univ (fun k => yIntCut (gadMask b T k)) hpq_ne
        have hcost_p := (yMask_mixed_bounds _ hp_pos (hnofull p)).2.1
        have hcost_q := (yMask_mixed_bounds _ hq_pos (hnofull q)).2.1
        omega

private lemma cutEdges_compl_eq {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : OrientedGraph V E) (S : Finset V) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  apply Finset.ext
  intro e
  simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

/-- **Unconditional Cyclic `6`-Edge-Connectivity of `cycSixFlowSnark b` (`b : ℕ`)**:
every cycle-separating cut `(S, V \ S)` of `cycSixFlowSnark b` has size at least `6`. -/
theorem cycSixFlowSnark_isCyclicallySixEdgeConnected (b : ℕ) :
    IsCyclicallyKEdgeConnected (cycSixFlowSnark b) 6 := by
  intro S hcycS hcycSc
  by_contra hlt6
  have hcutS : (cutEdges (cycSixFlowSnark b) S).card ≤ 5 := by omega
  by_cases hfullS : ∃ k₁ : CycEdge b, yMaskCard (gadMask b S k₁) = 18
  · have hno_empS : ∀ k : CycEdge b, yMaskCard (gadMask b S k) ≠ 0 := by
      intro k hk0
      have h6 := six_le_cutEdges_of_full_and_empty_gad b S hfullS ⟨k, hk0⟩
      omega
    have hcutSc : (cutEdges (cycSixFlowSnark b) (Finset.univ \ S)).card ≤ 5 := by
      rw [cutEdges_compl_eq]; exact hcutS
    have hnofullSc : ∀ k : CycEdge b, yMaskCard (gadMask b (Finset.univ \ S) k) < 18 := by
      intro k
      by_contra hge18
      have hle18 := yMaskCard_le_18 (gadMask b (Finset.univ \ S) k)
      have h18 : yMaskCard (gadMask b (Finset.univ \ S) k) = 18 :=
        Nat.le_antisymm hle18 (Nat.not_lt.mp hge18)
      have hall_Sc := (yMaskCard_eq_18_iff _).mp h18
      have hall_notS : ∀ u : Fin 18, gadMask b S k u = false := by
        intro u
        have hu : decide (CycSnarkV.gad k u ∈ Finset.univ \ S) = true := hall_Sc u
        rw [decide_eq_true_eq, Finset.mem_sdiff] at hu
        exact decide_eq_false hu.2
      exact hno_empS k ((yMaskCard_eq_zero_iff _).mpr hall_notS)
    exact not_containsCycleIn_of_no_full_gad_cut_le_five b (Finset.univ \ S)
      hcutSc hnofullSc hcycSc
  · push Not at hfullS
    have hnofullS : ∀ k : CycEdge b, yMaskCard (gadMask b S k) < 18 := by
      intro k
      exact lt_of_le_of_ne (yMaskCard_le_18 (gadMask b S k)) (hfullS k)
    exact not_containsCycleIn_of_no_full_gad_cut_le_five b S hcutS hnofullS hcycS

end TruthMines.Results.TutteFiveFlowConjecture
