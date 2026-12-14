import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import TruthMines.TutteFiveFlowConjecture.Defs

/-!
# Tutte's Integer `k`-Flow ↔ `(ZMod k)`-Flow Equivalence (`k ≥ 2`)

Proves `hasNowhereZeroIntFlow_iff_zmod` via canonical `[1, k-1]` modular lifting and discrete
imbalance-decreasing augmenting paths.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Part 1: Tutte's `HasNowhereZeroIntFlow G k ↔ HasNowhereZeroGroupFlow G (ZMod k)` (`k ≥ 2`) -/

private def vertexImbalance {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (f : E → ℤ) (v : V) : ℤ :=
  (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e) -
  (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e)

private def ModResStep {V E : Type} (G : OrientedGraph V E) (f : E → ℤ) (x y : V) : Prop :=
  x ≠ y ∧ ∃ e : E,
    (G.dst e = x ∧ G.src e = y ∧ 0 < f e) ∨
    (G.src e = x ∧ G.dst e = y ∧ f e < 0)

private lemma isChain_prefix_to_mem {α : Type} {R : α → α → Prop} :
    ∀ (l₁ : List α) {c : α} {l₂ : List α},
      (l₁ ++ c :: l₂).IsChain R → (l₁ ++ [c]).IsChain R
  | [], _, _, _ => List.isChain_singleton _
  | [a], _, _, h => by
    simp only [List.singleton_append] at h ⊢
    exact List.IsChain.cons_cons (List.isChain_cons_cons.mp h).1 (List.isChain_singleton _)
  | a :: b :: as, _, _, h => by
    simp only [List.cons_append] at h ⊢
    rcases List.isChain_cons_cons.mp h with ⟨hab, htail⟩
    exact List.IsChain.cons_cons hab (isChain_prefix_to_mem (b :: as) htail)

private lemma exists_nodup_chain_of_reflTransGen {V : Type} [DecidableEq V]
    {R : V → V → Prop} :
    ∀ {u w : V}, Relation.ReflTransGen R u w →
      ∃ l : List V, l.Nodup ∧ l.IsChain R ∧ l.head? = some u ∧ l.getLast? = some w := by
  intro u w h
  induction h with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, List.isChain_singleton u, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hnodup, hchain, hhead, hlast⟩
    by_cases hmem : c ∈ l
    · rcases List.append_of_mem hmem with ⟨l₁, l₂, rfl⟩
      let l' := l₁ ++ [c]
      have hsub_nodup : l'.Nodup := by
        have h1 : (l₁ ++ c :: l₂).Nodup := hnodup
        rw [List.nodup_append] at h1 ⊢
        refine ⟨h1.1, List.nodup_singleton c, fun x hx y hy hxy => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy
        exact h1.2.2 x hx y List.mem_cons_self hxy
      have hsub_chain : l'.IsChain R := isChain_prefix_to_mem l₁ hchain
      have hsub_head : l'.head? = some u := by
        cases l₁ with
        | nil =>
          simp only [l', List.nil_append, List.head?_cons, Option.some.injEq] at hhead ⊢
          exact hhead
        | cons a as =>
          simp only [l', List.cons_append, List.head?_cons, Option.some.injEq] at hhead ⊢
          exact hhead
      have hsub_last : l'.getLast? = some c := by simp [l']
      exact ⟨l', hsub_nodup, hsub_chain, hsub_head, hsub_last⟩
    · let l' := l ++ [c]
      have hnodup' : l'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton c, fun x hx y hy hxy => ?_⟩
        rw [List.mem_singleton] at hy
        subst hy hxy
        exact hmem hx
      have hchain' : l'.IsChain R := by
        rw [List.isChain_append]
        refine ⟨hchain, List.isChain_singleton c, ?_⟩
        intro x hx y hy
        rw [hlast, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact hbc
      have hhead' : l'.head? = some u := by
        cases l with
        | nil => simp at hhead
        | cons a as => simpa [l'] using hhead
      have hlast' : l'.getLast? = some c := by simp [l']
      exact ⟨l', hnodup', hchain', hhead', hlast'⟩

private lemma isChain_imp_of_mem {α : Type} {P Q : α → α → Prop} :
    ∀ {l : List α}, l.IsChain P →
      (∀ x ∈ l, ∀ y ∈ l, P x y → Q x y) → l.IsChain Q
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | a :: b :: rest, h, himp => by
    rcases List.isChain_cons_cons.mp h with ⟨hab, htail⟩
    refine List.IsChain.cons_cons
      (himp a List.mem_cons_self b
        (List.mem_cons_of_mem _ List.mem_cons_self) hab) ?_
    exact isChain_imp_of_mem htail
      (fun x hx y hy hxy =>
        himp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)

private lemma mem_of_getLast?_eq_some {α : Type} :
    ∀ {l : List α} {w : α}, l.getLast? = some w → w ∈ l
  | [], _, h => by simp at h
  | [a], w, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact List.mem_singleton_self _
  | _ :: b :: rest, w, h => by
    have h' : (b :: rest).getLast? = some w := by simpa using h
    exact List.mem_cons_of_mem _ (mem_of_getLast?_eq_some h')

private lemma vertexImbalance_add_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (f : E → ℤ) (e₀ : E) (δ : ℤ) (v : V) :
    vertexImbalance G (fun e => if e = e₀ then f e + δ else f e) v =
      vertexImbalance G f v +
        (if G.dst e₀ = v then δ else 0) -
        (if G.src e₀ = v then δ else 0) := by
  have hsum_ep : ∀ (ep : E → V),
      (∑ e ∈ Finset.univ.filter (fun e => ep e = v),
        (if e = e₀ then f e + δ else f e)) =
      (∑ e ∈ Finset.univ.filter (fun e => ep e = v), f e) +
        (if ep e₀ = v then δ else 0) := by
    intro ep
    have hpoint : ∀ e : E,
        (if e = e₀ then f e + δ else f e) = f e + (if e = e₀ then δ else 0) := by
      intro e; by_cases h : e = e₀ <;> simp [h]
    simp_rw [hpoint, Finset.sum_add_distrib]
    congr 1
    by_cases hep : ep e₀ = v
    · rw [Finset.sum_eq_single e₀]
      · simp [hep]
      · intro b _ hb; simp [hb]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hep⟩))
    · simp only [hep, ↓reduceIte]
      refine Finset.sum_eq_zero fun e he => ?_
      rw [Finset.mem_filter] at he
      have hne : e ≠ e₀ := fun h => hep (h ▸ he.2)
      simp [hne]
  dsimp [vertexImbalance]
  rw [hsum_ep G.dst, hsum_ep G.src]
  ring

private lemma exists_shift_along_chain {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {k : ℤ} (hk : 2 ≤ k) :
    ∀ (l : List V), l.Nodup →
      ∀ {u w : V}, l.head? = some u → l.getLast? = some w → u ≠ w →
      ∀ (f : E → ℤ) (S : Finset E),
        (∀ e : E, f e ≠ 0 ∧ |f e| < k) →
        l.IsChain (fun x y => x ≠ y ∧ ∃ e ∈ S,
          (G.dst e = x ∧ G.src e = y ∧ 0 < f e) ∨
          (G.src e = x ∧ G.dst e = y ∧ f e < 0)) →
        ∃ f' : E → ℤ,
          (∀ e : E, f' e ≠ 0 ∧ |f' e| < k) ∧
          (∀ v : V, vertexImbalance G f' v =
            vertexImbalance G f v +
              (if v = w then k else 0) - (if v = u then k else 0))
  | [], _, _, _, hhead, _, _, _, _, _, _ => by simp at hhead
  | [a], _, u, w, hhead, hlast, huw, _, _, _, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact False.elim (huw (hhead.symm.trans hlast))
  | a :: b :: rest, hnodup, u, w, hhead, hlast, _, f, S, hfbnd, hchain => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.nodup_cons.mp hnodup with ⟨ha_notMem, hnodup_tail⟩
    rcases List.isChain_cons_cons.mp hchain with ⟨⟨hab, e₀, he₀S, hstep₀⟩, hchain_tail⟩
    let δ : ℤ := if 0 < f e₀ then -k else k
    let f₁ : E → ℤ := fun e => if e = e₀ then f e + δ else f e
    have hf₁_bnd : ∀ e : E, f₁ e ≠ 0 ∧ |f₁ e| < k := by
      intro e
      by_cases he : e = e₀
      · subst he
        rcases hfbnd e with ⟨hnz, hlt⟩
        rw [abs_lt] at hlt
        dsimp [f₁, δ]
        simp only [↓reduceIte]
        by_cases hpos : 0 < f e
        · simp only [hpos, ↓reduceIte]
          exact ⟨by omega, by rw [abs_lt]; omega⟩
        · simp only [hpos, ↓reduceIte]
          have hneg : f e < 0 := by omega
          exact ⟨by omega, by rw [abs_lt]; omega⟩
      · simpa [f₁, he] using hfbnd e
    have hf₁_imb : ∀ v : V,
        vertexImbalance G f₁ v =
          vertexImbalance G f v +
            (if v = b then k else 0) - (if v = a then k else 0) := by
      intro v
      dsimp [f₁]
      rw [vertexImbalance_add_single]
      rcases hstep₀ with ⟨hdst, hsrc, hpos⟩ | ⟨hsrc, hdst, hneg⟩
      · have hδ : δ = -k := by simp [δ, hpos]
        rw [hδ, hdst, hsrc]
        rcases eq_or_ne v a with rfl | hva
        · simp [hab, hab.symm]; ring
        · rcases eq_or_ne v b with rfl | hvb
          · simp [hab, hab.symm]
          · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]
      · have hnp : ¬ 0 < f e₀ := by omega
        have hδ : δ = k := by simp [δ, hnp]
        rw [hδ, hdst, hsrc]
        rcases eq_or_ne v a with rfl | hva
        · simp [hab, hab.symm]
        · rcases eq_or_ne v b with rfl | hvb
          · simp [hab, hab.symm]
          · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]
    have he₀_inc_a : G.dst e₀ = a ∨ G.src e₀ = a := by
      rcases hstep₀ with ⟨hdst, _, _⟩ | ⟨hsrc, _, _⟩
      · exact Or.inl hdst
      · exact Or.inr hsrc
    cases rest with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨f₁, hf₁_bnd, hf₁_imb⟩
    | cons c rest' =>
      have hlast_tail : (b :: c :: rest').getLast? = some w := by simpa using hlast
      have hlast_c : (c :: rest').getLast? = some w := by simpa using hlast_tail
      have hw_mem_c : w ∈ c :: rest' := mem_of_getLast?_eq_some hlast_c
      have hb_notMem_c : b ∉ c :: rest' := (List.nodup_cons.mp hnodup_tail).1
      have hbw : b ≠ w := fun h => hb_notMem_c (h ▸ hw_mem_c)
      have hchain_f₁ :
          (b :: c :: rest').IsChain (fun x y => x ≠ y ∧ ∃ e ∈ S.erase e₀,
            (G.dst e = x ∧ G.src e = y ∧ 0 < f₁ e) ∨
            (G.src e = x ∧ G.dst e = y ∧ f₁ e < 0)) := by
        refine isChain_imp_of_mem hchain_tail fun x hx y hy hxy => ?_
        rcases hxy with ⟨hxy_ne, e, heS, hstep⟩
        have hne_e₀ : e ≠ e₀ := by
          intro heq
          subst heq
          rcases hstep with ⟨hdst, hsrc, _⟩ | ⟨hsrc, hdst, _⟩
          · rcases he₀_inc_a with ha | ha
            · exact ha_notMem (ha ▸ hdst ▸ hx)
            · exact ha_notMem (ha ▸ hsrc ▸ hy)
          · rcases he₀_inc_a with ha | ha
            · exact ha_notMem (ha ▸ hdst ▸ hy)
            · exact ha_notMem (ha ▸ hsrc ▸ hx)
        refine ⟨hxy_ne, e, Finset.mem_erase.mpr ⟨hne_e₀, heS⟩, ?_⟩
        simpa [f₁, hne_e₀] using hstep
      rcases exists_shift_along_chain G hk (b :: c :: rest') hnodup_tail rfl hlast_tail hbw
          f₁ (S.erase e₀) hf₁_bnd hchain_f₁ with ⟨f', hf'_bnd, hf'_imb⟩
      refine ⟨f', hf'_bnd, fun v => ?_⟩
      rw [hf'_imb v, hf₁_imb v]
      ring

/-- **Tutte's Nowhere-Zero Integer `k`-Flow ↔ `(ZMod k)`-Flow Equivalence (`k ≥ 2`)**:
a finite oriented multigraph `G` admits a nowhere-zero integer `k`-flow if and only if `G` admits a
nowhere-zero `(ZMod k)`-flow. -/
theorem hasNowhereZeroIntFlow_iff_zmod
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {k : ℕ} (hk : 2 ≤ k) :
    HasNowhereZeroIntFlow G k ↔ HasNowhereZeroGroupFlow G (ZMod k) := by
  constructor
  · rintro ⟨f, hf_circ, hf_nz⟩
    refine ⟨fun e => (f e : ZMod k), fun v => ?_, fun e h0 => ?_⟩
    · have hv := congrArg (fun z : ℤ => (z : ZMod k)) (hf_circ v)
      simpa using hv
    · rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) k).mp h0 with ⟨q, hq⟩
      have hlt := (hf_nz e).2
      rw [abs_lt] at hlt
      have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hq_gt : -1 < q := by nlinarith
      have hq_lt : q < 1 := by nlinarith
      have hq0 : q = 0 := by omega
      exact (hf_nz e).1 (by simp [hq, hq0])
  · rintro ⟨φ, hφ_circ, hφ_nz⟩
    classical
    have : NeZero k := ⟨by omega⟩
    have hk_int : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    let ValidLift (f : E → ℤ) : Prop :=
      (∀ e : E, f e ≠ 0 ∧ |f e| < (k : ℤ)) ∧
      (∀ v : V, ((k : ℤ) ∣ vertexImbalance G f v))
    let pot (f : E → ℤ) : ℕ := ∑ v : V, (vertexImbalance G f v).natAbs
    let f₀ : E → ℤ := fun e => ((φ e).val : ℤ)
    have hf₀_valid : ValidLift f₀ := by
      refine ⟨fun e => ?_, fun v => ?_⟩
      · have hval_lt : (φ e).val < k := ZMod.val_lt (φ e)
        have hval_ne : (φ e).val ≠ 0 := by
          intro h0
          apply hφ_nz e
          rw [← ZMod.natCast_zmod_val (φ e), h0]
          simp
        dsimp [f₀]
        refine ⟨by omega, ?_⟩
        rw [abs_lt]
        omega
      · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp
        dsimp [vertexImbalance, f₀]
        push_cast
        have hcast : ∀ e : E, (((φ e).val : ℕ) : ZMod k) = φ e :=
          fun e => ZMod.natCast_zmod_val (φ e)
        simp_rw [hcast]
        exact sub_eq_zero.mpr (hφ_circ v)
    suffices hdesc : ∀ n : ℕ, ∀ f : E → ℤ, ValidLift f → pot f ≤ n → HasNowhereZeroIntFlow G k by
      exact hdesc (pot f₀) f₀ hf₀_valid le_rfl
    intro n
    induction n with
    | zero =>
      intro f hf hp0
      have hcirc : IsCirculation G f := by
        intro v
        have hv0 : (vertexImbalance G f v).natAbs = 0 := by
          have hle : (vertexImbalance G f v).natAbs ≤ ∑ w : V, (vertexImbalance G f w).natAbs :=
            Finset.single_le_sum (f := fun w : V => (vertexImbalance G f w).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
          have hp0' : ∑ w : V, (vertexImbalance G f w).natAbs ≤ 0 := hp0
          omega
        have himb0 : vertexImbalance G f v = 0 := Int.natAbs_eq_zero.mp hv0
        exact sub_eq_zero.mp himb0
      exact ⟨f, hcirc, hf.1⟩
    | succ n ih =>
      intro f hf hple
      by_cases hp0 : pot f = 0
      · exact ih f hf (by omega)
      · have hsum_all : ∑ v : V, vertexImbalance G f v = 0 := by
          have h := sum_vertex_netFlow_eq_cut_diff G (Finset.univ : Finset V) f
          have hin_emp : inCutEdges G (Finset.univ : Finset V) = ∅ := by
            ext e; simp [inCutEdges]
          have hout_emp : outCutEdges G (Finset.univ : Finset V) = ∅ := by
            ext e; simp [outCutEdges]
          rw [hin_emp, hout_emp, Finset.sum_empty, sub_self] at h
          exact h
        have hex_pos : ∃ u₀ : V, 0 < vertexImbalance G f u₀ := by
          by_contra hno_pos
          push Not at hno_pos
          have hall0 : ∀ v : V, vertexImbalance G f v = 0 := by
            intro v
            by_contra hne0
            have hneg : vertexImbalance G f v < 0 := lt_of_le_of_ne (hno_pos v) hne0
            have hsum_neg : ∑ w : V, vertexImbalance G f w < 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
              have hrest : ∑ w ∈ Finset.univ.erase v, vertexImbalance G f w ≤ 0 :=
                Finset.sum_nonpos fun w _ => hno_pos w
              omega
            omega
          apply hp0
          dsimp [pot]
          exact Finset.sum_eq_zero fun v _ => by simp [hall0 v]
        rcases hex_pos with ⟨u₀, hu₀_pos⟩
        let Rset : Finset V :=
          Finset.univ.filter (fun v => Relation.ReflTransGen (ModResStep G f) u₀ v)
        have hu₀_R : u₀ ∈ Rset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Relation.ReflTransGen.refl⟩
        have hR_sum_nonpos : ∑ v ∈ Rset, vertexImbalance G f v ≤ 0 := by
          rw [show (∑ v ∈ Rset, vertexImbalance G f v) =
            (∑ e ∈ inCutEdges G Rset, f e) - (∑ e ∈ outCutEdges G Rset, f e) from
              sum_vertex_netFlow_eq_cut_diff G Rset f]
          have hin_le : ∑ e ∈ inCutEdges G Rset, f e ≤ 0 := by
            refine Finset.sum_nonpos fun e he => ?_
            rw [inCutEdges, Finset.mem_filter] at he
            rcases he with ⟨_, hsrc_not, hdst_in⟩
            by_contra hpos
            push Not at hpos
            have hne_ep : G.dst e ≠ G.src e := fun h => hsrc_not (h ▸ hdst_in)
            have hstep : ModResStep G f (G.dst e) (G.src e) :=
              ⟨hne_ep, e, Or.inl ⟨rfl, rfl, hpos⟩⟩
            have hreach_dst : Relation.ReflTransGen (ModResStep G f) u₀ (G.dst e) :=
              (Finset.mem_filter.mp hdst_in).2
            exact hsrc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_dst.tail hstep⟩)
          have hout_ge : 0 ≤ ∑ e ∈ outCutEdges G Rset, f e := by
            refine Finset.sum_nonneg fun e he => ?_
            rw [outCutEdges, Finset.mem_filter] at he
            rcases he with ⟨_, hsrc_in, hdst_not⟩
            by_contra hneg
            push Not at hneg
            have hne_ep : G.src e ≠ G.dst e := fun h => hdst_not (h ▸ hsrc_in)
            have hstep : ModResStep G f (G.src e) (G.dst e) :=
              ⟨hne_ep, e, Or.inr ⟨rfl, rfl, hneg⟩⟩
            have hreach_src : Relation.ReflTransGen (ModResStep G f) u₀ (G.src e) :=
              (Finset.mem_filter.mp hsrc_in).2
            exact hdst_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_src.tail hstep⟩)
          omega
        have hex_neg : ∃ w₀ ∈ Rset, vertexImbalance G f w₀ < 0 := by
          by_contra hno_neg
          push Not at hno_neg
          have hsum_pos : 0 < ∑ v ∈ Rset, vertexImbalance G f v := by
            rw [← Finset.add_sum_erase _ _ hu₀_R]
            have hrest : 0 ≤ ∑ v ∈ Rset.erase u₀, vertexImbalance G f v :=
              Finset.sum_nonneg fun v hv => hno_neg v (Finset.mem_of_mem_erase hv)
            omega
          omega
        rcases hex_neg with ⟨w₀, hw₀_R, hw₀_neg⟩
        have huw_ne : u₀ ≠ w₀ := fun h => by subst h; omega
        have hreach : Relation.ReflTransGen (ModResStep G f) u₀ w₀ :=
          (Finset.mem_filter.mp hw₀_R).2
        rcases exists_nodup_chain_of_reflTransGen hreach with
          ⟨l, hnodup, hchain, hhead, hlast⟩
        have hchain_univ :
            l.IsChain (fun x y => x ≠ y ∧ ∃ e ∈ (Finset.univ : Finset E),
              (G.dst e = x ∧ G.src e = y ∧ 0 < f e) ∨
              (G.src e = x ∧ G.dst e = y ∧ f e < 0)) := by
          refine isChain_imp_of_mem hchain fun _ _ _ _ hxy => ?_
          rcases hxy with ⟨hne, e, hstep⟩
          exact ⟨hne, e, Finset.mem_univ e, hstep⟩
        rcases exists_shift_along_chain G hk_int l hnodup hhead hlast huw_ne
            f Finset.univ hf.1 hchain_univ with ⟨f', hf'_bnd, hf'_imb⟩
        have hf'_valid : ValidLift f' := by
          refine ⟨hf'_bnd, fun v => ?_⟩
          rw [hf'_imb v]
          have hdvd := hf.2 v
          rcases eq_or_ne v w₀ with rfl | hvw
          · simp only [↓reduceIte, huw_ne.symm, sub_zero]
            exact dvd_add hdvd (dvd_refl _)
          · rcases eq_or_ne v u₀ with rfl | hvu
            · simp only [hvw, ↓reduceIte, add_zero]
              exact dvd_sub hdvd (dvd_refl _)
            · simp only [hvw, hvu, ↓reduceIte, add_zero, sub_zero]
              exact hdvd
        have hu₀_ge_k : (k : ℤ) ≤ vertexImbalance G f u₀ := by
          rcases hf.2 u₀ with ⟨q, hq⟩
          have hq1 : 1 ≤ q := by nlinarith
          nlinarith
        have hw₀_le_neg_k : vertexImbalance G f w₀ ≤ -(k : ℤ) := by
          rcases hf.2 w₀ with ⟨q, hq⟩
          have hq1 : q ≤ -1 := by nlinarith
          nlinarith
        have hpot_lt : pot f' < pot f := by
          have hle_each : ∀ v : V,
              (vertexImbalance G f' v).natAbs ≤ (vertexImbalance G f v).natAbs := by
            intro v
            rw [hf'_imb v]
            rcases eq_or_ne v w₀ with rfl | hvw
            · simp only [↓reduceIte, huw_ne.symm, sub_zero]
              omega
            · rcases eq_or_ne v u₀ with rfl | hvu
              · simp only [hvw, ↓reduceIte, add_zero]
                omega
              · simp [hvw, hvu]
          have hlt_u₀ : (vertexImbalance G f' u₀).natAbs < (vertexImbalance G f u₀).natAbs := by
            rw [hf'_imb u₀]
            simp only [huw_ne, ↓reduceIte, add_zero]
            omega
          dsimp [pot]
          exact Finset.sum_lt_sum (fun v _ => hle_each v) ⟨u₀, Finset.mem_univ u₀, hlt_u₀⟩
        exact ih f' hf'_valid (by omega)

end TruthMines.TutteFiveFlowConjecture
