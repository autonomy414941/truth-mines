import TruthMines.TutteFiveFlowConjecture.FiveCycleSmoothGraph
import TruthMines.TutteFiveFlowConjecture.ZModFlowEquiv

/-!
# Cubic `5`-Cycle Tripod-and-Chord Reduction for Nowhere-Zero `5`-Flows

Proves `FiveCycleData.hasNowhereZeroIntFlow_five_of_suppressGraph` and
`exists_smaller_bridgeless_cubic_of_fiveCycle`: on any finite bridgeless quasi-`4`-edge-connected
loopless cubic graph `G` of girth at least `5`, if `G` contains a `5`-cycle `C` whose
`(|V| - 4)`-vertex bridgeless loopless cubic tripod-and-chord suppression `D.suppressGraph` admits a
nowhere-zero integer `5`-flow, then `G` admits a nowhere-zero integer `5`-flow.

Consequently, every vertex-minimal bridgeless cubic counterexample to Tutte's `5`-Flow Conjecture
has **girth at least `6`**.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma exists_fiveCycle_reroute_zmod5 :
    ∀ a₀ a₁ b : ZMod 5, ∃ c : ZMod 5,
      c ≠ 0 ∧ c - a₀ ≠ 0 ∧ c - a₀ - a₁ ≠ 0 ∧ c + b ≠ 0 := by
  decide

private lemma single_edge_netInflow_five_zmod5
    {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) {e₀ : E} {u_src u_dst : V} (hne : u_src ≠ u_dst)
    (hep : (G.src e₀ = u_src ∧ G.dst e₀ = u_dst) ∨ (G.src e₀ = u_dst ∧ G.dst e₀ = u_src))
    (val : ZMod 5) (x : V) :
    let dir : ZMod 5 := if G.src e₀ = u_src then 1 else -1
    ∑ e : E,
      ((if G.dst e = x then (if e = e₀ then dir * val else 0) else 0) -
       (if G.src e = x then (if e = e₀ then dir * val else 0) else 0)) =
    (if u_dst = x then val else 0) - (if u_src = x then val else 0) := by
  intro dir
  have hrew : ∀ e : E,
      (if G.dst e = x then (if e = e₀ then dir * val else 0) else 0) -
      (if G.src e = x then (if e = e₀ then dir * val else 0) else 0) =
      if e = e₀ then
        ((if G.dst e₀ = x then dir * val else 0) - (if G.src e₀ = x then dir * val else 0))
      else 0 := by
    intro e
    by_cases he : e = e₀ <;> simp [he]
  simp_rw [hrew]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases hep with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · dsimp [dir]; simp [hs, hd]
  · dsimp [dir]
    simp only [hs, hd, hne.symm, ↓reduceIte, neg_one_mul]
    by_cases h1 : u_dst = x <;> by_cases h2 : u_src = x <;> simp [h1, h2]

namespace FiveCycleData

/-- Lifts any nowhere-zero `5`-flow on `D.suppressGraph` (`|V| - 4` vertices) to a nowhere-zero
`5`-flow on `G` by superposing a `5`-cycle circulation `c ∈ (ZMod 5) \ {0, a₀, a₀ + a₁, -b}`
exploiting Kirchhoff conservation `a₀ + a₁ + a₂ = 0` at the tripod vertex `none`. -/
theorem hasNowhereZeroIntFlow_five_of_suppressGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : FiveCycleData G)
    (hflow : HasNowhereZeroIntFlow D.suppressGraph 5) :
    HasNowhereZeroIntFlow G 5 := by
  set T := D.remVerts
  set H := D.suppressGraph
  rw [hasNowhereZeroIntFlow_iff_zmod H (by norm_num : 2 ≤ 5)] at hflow
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rcases hflow with ⟨φ', hφ'_circ, hφ'_nz⟩
  set a₀ := φ' (Sum.inr 0)
  set a₁ := φ' (Sum.inr 1)
  set a₂ := φ' (Sum.inr 2)
  set b := φ' (Sum.inr 3)
  have ha₀_nz : a₀ ≠ 0 := hφ'_nz (Sum.inr 0)
  have ha₁_nz : a₁ ≠ 0 := hφ'_nz (Sum.inr 1)
  have ha₂_nz : a₂ ≠ 0 := hφ'_nz (Sum.inr 2)
  have hb_nz : b ≠ 0 := hφ'_nz (Sum.inr 3)
  -- Kirchhoff conservation at `none` in `H`: `a₀ + a₁ + a₂ = 0`!
  have hsum_tripod : a₀ + a₁ + a₂ = 0 := by
    have hnone :
        ∑ y : {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 4,
          ((if H.dst y = none then φ' y else 0) - (if H.src y = none then φ' y else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hφ'_circ none, sub_self]
    rw [Fintype.sum_sum_type] at hnone
    have hinl0 :
        (∑ e₀ : {e : E // G.src e ∈ T ∧ G.dst e ∈ T},
          ((if H.dst (Sum.inl e₀) = none then φ' (Sum.inl e₀) else 0) -
           (if H.src (Sum.inl e₀) = none then φ' (Sum.inl e₀) else 0))) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [H, suppressGraph]
    have hf4_u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    rw [hinl0, zero_add, hf4_u,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hnone
    dsimp [H, suppressGraph, a₀, a₁, a₂] at hnone
    have hlin : -(a₀ + a₁ + a₂) = 0 := by
      convert hnone using 1; ring
    exact neg_eq_zero.mp hlin
  rcases exists_fiveCycle_reroute_zmod5 a₀ a₁ b with ⟨c, hc0, hca0, hca01, hcb⟩
  let cycVal : ZMod 5 → ZMod 5 := fun j =>
    if j = 0 then c - a₀
    else if j = 1 then c - a₀ - a₁
    else if j = 2 then c
    else if j = 3 then c + b
    else c
  let spkVal : ZMod 5 → ZMod 5 := fun i =>
    if i = 0 then -a₀
    else if i = 1 then -a₁
    else if i = 2 then -a₂
    else if i = 3 then b
    else -b
  let cycDir (j : ZMod 5) : ZMod 5 := if G.src (D.cEdge j) = D.v j then 1 else -1
  let spkDir (i : ZMod 5) : ZMod 5 := if G.src (D.spoke i) = D.extNbr i then 1 else -1
  let φ_int (e : E) : ZMod 5 :=
    if h : G.src e ∈ T ∧ G.dst e ∈ T then φ' (Sum.inl ⟨e, h⟩) else 0
  let φ_cyc (j : ZMod 5) (e : E) : ZMod 5 :=
    if e = D.cEdge j then cycDir j * cycVal j else 0
  let φ_spk (i : ZMod 5) (e : E) : ZMod 5 :=
    if e = D.spoke i then spkDir i * spkVal i else 0
  let φ (e : E) : ZMod 5 :=
    φ_int e + (∑ j : ZMod 5, φ_cyc j e) + (∑ i : ZMod 5, φ_spk i e)
  have hcEdge_not_T : ∀ j : ZMod 5, ¬ (G.src (D.cEdge j) ∈ T ∧ G.dst (D.cEdge j) ∈ T) := by
    intro j ⟨hsT, _⟩
    rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
  have hspoke_not_T : ∀ i : ZMod 5, ¬ (G.src (D.spoke i) ∈ T ∧ G.dst (D.spoke i) ∈ T) := by
    intro i ⟨hsT, hdT⟩
    rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
    · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
    · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
  have hz5_all : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  refine ⟨φ, fun x => ?_, fun e => ?_⟩
  · have hnet_zero :
        ∑ e : E, ((if G.dst e = x then φ e else 0) - (if G.src e = x then φ e else 0)) = 0 := by
      have hlin : ∀ e : E,
          (if G.dst e = x then φ e else 0) - (if G.src e = x then φ e else 0) =
          ((if G.dst e = x then φ_int e else 0) - (if G.src e = x then φ_int e else 0)) +
          (∑ j : ZMod 5,
            ((if G.dst e = x then φ_cyc j e else 0) - (if G.src e = x then φ_cyc j e else 0))) +
          (∑ i : ZMod 5,
            ((if G.dst e = x then φ_spk i e else 0) - (if G.src e = x then φ_spk i e else 0))) := by
        intro e
        dsimp only [φ]
        by_cases hd : G.dst e = x <;> by_cases hs : G.src e = x
        · simp [hd, hs]
        · simp only [hd, hs, ↓reduceIte, sub_zero]
        · simp only [hd, hs, ↓reduceIte, zero_sub, Finset.sum_neg_distrib]; ring
        · simp [hd, hs]
      simp_rw [hlin]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (ZMod 5))),
        Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (ZMod 5)))]
      have hcyc_each : ∀ j : ZMod 5,
          ∑ e : E, ((if G.dst e = x then φ_cyc j e else 0) - (if G.src e = x then φ_cyc j e else 0)) =
            (if D.v (j + 1) = x then cycVal j else 0) - (if D.v j = x then cycVal j else 0) := by
        intro j
        have hv_ne : D.v j ≠ D.v (j + 1) :=
          fun h => (by decide : ∀ z : ZMod 5, z ≠ z + 1) j (D.v_inj h)
        exact single_edge_netInflow_five_zmod5 G hv_ne (D.cEdge_ep j) (cycVal j) x
      have hspk_each : ∀ i : ZMod 5,
          ∑ e : E, ((if G.dst e = x then φ_spk i e else 0) - (if G.src e = x then φ_spk i e else 0)) =
            (if D.v i = x then spkVal i else 0) - (if D.extNbr i = x then spkVal i else 0) := by
        intro i
        have hw_ne : D.extNbr i ≠ D.v i :=
          fun h => D.extNbr_notMem i (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ i))
        have hep : (G.src (D.spoke i) = D.extNbr i ∧ G.dst (D.spoke i) = D.v i) ∨
            (G.src (D.spoke i) = D.v i ∧ G.dst (D.spoke i) = D.extNbr i) := by
          rcases D.spoke_ep i with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · exact Or.inr ⟨hs, hd⟩
          · exact Or.inl ⟨hs, hd⟩
        exact single_edge_netInflow_five_zmod5 G hw_ne hep (spkVal i) x
      rw [Finset.sum_congr rfl (fun j _ => hcyc_each j),
        Finset.sum_congr rfl (fun i _ => hspk_each i)]
      have hz5_u : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
      by_cases hxC : x ∈ D.cycleVerts
      · -- Case 1: `x = D.v k` lies on the `5`-cycle!
        rcases Finset.mem_image.mp hxC with ⟨k, _, rfl⟩
        have hint_zero :
            ∑ e : E, ((if G.dst e = D.v k then φ_int e else 0) -
              (if G.src e = D.v k then φ_int e else 0)) = 0 := by
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hb : G.src e ∈ T ∧ G.dst e ∈ T
          · have hnd : G.dst e ≠ D.v k := fun h =>
              (Finset.mem_sdiff.mp hb.2).2 (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ k))
            have hns : G.src e ≠ D.v k := fun h =>
              (Finset.mem_sdiff.mp hb.1).2 (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ k))
            simp [hnd, hns]
          · simp [φ_int, hb]
        have hw_ne_vk : ∀ i : ZMod 5, D.extNbr i ≠ D.v k :=
          fun i h => D.extNbr_notMem i (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ k))
        simp only [hint_zero, zero_add, D.v_inj.eq_iff, hw_ne_vk, ↓reduceIte, sub_zero]
        rw [hz5_u,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have ha₂_eq : a₂ = -a₀ - a₁ := by
          have h := hsum_tripod
          calc a₂ = (a₀ + a₁ + a₂) - a₀ - a₁ := by ring
            _ = -a₀ - a₁ := by rw [h]; ring
        rcases hz5_all k with rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only [cycVal, spkVal]
          simp only [(by decide : (0 : ZMod 5) + 1 = 1), (by decide : (1 : ZMod 5) + 1 = 2),
            (by decide : (2 : ZMod 5) + 1 = 3), (by decide : (3 : ZMod 5) + 1 = 4),
            (by decide : (4 : ZMod 5) + 1 = 0),
            (by decide : (0 : ZMod 5) ≠ 1), (by decide : (0 : ZMod 5) ≠ 2),
            (by decide : (0 : ZMod 5) ≠ 3), (by decide : (0 : ZMod 5) ≠ 4),
            (by decide : (1 : ZMod 5) ≠ 0), (by decide : (1 : ZMod 5) ≠ 2),
            (by decide : (1 : ZMod 5) ≠ 3), (by decide : (1 : ZMod 5) ≠ 4),
            (by decide : (2 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 1),
            (by decide : (2 : ZMod 5) ≠ 3), (by decide : (2 : ZMod 5) ≠ 4),
            (by decide : (3 : ZMod 5) ≠ 0), (by decide : (3 : ZMod 5) ≠ 1),
            (by decide : (3 : ZMod 5) ≠ 2), (by decide : (3 : ZMod 5) ≠ 4),
            (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
            (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3), ↓reduceIte, ha₂_eq]
          ring
      · -- Case 2: `x ∈ T` lies outside `C`, matching `hφ'_circ (some ⟨x, hxT⟩)` on `H`!
        have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩
        let u : {w : V // w ∈ T} := ⟨x, hxT⟩
        have hv_ne_x : ∀ j : ZMod 5, D.v j ≠ x :=
          fun j h => hxC (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ j))
        simp only [hv_ne_x, ↓reduceIte, sub_self, Finset.sum_const_zero, add_zero, zero_sub]
        have hH_zero :
            ∑ y : {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 4,
              ((if H.dst y = some u then φ' y else 0) -
               (if H.src y = some u then φ' y else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
            hφ'_circ (some u), sub_self]
        rw [Fintype.sum_sum_type] at hH_zero
        have hinl_sum :
            (∑ e : E, ((if G.dst e = x then φ_int e else 0) - (if G.src e = x then φ_int e else 0))) =
            ∑ e₀ : {e : E // G.src e ∈ T ∧ G.dst e ∈ T},
              ((if H.dst (Sum.inl e₀) = some u then φ' (Sum.inl e₀) else 0) -
               (if H.src (Sum.inl e₀) = some u then φ' (Sum.inl e₀) else 0)) := by
          let g : E → ZMod 5 := fun e =>
            (if G.dst e = x then φ_int e else 0) - (if G.src e = x then φ_int e else 0)
          have h1 : (∑ e : E, g e) = ∑ e₀ : {e : E // G.src e ∈ T ∧ G.dst e ∈ T}, g e₀.1 := by
            rw [← Finset.sum_filter_of_ne (p := fun e : E => G.src e ∈ T ∧ G.dst e ∈ T)]
            · exact Finset.sum_subtype _
                (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) g
            · intro e _ hgnz
              by_contra hb
              exact hgnz (by simp [g, φ_int, hb])
          rw [h1]
          refine Finset.sum_congr rfl fun e₀ _ => ?_
          dsimp [g, φ_int, H, suppressGraph, u]
          simp [e₀.2, Option.some.injEq, Subtype.ext_iff]
        have hinr_sum :
            (∑ i : ZMod 5, -(if D.extNbr i = x then spkVal i else 0)) =
            ∑ k : Fin 4,
              ((if H.dst (Sum.inr k) = some u then φ' (Sum.inr k) else 0) -
               (if H.src (Sum.inr k) = some u then φ' (Sum.inr k) else 0)) := by
          have hf4_u : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
          rw [hz5_u,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
            hf4_u,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton]
          dsimp only [spkVal, H, suppressGraph, wSub, u]
          simp only [Option.some.injEq, Subtype.ext_iff, reduceCtorEq, ↓reduceIte,
            (by decide : (1 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 0),
            (by decide : (2 : ZMod 5) ≠ 1), (by decide : (3 : ZMod 5) ≠ 0),
            (by decide : (3 : ZMod 5) ≠ 1), (by decide : (3 : ZMod 5) ≠ 2),
            (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
            (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3)]
          dsimp [a₀, a₁, a₂, b]
          by_cases h0 : D.extNbr 0 = x <;>
          by_cases h1 : D.extNbr 1 = x <;>
          by_cases h2 : D.extNbr 2 = x <;>
          by_cases h3 : D.extNbr 3 = x <;>
          by_cases h4 : D.extNbr 4 = x <;>
          simp [h0, h1, h2, h3, h4]
        rw [hinl_sum, hinr_sum]
        exact hH_zero
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hnet_zero
    exact sub_eq_zero.mp hnet_zero
  · -- Prove `φ e ≠ 0` across all 3 disjoint edge classes!
    have hmul_nz : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    rcases D.edge_trichotomy e with hboth | ⟨j, rfl⟩ | ⟨i, rfl⟩
    · change G.src e ∈ T ∧ G.dst e ∈ T at hboth
      have hnc : ∀ j : ZMod 5, e ≠ D.cEdge j := by
        intro j rfl; exact hcEdge_not_T j hboth
      have hns : ∀ i : ZMod 5, e ≠ D.spoke i := by
        intro i rfl; exact hspoke_not_T i hboth
      have hc0_sum : (∑ j : ZMod 5, φ_cyc j e) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [φ_cyc, hnc j]
      have hs0_sum : (∑ i : ZMod 5, φ_spk i e) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [φ_spk, hns i]
      dsimp [φ, φ_int]
      rw [hc0_sum, hs0_sum, add_zero, add_zero]
      simp [hboth, hφ'_nz (Sum.inl ⟨e, hboth⟩)]
    · have hint0 : φ_int (D.cEdge j) = 0 := by simp [φ_int, hcEdge_not_T j]
      have hs0_sum : (∑ i : ZMod 5, φ_spk i (D.cEdge j)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [φ_spk, D.cEdge_ne_spoke j i]
      have hc_single : (∑ j' : ZMod 5, φ_cyc j' (D.cEdge j)) = cycDir j * cycVal j := by
        rw [Finset.sum_eq_single j]
        · simp [φ_cyc]
        · intro j' _ hne; simp [φ_cyc, D.cEdge_inj.ne hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      dsimp [φ]
      rw [hint0, hc_single, hs0_sum, zero_add, add_zero]
      have hdir_nz : cycDir j ≠ 0 := by dsimp [cycDir]; split_ifs <;> decide
      have hval_nz : cycVal j ≠ 0 := by
        rcases hz5_all j with rfl | rfl | rfl | rfl | rfl
        · simpa [cycVal] using hca0
        · simpa [cycVal, (by decide : (1 : ZMod 5) ≠ 0)] using hca01
        · simpa [cycVal, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 1)] using hc0
        · simpa [cycVal, (by decide : (3 : ZMod 5) ≠ 0), (by decide : (3 : ZMod 5) ≠ 1),
            (by decide : (3 : ZMod 5) ≠ 2)] using hcb
        · simpa [cycVal, (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
            (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3)] using hc0
      exact hmul_nz _ _ hdir_nz hval_nz
    · have hint0 : φ_int (D.spoke i) = 0 := by simp [φ_int, hspoke_not_T i]
      have hc0_sum : (∑ j : ZMod 5, φ_cyc j (D.spoke i)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [φ_cyc, (D.cEdge_ne_spoke j i).symm]
      have hs_single : (∑ i' : ZMod 5, φ_spk i' (D.spoke i)) = spkDir i * spkVal i := by
        rw [Finset.sum_eq_single i]
        · simp [φ_spk]
        · intro i' _ hne; simp [φ_spk, D.spoke_inj.ne hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      dsimp [φ]
      rw [hint0, hc0_sum, hs_single, add_zero, zero_add]
      have hdir_nz : spkDir i ≠ 0 := by dsimp [spkDir]; split_ifs <;> decide
      have hval_nz : spkVal i ≠ 0 := by
        rcases hz5_all i with rfl | rfl | rfl | rfl | rfl
        · simpa [spkVal] using ha₀_nz
        · simpa [spkVal, (by decide : (1 : ZMod 5) ≠ 0)] using ha₁_nz
        · simpa [spkVal, (by decide : (2 : ZMod 5) ≠ 0), (by decide : (2 : ZMod 5) ≠ 1)] using ha₂_nz
        · simpa [spkVal, (by decide : (3 : ZMod 5) ≠ 0), (by decide : (3 : ZMod 5) ≠ 1),
            (by decide : (3 : ZMod 5) ≠ 2)] using hb_nz
        · simpa [spkVal, (by decide : (4 : ZMod 5) ≠ 0), (by decide : (4 : ZMod 5) ≠ 1),
            (by decide : (4 : ZMod 5) ≠ 2), (by decide : (4 : ZMod 5) ≠ 3)] using hb_nz
      exact hmul_nz _ _ hdir_nz hval_nz

end FiveCycleData

/-- **Cubic `5`-Cycle Tripod-and-Chord Reduction Theorem**:
on any finite bridgeless quasi-`4`-edge-connected loopless cubic graph `G` of girth at least `5`,
every length-`5` closed distinct-edge trail induces a strictly smaller bridgeless loopless cubic
graph on `|V| - 4` vertices whose `5`-flowability lifts to `G`. -/
theorem exists_smaller_bridgeless_cubic_of_fiveCycle
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hgirth5 : HasGirthAtLeast G 5)
    (hquasi4 : ∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1)
    (htrail5 : HasClosedTrailOfLength G 5) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W) (_ : DecidableEq F)
      (H : OrientedGraph W F),
      Fintype.card W < Fintype.card V ∧
      IsBridgeless H ∧
      IsLooplessCubic H ∧
      (HasNowhereZeroIntFlow H 5 → HasNowhereZeroIntFlow G 5) := by
  rcases htrail5 with ⟨_, v, cEdge, he_inj, hcycle⟩
  let D := extractFiveCycleData hcubic hgirth5 v cEdge he_inj hcycle
  exact ⟨Option {u : V // u ∈ D.remVerts},
    {e : E // G.src e ∈ D.remVerts ∧ G.dst e ∈ D.remVerts} ⊕ Fin 4,
    inferInstance, inferInstance, inferInstance, inferInstance, D.suppressGraph,
    D.card_suppressVerts_lt, D.isBridgeless_suppressGraph hbr hquasi4,
    D.isLooplessCubic_suppressGraph hcubic, D.hasNowhereZeroIntFlow_five_of_suppressGraph⟩

end TruthMines.TutteFiveFlowConjecture
