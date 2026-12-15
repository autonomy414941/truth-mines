import TruthMines.TutteFiveFlowConjecture.SixCycleSmoothGraph
import TruthMines.TutteFiveFlowConjecture.ZModFlowEquiv

/-!
# Cubic `6`-Cycle `3`-Chord Reduction for Nowhere-Zero `5`-Flows

Proves `SixCycleData.hasNowhereZeroIntFlow_five_of_smoothGraph` and
`exists_smaller_bridgeless_cubic_of_sixCycle`: on any finite bridgeless quasi-`4`-edge-connected
loopless cubic graph `G` of girth at least `6`, if `G` contains a `6`-cycle `C` whose
`(|V| - 6)`-vertex bridgeless loopless cubic `3`-chord smoothing `D.smoothGraph` admits a
nowhere-zero integer `5`-flow, then `G` admits a nowhere-zero integer `5`-flow.

Consequently, every vertex-minimal bridgeless cubic counterexample to Tutte's `5`-Flow Conjecture
has **girth at least `7`** (`HasGirthAtLeast G 7`).
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

private lemma exists_sixCycle_reroute_zmod5 :
    ∀ a₀ a₁ a₂ : ZMod 5, ∃ c : ZMod 5,
      c ≠ 0 ∧ c + a₀ ≠ 0 ∧ c + a₁ ≠ 0 ∧ c + a₂ ≠ 0 := by
  decide

private lemma single_edge_netInflow_six_zmod5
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

namespace SixCycleData

/-- Lifts any nowhere-zero `5`-flow on `D.smoothGraph` (`|V| - 6` vertices) to a nowhere-zero
`5`-flow on `G` by superposing a `6`-cycle circulation `c ∈ (ZMod 5) \ {0, -a₀, -a₁, -a₂}`. -/
theorem hasNowhereZeroIntFlow_five_of_smoothGraph
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (D : SixCycleData G)
    (hflow : HasNowhereZeroIntFlow D.smoothGraph 5) :
    HasNowhereZeroIntFlow G 5 := by
  set T := D.remVerts
  set H := D.smoothGraph
  rw [hasNowhereZeroIntFlow_iff_zmod H (by norm_num : 2 ≤ 5)] at hflow
  rw [hasNowhereZeroIntFlow_iff_zmod G (by norm_num : 2 ≤ 5)]
  rcases hflow with ⟨φ', hφ'_circ, hφ'_nz⟩
  set a₀ := φ' (Sum.inr 0)
  set a₁ := φ' (Sum.inr 1)
  set a₂ := φ' (Sum.inr 2)
  have ha₀_nz : a₀ ≠ 0 := hφ'_nz (Sum.inr 0)
  have ha₁_nz : a₁ ≠ 0 := hφ'_nz (Sum.inr 1)
  have ha₂_nz : a₂ ≠ 0 := hφ'_nz (Sum.inr 2)
  rcases exists_sixCycle_reroute_zmod5 a₀ a₁ a₂ with ⟨c, hc0, hca0, hca1, hca2⟩
  let cycVal : ZMod 6 → ZMod 5 := fun j =>
    if j = 0 then c + a₀
    else if j = 1 then c
    else if j = 2 then c + a₁
    else if j = 3 then c
    else if j = 4 then c + a₂
    else c
  let spkVal : ZMod 6 → ZMod 5 := fun i =>
    if i = 0 then a₀
    else if i = 1 then -a₀
    else if i = 2 then a₁
    else if i = 3 then -a₁
    else if i = 4 then a₂
    else -a₂
  let cycDir (j : ZMod 6) : ZMod 5 := if G.src (D.cEdge j) = D.v j then 1 else -1
  let spkDir (i : ZMod 6) : ZMod 5 := if G.src (D.spoke i) = D.extNbr i then 1 else -1
  let φ_int (e : E) : ZMod 5 :=
    if h : G.src e ∈ T ∧ G.dst e ∈ T then φ' (Sum.inl ⟨e, h⟩) else 0
  let φ_cyc (j : ZMod 6) (e : E) : ZMod 5 :=
    if e = D.cEdge j then cycDir j * cycVal j else 0
  let φ_spk (i : ZMod 6) (e : E) : ZMod 5 :=
    if e = D.spoke i then spkDir i * spkVal i else 0
  let φ (e : E) : ZMod 5 :=
    φ_int e + (∑ j : ZMod 6, φ_cyc j e) + (∑ i : ZMod 6, φ_spk i e)
  have hcEdge_not_T : ∀ j : ZMod 6, ¬ (G.src (D.cEdge j) ∈ T ∧ G.dst (D.cEdge j) ∈ T) := by
    intro j ⟨hsT, _⟩
    rcases D.cEdge_ep j with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
  have hspoke_not_T : ∀ i : ZMod 6, ¬ (G.src (D.spoke i) ∈ T ∧ G.dst (D.spoke i) ∈ T) := by
    intro i ⟨hsT, hdT⟩
    rcases D.spoke_ep i with ⟨hs, _⟩ | ⟨hd, _⟩
    · exact (Finset.mem_sdiff.mp hsT).2 (hs ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
    · exact (Finset.mem_sdiff.mp hdT).2 (hd ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ _))
  have hz6_all : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  refine ⟨φ, fun x => ?_, fun e => ?_⟩
  · have hnet_zero :
        ∑ e : E, ((if G.dst e = x then φ e else 0) - (if G.src e = x then φ e else 0)) = 0 := by
      have hlin : ∀ e : E,
          (if G.dst e = x then φ e else 0) - (if G.src e = x then φ e else 0) =
          ((if G.dst e = x then φ_int e else 0) - (if G.src e = x then φ_int e else 0)) +
          (∑ j : ZMod 6,
            ((if G.dst e = x then φ_cyc j e else 0) - (if G.src e = x then φ_cyc j e else 0))) +
          (∑ i : ZMod 6,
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
        Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (ZMod 6))),
        Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (ZMod 6)))]
      have hcyc_each : ∀ j : ZMod 6,
          ∑ e : E, ((if G.dst e = x then φ_cyc j e else 0) - (if G.src e = x then φ_cyc j e else 0)) =
            (if D.v (j + 1) = x then cycVal j else 0) - (if D.v j = x then cycVal j else 0) := by
        intro j
        have hv_ne : D.v j ≠ D.v (j + 1) :=
          fun h => (by decide : ∀ z : ZMod 6, z ≠ z + 1) j (D.v_inj h)
        exact single_edge_netInflow_six_zmod5 G hv_ne (D.cEdge_ep j) (cycVal j) x
      have hspk_each : ∀ i : ZMod 6,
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
        exact single_edge_netInflow_six_zmod5 G hw_ne hep (spkVal i) x
      rw [Finset.sum_congr rfl (fun j _ => hcyc_each j),
        Finset.sum_congr rfl (fun i _ => hspk_each i)]
      have hz6_u : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
      by_cases hxC : x ∈ D.cycleVerts
      · rcases Finset.mem_image.mp hxC with ⟨k, _, rfl⟩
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
        have hw_ne_vk : ∀ i : ZMod 6, D.extNbr i ≠ D.v k :=
          fun i h => D.extNbr_notMem i (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ k))
        simp only [hint_zero, zero_add, D.v_inj.eq_iff, hw_ne_vk, ↓reduceIte, sub_zero]
        rw [hz6_u,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        rcases hz6_all k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · dsimp only [cycVal, spkVal]
          simp only [(by decide : (0 : ZMod 6) + 1 = 1), (by decide : (1 : ZMod 6) + 1 = 2),
            (by decide : (2 : ZMod 6) + 1 = 3), (by decide : (3 : ZMod 6) + 1 = 4),
            (by decide : (4 : ZMod 6) + 1 = 5), (by decide : (5 : ZMod 6) + 1 = 0),
            (by decide : (0 : ZMod 6) ≠ 1), (by decide : (0 : ZMod 6) ≠ 2),
            (by decide : (0 : ZMod 6) ≠ 3), (by decide : (0 : ZMod 6) ≠ 4),
            (by decide : (0 : ZMod 6) ≠ 5), (by decide : (1 : ZMod 6) ≠ 0),
            (by decide : (1 : ZMod 6) ≠ 2), (by decide : (1 : ZMod 6) ≠ 3),
            (by decide : (1 : ZMod 6) ≠ 4), (by decide : (1 : ZMod 6) ≠ 5),
            (by decide : (2 : ZMod 6) ≠ 0), (by decide : (2 : ZMod 6) ≠ 1),
            (by decide : (2 : ZMod 6) ≠ 3), (by decide : (2 : ZMod 6) ≠ 4),
            (by decide : (2 : ZMod 6) ≠ 5), (by decide : (3 : ZMod 6) ≠ 0),
            (by decide : (3 : ZMod 6) ≠ 1), (by decide : (3 : ZMod 6) ≠ 2),
            (by decide : (3 : ZMod 6) ≠ 4), (by decide : (3 : ZMod 6) ≠ 5),
            (by decide : (4 : ZMod 6) ≠ 0), (by decide : (4 : ZMod 6) ≠ 1),
            (by decide : (4 : ZMod 6) ≠ 2), (by decide : (4 : ZMod 6) ≠ 3),
            (by decide : (4 : ZMod 6) ≠ 5), (by decide : (5 : ZMod 6) ≠ 0),
            (by decide : (5 : ZMod 6) ≠ 1), (by decide : (5 : ZMod 6) ≠ 2),
            (by decide : (5 : ZMod 6) ≠ 3), (by decide : (5 : ZMod 6) ≠ 4), ↓reduceIte]
          ring
      · have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxC⟩
        let u : {w : V // w ∈ T} := ⟨x, hxT⟩
        have hv_ne_x : ∀ j : ZMod 6, D.v j ≠ x :=
          fun j h => hxC (h ▸ Finset.mem_image_of_mem D.v (Finset.mem_univ j))
        simp only [hv_ne_x, ↓reduceIte, sub_self, Finset.sum_const_zero, add_zero, zero_sub]
        have hH_zero :
            ∑ y : {e : E // G.src e ∈ T ∧ G.dst e ∈ T} ⊕ Fin 3,
              ((if H.dst y = u then φ' y else 0) -
               (if H.src y = u then φ' y else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
            hφ'_circ u, sub_self]
        rw [Fintype.sum_sum_type] at hH_zero
        have hinl_sum :
            (∑ e : E, ((if G.dst e = x then φ_int e else 0) - (if G.src e = x then φ_int e else 0))) =
            ∑ e₀ : {e : E // G.src e ∈ T ∧ G.dst e ∈ T},
              ((if H.dst (Sum.inl e₀) = u then φ' (Sum.inl e₀) else 0) -
               (if H.src (Sum.inl e₀) = u then φ' (Sum.inl e₀) else 0)) := by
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
          dsimp [g, φ_int, H, smoothGraph, u]
          simp [e₀.2, Subtype.ext_iff]
        have hinr_sum :
            (∑ i : ZMod 6, -(if D.extNbr i = x then spkVal i else 0)) =
            ∑ k : Fin 3,
              ((if H.dst (Sum.inr k) = u then φ' (Sum.inr k) else 0) -
               (if H.src (Sum.inr k) = u then φ' (Sum.inr k) else 0)) := by
          have hf3_u : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
          rw [hz6_u,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_singleton,
            hf3_u,
            Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
          dsimp only [spkVal, H, smoothGraph, wSub, u]
          simp only [Subtype.ext_iff, ↓reduceIte,
            (by decide : (1 : ZMod 6) ≠ 0), (by decide : (2 : ZMod 6) ≠ 0),
            (by decide : (2 : ZMod 6) ≠ 1), (by decide : (3 : ZMod 6) ≠ 0),
            (by decide : (3 : ZMod 6) ≠ 1), (by decide : (3 : ZMod 6) ≠ 2),
            (by decide : (4 : ZMod 6) ≠ 0), (by decide : (4 : ZMod 6) ≠ 1),
            (by decide : (4 : ZMod 6) ≠ 2), (by decide : (4 : ZMod 6) ≠ 3),
            (by decide : (5 : ZMod 6) ≠ 0), (by decide : (5 : ZMod 6) ≠ 1),
            (by decide : (5 : ZMod 6) ≠ 2), (by decide : (5 : ZMod 6) ≠ 3),
            (by decide : (5 : ZMod 6) ≠ 4)]
          dsimp [a₀, a₁, a₂]
          have hneg_ite : ∀ (P : Prop) [Decidable P] (z : ZMod 5),
              -(if P then -z else 0) = if P then z else 0 := by
            intro P _ z; by_cases hP : P <;> simp [hP]
          rw [hneg_ite (D.extNbr 1 = x) a₀, hneg_ite (D.extNbr 3 = x) a₁,
            hneg_ite (D.extNbr 5 = x) a₂]
          ring
        rw [hinl_sum, hinr_sum]
        exact hH_zero
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hnet_zero
    exact sub_eq_zero.mp hnet_zero
  · have hmul_nz : ∀ x y : ZMod 5, x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by decide
    rcases D.edge_trichotomy e with hboth | ⟨j, rfl⟩ | ⟨i, rfl⟩
    · change G.src e ∈ T ∧ G.dst e ∈ T at hboth
      have hnc : ∀ j : ZMod 6, e ≠ D.cEdge j := by
        intro j rfl; exact hcEdge_not_T j hboth
      have hns : ∀ i : ZMod 6, e ≠ D.spoke i := by
        intro i rfl; exact hspoke_not_T i hboth
      have hc0_sum : (∑ j : ZMod 6, φ_cyc j e) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [φ_cyc, hnc j]
      have hs0_sum : (∑ i : ZMod 6, φ_spk i e) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [φ_spk, hns i]
      dsimp [φ, φ_int]
      rw [hc0_sum, hs0_sum, add_zero, add_zero]
      simp [hboth, hφ'_nz (Sum.inl ⟨e, hboth⟩)]
    · have hint0 : φ_int (D.cEdge j) = 0 := by simp [φ_int, hcEdge_not_T j]
      have hs0_sum : (∑ i : ZMod 6, φ_spk i (D.cEdge j)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [φ_spk, D.cEdge_ne_spoke j i]
      have hc_single : (∑ j' : ZMod 6, φ_cyc j' (D.cEdge j)) = cycDir j * cycVal j := by
        rw [Finset.sum_eq_single j]
        · simp [φ_cyc]
        · intro j' _ hne; simp [φ_cyc, D.cEdge_inj.ne hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      dsimp [φ]
      rw [hint0, hc_single, hs0_sum, zero_add, add_zero]
      have hdir_nz : cycDir j ≠ 0 := by dsimp [cycDir]; split_ifs <;> decide
      have hval_nz : cycVal j ≠ 0 := by
        rcases hz6_all j with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [cycVal] using hca0
        · simpa [cycVal, (by decide : (1 : ZMod 6) ≠ 0)] using hc0
        · simpa [cycVal, (by decide : (2 : ZMod 6) ≠ 0), (by decide : (2 : ZMod 6) ≠ 1)] using hca1
        · simpa [cycVal, (by decide : (3 : ZMod 6) ≠ 0), (by decide : (3 : ZMod 6) ≠ 1),
            (by decide : (3 : ZMod 6) ≠ 2)] using hc0
        · simpa [cycVal, (by decide : (4 : ZMod 6) ≠ 0), (by decide : (4 : ZMod 6) ≠ 1),
            (by decide : (4 : ZMod 6) ≠ 2), (by decide : (4 : ZMod 6) ≠ 3)] using hca2
        · simpa [cycVal, (by decide : (5 : ZMod 6) ≠ 0), (by decide : (5 : ZMod 6) ≠ 1),
            (by decide : (5 : ZMod 6) ≠ 2), (by decide : (5 : ZMod 6) ≠ 3),
            (by decide : (5 : ZMod 6) ≠ 4)] using hc0
      exact hmul_nz _ _ hdir_nz hval_nz
    · have hint0 : φ_int (D.spoke i) = 0 := by simp [φ_int, hspoke_not_T i]
      have hc0_sum : (∑ j : ZMod 6, φ_cyc j (D.spoke i)) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [φ_cyc, (D.cEdge_ne_spoke j i).symm]
      have hs_single : (∑ i' : ZMod 6, φ_spk i' (D.spoke i)) = spkDir i * spkVal i := by
        rw [Finset.sum_eq_single i]
        · simp [φ_spk]
        · intro i' _ hne; simp [φ_spk, D.spoke_inj.ne hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      dsimp [φ]
      rw [hint0, hc0_sum, hs_single, add_zero, zero_add]
      have hdir_nz : spkDir i ≠ 0 := by dsimp [spkDir]; split_ifs <;> decide
      have hval_nz : spkVal i ≠ 0 := by
        rcases hz6_all i with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [spkVal] using ha₀_nz
        · simpa [spkVal, (by decide : (1 : ZMod 6) ≠ 0)] using ha₀_nz
        · simpa [spkVal, (by decide : (2 : ZMod 6) ≠ 0), (by decide : (2 : ZMod 6) ≠ 1)] using ha₁_nz
        · simpa [spkVal, (by decide : (3 : ZMod 6) ≠ 0), (by decide : (3 : ZMod 6) ≠ 1),
            (by decide : (3 : ZMod 6) ≠ 2)] using ha₁_nz
        · simpa [spkVal, (by decide : (4 : ZMod 6) ≠ 0), (by decide : (4 : ZMod 6) ≠ 1),
            (by decide : (4 : ZMod 6) ≠ 2), (by decide : (4 : ZMod 6) ≠ 3)] using ha₂_nz
        · simpa [spkVal, (by decide : (5 : ZMod 6) ≠ 0), (by decide : (5 : ZMod 6) ≠ 1),
            (by decide : (5 : ZMod 6) ≠ 2), (by decide : (5 : ZMod 6) ≠ 3),
            (by decide : (5 : ZMod 6) ≠ 4)] using ha₂_nz
      exact hmul_nz _ _ hdir_nz hval_nz

end SixCycleData

/-- **Cubic `6`-Cycle `3`-Chord Reduction Theorem**:
on any finite bridgeless quasi-`4`-edge-connected loopless cubic graph `G` of girth at least `6`,
every length-`6` closed distinct-edge trail induces a strictly smaller bridgeless loopless cubic
graph on `|V| - 6` vertices whose `5`-flowability lifts to `G`. -/
theorem exists_smaller_bridgeless_cubic_of_sixCycle
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} (hbr : IsBridgeless G) (hcubic : IsLooplessCubic G)
    (hgirth6 : HasGirthAtLeast G 6)
    (hquasi4 : ∀ S : Finset V, (cutEdges G S).card ≤ 3 → S.card ≤ 1 ∨ (Finset.univ \ S).card ≤ 1)
    (htrail6 : HasClosedTrailOfLength G 6) :
    ∃ (W F : Type) (_ : Fintype W) (_ : Fintype F) (_ : DecidableEq W) (_ : DecidableEq F)
      (H : OrientedGraph W F),
      Fintype.card W < Fintype.card V ∧
      IsBridgeless H ∧
      IsLooplessCubic H ∧
      (HasNowhereZeroIntFlow H 5 → HasNowhereZeroIntFlow G 5) := by
  rcases htrail6 with ⟨_, v, cEdge, he_inj, hcycle⟩
  let D := extractSixCycleData hcubic hgirth6 v cEdge he_inj hcycle
  exact ⟨{u : V // u ∈ D.remVerts},
    {e : E // G.src e ∈ D.remVerts ∧ G.dst e ∈ D.remVerts} ⊕ Fin 3,
    inferInstance, inferInstance, inferInstance, inferInstance, D.smoothGraph,
    D.card_remVerts_lt, D.isBridgeless_smoothGraph hbr hquasi4,
    D.isLooplessCubic_smoothGraph hcubic, D.hasNowhereZeroIntFlow_five_of_smoothGraph⟩

end TruthMines.TutteFiveFlowConjecture
