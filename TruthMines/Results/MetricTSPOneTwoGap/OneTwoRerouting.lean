module

public import TruthMines.Results.MetricTSPOneTwoGap.OneTwoMetricReduction

/-!
# Universal-Vertex Flow Rerouting for Symmetric `(1,2)`-TSP

Formalizes the universal cost-`1` vertex reduction (Qian, Schalekamp, Williamson, and van Zuylen
2015, Lemma 4.2) directly on `subtourLP n` without requiring external splitting-off theorems:
rerouting one unit of LP weight proportionally across `costTwoEdges c` through a new vertex
`Fin.last n` preserves `subtourLP` feasibility and exact `lpCost`, reducing arbitrary `(1,2)`-TSP
instances to `N ≤ lpCost c' x' < N + 1` while shortcutting tours back via metricity.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset SimpleGraph

/-- Proportional unit weight shifted off cost-`2` edges when `1 ≤ costTwoSum c x`. -/
noncomputable def rerouteDelta {n : ℕ} (c x : Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) : ℝ :=
  open Classical in
  if e ∈ costTwoEdges c then x e / costTwoSum c x else 0

lemma rerouteDelta_nonneg {n : ℕ} {c x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n)
    (e : Sym2 (Fin n)) : 0 ≤ rerouteDelta c x e := by
  classical
  dsimp [rerouteDelta]
  split_ifs with h
  · exact div_nonneg (hx.1 e) (Finset.sum_nonneg fun f _ => hx.1 f)
  · exact le_refl 0

lemma rerouteDelta_le_self {n : ℕ} {c x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n)
    (hM : 1 ≤ costTwoSum c x) (e : Sym2 (Fin n)) : rerouteDelta c x e ≤ x e := by
  classical
  dsimp [rerouteDelta]
  split_ifs with h
  · exact div_le_self (hx.1 e) hM
  · exact hx.1 e

lemma sum_edgeFinset_rerouteDelta {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
    (hM : 1 ≤ costTwoSum c x) :
    (∑ e ∈ edgeFinset n, rerouteDelta c x e) = 1 := by
  classical
  have hsub : costTwoEdges c ⊆ edgeFinset n := by
    dsimp [costTwoEdges]; exact filter_subset _ _
  have h1 :
      (∑ e ∈ edgeFinset n, rerouteDelta c x e) =
        ∑ e ∈ costTwoEdges c, x e / costTwoSum c x := by
    dsimp [rerouteDelta]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext e
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [h1]
  have hdiv :
      (∑ e ∈ costTwoEdges c, x e / costTwoSum c x) =
        (∑ e ∈ costTwoEdges c, x e) * (costTwoSum c x)⁻¹ := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hdiv]
  change costTwoSum c x * (costTwoSum c x)⁻¹ = 1
  exact mul_inv_cancel₀ (by linarith)

lemma cutSum_singleton_eq_sum_erase {m : ℕ} (y : Sym2 (Fin m) → ℝ) (u : Fin m) :
    cutSum y {u} = ∑ v ∈ Finset.univ.erase u, y s(u, v) := by
  dsimp [cutSum]
  refine Finset.sum_bij'
    (fun e _ =>
      open Classical in
      if h : ∃ v ∈ Finset.univ.erase u, e = s(u, v) then Classical.choose h else u)
    (fun v _ => s(u, v))
    ?_ ?_ ?_ ?_ ?_
  · intro e he
    classical
    have hex : ∃ v ∈ Finset.univ.erase u, e = s(u, v) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset {u} he)
        rcases (mem_cutEdges_singleton_iff u hab).mp he with rfl | rfl
        · exact ⟨b, mem_erase.mpr ⟨hab.symm, mem_univ b⟩, rfl⟩
        · exact ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, Sym2.eq_swap⟩
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).1
  · intro v hv
    have hvu : v ≠ u := (mem_erase.mp hv).1
    exact (mem_cutEdges_singleton_iff u hvu.symm).mpr (Or.inl rfl)
  · intro e he
    classical
    have hex : ∃ v ∈ Finset.univ.erase u, e = s(u, v) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset {u} he)
        rcases (mem_cutEdges_singleton_iff u hab).mp he with rfl | rfl
        · exact ⟨b, mem_erase.mpr ⟨hab.symm, mem_univ b⟩, rfl⟩
        · exact ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, Sym2.eq_swap⟩
    simp only [hex, ↓reduceDIte]
    exact (Classical.choose_spec hex).2.symm
  · intro v hv
    classical
    have hvu : v ≠ u := (mem_erase.mp hv).1
    have hex : ∃ w ∈ Finset.univ.erase u, s(u, v) = s(u, w) := ⟨v, hv, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hspec := (Classical.choose_spec hex).2
    rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hspec
    rcases hspec with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2.symm
    · exact absurd h2 hvu
  · intro e he
    classical
    have hex : ∃ v ∈ Finset.univ.erase u, e = s(u, v) := by
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset {u} he)
        rcases (mem_cutEdges_singleton_iff u hab).mp he with rfl | rfl
        · exact ⟨b, mem_erase.mpr ⟨hab.symm, mem_univ b⟩, rfl⟩
        · exact ⟨a, mem_erase.mpr ⟨hab, mem_univ a⟩, Sym2.eq_swap⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg y (Classical.choose_spec hex).2
lemma cutEdges_compl {m : ℕ} (S : Finset (Fin m)) : cutEdges Sᶜ = cutEdges S := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_cutEdges_iff, mem_compl, not_not]
    tauto

lemma cutSum_compl {m : ℕ} (y : Sym2 (Fin m) → ℝ) (S : Finset (Fin m)) :
    cutSum y Sᶜ = cutSum y S := by
  simp [cutSum, cutEdges_compl]

/-- Decomposition of `cutSum y S` across embedded edges in `Fin n` and incident edges to
`Fin.last n` whenever `Fin.last n ∉ S`. -/
lemma cutSum_ext_not_mem_last {n : ℕ} (y : Sym2 (Fin (n + 1)) → ℝ)
    (S : Finset (Fin (n + 1))) (hLast : Fin.last n ∉ S) :
    let T : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.castSucc ∈ S
    cutSum y S =
      (∑ e ∈ cutEdges T, y (e.map Fin.castSucc)) +
      (∑ u ∈ T, y s(u.castSucc, Fin.last n)) := by
  intro T
  dsimp [cutSum]
  let E₁ : Finset (Sym2 (Fin (n + 1))) := (cutEdges T).image (Sym2.map Fin.castSucc)
  let E₂ : Finset (Sym2 (Fin (n + 1))) := T.image (fun u : Fin n => s(u.castSucc, Fin.last n))
  have hDisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨f, _, rfl⟩
    rcases mem_image.mp he₂ with ⟨u, _, hEq⟩
    induction f using Sym2.ind with
    | _ a b =>
      have hEq' : s(a.castSucc, b.castSucc) = s(u.castSucc, Fin.last n) := hEq.symm
      rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hEq'
      rcases hEq' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_ne_last b h2
      · exact Fin.castSucc_ne_last a h1
  have hUnion : cutEdges S = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      rw [mem_cutEdges_iff, mem_union]
      refine Fin.lastCases ?_ (fun u => ?_) p <;> refine Fin.lastCases ?_ (fun v => ?_) q
      · simp only [hLast, false_and, or_self, false_iff, not_or]
        constructor
        · intro he₁
          rcases mem_image.mp he₁ with ⟨f, _, hf⟩
          induction f using Sym2.ind with
          | _ a b =>
            have hf' : s(a.castSucc, b.castSucc) = s(Fin.last n, Fin.last n) := hf
            rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hf'
            rcases hf' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Fin.castSucc_ne_last a h1
        · intro he₂
          rcases mem_image.mp he₂ with ⟨w, _, hEq⟩
          rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hEq
          rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Fin.castSucc_ne_last w h1
      · simp only [hLast, false_and, not_false_eq_true, and_true, false_or]
        constructor
        · intro hv
          right
          refine mem_image.mpr ⟨v, ?_, Sym2.eq_swap⟩
          simp [T, hv]
        · rintro (he₁ | he₂)
          · exfalso
            rcases mem_image.mp he₁ with ⟨f, _, hf⟩
            induction f using Sym2.ind with
            | _ a b =>
              have hf' : s(a.castSucc, b.castSucc) = s(Fin.last n, v.castSucc) := hf
              rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hf'
              rcases hf' with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Fin.castSucc_ne_last a h1
              · exact Fin.castSucc_ne_last b h2
          · rcases mem_image.mp he₂ with ⟨w, hw, hEq⟩
            rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 (Fin.castSucc_ne_last w)
            · have hwv : w = v := Fin.castSucc_injective n h1
              subst hwv
              exact (mem_filter.mp hw).2
      · simp only [hLast, not_false_eq_true, and_true, false_and, or_false]
        constructor
        · intro hu
          right
          refine mem_image.mpr ⟨u, ?_, rfl⟩
          simp [T, hu]
        · rintro (he₁ | he₂)
          · exfalso
            rcases mem_image.mp he₁ with ⟨f, _, hf⟩
            induction f using Sym2.ind with
            | _ a b =>
              have hf' : s(a.castSucc, b.castSucc) = s(u.castSucc, Fin.last n) := hf
              rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hf'
              rcases hf' with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact Fin.castSucc_ne_last b h2
              · exact Fin.castSucc_ne_last a h1
          · rcases mem_image.mp he₂ with ⟨w, hw, hEq⟩
            rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hwu : w = u := Fin.castSucc_injective n h1
              subst hwu
              exact (mem_filter.mp hw).2
            · exact absurd h1 (Fin.castSucc_ne_last w)
      · constructor
        · intro hcut
          left
          refine mem_image.mpr ⟨s(u, v), ?_, rfl⟩
          rw [mem_cutEdges_iff]
          simp [T, hcut]
        · rintro (he₁ | he₂)
          · rcases mem_image.mp he₁ with ⟨f, hf, hEq⟩
            have hfeq : f = s(u, v) := Sym2.map.injective (Fin.castSucc_injective n) hEq
            subst hfeq
            rw [mem_cutEdges_iff] at hf
            simpa [T] using hf
          · exfalso
            rcases mem_image.mp he₂ with ⟨w, _, hEq⟩
            rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hEq
            rcases hEq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact Fin.castSucc_ne_last v h2.symm
            · exact Fin.castSucc_ne_last u h2.symm
  rw [hUnion, Finset.sum_union hDisj]
  congr 1
  · exact Finset.sum_image fun f₁ _ f₂ _ h => Sym2.map.injective (Fin.castSucc_injective n) h
  · refine Finset.sum_image fun u₁ _ u₂ _ h => ?_
    rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Fin.castSucc_injective n h1
    · exact absurd h2.symm (Fin.castSucc_ne_last u₂)
/-- Rerouting one unit of cost-`2` weight through `Fin.last n` preserves `subtourLP` feasibility
and exact `lpCost`. -/
theorem extWeight_mem_subtourLP_and_lpCost {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
    (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP n) (hge : (n : ℝ) + 1 ≤ lpCost c x) :
    let δ := rerouteDelta c x
    extWeight x δ ∈ subtourLP (n + 1) ∧ lpCost (extCost c) (extWeight x δ) = lpCost c x := by
  have hM : 1 ≤ costTwoSum c x := by linarith [lpCost_eq_add_costTwoSum hc hx]
  let δ := rerouteDelta c x
  have hδ_nn : ∀ e, 0 ≤ δ e := rerouteDelta_nonneg hx
  have hδ_le : ∀ e, δ e ≤ x e := rerouteDelta_le_self hx hM
  have hδ_sum : (∑ e ∈ edgeFinset n, δ e) = 1 := sum_edgeFinset_rerouteDelta hM
  have hlast_deg : cutSum (extWeight x δ) {Fin.last n} = 2 := by
    rw [cutSum_singleton_eq_sum_erase]
    have herase :
        (Finset.univ.erase (Fin.last n)) = Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)) := by
      ext a
      refine Fin.lastCases ?_ (fun u => ?_) a
      · simp
      · simp [Fin.castSucc_ne_last u]
    rw [herase, Finset.sum_image (fun u _ v _ h => Fin.castSucc_injective n h)]
    have hcongr :
        (∑ u : Fin n, extWeight x δ s(Fin.last n, u.castSucc)) = ∑ u : Fin n, cutSum δ {u} := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [extWeight_last_castSucc, cutSum_singleton_eq_sum_erase]
    rw [hcongr, sum_cutSum_singleton_eq_two_mul_sum_edgeFinset, hδ_sum]
    ring
  have hcast_deg : ∀ u : Fin n, cutSum (extWeight x δ) {u.castSucc} = 2 := by
    intro u
    have hnot : Fin.last n ∉ ({u.castSucc} : Finset (Fin (n + 1))) := by
      intro hmem
      exact Fin.castSucc_ne_last u (mem_singleton.mp hmem).symm
    rw [cutSum_ext_not_mem_last (extWeight x δ) {u.castSucc} hnot]
    have hT : (Finset.univ.filter fun w : Fin n => w.castSucc ∈ ({u.castSucc} : Finset (Fin (n + 1)))) = {u} := by
      ext w; simp [Fin.castSucc_inj]
    rw [hT, Finset.sum_singleton, extWeight_castSucc_last, ← cutSum_singleton_eq_sum_erase]
    have h1 :
        (∑ e ∈ cutEdges ({u} : Finset (Fin n)), extWeight x δ (e.map Fin.castSucc)) =
          cutSum x {u} - cutSum δ {u} := by
      dsimp [cutSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset {u} he)
        change extWeight x δ s(a.castSucc, b.castSucc) = x s(a, b) - δ s(a, b)
        simp [hab]
    linarith [hx.2.1 u]
  have hcut_not_last :
      ∀ S : Finset (Fin (n + 1)), S.Nonempty → Fin.last n ∉ S → 2 ≤ cutSum (extWeight x δ) S := by
    intro S hSne hLast
    let T : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.castSucc ∈ S
    have hTne : T.Nonempty := by
      rcases hSne with ⟨a, ha⟩
      revert ha
      refine Fin.lastCases ?_ (fun u => ?_) a
      · intro ha; exact absurd ha hLast
      · intro hu; exact ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
    by_cases hTuniv : T = Finset.univ
    · have hScompl : Sᶜ = {Fin.last n} := by
        ext a
        refine Fin.lastCases ?_ (fun u => ?_) a
        · simp [hLast]
        · have hu : u ∈ T := by rw [hTuniv]; exact mem_univ u
          have huS : u.castSucc ∈ S := (mem_filter.mp hu).2
          simp [huS, Fin.castSucc_ne_last]
      have h1 := cutSum_compl (extWeight x δ) S
      rw [hScompl, hlast_deg] at h1
      linarith
    · rw [cutSum_ext_not_mem_last (extWeight x δ) S hLast]
      have hInt :
          (∑ e ∈ cutEdges T, extWeight x δ (e.map Fin.castSucc)) =
            cutSum x T - cutSum δ T := by
        dsimp [cutSum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := mem_edgeFinset_iff.mp (cutEdges_subset_edgeFinset T he)
          change extWeight x δ s(a.castSucc, b.castSucc) = x s(a, b) - δ s(a, b)
          simp [hab]
      have hExt : cutSum δ T ≤ ∑ u ∈ T, extWeight x δ s(u.castSucc, Fin.last n) := by
        have hcutT : cutSum δ T = ∑ u ∈ T, ∑ v ∈ Tᶜ, δ s(u, v) := by
          dsimp [cutSum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij'
            (fun e _ =>
              open Classical in
              if h : ∃ p ∈ T ×ˢ Tᶜ, e = s(p.1, p.2) then Classical.choose h
              else (hTne.choose, hTne.choose))
            (fun p _ => s(p.1, p.2))
            ?_ ?_ ?_ ?_ ?_
          · intro e he
            classical
            have hex : ∃ p ∈ T ×ˢ Tᶜ, e = s(p.1, p.2) := by
              induction e using Sym2.ind with
              | _ a b =>
                rcases (mem_cutEdges_iff T).mp he with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact ⟨(a, b), mem_product.mpr ⟨ha, mem_compl.mpr hb⟩, rfl⟩
                · exact ⟨(b, a), mem_product.mpr ⟨hb, mem_compl.mpr ha⟩, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte]
            exact (Classical.choose_spec hex).1
          · intro p hp
            rcases mem_product.mp hp with ⟨hp1, hp2⟩
            exact (mem_cutEdges_iff T).mpr (Or.inl ⟨hp1, mem_compl.mp hp2⟩)
          · intro e he
            classical
            have hex : ∃ p ∈ T ×ˢ Tᶜ, e = s(p.1, p.2) := by
              induction e using Sym2.ind with
              | _ a b =>
                rcases (mem_cutEdges_iff T).mp he with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact ⟨(a, b), mem_product.mpr ⟨ha, mem_compl.mpr hb⟩, rfl⟩
                · exact ⟨(b, a), mem_product.mpr ⟨hb, mem_compl.mpr ha⟩, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte]
            exact (Classical.choose_spec hex).2.symm
          · intro p hp
            classical
            rcases mem_product.mp hp with ⟨hp1, _⟩
            have hex : ∃ q ∈ T ×ˢ Tᶜ, s(p.1, p.2) = s(q.1, q.2) := ⟨p, hp, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hq := (Classical.choose_spec hex).1
            rcases mem_product.mp hq with ⟨_, hq2⟩
            have hspec := (Classical.choose_spec hex).2
            rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hspec
            rcases hspec with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext h1.symm h2.symm
            · exfalso
              exact (mem_compl.mp hq2) (h1 ▸ hp1)
          · intro e he
            classical
            have hex : ∃ p ∈ T ×ˢ Tᶜ, e = s(p.1, p.2) := by
              induction e using Sym2.ind with
              | _ a b =>
                rcases (mem_cutEdges_iff T).mp he with ⟨ha, hb⟩ | ⟨hb, ha⟩
                · exact ⟨(a, b), mem_product.mpr ⟨ha, mem_compl.mpr hb⟩, rfl⟩
                · exact ⟨(b, a), mem_product.mpr ⟨hb, mem_compl.mpr ha⟩, Sym2.eq_swap⟩
            simp only [hex, ↓reduceDIte]
            exact congrArg δ (Classical.choose_spec hex).2
        rw [hcutT]
        refine Finset.sum_le_sum fun u hu => ?_
        rw [extWeight_castSucc_last]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hδ_nn s(u, v))
        intro v hv
        exact mem_erase.mpr ⟨fun hEq => (mem_compl.mp hv) (hEq ▸ hu), mem_univ v⟩
      linarith [hx.2.2 T hTne hTuniv]
  have hmem : extWeight x δ ∈ subtourLP (n + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e
      induction e using Sym2.ind with
      | _ a b =>
        refine Fin.lastCases ?_ (fun u => ?_) a <;> refine Fin.lastCases ?_ (fun v => ?_) b
        · simp
        · simp only [extWeight_last_castSucc]
          exact Finset.sum_nonneg fun w _ => hδ_nn s(v, w)
        · simp only [extWeight_castSucc_last]
          exact Finset.sum_nonneg fun w _ => hδ_nn s(u, w)
        · simp only [extWeight_castSucc_castSucc]
          split_ifs
          · exact le_refl 0
          · linarith [hδ_le s(u, v)]
    · intro a
      refine Fin.lastCases hlast_deg hcast_deg a
    · intro S hSne hSuniv
      by_cases hLast : Fin.last n ∈ S
      · have hCne : Sᶜ.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hEmpty
          exact hSuniv hEmpty
        have hCLast : Fin.last n ∉ Sᶜ := by simp [hLast]
        rw [← cutSum_compl]
        exact hcut_not_last Sᶜ hCne hCLast
      · exact hcut_not_last S hSne hLast
  refine ⟨hmem, ?_⟩
  have hExtMetric : IsOneTwoMetric (extCost c) := isOneTwoMetric_extCost hc
  rw [lpCost_eq_add_costTwoSum hExtMetric hmem, lpCost_eq_add_costTwoSum hc hx]
  have hCostTwoEq :
      costTwoEdges (extCost c) = (costTwoEdges c).image (Sym2.map Fin.castSucc) := by
    classical
    ext e
    simp only [costTwoEdges, mem_filter, mem_image]
    constructor
    · rintro ⟨heEdge, he2⟩
      induction e using Sym2.ind with
      | _ a b =>
        revert heEdge he2
        refine Fin.lastCases ?_ (fun u => ?_) a <;> refine Fin.lastCases ?_ (fun v => ?_) b <;>
          intro heEdge he2
        · simp at he2
        · simp at he2
        · simp at he2
        · have hab : u.castSucc ≠ v.castSucc := mem_edgeFinset_iff.mp heEdge
          have huv : u ≠ v := fun h => hab (by rw [h])
          simp only [extCost_castSucc_castSucc] at he2
          exact ⟨s(u, v), ⟨mem_edgeFinset_iff.mpr huv, he2⟩, rfl⟩
    · rintro ⟨f, ⟨hfEdge, hf2⟩, rfl⟩
      induction f using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mem_edgeFinset_iff.mp hfEdge
        have hab : u.castSucc ≠ v.castSucc := fun h => huv (Fin.castSucc_injective n h)
        exact ⟨mem_edgeFinset_iff.mpr hab, by simpa using hf2⟩
  have hSumTwo : costTwoSum (extCost c) (extWeight x δ) = costTwoSum c x - 1 := by
    dsimp [costTwoSum]
    rw [hCostTwoEq, Finset.sum_image (fun f₁ _ f₂ _ h =>
      Sym2.map.injective (Fin.castSucc_injective n) h)]
    have hcongr :
        (∑ f ∈ costTwoEdges c, extWeight x δ (f.map Fin.castSucc)) =
          ∑ f ∈ costTwoEdges c, (x f - δ f) := by
      refine Finset.sum_congr rfl fun f hf => ?_
      classical
      have hfEdge : f ∈ edgeFinset n := (mem_filter.mp hf).1
      induction f using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := mem_edgeFinset_iff.mp hfEdge
        change extWeight x δ s(u.castSucc, v.castSucc) = x s(u, v) - δ s(u, v)
        simp [huv]
    rw [hcongr, Finset.sum_sub_distrib]
    have hδ_two : (∑ f ∈ costTwoEdges c, δ f) = 1 := by
      rw [← hδ_sum]
      classical
      have hsub : costTwoEdges c ⊆ edgeFinset n := filter_subset _ _
      have h1 :
          (∑ f ∈ edgeFinset n, δ f) =
            ∑ f ∈ edgeFinset n, if f ∈ costTwoEdges c then δ f else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp [δ, rerouteDelta]
        by_cases hf : f ∈ costTwoEdges c <;> simp [hf]
      rw [h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext f
      exact ⟨fun h => Finset.mem_filter.mpr ⟨hsub h, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
    change costTwoSum c x - (∑ f ∈ costTwoEdges c, δ f) = costTwoSum c x - 1
    rw [hδ_two]
  push_cast
  linarith

end TruthMines.Results.MetricTSPOneTwoGap
