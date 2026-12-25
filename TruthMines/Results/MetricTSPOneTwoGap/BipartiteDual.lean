module

public import TruthMines.Results.MetricTSPOneTwoGap.CaterpillarPathCover
public import Mathlib.Combinatorics.Hall.Finite

/-!
# Hall Marriage Subtour-LP Dual Saturation and Pure-Cycle Star `11/9` Merging

Proves via Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_existsInjective'`) and an
explicit Subtour-LP dual potential witness (Qian, Schalekamp, Williamson, and van Zuylen 2015,
Lemma 2.2) that whenever `lpCost c x < (N : ℝ) + 1`, every collection of proper pure cost-`1`
cycles admits an injective cost-`1` matching into external vertices of `Fin N`, and proves the
`11/9` caterpillar path-cover bound for arbitrary pure-cycle stars.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

open Finset

/-- External vertices in `Fin N` adjacent via at least one cost-`1` edge to pure cycle `C i`. -/
noncomputable def hallNbr {N m : ℕ} (c : Sym2 (Fin N) → ℝ) (C : Fin m → PureCycle c)
    (i : Fin m) : Finset (Fin N) :=
  open Classical in
  Finset.univ.filter fun v => v ∉ (C i).verts ∧ ∃ w ∈ (C i).verts, c s(w, v) = 1

lemma mem_hallNbr_iff {N m : ℕ} {c : Sym2 (Fin N) → ℝ} {C : Fin m → PureCycle c}
    {i : Fin m} {v : Fin N} :
    v ∈ hallNbr c C i ↔ (v ∉ (C i).verts ∧ ∃ w ∈ (C i).verts, c s(w, v) = 1) := by
  classical
  simp [hallNbr]

/-- **Subtour-LP Dual Saturation of Pure Cycles (QSWvZ Lemma 2.2 via Hall's Marriage Theorem)**:
When `lpCost c x < (N : ℝ) + 1`, any pairwise-disjoint family of proper pure cost-`1` cycles
`C : Fin m → PureCycle c` admits an injective matching `f : Fin m → Fin N` with
`∀ i, f i ∈ hallNbr c C i`. -/
theorem exists_pureCycle_matching {N m : ℕ} {c x : Sym2 (Fin N) → ℝ}
    (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N) (hlt : lpCost c x < (N : ℝ) + 1)
    (C : Fin m → PureCycle c)
    (hDisj : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (hProper : ∀ i : Fin m, (C i).verts.toFinset ≠ Finset.univ) :
    ∃ f : Fin m → Fin N, Function.Injective f ∧ ∀ i : Fin m, f i ∈ hallNbr c C i := by
  classical
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' (hallNbr c C)]
  intro A
  by_contra hlt_card
  have hviol : (A.biUnion (hallNbr c C)).card + 1 ≤ A.card := by omega
  let VM : Finset (Fin N) := A.biUnion (hallNbr c C)
  let π : Fin N → ℝ := fun v => if v ∈ VM then 0 else (1 : ℝ) / 2
  have hπ_le : ∀ v : Fin N, π v ≤ (1 : ℝ) / 2 := by
    intro v; dsimp [π]; split_ifs <;> linarith
  have hcard_le_one : ∀ u : Fin N, (A.filter fun i => u ∈ (C i).verts).card ≤ 1 := by
    intro u
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj i₁ i₂ hne)
      (List.mem_toFinset.mpr (mem_filter.mp hi₁).2)
      (List.mem_toFinset.mpr (mem_filter.mp hi₂).2)
  have hEdgeDual :
      ∀ e ∈ edgeFinset N,
        Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e +
          (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) ≤ c e := by
    intro e he
    have hCutRewrite :
        (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) =
          ((A.filter fun i => e ∈ cutEdges (C i).verts.toFinset).card : ℝ) * ((1 : ℝ) / 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hCutRewrite]
    induction e using Sym2.ind with
    | _ u v =>
      change π u + π v +
        ((A.filter fun i => s(u, v) ∈ cutEdges (C i).verts.toFinset).card : ℝ) * ((1 : ℝ) / 2) ≤
        c s(u, v)
      let Au := A.filter fun i => u ∈ (C i).verts
      let Av := A.filter fun i => v ∈ (C i).verts
      let Acut := A.filter fun i => s(u, v) ∈ cutEdges (C i).verts.toFinset
      have hSubBoth : Acut ⊆ Au ∪ Av := by
        intro i hi
        rcases mem_filter.mp hi with ⟨hiA, hcut⟩
        rw [mem_cutEdges_iff] at hcut
        simp only [List.mem_toFinset] at hcut
        rw [mem_union]
        rcases hcut with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact Or.inl (mem_filter.mpr ⟨hiA, hu⟩)
        · exact Or.inr (mem_filter.mpr ⟨hiA, hv⟩)
      have hAcut_le_two : Acut.card ≤ 2 := by
        have h1 : Acut.card ≤ (Au ∪ Av).card := Finset.card_le_card hSubBoth
        have h2 : (Au ∪ Av).card ≤ Au.card + Av.card := Finset.card_union_le Au Av
        have h3 : Au.card ≤ 1 := hcard_le_one u
        have h4 : Av.card ≤ 1 := hcard_le_one v
        omega
      rcases hc.2 s(u, v) he with hc1 | hc2
      · rw [hc1]
        by_cases hAu : Au.Nonempty
        · rcases hAu with ⟨i₁, hi₁⟩
          rcases mem_filter.mp hi₁ with ⟨hi₁A, hu₁⟩
          by_cases hv₁ : v ∈ (C i₁).verts
          · have hAcut_zero : Acut.card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro j hj
              rcases mem_filter.mp hj with ⟨_, hjcut⟩
              rw [mem_cutEdges_iff] at hjcut
              simp only [List.mem_toFinset] at hjcut
              by_cases hji : j = i₁
              · subst hji
                rcases hjcut with ⟨_, hnot⟩ | ⟨_, hnot⟩
                · exact hnot hv₁
                · exact hnot hu₁
              · have hdj := hDisj j i₁ hji
                rcases hjcut with ⟨huj, _⟩ | ⟨hvj, _⟩
                · exact Finset.disjoint_left.mp hdj (List.mem_toFinset.mpr huj)
                    (List.mem_toFinset.mpr hu₁)
                · exact Finset.disjoint_left.mp hdj (List.mem_toFinset.mpr hvj)
                    (List.mem_toFinset.mpr hv₁)
            change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 1
            rw [hAcut_zero]
            linarith [hπ_le u, hπ_le v]
          · have hv_VM : v ∈ VM :=
              Finset.mem_biUnion.mpr ⟨i₁, hi₁A, mem_hallNbr_iff.mpr ⟨hv₁, u, hu₁, hc1⟩⟩
            have hπv : π v = 0 := by simp [π, hv_VM]
            by_cases hAv : Av.Nonempty
            · rcases hAv with ⟨i₂, hi₂⟩
              rcases mem_filter.mp hi₂ with ⟨hi₂A, hv₂⟩
              have hi₂_ne : i₂ ≠ i₁ := fun h => hv₁ (h ▸ hv₂)
              have hu₂ : u ∉ (C i₂).verts := fun hu₂_in =>
                Finset.disjoint_left.mp (hDisj i₁ i₂ hi₂_ne.symm)
                  (List.mem_toFinset.mpr hu₁) (List.mem_toFinset.mpr hu₂_in)
              have hvu1 : c s(v, u) = 1 := by rwa [Sym2.eq_swap]
              have hu_VM : u ∈ VM :=
                Finset.mem_biUnion.mpr ⟨i₂, hi₂A, mem_hallNbr_iff.mpr ⟨hu₂, v, hv₂, hvu1⟩⟩
              have hπu : π u = 0 := by simp [π, hu_VM]
              have hle2 : (Acut.card : ℝ) ≤ 2 := by exact_mod_cast hAcut_le_two
              change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 1
              linarith
            · rw [Finset.not_nonempty_iff_eq_empty] at hAv
              have hAcut_le_one : Acut.card ≤ 1 := by
                have h1 : Acut ⊆ Au := by simpa [hAv] using hSubBoth
                exact le_trans (Finset.card_le_card h1) (hcard_le_one u)
              have hle1 : (Acut.card : ℝ) ≤ 1 := by exact_mod_cast hAcut_le_one
              change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 1
              linarith [hπ_le u]
        · rw [Finset.not_nonempty_iff_eq_empty] at hAu
          by_cases hAv : Av.Nonempty
          · rcases hAv with ⟨i₂, hi₂⟩
            rcases mem_filter.mp hi₂ with ⟨hi₂A, hv₂⟩
            have hu₂ : u ∉ (C i₂).verts := by
              intro hu₂_in
              have : i₂ ∈ Au := mem_filter.mpr ⟨hi₂A, hu₂_in⟩
              simp [hAu] at this
            have hvu1 : c s(v, u) = 1 := by rwa [Sym2.eq_swap]
            have hu_VM : u ∈ VM :=
              Finset.mem_biUnion.mpr ⟨i₂, hi₂A, mem_hallNbr_iff.mpr ⟨hu₂, v, hv₂, hvu1⟩⟩
            have hπu : π u = 0 := by simp [π, hu_VM]
            have hAcut_le_one : Acut.card ≤ 1 := by
              have h1 : Acut ⊆ Av := by simpa [hAu] using hSubBoth
              exact le_trans (Finset.card_le_card h1) (hcard_le_one v)
            have hle1 : (Acut.card : ℝ) ≤ 1 := by exact_mod_cast hAcut_le_one
            change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 1
            linarith [hπ_le v]
          · rw [Finset.not_nonempty_iff_eq_empty] at hAv
            have hAcut_zero : Acut.card = 0 := by
              have h1 : Acut ⊆ ∅ := by simpa [hAu, hAv] using hSubBoth
              exact Finset.card_eq_zero.mpr (Finset.subset_empty.mp h1)
            change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 1
            rw [hAcut_zero]
            linarith [hπ_le u, hπ_le v]
      · rw [hc2]
        have hle2 : (Acut.card : ℝ) ≤ 2 := by exact_mod_cast hAcut_le_two
        change π u + π v + (Acut.card : ℝ) * ((1 : ℝ) / 2) ≤ 2
        linarith [hπ_le u, hπ_le v]
  -- Integrate dual inequality against `x ∈ subtourLP N`:
  have hSumLe :
      (∑ e ∈ edgeFinset N,
        (Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e +
          (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0)) * x e) ≤
      lpCost c x := by
    dsimp [lpCost]
    exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hEdgeDual e he) (hx.1 e)
  have hDegPart :
      (∑ e ∈ edgeFinset N,
        (Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e) * x e) =
      (N : ℝ) - (VM.card : ℝ) := by
    have h1 :
        (∑ e ∈ edgeFinset N,
          (Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e) * x e) =
        ∑ e ∈ edgeFinset N, (∑ w : Fin N, if e ∈ cutEdges ({w} : Finset (Fin N)) then π w * x e else 0) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← sum_singleton_cut_potentials π he, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
    rw [h1, Finset.sum_comm]
    have h2 :
        (∑ w : Fin N, ∑ e ∈ edgeFinset N, (if e ∈ cutEdges ({w} : Finset (Fin N)) then π w * x e else 0)) =
        ∑ w : Fin N, π w * 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← hx.2.1 w]
      dsimp [cutSum]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨cutEdges_subset_edgeFinset {w} h, h⟩⟩
    rw [h2]
    have h3 : (∑ w : Fin N, π w * 2) = ∑ w : Fin N, if w ∉ VM then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun w _ => by
        dsimp [π]
        by_cases hw : w ∈ VM <;> simp [hw]
    rw [h3]
    have h4 : (∑ w : Fin N, if w ∉ VM then (1 : ℝ) else 0) = ((Finset.univ.filter (· ∉ VM)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [h4]
    have hsub : VM ⊆ Finset.univ := Finset.subset_univ VM
    have hc_compl : (Finset.univ.filter (· ∉ VM)).card + VM.card = N := by
      have : Finset.univ.filter (· ∉ VM) = VMᶜ := by ext w; simp
      rw [this, Finset.card_compl_add_card VM, Fintype.card_fin]
    have hc_real : ((Finset.univ.filter (· ∉ VM)).card : ℝ) + (VM.card : ℝ) = (N : ℝ) := by
      exact_mod_cast hc_compl
    linarith
  have hCutPart :
      (A.card : ℝ) ≤
        ∑ e ∈ edgeFinset N,
          (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) * x e := by
    have h1 :
        (∑ e ∈ edgeFinset N,
          (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) * x e) =
        ∑ i ∈ A, ((1 : ℝ) / 2) * cutSum x (C i).verts.toFinset := by
      have hmul :
          (∑ e ∈ edgeFinset N,
            (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) * x e) =
          ∑ e ∈ edgeFinset N, ∑ i ∈ A,
            (if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) * x e else 0) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hmul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [cutSum]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨cutEdges_subset_edgeFinset _ h, h⟩⟩
    rw [h1]
    have hge2 : ∀ i ∈ A, (1 : ℝ) ≤ ((1 : ℝ) / 2) * cutSum x (C i).verts.toFinset := by
      intro i _
      have hne_i : (C i).verts.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil (C i).verts (C i).ne_nil with ⟨w, hw⟩
        exact ⟨w, List.mem_toFinset.mpr hw⟩
      have hcut2 := hx.2.2 (C i).verts.toFinset hne_i (hProper i)
      linarith
    calc
      (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ A, ((1 : ℝ) / 2) * cutSum x (C i).verts.toFinset := Finset.sum_le_sum hge2
  have hSplit :
      (∑ e ∈ edgeFinset N,
        (Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e +
          (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0)) * x e) =
      (∑ e ∈ edgeFinset N,
        (Sym2.lift ⟨fun u v => π u + π v, fun u v => add_comm (π u) (π v)⟩ e) * x e) +
      (∑ e ∈ edgeFinset N,
        (∑ i ∈ A, if e ∈ cutEdges (C i).verts.toFinset then ((1 : ℝ) / 2) else 0) * x e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hviol_real : (VM.card : ℝ) + 1 ≤ (A.card : ℝ) := by exact_mod_cast hviol
  linarith
/-- Rotated cost-`1` path representation of `C i` starting at a cost-`1` neighbor of `u` when
`u = f i` for some `i ∈ M_idx`. -/
noncomputable def spineItem {N m : ℕ} {c : Sym2 (Fin N) → ℝ} (C : Fin m → PureCycle c)
    (M_idx : Finset (Fin m)) (f : Fin m → Fin N)
    (hAdj : ∀ i ∈ M_idx, ∃ w ∈ (C i).verts, c s(w, f i) = 1)
    (u : Fin N) : Fin N × Option (List (Fin N)) :=
  open Classical in
  if h : ∃ i ∈ M_idx, f i = u then
    let i := Classical.choose h
    let hi : i ∈ M_idx := (Classical.choose_spec h).1
    let hw_ex := hAdj i hi
    let w := Classical.choose hw_ex
    let hw_in : w ∈ (C i).verts := (Classical.choose_spec hw_ex).1
    let rot := (C i).exists_rot_head hw_in
    (u, some (Classical.choose rot))
  else
    (u, none)

lemma spineItem_fst {N m : ℕ} {c : Sym2 (Fin N) → ℝ} (C : Fin m → PureCycle c)
    (M_idx : Finset (Fin m)) (f : Fin m → Fin N)
    (hAdj : ∀ i ∈ M_idx, ∃ w ∈ (C i).verts, c s(w, f i) = 1) (u : Fin N) :
    (spineItem C M_idx f hAdj u).1 = u := by
  classical
  dsimp [spineItem]
  split_ifs <;> rfl

lemma spineItem_valid_and_set {N m : ℕ} {c : Sym2 (Fin N) → ℝ} {S_P : Finset (Fin N)}
    (C : Fin m → PureCycle c)
    (M_idx : Finset (Fin m)) (f : Fin m → Fin N)
    (hInj : Function.Injective f)
    (hDisjP : ∀ i ∈ M_idx, Disjoint (C i).verts.toFinset S_P)
    (hAdj : ∀ i ∈ M_idx, ∃ w ∈ (C i).verts, c s(w, f i) = 1)
    {u : Fin N} (hu : u ∈ S_P) :
    ValidCatItem c (spineItem C M_idx f hAdj u) ∧
    catItemSet (spineItem C M_idx f hAdj u) =
      insert u ((M_idx.filter fun i => f i = u).biUnion fun i => (C i).verts.toFinset) := by
  classical
  dsimp [spineItem]
  by_cases h : ∃ i ∈ M_idx, f i = u
  · simp only [h, ↓reduceDIte]
    let i := Classical.choose h
    have hi : i ∈ M_idx := (Classical.choose_spec h).1
    have hfu : f i = u := (Classical.choose_spec h).2
    let hw_ex := hAdj i hi
    let w := Classical.choose hw_ex
    have hw_in : w ∈ (C i).verts := (Classical.choose_spec hw_ex).1
    have hcw : c s(w, f i) = 1 := (Classical.choose_spec hw_ex).2
    let rot := (C i).exists_rot_head hw_in
    let D := Classical.choose rot
    obtain ⟨hD_cost, hD_fs, _, hD_ne, hD_hd⟩ := Classical.choose_spec rot
    have hu_not_D : u ∉ D := by
      intro huD
      exact Finset.disjoint_left.mp (hDisjP i hi) (hD_fs ▸ List.mem_toFinset.mpr huD) hu
    have hbr : c s(u, D.head hD_ne) = 1 := by
      rw [hD_hd, ← hfu, Sym2.eq_swap]
      exact hcw
    have hfilt : (M_idx.filter fun j => f j = u) = {i} := by
      ext j
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨_, hfj⟩ => hInj (hfj.trans hfu.symm), fun hji => ⟨hji ▸ hi, hji ▸ hfu⟩⟩
    refine ⟨⟨hD_cost, hu_not_D, hD_ne, hbr⟩, ?_⟩
    rw [hfilt, Finset.singleton_biUnion]
    dsimp [catItemSet]
    rw [hD_fs]
  · simp only [h, ↓reduceDIte]
    have hfilt : (M_idx.filter fun j => f j = u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      rcases mem_filter.mp hj with ⟨hjM, hfj⟩
      exact h ⟨j, hjM, hfj⟩
    refine ⟨trivial, ?_⟩
    rw [hfilt]
    simp [catItemSet]

/-- **Universal Annotated Spine Caterpillar Cover Theorem**:
Attaching pure cycles `{C i | i ∈ M_idx}` matched via `f` onto a cost-`1` path `P` produces a
valid `PathCover` of `P.toFinset ∪ ⋃_{i ∈ M_idx} (C i)` satisfying all `catScan` bounds. -/
theorem exists_caterpillar_pathCover_of_spine {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    {P : List (Fin N)} (hP : IsCostOnePath c P)
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (M_idx : Finset (Fin m))
    (hDisjP : ∀ i ∈ M_idx, Disjoint (C i).verts.toFinset P.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hfP : ∀ i ∈ M_idx, f i ∈ P)
    (hAdj : ∀ i ∈ M_idx, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∃ (items : List (Fin N × Option (List (Fin N))))
      (pc : PathCover c (P.toFinset ∪ M_idx.biUnion fun i => (C i).verts.toFinset)),
      items.map Prod.fst = P ∧
      catMatchedCount items = M_idx.card ∧
      pc.paths = catScan items none ∧
      (∀ it ∈ items, it.2 = none ↔ ¬∃ i ∈ M_idx, f i = it.1) ∧
      ((∃ i₀ ∈ M_idx, f i₀ = P.head hP.1) →
        9 * pc.paths.length ≤ 6 * M_idx.card + 3 + 3 * ((P.length - 1) / 2)) := by
  classical
  let itemFn := spineItem C M_idx f hAdj
  let items := P.map itemFn
  have hmap_fst : items.map Prod.fst = P := by
    dsimp [items]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id P]
    refine List.map_congr_left fun u _ => spineItem_fst C M_idx f hAdj u
  have hValid : ∀ it ∈ items, ValidCatItem c it := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨u, hu, rfl⟩
    exact (spineItem_valid_and_set (S_P := P.toFinset) C M_idx f hInj hDisjP hAdj
      (List.mem_toFinset.mpr hu)).1
  have hPw : items.Pairwise (fun a b => Disjoint (catItemSet a) (catItemSet b)) := by
    dsimp [items]
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hP.2.1
    intro u v hu hv huv
    rw [(spineItem_valid_and_set (S_P := P.toFinset) C M_idx f hInj hDisjP hAdj
          (List.mem_toFinset.mpr hu)).2,
        (spineItem_valid_and_set (S_P := P.toFinset) C M_idx f hInj hDisjP hAdj
          (List.mem_toFinset.mpr hv)).2]
    rw [Finset.disjoint_insert_left, Finset.mem_insert, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · simp only [not_or, not_exists]
      refine ⟨huv, fun j hj => ?_⟩
      rcases hj with ⟨hjM, huCj⟩
      exact Finset.disjoint_left.mp (hDisjP j (mem_filter.mp hjM).1) huCj
        (List.mem_toFinset.mpr hu)
    · rw [Finset.disjoint_insert_right, Finset.mem_biUnion]
      refine ⟨?_, ?_⟩
      · simp only [not_exists]
        rintro i ⟨hiM, hvCi⟩
        exact Finset.disjoint_left.mp (hDisjP i (mem_filter.mp hiM).1) hvCi
          (List.mem_toFinset.mpr hv)
      · rw [Finset.disjoint_biUnion_left]
        intro i hi
        rw [Finset.disjoint_biUnion_right]
        intro j hj
        have hij : i ≠ j := by
          intro hEq
          have h1 : f i = u := (mem_filter.mp hi).2
          have h2 : f j = v := (mem_filter.mp hj).2
          exact huv (h1.symm.trans (hEq ▸ h2))
        exact hDisjC i j hij
  have hUnionEq :
      catItemsUnion items = P.toFinset ∪ M_idx.biUnion fun i => (C i).verts.toFinset := by
    have hAux :
        ∀ (L : List (Fin N)),
          (∀ u ∈ L, u ∈ P.toFinset) →
          catItemsUnion (L.map itemFn) =
            L.toFinset ∪ ((M_idx.filter fun i => f i ∈ L).biUnion fun i => (C i).verts.toFinset) := by
      intro L hLsub
      induction L with
      | nil => simp [catItemsUnion]
      | cons u tl ih =>
        have huP : u ∈ P.toFinset := hLsub u List.mem_cons_self
        have htlP : ∀ w ∈ tl, w ∈ P.toFinset := fun w hw => hLsub w (List.mem_cons_of_mem u hw)
        have hset_u :
            catItemSet (itemFn u) =
              insert u ((M_idx.filter fun i => f i = u).biUnion fun i => (C i).verts.toFinset) :=
          (spineItem_valid_and_set (S_P := P.toFinset) C M_idx f hInj hDisjP hAdj huP).2
        rw [List.map_cons, catItemsUnion, ih htlP, hset_u]
        ext x
        simp only [List.toFinset_cons, mem_union, mem_insert, mem_biUnion, mem_filter,
          List.mem_cons, List.mem_toFinset]
        constructor
        · rintro ((rfl | ⟨i, ⟨hiM, hfu⟩, hxC⟩) | (hxtl | ⟨i, ⟨hiM, hitl⟩, hxC⟩))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨i, ⟨hiM, Or.inl hfu⟩, hxC⟩
          · exact Or.inl (Or.inr hxtl)
          · exact Or.inr ⟨i, ⟨hiM, Or.inr hitl⟩, hxC⟩
        · rintro ((rfl | hxtl) | ⟨i, ⟨hiM, hfu | hitl⟩, hxC⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl hxtl)
          · exact Or.inl (Or.inr ⟨i, ⟨hiM, hfu⟩, hxC⟩)
          · exact Or.inr (Or.inr ⟨i, ⟨hiM, hitl⟩, hxC⟩)
    rw [hAux P (fun _ h => List.mem_toFinset.mpr h)]
    have hfiltAll : (M_idx.filter fun i => f i ∈ P) = M_idx :=
      Finset.filter_true_of_mem fun i hi => hfP i hi
    rw [hfiltAll]
  have hCountEq : catMatchedCount items = M_idx.card := by
    have hAux :
        ∀ (L : List (Fin N)),
          L.Nodup →
          catMatchedCount (L.map itemFn) = (M_idx.filter fun i => f i ∈ L).card := by
      intro L hLnd
      induction L with
      | nil => simp [catMatchedCount]
      | cons u tl ih =>
        obtain ⟨hu_not, htl_nd⟩ := List.nodup_cons.mp hLnd
        simp only [List.map_cons]
        by_cases hex : ∃ i ∈ M_idx, f i = u
        · rcases hex with ⟨i₀, hi₀, hfi₀⟩
          have hsome : ∃ D, itemFn u = (u, some D) := by
            dsimp [itemFn, spineItem]
            have hex' : ∃ i ∈ M_idx, f i = u := ⟨i₀, hi₀, hfi₀⟩
            simp [hex']
          rcases hsome with ⟨D, hDu⟩
          rw [hDu, catMatchedCount, ih htl_nd]
          have hpart :
              (M_idx.filter fun i => f i ∈ u :: tl) =
                insert i₀ (M_idx.filter fun i => f i ∈ tl) := by
            ext j
            simp only [mem_filter, List.mem_cons, mem_insert]
            constructor
            · rintro ⟨hjM, hju | hjtl⟩
              · exact Or.inl (hInj (hju.trans hfi₀.symm))
              · exact Or.inr ⟨hjM, hjtl⟩
            · rintro (rfl | ⟨hjM, hjtl⟩)
              · exact ⟨hi₀, Or.inl hfi₀⟩
              · exact ⟨hjM, Or.inr hjtl⟩
          have hnot_in : i₀ ∉ M_idx.filter fun i => f i ∈ tl := by
            intro hin
            exact hu_not (hfi₀ ▸ (mem_filter.mp hin).2)
          rw [hpart, Finset.card_insert_of_notMem hnot_in, Nat.add_comm]
        · have hnone : itemFn u = (u, none) := by
            dsimp [itemFn, spineItem]; simp [hex]
          rw [hnone, catMatchedCount, ih htl_nd]
          have hfeq :
              (M_idx.filter fun i => f i ∈ u :: tl) =
                (M_idx.filter fun i => f i ∈ tl) := by
            ext j
            simp only [mem_filter, List.mem_cons]
            constructor
            · rintro ⟨hjM, hju | hjtl⟩
              · exact absurd ⟨j, hjM, hju⟩ hex
              · exact ⟨hjM, hjtl⟩
            · rintro ⟨hjM, hjtl⟩
              exact ⟨hjM, Or.inr hjtl⟩
          rw [hfeq]
    rw [hAux P hP.2.1]
    have hfiltAll : (M_idx.filter fun i => f i ∈ P) = M_idx :=
      Finset.filter_true_of_mem fun i hi => hfP i hi
    rw [hfiltAll]
  obtain ⟨pc₀, hpc₀⟩ := (catScan_toPathCover items hValid hPw).1 (fun _ => hmap_fst ▸ hP)
  let pc := pc₀.castSet hUnionEq
  have hNoneChar : ∀ it ∈ items, it.2 = none ↔ ¬∃ i ∈ M_idx, f i = it.1 := by
    intro it hit
    rcases List.mem_map.mp hit with ⟨u, _, rfl⟩
    rw [spineItem_fst]
    dsimp [itemFn, spineItem]
    by_cases h : ∃ i ∈ M_idx, f i = u <;> simp [h]
  refine ⟨items, pc, hmap_fst, hCountEq, hpc₀, hNoneChar, ?_⟩
  rintro ⟨i₀, hi₀, hfi₀⟩
  let u₀ := P.head hP.1
  let tlP := P.tail
  have hP_eq : P = u₀ :: tlP := (List.cons_head_tail hP.1).symm
  have hex : ∃ i ∈ M_idx, f i = u₀ := ⟨i₀, hi₀, hfi₀⟩
  have hsome : ∃ D, itemFn u₀ = (u₀, some D) := by
    dsimp [itemFn, spineItem]; simp [hex]
  rcases hsome with ⟨D₀, hD₀⟩
  have hitems_eq : items = (u₀, some D₀) :: tlP.map itemFn := by
    dsimp [items]
    rw [hP_eq, List.map_cons, hD₀]
  have hbd := catScan_head_matched_bound u₀ D₀ (tlP.map itemFn)
  have hpc_len : pc.paths.length = (catScan items none).length := by
    change pc₀.paths.length = _; rw [hpc₀]
  rw [hpc_len, ← hCountEq, hitems_eq]
  have htl_len : (tlP.map itemFn).length = P.length - 1 := by simp [tlP]
  rw [htl_len] at hbd
  exact hbd

/-- **Pure-Cycle Star `11/9` Cover Lemma**:
Any pure cost-`1` cycle `C₀` together with a nonempty set `leaves` of distinct pure cost-`1` cycles
matched into `C₀.verts` via an injective `f` admits a cost-`1` `PathCover` satisfying
`9 * pc.paths.length ≤ 2 * |S|`. -/
theorem exists_pathCover_pureCycle_star {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (C₀ : PureCycle c) (C : Fin m → PureCycle c)
    (leaves : Finset (Fin m)) (hNe : leaves.Nonempty)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (hDisj₀ : ∀ i ∈ leaves, Disjoint (C i).verts.toFinset C₀.verts.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hf₀ : ∀ i ∈ leaves, f i ∈ C₀.verts)
    (hAdj : ∀ i ∈ leaves, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∃ pc : PathCover c (C₀.verts.toFinset ∪ leaves.biUnion fun i => (C i).verts.toFinset),
      9 * pc.paths.length ≤
        2 * (C₀.verts.toFinset ∪ leaves.biUnion fun i => (C i).verts.toFinset).card := by
  classical
  rcases hNe with ⟨i₀, hi₀⟩
  obtain ⟨P₀, hP₀, hP₀_fs, hP₀_len, _, hP₀_hd⟩ := C₀.exists_rot_head (hf₀ i₀ hi₀)
  have hDisjP₀ : ∀ i ∈ leaves, Disjoint (C i).verts.toFinset P₀.toFinset := by
    intro i hi; rw [hP₀_fs]; exact hDisj₀ i hi
  have hfP₀ : ∀ i ∈ leaves, f i ∈ P₀ := by
    intro i hi; exact List.mem_toFinset.mp (hP₀_fs ▸ List.mem_toFinset.mpr (hf₀ i hi))
  obtain ⟨_, pc₀, _, _, _, _, hHeadBd⟩ :=
    exists_caterpillar_pathCover_of_spine hP₀ C hDisjC leaves hDisjP₀ f hInj hfP₀ hAdj
  have hbd := hHeadBd ⟨i₀, hi₀, hP₀_hd.symm⟩
  have hUnionEq :
      P₀.toFinset ∪ (leaves.biUnion fun i => (C i).verts.toFinset) =
        C₀.verts.toFinset ∪ (leaves.biUnion fun i => (C i).verts.toFinset) := by
    rw [hP₀_fs]
  refine ⟨pc₀.castSet hUnionEq, ?_⟩
  change 9 * pc₀.paths.length ≤ _
  have hLge3 : 3 ≤ P₀.length := by rw [hP₀_len]; exact C₀.len_ge_three
  have hCardGe :
      P₀.length + 3 * leaves.card ≤
        (C₀.verts.toFinset ∪ leaves.biUnion fun i => (C i).verts.toFinset).card := by
    have hDisjUnion :
        Disjoint C₀.verts.toFinset (leaves.biUnion fun i => (C i).verts.toFinset) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i hi => (hDisj₀ i hi).symm
    rw [Finset.card_union_of_disjoint hDisjUnion, List.toFinset_card_of_nodup C₀.nodup, ← hP₀_len]
    have hPwDisj : (leaves : Set (Fin m)).PairwiseDisjoint (fun i => (C i).verts.toFinset) :=
      fun i _ j _ hij => hDisjC i j hij
    rw [Finset.card_biUnion hPwDisj]
    have hSumGe : 3 * leaves.card ≤ ∑ i ∈ leaves, (C i).verts.toFinset.card := by
      calc
        3 * leaves.card = ∑ _i ∈ leaves, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ leaves, (C i).verts.toFinset.card := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [List.toFinset_card_of_nodup (C i).nodup]
          exact (C i).len_ge_three
    omega
  omega

/-- **Orientable Annotated Spine Caterpillar `11/9` Potential Cover Theorem**:
For any cost-`1` spine path `P` of length `2 ≤ P.length`, anchor point set `A_pts : Finset (Fin N)`,
and matched pure-cycle subset `M_idx : Finset (Fin m)` with `(∃ i ∈ M_idx, f i = u) ↔ u ∈ A_pts`
for every `u ∈ P`, orienting `P` into the better direction before running
`exists_caterpillar_pathCover_of_spine` produces a valid cost-`1` `PathCover` `pc` satisfying
`18 * (pc.paths.length : ℤ) ≤ 3 * (P.length : ℤ) + 12 * (M_idx.card : ℤ) + 9 + pathWStar A_pts ∅ P`. -/
theorem exists_oriented_caterpillar_pathCover_of_spine {N m : ℕ} {c : Sym2 (Fin N) → ℝ}
    (A_pts : Finset (Fin N))
    {P : List (Fin N)} (hP : IsCostOnePath c P) (hP2 : 2 ≤ P.length)
    (C : Fin m → PureCycle c)
    (hDisjC : ∀ i j : Fin m, i ≠ j → Disjoint (C i).verts.toFinset (C j).verts.toFinset)
    (M_idx : Finset (Fin m))
    (hDisjP : ∀ i ∈ M_idx, Disjoint (C i).verts.toFinset P.toFinset)
    (f : Fin m → Fin N) (hInj : Function.Injective f)
    (hfP : ∀ i ∈ M_idx, f i ∈ P)
    (hMatchA : ∀ u ∈ P, (∃ i ∈ M_idx, f i = u) ↔ u ∈ A_pts)
    (hAdj : ∀ i ∈ M_idx, ∃ w ∈ (C i).verts, c s(w, f i) = 1) :
    ∃ pc : PathCover c (P.toFinset ∪ M_idx.biUnion fun i => (C i).verts.toFinset),
      18 * (pc.paths.length : ℤ) ≤
        3 * (P.length : ℤ) + 12 * (M_idx.card : ℤ) + 9 + pathWStar A_pts ∅ P := by
  classical
  let Q := if endPsi A_pts ∅ P.reverse < endPsi A_pts ∅ P then P.reverse else P
  have hQ_props :
      IsCostOnePath c Q ∧
      Q.toFinset = P.toFinset ∧
      Q.length = P.length ∧
      pathWStar A_pts ∅ Q = pathWStar A_pts ∅ P ∧
      endPsi A_pts ∅ Q ≤ endPsi A_pts ∅ Q.reverse := by
    dsimp only [Q]
    split_ifs with hlt
    · refine ⟨hP.reverse, List.toFinset_reverse, List.length_reverse,
        pathWStar_reverse A_pts ∅ P, ?_⟩
      rw [List.reverse_reverse]; omega
    · exact ⟨hP, rfl, rfl, rfl, by omega⟩
  rcases hQ_props with ⟨hQ, hQ_fs, hQ_len, hQ_W, hQ_orient⟩
  have hQ2 : 2 ≤ Q.length := hQ_len.symm ▸ hP2
  have hDisjQ : ∀ i ∈ M_idx, Disjoint (C i).verts.toFinset Q.toFinset :=
    fun i hi => hQ_fs ▸ hDisjP i hi
  have hfQ : ∀ i ∈ M_idx, f i ∈ Q :=
    fun i hi => List.mem_toFinset.mp (hQ_fs ▸ List.mem_toFinset.mpr (hfP i hi))
  obtain ⟨items, pcQ, hmap, hmatched, hpaths, hNone, _⟩ :=
    exists_caterpillar_pathCover_of_spine hQ C hDisjC M_idx hDisjQ f hInj hfQ hAdj
  have hNoneA : ∀ it ∈ items, it.2 = none ↔ it.1 ∉ A_pts := by
    intro it hit
    have hitQ : it.1 ∈ Q := hmap ▸ List.mem_map_of_mem hit
    have hitP : it.1 ∈ P := List.mem_toFinset.mp (hQ_fs ▸ List.mem_toFinset.mpr hitQ)
    exact (hNone it hit).trans (not_congr (hMatchA it.1 hitP))
  have hbd :=
    catScan_eighteen_mul_le_of_oriented A_pts items
      (by rw [hmap]; exact hQ2) hNoneA (by rw [hmap]; exact hQ_orient)
  rw [hmap, hmatched, ← hpaths, hQ_len, hQ_W] at hbd
  have hUnionEq :
      Q.toFinset ∪ (M_idx.biUnion fun i => (C i).verts.toFinset) =
        P.toFinset ∪ (M_idx.biUnion fun i => (C i).verts.toFinset) := by
    rw [hQ_fs]
  refine ⟨pcQ.castSet hUnionEq, ?_⟩
  simpa [PathCover.castSet] using hbd

end TruthMines.Results.MetricTSPOneTwoGap
